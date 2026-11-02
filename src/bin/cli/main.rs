mod app;
mod benchmarking;
mod error;
mod logger;
mod path_args;

use app::*;
use carcara::{
    ast::{self, Proof, rare_rules::Rules},
    benchmarking::OnlineBenchmarkResults,
    check, check_and_elaborate, check_parallel, elaborator, generate_lia_smt_instances, parser,
    slice,
    translation::{self, ProofPrinter, Translator},
};
use error::{CliError, CliResult};
use path_args::{get_instances_from_paths, infer_problem_path};
use std::{
    fs::File,
    io::{self, IsTerminal, Read, Write},
    num::NonZeroUsize,
    path::{Path, PathBuf},
    sync::atomic,
};

use clap::Parser;

fn main() {
    let cli = Cli::parse();
    let colors_enabled = !cli.no_color && std::io::stderr().is_terminal();

    ast::printer::USE_SHARING_IN_TERM_DISPLAY
        .store(!cli.no_print_with_sharing, atomic::Ordering::Relaxed);

    logger::init(cli.log_level.into(), colors_enabled);

    let result = match cli.command {
        Command::Parse(options) => parse_command(options).and_then(|(pb, pf, _rules, mut pool)| {
            ast::printer::print_proof(&mut pool, &pb.prelude, &pf, !cli.no_print_with_sharing)?;
            Ok(())
        }),
        Command::Check(options) => {
            match check_command(options) {
                Ok(s) => println!("{}", s),
                Err(e) => {
                    log::error!("{}", e);
                    println!("invalid");
                    std::process::exit(1);
                }
            }
            return;
        }
        Command::Elaborate(options) => {
            elaborate_command(options).and_then(|(res, pb, pf, mut pool)| {
                println!("{}", res);
                ast::printer::print_proof(&mut pool, &pb.prelude, &pf, !cli.no_print_with_sharing)?;
                Ok(())
            })
        }
        Command::Bench(options) => bench_command(options),
        Command::Slice(options) => {
            slice_command(options, cli.no_print_with_sharing).and_then(|(pb, pf, mut pool)| {
                ast::printer::print_proof(&mut pool, &pb.prelude, &pf, !cli.no_print_with_sharing)?;
                Ok(())
            })
        }
        Command::GenerateLiaProblems(options) => {
            generate_lia_problems_command(options, !cli.no_print_with_sharing)
        }
        Command::Translate(options) => translate_command(options),
    };
    if let Err(e) = result {
        log::error!("{}", e);
        std::process::exit(1);
    }
}

struct Instance {
    problem: (PathBuf, String),
    proof: (PathBuf, String),
    rules: Option<(PathBuf, String)>,
}

impl Instance {
    fn problem(&self) -> parser::Source<'_> {
        parser::Source::new(&self.problem.0, &self.problem.1)
    }

    fn proof(&self) -> parser::Source<'_> {
        parser::Source::new(&self.proof.0, &self.proof.1)
    }

    fn rules(&self) -> Option<parser::Source<'_>> {
        let (name, contents) = self.rules.as_ref()?;
        Some(parser::Source::new(name, contents))
    }
}

fn get_instance(options: &Input) -> CliResult<Instance> {
    let file_source = |path: &str| -> Result<(PathBuf, String), carcara::Error> {
        let contents = std::fs::read_to_string(path)
            .map_err(|e| carcara::Error::Io { inner: e, file: path.into() })?;
        Ok((path.into(), contents))
    };
    let stdin_source = || -> Result<(PathBuf, String), carcara::Error> {
        let mut buf = String::new();
        io::stdin()
            .read_to_string(&mut buf)
            .map_err(|e| carcara::Error::Io { inner: e, file: "<stdin>".into() })?;
        Ok(("<stdin>".into(), buf))
    };

    let (problem, proof) = match (options.problem_file.as_deref(), options.proof_file.as_str()) {
        (Some("-"), "-") | (None, "-") => return Err(CliError::BothFilesStdin),
        (Some(problem), "-") => (file_source(problem)?, stdin_source()?),
        (Some("-"), proof) => (stdin_source()?, file_source(proof)?),
        (Some(problem), proof) => (file_source(problem)?, file_source(proof)?),
        (None, proof) => {
            let problem = infer_problem_path(proof)?;
            (file_source(problem.to_str().unwrap())?, file_source(proof)?)
        }
    };
    let rules = options
        .rare_file
        .as_ref()
        .map(|f| file_source(f))
        .transpose()?;

    Ok(Instance { problem, proof, rules })
}

fn parse_command(
    options: ParseCommandOptions,
) -> CliResult<(ast::Problem, ast::Proof, Rules, ast::pool::PrimitivePool)> {
    let instance = get_instance(&options.input)?;
    let result = parser::parse_instance(
        instance.problem(),
        instance.proof(),
        instance.rules(),
        options.parsing.into_config(),
    )?;
    Ok(result)
}

fn check_command(options: CheckCommandOptions) -> CliResult<carcara::Status> {
    let instance = get_instance(&options.input)?;
    let parser_config = options.parsing.into_config();
    let checker_config = (options.checking, options.tools).into_config();

    let collect_stats = options.stats.stats;
    if options.num_threads == 1 {
        check(
            instance.problem(),
            instance.proof(),
            instance.rules(),
            parser_config,
            checker_config,
            collect_stats,
        )
    } else {
        check_parallel(
            instance.problem(),
            instance.proof(),
            instance.rules(),
            parser_config,
            checker_config,
            collect_stats,
            options.num_threads as usize,
            options.stack.stack_size,
        )
    }
    .map_err(Into::into)
}

fn elaborate_command(
    options: ElaborateCommandOptions,
) -> CliResult<(
    carcara::Status,
    ast::Problem,
    ast::Proof,
    ast::pool::PrimitivePool,
)> {
    let instance = get_instance(&options.input)?;

    let checker_config = (options.checking, options.tools.clone()).into_config();
    let (elab_config, pipeline) = (options.elaboration, options.tools).into_config();

    check_and_elaborate(
        instance.problem(),
        instance.proof(),
        instance.rules(),
        options.parsing.into_config(),
        checker_config,
        elab_config,
        pipeline,
        options.stats.stats,
    )
    .map_err(CliError::CarcaraError)
}

fn bench_command(options: BenchCommandOptions) -> CliResult<()> {
    let instances = get_instances_from_paths(options.files.iter().map(|s| s.as_str()))?;
    if instances.is_empty() {
        log::warn!("no files passed");
        return Ok(());
    }

    log::info!(
        "running benchmark on {} files, doing {} runs each",
        instances.len(),
        options.num_runs
    );

    let checker_config = (options.checking, options.tools.clone()).into_config();
    let (elab_config, pipeline) = (options.elaboration, options.tools).into_config();

    if options.dump_to_csv {
        benchmarking::run_csv_benchmark(
            &instances,
            options.num_runs,
            options.num_jobs,
            options.parsing.into_config(),
            checker_config,
            options.elaborate.then_some((elab_config, pipeline)),
            "runs.csv",
            "steps.csv",
        )?;
        return Ok(());
    }

    let results: OnlineBenchmarkResults = benchmarking::run_benchmark(
        &instances,
        options.num_runs,
        options.num_jobs,
        options.parsing.into_config(),
        checker_config,
        options.elaborate.then_some((elab_config, pipeline)),
    );
    if results.is_empty() {
        println!("no benchmark data collected");
        return Ok(());
    }

    if results.had_error {
        println!("invalid");
    } else if results.is_holey {
        println!("holey");
    } else {
        println!("valid");
    }
    results.print(options.sort_by_total);
    Ok(())
}

fn slice_command(
    options: SliceCommandOptions,
    no_print_with_sharing: bool,
) -> CliResult<(ast::Problem, ast::Proof, ast::pool::PrimitivePool)> {
    let instance = get_instance(&options.input)?;
    let (problem, proof, _, mut pool) = parser::parse_instance(
        instance.problem(),
        instance.proof(),
        instance.rules(),
        options.parsing.into_config(),
    )?;

    let sliced = {
        let (sliced_proof, sliced_asserts) = slice::slice(
            &proof,
            &options.from,
            &mut pool,
            options.max_distance.unwrap_or(0),
        )
        .ok_or(CliError::InvalidSliceId(options.from.clone()))?;

        // Write sliced problem and proof to output paths, if provided
        if let Some(files) = options.sliced_output {
            let (proof_filename, problem_filename) = (&files[0], &files[1]);
            File::create(problem_filename)
                .and_then(|mut f| {
                    f.write_all(format!("{}", problem.prelude).as_bytes())?;
                    ast::printer::write_asserts(
                        &mut pool,
                        &problem.prelude,
                        &mut f,
                        &sliced_asserts,
                        false,
                    )?;
                    f.write_all(b"(check-sat)\n")?;
                    f.write_all(b"(exit)\n")
                })
                .map_err(|inner| carcara::Error::Io {
                    inner,
                    file: problem_filename.as_str().into(),
                })?;

            File::create(proof_filename)
                .and_then(|mut f| {
                    ast::printer::write_proof_to_dest(
                        &mut pool,
                        &problem.prelude,
                        &sliced_proof,
                        &mut f,
                        !no_print_with_sharing,
                    )?;
                    f.write_all(b"\n")
                })
                .map_err(|inner| carcara::Error::Io {
                    inner,
                    file: proof_filename.as_str().into(),
                })?;
        }

        sliced_proof
    };

    Ok((problem, sliced, pool))
}

fn generate_lia_problems_command(options: ParseCommandOptions, use_sharing: bool) -> CliResult<()> {
    use std::io::Write;

    let root_file_name = options.input.proof_file.clone();
    let instance = get_instance(&options.input)?;
    let instances = generate_lia_smt_instances(
        instance.problem(),
        instance.proof(),
        instance.rules(),
        options.parsing.into_config(),
        use_sharing,
    )?;
    for (id, content) in instances {
        let file_name = format!("{}-{}.lia_smt2", root_file_name, id);
        File::create(&file_name)
            .and_then(|mut f| write!(f, "{}", content))
            .map_err(|inner| carcara::Error::Io { inner, file: file_name.into() })?;
    }

    Ok(())
}

// Translation-related commands.
fn translate_command(options: TranslateCommandOptions) -> CliResult<()> {
    let instance = get_instance(&options.input)?;

    let (alethe_problem, mut alethe_proof, _, pool) = parser::parse_instance(
        instance.problem(),
        instance.proof(),
        instance.rules(),
        options.parsing.into_config(),
    )?;

    match &options.target {
        TranslationTarget::Eunoia => {
            let mech = options.eunoia_mech.as_deref().ok_or_else(|| {
                CliError::Translation("--eunoia-mech is required for --target eunoia".to_owned())
            })?;
            translate_2_eunoia_command(&alethe_problem, &mut alethe_proof, mech)
        }
        TranslationTarget::Lambdapi => translate_2_lambdapi_command(
            &alethe_problem,
            &alethe_proof,
            pool,
            translation::lambdapi::Config {
                admit_unsupported: options.admit_unsupported,
                no_sharing: options.no_sharing,
                ..Default::default()
            },
            options.escape,
            options
                .output_dir
                .as_deref()
                .map(|dir| (dir, options.segment_size)),
        ),
    }
}

/// Elaborate the proof and print its Lambdapi translation on stdout, or write it
/// as a segmented package into `output` (a directory and a segment size). The
/// generated modules `require open` exactly the `alethe-lp` modules the problem's
/// `(set-logic …)` and the proof's own steps call for.
fn translate_2_lambdapi_command(
    problem: &ast::Problem,
    proof: &Proof,
    mut pool: ast::pool::PrimitivePool,
    config: translation::lambdapi::Config,
    escape: bool,
    output: Option<(&Path, Option<NonZeroUsize>)>,
) -> CliResult<()> {
    use carcara::translation::lambdapi::syntax::printer::PrettyPrint;

    let elab_config = elaborator::Config::new().uncrowd_rotation(true);
    let forest = ast::ProofNodeForest::from_commands(proof.commands.clone());
    let elaborated = elaborator::Elaborator::new(&mut pool, problem, elab_config)
        .elaborate_with_default_pipeline(forest, &proof.filename)?;
    let elaborated = ast::Proof {
        constant_definitions: proof.constant_definitions.clone(),
        commands: elaborated.into_commands(),
        filename: proof.filename.clone(),
    };

    let lambdapi_proof = translation::lambdapi::produce_lambdapi_proof(
        problem.prelude.clone(),
        elaborated,
        pool,
        config,
    )
    .map_err(|e| CliError::Translation(format!("Lambdapi translation failed: {e}")))?;

    if let Some((dir, segment_size)) = output {
        return write_lambdapi_package(dir, segment_size, lambdapi_proof, escape);
    }

    let mut out = std::io::BufWriter::new(std::io::stdout());
    lambdapi_proof
        .render_with(&mut out, escape)
        .map_err(|e| CliError::Translation(format!("cannot write the Lambdapi proof: {e}")))?;
    out.flush()
        .map_err(|e| CliError::Translation(format!("cannot flush the Lambdapi proof: {e}")))?;

    Ok(())
}

/// Write `proof` into `dir` as the package of `translation::lambdapi::segment`,
/// with the `lambdapi.pkg` and `Makefile` of `alethe-lp/proof-template`. The
/// package is named after the directory.
fn write_lambdapi_package(
    dir: &Path,
    segment_size: Option<NonZeroUsize>,
    proof: translation::lambdapi::syntax::ProofFile,
    escape: bool,
) -> CliResult<()> {
    use carcara::translation::lambdapi::{segment, syntax::printer::PrettyPrint};

    let io_error = |e: io::Error| {
        CliError::Translation(format!(
            "cannot write the Lambdapi package {}: {e}",
            dir.display()
        ))
    };
    // Never overwrite: stale segments of an earlier, longer proof would still be
    // checked by the Makefile.
    if dir.exists() && std::fs::read_dir(dir).map_err(io_error)?.next().is_some() {
        return Err(CliError::Translation(format!(
            "{} is not empty; remove it or choose another --output-dir",
            dir.display()
        )));
    }
    std::fs::create_dir_all(dir).map_err(io_error)?;
    let package = lambdapi_package_name(&dir.canonicalize().map_err(io_error)?);

    let split = segment::split(
        proof,
        &package,
        segment_size.map_or(usize::MAX, NonZeroUsize::get),
    );

    let pkg = include_str!("../../../alethe-lp/proof-template/lambdapi.pkg");
    std::fs::write(dir.join("lambdapi.pkg"), pkg.replace("{{proof}}", &package))
        .map_err(io_error)?;
    let makefile = include_str!("../../../alethe-lp/proof-template/Makefile");
    std::fs::write(dir.join("Makefile"), makefile).map_err(io_error)?;

    let write = |module: &str, file: &translation::lambdapi::syntax::ProofFile| {
        let mut out =
            io::BufWriter::new(File::create(dir.join(format!("{module}.lp"))).map_err(io_error)?);
        file.render_with(&mut out, escape).map_err(io_error)?;
        out.flush().map_err(io_error)
    };
    write("definitions", &split.definitions)?;
    for segment in &split.segments {
        write(&segment.axioms_module(), &segment.axioms)?;
        write(&segment.proof_module(), &segment.proof)?;
    }
    log::info!(
        "wrote {} segments into {}",
        split.segments.len(),
        dir.display()
    );
    Ok(())
}

/// A Lambdapi package name for the directory `dir`: its name, with every
/// character an identifier cannot hold replaced by `_`.
fn lambdapi_package_name(dir: &Path) -> String {
    let name: String = dir
        .file_name()
        .map(|n| n.to_string_lossy().into_owned())
        .unwrap_or_default()
        .chars()
        .map(|c| {
            if c.is_alphanumeric() || c == '_' {
                c
            } else {
                '_'
            }
        })
        .collect();
    match name.chars().next() {
        Some(c) if !c.is_ascii_digit() => name,
        _ => format!("proof_{name}"),
    }
}

fn translate_2_eunoia_command(
    alethe_problem: &ast::Problem,
    proof: &mut Proof,
    eunoia_mech: &str,
) -> CliResult<()> {
    let mut translator = translation::eunoia::alethe_2_eunoia::EunoiaTranslator::new(eunoia_mech);
    let eunoia_prelude = translator.translate_problem(alethe_problem);
    let eunoia_proof = translator.translate(proof);

    // Sink where to write the "prelude" of the problem and the path to the Eunoia mechanization.
    let mut buf_prelude = Vec::new();
    let s_exp_formatter_prelude =
        carcara::translation::eunoia::printer::SExpFormatter::new(&mut buf_prelude);
    let mut printer_prelude =
        carcara::translation::eunoia::printer::EunoiaPrinter::new(s_exp_formatter_prelude);

    printer_prelude.write_proof(&eunoia_prelude).unwrap();

    // Sink where to write the translated proof.
    let mut buf_proof = Vec::new();
    let s_exp_formatter_proof = translation::eunoia::printer::SExpFormatter::new(&mut buf_proof);
    let mut printer_proof = translation::eunoia::printer::EunoiaPrinter::new(s_exp_formatter_proof);

    printer_proof.write_proof(eunoia_proof).unwrap();

    println!("{}", std::str::from_utf8(&buf_prelude).unwrap());
    println!("{}", std::str::from_utf8(&buf_proof).unwrap());

    Ok(())
}
