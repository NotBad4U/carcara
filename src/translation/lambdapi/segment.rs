//! A translated proof laid out as a Lambdapi package of segments.
//!
//! Lambdapi checks a file in one process whose memory only grows, so a proof of
//! thousands of steps is slow to check as one module, and a single expensive step
//! late in the file costs the whole run. A segmented proof is a package instead:
//!
//! | module            | contents                                                        |
//! |-------------------|-----------------------------------------------------------------|
//! | `definitions`     | the problem's declarations and the shared `p_N` names           |
//! | `axioms-i-j`      | steps `i..j` restated without their proofs                      |
//! | `segment-i-j`     | steps `i..j` with their proofs, after the `axioms` of earlier ones |
//!
//! A segment depends only on `definitions` and on the `axioms` of the segments
//! before it, which are statements and cost nothing to check, so every segment
//! can be checked at the same time in its own process (`make -j N`). The proof is
//! checked when every segment is: each axiom a segment relies on is proved, with
//! the same statement, by the segment it restates.

use super::syntax::{Command, ProofFile};

/// The modules of a segmented proof, see the [module documentation](self).
pub struct Segmented {
    pub definitions: ProofFile,
    pub segments: Vec<Segment>,
}

/// Steps `first..last` of the proof (counting proved steps only, from zero).
pub struct Segment {
    pub first: usize,
    pub last: usize,
    pub axioms: ProofFile,
    pub proof: ProofFile,
}

impl Segment {
    pub fn axioms_module(&self) -> String {
        format!("axioms-{}-{}", self.first, self.last)
    }

    pub fn proof_module(&self) -> String {
        format!("segment-{}-{}", self.first, self.last)
    }
}

/// The name of `module` inside the package `package`, for a `require open`.
fn qualified(package: &str, module: &str) -> Command {
    Command::RequireOpen(format!("{package}.{module}"))
}

/// Whether the command carries a proof, which is what checking it costs.
fn is_proved(command: &Command) -> bool {
    matches!(command, Command::Symbol(.., Some(_)))
}

/// The command as an axiom: a proved step loses its proof, and its modifier
/// with it (`opaque` needs a definition). Postulates and definitions stay.
fn as_axiom(command: &Command) -> Command {
    match command {
        Command::Symbol(_, name, params, r#type, Some(_)) => {
            Command::Symbol(None, name.clone(), params.clone(), r#type.clone(), None)
        }
        other => other.clone(),
    }
}

/// Split `proof` into segments of `size` proved steps each, as modules of the
/// package `package`. The problem's assertions, which carry no proof, are not
/// counted: they stay with the steps they appear among, so a proof that starts
/// with thousands of them does not get segments with nothing to check.
pub fn split(proof: ProofFile, package: &str, size: usize) -> Segmented {
    assert!(size > 0, "a segment holds at least one step");

    let mut chunks: Vec<Vec<Command>> = vec![Vec::new()];
    let mut proved = 0;
    for command in proof.content {
        if is_proved(&command) {
            if proved == size {
                chunks.push(Vec::new());
                proved = 0;
            }
            proved += 1;
        }
        chunks.last_mut().unwrap().push(command);
    }

    let header = |extra: Vec<Command>| {
        let mut requires = proof.requires.clone();
        requires.push(qualified(package, "definitions"));
        requires.extend(extra);
        requires
    };

    let mut segments: Vec<Segment> = Vec::new();
    let mut first = 0;
    for content in chunks.into_iter().filter(|c| !c.is_empty()) {
        let last = first + content.iter().filter(|c| is_proved(c)).count();
        let axioms = ProofFile {
            requires: header(Vec::new()),
            definitions: Vec::new(),
            content: content.iter().map(as_axiom).collect(),
        };
        // Every earlier segment's axioms, whether or not this one uses them: they
        // are cheap, and computing the dependencies would need the step bodies.
        let earlier = segments
            .iter()
            .map(|s| qualified(package, &s.axioms_module()))
            .collect();
        let proof = ProofFile {
            requires: header(earlier),
            definitions: Vec::new(),
            content,
        };
        segments.push(Segment { first, last, axioms, proof });
        first = last;
    }

    Segmented {
        definitions: ProofFile {
            requires: proof.requires,
            definitions: proof.definitions,
            content: Vec::new(),
        },
        segments,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::translation::lambdapi::syntax::{Modifier, Proof, ProofStep, Term};

    fn postulate(name: &str) -> Command {
        Command::Symbol(
            None,
            name.to_owned(),
            vec![],
            Term::TermId("T".to_owned()),
            None,
        )
    }

    fn step(name: &str) -> Command {
        let proof = Proof(vec![ProofStep::Admit]);
        Command::Symbol(
            None,
            name.to_owned(),
            vec![],
            Term::TermId("T".to_owned()),
            Some(proof),
        )
    }

    fn names(file: &ProofFile) -> Vec<String> {
        file.content.iter().filter_map(Command::id).collect()
    }

    fn requires(file: &ProofFile) -> Vec<String> {
        file.requires
            .iter()
            .map(|c| match c {
                Command::RequireOpen(path) => path.clone(),
                other => panic!("not a require: {other:?}"),
            })
            .collect()
    }

    fn proof_of(commands: Vec<Command>) -> ProofFile {
        ProofFile {
            requires: vec![Command::RequireOpen("alethe.core".to_owned())],
            definitions: vec![postulate("x")],
            content: commands,
        }
    }

    #[test]
    fn segments_count_proved_steps_only() {
        let proof = proof_of(vec![
            postulate("a0"),
            postulate("a1"),
            step("t1"),
            step("t2"),
            postulate("a2"),
            step("t3"),
        ]);
        let split = split(proof, "pkg", 2);

        let ranges = split
            .segments
            .iter()
            .map(Segment::proof_module)
            .collect::<Vec<_>>();
        assert_eq!(ranges, ["segment-0-2", "segment-2-3"]);
        assert_eq!(
            names(&split.segments[0].proof),
            ["a0", "a1", "t1", "t2", "a2"]
        );
        assert_eq!(names(&split.segments[1].proof), ["t3"]);
        assert_eq!(names(&split.definitions), Vec::<String>::new());
        assert_eq!(split.definitions.definitions, vec![postulate("x")]);
    }

    #[test]
    fn a_segment_requires_the_axioms_of_the_earlier_ones() {
        let proof = proof_of(vec![step("t1"), step("t2"), step("t3")]);
        let split = split(proof, "pkg", 1);

        assert_eq!(
            requires(&split.segments[0].proof),
            ["alethe.core", "pkg.definitions"]
        );
        assert_eq!(
            requires(&split.segments[2].proof),
            [
                "alethe.core",
                "pkg.definitions",
                "pkg.axioms-0-1",
                "pkg.axioms-1-2"
            ]
        );
        // The axioms restate statements only, so they need nothing but the definitions.
        assert_eq!(
            requires(&split.segments[2].axioms),
            ["alethe.core", "pkg.definitions"]
        );
    }

    #[test]
    fn axioms_drop_the_proofs_and_keep_the_statements() {
        let opaque = Command::Symbol(
            Some(Modifier::Opaque),
            "t1".to_owned(),
            vec![],
            Term::TermId("T".to_owned()),
            Some(Proof(vec![ProofStep::Admit])),
        );
        let split = split(proof_of(vec![postulate("a0"), opaque]), "pkg", 4);

        assert_eq!(
            split.segments[0].axioms.content,
            vec![postulate("a0"), postulate("t1")]
        );
    }
}
