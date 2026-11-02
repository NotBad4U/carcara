# `la_generic` on large proofs: where the checking time goes

*Branch `lambdapi-refactor`, 2026-11-02. lambdapi `dev-3.0.0-209-g15f5734d`, lambdapi-stdlib
`d1d77a6`. Companion to `LA_GENERIC_REFLECTION.md`, which describes the checker measured here.
Every experiment below ran on scratch copies of this library; the library itself is unchanged.*

## 1. The trigger: the Marabou proofs

`benchmarks/Marabou/` (git-ignored) holds two QF_LRA neural-network problems and the proofs Marabou
produced for them. The proof `mnist_example.smt2.proof` and its elaborated form `mnist_example.elab`
belong to the problem `mnist_example-1.smt2`, which must be passed explicitly:

```sh
carcara translate lambdapi --admit-unsupported benchmarks/Marabou/mnist_example.elab \
    benchmarks/Marabou/mnist_example-1.smt2
```

`--admit-unsupported` admits exactly the two `la_tautology` steps, which the backend does not
handle yet. Each heavy step of the `.elab` translation was checked alone, with every other
step admitted, under a 6 GB cap:

| step | rule | alone |
|---|---|---|
| (all admitted) | | 2 s, 168 MB |
| `cr_7`, `cr_1`, `r_1` | `resolution` (130–140 premises, 7–9 MB of script each) | 77 s / 2.4 GB, 122 s / 3.0 GB, 189 s / 3.4 GB |
| `t_1`, `fl_7`, `fl_1` | `la_generic` | **past 6 GB within 17 s** |

`t_1` has 923 literals and coefficients with up to 97-bit denominators. A few dozen of its
literals are equalities `0 = p`, where `p` is a sum of 785 monomials `c *ᵣ xᵢ`; the rest are
bounds `xᵢ ≤ c`.

The safenlp proof shows the same thing at a smaller scale. Everything but its single
`la_generic` step (230 literals) checks in 27 s at a 1.7 GB peak. Unguarded, that one step drove
lambdapi to an 89 GB footprint before macOS killed it.

## 2. A separate blocker: `Stdlib.Pos` numerals with a `0` digit

lambdapi turns `Module.n` into a term digit by digit, as `dₖ + 10 * (…)`, so every digit,
including `0`, must have the result type. `Stdlib/Pos.lp` declares `builtin "0" ≔ _0`, but ℙ has
no zero, and that `_0` resolves to `Nat._0 : ℕ` through `require open Stdlib.Nat`. As a result
`Stdlib.Pos.10`, `Stdlib.Pos.1024` and `Stdlib.Pos.67108864` fail with "ℕ is not unifiable with
ℙ", while zero-free numerals such as `Stdlib.Pos.16777216` work.

`pos_literal` (`src/translation/lambdapi/syntax/term.rs`) prints every real literal's denominator
this way. That breaks any rational whose denominator has a `0` digit, `0.1` included.

**Workaround, validated at scale:** print such a denominator as `(alethe.zgcd.unZpos
Stdlib.Z.n)`. ℤ has a real `"0"`, and `unZpos (Zpos p) ↪ p`. All 7038 rewritten denominators of the
safenlp translation check this way, at a cost of about 46 KB. The binary form `O (I (… H))` also
checks, but costs 1.1 MB. The proposed fix: leave zero-free denominators as they are, and print the
others as `(pos_of_int Stdlib.Z.n)`, with `symbol pos_of_int (z : ℤ) : ℙ ≔ Zg.unZpos z;` added to
`rat.lp`. Not done yet. Upstream, lambdapi's numeral parser would have to avoid needing a
zero digit for ℙ.

## 3. The measurements

`scripts/la-generic-scaling.sh` builds a clause with one literal, `¬ (0 = x₁ ＋ᵣ … ＋ᵣ xₙ)`, with all
coefficients `1/1`, and checks parts of the checker with a memory cap:

| term | n = 64 | n = 128 | n = 256 |
|---|---|---|---|
| `rcheck (1 ⸬ □) L`, what `Rla_generic` evaluates | 0.25 s, 110 MB | 1.0 s, 575 MB | > 4 GB in 5 s |
| `norm_speed (mul (rcoef 1 (rneg_k x)) (rneg_s x) ++ rcombine_s □ □)`, `x` by `rfy` | 0.32 s, 136 MB | 2.3 s, 860 MB | > 4 GB in 6 s |
| the same term, `x` reified against a fixed environment | 0.13 s, 56 MB | 0.22 s, 75 MB | **0.62 s, 161 MB** |
| `norm_speed (rcombine_s (1 ⸬ □) (x ⸬ □))`, `x` as in the row above | 0.39 s, 207 MB | 2.7 s, 1.5 GB | > 4 GB in 6 s |

Across n = 128…224, `rcheck` grows like n³ in time and memory: 575 MB, 1.0 GB, 1.8 GB and 2.9 GB at
128, 160, 192 and 224. Extrapolated to one 785-term equality, that is on the order of 100 GB.

## 4. What was ruled out

* **The size of the numbers.** The cubic run above uses only `1/1`. Monomials with mnist-like
  coefficients (`c/2²⁶`, and a 97-bit certificate coefficient) cost the same as `1/1` at
  n = 128 and n = 512. Reducing every sum with `qredQ` in `collect_from` (which keeps the
  denominators small; the proof needs one `rewrite qredQ_id` per branch) left `t_1`, `fl_7` and
  `fl_1` exactly as before.
* **The number of literals.** The first 10 literals of `t_1`, all 785-term equalities, already
  pass 6 GB.
* **`index` counting with `Stdlib.Nat.+`.** Addition recurses on its first argument, so
  `$k + _1` costs O(k). Counting with the successor `($k +1)` halves the cost but keeps it cubic.
* **The threaded atom list on its own.** `rfy` appends new atoms with `$l ++ ($x ⸬ □)` and threads
  the list through the term. A reifier against a fixed environment (§6) leaves `rcheck` exactly as
  cubic. It does matter in combination: the hand-written term is linear only with it (rows 2 and 3
  of the table).

## 5. What is cubic

The cost is in `norm_speed` applied to the list that the rule `rcombine_s` builds. The conversion
back to the clause, `lin`, and `norm_speed ∘ lin` are all cheap (≤ 0.24 s at n = 256).

The rule `rcombine_s (c ⸬ □) (x ⸬ □)` rewrites in one step to
`mul (rcoef c (rneg_k x)) (rneg_s x) ++ rcombine_s □ □`. Written out by hand, that term is
linear (row 3); produced by the rule, it is cubic (row 4). With `--debug=q`, both perform the
same number of rewrite steps at n = 32 and n = 64 (40k and 141k lines). Three equivalent
formulations of the rule (a helper for the tail, a helper applying the literal once, the rule
unchanged) are all equally slow.

So the extra work is not more rewriting. It happens in how lambdapi evaluates, or converts,
a term built by instantiating a rule's right-hand side: work that a hand-written term shares
seems to be redone. The exact cause in `src/core/eval.ml` has not been found.

## 6. Prototype: `la_generic` against a fixed environment

The translator knows the atoms of a step (the `xᵢ` and the `p_N` it prints), so it can pass them
once. The reifier then only looks atoms up. `Rla_generic_sound` is generic in the environment,
so soundness is reused unchanged:

```
// measured with `index` counting by successor: `index ($k +1) $x $l` (§4)
sequential symbol rfye : 𝕃 real → τ real → Expr;
rule rfye $l ($x ＋ᵣ $y) ↪ EAdd (rfye $l $x) (rfye $l $y)
with rfye $l (—ᵣ $x) ↪ EOpp (rfye $l $x)
with rfye _ (lit $k) ↪ ECst $k
with rfye $l ((lit $k) *ᵣ $x) ↪ EMul $k (rfye $l $x)
with rfye $l ($x *ᵣ (lit $k)) ↪ EMulr (rfye $l $x) $k
with rfye $l $x ↪ case (index _0 $x $l) (λ i, EAtom i) (λ i, EAtom i);

sequential symbol rfye_rlit : 𝕃 real → Prop → RLit;
rule rfye_rlit $l ($a ≤ᵣ $b) ↪ RLRel RLe (rfye $l $a) (rfye $l $b)
with rfye_rlit $l (@= real $a $b) ↪ RLRel REq (rfye $l $a) (rfye $l $b)
with rfye_rlit $l ($p ⇒ ⊥) ↪ RLNeg (rfye_rlit $l $p)
with rfye_rlit _ ⊤ ↪ RLTop
with rfye_rlit _ ⊥ ↪ RLBot;

symbol rfye_rclause : 𝕃 real → 𝕃 o → 𝕃 rlit;
rule rfye_rclause _ □ ↪ □
with rfye_rclause $l ($x ⸬ $xs) ↪ rfye_rlit $l $x ⸬ rfye_rclause $l $xs;

opaque symbol Rla_generic_env (env : 𝕃 real) (cs : 𝕃 rat) (G : 𝕃 o) :
  π (istrue (rcheck cs (rfye_rclause env G))) → π (rdenote_clause (rfye_rclause env G) env) ≔
begin
  assume env cs G h; refine Rla_generic_sound cs (rfye_rclause env G) env h
end;
```

It checks the smoke clause, and it rejects both a wrong certificate and an `env` missing an atom.
An atom missing from `env` reifies to an index past its end, whose denotation is not the atom,
so conversion fails. On its own the prototype does not change `rcheck`'s growth (§4), so it is not
in the library.

## 7. Directions

1. **Find the evaluation cost in lambdapi.** The pair "hand-written vs rule-built" in §5 is a
   minimal reproduction (0.62 s vs > 4 GB at n = 256). With it fixed, together with §6, a 256-term
   literal costs 161 MB, and `t_1` would plausibly be within reach.
2. **Native integers (e.g. GMP-backed builtins).** These are not the cause, since the cubic run uses
   only `1/1`. They matter afterwards: `t_1` has tens of thousands of monomials with 50–97-bit
   coefficients, and every product and sum costs on the order of bits² rewrite steps on binary
   ℤ/ℙ, roughly 10⁸–10⁹ steps for the step. The unary ℕ atom indices behind `compN`, `nth` and
   `mergesort`'s `≤` would also become O(1).
3. **Splitting a `la_generic` step.** A chunk of hypotheses is not contradictory, so the chunks
   cannot be smaller `la_generic` steps. Each can prove "these hypotheses imply S ⋈ 0", with the
   normalised partial sum S computed by the translator (Carcara's own `la_generic` checker builds
   these linear combinations), and a final step then combines the few S. This bounds each check
   and suits `--segment-size`, but it does not help while one long literal is already too
   expensive (§3).

## 8. Reproducing

```sh
make -C alethe-lp
scripts/la-generic-scaling.sh 64 128 256        # §3; macOS (top -l, /usr/bin/time -l)
```

The probe files are written to `alethe-lp/proofs/` (git-ignored), where `require open alethe.*`
resolves through `alethe-lp/lambdapi.pkg`.
