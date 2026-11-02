#!/bin/bash

function usage() {
    cat <<-EOF
	Measures how checking alethe.lra's la_generic scales with the length of a sum.

	For each n, writes into alethe-lp/proofs/ a clause with the single literal
	¬ (0 = x₁ ＋ᵣ (x₂ ＋ᵣ … xₙ)) and checks four terms of the la_generic checker:

	    rcheck    rcheck (1 ⸬ □) L, which is what Rla_generic evaluates today
	    hand_rfy  norm_speed (mul (rcoef 1 (rneg_k x)) (rneg_s x) ++ rcombine_s □ □)
	              with the literal x reified by the library's rfy
	    hand      the same term, x reified against a fixed environment (the file
	              defines that reifier, rfye, which the library does not have)
	    rule      norm_speed (rcombine_s (1 ⸬ □) (x ⸬ □)), x as in hand: the rule
	              rewrites in one step to exactly the term of hand

	"rule" and "hand" take the same rewrite steps (lambdapi --debug=q), yet "rule"
	grows like n³ and "hand" stays linear. See alethe-lp/LA_GENERIC_PERFORMANCE.md.

	Each check is killed once lambdapi's memory, as top reports it (compressed
	pages included), passes the cap. macOS only: it relies on top -l and
	/usr/bin/time -l. Build the library first: make -C alethe-lp.

	USAGE:
	    la-generic-scaling.sh [OPTIONS] [N...]      (default N: 64 128 192 256)

	OPTIONS:
	    -h, --help      Show this message.
	    -m <MB>         Memory cap per check (default: 4000).
	EOF
}

set -u

repo="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
out="$repo/alethe-lp/proofs"
cap=4000
sizes=()

while [ $# -gt 0 ]; do
    case "$1" in
        -h | --help) usage; exit 0 ;;
        -m) cap="$2"; shift ;;
        *) sizes+=("$1") ;;
    esac
    shift
done
[ ${#sizes[@]} -eq 0 ] && sizes=(64 128 192 256)
mkdir -p "$out"

# Time and peak memory of `lambdapi check` on $1, killed past $cap MB.
function measure() {
    local f=$1 lp t=0 mb
    (cd "$repo/alethe-lp" && /usr/bin/time -l lambdapi check -v 0 -w "$f" > "$repo/alethe-lp/$f.out" 2>&1) &
    local tp=$!
    sleep 0.3
    lp=$(pgrep -n -f "lambdapi check -v 0 -w $f")
    while [ -n "$lp" ] && kill -0 "$lp" 2> /dev/null; do
        mb=$(top -l 1 -pid "$lp" -stats mem 2> /dev/null | tail -1 | tr -d '+-' |
            awk '/K$/{print int($1/1024)} /M$/{print int($1)} /G$/{print int($1*1024)}')
        if [ -n "$mb" ] && [ "$mb" -gt "$cap" ]; then
            kill -9 "$lp"; wait "$tp" 2> /dev/null
            echo "killed past ${cap} MB after ${t}s"; return
        fi
        sleep 1; t=$((t + 1))
    done
    wait "$tp" 2> /dev/null
    local log="$repo/alethe-lp/$f.out"
    if grep -q '\[31m' "$log"; then
        echo "error, see $log"; return
    fi
    awk '/ real/{t=$1} /maximum resident/{m=$1/1048576} END{printf "%5.2fs %6d MB\n", t, m}' "$log"
}

zero='(lit (Stdlib.Z.0 / Stdlib.Pos.1))'
one='(Stdlib.Z.1 / Stdlib.Pos.1)'
printf "%6s %-8s %s\n" n term "time / peak memory"
for n in "${sizes[@]}"; do
    head="$out/scaling_$n.head"
    {
        echo 'require open alethe.core;'
        echo 'require open alethe.lra;'
        for i in $(seq 1 "$n"); do echo "symbol x$i : τ real;"; done
        s="x$n"
        for i in $(seq $((n - 1)) -1 1); do s="(x$i ＋ᵣ $s)"; done
        echo "symbol s ≔ $s;"
        env=""
        for i in $(seq 1 "$n"); do env="$env x$i ⸬"; done
        echo "symbol env ≔ ($env □);"
        cat <<-'EOF'
		// Reification against a fixed environment: atoms are looked up, never added,
		// and positions count with the successor.
		sequential symbol idx : ℕ → τ real → 𝕃 real → ℕ;
		rule idx $k _ □ ↪ $k
		with idx $k $x ($x ⸬ _) ↪ $k
		with idx $k $x (_ ⸬ $l) ↪ idx ($k +1) $x $l;
		sequential symbol rfye : 𝕃 real → τ real → Expr;
		rule rfye $l ($x ＋ᵣ $y) ↪ EAdd (rfye $l $x) (rfye $l $y)
		with rfye $l (—ᵣ $x) ↪ EOpp (rfye $l $x)
		with rfye _ (lit $k) ↪ ECst $k
		with rfye $l ((lit $k) *ᵣ $x) ↪ EMul $k (rfye $l $x)
		with rfye $l ($x *ᵣ (lit $k)) ↪ EMulr (rfye $l $x) $k
		with rfye $l $x ↪ EAtom (idx _0 $x $l);
		sequential symbol rfye_rlit : 𝕃 real → Prop → RLit;
		rule rfye_rlit $l ($a ≤ᵣ $b) ↪ RLRel RLe (rfye $l $a) (rfye $l $b)
		with rfye_rlit $l (@= real $a $b) ↪ RLRel REq (rfye $l $a) (rfye $l $b)
		with rfye_rlit $l ($p ⇒ ⊥) ↪ RLNeg (rfye_rlit $l $p);
		EOF
        echo "symbol L ≔ rfy_rclause □ ((¬ ($zero = s)) ⸬ □) ₁;"
        echo "symbol x_rfy ≔ rfy_rlit □ (¬ ($zero = s)) ₁;"
        echo "symbol x ≔ rfye_rlit env (¬ ($zero = s));"
    } > "$head"
    for term in rcheck hand_rfy hand rule; do
        f="proofs/scaling_${term}_$n.lp"
        cp "$head" "$repo/alethe-lp/$f"
        case $term in
            # The clause is not a tautology, so the checker answers false.
            rcheck) echo "assert ⊢ rcheck ($one ⸬ □) L ≡ false;" ;;
            hand_rfy) echo "assert ⊢ size (norm_speed (mul (rcoef $one (rneg_k x_rfy)) (rneg_s x_rfy) ++ rcombine_s □ □)) ≡ Stdlib.Nat.$n;" ;;
            hand) echo "assert ⊢ size (norm_speed (mul (rcoef $one (rneg_k x)) (rneg_s x) ++ rcombine_s □ □)) ≡ Stdlib.Nat.$n;" ;;
            rule) echo "assert ⊢ size (norm_speed (rcombine_s ($one ⸬ □) (x ⸬ □))) ≡ Stdlib.Nat.$n;" ;;
        esac >> "$repo/alethe-lp/$f"
        printf "%6s %-8s %s\n" "$n" "$term" "$(measure "$f")"
    done
    rm -f "$head"
done
