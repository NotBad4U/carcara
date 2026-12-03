require open Stdlib.List Stdlib.PropExt Stdlib.ExtraRules Stdlib.Classic Stdlib.Impred;
require open alethe.real;

inductive G: TYPE ≔
| Cst: ℚ → G
| Var: ℕ → ℚ → G
;

opaque symbol rec_G : Π p0: (G → Prop), (Π x0: ℚ, π (p0 (Cst x0))) → (Π x0: ℕ, Π x2: ℚ, π (p0 (Var x0 x2))) → Π x: G, π (p0 x) ≔ ind_G;

constant symbol grp : Set;
rule τ grp ↪ G;

// multiplication by a constant

symbol mul: ℚ → 𝕃 grp → 𝕃 grp;

rule mul $k ((Cst $l) ⸬ $xs) ↪ Cst ($k *𝕢 $l) ⸬ (mul $k $xs)
with mul $k ((Var $i $l) ⸬ $xs) ↪ Var $i ($k *𝕢 $l) ⸬ (mul $k $xs)
with mul _ □ ↪ □;

// opposite

symbol opp ≔ mul (—𝕢 1⫽1);


/* evaluation of an arithmetic expression wrt a list of values for variables
variables with indexes not in the list are interpreted by 0 */

symbol nth ≔ nth zero;

symbol val_grp: τ grp → 𝕃 real → τ real;
rule val_grp (Cst $k) _ ↪ lit $k
with val_grp (Var $i $k) $l ↪ ((nth $l $i) *ᵣ lit $k)
;

symbol val: τ(list grp × list real) → τ real;

rule val (□ ‚ _) ↪ zero
with val (($x ⸬ $xs) ‚ $l) ↪ (val_grp $x $l) ＋ᵣ (val ($xs ‚ $l));

symbol va l x ≔ val (x ‚ l);

// some useful type (use inductive instead?)

constant symbol R : TYPE;
constant symbol Index : ℕ → R;
constant symbol New : ℕ → R;

symbol case [a] : R → (ℕ → τ a) → (ℕ → τ a) → τ a;

rule case (Index $i) $f _ ↪ $f $i
with case (New $i) _ $g ↪ $g $i;

/* index of a value in a list: returns New if the value is not
definitionally equivalent to some element of the list */

sequential symbol index: ℕ → Π [a], τ a → τ(list a) → R;

rule index $k _ □ ↪ New $k
with index $k $x ($x ⸬ _) ↪ Index $k
with index $k $x ($y ⸬ $l) ↪ index ($k Stdlib.Nat.+ Stdlib.Nat._1) $x $l;

// The syntax of a linear real term, over atoms numbered in an environment.

inductive Expr: TYPE ≔
| EAdd: Expr → Expr → Expr
| EOpp: Expr → Expr
| ECst: ℚ → Expr
| EMul: ℚ → Expr → Expr    // lit k *ᵣ e
| EMulr: Expr → ℚ → Expr   // e *ᵣ lit k
| EAtom: ℕ → Expr
;

constant symbol expr : Set;
rule τ expr ↪ Expr;

symbol denote: Expr → 𝕃 real → τ real;
rule denote (EAdd $a $b) $l ↪ denote $a $l ＋ᵣ denote $b $l
with denote (EOpp $a) $l ↪ —ᵣ (denote $a $l)
with denote (ECst $k) _ ↪ lit $k
with denote (EMul $k $a) $l ↪ lit $k *ᵣ denote $a $l
with denote (EMulr $a $k) $l ↪ denote $a $l *ᵣ lit $k
with denote (EAtom $i) $l ↪ nth $l $i;

/* reification: given a Lambdapi term x of type τ real, compute its syntax e
and the list l of its atoms, so that denote e l is x again by computation.
Subtraction needs no rule: x −ᵣ y unfolds to x ＋ᵣ —ᵣ y. WARNING: rfy is
sequential. */

sequential symbol rfy: τ(list real) → τ real → τ(expr × list real);

// addition
rule rfy $l ($x ＋ᵣ $y) ↪
  let x ≔ rfy $l $x in let y ≔ rfy (x ₂) $y in EAdd (x ₁) (y ₁) ‚ (y ₂)

// opposite
with rfy $l (—ᵣ $x) ↪ let x ≔ rfy $l $x in EOpp (x ₁) ‚ (x ₂)

// constants
with rfy $l (lit $k) ↪ ECst $k ‚ $l

// multiplication by a constant
with rfy $l ((lit $k) *ᵣ $x) ↪ let x ≔ rfy $l $x in EMul $k (x ₁) ‚ (x ₂)
with rfy $l ($x *ᵣ (lit $k)) ↪ let x ≔ rfy $l $x in EMulr (x ₁) $k ‚ (x ₂)

//other cases are abstracted by a variable
with rfy $l $x ↪
  case (index _0 $x $l) (λ i, EAtom i ‚ $l) (λ i, EAtom i ‚ ($l ++ ($x ⸬ □)))
;

symbol reify ≔ rfy □;

symbol lin: Expr → 𝕃 grp;
rule lin (EAdd $a $b) ↪ lin $a ++ lin $b
with lin (EOpp $a) ↪ opp (lin $a)
with lin (ECst $k) ↪ Cst $k ⸬ □
with lin (EMul $k $a) ↪ mul $k (lin $a)
with lin (EMulr $a $k) ↪ mul $k (lin $a)
with lin (EAtom $i) ↪ Var $i 1⫽1 ⸬ □;

symbol compN : ℕ → ℕ → Comp;

rule compN _0 _0 ↪ Eq
with compN _0 (_ +1) ↪ Lt
with compN (_ +1) _0 ↪ Gt
with compN ($x +1) ($y +1) ↪ compN $x $y;

symbol leG : τ grp → τ grp → 𝔹;
rule leG (Cst _) _ ↪ true
with leG (Var _ _) (Cst _) ↪ false
with leG (Var $i _) (Var $j _) ↪ $i Stdlib.Nat.≤ $j;

opaque symbol ++_eq_+ l x y : π (val ((x ++ y) ‚ l) = val (x ‚ l) ＋ᵣ val (y ‚ l)) ≔
begin
assume l;
induction
{ assume y; symmetry; refine add_zero_l (val (y ‚ l)) }
{
  assume x xs ih y;
  change π (val_grp x l ＋ᵣ val ((xs ++ y) ‚ l) = (val_grp x l ＋ᵣ val (xs ‚ l)) ＋ᵣ val (y ‚ l));
  rewrite ih y;
  symmetry; refine add_assoc (val_grp x l) (val (xs ‚ l)) (val (y ‚ l))
}
end;

opaque symbol compN_correct x y : π (compN x y = Eq ⇒ x = y) ≔
begin
induction
{ induction
  {assume h; reflexivity}
  {assume y hy h; apply ⊥ₑ; apply Lt≠Eq h}
}
{ assume x hx; induction
  {assume h; apply ⊥ₑ; apply Gt≠Eq h}
  {assume y hy h; apply feq (+1); apply hx y h }
}
end;

opaque symbol split_correct l g : π (val ((split g ₁) ‚ l) ＋ᵣ val ((split g ₂) ‚ l) = val (g ‚ l)) ≔
begin
  assume l;
  refine ind_𝕃2 (λ g, val ((split g ₁) ‚ l) ＋ᵣ val ((split g ₂) ‚ l) = val (g ‚ l)) _ _ _
  { refine add_zero_l zero }
  { assume x; refine add_zero_r (val ((x ⸬ □) ‚ l)) }
  { assume x y g ih;
    change π ((val_grp x l ＋ᵣ val ((split g ₁) ‚ l)) ＋ᵣ (val_grp y l ＋ᵣ val ((split g ₂) ‚ l))
              = val_grp x l ＋ᵣ (val_grp y l ＋ᵣ val (g ‚ l)));
    rewrite left ih;
    rewrite add_assoc (val_grp x l) (val ((split g ₁) ‚ l)) (val_grp y l ＋ᵣ val ((split g ₂) ‚ l));
    rewrite add_left_comm (val ((split g ₁) ‚ l)) (val_grp y l) (val ((split g ₂) ‚ l));
    reflexivity }
end;

opaque symbol merge_correct l (le : τ grp → τ grp → 𝔹) g1 g2 :
  π (val ((merge le g1 g2) ‚ l) = val (g1 ‚ l) ＋ᵣ val (g2 ‚ l)) ≔
begin
  assume l le;
  induction
  { assume g2; symmetry; refine add_zero_l (val (g2 ‚ l)) }
  { assume x xs ih;
    induction
    { symmetry; refine add_zero_r (val ((x ⸬ xs) ‚ l)) }
    { assume y ys ih2;
      // whichever monomial comes first
      refine ind_𝔹 (λ b, val ((if b (x ⸬ merge le xs (y ⸬ ys)) (y ⸬ merge le (x ⸬ xs) ys)) ‚ l)
                         = val ((x ⸬ xs) ‚ l) ＋ᵣ val ((y ⸬ ys) ‚ l)) _ _ (le x y)
      { change π (val_grp x l ＋ᵣ val ((merge le xs (y ⸬ ys)) ‚ l)
                  = (val_grp x l ＋ᵣ val (xs ‚ l)) ＋ᵣ val ((y ⸬ ys) ‚ l));
        rewrite ih (y ⸬ ys);
        symmetry; refine add_assoc (val_grp x l) (val (xs ‚ l)) (val ((y ⸬ ys) ‚ l)) }
      { change π (val_grp y l ＋ᵣ val ((merge le (x ⸬ xs) ys) ‚ l)
                  = val ((x ⸬ xs) ‚ l) ＋ᵣ (val_grp y l ＋ᵣ val (ys ‚ l)));
        rewrite ih2;
        refine add_left_comm (val_grp y l) (val ((x ⸬ xs) ‚ l)) (val (ys ‚ l)) } } }
end;

opaque symbol mergesort_correct l (le : τ grp → τ grp → 𝔹) g :
  π (val ((mergesort le g) ‚ l) = val (g ‚ l)) ≔
begin
  assume l le;
  refine ind_𝕃_size (λ g, val ((mergesort le g) ‚ l) = val (g ‚ l)) _;
  refine case_𝕃2
    (λ g, (`∀ g' : τ (list grp), istrue (size g' Stdlib.Nat.< size g)
             ⇒ val ((mergesort le g') ‚ l) = val (g' ‚ l))
          ⇒ val ((mergesort le g) ‚ l) = val (g ‚ l)) _ _ _
  { assume rec; reflexivity }
  { assume x rec; reflexivity }
  { assume x y g rec;
    change π (val ((merge le (mergesort le (x ⸬ (split g ₁))) (mergesort le (y ⸬ (split g ₂)))) ‚ l)
              = val ((x ⸬ y ⸬ g) ‚ l));
    rewrite merge_correct l le (mergesort le (x ⸬ (split g ₁))) (mergesort le (y ⸬ (split g ₂)));
    rewrite rec (x ⸬ (split g ₁)) (size_split1 g);
    rewrite rec (y ⸬ (split g ₂)) (size_split2 g);
    refine split_correct l (x ⸬ y ⸬ g) }
end;

symbol collect_from : τ grp → 𝕃 grp → 𝕃 grp;
rule collect_from $x □ ↪ $x ⸬ □
with collect_from (Cst $c1) (Cst $c2 ⸬ $l) ↪ collect_from (Cst ($c1 𝕢+ $c2)) $l
with collect_from (Cst $c) (Var $j $k ⸬ $l) ↪ Cst $c ⸬ collect_from (Var $j $k) $l
with collect_from (Var $i $k) (Cst $c ⸬ $l) ↪ Var $i $k ⸬ collect_from (Cst $c) $l
with collect_from (Var $i $k1) (Var $j $k2 ⸬ $l) ↪
    case_Comp (compN $i $j)
        (collect_from (Var $i ($k1 𝕢+ $k2)) $l)
        (Var $i $k1 ⸬ collect_from (Var $j $k2) $l)
        (Var $i $k1 ⸬ collect_from (Var $j $k2) $l);

symbol collect : 𝕃 grp → 𝕃 grp;
rule collect □ ↪ □
with collect ($x ⸬ $l) ↪ collect_from $x $l;

opaque symbol collect_from_correct l g x : π (val ((collect_from x g) ‚ l) = val_grp x l ＋ᵣ val (g ‚ l)) ≔
begin
  assume l;
  induction
  { assume x; reflexivity }
  { induction
    // the next monomial is a constant
    { assume c2 g ih;
      induction
      { assume c1;
        change π (val ((collect_from (Cst (c1 𝕢+ c2)) g) ‚ l) = lit c1 ＋ᵣ (lit c2 ＋ᵣ val (g ‚ l)));
        rewrite ih (Cst (c1 𝕢+ c2));
        change π (lit (c1 𝕢+ c2) ＋ᵣ val (g ‚ l) = lit c1 ＋ᵣ (lit c2 ＋ᵣ val (g ‚ l)));
        rewrite lit_add c1 c2; refine add_assoc (lit c1) (lit c2) (val (g ‚ l)) }
      { assume i k;
        change π (val_grp (Var i k) l ＋ᵣ val ((collect_from (Cst c2) g) ‚ l)
                  = val_grp (Var i k) l ＋ᵣ val (((Cst c2) ⸬ g) ‚ l));
        rewrite ih (Cst c2); reflexivity } }
    // the next monomial is a variable
    { assume j k2 g ih;
      induction
      { assume c;
        change π (lit c ＋ᵣ val ((collect_from (Var j k2) g) ‚ l) = lit c ＋ᵣ val (((Var j k2) ⸬ g) ‚ l));
        rewrite ih (Var j k2); reflexivity }
      { assume i k1;
        refine ind_Comp (λ u, compN i j = u ⇒ val ((case_Comp u (collect_from (Var i (k1 𝕢+ k2)) g) (Var i k1 ⸬ collect_from (Var j k2) g) (Var i k1 ⸬ collect_from (Var j k2) g)) ‚ l) = val_grp (Var i k1) l ＋ᵣ val (((Var j k2) ⸬ g) ‚ l)) _ _ _ (compN i j) _
        // same variable
        { assume heq; rewrite compN_correct i j heq;
          change π (val ((collect_from (Var j (k1 𝕢+ k2)) g) ‚ l)
                    = (nth l j *ᵣ lit k1) ＋ᵣ ((nth l j *ᵣ lit k2) ＋ᵣ val (g ‚ l)));
          rewrite ih (Var j (k1 𝕢+ k2));
          change π ((nth l j *ᵣ lit (k1 𝕢+ k2)) ＋ᵣ val (g ‚ l)
                    = (nth l j *ᵣ lit k1) ＋ᵣ ((nth l j *ᵣ lit k2) ＋ᵣ val (g ‚ l)));
          rewrite lit_add k1 k2; rewrite mul_distr_l (nth l j) (lit k1) (lit k2);
          refine add_assoc (nth l j *ᵣ lit k1) (nth l j *ᵣ lit k2) (val (g ‚ l)) }
        { assume h;
          change π (val_grp (Var i k1) l ＋ᵣ val ((collect_from (Var j k2) g) ‚ l)
                    = val_grp (Var i k1) l ＋ᵣ val (((Var j k2) ⸬ g) ‚ l));
          rewrite ih (Var j k2); reflexivity }
        { assume h;
          change π (val_grp (Var i k1) l ＋ᵣ val ((collect_from (Var j k2) g) ‚ l)
                    = val_grp (Var i k1) l ＋ᵣ val (((Var j k2) ⸬ g) ‚ l));
          rewrite ih (Var j k2); reflexivity }
        { reflexivity } } } }
end;

opaque symbol collect_correct l g : π (val ((collect g) ‚ l) = val (g ‚ l)) ≔
begin
  assume l;
  induction
  { reflexivity }
  { assume x g ih; refine collect_from_correct l g x }
end;

symbol remove0 : τ(list grp) → τ(list grp);

rule remove0 □ ↪ □
with remove0 (Cst (cl (0 ‚ _)) ⸬ $l) ↪ remove0 $l
with remove0 (Cst (cl (Zpos $n ‚ $d)) ⸬ $l) ↪ Cst (cl (Zpos $n ‚ $d)) ⸬ remove0 $l
with remove0 (Cst (cl (Zneg $n ‚ $d)) ⸬ $l) ↪ Cst (cl (Zneg $n ‚ $d)) ⸬ remove0 $l
with remove0 (Var _ (cl (0 ‚ _)) ⸬ $l) ↪ remove0 $l
with remove0 (Var $i (cl (Zpos $n ‚ $d)) ⸬ $l) ↪ Var $i (cl (Zpos $n ‚ $d)) ⸬ remove0 $l
with remove0 (Var $i (cl (Zneg $n ‚ $d)) ⸬ $l) ↪ Var $i (cl (Zneg $n ‚ $d)) ⸬ remove0 $l
;

// remove0 on a cons, by cases on the monomial's coefficient
opaque symbol remove0_cons l g xs : π (val ((remove0 (g ⸬ xs)) ‚ l) = val_grp g l ＋ᵣ val ((remove0 xs) ‚ l)) ≔
begin
  assume l;
  induction
  // Cst k
  { induction; induction; induction
    { assume d xs;
      change π (val ((remove0 xs) ‚ l) = lit (cl (0 ‚ d)) ＋ᵣ val ((remove0 xs) ‚ l));
      rewrite lit_zero d; symmetry; refine add_zero_l (val ((remove0 xs) ‚ l)) }
    { assume p d xs; reflexivity }
    { assume p d xs; reflexivity } }
  // Var i k
  { assume i; induction; induction; induction
    { assume d xs;
      change π (val ((remove0 xs) ‚ l) = (nth l i *ᵣ lit (cl (0 ‚ d))) ＋ᵣ val ((remove0 xs) ‚ l));
      rewrite lit_zero d; rewrite mul_zero_r (nth l i);
      symmetry; refine add_zero_l (val ((remove0 xs) ‚ l)) }
    { assume p d xs; reflexivity }
    { assume p d xs; reflexivity } }
end;

opaque symbol remove0_correct l gs : π (val ((remove0 gs) ‚ l) = val (gs ‚ l)) ≔
begin
  assume l;
  induction
  { reflexivity }
  { assume g xs ih; rewrite remove0_cons l g xs; rewrite ih; reflexivity }
end;

symbol norm_speed x ≔ remove0 (collect (mergesort leG x));

symbol varmax : 𝕃 grp → ℕ;

rule varmax ((Cst _) ⸬ $xs) ↪ (varmax $xs)
with varmax ((Var $k _) ⸬ $xs) ↪ max $k (varmax $xs)
with varmax □ ↪ _0;

opaque symbol eq_trans [a] (x y z:τ a) : π(x = y ⇒ y = z ⇒ x = z) ≔
begin
assume a x y z xy yz; rewrite xy; refine yz
end;

opaque symbol norm_correct (x: 𝕃 grp) l : π(val((norm_speed x) ‚ l) = val(x ‚ l)) ≔
begin
  assume x l;
  change π (val ((remove0 (collect (mergesort leG x))) ‚ l) = val (x ‚ l));
  rewrite remove0_correct l (collect (mergesort leG x));
  rewrite collect_correct l (mergesort leG x);
  refine mergesort_correct l leG x
end;

opaque symbol mul_correct l k g : π (val ((mul k g) ‚ l) = lit k *ᵣ val (g ‚ l)) ≔
begin
  assume l k;
  induction
  { symmetry; refine mul_zero_r (lit k) }
  { induction
    { assume c xs ih;
      change π (lit (k *𝕢 c) ＋ᵣ val ((mul k xs) ‚ l) = lit k *ᵣ (lit c ＋ᵣ val (xs ‚ l)));
      rewrite ih; rewrite lit_mul k c;
      symmetry; refine mul_distr_l (lit k) (lit c) (val (xs ‚ l)) }
    { assume i c xs ih;
      change π ((nth l i *ᵣ lit (k *𝕢 c)) ＋ᵣ val ((mul k xs) ‚ l)
                = lit k *ᵣ ((nth l i *ᵣ lit c) ＋ᵣ val (xs ‚ l)));
      rewrite ih; rewrite lit_mul k c;
      rewrite mul_distr_l (lit k) (nth l i *ᵣ lit c) (val (xs ‚ l));
      rewrite mul_com (lit k) (lit c); rewrite left mul_assoc (nth l i) (lit c) (lit k);
      rewrite mul_com (lit k) (nth l i *ᵣ lit c); reflexivity } }
end;

opaque symbol lin_correct l e : π (val ((lin e) ‚ l) = denote e l) ≔
begin
  assume l;
  induction
  // EAdd
  { assume a ha b hb;
    change π (val ((lin a ++ lin b) ‚ l) = denote a l ＋ᵣ denote b l);
    rewrite ++_eq_+ l (lin a) (lin b); rewrite ha; rewrite hb; reflexivity }
  // EOpp
  { assume a ha;
    change π (val ((mul (—𝕢 1⫽1) (lin a)) ‚ l) = —ᵣ denote a l);
    rewrite mul_correct l (—𝕢 1⫽1) (lin a); rewrite ha; rewrite lit_opp_one;
    rewrite neg_mul one (denote a l); rewrite mul_one_l (denote a l); reflexivity }
  // ECst
  { assume k; refine add_zero_r (lit k) }
  // EMul
  { assume k a ha;
    change π (val ((mul k (lin a)) ‚ l) = lit k *ᵣ denote a l);
    rewrite mul_correct l k (lin a); rewrite ha; reflexivity }
  // EMulr
  { assume a ha k;
    change π (val ((mul k (lin a)) ‚ l) = denote a l *ᵣ lit k);
    rewrite mul_correct l k (lin a); rewrite ha; refine mul_com (lit k) (denote a l) }
  // EAtom
  { assume i;
    change π ((nth l i *ᵣ lit 1⫽1) ＋ᵣ zero = nth l i);
    rewrite add_zero_r (nth l i *ᵣ lit 1⫽1); rewrite lit_one; refine mul_one_r (nth l i) }
end;

opaque symbol reflect e l x : π (denote e l = x) → π (x = val ((norm_speed (lin e)) ‚ l)) ≔
begin
  assume e l x h;
  rewrite norm_correct (lin e) l; rewrite lin_correct l e; symmetry; refine h
end;


symbol l1 x y : π(((lit 2 *ᵣ x) ＋ᵣ y) −ᵣ ((lit 2 *ᵣ x) ＋ᵣ y) ≠ lit 1⫽1) ≔
begin
  assume x y;
  have h : π (((lit 2 *ᵣ x) ＋ᵣ y) −ᵣ ((lit 2 *ᵣ x) ＋ᵣ y) = zero)
  { refine reflect (reify (((lit 2 *ᵣ x) ＋ᵣ y) −ᵣ ((lit 2 *ᵣ x) ＋ᵣ y)) ₁)
                   (reify (((lit 2 *ᵣ x) ＋ᵣ y) −ᵣ ((lit 2 *ᵣ x) ＋ᵣ y)) ₂) _ _;
    reflexivity };
  assume e; refine one≠zero _; rewrite left lit_one; rewrite left e; refine h
end;

opaque symbol lt_imp_le x y : π (x <ᵣ y) → π (x ≤ᵣ y) ≔
begin
  assume x y h; refine ∨ₑ (le_total x y) (λ g, g) (λ g, ⊥ₑ (h g))
end;

opaque symbol pos_ne_zero c : π (zero <ᵣ c) → π (c ≠ zero) ≔
begin
  assume c h e; refine h _; rewrite e; refine le_refl zero
end;

opaque symbol inv_pos c : π (zero <ᵣ c) → π (zero <ᵣ c ⁻¹) ≔
begin
  assume c hc h; refine not_one_le_zero _;
  rewrite left mul_inv_r c (pos_ne_zero c hc); rewrite left mul_zero_r c;
  refine mul_monotone c (c ⁻¹) zero (lt_imp_le zero c hc) h
end;

opaque symbol opp_pos x : π (x <ᵣ zero) → π (zero <ᵣ —ᵣ x) ≔
begin
  assume x hx h; refine hx _;
  rewrite left opp_opp x; rewrite left opp_zero; refine opp_le (—ᵣ x) zero h
end;

// —ᵣ reverses ≤ᵣ, as an equation
opaque symbol opp_le_eq x y : π ((—ᵣ x ≤ᵣ —ᵣ y) = (y ≤ᵣ x)) ≔
begin
  assume x y; refine propExt _ _ _ (opp_le y x);
  assume h; rewrite left opp_opp x; rewrite left opp_opp y; refine opp_le (—ᵣ x) (—ᵣ y) h
end;

// scaling by c > 0 preserves ≤ᵣ
opaque symbol mul_le_eq c : π (zero <ᵣ c) → Π a b, π ((a ≤ᵣ b) = (c *ᵣ a ≤ᵣ c *ᵣ b)) ≔
begin
  assume c hc a b;
  refine propExt _ _ (mul_monotone c a b (lt_imp_le zero c hc)) _;
  assume h;
  rewrite left .[X in X ≤ᵣ _] inv_mul_cancel_l c a (pos_ne_zero c hc);
  rewrite left .[X in _ ≤ᵣ X] inv_mul_cancel_l c b (pos_ne_zero c hc);
  refine mul_monotone (c ⁻¹) (c *ᵣ a) (c *ᵣ b) (lt_imp_le zero (c ⁻¹) (inv_pos c hc)) h
end;

// scaling by c < 0 reverses ≤ᵣ
opaque symbol mul_neg_le_eq c : π (c <ᵣ zero) → Π a b, π ((a ≤ᵣ b) = (c *ᵣ b ≤ᵣ c *ᵣ a)) ≔
begin
  assume c hc a b;
  rewrite mul_le_eq (—ᵣ c) (opp_pos c hc) a b;
  rewrite neg_mul c a; rewrite neg_mul c b;
  refine opp_le_eq (c *ᵣ a) (c *ᵣ b)
end;

// Step 1 of la_generic: negating a literal
opaque symbol Rlt_not_ge n m : π ((n <ᵣ m) = ¬ (n ≥ᵣ m)) ≔
begin
  assume n m; reflexivity
end;

opaque symbol Rle_not_gt n m : π ((n ≤ᵣ m) = ¬ (n >ᵣ m)) ≔
begin
  assume n m; symmetry; refine ¬¬ₑ_eq (n ≤ᵣ m)
end;

opaque symbol Rge_not_lt n m : π ((n ≥ᵣ m) = ¬ (n <ᵣ m)) ≔
begin
  assume n m; symmetry; refine ¬¬ₑ_eq (m ≤ᵣ n)
end;

opaque symbol Rgt_not_le n m : π ((n >ᵣ m) = ¬ (n ≤ᵣ m)) ≔
begin
  assume n m; reflexivity
end;

// Normalising < and ≤ into > and ≥
opaque symbol Rinv_lt_eq a b : π ((a <ᵣ b) = (—ᵣ a >ᵣ —ᵣ b)) ≔
begin
  assume a b; change π (¬ (b ≤ᵣ a) = ¬ (—ᵣ a ≤ᵣ —ᵣ b)); rewrite opp_le_eq a b; reflexivity
end;

opaque symbol Rinv_le_eq a b : π ((a ≤ᵣ b) = (—ᵣ a ≥ᵣ —ᵣ b)) ≔
begin
  assume a b; symmetry; refine opp_le_eq b a
end;

// Moving everything to the left-hand side
opaque symbol R_diff_eq_zero_eq a b : π ((a = b) = (a −ᵣ b = zero)) ≔
begin
  assume a b; refine propExt _ _ _ _
  { assume h; rewrite h; refine add_opp_r b }
  { assume h; rewrite left opp_opp b; refine eq_opp_of_add_zero a (—ᵣ b) h }
end;

opaque symbol R_diff_geq_zero_eq a b : π ((a ≥ᵣ b) = (a −ᵣ b ≥ᵣ zero)) ≔
begin
  assume a b; refine propExt _ _ (sub_nonneg_of_le b a) (le_of_sub_nonneg b a)
end;

opaque symbol R_diff_gt_zero_eq a b : π ((a >ᵣ b) = (a −ᵣ b >ᵣ zero)) ≔
begin
  assume a b; change π (¬ (a ≤ᵣ b) = ¬ (a −ᵣ b ≤ᵣ zero));
  have e : π ((a ≤ᵣ b) = (a −ᵣ b ≤ᵣ zero))
  { refine propExt _ _ _ (le_of_sub_nonpos b a);
    assume h; rewrite left add_opp_r b; refine add_le_mono_r (—ᵣ b) a b h };
  rewrite e; reflexivity
end;

// Scaling a literal by the la_generic coefficient c
opaque symbol Rmult_eq_compat_eq c a b : π (c ≠ zero) → π ((¬ (a = b)) = ¬ (c *ᵣ a = c *ᵣ b)) ≔
begin
  assume c a b hc; apply feq (¬); refine propExt _ _ _ (mul_cancel_l c a b hc);
  assume h; rewrite h; reflexivity
end;

opaque symbol Rmult_gt_compat_eq c a b : π (zero <ᵣ c) → π (¬ (a >ᵣ b) = ¬ (c *ᵣ a >ᵣ c *ᵣ b)) ≔
begin
  assume c a b hc; change π (¬ ¬ (a ≤ᵣ b) = ¬ ¬ (c *ᵣ a ≤ᵣ c *ᵣ b));
  rewrite mul_le_eq c hc a b; reflexivity
end;

opaque symbol Rmult_ge_compat_eq c a b : π (zero <ᵣ c) → π (¬ (a ≥ᵣ b) = ¬ (c *ᵣ a ≥ᵣ c *ᵣ b)) ≔
begin
  assume c a b hc; change π (¬ (b ≤ᵣ a) = ¬ (c *ᵣ b ≤ᵣ c *ᵣ a));
  rewrite mul_le_eq c hc b a; reflexivity
end;

// Side conditions of the scaling lemmas for a literal n / d: the hypothesis
// on the integer n computes to ⊤ for a positive (resp. nonzero) numeral.
opaque symbol of_pos_pos p : π (zero <ᵣ of_pos p) ≔
begin
  assume p h; refine not_one_le_zero (le_tr one (of_pos p) zero (one_le_of_pos p) h)
end;

opaque symbol mul_pos a b : π (zero <ᵣ a) → π (zero <ᵣ b) → π (zero <ᵣ a *ᵣ b) ≔
begin
  assume a b ha hb h; refine hb _;
  have e : π (a *ᵣ b = zero)
  { refine le_antisymmetric (a *ᵣ b) zero h
      (mul_nonneg a b (lt_imp_le zero a ha) (lt_imp_le zero b hb)) };
  rewrite left inv_mul_cancel_l a b (pos_ne_zero a ha); rewrite e; rewrite mul_zero_r (a ⁻¹);
  refine le_refl zero
end;

opaque symbol lit_pos n d : π (0 < n) → π (zero <ᵣ lit (n / d)) ≔
begin
  induction
  { assume d h; refine ⊥ₑ h }
  { assume p d h; rewrite lit_def;
    refine mul_pos (of_pos p) ((of_pos d) ⁻¹) (of_pos_pos p) (inv_pos (of_pos d) (of_pos_pos d)) }
  { assume p d h; refine ⊥ₑ h }
end;

opaque symbol of_int_ne_zero n : π (istrue (not (isEq (n ≐ 0)))) → π (of_int n ≠ zero) ≔
begin
  induction
  { assume h; refine ⊥ₑ h }
  { assume p h; refine of_pos≠zero p }
  { assume p h; change π ((—ᵣ (of_pos p) = zero) ⇒ ⊥); assume e; refine of_pos≠zero p _;
    rewrite left opp_opp (of_pos p); rewrite e; refine opp_zero }
end;

opaque symbol lit_ne_zero n d : π (istrue (not (isEq (n ≐ 0)))) → π (lit (n / d) ≠ zero) ≔
begin
  assume n d hn; rewrite lit_def; assume e;
  refine of_int_ne_zero n hn _;
  rewrite left mul_inv_cancel (of_pos d) (of_int n) (of_pos≠zero d);
  rewrite left mul_zero_r (of_pos d); rewrite left e; reflexivity
end;

// Summing the scaled literals
opaque symbol Rsum_geq_s a b c d : π (a ≥ᵣ b) → π (c ≥ᵣ d) → π (a ＋ᵣ c ≥ᵣ b ＋ᵣ d) ≔
begin
  assume a b c d hab hcd; refine add_le_mono b a d c hab hcd
end;

opaque symbol Rsum_gt_ge a b c d : π (a >ᵣ b) → π (c ≥ᵣ d) → π (a ＋ᵣ c >ᵣ b ＋ᵣ d) ≔
begin
  assume a b c d hab hcd h; refine hab (add_le_cancel_l c a b _);
  rewrite add_com c a; rewrite add_com c b;
  refine le_tr (a ＋ᵣ c) (b ＋ᵣ d) (b ＋ᵣ c) h (add_monotone b d c hcd)
end;

opaque symbol Rsum_ge_gt a b c d : π (a ≥ᵣ b) → π (c >ᵣ d) → π (a ＋ᵣ c >ᵣ b ＋ᵣ d) ≔
begin
  assume a b c d hab hcd; rewrite add_com a c; rewrite add_com b d; refine Rsum_gt_ge c d a b hcd hab
end;

opaque symbol Rsum_gt_gt a b c d : π (a >ᵣ b) → π (c >ᵣ d) → π (a ＋ᵣ c >ᵣ b ＋ᵣ d) ≔
begin
  assume a b c d hab hcd; refine Rsum_gt_ge a b c d hab (lt_imp_le d c hcd)
end;

/* ------------------------------------------------------------------------
   la_generic, the tail. The script rules/lra.rs generates keeps `zero` on
   the right of every scaled literal, sums them into `l ⋈ zero`, rewrites `l`
   into its normal form with `reflect (reify l ₁) (reify l ₂) l (eq_refl l)` --
   the premise holds by computation on the concrete `l`, so no lemma reduces
   `rfy` on a variable -- and closes by deciding the sign of that normal form
   by computation: over the reals `≤ᵣ` does not compute, so the `refine ⊤ᵢ`
   that closes `l < r` on ℤ in lia.lp has no counterpart here.
   ------------------------------------------------------------------------ */

// Scaling, with `zero` kept on the right-hand side.
opaque symbol Rmult_eq_compat_zero_eq c a : π (c ≠ zero) → π ((¬ (a = zero)) = ¬ (c *ᵣ a = zero)) ≔
begin
  assume c a hc; rewrite Rmult_eq_compat_eq c a zero hc; rewrite mul_zero_r c; reflexivity
end;

opaque symbol Rmult_ge_compat_zero_eq c a : π (zero <ᵣ c) → π (¬ (a ≥ᵣ zero) = ¬ (c *ᵣ a ≥ᵣ zero)) ≔
begin
  assume c a hc; rewrite Rmult_ge_compat_eq c a zero hc; rewrite mul_zero_r c; reflexivity
end;

opaque symbol Rmult_gt_compat_zero_eq c a : π (zero <ᵣ c) → π (¬ (a >ᵣ zero) = ¬ (c *ᵣ a >ᵣ zero)) ≔
begin
  assume c a hc; rewrite Rmult_gt_compat_eq c a zero hc; rewrite mul_zero_r c; reflexivity
end;

// An equality literal, weakened to the inequality the sum needs.
opaque symbol R_eq_ge a : π (a = zero) → π (a ≥ᵣ zero) ≔
begin
  assume a h; rewrite h; refine le_reflexive zero
end;

// Summing, with `zero` kept on the right-hand side.
opaque symbol Rsum0_ge_ge a c : π (a ≥ᵣ zero) → π (c ≥ᵣ zero) → π (a ＋ᵣ c ≥ᵣ zero) ≔
begin
  assume a c ha hc;
  refine le_tr zero (zero ＋ᵣ zero) (a ＋ᵣ c) _ (Rsum_geq_s a zero c zero ha hc);
  rewrite add_zero_r zero; refine le_reflexive zero
end;

opaque symbol Rsum0_gt_ge a c : π (a >ᵣ zero) → π (c ≥ᵣ zero) → π (a ＋ᵣ c >ᵣ zero) ≔
begin
  assume a c ha hc h; refine Rsum_gt_ge a zero c zero ha hc _; rewrite add_zero_r zero; refine h
end;

opaque symbol Rsum0_ge_gt a c : π (a ≥ᵣ zero) → π (c >ᵣ zero) → π (a ＋ᵣ c >ᵣ zero) ≔
begin
  assume a c ha hc h; refine Rsum_ge_gt a zero c zero ha hc _; rewrite add_zero_r zero; refine h
end;

opaque symbol Rsum0_gt_gt a c : π (a >ᵣ zero) → π (c >ᵣ zero) → π (a ＋ᵣ c >ᵣ zero) ≔
begin
  assume a c ha hc h; refine Rsum_gt_gt a zero c zero ha hc _; rewrite add_zero_r zero; refine h
end;

// The summed literal against its own negation.
opaque symbol Rge_lt_absurd l : π (l <ᵣ zero) → π (l ≥ᵣ zero) → π ⊥ ≔
begin
  assume l h g; refine h g
end;

opaque symbol Rgt_le_absurd l : π (l ≤ᵣ zero) → π (l >ᵣ zero) → π ⊥ ≔
begin
  assume l h g; refine g h
end;

// The sign of a normal form that is one constant, or nothing at all. No
// catch-all: a sequential one would also fire on a neutral term.
symbol cst_neg : 𝕃 grp → 𝔹;
rule cst_neg □ ↪ false
with cst_neg (_ ⸬ (_ ⸬ _)) ↪ false
with cst_neg (Var _ _ ⸬ □) ↪ false
with cst_neg (Cst (cl (Z0 ‚ _)) ⸬ □) ↪ false
with cst_neg (Cst (cl (Zpos _ ‚ _)) ⸬ □) ↪ false
with cst_neg (Cst (cl (Zneg _ ‚ _)) ⸬ □) ↪ true;

symbol cst_nonpos : 𝕃 grp → 𝔹;
rule cst_nonpos □ ↪ true
with cst_nonpos (_ ⸬ (_ ⸬ _)) ↪ false
with cst_nonpos (Var _ _ ⸬ □) ↪ false
with cst_nonpos (Cst (cl (Z0 ‚ _)) ⸬ □) ↪ true
with cst_nonpos (Cst (cl (Zpos _ ‚ _)) ⸬ □) ↪ false
with cst_nonpos (Cst (cl (Zneg _ ‚ _)) ⸬ □) ↪ true;

opaque symbol lit_neg_lt_zero p d : π (lit (Zneg p / d) <ᵣ zero) ≔
begin
  assume p d h;
  refine lit_pos (Zpos p) d ⊤ᵢ _;
  have e : π (lit (Zpos p / d) = —ᵣ lit (Zneg p / d))
  { rewrite lit_def (Zpos p / d); rewrite lit_def (Zneg p / d);
    change π (of_pos p *ᵣ (of_pos d) ⁻¹ = —ᵣ ((—ᵣ of_pos p) *ᵣ (of_pos d) ⁻¹));
    rewrite neg_mul (of_pos p) ((of_pos d) ⁻¹);
    rewrite opp_opp (of_pos p *ᵣ (of_pos d) ⁻¹); reflexivity };
  rewrite e; refine opp_nonpos_of_nonneg (lit (Zneg p / d)) h
end;

opaque symbol val_lt_zero g env : π (istrue (cst_neg g)) → π (val (g ‚ env) <ᵣ zero) ≔
begin
  assume g env;
  refine case_𝕃2 (λ g, istrue (cst_neg g) ⇒ val (g ‚ env) <ᵣ zero) _ _ _ g
  { assume h; refine ⊥ₑ h }
  { induction
    { induction; induction; induction
      { assume d h; refine ⊥ₑ h }
      { assume p d h; refine ⊥ₑ h }
      { assume p d h;
        change π (lit (Zneg p / d) ＋ᵣ zero <ᵣ zero);
        rewrite add_zero_r (lit (Zneg p / d)); refine lit_neg_lt_zero p d } }
    { assume i q h; refine ⊥ₑ h } }
  { assume x y l h; refine ⊥ₑ h }
end;

opaque symbol val_le_zero g env : π (istrue (cst_nonpos g)) → π (val (g ‚ env) ≤ᵣ zero) ≔
begin
  assume g env;
  refine case_𝕃2 (λ g, istrue (cst_nonpos g) ⇒ val (g ‚ env) ≤ᵣ zero) _ _ _ g
  { assume h; refine le_reflexive zero }
  { induction
    { induction; induction; induction
      { assume d h;
        change π (lit (cl (Z0 ‚ d)) ＋ᵣ zero ≤ᵣ zero);
        rewrite add_zero_r (lit (cl (Z0 ‚ d))); rewrite lit_zero d; refine le_reflexive zero }
      { assume p d h; refine ⊥ₑ h }
      { assume p d h;
        change π (lit (Zneg p / d) ＋ᵣ zero ≤ᵣ zero);
        rewrite add_zero_r (lit (Zneg p / d));
        refine lt_imp_le (lit (Zneg p / d)) zero (lit_neg_lt_zero p d) } }
    { assume i q h; refine ⊥ₑ h } }
  { assume x y l h; refine ⊥ₑ h }
end;

/* ------------------------------------------------------------------------
   poly_simp and evaluate: equalities and comparisons decided by computation.
   ------------------------------------------------------------------------ */

// Canonical coefficients. `norm_speed` keeps a coefficient as the fraction it
// was computed as, which is enough for la_generic (it only reads the sign of
// the constant) but not for an equality of normal forms: `canon` reduces every
// coefficient with alethe.rat's `qred`, so that equal polynomials have
// convertible normal forms.
symbol canon : 𝕃 grp → 𝕃 grp;
rule canon □ ↪ □
with canon (Cst $k ⸬ $l) ↪ Cst (qredQ $k) ⸬ canon $l
with canon (Var $i $k ⸬ $l) ↪ Var $i (qredQ $k) ⸬ canon $l;

opaque symbol canon_correct l g : π (val ((canon g) ‚ l) = val (g ‚ l)) ≔
begin
  assume l; induction
  { reflexivity }
  { induction
    { assume k xs ih;
      change π (lit (qredQ k) ＋ᵣ val ((canon xs) ‚ l) = lit k ＋ᵣ val (xs ‚ l));
      rewrite qredQ_id k; rewrite ih; reflexivity }
    { assume i k xs ih;
      change π ((nth l i *ᵣ lit (qredQ k)) ＋ᵣ val ((canon xs) ‚ l) = (nth l i *ᵣ lit k) ＋ᵣ val (xs ‚ l));
      rewrite qredQ_id k; rewrite ih; reflexivity } }
end;

// `reflect` onto the canonical normal form. The scripts of poly_simp and of the
// equality case of evaluate rewrite both sides with it, in a shared atom
// environment, and close by reflexivity.
opaque symbol reflect_canon e l x : π (denote e l = x) → π (x = val ((canon (norm_speed (lin e))) ‚ l)) ≔
begin
  assume e l x h; rewrite canon_correct l (norm_speed (lin e)); refine reflect e l x h
end;

// The sign of a rational, read on its numerator.
symbol qpos : ℚ → 𝔹;
rule qpos (cl (Z0 ‚ _)) ↪ false
with qpos (cl (Zpos _ ‚ _)) ↪ true
with qpos (cl (Zneg _ ‚ _)) ↪ false;

symbol qnonneg : ℚ → 𝔹;
rule qnonneg (cl (Z0 ‚ _)) ↪ true
with qnonneg (cl (Zpos _ ‚ _)) ↪ true
with qnonneg (cl (Zneg _ ‚ _)) ↪ false;

symbol qnonzero : ℚ → 𝔹;
rule qnonzero (cl (Z0 ‚ _)) ↪ false
with qnonzero (cl (Zpos _ ‚ _)) ↪ true
with qnonzero (cl (Zneg _ ‚ _)) ↪ true;

// The sign tests are comparisons with 0.
opaque symbol qpos_isGt (q : τ rat) : π (qpos q = isGt (q 𝕢≐ 0⫽1)) ≔
begin
  induction; induction; induction
  { assume d; reflexivity } { assume p d; reflexivity } { assume p d; reflexivity }
end;

opaque symbol qnonneg_isLt (q : τ rat) : π (qnonneg q = not (isLt (q 𝕢≐ 0⫽1))) ≔
begin
  induction; induction; induction
  { assume d; reflexivity } { assume p d; reflexivity } { assume p d; reflexivity }
end;

opaque symbol qnonzero_isEq (q : τ rat) : π (qnonzero q = not (isEq (q 𝕢≐ 0⫽1))) ≔
begin
  induction; induction; induction
  { assume d; reflexivity } { assume p d; reflexivity } { assume p d; reflexivity }
end;

opaque symbol lit_pos_q q : π (istrue (qpos q)) → π (zero <ᵣ lit q) ≔
begin
  induction; induction; induction
  { assume d h; refine ⊥ₑ h }
  { assume p d h; refine lit_pos (Zpos p) d ⊤ᵢ }
  { assume p d h; refine ⊥ₑ h }
end;

opaque symbol lit_nonneg_q q : π (istrue (qnonneg q)) → π (zero ≤ᵣ lit q) ≔
begin
  induction; induction; induction
  { assume d h; rewrite lit_zero d; refine le_reflexive zero }
  { assume p d h; refine lt_imp_le zero (lit (Zpos p / d)) (lit_pos (Zpos p) d ⊤ᵢ) }
  { assume p d h; refine ⊥ₑ h }
end;

// A non-negative (positive) rational is a non-negative (positive) real.
opaque symbol lit_nonneg (q : τ rat) : π (0⫽1 𝕢≤ q) → π (zero ≤ᵣ lit q) ≔
begin
  induction; induction; induction
  { assume d h; rewrite lit_zero d; refine le_reflexive zero }
  { assume p d h; refine lt_imp_le zero (lit (Zpos p / d)) (lit_pos (Zpos p) d ⊤ᵢ) }
  { assume p d h; refine ⊥ₑ h }
end;

opaque symbol lit_pos_lt (q : τ rat) : π (0⫽1 𝕢< q) → π (zero <ᵣ lit q) ≔
begin
  induction; induction; induction
  { assume d h; refine ⊥ₑ h }
  { assume p d h; refine lit_pos (Zpos p) d ⊤ᵢ }
  { assume p d h; refine ⊥ₑ h }
end;

// lit is monotone.
opaque symbol lit_le (x y : τ rat) : π (x 𝕢≤ y) → π (lit x ≤ᵣ lit y) ≔
begin
  assume x y h;
  rewrite left 𝕢+_sub_cancel x y;
  rewrite lit_add x (y 𝕢- x);
  rewrite left .[X in X ≤ᵣ _] add_zero_r (lit x);
  refine add_monotone (lit x) zero (lit (y 𝕢- x)) (lit_nonneg (y 𝕢- x) (𝕢≤_sub_nonneg x y h))
end;

opaque symbol lit_lt (x y : τ rat) : π (x 𝕢< y) → π (lit x <ᵣ lit y) ≔
begin
  assume x y h hle;
  refine lit_pos_lt (y 𝕢- x) (𝕢<_sub_pos x y h) _;
  refine add_le_cancel_l (lit x) (lit (y 𝕢- x)) zero _;
  rewrite add_zero_r (lit x); rewrite left lit_add x (y 𝕢- x);
  rewrite 𝕢+_sub_cancel x y; refine hle
end;

opaque symbol lit_nonzero_q q : π (istrue (qnonzero q)) → π (lit q ≠ zero) ≔
begin
  induction; induction; induction
  { assume d h; refine ⊥ₑ h }
  { assume p d h; refine pos_ne_zero (lit (Zpos p / d)) (lit_pos (Zpos p) d ⊤ᵢ) }
  { assume p d h e; refine lit_neg_lt_zero p d _;
    change π (zero ≤ᵣ lit (cl (Zneg p ‚ d))); rewrite e; refine le_reflexive zero }
end;

opaque symbol lit_opp q : π (lit (—𝕢 q) = —ᵣ lit q) ≔
begin
  induction; induction; assume n d;
  rewrite lit_def (—𝕢 (cl (n ‚ d))); rewrite lit_def (cl (n ‚ d));
  change π (of_int (— n) *ᵣ (of_pos d) ⁻¹ = —ᵣ (of_int n *ᵣ (of_pos d) ⁻¹));
  rewrite of_int_opp n; refine neg_mul (of_int n) ((of_pos d) ⁻¹)
end;

opaque symbol lit_sub x y : π (lit (x 𝕢- y) = lit x −ᵣ lit y) ≔
begin
  assume x y; change π (lit (x 𝕢+ —𝕢 y) = lit x ＋ᵣ —ᵣ lit y);
  rewrite lit_add x (—𝕢 y); rewrite lit_opp y; reflexivity
end;

opaque symbol sub_nonpos_of_le a b : π (a ≤ᵣ b) → π (a −ᵣ b ≤ᵣ zero) ≔
begin
  assume a b h; rewrite left add_opp_r b; refine add_le_mono_r (—ᵣ b) a b h
end;

opaque symbol opp_sub a b : π (—ᵣ (a −ᵣ b) = b −ᵣ a) ≔
begin
  assume a b; change π (—ᵣ (a ＋ᵣ —ᵣ b) = b ＋ᵣ —ᵣ a);
  rewrite opp_add a (—ᵣ b); rewrite opp_opp b; refine add_com (—ᵣ a) b
end;

// `lit a ⋈ lit b`, decided on the sign of `b 𝕢- a`, which computes.
opaque symbol lit_le_dec a b : π (istrue (qnonneg (b 𝕢- a))) → π (lit a ≤ᵣ lit b) ≔
begin
  assume a b h; refine le_of_sub_nonneg (lit a) (lit b) _;
  rewrite left lit_sub b a; refine lit_nonneg_q (b 𝕢- a) h
end;

opaque symbol lit_lt_dec a b : π (istrue (qpos (b 𝕢- a))) → π (lit a <ᵣ lit b) ≔
begin
  assume a b h hba; refine lit_pos_q (b 𝕢- a) h _;
  rewrite lit_sub b a; refine sub_nonpos_of_le (lit b) (lit a) hba
end;

opaque symbol lit_ne_dec a b : π (istrue (qnonzero (b 𝕢- a))) → π (lit a ≠ lit b) ≔
begin
  assume a b h e; refine lit_nonzero_q (b 𝕢- a) h _;
  rewrite lit_sub b a; rewrite e; refine add_opp_r (lit b)
end;

// Moving to the left-hand side, for ≤ᵣ and <ᵣ (≥ᵣ, >ᵣ and = are above).
opaque symbol R_diff_le_zero_eq a b : π ((a ≤ᵣ b) = (a −ᵣ b ≤ᵣ zero)) ≔
begin
  assume a b; refine propExt _ _ (sub_nonpos_of_le a b) (le_of_sub_nonpos b a)
end;

opaque symbol R_diff_lt_zero_eq a b : π ((a <ᵣ b) = (a −ᵣ b <ᵣ zero)) ≔
begin
  assume a b; change π (¬ (b ≤ᵣ a) = ¬ (zero ≤ᵣ a −ᵣ b));
  apply feq (¬); refine propExt _ _ (sub_nonneg_of_le b a) (le_of_sub_nonneg b a)
end;

// Scaling by c, for <ᵣ (mul_le_eq and mul_neg_le_eq above are the ≤ᵣ cases).
opaque symbol mul_lt_eq c : π (zero <ᵣ c) → Π a b, π ((a <ᵣ b) = (c *ᵣ a <ᵣ c *ᵣ b)) ≔
begin
  assume c hc a b; change π (¬ (b ≤ᵣ a) = ¬ (c *ᵣ b ≤ᵣ c *ᵣ a));
  rewrite mul_le_eq c hc b a; reflexivity
end;

opaque symbol mul_neg_lt_eq c : π (c <ᵣ zero) → Π a b, π ((a <ᵣ b) = (c *ᵣ b <ᵣ c *ᵣ a)) ≔
begin
  assume c hc a b; change π (¬ (b ≤ᵣ a) = ¬ (c *ᵣ a ≤ᵣ c *ᵣ b));
  rewrite mul_neg_le_eq c hc b a; reflexivity
end;

/* poly_simp_rel: `c₁·(x₁ − x₂) = c₂·(y₁ − y₂)` makes `x₁ ⋈ x₂` and `y₁ ⋈ y₂` the
   same proposition -- for `=` with any non-zero coefficients, for the
   inequalities with coefficients of the same sign. */
opaque symbol poly_rel_eq c1 x1 x2 c2 y1 y2 : π (c1 ≠ zero) → π (c2 ≠ zero) →
  π (c1 *ᵣ (x1 −ᵣ x2) = c2 *ᵣ (y1 −ᵣ y2)) → π ((x1 = x2) = (y1 = y2)) ≔
begin
  assume c1 x1 x2 c2 y1 y2 h1 h2 h;
  rewrite R_diff_eq_zero_eq x1 x2; rewrite R_diff_eq_zero_eq y1 y2;
  refine propExt _ _ _ _
  { assume e; refine mul_cancel_l c2 (y1 −ᵣ y2) zero h2 _;
    rewrite mul_zero_r c2; rewrite left h; rewrite e; refine mul_zero_r c1 }
  { assume e; refine mul_cancel_l c1 (x1 −ᵣ x2) zero h1 _;
    rewrite mul_zero_r c1; rewrite h; rewrite e; refine mul_zero_r c2 }
end;

opaque symbol poly_rel_le_pos c1 x1 x2 c2 y1 y2 : π (zero <ᵣ c1) → π (zero <ᵣ c2) →
  π (c1 *ᵣ (x1 −ᵣ x2) = c2 *ᵣ (y1 −ᵣ y2)) → π ((x1 ≤ᵣ x2) = (y1 ≤ᵣ y2)) ≔
begin
  assume c1 x1 x2 c2 y1 y2 h1 h2 h;
  rewrite R_diff_le_zero_eq x1 x2; rewrite R_diff_le_zero_eq y1 y2;
  rewrite mul_le_eq c1 h1 (x1 −ᵣ x2) zero; rewrite mul_le_eq c2 h2 (y1 −ᵣ y2) zero;
  rewrite mul_zero_r c1; rewrite mul_zero_r c2; rewrite h; reflexivity
end;

opaque symbol poly_rel_le_neg c1 x1 x2 c2 y1 y2 : π (c1 <ᵣ zero) → π (c2 <ᵣ zero) →
  π (c1 *ᵣ (x1 −ᵣ x2) = c2 *ᵣ (y1 −ᵣ y2)) → π ((x1 ≤ᵣ x2) = (y1 ≤ᵣ y2)) ≔
begin
  assume c1 x1 x2 c2 y1 y2 h1 h2 h;
  rewrite R_diff_le_zero_eq x1 x2; rewrite R_diff_le_zero_eq y1 y2;
  rewrite mul_neg_le_eq c1 h1 (x1 −ᵣ x2) zero; rewrite mul_neg_le_eq c2 h2 (y1 −ᵣ y2) zero;
  rewrite mul_zero_r c1; rewrite mul_zero_r c2; rewrite h; reflexivity
end;

opaque symbol poly_rel_lt_pos c1 x1 x2 c2 y1 y2 : π (zero <ᵣ c1) → π (zero <ᵣ c2) →
  π (c1 *ᵣ (x1 −ᵣ x2) = c2 *ᵣ (y1 −ᵣ y2)) → π ((x1 <ᵣ x2) = (y1 <ᵣ y2)) ≔
begin
  assume c1 x1 x2 c2 y1 y2 h1 h2 h;
  rewrite R_diff_lt_zero_eq x1 x2; rewrite R_diff_lt_zero_eq y1 y2;
  rewrite mul_lt_eq c1 h1 (x1 −ᵣ x2) zero; rewrite mul_lt_eq c2 h2 (y1 −ᵣ y2) zero;
  rewrite mul_zero_r c1; rewrite mul_zero_r c2; rewrite h; reflexivity
end;

opaque symbol poly_rel_lt_neg c1 x1 x2 c2 y1 y2 : π (c1 <ᵣ zero) → π (c2 <ᵣ zero) →
  π (c1 *ᵣ (x1 −ᵣ x2) = c2 *ᵣ (y1 −ᵣ y2)) → π ((x1 <ᵣ x2) = (y1 <ᵣ y2)) ≔
begin
  assume c1 x1 x2 c2 y1 y2 h1 h2 h;
  rewrite R_diff_lt_zero_eq x1 x2; rewrite R_diff_lt_zero_eq y1 y2;
  rewrite mul_neg_lt_eq c1 h1 (x1 −ᵣ x2) zero; rewrite mul_neg_lt_eq c2 h2 (y1 −ᵣ y2) zero;
  rewrite mul_zero_r c1; rewrite mul_zero_r c2; rewrite h; reflexivity
end;

// ≥ᵣ and >ᵣ are the flipped ≤ᵣ and <ᵣ; the premise flips with `opp_sub`.
opaque symbol poly_rel_ge_pos c1 x1 x2 c2 y1 y2 : π (zero <ᵣ c1) → π (zero <ᵣ c2) →
  π (c1 *ᵣ (x1 −ᵣ x2) = c2 *ᵣ (y1 −ᵣ y2)) → π ((x1 ≥ᵣ x2) = (y1 ≥ᵣ y2)) ≔
begin
  assume c1 x1 x2 c2 y1 y2 h1 h2 h;
  refine poly_rel_le_pos c1 x2 x1 c2 y2 y1 h1 h2 _;
  rewrite left opp_sub x1 x2; rewrite left opp_sub y1 y2;
  rewrite mul_neg_r c1 (x1 −ᵣ x2); rewrite mul_neg_r c2 (y1 −ᵣ y2); rewrite h; reflexivity
end;

opaque symbol poly_rel_ge_neg c1 x1 x2 c2 y1 y2 : π (c1 <ᵣ zero) → π (c2 <ᵣ zero) →
  π (c1 *ᵣ (x1 −ᵣ x2) = c2 *ᵣ (y1 −ᵣ y2)) → π ((x1 ≥ᵣ x2) = (y1 ≥ᵣ y2)) ≔
begin
  assume c1 x1 x2 c2 y1 y2 h1 h2 h;
  refine poly_rel_le_neg c1 x2 x1 c2 y2 y1 h1 h2 _;
  rewrite left opp_sub x1 x2; rewrite left opp_sub y1 y2;
  rewrite mul_neg_r c1 (x1 −ᵣ x2); rewrite mul_neg_r c2 (y1 −ᵣ y2); rewrite h; reflexivity
end;

opaque symbol poly_rel_gt_pos c1 x1 x2 c2 y1 y2 : π (zero <ᵣ c1) → π (zero <ᵣ c2) →
  π (c1 *ᵣ (x1 −ᵣ x2) = c2 *ᵣ (y1 −ᵣ y2)) → π ((x1 >ᵣ x2) = (y1 >ᵣ y2)) ≔
begin
  assume c1 x1 x2 c2 y1 y2 h1 h2 h;
  refine poly_rel_lt_pos c1 x2 x1 c2 y2 y1 h1 h2 _;
  rewrite left opp_sub x1 x2; rewrite left opp_sub y1 y2;
  rewrite mul_neg_r c1 (x1 −ᵣ x2); rewrite mul_neg_r c2 (y1 −ᵣ y2); rewrite h; reflexivity
end;

opaque symbol poly_rel_gt_neg c1 x1 x2 c2 y1 y2 : π (c1 <ᵣ zero) → π (c2 <ᵣ zero) →
  π (c1 *ᵣ (x1 −ᵣ x2) = c2 *ᵣ (y1 −ᵣ y2)) → π ((x1 >ᵣ x2) = (y1 >ᵣ y2)) ≔
begin
  assume c1 x1 x2 c2 y1 y2 h1 h2 h;
  refine poly_rel_lt_neg c1 x2 x1 c2 y2 y1 h1 h2 _;
  rewrite left opp_sub x1 x2; rewrite left opp_sub y1 y2;
  rewrite mul_neg_r c1 (x1 −ᵣ x2); rewrite mul_neg_r c2 (y1 −ᵣ y2); rewrite h; reflexivity
end;

/* ------------------------------------------------------------------------
   la_mult_neg: multiplying both sides by a negative t1 flips the relation
   ------------------------------------------------------------------------ */

opaque symbol la_mult_neg_eq [t1 t2 t3] : π ((t1 <ᵣ zero) ⇒ (t2 = t3) ⇒ (t1 *ᵣ t2) = (t1 *ᵣ t3)) ≔
begin
  assume t1 t2 t3 hc h; rewrite h; reflexivity
end;

opaque symbol la_mult_neg_lt t1 t2 t3 : π (t1 <ᵣ zero) → π (t2 <ᵣ t3) → π ((t1 *ᵣ t2) >ᵣ (t1 *ᵣ t3)) ≔
begin
  assume t1 t2 t3 hc h; change π (¬ (t1 *ᵣ t2 ≤ᵣ t1 *ᵣ t3));
  rewrite left mul_neg_le_eq t1 hc t3 t2; refine h
end;

opaque symbol la_mult_neg_leq [t1 t2 t3] : π ((t1 <ᵣ zero) ⇒ (t2 ≤ᵣ t3) ⇒ (t1 *ᵣ t2) ≥ᵣ (t1 *ᵣ t3)) ≔
begin
  assume t1 t2 t3 hc h; change π (t1 *ᵣ t3 ≤ᵣ t1 *ᵣ t2);
  rewrite left mul_neg_le_eq t1 hc t2 t3; refine h
end;

opaque symbol la_mult_neg_gt [t1 t2 t3] : π ((t1 <ᵣ zero) ⇒ (t2 >ᵣ t3) ⇒ (t1 *ᵣ t2) <ᵣ (t1 *ᵣ t3)) ≔
begin
  assume t1 t2 t3 hc h; change π (¬ (t1 *ᵣ t3 ≤ᵣ t1 *ᵣ t2));
  rewrite left mul_neg_le_eq t1 hc t2 t3; refine h
end;

opaque symbol la_mult_neg_ge [t1 t2 t3] : π ((t1 <ᵣ zero) ⇒ (t2 ≥ᵣ t3) ⇒ (t1 *ᵣ t2) ≤ᵣ (t1 *ᵣ t3)) ≔
begin
  assume t1 t2 t3 hc h; rewrite left mul_neg_le_eq t1 hc t3 t2; refine h
end;

/* ------------------------------------------------------------------------
   la_generic by reflection, the ℝ counterpart of lia.lp's: a step is the one
   tactic `refine (Rla_generic (a₁ ⸬ … ⸬ □) (φ₁ ⸬ … ⸬ □) ⊤ᵢ)`. The clause is
   reified over `Expr`, `rcheck` sums the negated literals scaled by the
   coefficients and reads the sign of the normal form, `Rla_generic_sound`
   turns `rcheck … = true` into the clause.

   `≤ᵣ` is the primitive relation and `≥ᵣ`, `<ᵣ`, `>ᵣ` and `¬` are definitions,
   which a rule cannot match (they unfold first): the syntax is over `≤ᵣ`, `=`
   and `p ⇒ ⊥`, and the denotation produces exactly those, so that the
   denotation of the reified clause is convertible to the clause. There is no
   integer tightening, so a strict hypothesis stays strict (`RCgt`).
   ------------------------------------------------------------------------ */

inductive RRel : TYPE ≔
| RLe : RRel
| REq : RRel
;

inductive RLit : TYPE ≔
| RLRel : RRel → Expr → Expr → RLit
| RLNeg : RLit → RLit
| RLTop : RLit
| RLBot : RLit
;

constant symbol rlit : Set;
rule τ rlit ↪ RLit;

symbol rdenote_lit : RLit → 𝕃 real → Prop;
rule rdenote_lit (RLRel RLe $a $b) $l ↪ denote $a $l ≤ᵣ denote $b $l
with rdenote_lit (RLRel REq $a $b) $l ↪ denote $a $l = denote $b $l
with rdenote_lit (RLNeg $x) $l ↪ ¬ (rdenote_lit $x $l)
with rdenote_lit RLTop _ ↪ ⊤
with rdenote_lit RLBot _ ↪ ⊥;

// No catch-all: no rule fires on a variable.
sequential symbol rfy_rlit : 𝕃 real → Prop → τ (rlit × list real);
rule rfy_rlit $l ($a ≤ᵣ $b) ↪
  let a ≔ rfy $l $a in let b ≔ rfy (a ₂) $b in RLRel RLe (a ₁) (b ₁) ‚ (b ₂)
with rfy_rlit $l (@= real $a $b) ↪
  let a ≔ rfy $l $a in let b ≔ rfy (a ₂) $b in RLRel REq (a ₁) (b ₁) ‚ (b ₂)
with rfy_rlit $l ($p ⇒ ⊥) ↪ let p ≔ rfy_rlit $l $p in RLNeg (p ₁) ‚ (p ₂)
with rfy_rlit $l ⊤ ↪ RLTop ‚ $l
with rfy_rlit $l ⊥ ↪ RLBot ‚ $l;

symbol rdenote_clause : 𝕃 rlit → 𝕃 real → Prop;
rule rdenote_clause □ _ ↪ ⊥
with rdenote_clause ($x ⸬ $xs) $l ↪ rdenote_lit $x $l ∨ rdenote_clause $xs $l;

symbol rfy_rclause : 𝕃 real → 𝕃 o → τ (list rlit × list real);
rule rfy_rclause $l □ ↪ □ ‚ $l
with rfy_rclause $l ($x ⸬ $xs) ↪
  let x ≔ rfy_rlit $l $x in let xs ≔ rfy_rclause (x ₂) $xs in ((x ₁) ⸬ (xs ₁)) ‚ (xs ₂);

private symbol r0 : τ real;
private symbol r1 : τ real;
assert ⊢ rfy_rclause □ ((¬ (r0 ≤ᵣ r1)) ⸬ (r0 <ᵣ r1) ⸬ (r1 ≥ᵣ lit 1⫽1 *ᵣ r0) ⸬ (r0 >ᵣ r1) ⸬ (r0 = r1) ⸬ □) ≡
  (RLNeg (RLRel RLe (EAtom _0) (EAtom (_0 +1)))
   ⸬ RLNeg (RLRel RLe (EAtom (_0 +1)) (EAtom _0))
   ⸬ RLRel RLe (EMul 1⫽1 (EAtom _0)) (EAtom (_0 +1))
   ⸬ RLNeg (RLRel RLe (EAtom _0) (EAtom (_0 +1)))
   ⸬ RLRel REq (EAtom _0) (EAtom (_0 +1))
   ⸬ □) ‚ (r0 ⸬ r1 ⸬ □);
assert ⊢ rdenote_clause (rfy_rclause □ ((¬ (r0 ≤ᵣ r1)) ⸬ (r0 ＋ᵣ —ᵣ lit 1⫽1 ＋ᵣ r1 >ᵣ r1 −ᵣ r0) ⸬ □) ₁)
                        (rfy_rclause □ ((¬ (r0 ≤ᵣ r1)) ⸬ (r0 ＋ᵣ —ᵣ lit 1⫽1 ＋ᵣ r1 >ᵣ r1 −ᵣ r0) ⸬ □) ₂)
  ≡ (¬ (r0 ≤ᵣ r1)) ∨ (r0 ＋ᵣ —ᵣ lit 1⫽1 ＋ᵣ r1 >ᵣ r1 −ᵣ r0) ∨ ⊥;

/* The checker: the hypotheses are the negations of the literals, as `s ⋈ zero`
   with ⋈ ∈ {=, ≥ᵣ, >ᵣ}; each is scaled by |a| (a for an equality) and summed;
   the sign of the normal form of the sum decides. */

inductive RCmp : TYPE ≔
| RCeq : RCmp
| RCge : RCmp
| RCgt : RCmp
;

symbol rjoin : RCmp → RCmp → RCmp;
rule rjoin RCeq $k ↪ $k
with rjoin RCge RCeq ↪ RCge
with rjoin RCge RCge ↪ RCge
with rjoin RCge RCgt ↪ RCgt
with rjoin RCgt _ ↪ RCgt;

symbol rhyp_val : τ real → RCmp → Prop;
rule rhyp_val $v RCeq ↪ $v = zero
with rhyp_val $v RCge ↪ $v ≥ᵣ zero
with rhyp_val $v RCgt ↪ $v >ᵣ zero;

symbol rneg_s : RLit → 𝕃 grp;
symbol rpos_s : RLit → 𝕃 grp;
rule rneg_s (RLRel RLe $a $b) ↪ lin $a ++ opp (lin $b)   // ¬(a ≤ᵣ b) is a >ᵣ b: a − b > 0
with rneg_s (RLRel REq _ _) ↪ □                        // a ≠ b: unusable, 0 ≥ 0
with rneg_s (RLNeg $x) ↪ rpos_s $x
with rneg_s RLTop ↪ Cst (—𝕢 1⫽1) ⸬ □                   // ¬⊤: absurd, -1 ≥ 0
with rneg_s RLBot ↪ □
with rpos_s (RLRel RLe $a $b) ↪ lin $b ++ opp (lin $a)   // a ≤ᵣ b: b − a ≥ 0
with rpos_s (RLRel REq $a $b) ↪ lin $a ++ opp (lin $b)   // a = b: a − b = 0
with rpos_s (RLNeg $x) ↪ rneg_s $x
with rpos_s RLTop ↪ □
with rpos_s RLBot ↪ Cst (—𝕢 1⫽1) ⸬ □;

symbol rneg_k : RLit → RCmp;
symbol rpos_k : RLit → RCmp;
rule rneg_k (RLRel RLe _ _) ↪ RCgt
with rneg_k (RLRel REq _ _) ↪ RCge
with rneg_k (RLNeg $x) ↪ rpos_k $x
with rneg_k RLTop ↪ RCge
with rneg_k RLBot ↪ RCge
with rpos_k (RLRel RLe _ _) ↪ RCge
with rpos_k (RLRel REq _ _) ↪ RCeq
with rpos_k (RLNeg $x) ↪ rneg_k $x
with rpos_k RLTop ↪ RCge
with rpos_k RLBot ↪ RCge;

symbol qabs : ℚ → ℚ;
rule qabs (cl (Z0 ‚ $d)) ↪ cl (Z0 ‚ $d)
with qabs (cl (Zpos $p ‚ $d)) ↪ cl (Zpos $p ‚ $d)
with qabs (cl (Zneg $p ‚ $d)) ↪ cl (Zpos $p ‚ $d);

opaque symbol qabs_nonneg (q : τ rat) : π (0⫽1 𝕢≤ qabs q) ≔
begin
  induction; induction; induction
  { assume d; refine ⊤ᵢ } { assume p d; refine ⊤ᵢ } { assume p d; refine ⊤ᵢ }
end;

symbol rcoef : ℚ → RCmp → ℚ;
rule rcoef $c RCeq ↪ $c
with rcoef $c RCge ↪ qabs $c
with rcoef $c RCgt ↪ qabs $c;

// A strict hypothesis scaled by 0 is only `0 ≥ 0`.
symbol rscale_k : ℚ → RCmp → RCmp;
rule rscale_k _ RCeq ↪ RCeq
with rscale_k _ RCge ↪ RCge
with rscale_k (cl (Z0 ‚ _)) RCgt ↪ RCge
with rscale_k (cl (Zpos _ ‚ _)) RCgt ↪ RCgt
with rscale_k (cl (Zneg _ ‚ _)) RCgt ↪ RCgt;

// A literal without a coefficient is dropped, which only weakens the sum.
symbol rcombine_s : 𝕃 rat → 𝕃 rlit → 𝕃 grp;
rule rcombine_s _ □ ↪ □
with rcombine_s □ (_ ⸬ _) ↪ □
with rcombine_s ($c ⸬ $cs) ($x ⸬ $xs) ↪ mul (rcoef $c (rneg_k $x)) (rneg_s $x) ++ rcombine_s $cs $xs;

symbol rcombine_k : 𝕃 rat → 𝕃 rlit → RCmp;
rule rcombine_k _ □ ↪ RCeq
with rcombine_k □ (_ ⸬ _) ↪ RCeq
with rcombine_k ($c ⸬ $cs) ($x ⸬ $xs) ↪ rjoin (rscale_k $c (rneg_k $x)) (rcombine_k $cs $xs);

// A normal form that is one non-zero constant (cst_neg and cst_nonpos above
// are the `≥ᵣ` and `>ᵣ` cases).
symbol cst_nonzero : 𝕃 grp → 𝔹;
rule cst_nonzero □ ↪ false
with cst_nonzero (_ ⸬ (_ ⸬ _)) ↪ false
with cst_nonzero (Var _ _ ⸬ □) ↪ false
with cst_nonzero (Cst (cl (Z0 ‚ _)) ⸬ □) ↪ false
with cst_nonzero (Cst (cl (Zpos _ ‚ _)) ⸬ □) ↪ true
with cst_nonzero (Cst (cl (Zneg _ ‚ _)) ⸬ □) ↪ true;

symbol rcontra : 𝕃 grp → RCmp → 𝔹;
rule rcontra $g RCeq ↪ cst_nonzero $g
with rcontra $g RCge ↪ cst_neg $g
with rcontra $g RCgt ↪ cst_nonpos $g;

symbol rcheck (cs : 𝕃 rat) (ls : 𝕃 rlit) : 𝔹 ≔
  rcontra (norm_speed (rcombine_s cs ls)) (rcombine_k cs ls);

// `(cl (not (<= x y)) (not (<= y (- x 1))))` with coefficients 1 1; and the
// same clause as a non-tautology
assert ⊢ rcheck (1⫽1 ⸬ 1⫽1 ⸬ □)
  (rfy_rclause □ ((¬ (r0 ≤ᵣ r1)) ⸬ (¬ (r1 ≤ᵣ r0 −ᵣ lit 1⫽1)) ⸬ □) ₁) ≡ true;
assertnot ⊢ rcheck (1⫽1 ⸬ 1⫽1 ⸬ □)
  (rfy_rclause □ ((¬ (r0 ≤ᵣ r1)) ⸬ (¬ (r1 ≤ᵣ r0 ＋ᵣ lit 1⫽1)) ⸬ □) ₁) ≡ true;
// a strict sum: `(cl (> a 0) (<= a 0))`
assert ⊢ rcheck (1⫽1 ⸬ 1⫽1 ⸬ □) (rfy_rclause □ ((r0 >ᵣ zero) ⸬ (r0 ≤ᵣ zero) ⸬ □) ₁) ≡ true;

/* Soundness. */

opaque symbol opp_correct l g : π (val ((opp g) ‚ l) = —ᵣ val (g ‚ l)) ≔
begin
  assume l g;
  change π (val ((mul (—𝕢 1⫽1) g) ‚ l) = —ᵣ val (g ‚ l));
  rewrite mul_correct l (—𝕢 1⫽1) g; rewrite lit_opp_one;
  rewrite neg_mul one (val (g ‚ l)); rewrite mul_one_l (val (g ‚ l)); reflexivity
end;

opaque symbol rle_sound a b : π (a ≤ᵣ b) → π (b −ᵣ a ≥ᵣ zero) ≔
begin
  assume a b h; refine sub_nonneg_of_le a b h
end;

opaque symbol rgt_sound a b : π (¬ (a ≤ᵣ b)) → π (a −ᵣ b >ᵣ zero) ≔
begin
  assume a b h; rewrite left R_diff_gt_zero_eq a b; refine h
end;

opaque symbol req_sound a b : π (a = b) → π (a −ᵣ b = zero) ≔
begin
  assume a b h; rewrite left R_diff_eq_zero_eq a b; refine h
end;

opaque symbol rlit_sound l : Π x,
  π ((¬ (rdenote_lit x l) ⇒ rhyp_val (val ((rneg_s x) ‚ l)) (rneg_k x))
     ∧ (rdenote_lit x l ⇒ rhyp_val (val ((rpos_s x) ‚ l)) (rpos_k x))) ≔
begin
  assume l;
  induction
  // RLRel r a b
  { induction
    // RLe
    { assume a b; refine ∧ᵢ _ _
      { assume h;
        change π (val ((lin a ++ opp (lin b)) ‚ l) >ᵣ zero);
        rewrite ++_eq_+ l (lin a) (opp (lin b)); rewrite opp_correct l (lin b);
        rewrite lin_correct l a; rewrite lin_correct l b;
        refine rgt_sound (denote a l) (denote b l) h }
      { assume h;
        change π (val ((lin b ++ opp (lin a)) ‚ l) ≥ᵣ zero);
        rewrite ++_eq_+ l (lin b) (opp (lin a)); rewrite opp_correct l (lin a);
        rewrite lin_correct l a; rewrite lin_correct l b;
        refine rle_sound (denote a l) (denote b l) h } }
    // REq
    { assume a b; refine ∧ᵢ _ _
      { assume h; refine le_reflexive zero }
      { assume h;
        change π (val ((lin a ++ opp (lin b)) ‚ l) = zero);
        rewrite ++_eq_+ l (lin a) (opp (lin b)); rewrite opp_correct l (lin b);
        rewrite lin_correct l a; rewrite lin_correct l b;
        refine req_sound (denote a l) (denote b l) h } } }
  // RLNeg x
  { assume x ih; refine ∧ᵢ _ _
    { assume h; refine ∧ₑ₂ ih (¬¬ₑ (rdenote_lit x l) h) }
    { assume h; refine ∧ₑ₁ ih h } }
  // RLTop
  { refine ∧ᵢ _ _
    { assume h; refine ⊥ₑ (h ⊤ᵢ) }
    { assume h; refine le_reflexive zero } }
  // RLBot
  { refine ∧ᵢ _ _
    { assume h; refine le_reflexive zero }
    { assume h; refine ⊥ₑ h } }
end;

opaque symbol lit_nonneg_abs q : π (zero ≤ᵣ lit (qabs q)) ≔
begin
  induction; induction; induction
  { assume d; change π (zero ≤ᵣ lit (cl (0 ‚ d))); rewrite lit_zero d; refine le_reflexive zero }
  { assume p d; refine lt_imp_le zero (lit (Zpos p / d)) (lit_pos (Zpos p) d ⊤ᵢ) }
  { assume p d; refine lt_imp_le zero (lit (Zpos p / d)) (lit_pos (Zpos p) d ⊤ᵢ) }
end;

opaque symbol rhyp_ge v : Π k, π (rhyp_val v k) → π (v ≥ᵣ zero) ≔
begin
  assume v; induction
  { assume h; refine R_eq_ge v h }
  { assume h; refine h }
  { assume h; refine lt_imp_le zero v h }
end;

// A strict hypothesis scaled, by the sign of the coefficient.
opaque symbol rscale_sound_gt v : π (v >ᵣ zero) → Π c, π (rhyp_val (lit (rcoef c RCgt) *ᵣ v) (rscale_k c RCgt)) ≔
begin
  assume v h; induction; induction; induction
  { assume d; change π (zero ≤ᵣ lit (qabs (cl (Z0 ‚ d))) *ᵣ v);
    refine mul_nonneg (lit (qabs (cl (Z0 ‚ d)))) v (lit_nonneg_abs (cl (Z0 ‚ d))) (lt_imp_le zero v h) }
  { assume p d; change π (zero <ᵣ lit (Zpos p / d) *ᵣ v);
    refine mul_pos (lit (Zpos p / d)) v (lit_pos (Zpos p) d ⊤ᵢ) h }
  { assume p d; change π (zero <ᵣ lit (Zpos p / d) *ᵣ v);
    refine mul_pos (lit (Zpos p / d)) v (lit_pos (Zpos p) d ⊤ᵢ) h }
end;

opaque symbol rscale_sound v c : Π k, π (rhyp_val v k) → π (rhyp_val (lit (rcoef c k) *ᵣ v) (rscale_k c k)) ≔
begin
  assume v c; induction
  { assume h; change π (lit c *ᵣ v = zero); rewrite h; refine mul_zero_r (lit c) }
  { assume h; change π (zero ≤ᵣ lit (qabs c) *ᵣ v); refine mul_nonneg (lit (qabs c)) v (lit_nonneg_abs c) h }
  { assume h; refine rscale_sound_gt v h c }
end;

opaque symbol radd_sound_eq v1 v2 : π (v1 = zero) → Π k2, π (rhyp_val v2 k2) → π (rhyp_val (v1 ＋ᵣ v2) k2) ≔
begin
  assume v1 v2 h1; induction
  { assume h2; change π (v1 ＋ᵣ v2 = zero); rewrite h1; rewrite h2; refine add_zero_r zero }
  { assume h2; change π (v1 ＋ᵣ v2 ≥ᵣ zero); refine Rsum0_ge_ge v1 v2 (R_eq_ge v1 h1) h2 }
  { assume h2; change π (v1 ＋ᵣ v2 >ᵣ zero); refine Rsum0_ge_gt v1 v2 (R_eq_ge v1 h1) h2 }
end;

opaque symbol radd_sound_ge v1 v2 : π (v1 ≥ᵣ zero) → Π k2, π (rhyp_val v2 k2) → π (rhyp_val (v1 ＋ᵣ v2) (rjoin RCge k2)) ≔
begin
  assume v1 v2 h1; induction
  { assume h2; change π (v1 ＋ᵣ v2 ≥ᵣ zero); refine Rsum0_ge_ge v1 v2 h1 (R_eq_ge v2 h2) }
  { assume h2; change π (v1 ＋ᵣ v2 ≥ᵣ zero); refine Rsum0_ge_ge v1 v2 h1 h2 }
  { assume h2; change π (v1 ＋ᵣ v2 >ᵣ zero); refine Rsum0_ge_gt v1 v2 h1 h2 }
end;

opaque symbol radd_sound v1 v2 k2 :
  π (rhyp_val v2 k2) → Π k1, π (rhyp_val v1 k1) → π (rhyp_val (v1 ＋ᵣ v2) (rjoin k1 k2)) ≔
begin
  assume v1 v2 k2 h2; induction
  { assume h1; refine radd_sound_eq v1 v2 h1 k2 h2 }
  { assume h1; refine radd_sound_ge v1 v2 h1 k2 h2 }
  { assume h1; change π (v1 ＋ᵣ v2 >ᵣ zero); refine Rsum0_gt_ge v1 v2 h1 (rhyp_ge v2 k2 h2) }
end;

opaque symbol val_ne_zero g env : π (istrue (cst_nonzero g)) → π (val (g ‚ env) ≠ zero) ≔
begin
  assume g env;
  refine case_𝕃2 (λ g, istrue (cst_nonzero g) ⇒ val (g ‚ env) ≠ zero) _ _ _ g
  { assume h; refine ⊥ₑ h }
  { induction
    { induction; induction; induction
      { assume d h; refine ⊥ₑ h }
      { assume p d h;
        change π (lit (Zpos p / d) ＋ᵣ zero ≠ zero);
        rewrite add_zero_r (lit (Zpos p / d));
        refine pos_ne_zero (lit (Zpos p / d)) (lit_pos (Zpos p) d ⊤ᵢ) }
      { assume p d h;
        change π (lit (Zneg p / d) ＋ᵣ zero ≠ zero);
        rewrite add_zero_r (lit (Zneg p / d)); assume e;
        refine lit_neg_lt_zero p d _; rewrite e; refine le_reflexive zero } }
    { assume i q h; refine ⊥ₑ h } }
  { assume x y l h; refine ⊥ₑ h }
end;

opaque symbol rcontra_sound l g : Π k, π (istrue (rcontra g k)) → π (rhyp_val (val (g ‚ l)) k) → π ⊥ ≔
begin
  assume l g; induction
  { assume h hv; refine val_ne_zero g l h hv }
  { assume h hv; refine Rge_lt_absurd (val (g ‚ l)) (val_lt_zero g l h) hv }
  { assume h hv; refine Rgt_le_absurd (val (g ‚ l)) (val_le_zero g l h) hv }
end;

opaque symbol rcheck_sound l cs ls :
  π (istrue (rcheck cs ls)) → π (rhyp_val (val ((rcombine_s cs ls) ‚ l)) (rcombine_k cs ls)) → π ⊥ ≔
begin
  assume l cs ls h hv;
  refine rcontra_sound l (norm_speed (rcombine_s cs ls)) (rcombine_k cs ls) h _;
  rewrite norm_correct (rcombine_s cs ls) l; refine hv
end;

opaque symbol rcombine_sound l : Π ls cs,
  (π (rhyp_val (val ((rcombine_s cs ls) ‚ l)) (rcombine_k cs ls)) → π ⊥) → π (rdenote_clause ls l) ≔
begin
  assume l;
  induction
  { assume cs H; refine H (eq_refl zero) }
  { assume x xs ih; induction
    { assume H; refine ⊥ₑ (H (eq_refl zero)) }
    { assume c cs ihc H;
      refine ∨ₑ (em (rdenote_lit x l)) (λ d, ∨ᵢ₁ d) _;
      assume nd; refine ∨ᵢ₂ _; refine ih cs _; assume hh; refine H _;
      change π (rhyp_val (val ((mul (rcoef c (rneg_k x)) (rneg_s x) ++ rcombine_s cs xs) ‚ l))
                         (rjoin (rscale_k c (rneg_k x)) (rcombine_k cs xs)));
      rewrite ++_eq_+ l (mul (rcoef c (rneg_k x)) (rneg_s x)) (rcombine_s cs xs);
      rewrite mul_correct l (rcoef c (rneg_k x)) (rneg_s x);
      refine radd_sound (lit (rcoef c (rneg_k x)) *ᵣ val ((rneg_s x) ‚ l)) (val ((rcombine_s cs xs) ‚ l))
                        (rcombine_k cs xs) hh (rscale_k c (rneg_k x))
                        (rscale_sound (val ((rneg_s x) ‚ l)) c (rneg_k x) (∧ₑ₁ (rlit_sound l x) nd)) } }
end;

opaque symbol Rla_generic_sound cs ls l : π (istrue (rcheck cs ls)) → π (rdenote_clause ls l) ≔
begin
  assume cs ls l h; refine rcombine_sound l ls cs (rcheck_sound l cs ls h)
end;

// The tactic: `refine (Rla_generic cs G ⊤ᵢ)` closes a step whose clause is `G`.
opaque symbol Rla_generic (cs : 𝕃 rat) (G : 𝕃 o) :
  π (istrue (rcheck cs (rfy_rclause □ G ₁))) → π (rdenote_clause (rfy_rclause □ G ₁) (rfy_rclause □ G ₂)) ≔
begin
  assume cs G h; refine Rla_generic_sound cs (rfy_rclause □ G ₁) (rfy_rclause □ G ₂) h
end;

/*
  The Alethe la_* rules
*/

require open alethe.core;

opaque symbol la_disequality (t1 t2: τ real) : π̇ (((t1 = t2) ∨ ¬ (t1 ≤ᵣ t2) ∨ ¬ (t2 ≤ᵣ t1)) ⸬ □) ≔
begin
  assume t1 t2;
  apply ∨ᵢ₁;
  rewrite ∨_com;
  rewrite ∨_assoc;
  rewrite imp_eq_or;
  rewrite imp_eq_or;
  refine le_antisymmetric t1 t2
end;

opaque symbol la_totality (t1 t2: τ real) : π̇ (((t1 ≤ᵣ t2) ∨ (t2 ≤ᵣ t1)) ⸬ □) ≔
begin
  assume t1 t2;
  apply ∨ᵢ₁;
  refine le_total t1 t2
end;

// la_generic as one tactic: `(cl (not (<= x y)) (not (<= y (- x 1)))) :args (1 1)`
private symbol la_generic_smoke (x y : τ real) : π̇ ((¬ (x ≤ᵣ y)) ⸬ (¬ (y ≤ᵣ x −ᵣ lit (Stdlib.Z.1 / Stdlib.Pos.1))) ⸬ □) ≔
begin
  assume x y;
  refine Rla_generic ((Stdlib.Z.1 / Stdlib.Pos.1) ⸬ (Stdlib.Z.1 / Stdlib.Pos.1) ⸬ □)
    ((¬ (x ≤ᵣ y)) ⸬ (¬ (y ≤ᵣ x −ᵣ lit (Stdlib.Z.1 / Stdlib.Pos.1))) ⸬ □) ⊤ᵢ
end;
