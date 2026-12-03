/*
  ℚ as a quotient type (Stdlib.Quotient). A fraction is a pair `n ‚ d` of a
  numerator n : ℤ and a denominator d : ℙ, and two fractions are the same
  rational when they cross-multiply to the same integer:
    n₁/d₁ = n₂/d₂   iff   n₁ * d₂ = n₂ * d₁.
*/

require open Stdlib.Bool Stdlib.Nat Stdlib.Z Stdlib.Prop Stdlib.Prod Stdlib.Quotient Stdlib.Comp Stdlib.Impred;
// Qualified: zgcd.lp has its own `abs`, `sub`, `eq_trans`, `mul_cancel_l`, …
require alethe.zgcd as Zg;

opaque symbol *_swap a b c d : π ((a * b) * (c * d) = (a * c) * (b * d)) ≔
begin
  assume a b c d;
  rewrite *_assoc a b (c * d);
  rewrite left *_assoc b c d;
  rewrite *_com b c;
  rewrite *_assoc c b d;
  rewrite left *_assoc a c (b * d);
  reflexivity
end;


symbol ≅ : τ (int × pos) → τ (int × pos) → Prop; notation ≅ infix 10;
rule $x ≅ $y ↪ ($x ₁) * Zpos ($y ₂) = ($y ₁) * Zpos ($x ₂);

opaque symbol ≅_refl x : π (x ≅ x) ≔
begin
  assume x; reflexivity
end;

opaque symbol ≅_sym x y : π (x ≅ y) → π (y ≅ x) ≔
begin
  assume x y h; symmetry; refine h
end;

opaque symbol ≅_trans x y z : π (x ≅ y) → π (y ≅ z) → π (x ≅ z) ≔
begin
  induction; assume a p; induction; assume b q; induction; assume c r;
  change π (a * Zpos q = b * Zpos p) → π (b * Zpos r = c * Zpos q) → π (a * Zpos r = c * Zpos p);
  assume hab hbc;
  refine *_reg_r (a * Zpos r) (c * Zpos p) (Zpos q) (Zpos≠Z0 q) _;
  rewrite *_assoc a (Zpos r) (Zpos q);
  rewrite *_com (Zpos r) (Zpos q);
  rewrite left *_assoc a (Zpos q) (Zpos r);
  rewrite hab;
  rewrite *_assoc b (Zpos p) (Zpos r);
  rewrite *_com (Zpos p) (Zpos r);
  rewrite left *_assoc b (Zpos r) (Zpos p);
  rewrite hbc;
  rewrite *_assoc c (Zpos q) (Zpos p);
  rewrite *_assoc c (Zpos p) (Zpos q);
  rewrite *_com (Zpos q) (Zpos p);
  reflexivity
end;

symbol rat : Set ≔ (int × pos) ⫽ (≅);
symbol ℚ : TYPE ≔ τ rat;

// The rational n/d, for a positive denominator d.
symbol / (n : ℤ) (d : ℙ) : ℚ ≔ class (≅) (n ‚ d); notation / infix right 30;

symbol 0⫽1 : ℚ ≔ 0 / H;
symbol 1⫽1 : ℚ ≔ 1 / H;

symbol inj_z (x : ℤ) : ℚ ≔ x / H;

coerce_rule coerce ℤ (Quot (≅)) $x ↪ inj_z $x;

/* ------------------------------------------------------------------------
   Canonical representatives, as an extra: the operations below do not
   reduce their result. `qred` divides numerator and denominator by their
   gcd (zgcd.lp's Stein gcd, through its cofactor function
   `red_by_Stein_v2 p d = p / gcd p d`). lra.lp applies it to the
   coefficients of a normal form for the rules that must decide an
   equality by computation (`evaluate`, `poly_simp`): two equal rationals
   become *convertible*, not just equal by `sound`.
   ------------------------------------------------------------------------ */

symbol qred : τ (int × pos) → τ (int × pos);
rule qred (Z0 ‚ _) ↪ Z0 ‚ H
with qred (Zpos $p ‚ $d) ↪ Zpos (Zg.red_by_Stein_v2 $p $d) ‚ Zg.red_by_Stein_v2 $d $p
with qred (Zneg $p ‚ $d) ↪ Zneg (Zg.red_by_Stein_v2 $p $d) ‚ Zg.red_by_Stein_v2 $d $p;

opaque symbol qred_≅ x : π (qred x ≅ x) ≔
begin
  induction; induction
  { assume d; reflexivity }
  { assume p d;
    change π (Zpos (mul (Zg.red_by_Stein_v2 p d) d) = Zpos (mul p (Zg.red_by_Stein_v2 d p)));
    apply feq Zpos; refine Zg.red_by_Stein_v2_cross p d }
  { assume p d;
    change π (Zneg (mul (Zg.red_by_Stein_v2 p d) d) = Zneg (mul p (Zg.red_by_Stein_v2 d p)));
    apply feq Zneg; refine Zg.red_by_Stein_v2_cross p d }
end;

opaque symbol qred_class x : π (class (≅) (qred x) = class (≅) x) ≔
begin
  assume x; refine sound (≅) (qred x) x (qred_≅ x)
end;

// The same on ℚ, for the coefficients of lra.lp's normal forms.
symbol qredQ : ℚ → ℚ;
rule qredQ (cl $x) ↪ class (≅) (qred $x);

opaque symbol qredQ_id q : π (qredQ q = q) ≔
begin
  induction; assume x; refine qred_class x
end;

/* ------------------------------------------------------------------------
   Operations on ℚ
   ------------------------------------------------------------------------ */

symbol 𝕢+ : ℚ → ℚ → ℚ; notation 𝕢+ infix right 20;
rule (cl $x) 𝕢+ (cl $y) ↪ class (≅) ((($x ₁) * Zpos ($y ₂) + ($y ₁) * Zpos ($x ₂)) ‚ mul ($x ₂) ($y ₂));

symbol *𝕢 : ℚ → ℚ → ℚ; notation *𝕢 infix right 22;
rule (cl $x) *𝕢 (cl $y) ↪ class (≅) ((($x ₁) * ($y ₁)) ‚ mul ($x ₂) ($y ₂));

symbol —𝕢 : ℚ → ℚ; notation —𝕢 prefix 24;
rule —𝕢 (cl $x) ↪ class (≅) ((— ($x ₁)) ‚ ($x ₂));

symbol 𝕢- (x y : ℚ) : ℚ ≔ x 𝕢+ —𝕢 y; notation 𝕢- infix left 20;

symbol 𝕢≐ : ℚ → ℚ → Comp; notation 𝕢≐ infix 10;
rule (cl $x) 𝕢≐ (cl $y) ↪ ($x ₁) * Zpos ($y ₂) ≐ ($y ₁) * Zpos ($x ₂);

opaque symbol 𝕢+_compat x x' : π (x ≅ x') → Π y y', π (y ≅ y') →
  π (cl x 𝕢+ cl y = cl x' 𝕢+ cl y') ≔
begin
  induction; assume a p; induction; assume a' p' rx;
  induction; assume b q; induction; assume b' q' ry;
  have hx : π (a * Zpos p' = a' * Zpos p) { refine rx };
  have hy : π (b * Zpos q' = b' * Zpos q) { refine ry };
  apply sound;
  change π ((a * Zpos q + b * Zpos p) * (Zpos p' * Zpos q')
            = (a' * Zpos q' + b' * Zpos p') * (Zpos p * Zpos q));
  rewrite *_distr_r (a * Zpos q) (b * Zpos p) (Zpos p' * Zpos q');
  rewrite *_distr_r (a' * Zpos q') (b' * Zpos p') (Zpos p * Zpos q);
  rewrite *_swap a (Zpos q) (Zpos p') (Zpos q');
  rewrite *_com (Zpos p') (Zpos q');
  rewrite *_swap b (Zpos p) (Zpos q') (Zpos p');
  rewrite *_swap a' (Zpos q') (Zpos p) (Zpos q);
  rewrite *_com (Zpos q') (Zpos q);
  rewrite *_com (Zpos p) (Zpos q);
  rewrite *_swap b' (Zpos p') (Zpos q) (Zpos p);
  rewrite *_com (Zpos p') (Zpos p);
  rewrite hx; rewrite hy; reflexivity
end;

opaque symbol *𝕢_compat x x' : π (x ≅ x') → Π y y', π (y ≅ y') →
  π (cl x *𝕢 cl y = cl x' *𝕢 cl y') ≔
begin
  induction; assume a p; induction; assume a' p' rx;
  induction; assume b q; induction; assume b' q' ry;
  have hx : π (a * Zpos p' = a' * Zpos p) { refine rx };
  have hy : π (b * Zpos q' = b' * Zpos q) { refine ry };
  apply sound;
  change π ((a * b) * (Zpos p' * Zpos q') = (a' * b') * (Zpos p * Zpos q));
  rewrite *_swap a b (Zpos p') (Zpos q');
  rewrite *_swap a' b' (Zpos p) (Zpos q);
  rewrite hx; rewrite hy; reflexivity
end;

opaque symbol —𝕢_compat x x' : π (x ≅ x') → π (—𝕢 cl x = —𝕢 cl x') ≔
begin
  induction; assume a p; induction; assume a' p' rx;
  have hx : π (a * Zpos p' = a' * Zpos p) { refine rx };
  apply sound;
  change π ((— a) * Zpos p' = (— a') * Zpos p);
  rewrite left neg_mul_l a (Zpos p');
  rewrite left neg_mul_l a' (Zpos p);
  rewrite hx; reflexivity
end;

opaque symbol 𝕢≐_compat x x' : π (x ≅ x') → Π y y', π (y ≅ y') →
  π ((cl x 𝕢≐ cl y) = (cl x' 𝕢≐ cl y')) ≔
begin
  induction; assume a p; induction; assume a' p' rx;
  induction; assume b q; induction; assume b' q' ry;
  have hx : π (a * Zpos p' = a' * Zpos p) { refine rx };
  have hy : π (b * Zpos q' = b' * Zpos q) { refine ry };
  change π ((a * Zpos q ≐ b * Zpos p) = (a' * Zpos q' ≐ b' * Zpos p'));
  rewrite ≐_compat_mul (a * Zpos q) (b * Zpos p) (mul p' q');
  rewrite ≐_compat_mul (a' * Zpos q') (b' * Zpos p') (mul p q);
  change π (((a * Zpos q) * (Zpos p' * Zpos q') ≐ (b * Zpos p) * (Zpos p' * Zpos q'))
          = ((a' * Zpos q') * (Zpos p * Zpos q) ≐ (b' * Zpos p') * (Zpos p * Zpos q)));
  rewrite *_swap a (Zpos q) (Zpos p') (Zpos q');
  rewrite *_com (Zpos p') (Zpos q');
  rewrite *_swap b (Zpos p) (Zpos q') (Zpos p');
  rewrite *_swap a' (Zpos q') (Zpos p) (Zpos q);
  rewrite *_com (Zpos q') (Zpos q);
  rewrite *_com (Zpos p) (Zpos q);
  rewrite *_swap b' (Zpos p') (Zpos q) (Zpos p);
  rewrite *_com (Zpos p') (Zpos p);
  rewrite hx; rewrite hy; reflexivity
end;

opaque symbol 𝕢+_lift2 (x y : τ rat) :
  π (x 𝕢+ y = @lift2 _ (≅) ≅_refl rat
                (λ x y, class (≅) (((x ₁) * Zpos (y ₂) + (y ₁) * Zpos (x ₂)) ‚ mul (x ₂) (y ₂)))
                𝕢+_compat x y) ≔
begin
  induction; assume x; induction; assume y; reflexivity
end;

opaque symbol *𝕢_lift2 (x y : τ rat) :
  π (x *𝕢 y = @lift2 _ (≅) ≅_refl rat
                (λ x y, class (≅) (((x ₁) * (y ₁)) ‚ mul (x ₂) (y ₂)))
                *𝕢_compat x y) ≔
begin
  induction; assume x; induction; assume y; reflexivity
end;

opaque symbol —𝕢_lift (x : τ rat) :
  π (—𝕢 x = @lift _ (≅) rat (λ x, class (≅) ((— (x ₁)) ‚ (x ₂))) —𝕢_compat x) ≔
begin
  induction; assume x; reflexivity
end;

opaque symbol 𝕢≐_lift2 (x y : τ rat) :
  π ((x 𝕢≐ y) = @lift2 _ (≅) ≅_refl comp
                  (λ x y, (x ₁) * Zpos (y ₂) ≐ (y ₁) * Zpos (x ₂))
                  𝕢≐_compat x y) ≔
begin
  induction; assume x; induction; assume y; reflexivity
end;

// Directional comparison operators, from 𝕢≐. Unlike Stdlib.Z, which defines
// ≤ ≥ > by negating < and ≤, each one tests the comparison with its own Comp
// test (isLe, isLt, isGe, isGt): a comparison of two constants then computes
// to ⊤ or ⊥, e.g. `3/2 𝕢≥ 1/2` reduces to ⊤ where `¬ (3/2 𝕢< 1/2)` would stop
// at `⊥ ⇒ ⊥`. x/p ≤ y/q compares x * q with y * p, so they need no
// compatibility lemma of their own: 𝕢≐ already computes on the classes.

symbol 𝕢≤ x y ≔ istrue (isLe (x 𝕢≐ y));
notation 𝕢≤ infix 10;

symbol 𝕢< x y ≔ istrue (isLt (x 𝕢≐ y));
notation 𝕢< infix 10;

symbol 𝕢≥ x y ≔ istrue (isGe (x 𝕢≐ y));
notation 𝕢≥ infix 10;

symbol 𝕢> x y ≔ istrue (isGt (x 𝕢≐ y));
notation 𝕢> infix 10;

// Ring laws

opaque symbol div_0_num d : π (0 / d = 0⫽1) ≔
begin
  assume d; apply sound; reflexivity
end;

opaque symbol 𝕢+_com (x y : τ rat) : π (x 𝕢+ y = y 𝕢+ x) ≔
begin
  induction; induction; assume a p; induction; induction; assume b q;
  change π (class (≅) ((a * Zpos q + b * Zpos p) ‚ mul p q)
            = class (≅) ((b * Zpos p + a * Zpos q) ‚ mul q p));
  rewrite +_com (a * Zpos q) (b * Zpos p);
  rewrite mul_com p q;
  reflexivity
end;

opaque symbol 𝕢+_assoc (x y z : τ rat) : π ((x 𝕢+ y) 𝕢+ z = x 𝕢+ (y 𝕢+ z)) ≔
begin
  induction; induction; assume a p; induction; induction; assume b q;
  induction; induction; assume c r;
  change π (class (≅) (((a * Zpos q + b * Zpos p) * Zpos r + c * (Zpos p * Zpos q)) ‚ mul (mul p q) r)
            = class (≅) ((a * (Zpos q * Zpos r) + (b * Zpos r + c * Zpos q) * Zpos p) ‚ mul p (mul q r)));
  rewrite mul_assoc p q r;
  rewrite *_distr_r (a * Zpos q) (b * Zpos p) (Zpos r);
  rewrite +_assoc ((a * Zpos q) * Zpos r) ((b * Zpos p) * Zpos r) (c * (Zpos p * Zpos q));
  rewrite *_distr_r (b * Zpos r) (c * Zpos q) (Zpos p);
  rewrite *_assoc a (Zpos q) (Zpos r);
  rewrite *_assoc b (Zpos p) (Zpos r);
  rewrite *_assoc b (Zpos r) (Zpos p);
  rewrite *_com (Zpos r) (Zpos p);
  rewrite *_assoc c (Zpos q) (Zpos p);
  rewrite *_com (Zpos q) (Zpos p);
  reflexivity
end;

opaque symbol 𝕢+_neutral_l (x : τ rat) : π (0⫽1 𝕢+ x = x) ≔
begin
  induction; induction; assume a p;
  change π (class (≅) ((a * Zpos H) ‚ p) = class (≅) (a ‚ p));
  rewrite *_neutral a; reflexivity
end;

opaque symbol 𝕢+_neutral_r (x : τ rat) : π (x 𝕢+ 0⫽1 = x) ≔
begin
  assume x; rewrite 𝕢+_com x 0⫽1; refine 𝕢+_neutral_l x
end;

opaque symbol 𝕢+_opp_r (x : τ rat) : π (x 𝕢+ (—𝕢 x) = 0⫽1) ≔
begin
  induction; induction; assume a p; apply sound;
  change π ((a * Zpos p + (— a) * Zpos p) * Zpos H = Z0);
  rewrite left neg_mul_l a (Zpos p);
  rewrite -_same (a * Zpos p);
  reflexivity
end;

opaque symbol *𝕢_com (x y : τ rat) : π (x *𝕢 y = y *𝕢 x) ≔
begin
  induction; induction; assume a p; induction; induction; assume b q;
  change π (class (≅) ((a * b) ‚ mul p q) = class (≅) ((b * a) ‚ mul q p));
  rewrite *_com a b; rewrite mul_com p q; reflexivity
end;

opaque symbol *𝕢_assoc (x y z : τ rat) : π ((x *𝕢 y) *𝕢 z = x *𝕢 (y *𝕢 z)) ≔
begin
  induction; induction; assume a p; induction; induction; assume b q;
  induction; induction; assume c r;
  change π (class (≅) (((a * b) * c) ‚ mul (mul p q) r)
            = class (≅) ((a * (b * c)) ‚ mul p (mul q r)));
  rewrite *_assoc a b c; rewrite mul_assoc p q r; reflexivity
end;

opaque symbol *𝕢_neutral_r (x : τ rat) : π (x *𝕢 1⫽1 = x) ≔
begin
  induction; induction; assume a p;
  change π (class (≅) ((a * Zpos H) ‚ mul p H) = class (≅) (a ‚ p));
  rewrite *_neutral a; rewrite mul_H_right p; reflexivity
end;

opaque symbol *𝕢_neutral_l (x : τ rat) : π (1⫽1 *𝕢 x = x) ≔
begin
  assume x; rewrite *𝕢_com 1⫽1 x; refine *𝕢_neutral_r x
end;

opaque symbol distr*𝕢𝕢+ (x y z : τ rat) : π (x *𝕢 (y 𝕢+ z) = x *𝕢 y 𝕢+ x *𝕢 z) ≔
begin
  induction; induction; assume a p; induction; induction; assume b q;
  induction; induction; assume c r;
  apply sound;
  change π ((a * (b * Zpos r + c * Zpos q)) * ((Zpos p * Zpos q) * (Zpos p * Zpos r))
            = ((a * b) * (Zpos p * Zpos r) + (a * c) * (Zpos p * Zpos q)) * (Zpos p * (Zpos q * Zpos r)));
  rewrite *_com (a * b) (Zpos p * Zpos r);
  rewrite *_assoc (Zpos p) (Zpos r) (a * b);
  rewrite *_com (Zpos r) (a * b);
  rewrite *_assoc a b (Zpos r);
  rewrite *_com (a * c) (Zpos p * Zpos q);
  rewrite *_assoc (Zpos p) (Zpos q) (a * c);
  rewrite *_com (Zpos q) (a * c);
  rewrite *_assoc a c (Zpos q);
  rewrite left *_distr_l (Zpos p) (a * (b * Zpos r)) (a * (c * Zpos q));
  rewrite left *_distr_l a (b * Zpos r) (c * Zpos q);
  rewrite *_swap (Zpos p) (Zpos q) (Zpos p) (Zpos r);
  rewrite *_assoc (Zpos p) (Zpos p) (Zpos q * Zpos r);
  rewrite left *_assoc (a * (b * Zpos r + c * Zpos q)) (Zpos p) (Zpos p * (Zpos q * Zpos r));
  rewrite *_com (a * (b * Zpos r + c * Zpos q)) (Zpos p);
  reflexivity
end;

/* ------------------------------------------------------------------------
   Order on ℚ
   ------------------------------------------------------------------------ */

// The Comp tests against their negations. A comparison is one of Eq, Lt, Gt,
// so these need no classical logic.

opaque symbol ¬isGt_iff_isLe c : π (¬ istrue (isGt c) ⇔ istrue (isLe c)) ≔
begin
  induction
  { apply ∧ᵢ { assume h; refine ⊤ᵢ } { assume h k; refine k } }
  { apply ∧ᵢ { assume h; refine ⊤ᵢ } { assume h k; refine k } }
  { apply ∧ᵢ { assume h; refine ⊥ₑ (h ⊤ᵢ) } { assume h; refine ⊥ₑ h } }
end;

opaque symbol ¬isLt_iff_isGe c : π (¬ istrue (isLt c) ⇔ istrue (isGe c)) ≔
begin
  induction
  { apply ∧ᵢ { assume h; refine ⊤ᵢ } { assume h k; refine k } }
  { apply ∧ᵢ { assume h; refine ⊥ₑ (h ⊤ᵢ) } { assume h; refine ⊥ₑ h } }
  { apply ∧ᵢ { assume h; refine ⊤ᵢ } { assume h k; refine k } }
end;

opaque symbol ¬isLe_iff_isGt c : π (¬ istrue (isLe c) ⇔ istrue (isGt c)) ≔
begin
  induction
  { apply ∧ᵢ { assume h; refine ⊥ₑ (h ⊤ᵢ) } { assume h; refine ⊥ₑ h } }
  { apply ∧ᵢ { assume h; refine ⊥ₑ (h ⊤ᵢ) } { assume h; refine ⊥ₑ h } }
  { apply ∧ᵢ { assume h; refine ⊤ᵢ } { assume h k; refine k } }
end;

opaque symbol ¬isGe_iff_isLt c : π (¬ istrue (isGe c) ⇔ istrue (isLt c)) ≔
begin
  induction
  { apply ∧ᵢ { assume h; refine ⊥ₑ (h ⊤ᵢ) } { assume h; refine ⊥ₑ h } }
  { apply ∧ᵢ { assume h; refine ⊤ᵢ } { assume h k; refine k } }
  { apply ∧ᵢ { assume h; refine ⊥ₑ (h ⊤ᵢ) } { assume h; refine ⊥ₑ h } }
end;

// From isLe to Stdlib.Z's ≤ (¬ isGt) and back.
opaque symbol isLe_elim c : π (istrue (isLe c)) → π (¬ istrue (isGt c)) ≔
begin
  assume c; refine ∧ₑ₂ (¬isGt_iff_isLe c)
end;

opaque symbol isLe_intro c : π (¬ istrue (isGt c)) → π (istrue (isLe c)) ≔
begin
  assume c; refine ∧ₑ₁ (¬isGt_iff_isLe c)
end;

// On fractions the comparisons are the ℤ ones on the cross products.

opaque symbol 𝕢≤_frac a p b q : π ((a / p 𝕢≤ b / q) ⇔ (a * Zpos q ≤ b * Zpos p)) ≔
begin
  assume a p b q; refine ⇔_sym (¬isGt_iff_isLe (a * Zpos q ≐ b * Zpos p))
end;

opaque symbol 𝕢<_frac a p b q : π ((a / p 𝕢< b / q) = (a * Zpos q < b * Zpos p)) ≔
begin
  assume a p b q; reflexivity
end;

// Scaling by a positive integer, for ≤ and < on ℤ.

opaque symbol Z≤_mul a b r : π ((a ≤ b) = (a * Zpos r ≤ b * Zpos r)) ≔
begin
  assume a b r;
  change π ((¬ istrue (isGt (a ≐ b))) = ¬ istrue (isGt (a * Zpos r ≐ b * Zpos r)));
  rewrite ≐_compat_mul a b r; reflexivity
end;

opaque symbol Z<_mul a b r : π ((a < b) = (a * Zpos r < b * Zpos r)) ≔
begin
  assume a b r;
  change π (istrue (isLt (a ≐ b)) = istrue (isLt (a * Zpos r ≐ b * Zpos r)));
  rewrite ≐_compat_mul a b r; reflexivity
end;

opaque symbol *_rot a u v : π ((a * u) * v = (a * v) * u) ≔
begin
  assume a u v; rewrite *_assoc a u v; rewrite *_com u v; rewrite left *_assoc a v u;
  reflexivity
end;

// 𝕢≐

opaque symbol 𝕢≐_refl (x : τ rat) : π ((x 𝕢≐ x) = Eq) ≔
begin
  induction; induction; assume a p; refine ≐_refl (a * Zpos p)
end;

opaque symbol 𝕢≐_com (x y : τ rat) : π ((x 𝕢≐ y) = opp (y 𝕢≐ x)) ≔
begin
  induction; induction; assume a p; induction; induction; assume b q;
  refine ≐_com (a * Zpos q) (b * Zpos p)
end;

opaque symbol 𝕢≐_decides (x y : τ rat) : π ((x 𝕢≐ y) = Eq) → π (x = y) ≔
begin
  induction; induction; assume a p; induction; induction; assume b q h;
  apply sound; refine ≐_decides (a * Zpos q) (b * Zpos p) h
end;

opaque symbol 𝕢≐_sub (x y : τ rat) : π ((x 𝕢≐ y) = (x 𝕢- y 𝕢≐ 0⫽1)) ≔
begin
  induction; induction; assume a p; induction; induction; assume b q;
  change π ((a * Zpos q ≐ b * Zpos p) = ((a * Zpos q + (— b) * Zpos p) * Zpos H ≐ Z0));
  rewrite ≐_mul_Zpos (a * Zpos q + (— b) * Zpos p) H;
  rewrite left neg_mul_l b (Zpos p);
  refine ≐_sub (a * Zpos q) (b * Zpos p)
end;

opaque symbol 𝕢≐_opp (x y : τ rat) : π ((—𝕢 x 𝕢≐ —𝕢 y) = opp (x 𝕢≐ y)) ≔
begin
  induction; induction; assume a p; induction; induction; assume b q;
  change π (((— a) * Zpos q ≐ (— b) * Zpos p) = opp (a * Zpos q ≐ b * Zpos p));
  rewrite left neg_mul_l a (Zpos q); rewrite left neg_mul_l b (Zpos p);
  refine ≐_opp (a * Zpos q) (b * Zpos p)
end;

opaque symbol 𝕢≐_compat_add (x y z : τ rat) : π ((x 𝕢≐ y) = (x 𝕢+ z 𝕢≐ y 𝕢+ z)) ≔
begin
  induction; induction; assume a p; induction; induction; assume b q;
  induction; induction; assume c r;
  change π ((a * Zpos q ≐ b * Zpos p)
            = ((a * Zpos r + c * Zpos p) * (Zpos q * Zpos r)
               ≐ (b * Zpos r + c * Zpos q) * (Zpos p * Zpos r)));
  rewrite *_distr_r (a * Zpos r) (c * Zpos p) (Zpos q * Zpos r);
  rewrite *_distr_r (b * Zpos r) (c * Zpos q) (Zpos p * Zpos r);
  rewrite *_swap a (Zpos r) (Zpos q) (Zpos r);
  rewrite *_swap b (Zpos r) (Zpos p) (Zpos r);
  rewrite *_swap c (Zpos q) (Zpos p) (Zpos r);
  rewrite ≐_compat_mul (a * Zpos q) (b * Zpos p) (mul r r);
  rewrite ≐_compat_add ((a * Zpos q) * Zpos (mul r r)) ((b * Zpos p) * Zpos (mul r r))
                       ((c * Zpos p) * (Zpos q * Zpos r));
  reflexivity
end;

opaque symbol 𝕢≐_compat_mul (x y c : τ rat) : π (0⫽1 𝕢< c) → π ((x 𝕢≐ y) = (x *𝕢 c 𝕢≐ y *𝕢 c)) ≔
begin
  induction; induction; assume a p; induction; induction; assume b q;
  induction; induction; induction
  { assume s h; refine ⊥ₑ h }
  { assume t s h;
    change π ((a * Zpos q ≐ b * Zpos p)
              = ((a * Zpos t) * (Zpos q * Zpos s) ≐ (b * Zpos t) * (Zpos p * Zpos s)));
    rewrite *_swap a (Zpos t) (Zpos q) (Zpos s);
    rewrite *_swap b (Zpos t) (Zpos p) (Zpos s);
    rewrite ≐_compat_mul (a * Zpos q) (b * Zpos p) (mul t s);
    reflexivity }
  { assume t s h; refine ⊥ₑ h }
end;

// Order properties

opaque symbol 𝕢≤_refl (x : τ rat) : π (x 𝕢≤ x) ≔
begin
  assume x; change π (istrue (isLe (x 𝕢≐ x))); rewrite 𝕢≐_refl x; refine ⊤ᵢ
end;

opaque symbol 𝕢<_irrefl (x : τ rat) : π (¬ (x 𝕢< x)) ≔
begin
  assume x; change π (¬ (istrue (isLt (x 𝕢≐ x)))); rewrite 𝕢≐_refl x; assume h; refine h
end;

opaque symbol 𝕢=_≤ (x y : τ rat) : π (x = y) → π (x 𝕢≤ y) ≔
begin
  assume x y h; rewrite h; refine 𝕢≤_refl y
end;

opaque symbol 𝕢<_≤ (x y : τ rat) : π (x 𝕢< y) → π (x 𝕢≤ y) ≔
begin
  assume x y;
  refine ind_Comp (λ c, istrue (isLt c) ⇒ istrue (isLe c)) _ _ _ (x 𝕢≐ y)
  { assume h; refine ⊤ᵢ } { assume h; refine ⊤ᵢ } { assume h; refine h }
end;

opaque symbol 𝕢≤_antisym (x y : τ rat) : π (x 𝕢≤ y) → π (y 𝕢≤ x) → π (x = y) ≔
begin
  induction; induction; assume a p; induction; induction; assume b q h1 h2;
  apply sound;
  refine ≤_antisym (a * Zpos q) (b * Zpos p)
    (isLe_elim (a * Zpos q ≐ b * Zpos p) h1) (isLe_elim (b * Zpos p ≐ a * Zpos q) h2)
end;

opaque symbol 𝕢≤_trans (x y z : τ rat) : π (x 𝕢≤ y) → π (y 𝕢≤ z) → π (x 𝕢≤ z) ≔
begin
  induction; induction; assume a p; induction; induction; assume b q;
  induction; induction; assume c r;
  assume hxy hyz; refine isLe_intro (a * Zpos r ≐ c * Zpos p) _;
  change π (a * Zpos r ≤ c * Zpos p);
  rewrite Z≤_mul (a * Zpos r) (c * Zpos p) q;
  rewrite *_rot a (Zpos r) (Zpos q); rewrite *_rot c (Zpos p) (Zpos q);
  refine ≤_trans ((a * Zpos q) * Zpos r) ((b * Zpos p) * Zpos r) ((c * Zpos q) * Zpos p) _ _
  { rewrite left Z≤_mul (a * Zpos q) (b * Zpos p) r;
    refine isLe_elim (a * Zpos q ≐ b * Zpos p) hxy }
  { rewrite *_rot b (Zpos p) (Zpos r); rewrite left Z≤_mul (b * Zpos r) (c * Zpos q) p;
    refine isLe_elim (b * Zpos r ≐ c * Zpos q) hyz }
end;

opaque symbol 𝕢<_trans_1 (x y z : τ rat) : π (x 𝕢< y) → π (y 𝕢≤ z) → π (x 𝕢< z) ≔
begin
  induction; induction; assume a p; induction; induction; assume b q;
  induction; induction; assume c r;
  assume hxy hyz; change π (a * Zpos r < c * Zpos p);
  rewrite Z<_mul (a * Zpos r) (c * Zpos p) q;
  rewrite *_rot a (Zpos r) (Zpos q); rewrite *_rot c (Zpos p) (Zpos q);
  refine <_trans_1 ((a * Zpos q) * Zpos r) ((b * Zpos p) * Zpos r) ((c * Zpos q) * Zpos p) _ _
  { rewrite left Z<_mul (a * Zpos q) (b * Zpos p) r; refine hxy }
  { rewrite *_rot b (Zpos p) (Zpos r); rewrite left Z≤_mul (b * Zpos r) (c * Zpos q) p;
    refine isLe_elim (b * Zpos r ≐ c * Zpos q) hyz }
end;

opaque symbol 𝕢<_trans_2 (x y z : τ rat) : π (x 𝕢≤ y) → π (y 𝕢< z) → π (x 𝕢< z) ≔
begin
  induction; induction; assume a p; induction; induction; assume b q;
  induction; induction; assume c r;
  assume hxy hyz; change π (a * Zpos r < c * Zpos p);
  rewrite Z<_mul (a * Zpos r) (c * Zpos p) q;
  rewrite *_rot a (Zpos r) (Zpos q); rewrite *_rot c (Zpos p) (Zpos q);
  refine <_trans_2 ((a * Zpos q) * Zpos r) ((b * Zpos p) * Zpos r) ((c * Zpos q) * Zpos p) _ _
  { rewrite left Z≤_mul (a * Zpos q) (b * Zpos p) r;
    refine isLe_elim (a * Zpos q ≐ b * Zpos p) hxy }
  { rewrite *_rot b (Zpos p) (Zpos r); rewrite left Z<_mul (b * Zpos r) (c * Zpos q) p;
    refine hyz }
end;

opaque symbol 𝕢≤_total (x y : τ rat) : π (x 𝕢≤ y ∨ y 𝕢≤ x) ≔
begin
  assume x y;
  change π (istrue (isLe (x 𝕢≐ y)) ∨ istrue (isLe (y 𝕢≐ x)));
  rewrite 𝕢≐_com y x;
  refine ind_Comp (λ c, istrue (isLe c) ∨ istrue (isLe (opp c))) _ _ _ (x 𝕢≐ y)
  { apply ∨ᵢ₁; refine ⊤ᵢ }
  { apply ∨ᵢ₁; refine ⊤ᵢ }
  { apply ∨ᵢ₂; refine ⊤ᵢ }
end;

// x ≤ y is x = y or x < y.
opaque symbol 𝕢≤_cases (x y : τ rat) : π (x 𝕢≤ y) → π (x = y ∨ x 𝕢< y) ≔
begin
  assume x y h;
  refine ind_Comp (λ c, (x 𝕢≐ y) = c ⇒ istrue (isLe c) ⇒ (x = y ∨ x 𝕢< y)) _ _ _
           (x 𝕢≐ y) (eq_refl (x 𝕢≐ y)) h
  { assume e h'; apply ∨ᵢ₁; refine 𝕢≐_decides x y e }
  { assume e h'; apply ∨ᵢ₂; change π (istrue (isLt (x 𝕢≐ y))); rewrite e; refine ⊤ᵢ }
  { assume e h'; refine ⊥ₑ h' }
end;

opaque symbol 𝕢≥_≤ (x y : τ rat) : π ((x 𝕢≥ y) = (y 𝕢≤ x)) ≔
begin
  assume x y;
  change π (istrue (isGe (x 𝕢≐ y)) = istrue (isLe (y 𝕢≐ x)));
  rewrite 𝕢≐_com y x;
  refine ind_Comp (λ c, istrue (isGe c) = istrue (isLe (opp c))) _ _ _ (x 𝕢≐ y)
  { reflexivity } { reflexivity } { reflexivity }
end;

opaque symbol 𝕢>_isGt (x y : τ rat) : π ((x 𝕢> y) ⇔ istrue (isGt (x 𝕢≐ y))) ≔
begin
  assume x y; apply ∧ᵢ { refine (λ h, h) } { refine (λ h, h) }
end;

opaque symbol 𝕢>_< (x y : τ rat) : π ((x 𝕢> y) ⇔ (y 𝕢< x)) ≔
begin
  assume x y;
  change π (istrue (isGt (x 𝕢≐ y)) ⇔ istrue (isLt (y 𝕢≐ x)));
  rewrite 𝕢≐_com y x;
  refine ind_Comp (λ c, istrue (isGt c) ⇔ istrue (isLt (opp c))) _ _ _ (x 𝕢≐ y)
  { apply ∧ᵢ { refine (λ h, h) } { refine (λ h, h) } }
  { apply ∧ᵢ { refine (λ h, h) } { refine (λ h, h) } }
  { apply ∧ᵢ { refine (λ h, h) } { refine (λ h, h) } }
end;

// Negated comparisons: the Comp lemmas above, on x 𝕢≐ y.

opaque symbol ¬_𝕢≤_iff_𝕢> (x y : τ rat) : π (¬ (x 𝕢≤ y) ⇔ x 𝕢> y) ≔
begin
  assume x y; refine ¬isLe_iff_isGt (x 𝕢≐ y)
end;

opaque symbol ¬_𝕢<_iff_𝕢≥ (x y : τ rat) : π (¬ (x 𝕢< y) ⇔ x 𝕢≥ y) ≔
begin
  assume x y; refine ¬isLt_iff_isGe (x 𝕢≐ y)
end;

opaque symbol ¬_𝕢≥_iff_𝕢< (x y : τ rat) : π (¬ (x 𝕢≥ y) ⇔ x 𝕢< y) ≔
begin
  assume x y; refine ¬isGe_iff_isLt (x 𝕢≐ y)
end;

opaque symbol ¬_𝕢>_iff_𝕢≤ (x y : τ rat) : π (¬ (x 𝕢> y) ⇔ x 𝕢≤ y) ≔
begin
  assume x y; refine ¬isGt_iff_isLe (x 𝕢≐ y)
end;

// Compatibility with the ring operations

opaque symbol 𝕢≤_opp (x y : τ rat) : π ((—𝕢 x 𝕢≤ —𝕢 y) = (y 𝕢≤ x)) ≔
begin
  assume x y;
  change π (istrue (isLe (—𝕢 x 𝕢≐ —𝕢 y)) = istrue (isLe (y 𝕢≐ x)));
  rewrite 𝕢≐_opp x y; rewrite 𝕢≐_com y x; reflexivity
end;

opaque symbol 𝕢≤_compat_add (x y z : τ rat) : π (x 𝕢≤ y) → π (x 𝕢+ z 𝕢≤ y 𝕢+ z) ≔
begin
  assume x y z h; change π (istrue (isLe (x 𝕢+ z 𝕢≐ y 𝕢+ z)));
  rewrite left 𝕢≐_compat_add x y z; refine h
end;

opaque symbol 𝕢<_compat_add (x y z : τ rat) : π (x 𝕢< y) → π (x 𝕢+ z 𝕢< y 𝕢+ z) ≔
begin
  assume x y z h; change π (istrue (isLt (x 𝕢+ z 𝕢≐ y 𝕢+ z)));
  rewrite left 𝕢≐_compat_add x y z; refine h
end;

opaque symbol 𝕢≤_add (a b c d : τ rat) : π (a 𝕢≤ b) → π (c 𝕢≤ d) → π (a 𝕢+ c 𝕢≤ b 𝕢+ d) ≔
begin
  assume a b c d hab hcd;
  refine 𝕢≤_trans (a 𝕢+ c) (b 𝕢+ c) (b 𝕢+ d) (𝕢≤_compat_add a b c hab) _;
  rewrite 𝕢+_com b c; rewrite 𝕢+_com b d; refine 𝕢≤_compat_add c d b hcd
end;

opaque symbol 𝕢<_add (a b c d : τ rat) : π (a 𝕢< b) → π (c 𝕢≤ d) → π (a 𝕢+ c 𝕢< b 𝕢+ d) ≔
begin
  assume a b c d hab hcd;
  refine 𝕢<_trans_1 (a 𝕢+ c) (b 𝕢+ c) (b 𝕢+ d) (𝕢<_compat_add a b c hab) _;
  rewrite 𝕢+_com b c; rewrite 𝕢+_com b d; refine 𝕢≤_compat_add c d b hcd
end;

opaque symbol 𝕢+_sub_cancel (x y : τ rat) : π (x 𝕢+ (y 𝕢- x) = y) ≔
begin
  assume x y; change π (x 𝕢+ (y 𝕢+ —𝕢 x) = y);
  rewrite 𝕢+_com y (—𝕢 x); rewrite left 𝕢+_assoc x (—𝕢 x) y;
  rewrite 𝕢+_opp_r x; refine 𝕢+_neutral_l y
end;

opaque symbol 𝕢≤_sub_nonneg (x y : τ rat) : π (x 𝕢≤ y) → π (0⫽1 𝕢≤ y 𝕢- x) ≔
begin
  assume x y h; rewrite left 𝕢+_opp_r x; refine 𝕢≤_compat_add x y (—𝕢 x) h
end;

opaque symbol 𝕢<_sub_pos (x y : τ rat) : π (x 𝕢< y) → π (0⫽1 𝕢< y 𝕢- x) ≔
begin
  assume x y h; rewrite left 𝕢+_opp_r x; refine 𝕢<_compat_add x y (—𝕢 x) h
end;

opaque symbol *𝕢_zero_l (x : τ rat) : π (0⫽1 *𝕢 x = 0⫽1) ≔
begin
  induction; induction; assume a p; apply sound; reflexivity
end;

opaque symbol 𝕢≤_mul_pos (c x y : τ rat) : π (0⫽1 𝕢< c) → π (x 𝕢≤ y) → π (x *𝕢 c 𝕢≤ y *𝕢 c) ≔
begin
  assume c x y hc h; change π (istrue (isLe (x *𝕢 c 𝕢≐ y *𝕢 c)));
  rewrite left 𝕢≐_compat_mul x y c hc; refine h
end;

opaque symbol 𝕢<_mul_pos (c x y : τ rat) : π (0⫽1 𝕢< c) → π (x 𝕢< y) → π (x *𝕢 c 𝕢< y *𝕢 c) ≔
begin
  assume c x y hc h; change π (istrue (isLt (x *𝕢 c 𝕢≐ y *𝕢 c)));
  rewrite left 𝕢≐_compat_mul x y c hc; refine h
end;

opaque symbol 𝕢≤_mul_nonneg (c x y : τ rat) : π (0⫽1 𝕢≤ c) → π (x 𝕢≤ y) → π (c *𝕢 x 𝕢≤ c *𝕢 y) ≔
begin
  assume c x y hc h;
  rewrite *𝕢_com c x; rewrite *𝕢_com c y;
  refine ∨ₑ (𝕢≤_cases 0⫽1 c hc) _ _
  { assume e; rewrite left e; rewrite *𝕢_com x 0⫽1; rewrite *𝕢_com y 0⫽1;
    rewrite *𝕢_zero_l x; rewrite *𝕢_zero_l y; refine 𝕢≤_refl 0⫽1 }
  { assume hp; refine 𝕢≤_mul_pos c x y hp h }
end;

/* ------------------------------------------------------------------------
   Floor and ceiling
   ------------------------------------------------------------------------ */

// Some facts on ℤ.

opaque symbol compare_H_not_Gt p : π (¬ istrue (isGt (compare H p))) ≔
begin
  induction { assume x ih k; refine k } { assume x ih k; refine k } { assume k; refine k }
end;

// An integer below y is at most y - 1.
opaque symbol Z<_succ_≤ x y : π (x < y) → π (x + Zpos H ≤ y) ≔
begin
  assume x y h;
  have h' : π (istrue (isLt (x + — y ≐ Z0))) { rewrite left ≐_sub x y; refine h };
  change π (¬ istrue (isGt (x + Zpos H ≐ y)));
  rewrite ≐_sub (x + Zpos H) y;
  rewrite +_assoc x (Zpos H) (— y); rewrite +_com (Zpos H) (— y);
  rewrite left +_assoc x (— y) (Zpos H);
  refine ind_ℤ (λ w, istrue (isLt (w ≐ Z0)) ⇒ ¬ istrue (isGt (w + Zpos H ≐ Z0))) _ _ _ (x + — y) h'
  { assume k; refine ⊥ₑ k }
  { assume p k; refine ⊥ₑ k }
  { assume p k; change π (¬ istrue (isGt (sub H p ≐ Z0))); rewrite ≐_pos_sub H p;
    refine compare_H_not_Gt p }
end;

opaque symbol Z≤_add_l a x y : π (x ≤ y) → π (a + x ≤ a + y) ≔
begin
  assume a x y h; rewrite +_com a x; rewrite +_com a y; refine ≤_compat_add x y a h
end;

opaque symbol Z<_add_l a x y : π (x < y) → π (a + x < a + y) ≔
begin
  assume a x y h; rewrite +_com a x; rewrite +_com a y; refine <_compat_add x y a h
end;

opaque symbol Z<_add x y u v : π (x < y) → π (u ≤ v) → π (x + u < y + v) ≔
begin
  assume x y u v hxy huv;
  refine <_trans_1 (x + u) (y + u) (y + v) (<_compat_add x y u hxy) (Z≤_add_l y u v huv)
end;

opaque symbol +_double u v : π ((u + u) + (v + v) = (u + v) + (u + v)) ≔
begin
  assume u v; rewrite +_assoc u u (v + v); rewrite left +_assoc u v v;
  rewrite +_com (u + v) v; rewrite left +_assoc u v (u + v); reflexivity
end;

// Euclidean division of a positive number by a positive number, by binary
// long division: pdiv a b is a pair (q, r) with a = q * b + r and 0 ≤ r < b.

symbol divinv (n : ℤ) (b : ℙ) (x : τ (int × int)) : Prop ≔
  ((x ₁) * Zpos b + (x ₂) = n) ∧ (Z0 ≤ (x ₂)) ∧ ((x ₂) < Zpos b);

// One step: a remainder below 2b is brought below b.
symbol dstep (q r : ℤ) (b : ℙ) : τ (int × int) ≔
  case_Comp (r ≐ Zpos b) ((q + Zpos H) ‚ (r + — Zpos b)) (q ‚ r) ((q + Zpos H) ‚ (r + — Zpos b));

symbol pdivO : τ (int × int) → ℙ → τ (int × int);
rule pdivO ($q ‚ $r) $b ↪ dstep ($q + $q) ($r + $r) $b;

symbol pdivI : τ (int × int) → ℙ → τ (int × int);
rule pdivI ($q ‚ $r) $b ↪ dstep ($q + $q) (($r + $r) + Zpos H) $b;

symbol pdiv : ℙ → ℙ → τ (int × int);
rule pdiv H H ↪ Zpos H ‚ Z0
with pdiv H (O _) ↪ Z0 ‚ Zpos H
with pdiv H (I _) ↪ Z0 ‚ Zpos H
with pdiv (O $a) $b ↪ pdivO (pdiv $a $b) $b
with pdiv (I $a) $b ↪ pdivI (pdiv $a $b) $b;

opaque symbol dstep_sub q r b : π (¬ istrue (isLt (r ≐ Zpos b))) → π (r < Zpos b + Zpos b) →
  π (divinv (q * Zpos b + r) b ((q + Zpos H) ‚ (r + — Zpos b))) ≔
begin
  assume q r b hge h2; apply ∧ᵢ
  { change π ((q + Zpos H) * Zpos b + (r + — Zpos b) = q * Zpos b + r);
    rewrite *_distr_r q (Zpos H) (Zpos b);
    change π ((q * Zpos b + Zpos b) + (r + — Zpos b) = q * Zpos b + r);
    rewrite +_assoc (q * Zpos b) (Zpos b) (r + — Zpos b);
    rewrite +_com r (— Zpos b); rewrite left +_assoc (Zpos b) (— Zpos b) r;
    rewrite -_same (Zpos b); reflexivity }
  { apply ∧ᵢ
    { change π (¬ istrue (isGt (Z0 ≐ r + — Zpos b)));
      rewrite ≐_com Z0 (r + — Zpos b); rewrite left ≐_sub r (Zpos b);
      refine ind_Comp (λ c, ¬ istrue (isLt c) ⇒ ¬ istrue (isGt (opp c))) _ _ _ (r ≐ Zpos b) hge
      { assume h k; refine k } { assume h k; refine h ⊤ᵢ } { assume h k; refine k } }
    { change π (istrue (isLt (r + — Zpos b ≐ Zpos b)));
      rewrite ≐_compat_add (r + — Zpos b) (Zpos b) (Zpos b);
      rewrite +_assoc r (— Zpos b) (Zpos b); rewrite +_com (— Zpos b) (Zpos b);
      rewrite -_same (Zpos b); rewrite +Z0 r; refine h2 } }
end;

opaque symbol dstep_spec q r b : π (Z0 ≤ r) → π (r < Zpos b + Zpos b) →
  π (divinv (q * Zpos b + r) b (dstep q r b)) ≔
begin
  assume q r b h0 h2;
  refine ind_Comp (λ c, (r ≐ Zpos b) = c ⇒ divinv (q * Zpos b + r) b
                          (case_Comp c ((q + Zpos H) ‚ (r + — Zpos b)) (q ‚ r)
                                       ((q + Zpos H) ‚ (r + — Zpos b))))
         _ _ _ (r ≐ Zpos b) (eq_refl (r ≐ Zpos b))
  { assume e; refine dstep_sub q r b _ h2; rewrite e; assume k; refine k }
  { assume e; apply ∧ᵢ { reflexivity }
    { apply ∧ᵢ { refine h0 } { change π (istrue (isLt (r ≐ Zpos b))); rewrite e; refine ⊤ᵢ } } }
  { assume e; refine dstep_sub q r b _ h2; rewrite e; assume k; refine k }
end;

opaque symbol pdivO_spec a b x : π (divinv (Zpos a) b x) → π (divinv (Zpos (O a)) b (pdivO x b)) ≔
begin
  assume a b; induction; assume q r h;
  have h1 : π (q * Zpos b + r = Zpos a) { refine ∧ₑ₁ h };
  have h0 : π (Z0 ≤ r) { refine ∧ₑ₁ (∧ₑ₂ h) };
  have h2 : π (r < Zpos b) { refine ∧ₑ₂ (∧ₑ₂ h) };
  have e : π ((q + q) * Zpos b + (r + r) = Zpos (O a))
  { rewrite *_distr_r q q (Zpos b); rewrite +_double (q * Zpos b) r;
    rewrite h1; change π (Zpos (add a a) = Zpos (O a)); rewrite addnn a; reflexivity };
  rewrite left e;
  refine dstep_spec (q + q) (r + r) b _ _
  { refine ≤_compat_≤ r r h0 h0 }
  { refine Z<_add r (Zpos b) r (Zpos b) h2 (<_≤ r (Zpos b) h2) }
end;

opaque symbol pdivI_spec a b x : π (divinv (Zpos a) b x) → π (divinv (Zpos (I a)) b (pdivI x b)) ≔
begin
  assume a b; induction; assume q r h;
  have h1 : π (q * Zpos b + r = Zpos a) { refine ∧ₑ₁ h };
  have h0 : π (Z0 ≤ r) { refine ∧ₑ₁ (∧ₑ₂ h) };
  have h2 : π (r < Zpos b) { refine ∧ₑ₂ (∧ₑ₂ h) };
  have e : π ((q + q) * Zpos b + ((r + r) + Zpos H) = Zpos (I a))
  { rewrite *_distr_r q q (Zpos b);
    rewrite left +_assoc (q * Zpos b + q * Zpos b) (r + r) (Zpos H);
    rewrite +_double (q * Zpos b) r;
    rewrite h1; change π (Zpos (add (add a a) H) = Zpos (I a)); rewrite addnn a; reflexivity };
  rewrite left e;
  refine dstep_spec (q + q) ((r + r) + Zpos H) b _ _
  { refine ≤_compat_≤ (r + r) (Zpos H) (≤_compat_≤ r r h0 h0) (λ k, k) }
  { rewrite +_assoc r r (Zpos H);
    refine Z<_add r (Zpos b) (r + Zpos H) (Zpos b) h2
             (Z<_succ_≤ r (Zpos b) h2) }
end;

opaque symbol pdiv_spec a b : π (divinv (Zpos a) b (pdiv a b)) ≔
begin
  induction
  { assume a ih b; refine pdivI_spec a b (pdiv a b) (ih b) }
  { assume a ih b; refine pdivO_spec a b (pdiv a b) (ih b) }
  { induction
    { assume c ih; apply ∧ᵢ { reflexivity } { apply ∧ᵢ { assume k; refine k } { refine ⊤ᵢ } } }
    { assume c ih; apply ∧ᵢ { reflexivity } { apply ∧ᵢ { assume k; refine k } { refine ⊤ᵢ } } }
    { apply ∧ᵢ { reflexivity } { apply ∧ᵢ { assume k; refine k } { refine ⊤ᵢ } } } }
end;

// Floor of n / b, for n : ℤ and b : ℙ: the k with k * b ≤ n < k * b + b.

symbol floorinv (n : ℤ) (b : ℙ) (k : ℤ) : Prop ≔
  (k * Zpos b ≤ n) ∧ (n < k * Zpos b + Zpos b);

symbol negfloor : τ (int × int) → ℤ;
rule negfloor ($q ‚ Z0) ↪ — $q
with negfloor ($q ‚ Zpos _) ↪ — $q + Zneg H
with negfloor ($q ‚ Zneg _) ↪ — $q + Zneg H;

symbol zfloor : ℤ → ℙ → ℤ;
rule zfloor Z0 _ ↪ Z0
with zfloor (Zpos $a) $b ↪ (pdiv $a $b) ₁
with zfloor (Zneg $a) $b ↪ negfloor (pdiv $a $b);

opaque symbol zfloor_pos_spec a b x : π (divinv (Zpos a) b x) → π (floorinv (Zpos a) b (x ₁)) ≔
begin
  assume a b; induction; assume q r h;
  have h1 : π (q * Zpos b + r = Zpos a) { refine ∧ₑ₁ h };
  have h0 : π (Z0 ≤ r) { refine ∧ₑ₁ (∧ₑ₂ h) };
  have h2 : π (r < Zpos b) { refine ∧ₑ₂ (∧ₑ₂ h) };
  change π ((q * Zpos b ≤ Zpos a) ∧ (Zpos a < q * Zpos b + Zpos b));
  rewrite left h1; apply ∧ᵢ
  { rewrite left .[X in X ≤ _] +Z0 (q * Zpos b);
    refine Z≤_add_l (q * Zpos b) Z0 r h0 }
  { refine Z<_add_l (q * Zpos b) r (Zpos b) h2 }
end;

opaque symbol zfloor_neg_spec a b x : π (divinv (Zpos a) b x) → π (floorinv (Zneg a) b (negfloor x)) ≔
begin
  assume a b; induction; assume q; induction
  { assume h;
    have h1 : π (q * Zpos b + Z0 = Zpos a) { refine ∧ₑ₁ h };
    have e : π ((— q) * Zpos b = Zneg a)
    { rewrite left neg_mul_l q (Zpos b); rewrite left +Z0 (q * Zpos b); rewrite h1; reflexivity };
    change π (((— q) * Zpos b ≤ Zneg a) ∧ (Zneg a < (— q) * Zpos b + Zpos b));
    rewrite e; apply ∧ᵢ { refine ≤_refl (Zneg a) } { refine <_add_Zpos (Zneg a) b } }
  { assume s h;
    have h1 : π (q * Zpos b + Zpos s = Zpos a) { refine ∧ₑ₁ h };
    have h2 : π (Zpos s < Zpos b) { refine ∧ₑ₂ (∧ₑ₂ h) };
    have eA : π (Zneg a = — (q * Zpos b) + — Zpos s)
    { rewrite left distr_—_+ (q * Zpos b) (Zpos s); rewrite h1; reflexivity };
    have eK : π ((— q + Zneg H) * Zpos b = — (q * Zpos b) + — Zpos b)
    { rewrite *_distr_r (— q) (Zneg H) (Zpos b); rewrite left neg_mul_l q (Zpos b); reflexivity };
    change π (((— q + Zneg H) * Zpos b ≤ Zneg a) ∧ (Zneg a < (— q + Zneg H) * Zpos b + Zpos b));
    rewrite eK; rewrite eA; apply ∧ᵢ
    { refine Z≤_add_l (— (q * Zpos b)) (— Zpos b) (— Zpos s) _;
      refine ∧ₑ₁ (≤_opp (Zpos b) (Zpos s)) _;
      refine ∧ₑ₂ (≥_≤ (Zpos b) (Zpos s)) (<_≤ (Zpos s) (Zpos b) h2) }
    { rewrite +_assoc (— (q * Zpos b)) (— Zpos b) (Zpos b);
      rewrite +_com (— Zpos b) (Zpos b); rewrite -_same (Zpos b);
      refine Z<_add_l (— (q * Zpos b)) (— Zpos s) Z0 ⊤ᵢ } }
  { assume s h; refine ⊥ₑ ((∧ₑ₁ (∧ₑ₂ h)) ⊤ᵢ) }
end;

opaque symbol zfloor_spec n b : π (floorinv n b (zfloor n b)) ≔
begin
  induction
  { assume b; apply ∧ᵢ { assume k; refine k } { refine ⊤ᵢ } }
  { assume a b; refine zfloor_pos_spec a b (pdiv a b) (pdiv_spec a b) }
  { assume a b; refine zfloor_neg_spec a b (pdiv a b) (pdiv_spec a b) }
end;

// At most one k satisfies floorinv.
opaque symbol floorinv_not_lt n b k k' : π (floorinv n b k) → π (floorinv n b k') → π (¬ (k < k')) ≔
begin
  assume n b k k' hk hk' hlt;
  have h1 : π ((k + Zpos H) * Zpos b ≤ k' * Zpos b)
  { refine ∧ₑ₁ (≤_compat_mul (k + Zpos H) k' b) (Z<_succ_≤ k k' hlt) };
  have h2 : π (k * Zpos b + Zpos b ≤ k' * Zpos b)
  { change π (k * Zpos b + Zpos H * Zpos b ≤ k' * Zpos b);
    rewrite left *_distr_r k (Zpos H) (Zpos b); refine h1 };
  refine <_¬_≤ n (k * Zpos b + Zpos b) (∧ₑ₂ hk) _;
  refine ≤_trans (k * Zpos b + Zpos b) (k' * Zpos b) n h2 (∧ₑ₁ hk')
end;

opaque symbol floorinv_unique n b k k' : π (floorinv n b k) → π (floorinv n b k') → π (k = k') ≔
begin
  assume n b k k' hk hk';
  refine ind_Comp (λ c, (k ≐ k') = c ⇒ k = k') _ _ _ (k ≐ k') (eq_refl (k ≐ k'))
  { assume e; refine ≐_decides k k' e }
  { assume e; refine ⊥ₑ (floorinv_not_lt n b k k' hk hk' _);
    change π (istrue (isLt (k ≐ k'))); rewrite e; refine ⊤ᵢ }
  { assume e; refine ⊥ₑ (floorinv_not_lt n b k' k hk' hk _);
    change π (istrue (isLt (k' ≐ k))); rewrite ≐_com k' k; rewrite e; refine ⊤ᵢ }
end;

// floorinv only depends on the fraction.
opaque symbol floorinv_transfer a p b q k : π (a * Zpos q = b * Zpos p) →
  π (floorinv a p k) → π (floorinv b q k) ≔
begin
  assume a p b q k h hk; apply ∧ᵢ
  { refine ∧ₑ₂ (≤_compat_mul (k * Zpos q) b p) _;
    rewrite *_rot k (Zpos q) (Zpos p); rewrite left h;
    refine ∧ₑ₁ (≤_compat_mul (k * Zpos p) a q) (∧ₑ₁ hk) }
  { refine ∧ₑ₂ (<_compat_mul b (k * Zpos q + Zpos q) p) _;
    rewrite left h;
    rewrite *_distr_r (k * Zpos q) (Zpos q) (Zpos p);
    rewrite *_rot k (Zpos q) (Zpos p); rewrite *_com (Zpos q) (Zpos p);
    rewrite left *_distr_r (k * Zpos p) (Zpos p) (Zpos q);
    refine ∧ₑ₁ (<_compat_mul a (k * Zpos p + Zpos p) q) (∧ₑ₂ hk) }
end;

opaque symbol zfloor_compat a p b q : π (a * Zpos q = b * Zpos p) → π (zfloor a p = zfloor b q) ≔
begin
  assume a p b q h;
  refine floorinv_unique b q (zfloor a p) (zfloor b q)
           (floorinv_transfer a p b q (zfloor a p) h (zfloor_spec a p)) (zfloor_spec b q)
end;

// Floor and ceiling of a rational.

symbol qfloor : ℚ → ℤ;
rule qfloor (cl $x) ↪ zfloor ($x ₁) ($x ₂);

symbol qceil (q : ℚ) : ℤ ≔ — qfloor (—𝕢 q);

opaque symbol qfloor_compat x x' : π (x ≅ x') → π (qfloor (cl x) = qfloor (cl x')) ≔
begin
  induction; assume a p; induction; assume b q h; refine zfloor_compat a p b q h
end;

opaque symbol qfloor_lift (q : τ rat) :
  π (qfloor q = @lift _ (≅) int (λ x, zfloor (x ₁) (x ₂)) qfloor_compat q) ≔
begin
  induction; assume x; reflexivity
end;

opaque symbol qfloor_le (q : τ rat) : π (inj_z (qfloor q) 𝕢≤ q) ≔
begin
  induction; induction; assume a p;
  refine isLe_intro (zfloor a p * Zpos p ≐ a * Zpos H) _;
  change π (zfloor a p * Zpos p ≤ a * Zpos H); rewrite *_neutral a;
  refine ∧ₑ₁ (zfloor_spec a p)
end;

opaque symbol qfloor_lt (q : τ rat) : π (q 𝕢< inj_z (qfloor q + Zpos H)) ≔
begin
  induction; induction; assume a p;
  change π (a * Zpos H < (zfloor a p + Zpos H) * Zpos p); rewrite *_neutral a;
  rewrite *_distr_r (zfloor a p) (Zpos H) (Zpos p);
  refine ∧ₑ₂ (zfloor_spec a p)
end;

// qfloor q is the only integer k with k ≤ q < k + 1.
opaque symbol qfloor_unique (q : τ rat) k : π (inj_z k 𝕢≤ q) → π (q 𝕢< inj_z (k + Zpos H)) →
  π (qfloor q = k) ≔
begin
  induction; induction; assume a p k h1 h2;
  refine floorinv_unique a p (zfloor a p) k (zfloor_spec a p) _;
  apply ∧ᵢ
  { rewrite left *_neutral a; refine isLe_elim (k * Zpos p ≐ a * Zpos H) h1 }
  { rewrite left *_neutral a;
    change π (a * Zpos H < k * Zpos p + Zpos H * Zpos p);
    rewrite left *_distr_r k (Zpos H) (Zpos p); refine h2 }
end;

opaque symbol qfloor_inj_z k : π (qfloor (inj_z k) = k) ≔
begin
  assume k; refine qfloor_unique (inj_z k) k (𝕢≤_refl (inj_z k)) _;
  change π (k * Zpos H < (k + Zpos H) * Zpos H);
  rewrite *_neutral k; rewrite *_neutral (k + Zpos H); refine <_add_Zpos k H
end;

// Negation on ℚ.

opaque symbol —𝕢_idem (x : τ rat) : π (—𝕢 (—𝕢 x) = x) ≔
begin
  induction; induction; assume a p;
  change π (class (≅) ((— — a) ‚ p) = class (≅) (a ‚ p)); rewrite —_idem a; reflexivity
end;

opaque symbol 𝕢<_opp (x y : τ rat) : π ((—𝕢 x 𝕢< —𝕢 y) = (y 𝕢< x)) ≔
begin
  assume x y;
  change π (istrue (isLt (—𝕢 x 𝕢≐ —𝕢 y)) = istrue (isLt (y 𝕢≐ x)));
  rewrite 𝕢≐_opp x y; rewrite 𝕢≐_com y x; reflexivity
end;

opaque symbol 𝕢≤_opp_l (x y : τ rat) : π (x 𝕢≤ —𝕢 y) → π (y 𝕢≤ —𝕢 x) ≔
begin
  assume x y h; rewrite left —𝕢_idem y; rewrite 𝕢≤_opp (—𝕢 y) x; refine h
end;

opaque symbol 𝕢<_opp_l (x y : τ rat) : π (—𝕢 y 𝕢< x) → π (—𝕢 x 𝕢< y) ≔
begin
  assume x y h; rewrite left —𝕢_idem y; rewrite 𝕢<_opp x (—𝕢 y); refine h
end;

opaque symbol qceil_ge (q : τ rat) : π (q 𝕢≤ inj_z (qceil q)) ≔
begin
  assume q; refine 𝕢≤_opp_l (inj_z (qfloor (—𝕢 q))) q (qfloor_le (—𝕢 q))
end;

opaque symbol qceil_gt (q : τ rat) : π (inj_z (qceil q + Zneg H) 𝕢< q) ≔
begin
  assume q;
  change π (inj_z (— qfloor (—𝕢 q) + — Zpos H) 𝕢< q);
  rewrite left distr_—_+ (qfloor (—𝕢 q)) (Zpos H);
  refine 𝕢<_opp_l (inj_z (qfloor (—𝕢 q) + Zpos H)) q (qfloor_lt (—𝕢 q))
end;

opaque symbol qceil_inj_z k : π (qceil (inj_z k) = k) ≔
begin
  assume k; change π (— qfloor (inj_z (— k)) = k); rewrite qfloor_inj_z (— k); refine —_idem k
end;

assert ⊢ qfloor (3 / Stdlib.Pos.2) ≡ 1;
assert ⊢ qceil (3 / Stdlib.Pos.2) ≡ 2;
assert ⊢ qfloor ((— 3) / Stdlib.Pos.2) ≡ — 2;
assert ⊢ qceil ((— 3) / Stdlib.Pos.2) ≡ — 1;
assert ⊢ qfloor (6 / Stdlib.Pos.3) ≡ 2;
assert ⊢ qceil (6 / Stdlib.Pos.3) ≡ 2;
assert ⊢ qfloor ((— 7) / Stdlib.Pos.7) ≡ — 1;
assert ⊢ qfloor (0⫽1) ≡ 0;
assert ⊢ qfloor (100 / Stdlib.Pos.7) ≡ 14;


opaque symbol *𝕢_opp_r (x y : τ rat) : π (x *𝕢 (—𝕢 y) = —𝕢 (x *𝕢 y)) ≔
begin
  induction; induction; assume a p; induction; induction; assume b q;
  change π (class (≅) ((a * — b) ‚ mul p q) = class (≅) ((— (a * b)) ‚ mul p q));
  rewrite left neg_mul_r a b; reflexivity
end;

opaque symbol 𝕢≤_mul_pos_l (a y b : τ rat) : π (0⫽1 𝕢< a) → π (y 𝕢≤ b) → π (a *𝕢 y 𝕢≤ a *𝕢 b) ≔
begin
  assume a y b ha h; rewrite *𝕢_com a y; rewrite *𝕢_com a b; refine 𝕢≤_mul_pos a y b ha h
end;

opaque symbol 𝕢≤_mul_neg_l (a y b : τ rat) : π (a 𝕢< 0⫽1) → π (b 𝕢≤ y) → π (a *𝕢 y 𝕢≤ a *𝕢 b) ≔
begin
  assume a y b ha h;
  have hpos : π (—𝕢 0⫽1 𝕢< —𝕢 a) { rewrite 𝕢<_opp 0⫽1 a; refine ha };
  have k : π (b *𝕢 —𝕢 a 𝕢≤ y *𝕢 —𝕢 a) { refine 𝕢≤_mul_pos (—𝕢 a) b y hpos h };
  rewrite *𝕢_com a y; rewrite *𝕢_com a b;
  rewrite left 𝕢≤_opp (b *𝕢 a) (y *𝕢 a);
  rewrite left *𝕢_opp_r b a; rewrite left *𝕢_opp_r y a; refine k
end;


// Helpers on negation and on successors of integers in ℚ.

opaque symbol 𝕢≤_opp_intro (x y : τ rat) : π (y 𝕢≤ x) → π (—𝕢 x 𝕢≤ —𝕢 y) ≔
begin
  assume x y h; rewrite 𝕢≤_opp x y; refine h
end;

opaque symbol 𝕢≤_opp_r (x y : τ rat) : π (—𝕢 y 𝕢≤ x) → π (—𝕢 x 𝕢≤ y) ≔
begin
  assume x y h; rewrite left —𝕢_idem y; rewrite 𝕢≤_opp x (—𝕢 y); refine h
end;

// An integer below k is at most k - 1, in ℚ.
opaque symbol inj_z_<_succ_≤ m k : π (inj_z m 𝕢< inj_z k) → π (inj_z (m + Zpos H) 𝕢≤ inj_z k) ≔
begin
  assume m k h;
  refine isLe_intro ((m + Zpos H) * Zpos H ≐ k * Zpos H) _;
  change π ((m + Zpos H) * Zpos H ≤ k * Zpos H);
  rewrite left Z≤_mul (m + Zpos H) k H;
  refine Z<_succ_≤ m k _;
  rewrite Z<_mul m k H; refine h
end;

// An integer below q is below its floor; one above q is above its ceiling.

opaque symbol 𝕢≤_qfloor k (q : τ rat) : π (inj_z k 𝕢≤ q) → π (inj_z k 𝕢≤ inj_z (qfloor q)) ≔
begin
  assume k q h;
  refine ∧ₑ₁ (¬_𝕢>_iff_𝕢≤ (inj_z k) (inj_z (qfloor q))) _;
  assume hgt;
  refine 𝕢<_irrefl q _;
  refine 𝕢<_trans_1 q (inj_z (qfloor q + Zpos H)) q (qfloor_lt q) _;
  refine 𝕢≤_trans (inj_z (qfloor q + Zpos H)) (inj_z k) q _ h;
  refine inj_z_<_succ_≤ (qfloor q) k (∧ₑ₁ (𝕢>_< (inj_z k) (inj_z (qfloor q))) hgt)
end;

opaque symbol qceil_𝕢≤ k (q : τ rat) : π (q 𝕢≤ inj_z k) → π (inj_z (qceil q) 𝕢≤ inj_z k) ≔
begin
  assume k q h;
  refine 𝕢≤_opp_r (inj_z (qfloor (—𝕢 q))) (inj_z k) _;
  refine 𝕢≤_qfloor (— k) (—𝕢 q) _;
  refine 𝕢≤_opp_intro (inj_z k) q h
end;

// Branching on an integer a against a rational b: a ≤ b gives a ≤ ⌊b⌋, and
// a ≥ b gives a ≥ ⌈b⌉.

opaque symbol Rbranchleft (a: τ int) (b: τ rat):
  π ((a / Stdlib.Pos.1) 𝕢≤ b) → (π ((a / Stdlib.Pos.1) 𝕢≤ (qfloor b) / Stdlib.Pos.1) → π ⊥) → π ⊥ ≔
begin
  assume a b hb h; refine h (𝕢≤_qfloor a b hb)
end;

opaque symbol Rbranchright (a: τ int) (b: τ rat):
  (π ((a / Stdlib.Pos.1) 𝕢≥ (qceil b) / Stdlib.Pos.1) → π ⊥) → π ((a / Stdlib.Pos.1) 𝕢≥ b) → π ⊥ ≔
begin
  assume a b h hb; apply h;
  change π (inj_z a 𝕢≥ inj_z (qceil b));
  rewrite 𝕢≥_≤ (inj_z a) (inj_z (qceil b));
  refine qceil_𝕢≤ a b _;
  rewrite left 𝕢≥_≤ (inj_z a) b; refine hb
end;

require open Stdlib.List;

symbol ∑_list (l: 𝕃 rat) (r: 𝕃 rat) : τ rat ≔ foldl (λ acc x, acc 𝕢+ (x ₁) *𝕢 (x ₂)) 0⫽1 (zip l r);

symbol ∑_sum_eq_z (l: 𝕃 rat) (r: 𝕃 rat): Prop ≔ ((∑_list l r) = 0⫽1);

symbol ∑_coeffs_eq_zero (E: 𝕃 rat): Prop;
rule ∑_coeffs_eq_zero □ ↪ ⊤
with ∑_coeffs_eq_zero ($e ⸬ $tl) ↪ ($e = 0⫽1) ∧ ∑_coeffs_eq_zero $tl;

// With all coefficients zero, folding the products leaves the accumulator as is.
opaque symbol ∑_foldl_zero (A E : 𝕃 rat) : π (∑_coeffs_eq_zero E) → Π acc : τ rat,
  π (foldl (λ acc x, acc 𝕢+ (x ₁) *𝕢 (x ₂)) acc (zip A E) = acc) ≔
begin
  induction
  { assume E h acc; reflexivity }
  { assume a A' ih; induction
    { assume h acc; reflexivity }
    { assume e E' ih' h acc;
      change π (foldl (λ acc x, acc 𝕢+ (x ₁) *𝕢 (x ₂)) (acc 𝕢+ a *𝕢 e) (zip A' E') = acc);
      rewrite ih E' (∧ₑ₂ h) (acc 𝕢+ a *𝕢 e);
      rewrite ∧ₑ₁ h; rewrite *𝕢_com a 0⫽1; rewrite *𝕢_zero_l a;
      refine 𝕢+_neutral_r acc }
  }
end;

opaque symbol simplex-lin (A: 𝕃 rat) (E: 𝕃 rat) : π (size E = size A) → (π (∑_sum_eq_z A E) → π ⊥) → π (∑_coeffs_eq_zero E) → π ⊥ ≔
begin
  assume A E hs hne hz; refine hne (∑_foldl_zero A E hz 0⫽1)
end;

/* ------------------------------------------------------------------------
   Simplex rule Leq (Bury & Delahaye, Integrating Simplex with Tableaux,
   Fig. 2):

     {x_j ≤ u_j | j ∈ N⁺}, {x_j ≥ l_j | j ∈ N⁻}, x = Σ_{j ∈ N⁺ ∪ N⁻} a_j x_j
     ─────────────────────────────────────────────────────────────────────
              x ≤ Σ_{j ∈ N⁺} a_j u_j + Σ_{j ∈ N⁻} a_j l_j

   with a_j > 0 for j ∈ N⁺ and a_j < 0 for j ∈ N⁻. N⁺ and N⁻ are lists of
   entries (a_j ‚ (x_j ‚ b_j)), where b_j is the bound u_j or l_j. Each
   entry gives a_j * x_j ≤ a_j * b_j, and the sums add these up.
   ------------------------------------------------------------------------ */


// Σ a_j * x_j and Σ a_j * b_j over a list of entries (a_j ‚ (x_j ‚ b_j)).
symbol ∑_lin : 𝕃 (rat × rat × rat) → τ rat;
rule ∑_lin □ ↪ 0⫽1
with ∑_lin ($t ⸬ $l) ↪ (($t ₁) *𝕢 (($t ₂) ₁)) 𝕢+ ∑_lin $l;

symbol ∑_bound : 𝕃 (rat × rat × rat) → τ rat;
rule ∑_bound □ ↪ 0⫽1
with ∑_bound ($t ⸬ $l) ↪ (($t ₁) *𝕢 (($t ₂) ₂)) 𝕢+ ∑_bound $l;

// N⁺: a_j > 0 and x_j ≤ u_j.
symbol upper_bounds : 𝕃 (rat × (rat × rat)) → Prop;
rule upper_bounds □ ↪ ⊤
with upper_bounds ($t ⸬ $l) ↪
  ((0⫽1 𝕢< ($t ₁)) ∧ ((($t ₂) ₁) 𝕢≤ (($t ₂) ₂))) ∧ upper_bounds $l;

// N⁻: a_j < 0 and x_j ≥ l_j.
symbol lower_bounds : 𝕃 (rat × (rat × rat)) → Prop;
rule lower_bounds □ ↪ ⊤
with lower_bounds ($t ⸬ $l) ↪
  ((($t ₁) 𝕢< 0⫽1) ∧ ((($t ₂) ₂) 𝕢≤ (($t ₂) ₁))) ∧ lower_bounds $l;

opaque symbol ∑_lin_upper (P : 𝕃 (rat × (rat × rat))) :
  π (upper_bounds P) → π (∑_lin P 𝕢≤ ∑_bound P) ≔
begin
  induction
  { assume h; refine 𝕢≤_refl 0⫽1 }
  { assume t P ih h;
    refine 𝕢≤_add ((t ₁) *𝕢 ((t ₂) ₁)) ((t ₁) *𝕢 ((t ₂) ₂)) (∑_lin P) (∑_bound P)
      (𝕢≤_mul_pos_l (t ₁) ((t ₂) ₁) ((t ₂) ₂) (∧ₑ₁ (∧ₑ₁ h)) (∧ₑ₂ (∧ₑ₁ h)))
      (ih (∧ₑ₂ h)) }
end;

opaque symbol ∑_lin_lower (N : 𝕃 (rat × (rat × rat))) :
  π (lower_bounds N) → π (∑_lin N 𝕢≤ ∑_bound N) ≔
begin
  induction
  { assume h; refine 𝕢≤_refl 0⫽1 }
  { assume t N ih h;
    refine 𝕢≤_add ((t ₁) *𝕢 ((t ₂) ₁)) ((t ₁) *𝕢 ((t ₂) ₂)) (∑_lin N) (∑_bound N)
      (𝕢≤_mul_neg_l (t ₁) ((t ₂) ₁) ((t ₂) ₂) (∧ₑ₁ (∧ₑ₁ h)) (∧ₑ₂ (∧ₑ₁ h)))
      (ih (∧ₑ₂ h)) }
end;

// The rule as an implication: from the premises, the bound on x.
opaque symbol leq_bound (x : τ rat) (P N : 𝕃 (rat × (rat × rat))) :
  π (upper_bounds P) → π (lower_bounds N) → π (x = ∑_lin P 𝕢+ ∑_lin N) →
  π (x 𝕢≤ ∑_bound P 𝕢+ ∑_bound N) ≔
begin
  assume x P N hP hN e; rewrite e;
  refine 𝕢≤_add (∑_lin P) (∑_bound P) (∑_lin N) (∑_bound N) (∑_lin_upper P hP) (∑_lin_lower N hN)
end;

opaque symbol simplex-leq (x : τ rat) (P N : 𝕃 (rat × rat × rat)) :
  (π (x 𝕢≤ ∑_bound P 𝕢+ ∑_bound N) → π ⊥) →
  π (upper_bounds P) → π (lower_bounds N) → π (x = ∑_lin P 𝕢+ ∑_lin N) → π ⊥ ≔
begin
  assume x P N k hP hN e; refine k (leq_bound x P N hP hN e)
end;

/* ------------------------------------------------------------------------
   Simplex rule Geq (Fig. 2), the mirror of Leq:

     {x_j ≥ l_j | j ∈ N⁺}, {x_j ≤ u_j | j ∈ N⁻}, x = Σ_{j ∈ N⁺ ∪ N⁻} a_j x_j
     ─────────────────────────────────────────────────────────────────────
              x ≥ Σ_{j ∈ N⁺} a_j l_j + Σ_{j ∈ N⁻} a_j u_j

   with a_j > 0 for j ∈ N⁺ and a_j < 0 for j ∈ N⁻. Same entries
   (a_j ‚ (x_j ‚ b_j)) as Leq; each now gives a_j * b_j ≤ a_j * x_j.
   ------------------------------------------------------------------------ */

// N⁺: a_j > 0 and x_j ≥ l_j.
symbol pos_lower_bounds : 𝕃 (rat × (rat × rat)) → Prop;
rule pos_lower_bounds □ ↪ ⊤
with pos_lower_bounds ($t ⸬ $l) ↪
  ((0⫽1 𝕢< ($t ₁)) ∧ ((($t ₂) ₂) 𝕢≤ (($t ₂) ₁))) ∧ pos_lower_bounds $l;

// N⁻: a_j < 0 and x_j ≤ u_j.
symbol neg_upper_bounds : 𝕃 (rat × (rat × rat)) → Prop;
rule neg_upper_bounds □ ↪ ⊤
with neg_upper_bounds ($t ⸬ $l) ↪
  ((($t ₁) 𝕢< 0⫽1) ∧ ((($t ₂) ₁) 𝕢≤ (($t ₂) ₂))) ∧ neg_upper_bounds $l;

opaque symbol ∑_bound_pos_lower (P : 𝕃 (rat × (rat × rat))) :
  π (pos_lower_bounds P) → π (∑_bound P 𝕢≤ ∑_lin P) ≔
begin
  induction
  { assume h; refine 𝕢≤_refl 0⫽1 }
  { assume t P ih h;
    refine 𝕢≤_add ((t ₁) *𝕢 ((t ₂) ₂)) ((t ₁) *𝕢 ((t ₂) ₁)) (∑_bound P) (∑_lin P)
      (𝕢≤_mul_pos_l (t ₁) ((t ₂) ₂) ((t ₂) ₁) (∧ₑ₁ (∧ₑ₁ h)) (∧ₑ₂ (∧ₑ₁ h)))
      (ih (∧ₑ₂ h)) }
end;

opaque symbol ∑_bound_neg_upper (N : 𝕃 (rat × (rat × rat))) :
  π (neg_upper_bounds N) → π (∑_bound N 𝕢≤ ∑_lin N) ≔
begin
  induction
  { assume h; refine 𝕢≤_refl 0⫽1 }
  { assume t N ih h;
    refine 𝕢≤_add ((t ₁) *𝕢 ((t ₂) ₂)) ((t ₁) *𝕢 ((t ₂) ₁)) (∑_bound N) (∑_lin N)
      (𝕢≤_mul_neg_l (t ₁) ((t ₂) ₂) ((t ₂) ₁) (∧ₑ₁ (∧ₑ₁ h)) (∧ₑ₂ (∧ₑ₁ h)))
      (ih (∧ₑ₂ h)) }
end;

// The rule as an implication: from the premises, the bound on x.
opaque symbol geq_bound (x : τ rat) (P N : 𝕃 (rat × (rat × rat))) :
  π (pos_lower_bounds P) → π (neg_upper_bounds N) → π (x = ∑_lin P 𝕢+ ∑_lin N) →
  π (x 𝕢≥ ∑_bound P 𝕢+ ∑_bound N) ≔
begin
  assume x P N hP hN e;
  rewrite 𝕢≥_≤ x (∑_bound P 𝕢+ ∑_bound N); rewrite e;
  refine 𝕢≤_add (∑_bound P) (∑_lin P) (∑_bound N) (∑_lin N)
    (∑_bound_pos_lower P hP) (∑_bound_neg_upper N hN)
end;

// The rule in tableau form, as simplex-leq.
opaque symbol simplex-geq (x : τ rat) (P N : 𝕃 (rat × (rat × rat))) :
  (π (x 𝕢≥ ∑_bound P 𝕢+ ∑_bound N) → π ⊥) →
  π (pos_lower_bounds P) → π (neg_upper_bounds N) → π (x = ∑_lin P 𝕢+ ∑_lin N) → π ⊥ ≔
begin
  assume x P N k hP hN e; refine k (geq_bound x P N hP hN e)
end;
