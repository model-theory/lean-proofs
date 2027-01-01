module

public import Formalized.Common.RingTerm
public import Formalized.P0087.Additive
public import Formalized.P0087.Twist
public import Mathlib.ModelTheory.Equivalence
public import Mathlib.Order.BooleanSubalgebra
public import TauCeti.ModelTheory.Algebra.ValuedField.Language
public import TauCeti.RingTheory.HahnSeries.Multiplication
public import TauCeti.RingTheory.HahnSeries.Valuation

/-!
# P0087: Hahn fields over finite fields do not admit elimination down to additive formulas

Let `q` be a power of a prime `p`, and let `K = 𝔽_q((t^ℚ))` be the Hahn field with its natural
valuation `v`. The *additive fragment* `F₊` is the set of formulas of the language of rings that is
generated, under finite conjunctions, finite disjunctions and substitution, by the formulas

`∃ w, P(x, w) = y`,

where `P ∈ 𝔽_p[x, w]` is additive in `w`, that is, `P(x, w + w') = P(x, w) + P(x, w')`. Here `x` is
a tuple of variables, and `w`, `w'` and `y` are single variables. Anscombe and Boissonneau
(*Elimination results for tame fields with finite residue fields*, arXiv:2604.26129v1,
Question 5.8) asked: is every formula of the language of valued fields with free variables from the
field sort equivalent, modulo `Th(K, v)`, to a formula in `F₊`?

The answer is no.

* They take the notion of a fragment from S. Anscombe and A. Fehm (arXiv:2405.12771, Section 2).
  There, *substitution* means that variables, not necessarily distinct, are substituted for
  variables. Then the answer is no for every `q`, for a simple reason: a formula in `F₊` that is
  satisfiable in `K` is true at the zero tuple. So `x ≠ 0` is not equivalent to a formula in `F₊`.
* If terms may be substituted as well, then `x ≠ 0` is expressed by `∃ w, x w = 1`. But the answer
  is still no for `q > 2`, even if negations are allowed: if `ℓ` is a prime divisor of `q - 1`, then
  `∃ w, w ^ ℓ = x` is not equivalent to a formula of this larger set. For `q = 2`, the answer to
  this second version of the question is yes. This is not proved here, but in the file
  `Formalized/P0087/Elimination.lean`, where all answers are collected in the theorem
  `P0087.answer`.

## The notions in Lean

* `𝔽_q` is an arbitrary finite field `F` of characteristic `p`, and `q` is `Nat.card F`. The Hahn
  field is Mathlib's `HahnSeries ℚ F`, with the notation `F⟦ℚ⟧`. The monomial `a t ^ γ` is
  `HahnSeries.single γ a`; in particular, `t` is `HahnSeries.single 1 1`.
* `P0087.IsAdditive` says that a polynomial `P ∈ R[w]` is additive, for any commutative ring `R` of
  coefficients. We use it for `R = 𝔽_p[x]` and for `R = 𝔽_q[x]`.
* As usual, a polynomial over `𝔽_p` is read as a term of the language of rings by lifting its
  coefficients to integers. In Lean we start from the term: `P0087.toPoly p t` is the polynomial
  over `𝔽_p` that is given by the term `t`. Every polynomial over `𝔽_p` is given by a term
  (`P0087.exists_toPoly_eq`). `P0087.genFormula t y` is the formula `∃ w, t(x, w) = y`.
* `P0087.AdditiveFragment p` is the additive fragment `F₊`, defined as the smallest set of formulas
  with the required properties. The free variables of a formula are indexed by a type `α`. By
  `P0087.AdditiveFragment.exists_realize_iff`, it contains the formulas `∃ w, P(x, w) = y` for all
  polynomials `P ∈ 𝔽_p[x, w]` that are additive in `w`.
* `P0087.AdditiveFragmentTerms p` is the larger set of formulas for the second version of the
  question. It is also closed under negation and under substitution of terms.
* `φ ⇔[T] ψ` is Mathlib's notation for equivalence modulo the theory `T`, and
  `L.completeTheory K` is the theory of the `L`-structure `K`.

The counterexamples `x ≠ 0` and `∃ w, w ^ ℓ = x` are formulas of the language of rings. Two such
formulas are equivalent modulo `Th(K, v)` if and only if they define the same set in `K`, and so it
does not matter which language of valued fields one takes. The final theorem `P0087.question_5_8`
holds for every language `L` that expands the language of rings, and for every expansion of the
field `K` to an `L`-structure. As an example, `P0087.question_5_8_valuedField` is the case of the
language of rings with a symbol for the relation `v(x) ≤ v(y)`. Languages with several sorts are not
covered by Mathlib's definition of a language. For them one can use the theorems
`P0087.not_equiv_of_additiveFragment` and `P0087.not_equiv_of_additiveFragmentTerms`, which say
directly that the counterexamples and the formulas of the two sets do not define the same sets
in `K`.

In `P0087.question_5_8`, the formulas of the two sets have the same free variable `x` as the
counterexample. This is no restriction: the two theorems that we have just named are proved for
formulas with further free variables.

## Main results

* `P0087.question_5_8`: the answer to the question, for both versions.
* `P0087.question_5_8_valuedField`: the same for the valued field `(K, v)` in the language of valued
  fields.
* `P0087.AdditiveFragment.realize_zero`, `P0087.not_equiv_of_additiveFragment`: in every field of
  characteristic `p`, a satisfiable formula of `F₊` is true at the zero tuple, and `x ≠ 0` is not
  equivalent to a formula of `F₊`.
* `P0087.same_additive_conditions`: for every `a ∈ 𝔽_q` different from `0`, the elements `t` and
  `a t` satisfy the same additive conditions over `𝔽_q`, that is, the same formulas
  `∃ w, P(x, w) = g(x)`, where `P ∈ 𝔽_q[x, w]` is additive in `w` and `g ∈ 𝔽_q[x]`.
* `P0087.not_equiv_of_additiveFragmentTerms`: if the prime `ℓ` divides `q - 1`, then
  `∃ w, w ^ ℓ = x` is not equivalent in `K` to a formula of the larger set. The formula `x ≠ 0`
  is, by `P0087.exists_additiveFragmentTerms_ne_zero`.
* `P0087.powers_notMem_closure`: the same with coefficients in `𝔽_q` instead of `𝔽_p`: the set of
  `ℓ`-th powers in `K` is not a Boolean combination of sets that are defined by additive conditions
  over `𝔽_q`.

## The proof

Both parts are proved as in the paper on P0087, *Elimination down to additive formulas in Hahn
fields over finite fields*. For the second part, the paper uses an automorphism `σ` of a subfield
`K₀` of `K` that maps `t` to `a t`, and a projection `π` of `K` onto `K₀`. Here the composition
`T_a = σ ∘ π` is one additive operator on `K` (`P0087.twist`). It multiplies the coefficient of
`t ^ γ` by `a ^ γ` if the denominator of `γ` is a power of `p`, and by `0` otherwise. It commutes
with the map `h ↦ h ^ p`, and it satisfies `T_a (f(t) h) = f(a t) T_a(h)` for all polynomials `f`
over `𝔽_q`. A polynomial that is additive in `w` is a sum of terms `c(x) w ^ (p ^ i)`; this
classical fact is taken from the library TauCeti here. Hence `T_a` maps a solution `w` of the
equation `P(t, w) = g(t)` to a solution of the equation `P(a t, w) = g(a t)`. Finally, `t` is an
`ℓ`-th power in `K`, and `a t` is one only if `a` is an `ℓ`-th power in `𝔽_q`.
-/

@[expose] public section

open Polynomial FirstOrder FirstOrder.Language FirstOrder.Ring
open scoped HahnSeries

namespace P0087

/-! ### The elements `t` and `a t` satisfy the same additive conditions -/

section Transfer

variable {F : Type*} [Field F] [Finite F]

/-- **Theorem.** Let `F` be a finite field, and let `a ∈ F` be different from `0`. Then the elements
`t` and `a t` of `F((t^ℚ))` satisfy the same additive conditions over `F`, that is, the same
formulas `∃ w, P(x, w) = g(x)`, where `P ∈ F[x, w]` is additive in `w` and `g ∈ F[x]`. Here
`aevalAeval x w P` is the value `P(x, w)`. -/
theorem same_additive_conditions {a : F} (ha : a ≠ 0) {P : F[X][X]} (hP : IsAdditive P)
    (g : F[X]) :
    (∃ w : F⟦ℚ⟧, aevalAeval (HahnSeries.single (1 : ℚ) (1 : F)) w P
        = aeval (HahnSeries.single (1 : ℚ) (1 : F)) g) ↔
      ∃ w : F⟦ℚ⟧, aevalAeval (HahnSeries.single (1 : ℚ) a) w P
        = aeval (HahnSeries.single (1 : ℚ) a) g := by
  have := Fintype.ofFinite F
  obtain ⟨p, _⟩ := CharP.exists F
  have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have hP' := (isAdditive_iff_mem_span p).1 hP
  have key : ∀ a b : F, a ≠ 0 → (∃ w : F⟦ℚ⟧, aevalAeval (HahnSeries.single (1 : ℚ) b) w P
        = aeval (HahnSeries.single (1 : ℚ) b) g) →
      ∃ w : F⟦ℚ⟧, aevalAeval (HahnSeries.single (1 : ℚ) (a * b)) w P
        = aeval (HahnSeries.single (1 : ℚ) (a * b)) g := by
    rintro a b ha ⟨w, hw⟩
    exact ⟨twist a w, by rw [← twist_aevalAeval p ha b hP', hw, twist_aeval ha]⟩
  exact ⟨fun h => by simpa using key a 1 ha h,
    fun h => by simpa [inv_mul_cancel₀ ha] using key a⁻¹ a (inv_ne_zero ha) h⟩

/-- Let `a ∈ F` be different from `0`, and let `f` be a tuple of polynomials in one variable over
`F`. Then the tuples `f(t)` and `f(a t)` in `F((t^ℚ))` satisfy the same formulas of the larger set
`AdditiveFragmentTerms p`. -/
theorem AdditiveFragmentTerms.realize_iff {p : ℕ} [CharP F p] [CompatibleRing F⟦ℚ⟧] {a : F}
    (ha : a ≠ 0) {α : Type} {φ : Language.ring.Formula α} (h : AdditiveFragmentTerms p φ) :
    ∀ f : α → F[X],
      φ.Realize (fun i => aeval (HahnSeries.single (1 : ℚ) (1 : F)) (f i)) ↔
        φ.Realize (fun i => aeval (HahnSeries.single (1 : ℚ) a) (f i)) := by
  induction h with
  | @gen α t y ht =>
    intro f
    let := compatibleRingOfRing F[X][X]
    let := compatibleRingOfRing (MvPolynomial α (ZMod p))[X]
    -- `Q(x, w)` arises from the polynomial `t(x, w)` by substitution of `f(x)` for the tuple `x`
    let Q : F[X][X] := t.realize (Sum.elim (fun i => C (f i)) fun _ => X)
    have hQ : IsAdditive Q := by
      have h1 := map_realize_term (mapRingHom (MvPolynomial.eval₂Hom
        (C.comp (ZMod.castHom (dvd_refl p) F)) f)) t
        (Sum.elim (fun i => C (MvPolynomial.X i)) fun _ => X)
      have h2 : Q = (toPoly p t).map (MvPolynomial.eval₂Hom
          (C.comp (ZMod.castHom (dvd_refl p) F)) f) := by
        refine Eq.trans ?_ h1.symm
        refine congrArg (fun v => t.realize v) (funext ?_)
        rintro (i | i) <;> simp
      rw [h2]
      exact ht.map _
    have key : ∀ (b : F) (w : F⟦ℚ⟧),
        t.realize (Sum.elim (fun i => aeval (HahnSeries.single (1 : ℚ) b) (f i)) fun _ => w)
          = aevalAeval (HahnSeries.single (1 : ℚ) b) w Q := by
      intro b w
      refine Eq.trans ?_
        (map_realize_term (aevalAeval (R := F) (HahnSeries.single (1 : ℚ) b) w) t _).symm
      refine congrArg (fun v => t.realize v) (funext ?_)
      rintro (i | i) <;> simp
    simp only [realize_genFormula, key]
    exact same_additive_conditions ha hQ (f y)
  | top => exact fun _ => by simp only [Formula.realize_top]
  | bot => exact fun _ => by simp only [Formula.realize_bot]
  | inf _ _ h1 h2 => exact fun f => by simp only [Formula.realize_inf, h1 f, h2 f]
  | sup _ _ h1 h2 => exact fun f => by simp only [Formula.realize_sup, h1 f, h2 f]
  | not _ h1 => exact fun f => by simp only [Formula.realize_not, h1 f]
  | relabel g _ h1 =>
    intro f
    simp only [Formula.realize_relabel]
    exact h1 fun i => f (g i)
  | subst s _ h1 =>
    intro f
    let := compatibleRingOfRing F[X]
    have key : ∀ b : F, (fun i => (s i).realize fun j =>
        aeval (HahnSeries.single (1 : ℚ) b) (f j)) = fun i =>
          aeval (HahnSeries.single (1 : ℚ) b) ((s i).realize f) := fun b =>
      funext fun i => (map_realize_term (aeval (R := F) (HahnSeries.single (1 : ℚ) b)) (s i) f).symm
    simp only [Formula.Realize, BoundedFormula.realize_subst, key]
    exact h1 fun i => (s i).realize f

end Transfer

/-! ### Powers -/

section Powers

variable {F : Type*} [Field F]

/-- The element `a t` is an `n`-th power in `F((t^ℚ))` if and only if `a` is an `n`-th power
in `F`. -/
theorem exists_pow_eq_single_iff {n : ℕ} (hn : n ≠ 0) (a : F) :
    (∃ w : F⟦ℚ⟧, w ^ n = HahnSeries.single (1 : ℚ) a) ↔ ∃ c : F, c ^ n = a := by
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w.leadingCoeff, by
      rw [← HahnSeries.leadingCoeff_pow, hw, HahnSeries.leadingCoeff_of_single]⟩
  · rintro ⟨c, rfl⟩
    refine ⟨HahnSeries.single (1 / n : ℚ) c, ?_⟩
    rw [HahnSeries.single_pow, nsmul_eq_mul, mul_one_div_cancel (Nat.cast_ne_zero.2 hn)]

/-- If the prime number `ℓ` divides `q - 1`, then some element of `𝔽_q` is not an `ℓ`-th power. -/
theorem exists_forall_pow_ne [Finite F] {ℓ : ℕ} (hℓ : ℓ.Prime) (h : ℓ ∣ Nat.card F - 1) :
    ∃ a : F, a ≠ 0 ∧ ∀ c : F, c ^ ℓ ≠ a := by
  classical
  have := Fintype.ofFinite F
  have : Fact ℓ.Prime := ⟨hℓ⟩
  -- the map `x ↦ x ^ ℓ` is not injective, because `F` contains an element of order `ℓ`
  obtain ⟨ζ, hζ⟩ := exists_prime_orderOf_dvd_card (G := Fˣ) ℓ
    (by rwa [Fintype.card_units, ← Nat.card_eq_fintype_card])
  have hinj : ¬ Function.Injective fun x : F => x ^ ℓ := fun hinj => by
    have h1 : (ζ : F) ^ ℓ = 1 ^ ℓ := by
      rw [one_pow, ← Units.val_pow_eq_pow_val, ← hζ, pow_orderOf_eq_one, Units.val_one]
    have h2 : ζ = 1 := Units.ext (hinj h1)
    exact hℓ.ne_one (by rw [← hζ, h2, orderOf_one])
  have hsurj : ¬ Function.Surjective fun x : F => x ^ ℓ := fun h =>
    hinj (Finite.injective_iff_surjective.2 h)
  obtain ⟨a, ha⟩ := not_forall.1 hsurj
  refine ⟨a, ?_, fun c hc => ha ⟨c, hc⟩⟩
  rintro rfl
  exact ha ⟨0, zero_pow hℓ.ne_zero⟩

/-- **Theorem.** Let `ℓ` be a prime divisor of `q - 1`. Then the condition `∃ w, w ^ ℓ = x` is not
equivalent in `K = 𝔽_q((t^ℚ))` to a formula `ψ` that arises from the formulas `∃ w, P(x, w) = y`,
where `P ∈ 𝔽_p[x, w]` is additive in `w`, by conjunction, disjunction, negation and substitution of
terms. Here `x` is one of the free variables of `ψ`; there may be others. -/
theorem not_equiv_of_additiveFragmentTerms [Finite F] {p : ℕ} [CharP F p] [CompatibleRing F⟦ℚ⟧]
    {ℓ : ℕ} (hℓ : ℓ.Prime) (h : ℓ ∣ Nat.card F - 1) {α : Type} (x : α)
    {ψ : Language.ring.Formula α} (hψ : AdditiveFragmentTerms p ψ) :
    ¬ ∀ v : α → F⟦ℚ⟧, (∃ w, w ^ ℓ = v x) ↔ ψ.Realize v := by
  obtain ⟨a, ha, hpow⟩ := exists_forall_pow_ne hℓ h
  intro hall
  -- `t` is an `ℓ`-th power, and so `ψ` is true if all variables take the value `t`
  have h1 := (hall fun _ => HahnSeries.single (1 : ℚ) (1 : F)).1
    ((exists_pow_eq_single_iff hℓ.ne_zero 1).2 ⟨1, one_pow ℓ⟩)
  -- hence `ψ` is true if all variables take the value `a t`, which is not an `ℓ`-th power
  have h2 := hψ.realize_iff ha fun _ => X
  simp only [aeval_X] at h2
  obtain ⟨c, hc⟩ := (exists_pow_eq_single_iff hℓ.ne_zero a).1 ((hall _).2 (h2.1 h1))
  exact hpow c hc

/-- The subsets of `K = F((t^ℚ))` that are defined by an *additive condition over `F`*, that is, by
a formula `∃ w, P(x, w) = g(x)`, where `P ∈ F[x, w]` is additive in `w` and `g ∈ F[x]`. -/
def additiveConditions (F : Type*) [Field F] : Set (Set F⟦ℚ⟧) :=
  {S | ∃ (P : F[X][X]) (g : F[X]), IsAdditive P ∧
    S = {x | ∃ w : F⟦ℚ⟧, aevalAeval x w P = aeval x g}}

/-- **Theorem.** Let `ℓ` be a prime divisor of `q - 1`. Then the set of `ℓ`-th powers in
`K = 𝔽_q((t^ℚ))` is not a Boolean combination of sets that are defined by additive conditions with
coefficients in `𝔽_q`. -/
theorem powers_notMem_closure [Finite F] {ℓ : ℕ} (hℓ : ℓ.Prime) (h : ℓ ∣ Nat.card F - 1) :
    {x : F⟦ℚ⟧ | ∃ w, w ^ ℓ = x} ∉ BooleanSubalgebra.closure (additiveConditions F) := by
  obtain ⟨a, ha, hpow⟩ := exists_forall_pow_ne hℓ h
  intro hmem
  have key : ∀ S ∈ BooleanSubalgebra.closure (additiveConditions F),
      (HahnSeries.single (1 : ℚ) (1 : F) ∈ S ↔ HahnSeries.single (1 : ℚ) a ∈ S) := by
    intro S hS
    induction hS using BooleanSubalgebra.closure_bot_sup_induction with
    | mem S hS =>
      obtain ⟨P, g, hP, rfl⟩ := hS
      exact same_additive_conditions ha hP g
    | bot => exact Iff.rfl
    | sup S _ T _ h1 h2 => exact or_congr h1 h2
    | compl S _ h1 => exact not_congr h1
  have h1 := (key _ hmem).1 ((exists_pow_eq_single_iff hℓ.ne_zero 1).2 ⟨1, one_pow ℓ⟩)
  obtain ⟨c, hc⟩ := (exists_pow_eq_single_iff hℓ.ne_zero a).1 h1
  exact hpow c hc

end Powers

/-! ### The answer to the question -/

section Answer

/-- The formula `∃ w, w ^ n = x` of the language of rings. -/
def powFormula (n : ℕ) : Language.ring.Formula (Fin 1) :=
  genFormula (termPow (Term.var (Sum.inr 0)) n) 0

theorem realize_powFormula {K : Type*} [CommRing K] [CompatibleRing K] (n : ℕ) (v : Fin 1 → K) :
    (powFormula n).Realize v ↔ ∃ w : K, w ^ n = v 0 := by
  simp [powFormula, realize_genFormula]

/-- Let the `L`-structure on `K` be an expansion of its structure in the language of rings. If two
formulas of the language of rings are equivalent modulo the `L`-theory of `K`, then they define the
same set in `K`. -/
theorem realize_iff_of_iff {K : Type*} [Nonempty K] [Language.ring.Structure K] {L : Language}
    [L.Structure K] (ι : Language.ring →ᴸ L) [ι.IsExpansionOn K] {α : Type*}
    {φ ψ : Language.ring.Formula α}
    (h : ι.onFormula φ ⇔[L.completeTheory K] ι.onFormula ψ) (v : α → K) :
    φ.Realize v ↔ ψ.Realize v := by
  rw [← ι.realize_onFormula φ, ← ι.realize_onFormula ψ]
  exact h.realize_iff

/-- **Answer to Question 5.8 of Anscombe and Boissonneau.** Let `F` be a finite field with `q`
elements and characteristic `p`, and let `K = F((t^ℚ))` be the Hahn field. Let `L` be a language
that expands the language of rings by the map `ι`, for example a language of valued fields, and let
the field `K` be expanded to an `L`-structure.

1. There is a formula `φ(x)` of the language of rings that is not equivalent modulo the `L`-theory
   of `K` to any formula `ψ(x)` of the additive fragment `F₊`. The proof takes `x ≠ 0`.
2. If `q > 2`, then there is a formula `φ(x)` of the language of rings that is not equivalent modulo
   the `L`-theory of `K` to any formula `ψ(x)` of the larger set, which is also closed under
   negation and under substitution of terms. The proof takes `∃ w, w ^ ℓ = x` for a prime divisor
   `ℓ` of `q - 1`. -/
theorem question_5_8 (F : Type*) [Field F] [Finite F] (p : ℕ) [CharP F p]
    [CompatibleRing F⟦ℚ⟧] {L : Language} [L.Structure F⟦ℚ⟧] (ι : Language.ring →ᴸ L)
    [ι.IsExpansionOn F⟦ℚ⟧] :
    (∃ φ : Language.ring.Formula (Fin 1), ∀ ψ : Language.ring.Formula (Fin 1),
      AdditiveFragment p ψ → ¬ (ι.onFormula φ ⇔[L.completeTheory F⟦ℚ⟧] ι.onFormula ψ)) ∧
    (2 < Nat.card F →
      ∃ φ : Language.ring.Formula (Fin 1), ∀ ψ : Language.ring.Formula (Fin 1),
        AdditiveFragmentTerms p ψ →
          ¬ (ι.onFormula φ ⇔[L.completeTheory F⟦ℚ⟧] ι.onFormula ψ)) := by
  have : CharP F⟦ℚ⟧ p := charP_of_injective_ringHom HahnSeries.C_injective p
  refine ⟨⟨neZeroFormula, fun ψ hψ h => ?_⟩, fun hF => ?_⟩
  · exact not_equiv_of_additiveFragment 0 hψ fun v =>
      (realize_neZeroFormula v).symm.trans (realize_iff_of_iff ι h v)
  · obtain ⟨ℓ, hℓ, hdvd⟩ := Nat.exists_prime_and_dvd (n := Nat.card F - 1) (by omega)
    exact ⟨powFormula ℓ, fun ψ hψ h =>
      not_equiv_of_additiveFragmentTerms hℓ hdvd 0 hψ fun v =>
        (realize_powFormula ℓ v).symm.trans (realize_iff_of_iff ι h v)⟩

end Answer

/-! ### The language of valued fields -/

section ValuedField

open TauCeti

/-- The valued field `(F((t^ℚ)), v)`, where `v` is the natural valuation, as a structure in the
language of valued fields `TauCeti.valLang`. This is the language of rings, whose symbols have their
usual meaning, with one more binary relation symbol, which is interpreted by `v(x) ≤ v(y)`; see
`P0087.relMap_valDvd_iff`. -/
@[instance_reducible]
noncomputable def valuedFieldStructure (F : Type*) [Field F] : valLang.Structure F⟦ℚ⟧ :=
  (HahnSeries.valuation ℚ F).valuationSubring.valStructure

/-- The additional relation symbol is interpreted by `v(x) ≤ v(y)`, where `v(x) = x.orderTop` is the
least exponent that occurs in the series `x`, and `v(0) = ∞`. -/
theorem relMap_valDvd_iff {F : Type*} [Field F] (x y : F⟦ℚ⟧) :
    @Structure.RelMap valLang F⟦ℚ⟧ (valuedFieldStructure F) 2 valDvd ![x, y] ↔
      x.orderTop ≤ y.orderTop := by
  rw [valuedFieldStructure, ValuationSubring.valStructure_relMap_valDvd_iff,
    ← HahnSeries.valuation_le_valuation_iff]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hv : 0 < HahnSeries.valuation ℚ F x := pos_iff_ne_zero.2 (by simpa using hx)
    simp [hx, div_le_one₀ hv]

/-- **Answer to Question 5.8, in the language of valued fields.** Let `K = F((t^ℚ))`, where `F` is a
finite field with `q` elements and characteristic `p`, and let `v` be its natural valuation. There
is a formula `φ(x)` of the language of valued fields that is not equivalent modulo `Th(K, v)` to any
formula `ψ(x)` of the additive fragment `F₊`. If `q > 2`, there is a formula `φ(x)` that is not
equivalent modulo `Th(K, v)` to any formula `ψ(x)` of the larger set, which is also closed under
negation and under substitution of terms. -/
theorem question_5_8_valuedField (F : Type*) [Field F] [Finite F] (p : ℕ) [CharP F p] :
    letI := valuedFieldStructure F
    (∃ φ : valLang.Formula (Fin 1), ∀ ψ : Language.ring.Formula (Fin 1),
      AdditiveFragment p ψ → ¬ (φ ⇔[valLang.completeTheory F⟦ℚ⟧] LHom.sumInl.onFormula ψ)) ∧
    (2 < Nat.card F →
      ∃ φ : valLang.Formula (Fin 1), ∀ ψ : Language.ring.Formula (Fin 1),
        AdditiveFragmentTerms p ψ →
          ¬ (φ ⇔[valLang.completeTheory F⟦ℚ⟧] LHom.sumInl.onFormula ψ)) := by
  let := compatibleRingOfRing F⟦ℚ⟧
  let := valuedFieldStructure F
  have := (HahnSeries.valuation ℚ F).valuationSubring.valStructure_isExpansionOn
  obtain ⟨⟨φ, hφ⟩, h⟩ := question_5_8 F p (LHom.sumInl : Language.ring →ᴸ valLang)
  refine ⟨⟨_, hφ⟩, fun hF => ?_⟩
  obtain ⟨φ, hφ⟩ := h hF
  exact ⟨_, hφ⟩

end ValuedField

end P0087
