module

public import Formalized.P0087.Elimination
import Formalized.P0087.Elimination.Two

/-!
# P0087: Boolean combinations of formulas in the additive fragment

Let `K = 𝔽_q((t^ℚ))`. The additive fragment `F₊` is not closed under negation, and only variables
may be substituted for variables in it. We show that every formula of the language of valued fields
is equivalent in `K` to a Boolean combination of formulas in `F₊` if and only if `q = 2`
(`P0087.eliminatesTo_additiveFragmentBool_iff`). So for `q = 2` only the negations are missing in
the additive fragment.

The case `q > 2` follows from the theorem for the larger set of formulas that is closed under
negation and under substitution of terms. For `q = 2` we start from the elimination down to additive
conditions `∃ w, P(x, w) = g(x)`. If all variables have the value `0`, there is nothing to show. If
the variable `x_j` has a value different from `0`, then it can play the role of the constant `1`.
Since `P(x, w)` is additive in `w`, there is an additive polynomial `Q(x, w)` with
`g(x) Q(x, w) = P(x, g(x) w)`. So for `x_j ≠ 0` the additive condition means that
`∃ w, g(x) w = x_j` is false or `∃ w, x_j Q(x, w) = x_j` is true
(`P0087.exists_additiveFragmentBool`).
-/

@[expose] public section

open Polynomial FirstOrder FirstOrder.Language FirstOrder.Ring TauCeti HahnField
open scoped HahnSeries

universe u

namespace P0087

/-- The set of all Boolean combinations of formulas in the additive fragment `F₊`. -/
inductive AdditiveFragmentBool (p : ℕ) {α : Type} : Language.ring.Formula α → Prop
  | of {φ : Language.ring.Formula α} : AdditiveFragment p φ → AdditiveFragmentBool p φ
  | inf {φ ψ : Language.ring.Formula α} :
      AdditiveFragmentBool p φ → AdditiveFragmentBool p ψ → AdditiveFragmentBool p (φ ⊓ ψ)
  | sup {φ ψ : Language.ring.Formula α} :
      AdditiveFragmentBool p φ → AdditiveFragmentBool p ψ → AdditiveFragmentBool p (φ ⊔ ψ)
  | not {φ : Language.ring.Formula α} : AdditiveFragmentBool p φ → AdditiveFragmentBool p φ.not

/-- These formulas belong to the larger set `AdditiveFragmentTerms p`, in which terms may be
substituted for variables. -/
theorem AdditiveFragmentBool.toTerms {p : ℕ} {α : Type} {φ : Language.ring.Formula α}
    (h : AdditiveFragmentBool p φ) : AdditiveFragmentTerms p φ := by
  induction h with
  | of h => exact h.toTerms
  | inf _ _ h1 h2 => exact .inf h1 h2
  | sup _ _ h1 h2 => exact .sup h1 h2
  | not _ h => exact .not h

/-- A multiple of an additive polynomial is additive. -/
theorem IsAdditive.C_mul {R : Type*} [CommRing R] {P : R[X]} (hP : IsAdditive P) (a : R) :
    IsAdditive (C a * P) := by
  simpa [IsAdditive, mul_add] using
    congrArg (fun B : R[X][X] => algebraMap R R[X][X] a * B) hP

theorem isAdditive_X {R : Type*} [CommRing R] : IsAdditive (X : R[X]) := by simp [IsAdditive]

/-- Let `P(w)` be an additive polynomial over a ring of prime characteristic, and let `g` be an
element of the ring. Then `P(g w)` is the product of `g` and an additive polynomial `Q(w)`. -/
theorem IsAdditive.exists_C_mul_eq_comp {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    {P : R[X]} (hP : IsAdditive P) (g : R) :
    ∃ Q : R[X], IsAdditive Q ∧ C g * Q = P.comp (C g * X) := by
  simp only [isAdditive_iff_mem_span p] at hP ⊢
  induction hP using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    refine ⟨g ^ (p ^ i - 1) • X ^ p ^ i,
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), ?_⟩
    have h1 : p ^ i - 1 + 1 = p ^ i :=
      Nat.sub_add_cancel (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)
    rw [smul_eq_C_mul, ← mul_assoc, ← Polynomial.C_mul, ← pow_succ', h1, pow_comp, X_comp, mul_pow,
      ← C_pow]
  | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨Q, hQ, h⟩ := hx
    obtain ⟨Q', hQ', h'⟩ := hy
    exact ⟨Q + Q', Submodule.add_mem _ hQ hQ', by rw [mul_add, h, h', add_comp]⟩
  | smul a x _ hx =>
    obtain ⟨Q, hQ, h⟩ := hx
    exact ⟨a • Q, Submodule.smul_mem _ a hQ, by rw [mul_smul_comm, h, smul_comp]⟩

/-- **Additive conditions as Boolean combinations.** Let `P` and `g` be polynomials over the prime
field, let `P(x, w)` be additive in `w`, and let `x_j` be one of the variables. Then there is a
Boolean combination of formulas in the additive fragment that is equivalent in all fields of
characteristic `p` to `∃ w, P(x, w) = g(x)`, for all tuples `x` with `x_j ≠ 0`. -/
theorem exists_additiveFragmentBool {p : ℕ} [Fact p.Prime] {α : Type}
    {P : (MvPolynomial α (ZMod p))[X]} (hP : IsAdditive P) (g : MvPolynomial α (ZMod p)) (j : α) :
    ∃ ψ : Language.ring.Formula α, AdditiveFragmentBool p ψ ∧
      ∀ (K : Type*) [Field K] [CharP K p] [CompatibleRing K] (v : α → K), v j ≠ 0 →
        (ψ.Realize v ↔
          ∃ w : K, P.eval₂ (MvPolynomial.eval₂Hom (ZMod.castHom (dvd_refl p) K) v) w =
            MvPolynomial.eval₂Hom (ZMod.castHom (dvd_refl p) K) v g) := by
  obtain ⟨Q, hQ, hPQ⟩ := hP.exists_C_mul_eq_comp p g
  obtain ⟨φ₁, hφ₁, h₁⟩ := AdditiveFragment.exists_realize_iff (isAdditive_X.C_mul g) j
  obtain ⟨φ₂, hφ₂, h₂⟩ := AdditiveFragment.exists_realize_iff (hQ.C_mul (MvPolynomial.X j)) j
  refine ⟨φ₁.not ⊔ φ₂, .sup (.not (.of hφ₁)) (.of hφ₂), fun K _ _ _ v hv => ?_⟩
  rw [Formula.realize_sup, Formula.realize_not, h₁ K v, h₂ K v]
  set ev := MvPolynomial.eval₂Hom (ZMod.castHom (dvd_refl p) K) v with hev
  have hj : ev (MvPolynomial.X j) = v j := MvPolynomial.eval₂Hom_X' _ _ _
  have hcomp (w : K) : ev g * Q.eval₂ ev w = P.eval₂ ev (ev g * w) := by
    have h1 := congrArg (fun A => A.eval₂ ev w) hPQ
    simpa only [eval₂_mul, eval₂_C, eval₂_comp, eval₂_X] using h1
  simp only [eval₂_mul, eval₂_C, eval₂_X, hj]
  by_cases hg : ev g = 0
  · -- if `g(x) = 0`, then both sides are true
    refine iff_of_true (Or.inl ?_) ⟨0, ?_⟩
    · rintro ⟨w, hw⟩
      rw [hg, zero_mul] at hw
      exact hv hw.symm
    · have h1 := hP.eval₂_add ev 0 0
      rw [add_zero, left_eq_add] at h1
      rw [h1, hg]
  · rw [or_iff_right (not_not.2 ⟨v j / ev g, mul_div_cancel₀ _ hg⟩)]
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨ev g * w, ?_⟩
      rw [← hcomp, mul_left_cancel₀ hv (hw.trans (mul_one _).symm), mul_one]
    · rintro ⟨w, hw⟩
      refine ⟨w / ev g, ?_⟩
      have h1 := hcomp (w / ev g)
      rw [mul_div_cancel₀ _ hg, hw] at h1
      rw [mul_left_cancel₀ hg (h1.trans (mul_one _).symm), mul_one]

/-- Let `F` be the field with two elements. Then every formula of the language of valued fields is
equivalent in `F((t^ℚ))` to a Boolean combination of formulas in the additive fragment. -/
theorem exists_additiveFragmentBool_of_natCard_eq_two (F : Type u) [Field F]
    (hF : Nat.card F = 2) [CompatibleRing F⟦ℚ⟧] {α : Type} [Finite α] (φ : valLang.Formula α) :
    ∃ ψ : Language.ring.Formula α, AdditiveFragmentBool 2 ψ ∧
      ∀ x : α → F⟦ℚ⟧, (hahnRing F).Realize φ x ↔ ψ.Realize x := by
  classical
  have := Fintype.ofFinite α
  have := charP_two_of_natCard_eq_two hF
  have : CharP F⟦ℚ⟧ 2 := charP_of_injective_ringHom HahnSeries.C_injective 2
  have htop : AdditiveFragmentBool 2 (⊤ : Language.ring.Formula α) := .of .top
  have hbot : AdditiveFragmentBool 2 (⊥ : Language.ring.Formula α) := .of .bot
  obtain ⟨S, hS⟩ := exists_additiveConditions_of_natCard_eq_two F hF φ
  -- the formula `x_j = 0`
  have hzero (j : α) : ∃ ψ : Language.ring.Formula α, AdditiveFragmentBool 2 ψ ∧
      ∀ x ∈ (Set.univ : Set (α → F⟦ℚ⟧)), ψ.Realize x ↔ x j = 0 := by
    obtain ⟨ψ, hψ, h⟩ := AdditiveFragment.exists_realize_iff
      (P := (0 : (MvPolynomial α (ZMod 2))[X])) (by simp [IsAdditive]) j
    refine ⟨ψ, .of hψ, fun x _ => (h F⟦ℚ⟧ x).trans ?_⟩
    simp only [eval₂_zero, exists_const]
    exact eq_comm
  -- the formula `φ` for the tuples with `x_j ≠ 0`
  have hne (j : α) : ∃ ψ : Language.ring.Formula α, AdditiveFragmentBool 2 ψ ∧
      ∀ x ∈ (Set.univ : Set (α → F⟦ℚ⟧)),
        ψ.Realize x ↔ x j ≠ 0 ∧ (hahnRing F).Realize φ x := by
    obtain ⟨ψ₀, hψ₀, h₀⟩ := hzero j
    obtain ⟨ψ, hψ, h⟩ := exists_formula_realize_iff (L := Language.ring) (M := F⟦ℚ⟧)
      (P := fun ψ : Language.ring.Formula α => AdditiveFragmentBool 2 ψ) htop hbot
      (fun _ _ => .inf) (fun _ _ => .sup) (D := {x | x j ≠ 0})
      (H := fun c : AdditiveCondition F α => c.Holds) (fun c => by
        obtain ⟨P, g, hP, h⟩ := c.exists_zmod_two hF
        obtain ⟨ψ, hψ, h'⟩ := exists_additiveFragmentBool hP g j
        exact ⟨ψ, hψ, fun x hx => (h' F⟦ℚ⟧ x hx).trans (h x).symm⟩) S
    refine ⟨ψ₀.not ⊓ ψ, .inf (.not hψ₀) hψ, fun x hx => ?_⟩
    rw [Formula.realize_inf, Formula.realize_not, h₀ x hx]
    exact and_congr_right fun hxj => (h x hxj).trans (hS x).symm
  obtain ⟨ψ₁, hψ₁, h₁⟩ := exists_formula_realize_iff (L := Language.ring) (M := F⟦ℚ⟧)
    (P := fun ψ : Language.ring.Formula α => AdditiveFragmentBool 2 ψ) htop hbot
    (fun _ _ => .inf) (fun _ _ => .sup) hne (Finset.univ.image fun j => {j})
  obtain ⟨ψ₂, hψ₂, h₂⟩ := exists_formula_realize_iff (L := Language.ring) (M := F⟦ℚ⟧)
    (P := fun ψ : Language.ring.Formula α => AdditiveFragmentBool 2 ψ) htop hbot
    (fun _ _ => .inf) (fun _ _ => .sup) hzero {Finset.univ}
  have h₁' (x : α → F⟦ℚ⟧) :
      ψ₁.Realize x ↔ ∃ j, x j ≠ 0 ∧ (hahnRing F).Realize φ x := by
    rw [h₁ x trivial]
    simp
  have h₂' (x : α → F⟦ℚ⟧) : ψ₂.Realize x ↔ x = 0 := by
    rw [h₂ x trivial]
    simp [funext_iff]
  -- the truth of `φ` at the zero tuple is fixed
  by_cases h0 : (hahnRing F).Realize φ (0 : α → F⟦ℚ⟧)
  · refine ⟨ψ₁ ⊔ ψ₂, .sup hψ₁ hψ₂, fun x => ?_⟩
    rw [Formula.realize_sup, h₁', h₂']
    rcases eq_or_ne x 0 with rfl | hx
    · simp [h0]
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
      exact ⟨fun h => Or.inl ⟨j, hj, h⟩, fun h => h.elim (fun ⟨_, _, h⟩ => h) fun h => (hx h).elim⟩
  · refine ⟨ψ₁, hψ₁, fun x => ?_⟩
    rw [h₁']
    rcases eq_or_ne x 0 with rfl | hx
    · simp [h0]
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
      exact ⟨fun h => ⟨j, hj, h⟩, fun ⟨_, _, h⟩ => h⟩

/-- **Theorem.** Let `F` be a finite field with `q` elements and characteristic `p`. Every formula
of the language of valued fields is equivalent in `F((t^ℚ))` to a Boolean combination of formulas in
the additive fragment if and only if `q = 2`. -/
theorem eliminatesTo_additiveFragmentBool_iff (F : Type u) [Field F] [Finite F] (p : ℕ)
    [CharP F p] :
    EliminatesTo F (fun _ => {ψ | AdditiveFragmentBool p ψ}) ↔ Nat.card F = 2 := by
  constructor
  · intro h
    refine (answer F p).2.2.1 fun n φ => ?_
    obtain ⟨ψ, hψ, h⟩ := h n φ
    exact ⟨ψ, AdditiveFragmentBool.toTerms hψ, h⟩
  · intro hF n φ
    let := compatibleRingOfRing F⟦ℚ⟧
    let := valuedFieldStructure F
    have := (HahnSeries.valuation ℚ F).valuationSubring.valStructure_isExpansionOn
    obtain rfl := CharP.eq F (charP_two_of_natCard_eq_two hF) ‹CharP F p›
    obtain ⟨ψ, hψ, h⟩ := exists_additiveFragmentBool_of_natCard_eq_two F hF φ
    refine ⟨ψ, hψ, iff_completeTheory_of_forall_realize_iff fun x => (h x).trans ?_⟩
    exact (LHom.realize_onFormula _ ψ).symm

end P0087
