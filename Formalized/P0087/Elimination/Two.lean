module

public import Formalized.P0087.Elimination.Defs
public import Formalized.P0087.Elimination.Transfer
public import Mathlib.Algebra.Ring.Pi
import Formalized.Common.HahnField.ModelComplete

/-!
# Elimination down to additive conditions for the field with two elements

Let `F` be the field with two elements. We prove that every formula of the language of valued fields
is equivalent in `F((t^ℚ))` to a finite disjunction of finite conjunctions of additive conditions
`∃ w, P(x, w) = g(x)` over `F` (`P0087.exists_additiveConditions_of_natCard_eq_two`). This is the
general theorem `P0087.exists_finset_condSet` for the ring of all polynomial functions.

The file `Formalized/P0087/Elimination/Formulas.lean` gives this result in the form of an
elimination down to a set of formulas. For all finite fields `F` there is a theorem of the same
kind, with additional terms; see `Formalized/P0087/Roots.lean`.
-/

@[expose] public section

open Polynomial FirstOrder FirstOrder.Language FirstOrder.Ring TauCeti HahnField
open scoped HahnSeries

universe u

namespace P0087

/-! ### Polynomial functions -/

section PolyFun

variable {F : Type*} [Field F] {α : Type*}

@[simp]
theorem polyEval_X (x : α → F⟦ℚ⟧) (i : α) : polyEval x (MvPolynomial.X i) = x i :=
  MvPolynomial.eval₂Hom_X' _ _ _

@[simp]
theorem polyEval_C (x : α → F⟦ℚ⟧) (a : F) : polyEval x (MvPolynomial.C a) = HahnSeries.C a :=
  MvPolynomial.eval₂Hom_C _ _ _

variable (F α) in
/-- The homomorphism that maps a polynomial to the function that it defines. -/
noncomputable def polyFun : MvPolynomial α F →+* ((α → F⟦ℚ⟧) → F⟦ℚ⟧) :=
  RingHom.pi fun x => polyEval x

theorem polyFun_apply (g : MvPolynomial α F) (x : α → F⟦ℚ⟧) : polyFun F α g x = polyEval x g := rfl

/-- Additive conditions over the ring of polynomial functions are additive conditions over `F`. -/
theorem exists_additiveCondition_holds_iff (p : ℕ) [Fact p.Prime] [CharP F p] {n : ℕ}
    (c : Fin n → (polyFun F α).range) (g : (polyFun F α).range) :
    ∃ a : AdditiveCondition F α, ∀ x, a.Holds x ↔
      x ∈ condSet p (fun i => (c i : (α → F⟦ℚ⟧) → F⟦ℚ⟧)) g := by
  choose C hC using fun i => (c i).2
  obtain ⟨G, hG⟩ := g.2
  refine ⟨⟨∑ i, Polynomial.C (C i) * X ^ p ^ (i : ℕ), ?_, G⟩, fun x => ?_⟩
  · rw [isAdditive_iff_mem_span p]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · refine exists_congr fun w => ?_
    have h1 : (∑ i, Polynomial.C (C i) * X ^ p ^ (i : ℕ)).eval₂ (polyEval x) w =
        ∑ i, (c i : (α → F⟦ℚ⟧) → F⟦ℚ⟧) x * w ^ p ^ (i : ℕ) := by
      rw [eval₂_finsetSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [eval₂_mul, eval₂_C, eval₂_X_pow, ← hC, polyFun_apply]
    rw [h1, ← hG, polyFun_apply]

end PolyFun

/-! ### The theorem -/

/-- **Theorem.** Let `F` be the field with two elements. Then every formula of the language of
valued fields is equivalent in `F((t^ℚ))` to a finite disjunction of finite conjunctions of additive
conditions over `F`: there are finitely many finite sets `T` of additive conditions such that the
formula is true for a tuple `x` if and only if all conditions in one of the sets `T` are true
for `x`. -/
theorem exists_additiveConditions_of_natCard_eq_two (F : Type u) [Field F] (hF : Nat.card F = 2)
    {α : Type} [Finite α] (φ : valLang.Formula α) :
    ∃ S : Finset (Finset (AdditiveCondition F α)), ∀ x : α → F⟦ℚ⟧,
      (hahnRing F).Realize φ x ↔ ∃ T ∈ S, ∀ c ∈ T, c.Holds x := by
  classical
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨p, f, _, _, hf, hq⟩ := exists_charP_natCard_eq_pow F
  obtain ⟨T, hT⟩ := exists_finset_condSet F p (polyFun F α).range
    (fun c => ⟨MvPolynomial.C c, _root_.funext fun x => polyEval_C x c⟩)
    (fun h hh => ⟨h, hh, fun x => ⟨1, by rw [hF, one_pow], by rw [hF, one_mul, pow_one]⟩⟩) φ
    (fun i => ⟨fun x => x i, MvPolynomial.X i, _root_.funext fun x => polyEval_X x i⟩)
  choose a ha using fun i : Σ n, (Fin n → (polyFun F α).range) × (polyFun F α).range =>
    exists_additiveCondition_holds_iff p i.2.1 i.2.2
  refine ⟨T.image fun t => t.image a, fun x => (hT x).trans ?_⟩
  simp only [Finset.mem_image, exists_exists_and_eq_and, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, ha]

end P0087
