module

public import Formalized.Common.NSOP1.Basic
public import Formalized.Common.OmegaStable
import Formalized.Common.ElementarilyEquivalentTuples
import Formalized.Common.NSOP1.Transfer

/-!
# ω-stable theories and the orbits in monster models

* `FirstOrder.Language.exists_realize_completeType`: a complete type over a small subset of an
  elementary submodel of a monster model is realized in the monster model.
* `FirstOrder.Language.Theory.isOmegaStable_of_forall`: a theory is ω-stable if in all its monster
  models and for every countable set `A` the elements have only countably many orbits under the
  automorphisms over `A`.
-/

@[expose] public section

universe u v w

open Set

namespace FirstOrder.Language

variable {L : Language.{u, v}}

/-- If the elements of `𝕄` have only countably many orbits over each countable set, then the same is
true for the `n`-tuples. -/
theorem exists_countable_orbits {𝕄 : Type w} [L.Structure 𝕄]
    (h : ∀ A : Set 𝕄, A.Countable → ∃ R : Set 𝕄, R.Countable ∧
      ∀ x, ∃ σ : 𝕄 ≃[L] 𝕄, σ.Fixes A ∧ σ x ∈ R) (n : ℕ) (A : Set 𝕄) (hA : A.Countable) :
    ∃ R : Set (Fin n → 𝕄), R.Countable ∧ ∀ x, ∃ σ : 𝕄 ≃[L] 𝕄, σ.Fixes A ∧ σ ∘ x ∈ R := by
  induction n with
  | zero => exact ⟨univ, countable_univ, fun x => ⟨.refl L 𝕄, .refl A, mem_univ _⟩⟩
  | succ n ih =>
    obtain ⟨R, hR, hR'⟩ := ih
    choose S hS hS' using fun r : Fin n → 𝕄 => h (A ∪ range r) (hA.union (countable_range r))
    refine ⟨⋃ r ∈ R, (fun s => (Fin.snoc r s : Fin (n + 1) → 𝕄)) '' S r,
      hR.biUnion fun r _ => (hS r).image _, fun x => ?_⟩
    obtain ⟨σ, hσ, hσR⟩ := hR' (fun i => x i.castSucc)
    obtain ⟨τ, hτ, hτS⟩ := hS' _ (σ (x (Fin.last n)))
    refine ⟨τ.comp σ, (hτ.mono subset_union_left).comp hσ,
      mem_biUnion hσR ⟨_, hτS, funext fun i => ?_⟩⟩
    induction i using Fin.lastCases with
    | last => simp
    | cast i => simpa using (hτ _ (.inr (mem_range_self i))).symm

/-- A formula in the language with constants for the elements of `A`, written as a formula without
constants that has one more variable for each element of `A`. -/
def Formula.constantsToVars {A : Type*} {α : Type*} (φ : L[[A]].Formula α) : L.Formula (A ⊕ α) :=
  BoundedFormula.constantsVarsEquiv φ

theorem Formula.realize_constantsToVars {M : Type w} [L.Structure M] {A : Set M} {α : Type*}
    {φ : L[[A]].Formula α} {x : α → M} :
    φ.constantsToVars.Realize (Sum.elim (fun a : A => (a : M)) x) ↔ φ.Realize x :=
  BoundedFormula.realize_constantsVarsEquiv

/-- A complete type `p` over a small subset `A` of `M` is realized in every monster model that is an
elementary extension of `M`. -/
theorem exists_realize_completeType {κ : Cardinal.{w}} {M 𝕄 : Type w} [L.Structure M]
    [L.Structure 𝕄] [Nonempty M] [BigMonster L κ 𝕄] [RegularUncountable κ] (f : M ↪ₑ[L] 𝕄)
    {A : Set M} [SmallerThan κ A] {n : ℕ}
    (p : (L[[A]].completeTheory M).CompleteType (Fin n)) :
    ∃ x : Fin n → 𝕄, ∀ φ : L[[A]].Formula (Fin n), Formula.equivSentence φ ∈ p ↔
      φ.constantsToVars.Realize (Sum.elim (fun a => f a) x) := by
  obtain ⟨N, v, rfl⟩ := (L[[A]].completeTheory M).exists_modelType_is_realized_in p
  have hMN : M ≅[L[[A]]] N :=
    (completeTheory.isComplete L[[A]] M).models_elementarily_equivalent M N
  -- finitely many formulas are satisfied in `M` in the same way as in `N`
  have hfin (s : Finset {φ : L[[A]].Formula (Fin n) // φ.Realize v}) : ∃ x : Fin n → 𝕄, ∀ φ ∈ s,
      (φ.1.constantsToVars.relabel Sum.swap).Realize (Sum.elim x fun a : A => f a) := by
    obtain ⟨d, hd⟩ := hMN.exists_forall_realize_iff (fun φ : s => φ.1.1) v
    refine ⟨f ∘ d, fun φ hφ => ?_⟩
    have h₁ := (hd ⟨φ, hφ⟩).2 φ.2
    rw [Formula.realize_relabel, Sum.elim_swap, show (Sum.elim (fun a : A => f a) (f ∘ d)) =
      f ∘ Sum.elim (fun a : A => (a : M)) d by rw [Sum.comp_elim]; rfl, f.map_formula]
    exact Formula.realize_constantsToVars.2 h₁
  obtain ⟨x, hx⟩ := exists_forall_realize_of_finset (κ := κ) hfin
  refine ⟨x, fun φ => ?_⟩
  rw [Theory.CompleteType.formula_mem_typeOf]
  have key (φ : L[[A]].Formula (Fin n)) (h : φ.Realize v) :
      φ.constantsToVars.Realize (Sum.elim (fun a => f a) x) := by
    have := hx ⟨φ, h⟩
    rwa [Formula.realize_relabel, Sum.elim_swap] at this
  refine ⟨key φ, fun h => ?_⟩
  by_contra h'
  exact Formula.realize_not.1 (key φ.not (Formula.realize_not.2 h')) h

/-- **A criterion for ω-stability.** The theory `T` is ω-stable if in every monster model of `T` and
for every countable set `A` the elements have only countably many orbits under the automorphisms
over `A`. -/
theorem Theory.isOmegaStable_of_forall {T : L.Theory}
    (h : ∀ (𝕄 : Type (max u v)) [L.Structure 𝕄] [Nonempty 𝕄] [𝕄 ⊨ T] (κ : Cardinal.{max u v})
      [BigMonster L κ 𝕄] [RegularUncountable κ] (A : Set 𝕄), A.Countable →
        ∃ R : Set 𝕄, R.Countable ∧ ∀ x, ∃ σ : 𝕄 ≃[L] 𝕄, σ.Fixes A ∧ σ x ∈ R) :
    T.IsOmegaStable := by
  intro M _ _ _ A hA n
  obtain ⟨𝕄, _, f, κ, _, _, _, _⟩ := exists_elementaryEmbedding_bigMonster.{u, v, max u v, 0}
    (L := L) M A (Fin n)
  have : Nonempty 𝕄 := Nonempty.map f inferInstance
  have : 𝕄 ⊨ T := (f.theory_model_iff T).1 inferInstance
  obtain ⟨R, hR, hR'⟩ := exists_countable_orbits (h 𝕄 κ) n (f '' A) (hA.image _)
  have : SmallerThan κ A := by
    have := hA.to_subtype
    infer_instance
  choose x hx using exists_realize_completeType (κ := κ) f (A := A) (n := n)
  choose σ hσ hσR using hR'
  have := hR.to_subtype
  refine Function.Injective.countable (f := fun p => (⟨σ (x p) ∘ x p, hσR _⟩ : R))
    fun p q hpq => ?_
  have hpq' : σ (x p) ∘ x p = σ (x q) ∘ x q := congrArg Subtype.val hpq
  have key (p : (L[[A]].completeTheory M).CompleteType (Fin n)) (φ : L[[A]].Formula (Fin n)) :
      Formula.equivSentence φ ∈ p ↔
        φ.constantsToVars.Realize (Sum.elim (fun a => f a) (σ (x p) ∘ x p)) := by
    rw [hx, ← (σ (x p)).toElementaryEmbedding.map_formula, Sum.comp_elim]
    refine iff_of_eq (congrArg _ (congrArg (Sum.elim · _) (funext fun a => ?_)))
    exact hσ (x p) _ (mem_image_of_mem f a.2)
  refine SetLike.ext fun ψ => ?_
  obtain ⟨φ, rfl⟩ := Formula.equivSentence.surjective ψ
  rw [key p, key q, hpq']

end FirstOrder.Language
