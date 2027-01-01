module

public import Formalized.Common.PeanoMathlib.Elementary
public import Formalized.Vendor.AlphaCentauri.FirstOrder.Arithmetic.Model.Basic
public import Foundation.FirstOrder.LK.Soundness
public import Mathlib.ModelTheory.ElementarySubstructures

/-!
# Elementary extensions in Mathlib and in Foundation

Let `M` and `N` be structures with `0`, `1`, `+`, `·` and `<`.

* `PA.eval_map`: an elementary embedding from `M` to `N` in the sense of Mathlib preserves all
  formulas of Foundation.
* `PA.toElementaryEmbedding`: conversely, a map that preserves all formulas of Foundation is an
  elementary embedding in the sense of Mathlib.
* `PA.elementaryRange`: the image of such a map is an elementary substructure of `N`.
* `PA.isNonstandardElement_iff`: an element of a model of Peano arithmetic is larger than all
  natural numbers if and only if it is nonstandard in the sense of AlphaCentauri. The natural number
  `n` is the same element of the model in both cases (`PA.natCast_congr`).
* `PA.exists_theory`: the theory of a model of Peano arithmetic, in the sense of Foundation.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open FFL.FirstOrder (Semiterm Semiformula ArithmeticSemisentence ArithmeticSentence ArithmeticTheory
  Rew Rewriting)
open FFL (ORingStructure)
open scoped FFL.FirstOrder.Arithmetic

namespace PA

section

variable {K M N : Type*} [ORingStructure K] [ORingStructure M] [ORingStructure N] {n : ℕ}

/-- A formula of Foundation with `n` bound variables, as a formula of Mathlib. -/
theorem realize_toFormula_empty (φ : ArithmeticSemisentence n) (v : Fin n → K) :
    (toFormula φ true).Realize Empty.elim (v ∘ Fin.rev) ↔ K ⊧/v φ :=
  realize_toFormula_true φ Empty.elim v

/-- The formula in which the `n` free variables of `φ` are bound variables. -/
def bindVars (φ : Semiformula ℒₒᵣ (Fin n) 0) : ArithmeticSemisentence n :=
  Rewriting.app (Rew.bind (fun i => i.elim0) fun i => .bvar i : Rew ℒₒᵣ (Fin n) 0 Empty n) φ

theorem eval_bindVars (φ : Semiformula ℒₒᵣ (Fin n) 0) (v : Fin n → K) :
    K ⊧/v (bindVars φ) ↔ Formula.Realize (toFormula φ true) v := by
  refine (Semiformula.eval_rew _ φ).trans ((realize_toFormula_true φ _ _).symm.trans ?_)
  refine iff_of_eq (congrArg₂ (BoundedFormula.Realize _) ?_ (Subsingleton.elim _ _))
  funext x
  simp

/-- An elementary embedding in the sense of Mathlib preserves all formulas of Foundation. -/
theorem eval_map (j : M ↪ₑ[lang] N) (n : ℕ) (φ : ArithmeticSemisentence n) (v : Fin n → M) :
    M ⊧/v φ ↔ N ⊧/(j ∘ v) φ := by
  rw [← realize_toFormula_empty, ← realize_toFormula_empty, ← j.map_boundedFormula]
  exact iff_of_eq (congrArg (fun a => (toFormula φ true).Realize a (j ∘ v ∘ Fin.rev))
    (Subsingleton.elim _ _))

variable (j : M → N)
  (hj : ∀ (n : ℕ) (φ : ArithmeticSemisentence n) (v : Fin n → M), M ⊧/v φ ↔ N ⊧/(j ∘ v) φ)

/-- A map that preserves all formulas of Foundation is an elementary embedding in the sense of
Mathlib. -/
def toElementaryEmbedding : M ↪ₑ[lang] N where
  toFun := j
  map_formula' n φ x := by
    obtain ⟨ψ, rfl⟩ := toFormula_surjective (ξ := Fin n) (n := 0) φ
    exact (eval_bindVars ψ (j ∘ x)).symm.trans ((hj n _ x).symm.trans (eval_bindVars ψ x))

@[simp] theorem coe_toElementaryEmbedding : ⇑(toElementaryEmbedding j hj) = j := rfl

/-- The image of a map that preserves all formulas is an elementary substructure. -/
def elementaryRange : lang.ElementarySubstructure N where
  toSubstructure := (toElementaryEmbedding j hj).toEmbedding.toHom.range
  isElementary' n φ x := by
    let e := (toElementaryEmbedding j hj).toEmbedding.equivRange
    have h₁ := StrongHomClass.realize_formula e φ (v := e.symm ∘ x)
    have h₂ := (toElementaryEmbedding j hj).map_formula φ (e.symm ∘ x)
    have h₃ : e ∘ e.symm ∘ x = x := funext fun i => e.apply_symm_apply (x i)
    rw [h₃] at h₁
    rw [h₁, ← h₂]
    exact iff_of_eq (congrArg φ.Realize (funext fun i => (congrArg Subtype.val
      (congrFun h₃ i)).symm))

@[simp] theorem coe_elementaryRange : (elementaryRange j hj : Set N) = Set.range j := by
  ext x
  exact Hom.mem_range

end

/-! ### Nonstandard elements -/

/-- If two semirings on the same set have the same `0`, `1` and `+`, then every natural number is
the same element in both. -/
theorem natCast_congr {M : Type*} (A B : CommSemiring M) (h₀ : A.toZero = B.toZero)
    (h₁ : A.toOne = B.toOne) (h : A.toAdd = B.toAdd) (n : ℕ) :
    (letI := A; (n : M)) = (letI := B; (n : M)) := by
  induction n with
  | zero =>
    refine (@Nat.cast_zero M (@NonAssocSemiring.toAddCommMonoidWithOne M
      A.toSemiring.toNonAssocSemiring).toAddMonoidWithOne).trans (Eq.trans ?_ (@Nat.cast_zero M
        (@NonAssocSemiring.toAddCommMonoidWithOne M
          B.toSemiring.toNonAssocSemiring).toAddMonoidWithOne).symm)
    exact congrArg (fun z : Zero M => z.zero) h₀
  | succ n ih =>
    refine (@Nat.cast_succ M (@NonAssocSemiring.toAddCommMonoidWithOne M
      A.toSemiring.toNonAssocSemiring).toAddMonoidWithOne n).trans (Eq.trans ?_ (@Nat.cast_succ M
        (@NonAssocSemiring.toAddCommMonoidWithOne M
          B.toSemiring.toNonAssocSemiring).toAddMonoidWithOne n).symm)
    exact congr (congr (congrArg (fun z : Add M => z.add) h) ih)
      (congrArg (fun z : One M => z.one) h₁)

/-- An element of a model of Peano arithmetic is larger than all natural numbers if and only if it
is nonstandard in the sense of AlphaCentauri. -/
theorem isNonstandardElement_iff {M : Type*} [i : Model M] (c : M) :
    (haveI := models_peano M; FFL.FirstOrder.Arithmetic.IsNonstandardElement c) ↔
      ∀ n : ℕ, (n : M) < c := by
  have := models_peano M
  refine forall_congr' fun n => ?_
  have h := natCast_congr (M := M) (modelOfPeano M).toCommSemiring i.toCommSemiring rfl rfl rfl n
  exact iff_of_eq (congrArg (· < c) h)

/-! ### The theory of a model -/

/-- If every sentence of Foundation that is true in `K` is true in `N`, then `K` and `N` satisfy the
same sentences of Mathlib. -/
theorem elementarilyEquivalent_of_forall_models {K N : Type*} [ORingStructure K]
    [ORingStructure N] (h : ∀ σ : ArithmeticSentence, K↓[ℒₒᵣ] ⊧ σ → N↓[ℒₒᵣ] ⊧ σ) :
    K ≅[lang] N := by
  refine elementarilyEquivalent_iff.mpr fun φ => ?_
  obtain ⟨σ, rfl⟩ := toFormula_surjective (ξ := Empty) (n := 0) φ
  refine ⟨fun h₁ => (realize_toFormula_sentence σ).mpr
    (h σ ((realize_toFormula_sentence σ).mp h₁)), fun h₁ => ?_⟩
  by_contra h₂
  have h₃ : K↓[ℒₒᵣ] ⊧ ∼σ := FFL.Semantics.Not.models_not.mpr fun h₃ =>
    h₂ ((realize_toFormula_sentence σ).mpr h₃)
  exact FFL.Semantics.Not.models_not.mp (h _ h₃) ((realize_toFormula_sentence σ).mp h₁)

/-- The theory of a model `K` of Peano arithmetic, in the sense of Foundation: a consistent and
complete theory that contains Peano arithmetic, whose models satisfy the same sentences as `K`. -/
theorem exists_theory (K : Type*) [Model K] : ∃ T : ArithmeticTheory, 𝗣𝗔 ⪯ T ∧
    FFL.Entailment.Consistent T ∧ FFL.Entailment.Complete T ∧
      ∀ (N : Type) [ORingStructure N], N↓[ℒₒᵣ] ⊧* T → K ≅[lang] N := by
  have hK := models_peano K
  let T : ArithmeticTheory := {σ | K↓[ℒₒᵣ] ⊧ σ}
  have hT : K↓[ℒₒᵣ] ⊧* T := FFL.FirstOrder.models_theory_iff.mpr fun σ hσ => hσ
  refine ⟨T, FFL.Entailment.WeakerThan.ofSubset fun σ hσ =>
    FFL.FirstOrder.models_theory_iff.mp hK σ hσ, FFL.FirstOrder.consistent_of_model T K,
    ⟨fun σ => ?_⟩, fun N _ hN => elementarilyEquivalent_of_forall_models fun σ hσ =>
      FFL.FirstOrder.models_theory_iff.mp hN σ hσ⟩
  by_cases h : K↓[ℒₒᵣ] ⊧ σ
  · exact .inl (FFL.Entailment.by_axm h)
  · exact .inr (FFL.Entailment.by_axm (FFL.Semantics.Not.models_not.mpr h))

end PA
