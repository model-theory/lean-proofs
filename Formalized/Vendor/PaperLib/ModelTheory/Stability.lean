/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE of PaperLib
(Formalized/Vendor/PaperLib/LICENSE).
Authors: The PaperLib contributors
-/
module

public import Mathlib.ModelTheory.Order

/-!
# The order property and stability

Copied from PaperLib (<https://github.com/google-deepmind/formal-papers>, Apache-2.0), commit
`a83cc06f`, file `PaperLib/ModelTheory/Classification/Stability.lean`. The original file has no
copyright header; the one above is the usual header of those files of PaperLib that have one.
Changes: only the definitions of the order property and of stability and the compactness theorem for
the order property were kept, with the lemmas that they need. The proofs were not changed.

## Main declarations

* `FirstOrder.Language.Formula.HasOrderPropertyAt`: the `k`-order property of `φ` in `M`.
* `FirstOrder.Language.Formula.HasOrderPropertyIn`: the infinite order property of `φ` in `M`.
* `FirstOrder.Language.Theory.HasOrderProperty`: `T` admits a nonempty model giving `φ` the order
  property.
* `FirstOrder.Language.Theory.hasOrderProperty_iff_forall_nat`: compactness characterization via
  finite `k`-order configurations.
* `FirstOrder.Language.Theory.IsStableFormula` / `FirstOrder.Language.Theory.IsStable`: formula and
  theory stability.
-/

@[expose] public section

universe u v u₁ u₂ w

namespace FirstOrder.Language

open FirstOrder

/-! ### 1. The Order Property -/

namespace Formula

section Structure

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}
variable (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M]

/-- A partitioned formula `φ(x; y)` has the `k`-order property in an `L`-structure `M` if there
exist `k` object tuples `a₀, …, a_{k-1}` and `k` parameter tuples `b₀, …, b_{k-1}` in `M` such
that `M ⊨ φ(aᵢ; bⱼ)` holds if and only if `i < j`. -/
def HasOrderPropertyAt (k : ℕ) : Prop :=
  ∃ (a : Fin k → α → M) (b : Fin k → β → M),
    ∀ i j : Fin k, φ.Realize (Sum.elim (a i) (b j)) ↔ i < j

/-- A partitioned formula `φ(x; y)` has the infinite order property in `M` if there exist infinite
sequences `(aᵢ)_{i ∈ ℕ}` and `(bⱼ)_{j ∈ ℕ}` in `M` such that `M ⊨ φ(aᵢ; bⱼ)` iff `i < j`. -/
def HasOrderPropertyIn : Prop :=
  ∃ (a : ℕ → α → M) (b : ℕ → β → M), ∀ i j : ℕ, φ.Realize (Sum.elim (a i) (b j)) ↔ i < j

variable {φ M}

/-- The infinite order property in `M` implies the `k`-order property in `M` for every `k : ℕ`. -/
theorem HasOrderPropertyIn.hasOrderPropertyAt (h : φ.HasOrderPropertyIn M) (k : ℕ) :
    φ.HasOrderPropertyAt M k := by
  rcases h with ⟨a, b, hab⟩
  exact ⟨fun i ↦ a i.val, fun j ↦ b j.val, fun i j ↦ hab i.val j.val⟩

end Structure

end Formula

/-! ### Constant-Expansion Machinery for Compactness and Universe Transfer -/

section OrdTheory

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

private abbrev OrdConst (α : Type u₁) (β : Type u₂) : Type (max u₁ u₂) := (ℕ × α) ⊕ (ℕ × β)

private abbrev ordInl (α : Type u₁) (β : Type u₂) (i : ℕ) (x : α) : OrdConst α β := Sum.inl (i, x)

private abbrev ordInr (α : Type u₁) (β : Type u₂) (j : ℕ) (y : β) : OrdConst α β := Sum.inr (j, y)

private def ordAtom (φ : L.Formula (α ⊕ β)) (i j : ℕ) : L[[OrdConst α β]].Sentence :=
  ((L.lhomWithConstants (OrdConst α β)).onFormula φ).subst
    (Sum.elim (fun x ↦ (L.con (ordInl α β i x)).term) (fun y ↦ (L.con (ordInr α β j y)).term))

private def ordSignedSentence (φ : L.Formula (α ⊕ β)) (i j : ℕ) : L[[OrdConst α β]].Sentence :=
  if i < j then ordAtom φ i j else ∼(ordAtom φ i j)

private def ordTheory (T : L.Theory) (φ : L.Formula (α ⊕ β)) : L[[OrdConst α β]].Theory :=
  (L.lhomWithConstants (OrdConst α β)).onTheory T ∪
    Set.range (Function.uncurry (ordSignedSentence φ))

private lemma realize_ordAtom {M : Type w} [L.Structure M] [L[[OrdConst α β]].Structure M]
    [(L.lhomWithConstants (OrdConst α β)).IsExpansionOn M] (φ : L.Formula (α ⊕ β)) (i j : ℕ) :
    M ⊨ ordAtom φ i j ↔
      φ.Realize (Sum.elim (fun x ↦ (L.con (ordInl α β i x) : M))
        (fun y ↦ (L.con (ordInr α β j y) : M))) := by
  simp only [ordAtom, Sentence.Realize, Formula.Realize, BoundedFormula.realize_subst,
    LHom.onFormula, LHom.realize_onBoundedFormula]
  refine iff_of_eq (congrArg (fun v ↦ BoundedFormula.Realize φ v default) ?_)
  funext z; cases z <;> simp

private lemma realize_ordSignedSentence {M : Type w} [L.Structure M]
    [L[[OrdConst α β]].Structure M] [(L.lhomWithConstants (OrdConst α β)).IsExpansionOn M]
    (φ : L.Formula (α ⊕ β)) (i j : ℕ) :
    M ⊨ ordSignedSentence φ i j ↔
      (φ.Realize (Sum.elim (fun x ↦ (L.con (ordInl α β i x) : M))
        (fun y ↦ (L.con (ordInr α β j y) : M))) ↔ i < j) := by
  dsimp only [ordSignedSentence]; split_ifs with hij <;> simp [realize_ordAtom, hij]

private lemma exists_model_of_ordTheory_isSatisfiable {T : L.Theory} {φ : L.Formula (α ⊕ β)}
    (hsat : (ordTheory T φ).IsSatisfiable) :
    ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
      φ.HasOrderPropertyIn M := by
  obtain ⟨N⟩ := hsat
  let _ : L.Structure N := (L.lhomWithConstants (OrdConst α β)).reduct N
  have hT : (N : Type (max u v u₁ u₂)) ⊨ T :=
    (LHom.onTheory_model _ T).mp (N.is_model.mono Set.subset_union_left)
  have _ : (N : Type (max u v u₁ u₂)) ⊨ Set.range (Function.uncurry (ordSignedSentence φ)) :=
    N.is_model.mono Set.subset_union_right
  refine ⟨N, inferInstance, inferInstance, hT,
    fun i x ↦ (L.con (ordInl α β i x) : N), fun j y ↦ (L.con (ordInr α β j y) : N), fun i j ↦ ?_⟩
  exact (realize_ordSignedSentence φ i j).mp
    (Theory.realize_sentence_of_mem (Set.range (Function.uncurry (ordSignedSentence φ)))
      ⟨(i, j), rfl⟩)

end OrdTheory

namespace Theory

section OrderProperty

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

/-- A theory `T` gives a partitioned formula `φ(x; y)` the order property if `T` admits a nonempty
model in which `φ` has the infinite order property (recorded in the canonical Löwenheim–Skolem
universe `max u v u₁ u₂`, and equivalent to existence in any universe by `of_model`). -/
def HasOrderProperty (T : L.Theory) (φ : L.Formula (α ⊕ β)) : Prop :=
  ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
    φ.HasOrderPropertyIn M

/-- Universe-polymorphic introduction rule: if `φ` has the infinite order property in any nonempty
model `M : Type w` of `T`, then `T.HasOrderProperty φ` holds. -/
theorem HasOrderProperty.of_model {T : L.Theory} {φ : L.Formula (α ⊕ β)}
    {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T] (h : φ.HasOrderPropertyIn M) :
    T.HasOrderProperty φ := by
  rcases h with ⟨a, b, hab⟩
  let _ : (constantsOn (OrdConst α β)).Structure M :=
    constantsOn.structure (Sum.elim (Function.uncurry a) (Function.uncurry b))
  have _ : M ⊨ ordTheory T φ := by
    refine ((LHom.onTheory_model _ T).mpr inferInstance).union ?_
    rw [Theory.model_iff]
    rintro ψ ⟨⟨i, j⟩, rfl⟩
    exact (realize_ordSignedSentence φ i j).mpr (hab i j)
  exact exists_model_of_ordTheory_isSatisfiable (Theory.Model.isSatisfiable M)

/-- **Compactness for the order property**: `T` gives `φ(x; y)` the order property if and only if
for every `k : ℕ` there exists a nonempty model of `T` in which `φ` has the `k`-order property. -/
theorem hasOrderProperty_iff_forall_nat {T : L.Theory} {φ : L.Formula (α ⊕ β)} :
    T.HasOrderProperty φ ↔
      ∀ k : ℕ, ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
        φ.HasOrderPropertyAt M k := by
  refine ⟨fun ⟨M, hS, hN, hM, hIn⟩ k ↦ ⟨M, hS, hN, hM, hIn.hasOrderPropertyAt k⟩, fun hk ↦ ?_⟩
  classical
  apply exists_model_of_ordTheory_isSatisfiable
  rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]
  intro Δ hΔ
  have hbound : ∃ K : ℕ, 1 ≤ K ∧ ∀ ψ ∈ Δ, ψ ∈ (L.lhomWithConstants (OrdConst α β)).onTheory T ∨
      ∃ i < K, ∃ j < K, ordSignedSentence φ i j = ψ := by
    induction Δ using Finset.induction_on with
    | empty => exact ⟨1, le_rfl, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
    | insert ψ₀ s _ ih =>
      rcases ih (Set.Subset.trans (Finset.coe_subset.mpr (Finset.subset_insert _ _)) hΔ) with
        ⟨K, hK1, hKs⟩
      rcases hΔ (Finset.mem_insert_self _ _) with hT | ⟨⟨i₀, j₀⟩, rfl⟩
      · exact ⟨K, hK1, fun ψ hψ ↦
          (Finset.mem_insert.mp hψ).elim (fun h ↦ h ▸ Or.inl hT) (hKs ψ)⟩
      · refine ⟨max K (max (i₀ + 1) (j₀ + 1)), le_trans hK1 (le_max_left _ _), fun ψ hψ ↦ ?_⟩
        rcases Finset.mem_insert.mp hψ with rfl | hψs
        · exact Or.inr ⟨i₀, by omega, j₀, by omega, rfl⟩
        · exact (hKs ψ hψs).imp id fun ⟨i, hi, j, hj, hEq⟩ ↦
            ⟨i, hi.trans_le (le_max_left _ _), j, hj.trans_le (le_max_left _ _), hEq⟩
  rcases hbound with ⟨K, hK1, hKΔ⟩
  obtain ⟨M, hStr, hNe, hMod, aK, bK, habK⟩ := hk K
  let _ : L.Structure M := hStr
  have _ : Nonempty M := hNe
  have _ : M ⊨ T := hMod
  let a : ℕ → α → M := fun i ↦ if hi : i < K then aK ⟨i, hi⟩ else aK ⟨0, by omega⟩
  let b : ℕ → β → M := fun j ↦ if hj : j < K then bK ⟨j, hj⟩ else bK ⟨0, by omega⟩
  let _ : (constantsOn (OrdConst α β)).Structure M :=
    constantsOn.structure (Sum.elim (Function.uncurry a) (Function.uncurry b))
  have _ : M ⊨ (L.lhomWithConstants (OrdConst α β)).onTheory T :=
    (LHom.onTheory_model _ T).mpr inferInstance
  have _ : M ⊨ (Δ : L[[OrdConst α β]].Theory) := by
    rw [Theory.model_iff]
    intro ψ hψ
    rcases hKΔ ψ hψ with hT | ⟨i, hi, j, hj, rfl⟩
    · exact Theory.realize_sentence_of_mem ((L.lhomWithConstants (OrdConst α β)).onTheory T) hT
    · rw [realize_ordSignedSentence]
      change φ.Realize (Sum.elim (a i) (b j)) ↔ i < j
      simp only [a, b, hi, hj, ↓reduceDIte]
      exact habK ⟨i, hi⟩ ⟨j, hj⟩
  exact Theory.Model.isSatisfiable M

/-- A partitioned formula `φ(x; y)` is stable over a theory `T` if `T` does not give `φ` the order
property. -/
def IsStableFormula (T : L.Theory) (φ : L.Formula (α ⊕ β)) : Prop := ¬ T.HasOrderProperty φ

/-- A first-order theory `T` is stable if every partitioned formula `φ(x; y)` in finitely many free
variables is stable over `T`. -/
def IsStable (T : L.Theory) : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), T.IsStableFormula φ

end OrderProperty

end Theory

end FirstOrder.Language
