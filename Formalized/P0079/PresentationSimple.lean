module

public import Formalized.Common.Forking
public import Formalized.P0079.PresentationCompanion
import Formalized.Common.TreeProperty
import Formalized.P0079.ActionCopies

/-!
# P0079: the model companion is simple

Let `S` be the model companion of the theory of infinite nondegenerate spaces with an action of a
group `G` by isometries (`P0079.Presentation.companion`). This file shows that `S` is simple, for
every group `G` (`P0079.Presentation.isSimple_companion`): no formula has the tree property.

* If a formula is true for a tuple `v` in a model of `S`, then this is explained by a finite pattern
  `π(x, z)`: there is a tuple `z` with `π(v, z)`, and the formula is true for every tuple `v'` of
  every model of `S` for which there is a tuple `z'` with `π(v', z')`
  (`P0079.Presentation.exists_pattern`). For existential formulas this is true in all nondegenerate
  spaces, and in `S` every formula is equivalent to an existential one.
* Suppose that a formula `φ(x; y)` has the tree property. Then there are tuples `a` and
  `f₀, f₁, …` in a model of `S` such that `φ(a; f₀)` is true, no tuple satisfies `K` of the formulas
  `φ(x; fₗ)`, and there is a tuple `e` such that `e` and `f₀` have the same type over `a` and all
  `fₗ` have the same type over `e`
  (`FirstOrder.Language.Theory.HasTreeProperty.exists_row`). Let `π(x, y, z)` be a pattern that
  explains `φ(a; f₀)`, and let `ρ(x, y)` say that the linear equations of the pattern have a
  solution `z`. Then `ρ` is a subspace. We have `ρ(a, f₀)`, hence `ρ(a, e)`, and there is an `x`
  with `ρ(x, fₗ)` and `ρ(x, e)`, because this is true for `l = 0`. So `ρ(a, fₗ)` is true for all
  `l`. By `P0079.FormAction.exists_common_solution` there is a tuple that satisfies `K` of the
  formulas `φ(x; fₗ)`, a contradiction.
-/

@[expose] public section

/-- Tuples with the same type satisfy the same uniformly definable conditions. -/
theorem FirstOrder.Language.Theory.UniformlyDefinable.iff_of_sameType {L : Language}
    {T : L.Theory} {α : Type*} {P : ∀ M : T.ModelType, (α → M) → Prop}
    (h : T.UniformlyDefinable P) {M N : T.ModelType} {a : α → M} {b : α → N}
    (hab : L.SameType a b) : P M a ↔ P N b := by
  obtain ⟨φ, hφ⟩ := h
  rw [← hφ, ← hφ]
  exact hab φ

namespace P0079

open FirstOrder Language Structure MonoidAlgebra FormAction Theory

variable {G : Type} [Group G] {L : Language.{0, 0}} {𝒮 : Presentation G L}

namespace Presentation

/-- If a formula is true for a tuple `v` in a model of the companion, then there are a finite
pattern `π(x, z)` and a tuple `z` with `π(v, z)`, such that the formula is true for every tuple `w`
of every model of the companion for which there is a tuple `z'` with `π(w, z')`. -/
theorem exists_pattern {α : Type} [Fintype α] (φ : L.Formula α) {M : 𝒮.Model}
    (hM : M ⊨ 𝒮.companion) (v : α → M) (h : φ.Realize v) :
    ∃ (κ : Type) (_ : Fintype κ) (π : FormAction.Pattern G (α ⊕ κ)) (z : κ → M),
      (action M).Satisfies π (Sum.elim v z) ∧
        ∀ N : 𝒮.Model, N ⊨ 𝒮.companion → ∀ (w : α → N) (z' : κ → N),
          (action N).Satisfies π (Sum.elim w z') → φ.Realize w := by
  obtain ⟨ψ, hψ, hφψ⟩ := 𝒮.isModelComplete_companion.exists_isExistential φ
  obtain ⟨κ, _, π, z, hz, hπ⟩ := 𝒮.exists_pattern_of_isExistential hψ (represents_action M)
    (nondegenerate_action M) v (hφψ.realize_iff.1 h)
  exact ⟨κ, _, π, z, hz, fun N hN w z' hw =>
    hφψ.realize_iff.2 (hπ (represents_action N) w z' hw)⟩

variable {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]

/-- The linear equations of the pattern `π(x, y, z)` have a solution `z`. -/
def Solvable (π : FormAction.Pattern G ((α ⊕ β) ⊕ κ)) (M : 𝒮.Model) (v : α ⊕ β → M) : Prop :=
  ∃ z : κ → M, ∀ ℓ ∈ π.eqs, (action M).form ℓ (Sum.elim v z) = 0

theorem definable_solvable (π : FormAction.Pattern G ((α ⊕ β) ⊕ κ)) :
    𝒮.T.UniformlyDefinable (Solvable (𝒮 := 𝒮) π) :=
  (definable_eqs π fun j => UniformlyDefinableFun.var _ j).exists_tuple

/-- That a pattern `π(x, y, z)` has a solution `x, z` is a uniformly definable property of `y`. -/
theorem definable_exists_satisfies (π : FormAction.Pattern G ((α ⊕ β) ⊕ κ)) :
    𝒮.T.UniformlyDefinable fun (M : 𝒮.Model) (y : β → M) =>
      ∃ (x : α → M) (z : κ → M), (action M).Satisfies π (Sum.elim (Sum.elim x y) z) := by
  let r : (α ⊕ β) ⊕ κ → β ⊕ (α ⊕ κ) :=
    Sum.elim (Sum.elim (Sum.inr ∘ Sum.inl) Sum.inl) (Sum.inr ∘ Sum.inr)
  have key : ∀ (M : 𝒮.Model) (x : α → M) (y : β → M) (z : κ → M),
      (fun j => Sum.elim y (Sum.elim x z) (r j)) = Sum.elim (Sum.elim x y) z := by
    intro M x y z
    ext ((i | i) | i) <;> rfl
  refine (definable_satisfies π fun j => UniformlyDefinableFun.var _ (r j)).exists_tuple.congr
    fun M y => ⟨fun ⟨xz, h⟩ => ⟨xz ∘ Sum.inl, xz ∘ Sum.inr, ?_⟩,
      fun ⟨x, z, h⟩ => ⟨Sum.elim x z, by rwa [key]⟩⟩
  rwa [← key, Sum.elim_comp_inl_inr]

/-- The solvable tuples form a subspace; here in characteristic two for a sum of three terms. -/
theorem Solvable.add_add {π : FormAction.Pattern G ((α ⊕ β) ⊕ κ)} {M : 𝒮.Model}
    {u v w : α ⊕ β → M} (hu : Solvable π M u) (hv : Solvable π M v) (hw : Solvable π M w) :
    Solvable π M (u + v + w) := by
  obtain ⟨x, hx⟩ := hu
  obtain ⟨y, hy⟩ := hv
  obtain ⟨z, hz⟩ := hw
  refine ⟨x + y + z, fun ℓ hℓ => ?_⟩
  rw [show Sum.elim (u + v + w) (x + y + z) = Sum.elim u x + Sum.elim v y + Sum.elim w z by
    ext (i | j) <;> rfl, form_add, form_add, hx ℓ hℓ, hy ℓ hℓ, hz ℓ hℓ, add_zero, add_zero]

/-- Let `f 0, f 1, …` be tuples that have the same type over a tuple `e`, and let `a` be a solution
of `φ(x; f 0)` such that `e` and `f 0` have the same type over `a`. Then for every `n` some tuple
satisfies `n` of the formulas `φ(x; f l)`. -/
theorem exists_forall_realize {M : 𝒮.Model} (hM : M ⊨ 𝒮.companion) (φ : L.Formula (α ⊕ β))
    {a : α → M} {e : β → M} {f : ℕ → β → M} (ha : φ.Realize (Sum.elim a (f 0)))
    (hae : L.SameType (Sum.elim a e) (Sum.elim a (f 0)))
    (hfe : ∀ l, L.SameType (Sum.elim (f l) e) (Sum.elim (f 0) e)) (n : ℕ) :
    ∃ s : Finset ℕ, s.card = n ∧ ∃ x : α → M, ∀ l ∈ s, φ.Realize (Sum.elim x (f l)) := by
  obtain ⟨κ, _, π, z, hz, hπ⟩ := exists_pattern φ hM _ ha
  obtain ⟨hD, hO⟩ := (model_companion_iff_action M).1 hM
  -- every pattern `π(x, f l, z)` has a solution, because this is true for `l = 0`
  have h₁ : ∀ l, ∃ x z, (action M).Satisfies π (Sum.elim (Sum.elim x (f l)) z) := fun l =>
    ((definable_exists_satisfies π).iff_of_sameType ((hfe l).comp Sum.inl)).2 ⟨a, z, hz⟩
  -- the linear equations of `π(a, f l, z)` have a solution
  have h₂ : ∀ l, Solvable π M (Sum.elim a (f l)) := by
    have h0 : Solvable π M (Sum.elim a (f 0)) := ⟨z, hz.1⟩
    have hae' : Solvable π M (Sum.elim a e) := ((definable_solvable π).iff_of_sameType hae).2 h0
    have hdef : 𝒮.T.UniformlyDefinable fun M (y : β ⊕ β → M) => ∃ x : α → M,
        Solvable π M (Sum.elim y x ∘ Sum.elim Sum.inr (Sum.inl ∘ Sum.inl)) ∧
          Solvable π M (Sum.elim y x ∘ Sum.elim Sum.inr (Sum.inl ∘ Sum.inr)) :=
      (((definable_solvable π).relabel _).and ((definable_solvable π).relabel _)).exists_tuple
    intro l
    obtain ⟨x, hx, hx'⟩ := (hdef.iff_of_sameType (hfe l)).2 ⟨a, by
      convert And.intro h0 hae' using 2
      · ext (i | i) <;> rfl
      · ext (i | i) <;> rfl⟩
    convert hx.add_add hx' hae' using 1
    ext (i | i)
    · simp [ZModModule.add_self]
    · simp [add_assoc, ZModModule.add_self]
  obtain ⟨s, x, hs, hx⟩ := exists_common_solution hD hO π f h₁ a h₂ n
  refine ⟨s, hs, x, fun l hl => ?_⟩
  obtain ⟨z', hz'⟩ := hx l hl
  exact hπ M hM _ z' hz'

variable (𝒮)

/-- **The model companion is simple.** -/
theorem isSimple_companion : 𝒮.companion.IsSimple := by
  intro m n φ hφ
  obtain ⟨N, _, _, hN, K, a, e, f, ha, hK, hae, hfe, -⟩ := hφ.exists_row
  have : N ⊨ 𝒮.T := hN.mono 𝒮.T_subset_companion
  obtain ⟨s, hs, x, hx⟩ := exists_forall_realize (M := .of 𝒮.T N) hN φ ha hae hfe K
  exact hK s hs ⟨x, hx⟩

end Presentation

end P0079
