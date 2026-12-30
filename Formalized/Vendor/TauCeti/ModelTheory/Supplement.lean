/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE of this directory (Formalized/Vendor/TauCeti).
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Complexity
public import TauCeti.ModelTheory.Equivalence
public import TauCeti.ModelTheory.Semantics
public import TauCeti.ModelTheory.Substructures

/-!
# Lemmas of TauCeti that are newer than the version used here

Copied from TauCeti (<https://github.com/TauCetiProject/TauCeti>, Apache-2.0), commit `97a439ed`,
files `TauCeti/ModelTheory/{Complexity,Equivalence,Semantics,Substructures}.lean`. This project uses
the version `v4.37.0` of TauCeti, which does not have these lemmas yet. Nothing else was changed. The
file can be deleted when the project moves to a newer version.
-/

public section

namespace FirstOrder.Language.BoundedFormula

variable {L : Language} {α : Type*} {n : ℕ} {φ : L.BoundedFormula α n}

/-- Restricting an atomic formula to its free variables gives an atomic formula. -/
theorem IsAtomic.restrictFreeVar [DecidableEq α] {β : Type*} (h : φ.IsAtomic)
    (f : φ.freeVarFinset → β) : (φ.restrictFreeVar f).IsAtomic := by
  cases h with
  | equal => exact IsAtomic.equal _ _
  | rel => exact IsAtomic.rel _ _

/-- Restricting a quantifier-free formula to its free variables gives a quantifier-free
formula. -/
theorem IsQF.restrictFreeVar [DecidableEq α] {β : Type*} (h : φ.IsQF)
    (f : φ.freeVarFinset → β) : (φ.restrictFreeVar f).IsQF := by
  induction h with
  | falsum => exact IsQF.falsum
  | of_isAtomic h => exact (h.restrictFreeVar f).isQF
  | imp _ _ ih₁ ih₂ => exact (ih₁ _).imp (ih₂ _)

/-- Existentially quantifying all bound variables of an existential formula gives an existential
formula. -/
theorem IsExistential.exs (h : φ.IsExistential) : φ.exs.IsExistential := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih h.ex

/-- Existentially quantifying a finite family of free variables of a quantifier-free formula
(`FirstOrder.Language.Formula.iExs`) gives an existential formula. -/
theorem IsQF.isExistential_iExs {β : Type*} [Finite β] {θ : L.Formula (α ⊕ β)} (h : θ.IsQF) :
    (θ.iExs β).IsExistential :=
  (h.relabel _).isExistential.exs

/-- Universally quantifying a finite family of free variables of a quantifier-free formula
(`FirstOrder.Language.Formula.iAlls`) gives a universal formula. -/
theorem IsQF.isUniversal_iAlls {β : Type*} [Finite β] {θ : L.Formula (α ⊕ β)} (h : θ.IsQF) :
    (θ.iAlls β).IsUniversal :=
  (h.relabel _).isUniversal.alls

section Embedding

variable {M N F : Type*} [L.Structure M] [L.Structure N]
variable [FunLike F M N] [EmbeddingLike F M N] [L.StrongHomClass F M N]

/-- Quantifier-free formulas are preserved and reflected by embeddings: such a formula holds in `N`
at the image of a tuple exactly when it holds in `M` at that tuple. -/
theorem IsQF.realize_formula_embedding {φ : L.Formula α} (hφ : φ.IsQF) (f : F) {v : α → M} :
    φ.Realize (f ∘ v) ↔ φ.Realize v := by
  rw [Formula.Realize, Formula.Realize, ← hφ.realize_embedding f (xs := default),
    Subsingleton.elim (f ∘ default) default]

/-- Universal formulas pass to substructures: a universal formula that holds in `N` at the image of
a tuple holds in `M` at that tuple. -/
theorem IsUniversal.realize_formula_of_embedding {φ : L.Formula α} (hφ : φ.IsUniversal) (f : F)
    {v : α → M} (h : φ.Realize (f ∘ v)) : φ.Realize v :=
  hφ.realize_embedding f (xs := default) <| by
    rwa [Subsingleton.elim (f ∘ default) default]

/-- Existential formulas pass to superstructures: an existential formula that holds in `M` at a
tuple holds in `N` at the image of that tuple. -/
theorem IsExistential.realize_formula_of_embedding {φ : L.Formula α} (hφ : φ.IsExistential)
    (f : F) {v : α → M} (h : φ.Realize v) : φ.Realize (f ∘ v) := by
  have := hφ.realize_embedding f (xs := default) h
  rwa [Subsingleton.elim (f ∘ default) default] at this

end Embedding

end FirstOrder.Language.BoundedFormula

namespace FirstOrder.Language

open Structure

variable {L : Language} {M N : Type*} [L.Structure M] [L.Structure N]

/-- A map `z : M → N` satisfying at least the quantifier-free formulas that the identity satisfies
in `M` is an embedding. -/
theorem exists_embedding_eq_of_isQF_realize {z : M → N}
    (h : ∀ ψ : L.Formula M, ψ.IsQF → ψ.Realize id → ψ.Realize z) :
    ∃ g : M ↪[L] N, ⇑g = z := by
  obtain ⟨g, hg⟩ := Substructure.exists_embedding_closure_range_of_isAtomic_realize_iff
    (v := (id : M → M)) (w := z) fun ψ hψ => ⟨h ψ hψ.isQF, fun hz => by_contra fun hid =>
      Formula.realize_not.1 (h ψ.not hψ.isQF.not (Formula.realize_not.2 hid)) hz⟩
  have htop : ⊤ ≤ Substructure.closure L (Set.range (id : M → M)) := by
    rw [Set.range_id, Substructure.closure_univ]
  exact ⟨g.comp ((Substructure.inclusion htop).comp Substructure.topEquiv.symm.toEmbedding),
    funext hg⟩

/-- If every formula true at `a : α → M` is true at `b : α → N`, then every finite set of formulas
in the further variables `γ` that is realized together over `a` is realized together over `b`. -/
theorem Formula.exists_forall_realize_of_forall_realize_imp {L : Language} {α γ M N : Type*}
    [L.Structure M] [L.Structure N] [Finite γ] {a : α → M} {b : α → N}
    (hab : ∀ φ : L.Formula α, φ.Realize a → φ.Realize b) (s : Finset (L.Formula (α ⊕ γ)))
    (hs : ∃ x : γ → M, ∀ φ ∈ s, φ.Realize (Sum.elim a x)) :
    ∃ y : γ → N, ∀ φ ∈ s, φ.Realize (Sum.elim b y) := by
  -- Apply `hab` to the existential closure of the conjunction of `s`.
  simpa using hab ((Formula.iInf fun φ : s => (φ : L.Formula (α ⊕ γ))).iExs γ) (by simpa using hs)

namespace Theory

variable {α : Type*} {T : L.Theory}

/-- A formula equivalent over `T` to an existential formula passes up along embeddings between
nonempty models of `T`. -/
theorem Iff.realize_comp_of_isExistential {α : Type*} {φ ψ : L.Formula α}
    (h : φ ⇔[T] ψ) (hψ : ψ.IsExistential) [M ⊨ T] [N ⊨ T] [Nonempty M] (f : M ↪[L] N)
    {x : α → M} (hx : φ.Realize x) : φ.Realize (f ∘ x) :=
  haveI : Nonempty N := .map f ‹_›
  (h.realize_iff (M := N)).2 (hψ.realize_formula_of_embedding f ((h.realize_iff (M := M)).1 hx))

/-- A formula equivalent over `T` to a universal formula passes down along embeddings between
nonempty models of `T`. -/
theorem Iff.realize_of_realize_comp_of_isUniversal {α : Type*} {φ ψ : L.Formula α}
    (h : φ ⇔[T] ψ) (hψ : ψ.IsUniversal) [M ⊨ T] [N ⊨ T] [Nonempty M] (f : M ↪[L] N)
    {x : α → M} (hx : φ.Realize (f ∘ x)) : φ.Realize x :=
  haveI : Nonempty N := .map f ‹_›
  (h.realize_iff (M := M)).2 (hψ.realize_formula_of_embedding f ((h.realize_iff (M := N)).1 hx))

/-- If the negation of `φ` is equivalent over `T` to a formula in existential normal form
`θ.iExs γ`, then `φ` is equivalent over `T` to the universal normal form `θ.not.iAlls γ`. -/
theorem iff_iAlls_not_of_not_iff_iExs {γ : Type*} [Finite γ] {φ : L.Formula α}
    {θ : L.Formula (α ⊕ γ)} (h : φ.not ⇔[T] θ.iExs γ) : φ ⇔[T] θ.not.iAlls γ :=
  models_formula_iff.2 fun N y => Formula.realize_iff.2 <| by
    have := h.realize_iff (M := N) (v := y)
    rw [Formula.realize_not, Formula.realize_iExs] at this
    simp only [Formula.realize_iAlls, Formula.realize_not]
    rw [← not_exists, ← this, not_not]

end Theory

namespace Embedding

/-- **Embeddings with the same range differ by an automorphism.** If two embeddings `f` and `g`
have the same range, then `f = g ∘ α` for an automorphism `α` of the domain. -/
theorem exists_equiv_comp_eq_of_range_eq {f g : M ↪[L] N} (h : Set.range f = Set.range g) :
    ∃ α : M ≃[L] M, g.comp α.toEmbedding = f := by
  have hf : ∀ x, f x ∈ g.toHom.range := fun x => by
    rw [← SetLike.mem_coe, Hom.range_coe, coe_toHom, ← h]
    exact Set.mem_range_self x
  -- `φ x` is the point that `g` sends to `f x`.
  let φ : M ↪[L] M := g.equivRange.symm.toEmbedding.comp (codRestrict g.toHom.range f hf)
  have hφ : ∀ x, g (φ x) = f x := fun x => by
    rw [← equivRange_apply]
    simp only [φ, comp_apply, Equiv.coe_toEmbedding, Equiv.apply_symm_apply, codRestrict_apply]
  have hsurj : Function.Surjective φ := fun y => by
    obtain ⟨x, hx⟩ : g y ∈ Set.range f := h ▸ Set.mem_range_self y
    exact ⟨x, g.injective ((hφ x).trans hx)⟩
  exact ⟨⟨φ.toEmbedding.equivOfSurjective hsurj, φ.map_fun', φ.map_rel'⟩, ext hφ⟩

/-- **Embeddings of a rigid structure are determined by their ranges.** -/
theorem eq_of_range_eq [Subsingleton (M ≃[L] M)] {f g : M ↪[L] N}
    (h : Set.range f = Set.range g) : f = g := by
  obtain ⟨α, rfl⟩ := exists_equiv_comp_eq_of_range_eq h
  rw [Subsingleton.elim α (Equiv.refl L M), Equiv.refl_toEmbedding, comp_refl]

end Embedding

end FirstOrder.Language
