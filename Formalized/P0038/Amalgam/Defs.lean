module

public import Mathlib.Basic.Countable.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.PushoutI

/-!
# Amalgamated products of two groups

Let `φ₁ : U → G₁` and `φ₂ : U → G₂` be injective homomorphisms of groups. The amalgamated product
`K` of `G₁` and `G₂` over `U` is used here only through the following properties: the homomorphisms
`ψ₁ : G₁ → K` and `ψ₂ : G₂ → K` are injective, they agree on `U`, their images generate `K`, and two
homomorphisms from `G₁` and `G₂` to a monoid that agree on `U` have a common extension to `K`.

* `P0038.IsAmalgam`: these properties.
* `P0038.TwoGroups`: two groups as a family with two members.
* `P0038.exists_isAmalgam`: the amalgamated product exists.
* `P0038.IsAmalgam.countable`: the amalgamated product of countable groups is countable.
-/

@[expose] public section

namespace P0038

variable {U G₁ G₂ K : Type} [Group U] [Group G₁] [Group G₂] [Group K]

/-- The group `K` with the homomorphisms `ψ₁` and `ψ₂` is an **amalgamated product** of `G₁` and
`G₂` over `U`. -/
structure IsAmalgam (φ₁ : U →* G₁) (φ₂ : U →* G₂) (ψ₁ : G₁ →* K) (ψ₂ : G₂ →* K) : Prop where
  injective₁ : Function.Injective ψ₁
  injective₂ : Function.Injective ψ₂
  comm : ψ₁.comp φ₁ = ψ₂.comp φ₂
  closure_eq : Subgroup.closure (Set.range ψ₁ ∪ Set.range ψ₂) = ⊤
  exists_lift : ∀ {M : Type} [Monoid M] (f₁ : G₁ →* M) (f₂ : G₂ →* M),
    f₁.comp φ₁ = f₂.comp φ₂ → ∃ f : K →* M, f.comp ψ₁ = f₁ ∧ f.comp ψ₂ = f₂

/-- Two groups as a family with the index set `Bool`. -/
abbrev TwoGroups (G₁ G₂ : Type) (b : Bool) : Type := bif b then G₁ else G₂

namespace TwoGroups

instance : ∀ b, Group (TwoGroups G₁ G₂ b)
  | true => inferInstanceAs (Group G₁)
  | false => inferInstanceAs (Group G₂)

/-- Homomorphisms to the two groups. -/
def inMap (φ₁ : U →* G₁) (φ₂ : U →* G₂) : ∀ b, U →* TwoGroups G₁ G₂ b
  | true => φ₁
  | false => φ₂

/-- Homomorphisms from the two groups. -/
def outMap {M : Type} [Monoid M] (f₁ : G₁ →* M) (f₂ : G₂ →* M) : ∀ b, TwoGroups G₁ G₂ b →* M
  | true => f₁
  | false => f₂

end TwoGroups

open Monoid.PushoutI TwoGroups in
/-- The amalgamated product exists. -/
theorem exists_isAmalgam {φ₁ : U →* G₁} {φ₂ : U →* G₂} (h₁ : Function.Injective φ₁)
    (h₂ : Function.Injective φ₂) :
    ∃ (K : Type) (_ : Group K) (ψ₁ : G₁ →* K) (ψ₂ : G₂ →* K), IsAmalgam φ₁ φ₂ ψ₁ ψ₂ := by
  have hφ : ∀ b, Function.Injective (inMap φ₁ φ₂ b)
    | true => h₁
    | false => h₂
  have hcomm : (of (φ := inMap φ₁ φ₂) true).comp φ₁ = (of (φ := inMap φ₁ φ₂) false).comp φ₂ :=
    (of_comp_eq_base (φ := inMap φ₁ φ₂) true).trans (of_comp_eq_base (φ := inMap φ₁ φ₂) false).symm
  refine ⟨Monoid.PushoutI (inMap φ₁ φ₂), inferInstance, of (φ := inMap φ₁ φ₂) true,
    of (φ := inMap φ₁ φ₂) false, of_injective hφ true, of_injective hφ false, hcomm, ?_, ?_⟩
  · refine top_le_iff.1 fun x _ => ?_
    induction x using Monoid.PushoutI.induction_on with
    | of i g =>
      cases i
      · exact Subgroup.subset_closure (Or.inr ⟨g, rfl⟩)
      · exact Subgroup.subset_closure (Or.inl ⟨g, rfl⟩)
    | base h =>
      rw [← of_apply_eq_base (inMap φ₁ φ₂) true]
      exact Subgroup.subset_closure (Or.inl ⟨φ₁ h, rfl⟩)
    | mul x y hx hy => exact mul_mem (hx trivial) (hy trivial)
  · intro M _ f₁ f₂ hf
    have hf' : ∀ b, (outMap f₁ f₂ b).comp (inMap φ₁ φ₂ b) = f₁.comp φ₁
      | true => rfl
      | false => hf.symm
    exact ⟨lift (outMap f₁ f₂) (f₁.comp φ₁) hf',
      MonoidHom.ext fun x => lift_of _ _ hf' (i := true) x,
      MonoidHom.ext fun x => lift_of _ _ hf' (i := false) x⟩

namespace IsAmalgam

variable {φ₁ : U →* G₁} {φ₂ : U →* G₂} {ψ₁ : G₁ →* K} {ψ₂ : G₂ →* K}

/-- The roles of the two factors can be exchanged. -/
theorem symm (h : IsAmalgam φ₁ φ₂ ψ₁ ψ₂) : IsAmalgam φ₂ φ₁ ψ₂ ψ₁ where
  injective₁ := h.injective₂
  injective₂ := h.injective₁
  comm := h.comm.symm
  closure_eq := (congrArg Subgroup.closure (Set.union_comm _ _)).trans h.closure_eq
  exists_lift f₁ f₂ hf :=
    have ⟨f, hf₁, hf₂⟩ := h.exists_lift f₂ f₁ hf.symm
    ⟨f, hf₂, hf₁⟩

/-- A subgroup that contains the images of both factors is the whole group. -/
theorem eq_top (h : IsAmalgam φ₁ φ₂ ψ₁ ψ₂) {S : Subgroup K} (h₁ : ∀ x, ψ₁ x ∈ S)
    (h₂ : ∀ x, ψ₂ x ∈ S) : S = ⊤ :=
  top_le_iff.1 (h.closure_eq ▸ (Subgroup.closure_le S).2
    (Set.union_subset (Set.range_subset_iff.2 h₁) (Set.range_subset_iff.2 h₂)))

/-- The amalgamated product of countable groups is countable. -/
theorem countable (h : IsAmalgam φ₁ φ₂ ψ₁ ψ₂) [Countable G₁] [Countable G₂] : Countable K := by
  have : Countable (FreeGroup (G₁ ⊕ G₂)) := inferInstanceAs (Countable (Quot _))
  have hs : (FreeGroup.lift (Sum.elim ψ₁ ψ₂)).range = ⊤ :=
    h.eq_top (fun x => ⟨FreeGroup.of (Sum.inl x), by simp⟩)
      fun x => ⟨FreeGroup.of (Sum.inr x), by simp⟩
  exact (MonoidHom.range_eq_top.1 hs).countable

end IsAmalgam

end P0038
