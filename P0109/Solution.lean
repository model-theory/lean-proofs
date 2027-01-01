module

public import Formalized.P0109.General.Answer

/-!
# Finite central extensions of o-minimal groups are definable

The theorems of `P0109.Challenge` with their proofs. The definition of o-minimal structures comes
from PaperLib. The definitions of definable groups and definable maps are repeated here. The proofs
come from `Formalized.P0109.General.Answer`, where these two notions are written out. The comparison
of the two files checks that the definitions here and in PaperLib and those in `P0109.Challenge` are
the same.
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language

universe u v w u₁ u₂

namespace P0109

section Definitions

variable (L : Language.{u, v}) {M : Type w} [L.Structure M] {m n : ℕ}

/-- The group `G`, whose elements form a subset of `M ^ n`, is definable: this subset and the graph
of the multiplication are definable with parameters. -/
def DefinableGroup (G : Set (Fin n → M)) [Group G] : Prop :=
  (univ : Set M).Definable L G ∧
    (univ : Set M).Definable L {z : (Fin n ⊕ Fin n) ⊕ Fin n → M |
      ∃ x y : G, z = Sum.elim (Sum.elim x y) (x * y : G)}

/-- The map `f` from the set `X ⊆ M ^ m` to the set `Y ⊆ M ^ n` is definable: its graph is definable
with parameters. -/
def DefinableMap {X : Set (Fin m → M)} {Y : Set (Fin n → M)} (f : X → Y) : Prop :=
  (univ : Set M).Definable L {z : Fin m ⊕ Fin n → M | ∃ x : X, z = Sum.elim x (f x)}

end Definitions

variable {L : Language.{u, v}} {M : Type w} [LinearOrder M] [DenselyOrdered M] [NoMinOrder M]
  [NoMaxOrder M] [Nonempty M] [L.IsOrdered] [L.Structure M] [L.OrderedStructure M] [L.IsOMinimal M]

theorem exists_equiv_definable_extension {n : ℕ} (G : Set (Fin n → M)) [Group G]
    (hG : DefinableGroup L G) {Γ : Type u₁} {E : Type u₂} [CommGroup Γ] [Finite Γ] [Group E]
    (S : GroupExtension Γ E G) (hS : S.inl.range ≤ Subgroup.center E) :
    ∃ (m : ℕ) (X : Set (Fin m → M)) (_ : Group X) (S' : GroupExtension Γ X G),
      DefinableGroup L X ∧ DefinableMap L S'.rightHom ∧ Nonempty (S.Equiv S') := by
  obtain ⟨m, X, hX, S', hS', h₁, h₂, h₃⟩ :=
    hasDefinableModel_iff.1 (General.question hG.1 hG.2 S hS)
  exact ⟨m, X, hX, S', ⟨h₁, h₂⟩, h₃, hS'⟩

theorem exists_definable_group_of_finite_kernel {n : ℕ} (G : Set (Fin n → M)) [Group G]
    (hG : DefinableGroup L G) {E : Type u₂} [Group E] (π : E →* G) (hπ : Function.Surjective π)
    (hker : Finite π.ker) :
    ∃ (m : ℕ) (X : Set (Fin m → M)) (_ : Group X) (φ : E ≃* X) (ρ : X →* G),
      DefinableGroup L X ∧ DefinableMap L ρ ∧ ∀ e, ρ (φ e) = π e := by
  obtain ⟨m, X, hX, φ, ρ, h₁, h₂, h₃, h₄⟩ :=
    General.question_of_finite_kernel hG.1 hG.2 π hπ hker
  exact ⟨m, X, hX, φ, ρ, ⟨h₁, h₂⟩, h₃, h₄⟩

end P0109
