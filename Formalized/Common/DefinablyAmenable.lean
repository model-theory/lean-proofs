module

public import Formalized.Common.DefinableGroup
public import TauCeti.GroupTheory.Amenable.Abelian
public import TauCeti.GroupTheory.Amenable.Content

/-!
# Amenable groups are definably amenable

If the group `Γ` is amenable as a discrete group, then it has an invariant finitely additive
probability measure on all its subsets, and so it is definably amenable in every structure in which
it is definable (`FirstOrder.Language.InterpGroup.definablyAmenable_of_amenable`). In particular,
all commutative definable groups are definably amenable
(`FirstOrder.Language.InterpGroup.definablyAmenable`). That commutative groups are amenable is taken
from TauCeti.
-/

@[expose] public section

universe u v w w'

open Set MeasureTheory

open scoped ENNReal Pointwise

namespace FirstOrder.Language.InterpGroup

variable {L : Language.{u, v}} {U : Type w} [L.Structure U]

/-- A definable group that is amenable as a discrete group is definably amenable. -/
theorem definablyAmenable_of_amenable {Γ : Type w'} [Group Γ] [TopologicalSpace Γ]
    [DiscreteTopology Γ] [TauCeti.Amenable Γ] (D : L.InterpGroup U Γ) : D.DefinablyAmenable := by
  obtain ⟨ν, hν₁, hν⟩ := TauCeti.Amenable.exists_invariantContent (G := Γ)
  have hadd {S S' : Set Γ} (h : Disjoint S S') : ν (S ∪ S') = ν S + ν S' :=
    addContent_union' (mem_univ _) (mem_univ _) (mem_univ _) h
  have hle (S : Set Γ) : ν S ≤ 1 := by
    rw [← hν₁, ← union_compl_self S, hadd disjoint_compl_right]
    exact le_self_add
  have htop (S : Set Γ) : ν S ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hle S)
  refine ⟨fun S => (ν S).toReal, by simp [hν₁], fun S _ => ENNReal.toReal_nonneg,
    fun S S' _ _ h => ?_, fun g S _ => ?_⟩
  · simp only [hadd h, ENNReal.toReal_add (htop S) (htop S')]
  · have : (g * ·) ⁻¹' S = g⁻¹ • S := preimage_smul g S
    simp only [this, hν]

/-- **Commutative definable groups are definably amenable.** -/
theorem definablyAmenable {Γ : Type w'} [CommGroup Γ] (D : L.InterpGroup U Γ) :
    D.DefinablyAmenable :=
  let : TopologicalSpace Γ := ⊥
  let : DiscreteTopology Γ := discreteTopology_bot Γ
  D.definablyAmenable_of_amenable

end FirstOrder.Language.InterpGroup
