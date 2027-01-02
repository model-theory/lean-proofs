module

public import Formalized.Vendor.ABC.Lib.Field.Transcendence.AlgebraicIndependent
public import Formalized.Vendor.ABC.Lib.Elimination.Size
public import Formalized.Vendor.ABC.Lib.Growth.Ackermann

@[expose] public section

/-!
# Independent parameters over the prime field

Only the given finite set of moduli needs a transcendence basis over ℚ.
This avoids requiring the whole ground field to be finitely generated over ℚ.
-/

open Filter Set Size

namespace P0096.AbcBridge

variable {K : Type} [Field K] [CharZero K]

theorem exists_prime_parameters (σ : GrowthScale) (s : ℕ) {S : Set K} (hS : S.Finite) :
    ∃ (u p : ℕ) (τ : Fin p → K), s ≤ u ∧ AlgebraicIndependent ℚ τ ∧
      range τ ⊆ S ∧ S ⊆ smallPolyRoots (σ u) (range τ) := by
  classical
  have : Finite S := hS.to_subtype
  obtain ⟨T,hT,halg⟩ := exists_algebraicIndependent_restrict ℚ ((↑) : S → K)
  let e := (Finite.equivFin T).symm
  let τ := (fun i : T => (i.1 : K)) ∘ e
  have alg (a : S) : IsAlgebraic (IntermediateField.adjoin ℚ (range τ)) (a : K) := by
    rw [show range τ = range (fun i : T => (i.1 : K)) from e.surjective.range_comp _,
      IntermediateField.isAlgebraic_adjoin_iff]
    exact halg a
  have hU : ∀ᶠ u in atTop, ∀ a : S, (a : K) ∈ smallPolyRoots (σ u) (range τ) :=
    eventually_all.mpr fun a => σ.strictMono.tendsto_atTop.eventually
      (eventually_mem_smallPolyRoots (alg a))
  obtain ⟨u,hs,hu⟩ := ((eventually_ge_atTop s).and hU).exists
  exact ⟨u,_,τ,hs,hT.comp e e.injective,range_subset_iff.mpr (fun j => (e j).1.2),
    fun a ha => hu ⟨a,ha⟩⟩

end P0096.AbcBridge
