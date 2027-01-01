module

public import Formalized.Common.PeanoMathlib.Automorphism
public import Formalized.Common.PeanoMathlib.Existence
public import Formalized.P0032
public import Mathlib.Algebra.Order.Monoid.Canonical.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Ring.Aut
public import Mathlib.Computability.RE
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.ModelTheory.Definability
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Topology.Order

/-!
# The small index property for recursively saturated models of Peano arithmetic

The statements are explained in `P0032/Challenge.lean`. The proof is in the files of
`Formalized/P0032`, and it begins with a description in `Formalized/P0032.lean`. There the theorem
is about the notions of the library Foundation. The files in `Formalized/Common/PeanoMathlib` show
that they agree with the notions of `P0032/Challenge.lean`, and they contain the definitions of the
language, of the models and of recursive saturation.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

-- The library Foundation has a definition of `∈` of its own, which agrees with that of Mathlib. The
-- statements use the one of Mathlib.
attribute [-instance] AdjunctiveSet.toMembership

namespace P0032

open Cardinal Topology

/-- The **topology of pointwise convergence** on the automorphism group of `M`: the coarsest
topology such that for every `x` in `M` the map `g ↦ g x` from the group to `M` is continuous, where
`M` has the discrete topology `⊥`. In other words, a set `U` of automorphisms is open if and only if
for every `g` in `U` there is a finite subset `A` of `M` such that `U` contains all automorphisms
that agree with `g` on `A`. In particular, a subgroup is open if and only if it contains all
automorphisms that fix every element of some finite set. -/
@[instance_reducible]
def pointwiseConvergence (M : Type) [PA.Model M] : TopologicalSpace (RingAut M) :=
  ⨅ x : M, TopologicalSpace.induced (fun g : RingAut M => g x) ⊥

/-- **The small index property.** Let `M` be a countable recursively saturated model of Peano
arithmetic, and let `H` be a subgroup of the automorphism group of `M` whose index is less than the
continuum. Then there is a finite subset `A` of `M` such that `H` contains all automorphisms of `M`
that fix every element of `A`. -/
theorem exists_finset_forall_mem {M : Type} [PA.Model M] [Countable M]
    (hM : PA.IsRecursivelySaturated M) (H : Subgroup (RingAut M)) (hH : #(RingAut M ⧸ H) < 𝔠) :
    ∃ A : Finset M, ∀ g : RingAut M, (∀ a ∈ A, g a = a) → g ∈ H := by
  have := PA.models_peano M
  exact main ((PA.isRecursivelySaturated_iff M).mp hM) H hH

/-- **The small index property**, in the language of topology. Let `M` be a countable recursively
saturated model of Peano arithmetic. Then every subgroup of the automorphism group of `M` whose
index is less than the continuum is open in the topology of pointwise convergence. -/
theorem smallIndexProperty {M : Type} [PA.Model M] [Countable M]
    (hM : PA.IsRecursivelySaturated M) (H : Subgroup (RingAut M)) (hH : #(RingAut M ⧸ H) < 𝔠) :
    IsOpen[pointwiseConvergence M] (H : Set (RingAut M)) := by
  obtain ⟨A, hA⟩ := exists_finset_forall_mem hM H hH
  let := pointwiseConvergence M
  -- the automorphisms that take `x` to `y` form an open set
  have h (x y : M) : IsOpen {g : RingAut M | g x = y} := by
    let : TopologicalSpace M := ⊥
    have : DiscreteTopology M := ⟨rfl⟩
    have h₁ : Continuous fun g : RingAut M => g x := continuous_iff_le_induced.mpr (iInf_le _ x)
    exact (isOpen_discrete {y}).preimage h₁
  -- `H` is the union of the sets of all `g` that agree with some element of `H` on `A`
  have e : (H : Set (RingAut M)) = ⋃ f ∈ H, ⋂ a ∈ A, {g : RingAut M | g a = f a} := by
    ext g
    simp only [SetLike.mem_coe, Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq, exists_prop]
    refine ⟨fun hg => ⟨g, hg, fun _ _ => rfl⟩, fun ⟨f, hf, hfg⟩ => ?_⟩
    have h₁ : f⁻¹ * g ∈ H := hA _ fun a ha => by
      rw [RingAut.mul_apply, hfg a ha]
      exact f.symm_apply_apply a
    simpa using H.mul_mem hf h₁
  rw [e]
  exact isOpen_biUnion fun f _ => isOpen_biInter_finset fun a _ => h a (f a)

/-- **The hypotheses can be satisfied.** For every model `K` of Peano arithmetic there is a
countable recursively saturated model `M` that satisfies the same sentences. Moreover, for every
finite subset `A` of `M` some automorphism of `M` that is not the identity fixes every element of
`A`. So the trivial subgroup is not open. -/
theorem exists_countable_model (K : Type) [PA.Model K] :
    ∃ (M : Type) (_ : PA.Model M), Countable M ∧ PA.IsRecursivelySaturated M ∧ (K ≅[PA.lang] M) ∧
      ∀ A : Finset M, ∃ g : RingAut M, (∀ a ∈ A, g a = a) ∧ g ≠ 1 := by
  obtain ⟨M, m, hc, hM, h⟩ := PA.exists_countable_isRecursivelySaturated K
  exact ⟨M, m, hc, hM, h, PA.exists_ringAut_ne_one M hM⟩

end P0032
