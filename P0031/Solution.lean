module

public import Formalized.Common.PeanoMathlib.Automorphism
public import Formalized.Common.PeanoMathlib.Existence
public import Formalized.P0031
public import Mathlib.Algebra.Order.Monoid.Canonical.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Ring.Aut
public import Mathlib.Computability.RE
public import Mathlib.Data.Finset.Basic
public import Mathlib.ModelTheory.Definability

/-!
# Recursively saturated models of Peano arithmetic and their automorphism groups

The statements are explained in `P0031/Challenge.lean`. The proof is in the files of
`Formalized/P0031`, and it begins with a description in `Formalized/P0031.lean`. There the theorem
is about the notions of the library Foundation. The files in `Formalized/Common/PeanoMathlib` show
that they agree with the notions of `P0031/Challenge.lean`, and they contain the definitions of the
language, of the models and of recursive saturation.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

-- The library Foundation has a definition of `∈` of its own, which agrees with that of Mathlib. The
-- statements use the one of Mathlib.
attribute [-instance] AdjunctiveSet.toMembership

namespace P0031

/-- **The group determines the model.** Let `M` and `N` be countable recursively saturated models of
Peano arithmetic, and let `α` be an isomorphism from the abstract group `Aut(M)` to `Aut(N)`. Then
there is exactly one isomorphism `r` from `M` to `N` such that `α(g) = r ∘ g ∘ r⁻¹` for all
automorphisms `g` of `M`. -/
theorem existsUnique_conj {M N : Type} [PA.Model M] [PA.Model N] [Countable M] [Countable N]
    (hM : PA.IsRecursivelySaturated M) (hN : PA.IsRecursivelySaturated N)
    (α : RingAut M ≃* RingAut N) :
    ∃! r : M ≃+* N, ∀ (g : RingAut M) (x : N), α g x = r (g (r.symm x)) := by
  have := PA.models_peano M
  have := PA.models_peano N
  exact main ((PA.isRecursivelySaturated_iff M).mp hM) ((PA.isRecursivelySaturated_iff N).mp hN) α

/-- **The answer to Schmerl's question.** Let `M` and `N` be countable recursively saturated models
of Peano arithmetic. If their automorphism groups are isomorphic as abstract groups, then `M` and
`N` are isomorphic. -/
theorem nonempty_ringEquiv {M N : Type} [PA.Model M] [PA.Model N] [Countable M] [Countable N]
    (hM : PA.IsRecursivelySaturated M) (hN : PA.IsRecursivelySaturated N)
    (h : Nonempty (RingAut M ≃* RingAut N)) : Nonempty (M ≃+* N) := by
  obtain ⟨α⟩ := h
  obtain ⟨r, -⟩ := existsUnique_conj hM hN α
  exact ⟨r⟩

/-- **The hypotheses can be satisfied.** For every model `K` of Peano arithmetic there is a
countable recursively saturated model `M` that satisfies the same sentences. Moreover, for every
finite subset `A` of `M` some automorphism of `M` that is not the identity fixes every element of
`A`. So the group `Aut(M)` is infinite, and the first theorem is not trivial. -/
theorem exists_countable_model (K : Type) [PA.Model K] :
    ∃ (M : Type) (_ : PA.Model M), Countable M ∧ PA.IsRecursivelySaturated M ∧ (K ≅[PA.lang] M) ∧
      ∀ A : Finset M, ∃ g : RingAut M, (∀ a ∈ A, g a = a) ∧ g ≠ 1 := by
  obtain ⟨M, m, hc, hM, h⟩ := PA.exists_countable_isRecursivelySaturated K
  exact ⟨M, m, hc, hM, h, PA.exists_ringAut_ne_one M hM⟩

end P0031
