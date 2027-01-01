module

public import Formalized.P0034

/-!
# The fixed points of automorphisms of models of Peano arithmetic

The theorems of `P0034.Challenge` with their proofs. They are proved in `Formalized.P0034` and in
`Formalized.P0034.Existence`. The definitions come from `Formalized.Common.PeanoMathlib.Defs` and
from `Formalized.P0034.Defs`. The comparison of the two files checks that the definitions there and
those in `P0034.Challenge` are the same.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace P0034

/-- **The answer to the question of Schmerl**, a theorem of A. Enayat (Theorem 4.2.1). Let `M` be a
countable recursively saturated model of Peano arithmetic in which `ℕ` is a strong cut. For every
elementary submodel `M₀` of `M` there is an automorphism `f` of `M` such that the fixed-point set of
`f` is isomorphic to `M₀`. -/
theorem exists_fixedPoints_equiv {M : Type} [PA.Model M] [Countable M]
    (hM : PA.IsRecursivelySaturated M) (hN : PA.IsStrongCut (Set.range ((↑) : ℕ → M)))
    (M₀ : PA.lang.ElementarySubstructure M) :
    ∃ f : RingAut M, Nonempty (M₀ ≃[PA.lang] PA.fixedPoints f) :=
  answer hM hN M₀

/-- **The same with an elementary embedding.** Under the hypotheses of
`P0034.exists_fixedPoints_equiv` there are an automorphism `f` of `M` and an elementary embedding
`e` of `M₀` into `M` whose image is the set of all fixed points of `f`. -/
theorem exists_range_eq_fixedPoints {M : Type} [PA.Model M] [Countable M]
    (hM : PA.IsRecursivelySaturated M) (hN : PA.IsStrongCut (Set.range ((↑) : ℕ → M)))
    (M₀ : PA.lang.ElementarySubstructure M) :
    ∃ (f : RingAut M) (e : M₀ ↪ₑ[PA.lang] M), Set.range e = {x | f x = x} :=
  exists_elementaryEmbedding hM hN M₀

/-- **The converse.** The fixed points of every automorphism of a model of Peano arithmetic form an
elementary submodel. So the fixed-point sets of the automorphisms of a model `M` as in
`P0034.exists_fixedPoints_equiv` are, up to isomorphism, exactly the elementary submodels of `M`. -/
theorem fixedPoints_isElementary {M : Type} [PA.Model M] (f : RingAut M) :
    (PA.fixedPoints f).IsElementary :=
  isElementary_fixedPoints f

/-- **The hypotheses can be satisfied.** For every model `K` of Peano arithmetic there is a
countable recursively saturated model that satisfies the same sentences and in which `ℕ` is a strong
cut. -/
theorem exists_countable_isStrongCut (K : Type) [PA.Model K] :
    ∃ (M : Type) (_ : PA.Model M), Countable M ∧ PA.IsRecursivelySaturated M ∧
      PA.IsStrongCut (Set.range ((↑) : ℕ → M)) ∧ (K ≅[PA.lang] M) :=
  exists_countable_model K

end P0034
