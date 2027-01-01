module

public import Formalized.Common.FinitelyManyFormulas
public import Formalized.Common.UniformlyDefinable

/-!
# Finitely many uniformly definable properties suffice

* `FirstOrder.Language.Theory.UniformlyDefinable.exists_finset`: let `Pᵢ(M, x)` be properties of
  tuples from the models of the theory `T`, each of which is expressed by one formula, such that in
  every model every tuple has at least one of them. Then finitely many of these properties have the
  same property.

For formulas this is `FirstOrder.Language.Theory.exists_finset_forall_exists_realize` in
`Formalized.Common.FinitelyManyFormulas`.
-/

@[expose] public section

universe u v w w'

namespace FirstOrder.Language.Theory

variable {L : Language.{u, v}} {T : L.Theory} {α : Type w} {ι : Type*}

/-- **Compactness for uniformly definable properties.** If in every model of `T` every tuple has one
of the properties `P i`, and if each of these properties is expressed by one formula in all models,
then finitely many of the properties suffice for all models and all tuples. -/
theorem UniformlyDefinable.exists_finset
    {P : ι → ∀ M : ModelType.{u, v, max u v w} T, (α → M) → Prop}
    (hP : ∀ i, T.UniformlyDefinable (P i)) (h : ∀ M x, ∃ i, P i M x) :
    ∃ s : Finset ι, ∀ M x, ∃ i ∈ s, P i M x := by
  choose θ hθ using hP
  obtain ⟨s, hs⟩ := exists_finset_forall_exists_realize θ fun M x =>
    (h M x).imp fun i hi => (hθ i M x).2 hi
  exact ⟨s, fun M x => (hs M x).imp fun i hi => ⟨hi.1, (hθ i M x).1 hi.2⟩⟩

end FirstOrder.Language.Theory
