module

public import Formalized.P0017

/-!
# Quasi-isometry of finitely generated groups is a universal `K_σ` equivalence relation

The theorems of `P0017.Challenge` with their proofs. The definitions of word metrics,
quasi-isometry and bi-Lipschitz equivalence come from `Formalized.P0017.Defs`, those of the space of
marked groups from `Formalized.P0017.Space`, and the proofs from `Formalized.P0017`. The comparison
of the two files checks that the definitions there and those in `P0017.Challenge` are the same.
-/

@[expose] public section

open Set

universe u

namespace P0017

theorem markedGroup_polishSpace : PolishSpace MarkedGroup :=
  MarkedGroup.polishSpace

theorem quasiIsometric_equivalence :
    Equivalence fun G H : MarkedGroup => QuasiIsometric G.ker H.ker :=
  quasiIsometry.iseqv

theorem quasiIsometric_isSigmaCompact :
    IsSigmaCompact {p : MarkedGroup × MarkedGroup | QuasiIsometric p.1.ker p.2.ker} :=
  isSigmaCompact_quasiIsometric

theorem quasiIsometric_universal {X : Type u} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (E : X → X → Prop) (hE : Equivalence E)
    (hK : IsSigmaCompact {p : X × X | E p.1 p.2}) :
    ∃ f : X → MarkedGroup, Measurable f ∧
      ∀ x y, E x y ↔ QuasiIsometric (f x).ker (f y).ker := by
  obtain ⟨f, hf, h, _⟩ := answer ⟨E, hE⟩ hK
  exact ⟨f, hf, h⟩

theorem boundedDifference_reduction :
    ∃ F : ((i : ℕ) → Fin (i + 1)) → MarkedGroup, Continuous F ∧
      (∀ x, F x ∈ MarkedGroup.withGenerators 5) ∧
      (∀ x y, (∃ D : ℕ, ∀ i, |((x i : ℕ) : ℤ) - (y i : ℕ)| ≤ D) ↔
        QuasiIsometric (F x).ker (F y).ker) ∧
      ∀ x y, (∃ D : ℕ, ∀ i, |((x i : ℕ) : ℤ) - (y i : ℕ)| ≤ D) →
        BiLipschitzEquivalent (F x).ker (F y).ker :=
  exists_continuous_reduction

end P0017
