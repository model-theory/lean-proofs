module

public import Formalized.P0103

/-!
# Uniform local character over finite sets in NTP₂ theories

The theorems of `P0103.Challenge` with their proofs. The definitions come from
`PaperLib.ModelTheory.Classification.Basic` (indiscernible sequences), `Formalized.Common.Forking`
(the tree property of the second kind), `Formalized.Common.NSOP1.Entries`, `Formalized.P0103.Defs`
and `Formalized.P0103.Counting`, and the proofs from `Formalized.P0103`. The comparison of the two
files checks that the definitions there and those in `P0103.Challenge` are the same.

`Formalized.P0103` also loads `Formalized.P0103.OneModel`, which shows that two variants of the
definitions of ULCFS and strong ULCFS give the same notions for complete theories: one model of the
theory in place of all models, and sets of elements in place of sets of tuples.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

universe u v

namespace P0103

variable {L : Language.{u, v}} {T : L.Theory}

theorem tfae_ntp2_resilient_ulcfs (hT : T.IsComplete) :
    List.TFAE [T.IsNTP2, T.IsResilient, T.HasStrongULCFS, T.HasULCFS,
      ∀ (m : ℕ) (φ : L.Formula (Fin 1 ⊕ Fin m)), T.HasULCFSFor φ 2] :=
  tfae_isNTP2 hT

theorem ntp2_iff_polynomial_bounds (hT : T.IsComplete) :
    T.IsNTP2 ↔ ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), T.HasPolynomialBound φ :=
  isNTP2_iff_hasPolynomialBound hT

theorem exists_resilient_formula_not_ulcfs :
    ∃ (L : Language.{0, 0}) (T : L.Theory) (φ : L.Formula (Fin 1 ⊕ Fin 1)), T.IsComplete ∧
      ¬ T.HasULCFSFor φ 2 ∧ T.IsResilientFor φ ∧ ∀ t : ℕ,
        T.IsResilientFor (φ.conjCopies (Fin t)) ∧ T.HasPolynomialBound (φ.conjCopies (Fin t)) :=
  exists_isResilientFor_not_hasULCFSFor

theorem not_forall_ntp2_formula_ulcfs :
    ¬ ∀ (L : Language.{0, 0}) (T : L.Theory) (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)),
      T.IsComplete → ¬ T.HasTreePropertyTwo φ → ∀ k, T.HasULCFSFor φ k :=
  not_conjecture_ntp2

theorem not_forall_resilient_formula_strong_ulcfs :
    ¬ ∀ (L : Language.{0, 0}) (T : L.Theory) (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)),
      T.IsComplete → T.IsResilientFor φ → ∀ k, T.HasStrongULCFSFor φ k :=
  not_conjecture_resilient

end P0103
