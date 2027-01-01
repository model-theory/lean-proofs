module

public import Formalized.P0120
import Formalized.P0120.AtomicTypes

/-!
# Simple homogeneous structures are supersimple of finite rank

The theorems of `P0120.Challenge` with their proofs. The definitions come from
`Formalized.Common.SameType`, `Formalized.Common.Forking` and `Formalized.Common.Supersimple`, and
the proofs from `Formalized.P0120`. The comparison of the two files checks that the definitions
there and those in `P0120.Challenge` are the same.
-/

@[expose] public section

open Cardinal FirstOrder FirstOrder.Language

universe u v

namespace P0120

theorem supersimple_of_finite_rank {L : Language.{u, v}} [L.IsRelational] [Finite L.Symbols]
    {T : L.Theory} (hT : T.IsComplete)
    (hqe : ∀ (n : ℕ) (φ : L.Formula (Fin n)), ∃ ψ : L.Formula (Fin n), ψ.IsQF ∧ φ ⇔[T] ψ)
    (hs : T.IsSimple) : T.IsSupersimple ∧ T.HasFiniteSURank :=
  answer hT (Theory.hasQuantifierElimination_of_forall_fin hqe) hs

theorem exists_bound_suRank {L : Language.{u, v}} [L.IsRelational] [Finite L.Symbols]
    {T : L.Theory} (hT : T.IsComplete)
    (hqe : ∀ (n : ℕ) (φ : L.Formula (Fin n)), ∃ ψ : L.Formula (Fin n), ψ.IsQF ∧ φ ⇔[T] ψ)
    (hs : T.IsSimple) :
    ∃ k : ℕ, ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T] (m : ℕ) (a : Fin m → M)
      (C : Set M), ¬ L.SURankGE (m * k + 1) a C :=
  exists_forall_not_suRankGE hT (Theory.hasQuantifierElimination_of_forall_fin hqe) hs

theorem supersimple_of_homogeneous {L : Language.{u, v}} [L.IsRelational] [Finite L.Symbols]
    {M : Type*} [L.Structure M] [Nonempty M] (hM : L.IsUltrahomogeneous M)
    (hs : (L.completeTheory M).IsSimple) :
    (L.completeTheory M).IsSupersimple ∧ (L.completeTheory M).HasFiniteSURank :=
  answer_of_isUltrahomogeneous hM hs

theorem exists_indiscernible_sequences {L : Language.{u, v}} (hL : L.card ≤ ℵ₀) {T : L.Theory}
    (hT : T.IsComplete) (hinf : ∃ (M : Type (max u v)) (_ : L.Structure M), Infinite M ∧ M ⊨ T)
    (hcat : Cardinal.Categorical.{u, v, max u v} ℵ₀ T) (hs : T.IsSimple)
    (h : ¬ (T.IsSupersimple ∧ T.HasFiniteSURank)) :
    ∃ (M : Type (max u v)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T) (b : M)
      (I : ℕ → ℕ → M),
      (∀ (i n : ℕ) (f g : Fin n → ℕ), StrictMono f → StrictMono g →
        L.SameType (I i ∘ f) (I i ∘ g)) ∧
      (∀ i, I i 0 = b) ∧
      ∀ i j, i ≠ j → ¬ L.SameType (I i) (I j) := by
  have hinf' : ∃ M : Theory.ModelType.{u, v, max u v} T, Infinite M := by
    obtain ⟨M, _, _, _⟩ := hinf
    exact ⟨.of T M, inferInstanceAs (Infinite M)⟩
  obtain ⟨M, h₁, h₂, h₃, b, I, hI, hb, hne⟩ :=
    exists_isIndiscernibleSeq_not_sameType hL hT hinf' hcat hs h
  refine ⟨M, h₁, h₂, h₃, b, I, fun i n f g hf hg => ?_, hb, hne⟩
  -- the sequence of elements as a sequence of tuples of length one
  exact (isIndiscernibleSeq_empty_iff.1 (hI i) n f g hf hg).comp fun j : Fin n => (j, (0 : Fin 1))

end P0120
