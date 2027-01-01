module

public import Formalized.Common.Supersimple
public import Formalized.Common.NSOP1.Basic
public import Formalized.P0120.AtomicTypes
public import Formalized.Common.Simple.Basic
import Formalized.Common.NSOP1.Transfer
import Formalized.Common.Simple.FiniteRank
import Formalized.P0120.Bases
import Formalized.P0120.RankBound

/-!
# Simple theories with few indiscernible sequences have finite SU-rank

Let `T` be a complete simple theory with finitely many types of `k`-tuples for every `k`, and
suppose that the indiscernible sequences of elements of a monster model of `T` have only finitely
many types. Then there is a number `k` such that the type of every `m`-tuple over every set has
SU-rank at most `m * k` (`FirstOrder.Language.exists_forall_not_suRankGE`). In particular, `T` is
supersimple.
-/

@[expose] public section

universe u v w

open Set

namespace FirstOrder.Language

variable {L : Language.{u, v}}

/-- Every finite tuple in a model of a complete theory has the same type as some tuple in a given
monster model of this theory. -/
theorem Theory.IsComplete.exists_sameType {T : L.Theory} (hT : T.IsComplete) {𝕄 : Type w}
    [L.Structure 𝕄] [Nonempty 𝕄] [𝕄 ⊨ T] {κ : Cardinal.{w}} [BigMonster L κ 𝕄]
    [RegularUncountable κ] {M : Type*} [L.Structure M] [Nonempty M] [M ⊨ T] {m : ℕ}
    (a : Fin m → M) : ∃ a' : Fin m → 𝕄, L.SameType a a' := by
  have h : L.SameType (fun i : Empty => (i.elim : M)) fun i => (i.elim : 𝕄) := fun φ => by
    have h₁ := (hT.realize_sentence_iff φ M).trans (hT.realize_sentence_iff φ 𝕄).symm
    simp only [Sentence.Realize] at h₁
    convert h₁ using 2
  obtain ⟨a', ha'⟩ := h.exists_sumElim_of_bigMonster a
  exact ⟨a', by simpa using ha'.comp Sum.inr⟩

/-- **A bound for the SU-rank in all models.** Let `T` be a complete theory with a monster model
`𝕄`, and suppose that `T` is simple, that there are only finitely many types of tuples of every
finite length, and that the indiscernible sequences of elements of `𝕄` have only finitely many
types. Then there is a number `k` such that in all models of `T` the type of an `m`-tuple over a
set has SU-rank at most `m * k`. -/
theorem exists_forall_not_suRankGE {T : L.Theory} (hT : T.IsComplete) {𝕄 : Type (max u v)}
    [L.Structure 𝕄] [Nonempty 𝕄] [𝕄 ⊨ T] {κ : Cardinal.{max u v}} [BigMonster L κ 𝕄]
    [RegularUncountable κ] [IsSimpleIn L 𝕄]
    (hω : ∀ l : ℕ, Finite ((L.completeTheory 𝕄).CompleteType (Fin l)))
    (h𝕄 : ((L.completeTheory 𝕄).indiscernibleTypes (Fin 1) 𝕄).Finite) :
    ∃ k, ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T] (m : ℕ) (a : Fin m → M)
      (C : Set M), ¬ L.SURankGE (m * k + 1) a C := by
  obtain ⟨m, hm⟩ := exists_forall_exists_base h𝕄
  obtain ⟨k, hk⟩ := exists_forall_not_forkRankGE hω hm
  refine ⟨k, fun M _ _ _ n a C h => ?_⟩
  -- the same in the monster model, over the empty set
  obtain ⟨a', ha'⟩ := hT.exists_sameType (𝕄 := 𝕄) a
  have h₁ : L.SURankGE (n * k + 1) a' ∅ := by
    have h₂ : L.SameType (Sum.elim a (Empty.elim : Empty → M)) (Sum.elim a' Empty.elim) := by
      have h₃ := ha'.comp (Sum.elim id Empty.elim : Fin n ⊕ Empty → Fin n)
      rwa [Sum.comp_elim, Sum.comp_elim, Subsingleton.elim (a ∘ Empty.elim) Empty.elim,
        Subsingleton.elim (a' ∘ Empty.elim) Empty.elim] at h₃
    have h₃ := suRankGE_iff_of_sameType h₂ (n := n * k + 1)
    rw [range_eq_empty, range_eq_empty] at h₃
    exact h₃.1 (h.mono (empty_subset C))
  refine not_forkRankGE_of_forall_singleton (fun x D hD h₂ => ?_) a' h₁.forkRankGE
  refine hk (fun _ => x) D hD ?_
  rw [range_const]
  exact h₂.of_succ

end FirstOrder.Language
