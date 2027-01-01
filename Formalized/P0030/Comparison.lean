module

public import Formalized.P0030.KnightNadel.Computable

/-!
# P0030: Scott sets as Boolean algebras

V. Gitman, *Scott's problem for proper Scott sets*, J. Symb. Log. 73 (2008), 845–860,
arXiv:0801.4364, Definition 1.1, defines a Scott set as a Boolean algebra of sets of natural numbers
that is closed under Turing reducibility and that contains an infinite path through every infinite
binary tree in it. In `P0030.IsScottSet` we have joins in the place of the operations of a Boolean
algebra. Here we show that the two definitions agree (`P0030.isScottSet_iff`).
-/

@[expose] public section

namespace P0030

/-- **Scott sets as Boolean algebras.** A family `X` of sets of natural numbers is a Scott set if
and only if it is a Boolean algebra of sets that is closed under Turing reducibility and contains an
infinite path through every infinite binary tree in `X`. -/
theorem isScottSet_iff {X : Set (Set ℕ)} : IsScottSet X ↔
    (X.Nonempty ∧ (∀ A ∈ X, Aᶜ ∈ X) ∧ ∀ A ∈ X, ∀ B ∈ X, A ∪ B ∈ X) ∧
      (∀ A ∈ X, ∀ B : Set ℕ, TuringReducible (charFun B) (charFun A) → B ∈ X) ∧
      ∀ T : Set (List Bool), Encodable.encode '' T ∈ X → T.Infinite →
        (∀ σ τ : List Bool, σ <+: τ → τ ∈ T → σ ∈ T) →
        ∃ f : ℕ → Bool, {n | f n = true} ∈ X ∧ ∀ n, (List.range n).map f ∈ T := by
  constructor
  · intro h
    refine ⟨⟨h.nonempty, fun A hA => ?_, fun A hA B hB => ?_⟩, h.mem_of_turingReducible,
      h.exists_path⟩
    · refine h.mem_of_turingReducible A hA _ ?_
      rw [charFun_eq_oracle, charFun_eq_oracle]
      exact A.oracle_compl_turingReducible
    · refine h.mem_of_turingReducible _ (h.join_mem A hA B hB) _ ?_
      rw [charFun_eq_oracle, charFun_eq_oracle, join_eq]
      exact Set.union_turingReducible_join
  · rintro ⟨⟨hne, -, hunion⟩, hT, hpath⟩
    refine ⟨hne, fun A hA B hB => ?_, hT, hpath⟩
    have h1 : join A ∅ ∈ X := hT A hA _ (by
      rw [charFun_eq_oracle, charFun_eq_oracle, join_eq]
      exact Set.join_turingReducible (.refl _) (Set.empty_turingReducible _))
    have h2 : join ∅ B ∈ X := hT B hB _ (by
      rw [charFun_eq_oracle, charFun_eq_oracle, join_eq]
      exact Set.join_turingReducible (Set.empty_turingReducible _) (.refl _))
    have h3 : join A B = join A ∅ ∪ join ∅ B := by simp [join]
    exact h3 ▸ hunion _ h1 _ h2

end P0030
