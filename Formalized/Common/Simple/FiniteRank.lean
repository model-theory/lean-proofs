module

public import Formalized.Common.Simple.Rank
public import Formalized.Common.Supersimple
import Formalized.Common.NSOP1.Transfer
import Formalized.Common.Simple.Supersimple

/-!
# The SU-rank in a monster model and in small models

The SU-rank of a tuple is defined in all models of a theory that lie in the least universe that
contains the language. In a monster model, which can lie in a larger universe, there is the version
`FirstOrder.Language.ForkRankGE`. If the rank of a finite tuple in a monster model is at least `n`,
then countably many elements show this, so this is also true in a small elementary substructure.

* `FirstOrder.Language.ForkRankGE.exists_countable`: this statement.
* `FirstOrder.Language.Theory.HasBoundedSURank`: some number bounds the SU-rank of all elements of
  models of `T`.
* `FirstOrder.Language.Theory.HasBoundedSURank.exists_forall_not_forkRankGE`: then there is also a
  bound for the SU-rank of all tuples of a given finite length in a monster model of `T`.
* `FirstOrder.Language.Theory.HasBoundedSURank.hasFiniteSURank`: in this case all types of finite
  tuples have finite SU-rank. This follows from the Lascar inequality.
* `FirstOrder.Language.Theory.HasFiniteSURank.exists_not_forkRankGE`: if the types of all finite
  tuples in models of `T` have finite SU-rank, then this is also true in a monster model of `T`.
-/

@[expose] public section

universe u v w

open Cardinal Set

namespace FirstOrder.Language

/-- Some number bounds the SU-rank of all elements of models of `T`. One also says that `T` has
**finite SU-rank**. The condition `T.HasFiniteSURank` says only that each type of a finite tuple has
finite rank. -/
def Theory.HasBoundedSURank {L : Language.{u, v}} (T : L.Theory) : Prop :=
  ∃ n, ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T] (a : Fin 1 → M),
    ¬ L.SURankGE n a ∅

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {κ : Cardinal.{w}} {C : Set 𝕄}
  [BigMonster L κ 𝕄] [RegularUncountable κ]

/-- If the type of the finite tuple `a` over `C` has rank at least `n`, then countably many elements
of the monster model show this. -/
theorem ForkRankGE.exists_countable [SmallerThan κ C] {m n : ℕ} {a : Fin m → 𝕄}
    (h : L.ForkRankGE κ n (range a) C) : ∃ S : Set 𝕄, S.Countable ∧
      ∀ (N : Type (max u v)) [L.Structure N] (f : N ↪ₑ[L] 𝕄), S ⊆ range f →
        ∀ (a' : Fin m → N) (C' : Set N), f ∘ a' = a → f '' C' ⊆ C → L.SURankGE n a' C' := by
  induction n generalizing C with
  | zero => exact ⟨∅, countable_empty, fun _ _ _ _ _ _ _ _ => trivial⟩
  | succ n ih =>
    obtain ⟨D, hD, hCD, hf, h⟩ := h
    obtain ⟨S₁, hS₁, h₁⟩ := ih h
    rw [forkIndep_range_iff, not_not, union_eq_right.2 hCD] at hf
    obtain ⟨k, φ, b, hb, hφa, hφ⟩ := hf
    obtain ⟨S₂, hS₂, h₂⟩ := hφ.exists_countable
    refine ⟨S₁ ∪ S₂ ∪ range b, (hS₁.union hS₂).union (countable_range b), ?_⟩
    intro N _ f hS a' C' ha' hC'
    choose b' hb' using fun i => hS (.inr (mem_range_self (f := b) i))
    obtain rfl : f ∘ b' = b := funext hb'
    have h₃ : L.SURankGE n a' (C' ∪ range b') := by
      refine h₁ N f ((subset_union_left.trans subset_union_left).trans hS) a' _ ha' ?_
      rw [image_union, ← range_comp]
      exact union_subset (hC'.trans hCD) (range_subset_iff.2 hb)
    refine h₃.succ ⟨k, φ, b', fun i => .inr ⟨i, rfl⟩, ?_, ?_⟩ subset_union_left
    · rw [← f.map_formula, Sum.comp_elim, ha']
      exact hφa
    · exact h₂ N f ((subset_union_right.trans subset_union_left).trans hS) b' C' rfl hC'

/-- If the types of all finite tuples in models of `T` have finite SU-rank, then this is also true
in a monster model of `T`. -/
theorem Theory.HasFiniteSURank.exists_not_forkRankGE {T : L.Theory} (hT : T.HasFiniteSURank)
    [Nonempty 𝕄] [𝕄 ⊨ T] [SmallerThan κ C] {m : ℕ} (a : Fin m → 𝕄) :
    ∃ n, ¬ L.ForkRankGE κ n (range a) C := by
  by_contra! h
  choose S hS h' using fun n => (h n).exists_countable
  obtain ⟨N, _, f, hf⟩ := exists_elementaryEmbedding_of_countable (L := L) 𝕄
    ((countable_range a).union (countable_iUnion hS))
  choose a' ha' using fun i => hf (.inl (mem_range_self (f := a) i))
  have : Nonempty N := (f.elementarilyEquivalent.nonempty_iff).2 inferInstance
  have : N ⊨ T := (f.theory_model_iff T).2 inferInstance
  obtain ⟨n, hn⟩ := hT N m a' ∅
  exact hn (h' n N f (((subset_iUnion S n).trans subset_union_right).trans hf) a' ∅ (funext ha')
    (by simp))

/-- If the rank of each element over each small set is at most `k`, then the rank of a set with at
most `n` elements is at most `n * k`. -/
theorem not_forkRankGE_of_forall_singleton [IsSimpleIn L 𝕄] {k : ℕ}
    (hk : ∀ (x : 𝕄) (C : Set 𝕄), SmallerThan κ C → ¬ L.ForkRankGE κ (k + 1) {x} C)
    [SmallerThan κ C] {n : ℕ} (x : Fin n → 𝕄) : ¬ L.ForkRankGE κ (n * k + 1) (range x) C := by
  induction n generalizing C with
  | zero =>
    rw [range_eq_empty, Nat.zero_mul]
    rintro ⟨D, _, _, h, _⟩
    exact h (forkIndep_of_subset (empty_subset _) _)
  | succ n ih =>
    intro h
    have h₁ : range x = {x 0} ∪ range fun i : Fin n => x i.succ := by
      ext y
      constructor
      · rintro ⟨i, rfl⟩
        induction i using Fin.cases with
        | zero => exact .inl rfl
        | succ i => exact .inr ⟨i, rfl⟩
      · rintro (rfl | ⟨i, rfl⟩)
        · exact ⟨0, rfl⟩
        · exact ⟨i.succ, rfl⟩
    rw [h₁, show (n + 1) * k + 1 = k + n * k + 1 by ring] at h
    exact h.union.elim (hk _ _ inferInstance) (ih _)

/-- If some number bounds the SU-rank of all elements of models of `T`, then there is also a bound
for the SU-rank of all tuples of a given finite length in a monster model of `T`. -/
theorem Theory.HasBoundedSURank.exists_forall_not_forkRankGE {T : L.Theory}
    (hT : T.HasBoundedSURank) [Nonempty 𝕄] [𝕄 ⊨ T] [IsSimpleIn L 𝕄] (α : Type*) [Finite α] :
    ∃ n, ∀ (x : α → 𝕄) (C : Set 𝕄), SmallerThan κ C → ¬ L.ForkRankGE κ n (range x) C := by
  obtain ⟨k, hk⟩ := hT
  have key (x : 𝕄) (C : Set 𝕄) (_ : SmallerThan κ C) : ¬ L.ForkRankGE κ (k + 1) {x} C := by
    intro h
    have h₁ : L.ForkRankGE κ k (range fun _ : Fin 1 => x) ∅ := by
      rw [range_const]
      exact (h.of_succ).mono (empty_subset C)
    obtain ⟨S, hS, h₂⟩ := h₁.exists_countable
    obtain ⟨N, _, f, hf⟩ := exists_elementaryEmbedding_of_countable (L := L) 𝕄
      ((countable_singleton x).union hS)
    obtain ⟨y, hy⟩ := hf (.inl rfl)
    have : Nonempty N := (f.elementarilyEquivalent.nonempty_iff).2 inferInstance
    have : N ⊨ T := (f.theory_model_iff T).2 inferInstance
    exact hk N (fun _ => y) (h₂ N f (subset_union_right.trans hf) _ ∅ (funext fun _ => hy)
      (by simp))
  obtain ⟨n, ⟨g⟩⟩ := Finite.exists_equiv_fin α
  refine ⟨n * k + 1, fun x C _ => ?_⟩
  rw [← g.symm.surjective.range_comp x]
  exact not_forkRankGE_of_forall_singleton key _

/-- In a monster model in the least universe the two versions of the SU-rank agree. We need only one
direction. -/
theorem SURankGE.forkRankGE {𝕄 : Type (max u v)} [L.Structure 𝕄] {κ : Cardinal.{max u v}}
    [BigMonster L κ 𝕄] [RegularUncountable κ] [Nonempty 𝕄] {m n : ℕ} {a : Fin m → 𝕄} {C : Set 𝕄}
    [SmallerThan κ C] (h : L.SURankGE n a C) : L.ForkRankGE κ n (range a) C := by
  induction n generalizing C with
  | zero => trivial
  | succ n ih =>
    obtain ⟨B, hCB, hB, hf, h⟩ := ((BigMonster.isMonster (L := L) (𝕄 := 𝕄)).suRankGE_succ_iff
      RegularUncountable.aleph0_lt.le (SmallerThan.mk_lt κ C)).1 h
    have : SmallerThan κ B := .of_mk_lt hB
    refine ⟨B, inferInstance, hCB, ?_, ih h⟩
    rwa [forkIndep_range_iff, not_not, union_eq_right.2 hCB]

/-- If some number bounds the SU-rank of all elements of models of the simple theory `T`, then the
types of all finite tuples in models of `T` have finite SU-rank. -/
theorem Theory.HasBoundedSURank.hasFiniteSURank {T : L.Theory} (hT : T.HasBoundedSURank)
    (hT' : T.IsSimple) : T.HasFiniteSURank := by
  intro M _ _ _ m a C
  obtain ⟨𝕄, _, f, κ, _, _, _, _⟩ :=
    exists_elementaryEmbedding_bigMonster.{u, v, max u v, 0} (L := L) M C (Fin m)
  have : Nonempty 𝕄 := Nonempty.map f inferInstance
  have : 𝕄 ⊨ T := (f.theory_model_iff T).1 inferInstance
  have := hT'.isSimpleIn (𝕄 := 𝕄)
  obtain ⟨n, hn⟩ := hT.exists_forall_not_forkRankGE (𝕄 := 𝕄) (Fin m)
  exact ⟨n, fun h => hn (f ∘ a) (f '' C) inferInstance ((suRankGE_comp_iff f).2 h).forkRankGE⟩

end FirstOrder.Language
