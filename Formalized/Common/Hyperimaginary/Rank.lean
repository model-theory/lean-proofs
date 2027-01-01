module

public import Formalized.Common.Hyperimaginary.Simple
public import Formalized.Common.Simple.Rank
public import Mathlib.Data.ENat.Lattice

/-!
# The SU-rank for hyperimaginaries

Let `𝕄` be a monster model as in `Formalized.Common.Hyperimaginary`. We define the SU-rank of the
type of a set `E` of hyperimaginaries over a small set `A` of hyperimaginaries. Only finite ranks
are distinguished, so the rank is an element of `ℕ∞`.

* `FirstOrder.Language.Hyperimaginary.SURankGE`: the rank is at least `n`.
* `FirstOrder.Language.Hyperimaginary.suRank`: the rank as an element of `ℕ∞`.
* `FirstOrder.Language.ForkRankGE.suRankGE`,
  `FirstOrder.Language.Hyperimaginary.suRankGE_two_ofSet_iff`: comparison with the rank for sets of
  elements, where only forking extensions to sets of elements are considered.
-/

@[expose] public section

universe u v l

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {𝕄 : Type (l + 1)} [L.Structure 𝕄]

namespace Hyperimaginary

variable {E A B : Set (Hyperimaginary.{u, v, l + 1, l} L 𝕄)} {m n : ℕ}

/-- The type of the set `E` of hyperimaginaries over the set `A` has **SU-rank at least `n`**. Every
type has rank at least `0`, and the rank is at least `n + 1` if there is a small set `B ⊇ A` such
that the type of `E` over `B` forks over `A` and has rank at least `n`. In the usual definition one
considers all forking extensions of the type of `E` over `A`. They are the types of conjugates of
`E` over `A`, so after an automorphism over `A` they are types of `E`. -/
def SURankGE :
    ℕ → Set (Hyperimaginary.{u, v, l + 1, l} L 𝕄) → Set (Hyperimaginary.{u, v, l + 1, l} L 𝕄) → Prop
  | 0, _, _ => True
  | n + 1, E, A => ∃ B : Set (Hyperimaginary.{u, v, l + 1, l} L 𝕄),
      Small.{l} B ∧ A ⊆ B ∧ ¬ Independent E A B ∧ SURankGE n E B

theorem SURankGE.of_succ (h : SURankGE (n + 1) E A) : SURankGE n E A := by
  induction n generalizing A with
  | zero => trivial
  | succ n ih =>
    obtain ⟨B, hB, hAB, hf, h⟩ := h
    exact ⟨B, hB, hAB, hf, ih h⟩

theorem SURankGE.of_le (h : SURankGE n E A) (hm : m ≤ n) : SURankGE m E A := by
  induction hm with
  | refl => exact h
  | step _ ih => exact ih h.of_succ

/-- The rank of a set depends only on the automorphisms that fix the set. -/
theorem SURankGE.congr {E' : Set (Hyperimaginary.{u, v, l + 1, l} L 𝕄)} (h : SURankGE n E A)
    (hE : ∀ σ : 𝕄 ≃[L] 𝕄, FixesAll σ E' → FixesAll σ E) : SURankGE n E' A := by
  induction n generalizing A with
  | zero => trivial
  | succ n ih =>
    obtain ⟨B, hB, hAB, hf, h⟩ := h
    exact ⟨B, hB, hAB, fun h' => hf (h'.of_forall_fixesAll hE), ih h⟩

/-- The **SU-rank** of the type of `E` over `A`. The value is `∞` if the rank is not finite. -/
noncomputable def suRank (E A : Set (Hyperimaginary.{u, v, l + 1, l} L 𝕄)) : ℕ∞ :=
  ⨆ (n : ℕ) (_ : SURankGE n E A), (n : ℕ∞)

theorem natCast_le_suRank_iff : (n : ℕ∞) ≤ suRank E A ↔ SURankGE n E A := by
  refine ⟨fun h => ?_, fun h => le_iSup₂ (f := fun (n : ℕ) (_ : SURankGE n E A) => (n : ℕ∞)) n h⟩
  rcases n with _ | n
  · trivial
  · by_contra hn
    refine absurd (h.trans (iSup₂_le (a := (n : ℕ∞)) fun m hm => ?_))
      (not_le.2 (Nat.cast_lt.2 n.lt_succ_self))
    exact Nat.cast_le.2 (Nat.lt_succ_iff.1 (not_le.1 fun h' => hn (hm.of_le h')))

theorem suRank_le_natCast_iff : suRank E A ≤ n ↔ ¬ SURankGE (n + 1) E A := by
  rw [← natCast_le_suRank_iff, not_le, Nat.cast_succ, ENat.lt_add_one_iff (ENat.natCast_ne_top n)]

theorem suRank_eq_natCast_iff : suRank E A = n ↔ SURankGE n E A ∧ ¬ SURankGE (n + 1) E A := by
  rw [← natCast_le_suRank_iff, ← suRank_le_natCast_iff, le_antisymm_iff, and_comm]

/-- Interdefinable sets have the same rank. -/
theorem suRank_congr {E' : Set (Hyperimaginary.{u, v, l + 1, l} L 𝕄)}
    (hE : ∀ σ : 𝕄 ≃[L] 𝕄, FixesAll σ E ↔ FixesAll σ E') : suRank E A = suRank E' A := by
  have h (n : ℕ) : SURankGE n E A ↔ SURankGE n E' A :=
    ⟨fun h => h.congr fun σ => (hE σ).2, fun h => h.congr fun σ => (hE σ).1⟩
  simp only [suRank, h]

end Hyperimaginary

/-! ### Sets of elements -/

section

variable [BigMonster L Cardinal.univ.{l, l + 1} 𝕄] {A U : Set 𝕄}
  [SmallerThan Cardinal.univ.{l, l + 1} A] [SmallerThan Cardinal.univ.{l, l + 1} U]
  {E : Set (Hyperimaginary.{u, v, l + 1, l} L 𝕄)} {n : ℕ}

open Hyperimaginary

/-- The rank of a set of elements is at least as large as the rank that is defined with forking
extensions to sets of elements. -/
theorem ForkRankGE.suRankGE (h : L.ForkRankGE Cardinal.univ.{l, l + 1} n U A) :
    SURankGE n (ofSet L U) (ofSet L A) := by
  induction n generalizing A with
  | zero => trivial
  | succ n ih =>
    obtain ⟨D, hD, hAD, hf, h⟩ := h
    have : Small.{l} D := smallerThan_univ_iff.1 hD
    exact ⟨_, small_image _ _, image_mono hAD, fun h' => hf (independent_ofSet_iff.1 h'), ih h⟩

omit [SmallerThan Cardinal.univ.{l, l + 1} U] in
/-- If the rank over the set `A` of elements is at least `2`, then this is shown by sets of
elements. -/
theorem Hyperimaginary.SURankGE.exists_ofSet (h : SURankGE 2 E (ofSet L A)) :
    ∃ D₁ D₂ : Set 𝕄, SmallerThan Cardinal.univ.{l, l + 1} D₁ ∧
      SmallerThan Cardinal.univ.{l, l + 1} D₂ ∧ A ⊆ D₁ ∧ D₁ ⊆ D₂ ∧
        ¬ Independent E (ofSet L A) (ofSet L D₁) ∧ ¬ Independent E (ofSet L D₁) (ofSet L D₂) := by
  obtain ⟨B₁, hB₁, hAB, hf₁, B₂, hB₂, hBB, hf₂, -⟩ := h
  have := smallerThan_univ_iff.2 hB₁
  obtain ⟨S', W, hS's, hWs, hS', hf⟩ : ∃ S' W : Set 𝕄, SmallerThan Cardinal.univ.{l, l + 1} S' ∧
      SmallerThan Cardinal.univ.{l, l + 1} W ∧ (∀ σ : 𝕄 ≃[L] 𝕄, σ.Fixes S' → FixesAll σ B₁) ∧
        ¬ Independent E (ofSet L S') (ofSet L W) := by
    by_contra! hno
    exact hf₂ (independent_of_forall_ofSet fun S' W h₁ h₂ h₃ => hno S' W h₁ h₂ h₃)
  have hA (σ : 𝕄 ≃[L] 𝕄) (hσ : σ.Fixes S') : σ.Fixes A :=
    fixesAll_ofSet_iff.1 ((hS' σ hσ).mono hAB)
  refine ⟨A ∪ S', A ∪ S' ∪ W, inferInstance, inferInstance, subset_union_left, subset_union_left,
    fun h => hf₁ (h.mono_right fun σ hσ => ?_), fun h => hf ?_⟩
  · exact hS' σ ((fixesAll_ofSet_iff.1 (fixesAll_union.1 hσ).2).mono subset_union_right)
  · refine Independent.congr (h.mono_right (D₂ := ofSet L W) fun σ hσ => ?_) fun σ => ?_
    · exact (fixesAll_union.1 hσ).2.mono (image_mono subset_union_right)
    · rw [fixesAll_ofSet_iff, fixesAll_ofSet_iff]
      exact ⟨fun h => h.mono subset_union_right, fun h => (hA σ h).union h⟩

/-- A set of elements has rank at least `1` over `A` if and only if it is not independent from
itself. -/
theorem Hyperimaginary.suRankGE_one_ofSet_iff :
    SURankGE 1 (ofSet L U) (ofSet L A) ↔ ¬ L.ForkIndep A U U :=
  ⟨fun ⟨_, hB, _, hf, _⟩ h => hf (independent_of_forall_right hB fun _ _ =>
    independent_ofSet_iff.2 h.of_self), fun h => (forkRankGE_one_iff.2 h).suRankGE⟩

/-- A set of elements has rank at least `2` over `A` if and only if this is shown by sets of
elements. -/
theorem Hyperimaginary.suRankGE_two_ofSet_iff :
    SURankGE 2 (ofSet L U) (ofSet L A) ↔ L.ForkRankGE Cardinal.univ.{l, l + 1} 2 U A := by
  refine ⟨fun h => ?_, ForkRankGE.suRankGE⟩
  obtain ⟨D₁, D₂, _, _, h₁, h₂, hf₁, hf₂⟩ := h.exists_ofSet
  exact ⟨D₁, ‹_›, h₁, fun h' => hf₁ (independent_ofSet_iff.2 h'), D₂, ‹_›, h₂,
    fun h' => hf₂ (independent_ofSet_iff.2 h'), trivial⟩

/-- A set of elements has rank `1` over `A` if and only if it is not independent from itself, and
there is no chain of two forking extensions that is given by sets of elements. -/
theorem Hyperimaginary.suRank_ofSet_eq_one_iff : suRank (ofSet L U) (ofSet L A) = 1 ↔
    ¬ L.ForkIndep A U U ∧ ¬ L.ForkRankGE Cardinal.univ.{l, l + 1} 2 U A := by
  rw [← suRankGE_one_ofSet_iff, ← suRankGE_two_ofSet_iff, ← Nat.cast_one, suRank_eq_natCast_iff]

/-- Conjugates of a set of rank `1` over `A` have rank `1` over `A`. -/
theorem Hyperimaginary.suRank_ofSet_image_eq_one_iff {σ : 𝕄 ≃[L] 𝕄} (hσ : σ.Fixes A) :
    suRank (ofSet L (σ '' U)) (ofSet L A) = 1 ↔ suRank (ofSet L U) (ofSet L A) = 1 := by
  rw [suRank_ofSet_eq_one_iff, suRank_ofSet_eq_one_iff, ← forkRankGE_one_iff, ← forkRankGE_one_iff,
    ForkRankGE.image_iff hσ, ForkRankGE.image_iff hσ]

end

end FirstOrder.Language
