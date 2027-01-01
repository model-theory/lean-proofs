module

public import Formalized.Common.NSOP1.ForkingCalculus
public import Formalized.Common.Monster
import Formalized.Common.Supersimple
import Mathlib.SetTheory.Cardinal.Regular

/-!
# From arbitrary models to monster models

* `FirstOrder.Language.exists_elementaryEmbedding_bigMonster`: every structure has an elementary
  embedding into a monster model in which given sets are small.
* `FirstOrder.Language.forkIndep_image_iff`,
  `FirstOrder.Language.isIndiscernibleSeq_comp_iff`: nonforking independence and indiscernible
  sequences are preserved by elementary embeddings.
-/

@[expose] public section

universe u v w u₁ u₂

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}}

/-- Every structure `N` has an elementary embedding into a monster model such that a given type and
the image of a given set are small. -/
theorem exists_elementaryEmbedding_bigMonster (N : Type (max u v w u₁)) [L.Structure N] [Nonempty N]
    (A : Set N) (α : Type u₁) :
    ∃ (𝕄 : Type (max u v w u₁)) (_ : L.Structure 𝕄) (f : N ↪ₑ[L] 𝕄)
      (κ : Cardinal.{max u v w u₁}), BigMonster L κ 𝕄 ∧ RegularUncountable κ ∧
        SmallerThan κ ↥(f '' A) ∧ SmallerThan κ α := by
  let μ : Cardinal.{max u v w u₁} :=
    max (max ℵ₀ (lift.{max u v w u₁} L.card)) (max #A #(ULift.{max u v w} α))
  obtain ⟨𝕄, _, ⟨f⟩, h𝕄⟩ := exists_isMonster.{u, v, max u v w u₁, 0} (L := L) N (Order.succ μ)
  have hμ : ℵ₀ ≤ μ := (le_max_left _ _).trans (le_max_left _ _)
  have h (ν : Cardinal.{max u v w u₁}) (hν : ν ≤ μ) : ν < Order.succ μ := Order.lt_succ_of_le hν
  have hA : SmallerThan (Order.succ μ) A :=
    .of_mk_lt (h _ ((le_max_left _ _).trans (le_max_right _ _)))
  have hα : SmallerThan (Order.succ μ) (ULift.{max u v w} α) :=
    .of_mk_lt (h _ ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨𝕄, inferInstance, f, Order.succ μ, ⟨h𝕄, ?_⟩, ⟨isRegular_succ hμ, h _ hμ⟩, inferInstance,
    .of_injective ULift.up.{max u v w} ULift.up_injective⟩
  exact (h (lift.{max u v w u₁} L.card) ((le_max_right _ _).trans (le_max_left _ _))).trans_eq
    (lift_id'.{max u v, max w u₁} _).symm

variable {M N : Type w} [L.Structure M] [L.Structure N] (f : M ↪ₑ[L] N)

/-- Nonforking independence is preserved by elementary embeddings. -/
theorem forkIndep_image_iff [Nonempty M] {A B C : Set M} :
    L.ForkIndep (f '' C) (f '' A) (f '' B) ↔ L.ForkIndep C A B := by
  constructor
  · intro h n m φ a b ha hb hφ hf
    refine h φ (f ∘ a) (f ∘ b) (fun i => mem_image_of_mem f (ha i)) (fun i => ?_) ?_
      ((Formula.forks_comp_iff f).2 hf)
    · rw [← image_union]
      exact mem_image_of_mem f (hb i)
    · rwa [← Sum.comp_elim, f.map_formula]
  · intro h n m φ a b ha hb hφ hf
    choose a' ha' haa' using ha
    rw [← image_union] at hb
    choose b' hb' hbb' using hb
    obtain rfl : f ∘ a' = a := funext haa'
    obtain rfl : f ∘ b' = b := funext hbb'
    rw [← Sum.comp_elim, f.map_formula] at hφ
    exact h φ a' b' ha' hb' hφ ((Formula.forks_comp_iff f).1 hf)

/-- Indiscernible sequences are preserved by elementary embeddings. -/
theorem isIndiscernibleSeq_comp_iff {A : Set M} {γ : Type u₁} {I : Type u₂} [LinearOrder I]
    {c : I → γ → M} :
    L.IsIndiscernibleSeq (f '' A) (fun i => f ∘ c i) ↔ L.IsIndiscernibleSeq A c := by
  simp only [isIndiscernibleSeq_iff_sameTypeOver]
  refine forall_congr' fun n => forall_congr' fun g => forall_congr' fun g' => imp_congr_right
    fun _ => imp_congr_right fun _ => ?_
  exact sameTypeOver_comp_iff f

/-- The entries of the images of a sequence. -/
theorem image_entries_elementaryEmbedding {γ : Type u₁} {I : Type u₂} (c : I → γ → M)
    (s : Set I) : f '' entries c s = entries (fun i => f ∘ c i) s := by
  ext y
  simp only [mem_image, mem_entries, Function.comp_apply]
  constructor
  · rintro ⟨_, ⟨i, hi, k, rfl⟩, rfl⟩
    exact ⟨i, hi, k, rfl⟩
  · rintro ⟨i, hi, k, rfl⟩
    exact ⟨_, ⟨i, hi, k, rfl⟩, rfl⟩

end FirstOrder.Language
