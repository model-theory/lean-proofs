module

public import Formalized.Common.Simple.Sequences
public import Formalized.P0120.AtomicTypes
import Formalized.Common.Simple.Calculus
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Small bases in simple theories with few indiscernible sequences

Let `𝕄` be a monster model of a simple theory, and let `γ` be a small set of indices, for example a
finite one.

* `FirstOrder.Language.exists_isIndiscernibleSeq_forkIndep`: for every tuple `a` and every small set
  `B` there is an indiscernible sequence `(bᵢ)`, with indices in `ω + ω`, such that `b_ω = a` and
  such that, for `I = {bᵢ : i < ω}`, the tuple `a` is independent from `I` over `B` and from `B`
  over `I`.
* `FirstOrder.Language.exists_forall_exists_base`: suppose that the indiscernible sequences of
  tuples `γ → 𝕄` have only finitely many types. Then there is a number `m` such that for every tuple
  `a : γ → 𝕄` and every nonempty finite set `B` there is a tuple `c` of length `m` such that `a` is
  independent from `B` over `c` and from `c` over `B`.
-/

@[expose] public section

universe u v w u₁

open Set

namespace FirstOrder.Language

/-- Every nonempty finite set with at most `m` elements is the set of the entries of a tuple of
length `m`. -/
theorem _root_.Set.Finite.exists_range_fin_eq {X : Type*} {s : Set X} (hs : s.Finite)
    (hne : s.Nonempty) {m : ℕ} (hm : s.ncard ≤ m) : ∃ c : Fin m → X, range c = s := by
  have := hs.to_subtype
  have := hne.to_subtype
  let f : s → Fin m := fun x => Fin.castLE hm (Finite.equivFin s x)
  have hf : Function.Injective f :=
    (Fin.castLE_injective hm).comp (Finite.equivFin s).injective
  refine ⟨fun i => (Function.invFun f i : s), ?_⟩
  rw [range_comp' Subtype.val, (Function.invFun_surjective hf).range_eq, image_univ,
    Subtype.range_coe]

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {γ : Type u₁} {κ : Cardinal.{w}}
  [BigMonster L κ 𝕄] [RegularUncountable κ] [IsSimpleIn L 𝕄]

include κ

/-- For every tuple `a` and every small set `B` there is an indiscernible sequence, with indices in
`ω + ω`, whose term number `ω` is `a`, such that `a` is independent from the terms before `a` over
`B`, and from `B` over the terms before `a`. -/
theorem exists_isIndiscernibleSeq_forkIndep [SmallerThan κ γ] (a : γ → 𝕄) (B : Set 𝕄)
    [SmallerThan κ B] : ∃ e : ℕ ⊕ₗ ℕ → γ → 𝕄, L.IsIndiscernibleSeq ∅ e ∧ e (Sum.inrₗ 0) = a ∧
      L.ForkIndep B (range a) (firstHalf ∅ e) ∧ L.ForkIndep (firstHalf ∅ e) (range a) B := by
  -- a Morley sequence over `B` that begins with `a`, continued to the left
  obtain ⟨c, hc, rfl⟩ := exists_isMorleySequenceOver L B a
  obtain ⟨e, he, hec⟩ := hc.1.exists_continuation_left
  obtain rfl : (fun i => e (Sum.inrₗ i)) = c := funext hec
  have h₀ : firstHalf ∅ e ∪ B = firstHalf B e := by
    rw [Language.firstHalf, Language.firstHalf, empty_union, union_comm]
  refine ⟨e, he.mono (empty_subset B), rfl, ?_, ?_⟩
  · have := (he.isMorleySequenceOver_inr_iff id).1 hc
    exact this.mono_right (h₀ ▸ subset_union_left)
  · have h := (he.mono (empty_subset B)).isMorleySequenceOver_inr.forkIndep_of_isIndiscernibleSeq
      (D := B) (by rw [h₀]; exact he.inr_firstHalf)
    exact h.symm.mono_left
      (range_subset_entries (a := fun i : ℕ => e (Sum.inrₗ i)) (mem_univ 0))

/-- **Small bases.** Suppose that the indiscernible sequences of tuples `γ → 𝕄` have only finitely
many types. Then there is a number `m` such that for every tuple `a : γ → 𝕄` and every nonempty
finite set `B` there is a tuple `c` of length `m` such that `a` is independent from `B` over `c` and
from `c` over `B`. -/
theorem exists_forall_exists_base [Nonempty 𝕄] [SmallerThan κ γ]
    (h𝕄 : ((L.completeTheory 𝕄).indiscernibleTypes γ 𝕄).Finite) :
    ∃ m, ∀ (a : γ → 𝕄) (B : Set 𝕄), B.Finite → B.Nonempty → ∃ c : Fin m → 𝕄,
      L.ForkIndep (range c) (range a) B ∧ L.ForkIndep B (range a) (range c) := by
  by_contra! h
  choose a B hB hB' h using h
  have hBs (m : ℕ) : SmallerThan κ (B m) := have := (hB m).to_subtype; inferInstance
  choose e he hea h₁ h₂ using fun m => exists_isIndiscernibleSeq_forkIndep (L := L) (a m) (B m)
  -- infinitely many of the sequences have the same type
  have hi (m : ℕ) := (he m).comp_strictMono strictMono_inlₗ
  have := h𝕄.to_subtype
  obtain ⟨d, hd⟩ := Finite.exists_infinite_fiber fun m =>
    (⟨_, _, hi m, rfl⟩ : (L.completeTheory 𝕄).indiscernibleTypes γ 𝕄)
  obtain ⟨m₁, hm₁⟩ := hd.nonempty
  obtain ⟨m, hm, hmB⟩ := (infinite_coe_iff.1 hd).exists_gt (B m₁).ncard
  -- an automorphism that moves the sequence number `m₁` to the sequence number `m`
  obtain ⟨σ, hσ⟩ : ∃ σ : 𝕄 ≃[L] 𝕄, ∀ x, σ ∘ e m₁ x = e m x := by
    have h₃ := Theory.typeOf_eq_typeOf_iff_sameType.1 (congrArg Subtype.val (hm₁.trans hm.symm))
    obtain ⟨σ, -, hσ⟩ := conjOver_prod_iff.1
      ((conjOver_iff_sameTypeOver (C := ∅)).2 (sameTypeOver_empty_iff.2 h₃))
    obtain ⟨τ, -, hτ⟩ := (by simpa using (he m₁).image σ :
      L.IsIndiscernibleSeq ∅ fun x => σ ∘ e m₁ x).exists_fixes_of_eq (he m) strictMono_inlₗ hσ
    exact ⟨τ.comp σ, hτ⟩
  have hσa : σ '' range (a m₁) = range (a m) := by
    rw [← range_comp, ← hea m₁, ← hea m]
    exact congrArg range (hσ _)
  have hσe : σ '' firstHalf ∅ (e m₁) = firstHalf ∅ (e m) := by
    simp only [Language.firstHalf, empty_union, image_entries, hσ]
  have h₃ := (h₁ m₁).image forkSmall_isInvariant σ
  have h₄ := (h₂ m₁).image forkSmall_isInvariant σ
  rw [hσa, hσe] at h₃ h₄
  -- the image of `B m₁` can be moved over the sequence, so that it becomes independent of `B m`
  obtain ⟨τ, hτ, h₅⟩ := exists_fixes_forkIndep L (firstHalf ∅ (e m) ∪ range (a m)) (σ '' B m₁) (B m)
  have hτa : τ '' range (a m) = range (a m) := (hτ.mono subset_union_right).image_eq
  have hτe : τ '' firstHalf ∅ (e m) = firstHalf ∅ (e m) := (hτ.mono subset_union_left).image_eq
  replace h₃ := h₃.image forkSmall_isInvariant τ
  replace h₄ := h₄.image forkSmall_isInvariant τ
  rw [hτa, hτe] at h₃ h₄
  obtain ⟨c, hc⟩ := (((hB m₁).image σ).image τ).exists_range_fin_eq
    (((hB' m₁).image σ).image τ) (m := m) (by
      rw [ncard_image_of_injective _ τ.injective, ncard_image_of_injective _ σ.injective]
      exact hmB.le)
  have h₆ := h₁ m
  have h₇ := h₂ m
  have h₈ := h m c
  rw [hc] at h₈
  exact h₈ (by indep only [h₃, h₄, h₅, h₆, h₇]) (by indep only [h₃, h₄, h₅, h₆, h₇])

end FirstOrder.Language
