module

public import Formalized.P0149.Cosets
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.Data.Set.SymmDiff

/-!
# The formulation with a family of cosets

In Theorem 1.4 and Conjecture 1.5 of C. Terry and J. Wolf, the good cosets form
a collection whose union must cover enough points. We show that the packing test
in terms of these cosets and symmetric differences agrees with `HasPacking`.
-/

@[expose] public section

open scoped Pointwise symmDiff

namespace P0149

variable {p : ℕ} [Fact p.Prime] {G : Type*} [AddCommGroup G] [Module (ZMod p) G]

/-- The translate `A - x`. -/
def translate (A : Set G) (x : G) : Set G := (fun a => a - x) '' A

/-- A positive number of representatives, one subgroup per translate, and a family of
cosets of that subgroup satisfying the coverage and local disagreement inequalities. -/
def CosetPacking (p : ℕ) [Fact p.Prime] {G : Type*} [AddCommGroup G] [Module (ZMod p) G]
    (A : Set G) (ε R D : ℝ) : Prop :=
  ∃ (r : ℕ) (g : Fin r → G), 1 ≤ r ∧ (r : ℝ) ≤ R ∧
    ∀ x : G, ∃ (H : AddSubgroup G) (Ω : Set (Set G)),
      (Module.finrank (ZMod p) (G ⧸ AddSubgroup.toZModSubmodule p H) : ℝ) ≤ D ∧
      (1 - ε) * (Nat.card G : ℝ) ≤ Nat.card (⋃₀ Ω) ∧
      ∀ K ∈ Ω, (∃ z : G, K = z +ᵥ (H : Set G)) ∧
        ∃ i, (Nat.card ↥((translate A x ∆ translate A (g i)) ∩ K) : ℝ) < ε * Nat.card K

/-- Conjecture 1.5 in terms of an actual collection of cosets of a subgroup. -/
def CosetConjecture (p k : ℕ) [Fact p.Prime] : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ N : ℕ, ∀ n ≥ N,
    ∀ A : Set (V p n), ¬ Shatters A k →
      CosetPacking p A ε (C * ε ^ (-C)) ((Real.logb p (C / ε)) ^ 2)

private noncomputable def shift (H : Submodule (ZMod p) G) (z : G) :
    H ≃ (z +ᵥ (H : Set G) : Set G) :=
  Equiv.Set.image (fun y => z + y) H (add_right_injective z)

/-- Translation by `z` identifies disagreements indexed by `H` with the symmetric
difference restricted to `z + H`. -/
theorem errors_eq_card (A : Set G) (H : Submodule (ZMod p) G) (x g z : G) :
    errors A H x g z = Nat.card ↥((translate A x ∆ translate A g) ∩ (z +ᵥ (H : Set G))) := by
  rw [Set.inter_comm]
  refine Nat.card_congr ((Equiv.subtypeEquiv (shift H z) ?_).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ z +ᵥ (H : Set G))
      (· ∈ translate A x ∆ translate A g)))
  intro h
  change ¬ (z + h.val + x ∈ A ↔ z + h.val + g ∈ A) ↔ z + h.val ∈ translate A x ∆ translate A g
  simp only [Set.mem_symmDiff, translate, Set.image_sub_right, Set.mem_preimage]
  tauto

/-- The good points are exactly the points whose cosets pass the local test. -/
theorem mem_covered_iff (A : Set G) (H : Submodule (ZMod p) G) {r : ℕ} (g : Fin r → G)
    (x z : G) (ε : ℝ) :
    z ∈ covered A ε g x H ↔
      ∃ i, (Nat.card ↥((translate A x ∆ translate A (g i)) ∩ (z +ᵥ (H : Set G))) : ℝ) <
        ε * Nat.card ↥(z +ᵥ (H : Set G)) := by
  refine exists_congr fun i => ?_
  rw [errors_eq_card, Nat.card_congr (shift H z)]

variable [Finite G]

/-- Counting all covered points is equivalent to choosing a family of good cosets.
Both formulations use the same error tolerance and both bounds are unchanged. -/
theorem hasPacking_iff_cosetPacking (A : Set G) {ε R D : ℝ} (hε : ε < 1) :
    HasPacking p A ε R D ↔ CosetPacking p A ε R D := by
  constructor
  · rintro ⟨r, g, hr, hg⟩
    have hr' : 1 ≤ r := by
      obtain ⟨H, _, hc⟩ := hg 0
      have hG : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
      have hn : 0 < Nat.card (covered A ε g 0 H) := by
        exact_mod_cast (mul_pos (sub_pos.mpr hε) hG).trans_le hc
      obtain ⟨⟨_, i, _⟩⟩ := (Nat.card_pos_iff.mp hn).1
      exact Nat.zero_lt_of_lt i.isLt
    refine ⟨r, g, hr', hr, fun x => ?_⟩
    obtain ⟨H, hd, hc⟩ := hg x
    let Ω := (fun z : G => z +ᵥ (H : Set G)) '' covered A ε g x H
    refine ⟨H.toAddSubgroup, Ω, ?_, hc.trans ?_, ?_⟩
    · rwa [Submodule.toAddSubgroup_toZModSubmodule]
    · apply Nat.cast_le.mpr
      refine Nat.card_mono (Set.toFinite _) ?_
      intro z hz
      refine Set.mem_sUnion.mpr ⟨_, Set.mem_image_of_mem _ hz, ?_⟩
      simpa only [add_zero] using mem_leftAddCoset z (show (0 : G) ∈ (H : Set G) from H.zero_mem)
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨⟨z, rfl⟩, (mem_covered_iff A H g x z ε).mp hz⟩
  · rintro ⟨r, g, _, hr, hg⟩
    refine ⟨r, g, hr, fun x => ?_⟩
    obtain ⟨U, Ω, hd, hc, hΩ⟩ := hg x
    obtain ⟨H, rfl⟩ := exists_space (p := p) U
    rw [Submodule.toAddSubgroup_toZModSubmodule] at hd
    refine ⟨H, hd, hc.trans (Nat.cast_le.mpr (Nat.card_mono (Set.toFinite _) ?_))⟩
    intro w hw
    obtain ⟨K, hK, hw⟩ := Set.mem_sUnion.mp hw
    obtain ⟨⟨z, rfl⟩, hi⟩ := hΩ K hK
    obtain ⟨h, hh, rfl⟩ := hw
    exact (mem_covered_add A H g x z ε ⟨h, hh⟩).mpr ((mem_covered_iff A H g x z ε).mpr hi)

/-- Passing between the two formulations leaves the quantifiers over dimensions,
errors and constants unchanged. -/
theorem packingConjecture_iff_cosetConjecture (p k : ℕ) [Fact p.Prime] :
    PackingConjecture p k ↔ CosetConjecture p k := by
  simp +contextual only [PackingConjecture, CosetConjecture, hasPacking_iff_cosetPacking]

end P0149
