module

public import Formalized.P0160.Positions

/-!
# Moving all positions except two neighbours out of an interval

Let `c` and `d` be two positions in the interior of an interval `(a, b)`, and let `H` be a finite
set of positions that has no element between `c` and `d`. There is an order embedding that fixes
`c`, `d` and given positions outside of the interval and maps the other elements of `H` to positions
outside of the interval (`P0160.System.exists_shift_outer_pair`). So vectors with support in
`{c, d}` and outside of the interval that are linearly independent over the field of `{c}` are
linearly independent over the field of `H`, if `d` does not belong to `H`
(`P0160.System.linearIndependent_supp_pair`).
-/

@[expose] public section

open Function

universe w

namespace P0160.System

theorem exists_shift_outer_pair_of_lt {a b c d : ℚ} (hc : a < c) (hcd : c < d) (hd : d < b)
    {F : Finset ℚ} (hF : IsOuter a b F) {H : Finset ℚ} (hH : ∀ h ∈ H, h ≤ c ∨ d ≤ h) :
    ∃ σ : ℚ ↪o ℚ, (∀ f ∈ F, σ f = f) ∧ σ c = c ∧ σ d = d ∧
      ∀ h ∈ H, h ≠ c → h ≠ d → σ h < a ∨ b < σ h := by
  classical
  obtain ⟨m, hcm, hmd⟩ := exists_between hcd
  -- first move the positions on the right
  obtain ⟨σ₁, h1, h2, h3⟩ := exists_shift_outer (a := m) (b := b) (i := d) ⟨hmd, hd⟩
    (F := insert c (F ∪ H.filter fun h => h ≤ c)) (by
      intro f hf
      rcases Finset.mem_insert.1 hf with rfl | hf
      · exact .inl hcm
      rcases Finset.mem_union.1 hf with hf | hf
      · exact (hF f hf).imp_left fun h => by linarith
      · exact .inl ((Finset.mem_filter.1 hf).2.trans_lt hcm))
    (H := H.filter fun h => d < h) (by simp)
  have h4 : ∀ h ∈ H, d < h → b < σ₁ h := fun h hh hdh => by
    have h5 := h3 (σ₁ h) (Finset.mem_map_of_mem _ (Finset.mem_filter.2 ⟨hh, hdh⟩))
    refine h5.resolve_left fun h6 => ?_
    have h7 := σ₁.strictMono hdh
    rw [h2] at h7
    linarith
  -- then the positions on the left
  obtain ⟨σ₂, h5, h6, h7⟩ := exists_shift_outer (a := a) (b := m) (i := c) ⟨hc, hcm⟩
    (F := insert d (F ∪ (H.filter fun h => d < h).map σ₁.toEmbedding)) (by
      intro f hf
      rcases Finset.mem_insert.1 hf with rfl | hf
      · exact .inr hmd
      rcases Finset.mem_union.1 hf with hf | hf
      · exact (hF f hf).imp_right fun h => by linarith
      · obtain ⟨h, hh, rfl⟩ := Finset.mem_map.1 hf
        obtain ⟨hh, hdh⟩ := Finset.mem_filter.1 hh
        exact .inr (by linarith [h4 h hh hdh] : m < σ₁ h))
    (H := H.filter fun h => h < c) (by simp)
  refine ⟨σ₁.trans σ₂, fun f hf => ?_, ?_, ?_, fun h hh hhc hhd => ?_⟩
  · change σ₂ (σ₁ f) = f
    rw [h1 f (by simp [hf]), h5 f (by simp [hf])]
  · change σ₂ (σ₁ c) = c
    rw [h1 c (by simp), h6]
  · change σ₂ (σ₁ d) = d
    rw [h2, h5 d (by simp)]
  · change σ₂ (σ₁ h) < a ∨ b < σ₂ (σ₁ h)
    rcases hH h hh with h8 | h8
    · have h9 : h < c := lt_of_le_of_ne h8 hhc
      rw [h1 h (by simp [hh, h8])]
      refine .inl ((h7 (σ₂ h) (Finset.mem_map_of_mem _
        (Finset.mem_filter.2 ⟨hh, h9⟩))).resolve_right fun h10 => ?_)
      have h11 := σ₂.strictMono h9
      rw [h6] at h11
      linarith
    · have h9 : d < h := lt_of_le_of_ne h8 (Ne.symm hhd)
      rw [h5 (σ₁ h) (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_map_of_mem _ (Finset.mem_filter.2 ⟨hh, h9⟩))))]
      exact .inr (h4 h hh h9)

/-- Let `c` and `d` be two positions in the interior of the interval `[a, b]`, let `F` be a finite
set outside of the interval, and let `H` be a finite set without elements between `c` and `d`. There
is an order embedding that fixes `c`, `d` and the elements of `F` and maps the other elements of `H`
to positions outside of the interval. -/
theorem exists_shift_outer_pair {a b c d : ℚ} (hc : a < c ∧ c < b) (hd : a < d ∧ d < b)
    (hcd : c ≠ d) {F : Finset ℚ} (hF : IsOuter a b F) {H : Finset ℚ}
    (hH : ∀ h ∈ H, h ≤ min c d ∨ max c d ≤ h) :
    ∃ σ : ℚ ↪o ℚ, (∀ f ∈ F, σ f = f) ∧ σ c = c ∧ σ d = d ∧
      ∀ h ∈ H, h ≠ c → h ≠ d → σ h < a ∨ b < σ h := by
  rcases hcd.lt_or_gt with h | h
  · rw [min_eq_left h.le, max_eq_right h.le] at hH
    exact exists_shift_outer_pair_of_lt hc.1 h hd.2 hF hH
  · rw [min_eq_right h.le, max_eq_left h.le] at hH
    obtain ⟨σ, h1, h2, h3, h4⟩ := exists_shift_outer_pair_of_lt hd.1 h hc.2 hF hH
    exact ⟨σ, h1, h3, h2, fun x hx h5 h6 => h4 x hx h6 h5⟩

variable {e : ℝ} {S : System.{w} e} {a b : ℚ}

/-- Vectors with support in `{c, d}` and outside of the interval that are linearly independent over
the field of `{c}` are linearly independent over the field of every finite set `H` that does not
contain `d` and has no element between `c` and `d`. -/
theorem linearIndependent_supp_pair {c d : ℚ} (hc : a < c ∧ c < b) (hd : a < d ∧ d < b)
    (hcd : c ≠ d) {ι : Type*} {v : ι → S.L} (hv : ∀ k, v k ∈ S.sector a b {c, d})
    (h : LinearIndependent (S.sector a b {c}) v) {H : Finset ℚ}
    (hH : ∀ h ∈ H, h ≤ min c d ∨ max c d ≤ h) (hdH : d ∉ H) : LinearIndependent (S.supp H) v := by
  classical
  rw [linearIndependent_iff'] at h ⊢
  intro s g hg k hk
  obtain ⟨F, hF, hvF⟩ := exists_forall_mem_sector s fun k _ => hv k
  obtain ⟨σ, hσF, hσc, hσd, hσH⟩ := exists_shift_outer_pair hc hd hcd hF hH
  have h1 : ∀ k, S.shift σ (g k) ∈ S.sector a b {c} := fun k => by
    refine ⟨(H.erase c).map σ.toEmbedding, fun f hf => ?_, mem_supp_of_subset (fun f hf => ?_)
      (S.shift_mem_supp σ (g k).2)⟩
    · obtain ⟨h, hh, rfl⟩ := Finset.mem_map.1 hf
      obtain ⟨hhc, hh⟩ := Finset.mem_erase.1 hh
      exact hσH h hh hhc fun h0 => hdH (h0 ▸ hh)
    · obtain ⟨h, hh, rfl⟩ := Finset.mem_map.1 hf
      by_cases hhc : h = c
      · refine Finset.mem_union_left _ (Finset.mem_singleton.2 ?_)
        rw [hhc]
        exact hσc
      · exact Finset.mem_union_right _ (Finset.mem_map_of_mem _ (Finset.mem_erase.2 ⟨hhc, hh⟩))
  have h2 := h s (fun k => ⟨_, h1 k⟩) ?_ k hk
  · exact Subtype.ext ((map_eq_zero (S.shift σ)).1 (congrArg Subtype.val h2))
  · have h3 := congrArg (S.shift σ) hg
    rw [map_sum, map_zero] at h3
    rw [← h3]
    refine Finset.sum_congr rfl fun k hk => ?_
    change S.shift σ (g k) * v k = S.shift σ (g k * v k)
    rw [map_mul, shift_eq_self (hvF k hk) fun f hf => ?_]
    rcases Finset.mem_union.1 hf with hf | hf
    · rcases Finset.mem_insert.1 hf with rfl | hf
      · exact hσc
      · rwa [Finset.mem_singleton.1 hf]
    · exact hσF f hf

end P0160.System
