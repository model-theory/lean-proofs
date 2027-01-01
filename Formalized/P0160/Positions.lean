module

public import Formalized.P0160.Outer

/-!
# Fields that belong to sets of positions

Let `S` be a system and `[a, b]` an interval of rational numbers. For a finite set `J` of rational
numbers, `S.sector a b J` is the field of the elements with support in `J ∪ F`, for a finite set `F`
outside of the interval. For `J = ∅` this is the field of the elements with support outside of the
interval. These fields are as independent from each other as possible.

## Main definitions and results

* `P0160.System.sector`, and `P0160.System.isAlgClosed_sector`.
* `P0160.System.move i`: the shift that moves the position `0` to `i`.
* `P0160.System.exists_shift_outer`: a shift that fixes one position `i` of the interval and moves
  finitely many other positions out of the interval.
* `P0160.System.linearIndependent_supp`: elements of `S.sector a b {i}` that are linearly
  independent over `S.sector a b ∅` are linearly independent over the field of the elements with
  support in `H`, for every finite set `H` that does not contain `i`.
-/

@[expose] public section

open P0102 Function

universe w

namespace P0160.System

/-! ### Moving all positions except one out of the interval -/

theorem IsOuter.union {a b : ℚ} {F F' : Finset ℚ} (h : IsOuter a b F) (h' : IsOuter a b F') :
    IsOuter a b (F ∪ F') := fun f hf => (Finset.mem_union.1 hf).elim (h f) (h' f)

theorem isOuter_empty (a b : ℚ) : IsOuter a b ∅ := by simp [IsOuter]

theorem IsOuter.notMem {a b i : ℚ} (hi : a ≤ i ∧ i ≤ b) {F : Finset ℚ} (h : IsOuter a b F) :
    i ∉ F := fun hF => by rcases h i hF with h | h <;> linarith [hi.1, hi.2]

/-- Let `i` be a position in the interior of the interval `[a, b]`, let `F` be a finite set outside
of the interval, and let `H` be a finite set that does not contain `i`. There is an order embedding
that fixes `i` and the elements of `F` and maps `H` to a set outside of the interval. -/
theorem exists_shift_outer {a b i : ℚ} (hi : a < i ∧ i < b) {F : Finset ℚ} (hF : IsOuter a b F)
    {H : Finset ℚ} (hH : i ∉ H) :
    ∃ σ : ℚ ↪o ℚ, (∀ f ∈ F, σ f = f) ∧ σ i = i ∧ IsOuter a b (H.map σ.toEmbedding) := by
  classical
  -- the elements of `H` outside of the interval are not moved
  set F' := F ∪ H.filter fun h => h < a ∨ b < h with hF'
  have hF'o : IsOuter a b F' := hF.union fun h hh => (Finset.mem_filter.1 hh).2
  obtain ⟨a', ha', hFa⟩ := exists_left_gap F' a
  obtain ⟨b', hb', hFb⟩ := exists_right_gap F' b
  have hF'' : ∀ f ∈ F', f < a' ∨ b' < f := fun f hf => by
    rcases hF'o f hf with h | h
    · exact .inl ((hFa f hf).resolve_left (by linarith))
    · exact .inr ((hFb f hf).resolve_left (by linarith))
  have h1 : 0 < (a - a') / (i - a) := div_pos (by linarith) (by linarith [hi.1])
  have h2 : 0 < (b' - b) / (b - i) := div_pos (by linarith) (by linarith [hi.2])
  have h3 : (a - a') / (i - a) * (i - a) = a - a' := div_mul_cancel₀ _ (by linarith [hi.1])
  have h4 : (b' - b) / (b - i) * (b - i) = b' - b := div_mul_cancel₀ _ (by linarith [hi.2])
  set c := (a - a') / (i - a)
  set d := (b' - b) / (b - i)
  let g (h : ℚ) : ℚ := if h < i then a' + c * (h - a) else if h = i then i else b' - d * (b - h)
  have hg1 {h : ℚ} (hh : a ≤ h) (hhi : h < i) : g h = a' + c * (h - a) ∧ a' ≤ g h ∧ g h < a := by
    have : g h = a' + c * (h - a) := ite_eq_left hhi
    exact ⟨this, by rw [this]; nlinarith, by rw [this]; nlinarith⟩
  have hg2 : g i = i := by simp [g]
  have hg3 {h : ℚ} (hh : h ≤ b) (hhi : i < h) : g h = b' - d * (b - h) ∧ b < g h ∧ g h ≤ b' := by
    have : g h = b' - d * (b - h) := by simp [g, hhi.ne', hhi.le.not_gt]
    exact ⟨this, by rw [this]; nlinarith, by rw [this]; nlinarith⟩
  have hgm : StrictMonoOn g (Set.Icc a b) := by
    intro h hh h' hh' hlt
    rcases lt_trichotomy h i with h5 | rfl | h5
    · rcases lt_trichotomy h' i with h6 | rfl | h6
      · rw [(hg1 hh.1 h5).1, (hg1 hh'.1 h6).1]
        nlinarith
      · rw [hg2]
        linarith [(hg1 hh.1 h5).2.2, hi.1]
      · linarith [(hg1 hh.1 h5).2.2, (hg3 hh'.2 h6).2.1, hi.1, hi.2]
    · rw [hg2]
      linarith [(hg3 hh'.2 hlt).2.1, hi.2]
    · rw [(hg3 hh.2 h5).1, (hg3 hh'.2 (h5.trans hlt)).1]
      nlinarith
  set T := insert i (H.filter fun h => a ≤ h ∧ h ≤ b) with hT
  have hTab : ∀ t ∈ T, a ≤ t ∧ t ≤ b := fun t ht => by
    rcases Finset.mem_insert.1 ht with rfl | ht
    · exact ⟨hi.1.le, hi.2.le⟩
    · exact (Finset.mem_filter.1 ht).2
  obtain ⟨σ, hσF, hσT⟩ := exists_shift_of_gap hF'' (T := T)
    (fun t ht => ⟨by linarith [(hTab t ht).1], by linarith [(hTab t ht).2]⟩)
    (hgm.mono fun t ht => hTab t ht) fun t ht => by
      obtain ⟨h5, h6⟩ := hTab t ht
      rcases lt_trichotomy t i with h7 | rfl | h7
      · exact ⟨(hg1 h5 h7).2.1, by linarith [(hg1 h5 h7).2.2, hi.1, hi.2]⟩
      · rw [hg2]
        constructor <;> linarith [hi.1, hi.2]
      · exact ⟨by linarith [(hg3 h6 h7).2.1, hi.1, hi.2], (hg3 h6 h7).2.2⟩
  refine ⟨σ, fun f hf => hσF f (by simp [hF', hf]), by rw [hσT i (by simp [hT]), hg2], ?_⟩
  intro f hf
  obtain ⟨h, hh, rfl⟩ := Finset.mem_map.1 hf
  change σ h < a ∨ b < σ h
  by_cases h5 : a ≤ h ∧ h ≤ b
  · rw [hσT h (by simp [hT, hh, h5])]
    rcases lt_trichotomy h i with h7 | rfl | h7
    · exact .inl (hg1 h5.1 h7).2.2
    · exact absurd hh hH
    · exact .inr (hg3 h5.2 h7).2.1
  · have h6 : h < a ∨ b < h := by
      by_contra h7
      push Not at h7
      exact h5 h7
    rw [hσF h (by simp [hF', hh, h6])]
    exact h6

variable {e : ℝ} {S : System.{w} e} {a b : ℚ}

/-! ### The fields -/

variable (S a b) in
/-- The field of the elements with support in `J ∪ F`, for a finite set `F` outside of the interval
`[a, b]`. -/
def sector (J : Finset ℚ) : Subfield S.L where
  carrier := {c | ∃ F, IsOuter a b F ∧ c ∈ S.supp (J ∪ F)}
  zero_mem' := ⟨∅, isOuter_empty a b, zero_mem _⟩
  one_mem' := ⟨∅, isOuter_empty a b, one_mem _⟩
  add_mem' := by
    rintro x y ⟨F, hF, hx⟩ ⟨F', hF', hy⟩
    refine ⟨F ∪ F', hF.union hF', add_mem (mem_supp_of_subset ?_ hx) (mem_supp_of_subset ?_ hy)⟩
    · exact Finset.union_subset_union_right Finset.subset_union_left
    · exact Finset.union_subset_union_right Finset.subset_union_right
  mul_mem' := by
    rintro x y ⟨F, hF, hx⟩ ⟨F', hF', hy⟩
    refine ⟨F ∪ F', hF.union hF', mul_mem (mem_supp_of_subset ?_ hx) (mem_supp_of_subset ?_ hy)⟩
    · exact Finset.union_subset_union_right Finset.subset_union_left
    · exact Finset.union_subset_union_right Finset.subset_union_right
  neg_mem' := fun ⟨F, hF, hx⟩ => ⟨F, hF, neg_mem hx⟩
  inv_mem' := fun _ ⟨F, hF, hx⟩ => ⟨F, hF, inv_mem hx⟩

theorem mem_sector {J : Finset ℚ} {c : S.L} :
    c ∈ S.sector a b J ↔ ∃ F, IsOuter a b F ∧ c ∈ S.supp (J ∪ F) := Iff.rfl

theorem mem_sector_of_mem_supp {J : Finset ℚ} {c : S.L} (hc : c ∈ S.supp J) :
    c ∈ S.sector a b J := ⟨∅, isOuter_empty a b, by simpa using hc⟩

theorem mem_sector_empty {c : S.L} : c ∈ S.sector a b ∅ ↔ c ∈ S.outer a b := by
  simp [mem_sector, outer]

theorem sector_mono {J J' : Finset ℚ} (h : J ⊆ J') : S.sector a b J ≤ S.sector a b J' :=
  fun _ ⟨F, hF, hc⟩ => ⟨F, hF, mem_supp_of_subset (Finset.union_subset_union_left h) hc⟩

/-- Finitely many elements have a common support. -/
theorem exists_forall_mem_sector {ι : Type*} {J : Finset ℚ} {c : ι → S.L} (s : Finset ι)
    (hc : ∀ i ∈ s, c i ∈ S.sector a b J) :
    ∃ F, IsOuter a b F ∧ ∀ i ∈ s, c i ∈ S.supp (J ∪ F) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, isOuter_empty a b, by simp⟩
  | insert i s hi ih =>
    obtain ⟨F, hF, h⟩ := ih fun j hj => hc j (Finset.mem_insert_of_mem hj)
    obtain ⟨F', hF', h'⟩ := hc i (Finset.mem_insert_self i s)
    refine ⟨F ∪ F', hF.union hF', fun j hj => ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact mem_supp_of_subset (Finset.union_subset_union_right Finset.subset_union_right) h'
    · exact mem_supp_of_subset (Finset.union_subset_union_right Finset.subset_union_left) (h j hj)

theorem isAlgClosed_sector (hS : S.IsClosed) (J : Finset ℚ) : IsAlgClosed (S.sector a b J) := by
  refine .of_exists_root _ fun p hp hirr => ?_
  obtain ⟨F, hF, h⟩ := exists_forall_mem_sector p.support (c := fun n => (p.coeff n : S.L))
    (J := J) fun n _ => (p.coeff n).2
  have hle : S.supp (J ∪ F) ≤ S.sector a b J := fun c hc => ⟨F, hF, hc⟩
  have h1 : p ∈ Polynomial.lifts (Subfield.inclusion hle) := by
    refine (Polynomial.lifts_iff_coeff_lifts p).2 fun n => ?_
    by_cases hn : n ∈ p.support
    · exact ⟨⟨_, h n hn⟩, Subtype.ext rfl⟩
    · exact ⟨0, by simp [Polynomial.notMem_support_iff.1 hn]⟩
  obtain ⟨q, rfl⟩ := (Polynomial.mem_lifts p).1 h1
  have := hS (J ∪ F)
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root q fun h0 => by
    have := hirr.degree_pos
    rw [Polynomial.degree_map, h0] at this
    exact lt_irrefl _ this
  exact ⟨Subfield.inclusion hle x, hx.map _⟩

/-- An element that is algebraic over an algebraically closed subfield belongs to this subfield. -/
theorem mem_of_isAlgebraic {L : Type*} [Field L] {K : Subfield L} [IsAlgClosed K] {c : L}
    (hc : IsAlgebraic K c) : c ∈ K := by
  have h1 := IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hc.isIntegral)
  obtain ⟨d, rfl⟩ := minpoly.mem_range_of_degree_eq_one K c h1
  exact d.2

/-! ### Moving the position `0` -/

variable (S) in
/-- The shift that moves the position `0` to `i`. -/
def move (i : ℚ) : S.L →+* S.L := S.shift (OrderEmbedding.addRight i)

theorem shift_eq_move {σ : ℚ ↪o ℚ} {c : S.L} (hc : c ∈ S.supp {0}) :
    S.shift σ c = S.move (σ 0) c :=
  S.shift_congr hc (by simp)

theorem shift_move {σ : ℚ ↪o ℚ} {c : S.L} (hc : c ∈ S.supp {0}) (i : ℚ) :
    S.shift σ (S.move i c) = S.move (σ i) c := by
  rw [move, S.shift_shift]
  exact S.shift_congr hc (by simp)

theorem move_mem_supp {c : S.L} (hc : c ∈ S.supp {0}) (i : ℚ) : S.move i c ∈ S.supp {i} := by
  simpa [move] using S.shift_mem_supp (OrderEmbedding.addRight i) hc

theorem move_zero {c : S.L} (hc : c ∈ S.supp {0}) : S.move 0 c = c :=
  shift_eq_self hc (by simp)

/-! ### Linear independence -/

/-- Let `i` be a position in the interior of the interval, and let `H` be a finite set that does not
contain `i`. Elements of the field that belongs to `i` that are linearly independent over the field
that belongs to the positions outside of the interval are linearly independent over the field of the
elements with support in `H`. -/
theorem linearIndependent_supp {i : ℚ} (hi : a < i ∧ i < b) {ι : Type*} {v : ι → S.L}
    (hv : ∀ k, v k ∈ S.sector a b {i}) (h : LinearIndependent (S.sector a b ∅) v) {H : Finset ℚ}
    (hH : i ∉ H) : LinearIndependent (S.supp H) v := by
  rw [linearIndependent_iff'] at h ⊢
  intro s g hg k hk
  obtain ⟨F, hF, hvF⟩ := exists_forall_mem_sector s fun k _ => hv k
  obtain ⟨σ, hσF, hσi, hσH⟩ := exists_shift_outer hi hF hH
  have h1 : ∀ k, S.shift σ (g k) ∈ S.sector a b ∅ := fun k =>
    ⟨_, hσH, by simpa using S.shift_mem_supp σ (g k).2⟩
  have h2 := h s (fun k => ⟨_, h1 k⟩) ?_ k hk
  · exact Subtype.ext ((map_eq_zero (S.shift σ)).1 (congrArg Subtype.val h2))
  · have h3 := congrArg (S.shift σ) hg
    rw [map_sum, map_zero] at h3
    rw [← h3]
    refine Finset.sum_congr rfl fun k hk => ?_
    change S.shift σ (g k) * v k = S.shift σ (g k * v k)
    rw [map_mul, shift_eq_self (hvF k hk) fun f hf => ?_]
    rcases Finset.mem_union.1 hf with hf | hf
    · rwa [Finset.mem_singleton.1 hf]
    · exact hσF f hf

end P0160.System
