module

public import Formalized.P0160.Exclusion
public import Formalized.P0160.PointLocal

/-!
# Points of a family that are close to each other

Let `Y` be a family of points of a plane curve in a system (`P0160.System.CurveFamily`). We consider
places `w` that are trivial on the field of the position `0`. Suppose that two points of the family
in different positions `p` and `q` have a distance less than `1` at `w`. Then almost always `w` is
trivial on the field of `{0} ∪ J` for every finite set `J` of positions that does not contain both
`p` and `q` (`P0160.System.CurveFamily.ae_isTrivial_of_ptDist_lt_one`).
-/

@[expose] public section

open MvPolynomial P0102 MeasureTheory Function

universe w

namespace P0160.System.CurveFamily

variable {e : ℝ} {S : System.{w} e} {a b : ℚ} {ρ : Type} (Y : CurveFamily S a b ρ)

theorem not_isTrivial_of_ptDist_lt_one (h0 : a < 0 ∧ 0 < b) {R : S.H.Repr} {x y : ℚ × ρ}
    (hx : Good a b x) (hy : Good a b y) (hxy : x.1 ≠ y.1) {w : R.Ω}
    (h : ptDist R (Y.pt x) (Y.pt y) w < 1) : ¬ IsTrivial R a b {0, x.1, y.1} w := fun hw => by
  have h1 := hw.abv_eq_one (c := Y.pt x 0 - Y.pt y 0)
    (sub_mem (sector_mono (by simp [Finset.insert_subset_iff]) (Y.pt_mem_sector hx 0))
      (sector_mono (by simp [Finset.insert_subset_iff]) (Y.pt_mem_sector hy 0)))
    (sub_ne_zero.2 (Y.pt_ne h0 hx hy hxy))
  exact ((ptDist_lt_one_iff R).1 h 0).ne h1

variable [Countable S.L] (R : S.H.Repr)

/-- A place for which the points `x` and `y` are close to each other is trivial on the field of
`{0} ∪ J`, if the position of `y` does not belong to `J`. -/
theorem ae_isTrivial_aux (h0 : a < 0 ∧ 0 < b) {x y : ℚ × ρ} (hx : Good a b x) (hy : Good a b y)
    (hxy : x.1 ≠ y.1) {J : Finset ℚ} (hJ : ∀ i ∈ J, a < i ∧ i < b) (h0J : 0 ∉ J) (hyJ : y.1 ∉ J) :
    ∀ᵐ w ∂R.ν, IsTrivial R a b {0} w → ptDist R (Y.pt x) (Y.pt y) w < 1 →
      IsTrivial R a b (insert 0 J) w := by
  classical
  by_cases hxJ : x.1 ∈ J
  swap
  · have h1 := ae_isTrivial_insert_or R (c := 0) h0 (J := {x.1, y.1}) (J' := J)
      (fun i hi => by
        rcases Finset.mem_union.1 hi with hi | hi
        · rcases Finset.mem_insert.1 hi with rfl | hi
          · exact hx.1
          · rw [Finset.mem_singleton.1 hi]
            exact hy.1
        · exact hJ i hi)
      (by simp [h0J, hx.2.symm, hy.2.symm])
      (by simp [hxJ, hyJ])
    exact h1.mono fun w hw h h' =>
      (hw h).resolve_left (Y.not_isTrivial_of_ptDist_lt_one h0 hx hy hxy h')
  -- replace the position of `y` by other positions that do not belong to `J`
  have key (c : S.L) (F : Finset ℚ) : ∀ᵐ w ∂R.ν, IsOuter a b F → Y.F ⊆ F →
      c ∈ S.supp (insert 0 J ∪ F) → IsTrivial R a b {0} w → ptDist R (Y.pt x) (Y.pt y) w < 1 →
        lg R w c = 0 := by
    by_cases hF : IsOuter a b F
    swap
    · exact .of_forall fun w h => absurd h hF
    by_cases hYF : Y.F ⊆ F
    swap
    · exact .of_forall fun w _ h => absurd h hYF
    by_cases hc : c ∈ S.supp (insert 0 J ∪ F)
    swap
    · exact .of_forall fun w _ _ h => absurd h hc
    obtain ⟨v, hv, hvJ⟩ := exists_right_gap (insert b (insert 0 J)) y.1
    have hvb : v < b := (hvJ b (by simp)).resolve_left (by linarith [hy.1.2])
    obtain ⟨t, ht0, ht, htv⟩ := exists_strictMono_seq le_rfl hv
    have hy0J : y.1 ∉ insert 0 J := by simp [hyJ, hy.2]
    have h1 := ae_exists_shift_near R (F := insert 0 J ∪ F) (a := y.1) (b := v) (t := t) (c := c)
      (fun f hf => by
        rcases Finset.mem_union.1 hf with hf | hf
        · refine (hvJ f (Finset.mem_insert_of_mem hf)).imp_left fun h => lt_of_le_of_ne h ?_
          rintro rfl
          exact hy0J hf
        · exact (hF f hf).imp (fun h => h.trans hy.1.1) fun h => hvb.trans h)
      (fun l => by
        rcases l with _ | l
        · rw [ht0]
          exact ⟨le_rfl, hv.le⟩
        · exact ⟨(htv l).1.le, (htv l).2.le⟩)
      (.inl ht) hc (z := fun k => Y.pt x k - Y.pt y k) fun k => by
        refine sub_mem (mem_supp_of_subset ?_ (Y.pt_mem hx.1 hx.2 k))
          (mem_supp_of_subset ?_ (Y.pt_mem hy.1 hy.2 k))
        · intro f hf
          simp only [Finset.mem_insert, Finset.mem_union] at hf ⊢
          rcases hf with rfl | rfl | hf
          exacts [by simp, .inr (.inl (.inr hxJ)), .inr (.inr (hYF hf))]
        · intro f hf
          simp only [Finset.mem_insert, Finset.mem_union] at hf ⊢
          rcases hf with rfl | rfl | hf
          exacts [by simp, .inl ht0.symm, .inr (.inr (hYF hf))]
    have hgood (l : ℕ) : (a < t (l + 1) ∧ t (l + 1) < b) ∧ t (l + 1) ≠ 0 := by
      refine ⟨⟨hy.1.1.trans (htv l).1, (htv l).2.trans hvb⟩, fun h => ?_⟩
      have h2 := htv l
      rw [h] at h2
      rcases hvJ 0 (by simp) with h3 | h3 <;> linarith [h2.1, h2.2]
    have h2 : ∀ᵐ w ∂R.ν, ∀ l : ℕ, IsTrivial R a b {0} w →
        IsTrivial R a b (insert 0 {y.1, t (l + 1)}) w ∨ IsTrivial R a b (insert 0 J) w := by
      refine ae_all_iff.2 fun l => ae_isTrivial_insert_or R h0 (fun i hi => ?_) ?_ ?_
      · rcases Finset.mem_union.1 hi with hi | hi
        · rcases Finset.mem_insert.1 hi with rfl | hi
          · exact hy.1
          · rw [Finset.mem_singleton.1 hi]
            exact (hgood l).1
        · exact hJ i hi
      · simp [h0J, hy.2.symm, (hgood l).2.symm]
      · simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
        refine ⟨hyJ, fun h => ?_⟩
        rcases hvJ (t (l + 1)) (by simp [h]) with h | h <;> linarith [(htv l).1, (htv l).2]
    filter_upwards [h1, h2] with w hw1 hw2 _ _ _ htriv hd
    by_contra hcw
    have hna := htriv.isNonarchimedean
    rw [ptDist_lt_one_iff] at hd
    obtain ⟨ε, hε, hεz⟩ : ∃ ε > 0, ∀ k, Y.pt x k - Y.pt y k ≠ 0 →
        lg R w (Y.pt x k - Y.pt y k) + ε ≤ 0 := by
      have h3 (k : Fin 2) : ∃ ε > 0, Y.pt x k - Y.pt y k ≠ 0 →
          lg R w (Y.pt x k - Y.pt y k) + ε ≤ 0 := by
        by_cases h4 : Y.pt x k - Y.pt y k = 0
        · exact ⟨1, one_pos, fun h => absurd h4 h⟩
        · have := Real.log_neg ((R.abv w).pos h4) (hd k)
          exact ⟨-lg R w (Y.pt x k - Y.pt y k), neg_pos.2 this, fun _ => by linarith⟩
      choose ε hε h using h3
      refine ⟨min (ε 0) (ε 1), lt_min (hε 0) (hε 1), fun k hk => ?_⟩
      have : min (ε 0) (ε 1) ≤ ε k := by
        fin_cases k
        exacts [min_le_left _ _, min_le_right _ _]
      linarith [h k hk]
    obtain ⟨l, σ, hσ, hσy, h5⟩ := hw1 hcw ε hε
    rw [ht0] at hσy
    have hgood' : Good a b (t (l + 1), y.2) := hgood l
    have h6 : ptDist R (Y.pt x) (Y.pt (t (l + 1), y.2)) w < 1 := by
      rw [ptDist_lt_one_iff]
      intro k
      have h7 := h5 k
      have hσF : ∀ f ∈ Y.F, σ f = f := fun f hf => hσ f (Finset.mem_union_right _ (hYF hf))
      have hσ0 : σ 0 = 0 := hσ 0 (by simp)
      have hσx : σ x.1 = x.1 := hσ x.1 (by simp [hxJ])
      have h8 : S.shift σ (Y.pt x k - Y.pt y k) = Y.pt x k - Y.pt (t (l + 1), y.2) k := by
        rw [map_sub, Y.shift_pt hσF hσ0 hx.1 hx.2 (by rw [hσx]; exact hx.1),
          Y.shift_pt hσF hσ0 hy.1 hy.2 (by rw [hσy]; exact hgood'.1), hσx, hσy]
      rw [h8] at h7
      by_cases h9 : Y.pt x k - Y.pt y k = 0
      · rw [← h8, h9, map_zero, map_zero]
        exact one_pos
      · have h10 := hεz k h9
        have h11 : lg R w (Y.pt x k - Y.pt (t (l + 1), y.2) k) < 0 := by
          linarith [(abs_lt.1 h7).2]
        by_contra h12
        exact h11.not_ge (Real.log_nonneg (not_lt.1 h12))
    have h7 : ptDist R (Y.pt y) (Y.pt (t (l + 1), y.2)) w < 1 := by
      refine ptDist_lt_one_trans R hna ?_ h6
      rw [ptDist_comm, ptDist_lt_one_iff]
      exact hd
    rcases hw2 l htriv with h8 | h8
    · exact Y.not_isTrivial_of_ptDist_lt_one h0 hy hgood' (htv l).1.ne h7 h8
    · exact hcw (h8 c ⟨F, hF, hc⟩)
  have h1 : ∀ᵐ w ∂R.ν, ∀ (c : S.L) (F : Finset ℚ), IsOuter a b F → Y.F ⊆ F →
      c ∈ S.supp (insert 0 J ∪ F) → IsTrivial R a b {0} w →
        ptDist R (Y.pt x) (Y.pt y) w < 1 → lg R w c = 0 :=
    ae_all_iff.2 fun c => ae_all_iff.2 fun F => key c F
  exact h1.mono fun w hw h h' c ⟨F, hF, hc⟩ => hw c (F ∪ Y.F) (hF.union Y.isOuter)
    Finset.subset_union_right (mem_supp_of_subset
      (Finset.union_subset_union_right Finset.subset_union_left) hc) h h'

/-- Almost every place that is trivial on the field of the position `0` and for which the points `x`
and `y` are close to each other is trivial on the field of `{0} ∪ J`, for every finite set `J` of
positions that does not contain both positions. -/
theorem ae_isTrivial_of_ptDist_lt_one [Countable ρ] (h0 : a < 0 ∧ 0 < b) : ∀ᵐ w ∂R.ν,
    IsTrivial R a b {0} w → ∀ x y : ℚ × ρ, Good a b x → Good a b y → x.1 ≠ y.1 →
      ptDist R (Y.pt x) (Y.pt y) w < 1 → ∀ J : Finset ℚ, (∀ i ∈ J, a < i ∧ i < b) →
        ¬ (x.1 ∈ J ∧ y.1 ∈ J) → IsTrivial R a b (insert 0 J) w := by
  classical
  have key (x y : ℚ × ρ) (J : Finset ℚ) : ∀ᵐ w ∂R.ν, Good a b x → Good a b y → x.1 ≠ y.1 →
      (∀ i ∈ J, a < i ∧ i < b) → ¬ (x.1 ∈ J ∧ y.1 ∈ J) → IsTrivial R a b {0} w →
        ptDist R (Y.pt x) (Y.pt y) w < 1 → IsTrivial R a b (insert 0 J) w := by
    by_cases hx : Good a b x
    swap
    · exact .of_forall fun w h => absurd h hx
    by_cases hy : Good a b y
    swap
    · exact .of_forall fun w _ h => absurd h hy
    by_cases hxy : x.1 = y.1
    · exact .of_forall fun w _ _ h => absurd hxy h
    by_cases hJ : ∀ i ∈ J, a < i ∧ i < b
    swap
    · exact .of_forall fun w _ _ _ h => absurd h hJ
    -- the position `0` may be removed from `J`
    have hJ' : ∀ i ∈ J.erase 0, a < i ∧ i < b := fun i hi => hJ i (Finset.mem_of_mem_erase hi)
    have h1 : insert 0 J = insert 0 (J.erase 0) := by
      ext f
      simp only [Finset.mem_insert, Finset.mem_erase]
      tauto
    rw [h1]
    by_cases hxJ : x.1 ∈ J
    · by_cases hyJ : y.1 ∈ J
      · exact .of_forall fun w _ _ _ _ h => absurd ⟨hxJ, hyJ⟩ h
      · exact (Y.ae_isTrivial_aux R h0 hx hy hxy hJ' (by simp) fun h =>
          hyJ (Finset.mem_of_mem_erase h)).mono fun w hw _ _ _ _ _ => hw
    · refine (Y.ae_isTrivial_aux R h0 hy hx (Ne.symm hxy) hJ' (by simp) fun h =>
        hxJ (Finset.mem_of_mem_erase h)).mono fun w hw _ _ _ _ _ h h' => hw h ?_
      rwa [ptDist_comm]
  have h1 : ∀ᵐ w ∂R.ν, ∀ (x y : ℚ × ρ) (J : Finset ℚ), Good a b x → Good a b y → x.1 ≠ y.1 →
      (∀ i ∈ J, a < i ∧ i < b) → ¬ (x.1 ∈ J ∧ y.1 ∈ J) → IsTrivial R a b {0} w →
        ptDist R (Y.pt x) (Y.pt y) w < 1 → IsTrivial R a b (insert 0 J) w :=
    ae_all_iff.2 fun x => ae_all_iff.2 fun y => ae_all_iff.2 fun J => key x y J
  exact h1.mono fun w hw h x y hx hy hxy h' J hJ hJ' => hw x y J hx hy hxy hJ hJ' h h'

end P0160.System.CurveFamily
