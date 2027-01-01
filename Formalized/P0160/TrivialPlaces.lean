module

public import Formalized.P0160.Positions
public import Formalized.P0160.Upper

/-!
# Places that are trivial on the outer field

Let `S` be a system, `[a, b]` an interval and `K` the field of the elements with support outside of
the interval. We consider the places that are trivial on `K`. They see very few positions: for two
disjoint finite sets `J` and `J'` of positions almost every such place is trivial on the field that
belongs to `J` or on the field that belongs to `J'` (`P0160.System.ae_isTrivial_or_isTrivial`).
-/

@[expose] public section

open P0102 MeasureTheory Function

universe w

namespace P0160.System

variable {e : ℝ} {S : System.{w} e} {a b : ℚ}

/-- The place `w` is trivial on the field that belongs to the positions in `J`. -/
def IsTrivial (R : S.H.Repr) (a b : ℚ) (J : Finset ℚ) (w : R.Ω) : Prop :=
  ∀ c ∈ S.sector a b J, lg R w c = 0

theorem IsTrivial.mono {R : S.H.Repr} {J J' : Finset ℚ} (h : J ⊆ J') {w : R.Ω}
    (hw : IsTrivial R a b J' w) : IsTrivial R a b J w := fun c hc => hw c (sector_mono h hc)

/-- Places that are trivial on a field of the system are not Archimedean. -/
theorem IsTrivial.isNonarchimedean {R : S.H.Repr} {J : Finset ℚ} {w : R.Ω}
    (hw : IsTrivial R a b J w) : IsNonarchimedean (R.abv w) := by
  by_contra h
  have h1 := hw 2 (ofNat_mem _ 2)
  rw [lg_two_of_archimedean R h] at h1
  exact (Real.log_pos one_lt_two).ne' h1

theorem IsTrivial.abv_eq_one {R : S.H.Repr} {J : Finset ℚ} {w : R.Ω} (hw : IsTrivial R a b J w)
    {c : S.L} (hc : c ∈ S.sector a b J) (h0 : c ≠ 0) : R.abv w c = 1 := by
  rw [← exp_lg R w h0, hw c hc, Real.exp_zero]

theorem IsTrivial.abv_le_one {R : S.H.Repr} {J : Finset ℚ} {w : R.Ω} (hw : IsTrivial R a b J w)
    {c : S.L} (hc : c ∈ S.sector a b J) : R.abv w c ≤ 1 := by
  by_cases h0 : c = 0
  · rw [h0, map_zero]
    exact zero_le_one
  · exact (hw.abv_eq_one hc h0).le

section Disjoint

variable [Countable S.L] (R : S.H.Repr)

/-- The largest position can be moved out of the interval. -/
theorem ae_not_isTrivial_erase {J J' : Finset ℚ} (hJ : ∀ p ∈ J ∪ J', a < p ∧ p < b)
    (hdis : Disjoint J J') {h : ℚ} (hh : h ∈ J') (hmax : ∀ p ∈ J ∪ J', p ≤ h) :
    ∀ᵐ w ∂R.ν, ¬ IsTrivial R a b J w → ¬ IsTrivial R a b J' w →
      ¬ IsTrivial R a b (J'.erase h) w := by
  classical
  have key (c d : S.L) (F : Finset ℚ) : ∀ᵐ w ∂R.ν, IsOuter a b F → c ∈ S.supp (J ∪ F) →
      d ∈ S.supp (J' ∪ F) → lg R w c ≠ 0 → lg R w d ≠ 0 →
        ¬ IsTrivial R a b (J'.erase h) w := by
    by_cases hF : IsOuter a b F
    swap
    · exact .of_forall fun w h => absurd h hF
    by_cases hc : c ∈ S.supp (J ∪ F)
    swap
    · exact .of_forall fun w _ h => absurd h hc
    by_cases hd : d ∈ S.supp (J' ∪ F)
    swap
    · exact .of_forall fun w _ _ h => absurd h hd
    have hhb := (hJ h (Finset.mem_union_right _ hh)).2
    have h1 := ae_exists_shift_right R (F := (J ∪ J'.erase h) ∪ F) (i := h) (u := b) (c := c)
      (z := d) hhb.le (fun f hf => by
        rcases Finset.mem_union.1 hf with hf | hf
        · refine .inl (lt_of_le_of_ne (hmax f ?_) ?_)
          · exact Finset.union_subset_union_right (Finset.erase_subset _ _) hf
          · rintro rfl
            rcases Finset.mem_union.1 hf with hf | hf
            · exact Finset.disjoint_left.1 hdis hf hh
            · exact Finset.notMem_erase _ _ hf
        · refine (hF f hf).imp_left fun h2 => ?_
          exact h2.trans (hJ h (Finset.mem_union_right _ hh)).1)
      (mem_supp_of_subset (Finset.union_subset_union_left Finset.subset_union_left) hc)
      (mem_supp_of_subset (fun f hf => by
        rcases Finset.mem_union.1 hf with hf | hf
        · by_cases hfh : f = h
          · simp [hfh]
          · simp [hf, hfh]
        · simp [hf]) hd)
    refine h1.mono fun w hw _ _ _ hcw hdw htriv => ?_
    obtain ⟨ρ, hρ, hρh, h2⟩ := hw hcw _ (abs_pos.2 hdw)
    have h3 : S.shift ρ d ∈ S.sector a b (J'.erase h) := by
      refine ⟨insert (ρ h) F, ?_, mem_supp_of_subset ?_ (S.shift_mem_supp ρ hd)⟩
      · intro f hf
        rcases Finset.mem_insert.1 hf with rfl | hf
        exacts [.inr hρh, hF f hf]
      · intro f hf
        obtain ⟨g, hg, rfl⟩ := Finset.mem_map.1 hf
        change ρ g ∈ _
        by_cases hgh : g = h
        · simp [hgh]
        · rw [hρ g (by
            rcases Finset.mem_union.1 hg with hg | hg
            · simp [hg, hgh]
            · simp [hg])]
          rcases Finset.mem_union.1 hg with hg | hg
          · simp [hg, hgh]
          · simp [hg]
    rw [htriv _ h3, zero_sub, abs_neg] at h2
    exact lt_irrefl _ h2
  have h1 : ∀ᵐ w ∂R.ν, ∀ c d : S.L, ∀ F, IsOuter a b F → c ∈ S.supp (J ∪ F) →
      d ∈ S.supp (J' ∪ F) → lg R w c ≠ 0 → lg R w d ≠ 0 →
        ¬ IsTrivial R a b (J'.erase h) w := by
    simp only [ae_all_iff]
    exact fun c d F => by simpa only [ae_all_iff] using key c d F
  refine h1.mono fun w hw hJw hJ'w => ?_
  simp only [IsTrivial, not_forall] at hJw hJ'w
  obtain ⟨c, ⟨F, hF, hc⟩, hcw⟩ := hJw
  obtain ⟨d, ⟨F', hF', hd⟩, hdw⟩ := hJ'w
  exact hw c d (F ∪ F') (hF.union hF')
    (mem_supp_of_subset (Finset.union_subset_union_right Finset.subset_union_left) hc)
    (mem_supp_of_subset (Finset.union_subset_union_right Finset.subset_union_right) hd) hcw hdw

/-- Almost every place that is trivial on the outer field is trivial on one of the fields that
belong to two disjoint sets of positions. -/
theorem ae_isTrivial_or_isTrivial {J J' : Finset ℚ} (hJ : ∀ p ∈ J ∪ J', a < p ∧ p < b)
    (hdis : Disjoint J J') : ∀ᵐ w ∂R.ν, IsTrivial R a b ∅ w →
      IsTrivial R a b J w ∨ IsTrivial R a b J' w := by
  classical
  induction hn : (J ∪ J').card using Nat.strong_induction_on generalizing J J' with
  | _ n ih =>
    rcases J.eq_empty_or_nonempty with rfl | hJne
    · exact .of_forall fun w h => .inl h
    rcases J'.eq_empty_or_nonempty with rfl | hJ'ne
    · exact .of_forall fun w h => .inr h
    obtain ⟨h, hh, hmax⟩ := (J ∪ J').exists_max_image id (hJne.mono Finset.subset_union_left)
    -- the largest position belongs to one of the two sets
    have key {I I' : Finset ℚ} (hI : ∀ p ∈ I ∪ I', a < p ∧ p < b) (hd : Disjoint I I')
        (hc : (I ∪ I').card = n) (hhI : h ∈ I') (hm : ∀ p ∈ I ∪ I', p ≤ h) :
        ∀ᵐ w ∂R.ν, IsTrivial R a b ∅ w → IsTrivial R a b I w ∨ IsTrivial R a b I' w := by
      have h1 := ae_not_isTrivial_erase R hI hd hhI hm
      have hsub : I ∪ I'.erase h ⊆ (I ∪ I').erase h := Finset.union_subset
        (fun f hf => Finset.mem_erase.2
          ⟨fun h0 => Finset.disjoint_left.1 hd hf (h0 ▸ hhI), Finset.mem_union_left _ hf⟩)
        (Finset.erase_subset_erase _ Finset.subset_union_right)
      have h2 := ih (I ∪ I'.erase h).card (by
          rw [← hc]
          exact (Finset.card_le_card hsub).trans_lt
            (Finset.card_erase_lt_of_mem (Finset.mem_union_right _ hhI)))
        (J := I) (J' := I'.erase h) (fun p hp => hI p (Finset.mem_of_mem_erase (hsub hp)))
        (hd.mono_right (Finset.erase_subset _ _)) rfl
      filter_upwards [h1, h2] with w h3 h4 h5
      by_contra h6
      push Not at h6
      rcases h4 h5 with h7 | h7
      exacts [h6.1 h7, h3 h6.1 h6.2 h7]
    rcases Finset.mem_union.1 hh with hhJ | hhJ
    · have h1 := key (I := J') (I' := J) (by rwa [Finset.union_comm]) hdis.symm
        (by rwa [Finset.union_comm]) hhJ (by rwa [Finset.union_comm])
      exact h1.mono fun w hw h => (hw h).symm
    · exact key hJ hdis hn hhJ hmax

end Disjoint

/-- The places that are trivial on the field of finitely many positions form a measurable set. -/
theorem measurableSet_isTrivial [Countable S.L] (R : S.H.Repr) (J : Finset ℚ) :
    MeasurableSet {w | IsTrivial R a b J w} := by
  have h1 : {w | IsTrivial R a b J w} = ⋂ c : S.sector a b J, {w | lg R w c = 0} := by
    ext w
    simp [IsTrivial]
  rw [h1]
  exact MeasurableSet.iInter fun c => measurable_lg R _ (measurableSet_singleton 0)

end P0160.System
