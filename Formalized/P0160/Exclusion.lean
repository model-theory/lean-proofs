module

public import Formalized.P0160.TrivialPlaces

/-!
# Places see few positions, relative to one position

Let `S` be a system and `(a, b)` an interval. In `Formalized.P0160.TrivialPlaces` we saw that a
place that is trivial on the outer field is trivial on one of the fields that belong to two disjoint
sets of positions. Here are two variants.

* `P0160.System.ae_isTrivial_insert_or`: the same holds relative to one position `c`: almost every
  place that is trivial on the field of `{c}` is trivial on the field of `{c} ∪ J` or on the field
  of `{c} ∪ J'`, for disjoint `J` and `J'`.
* `P0160.System.ae_isTrivial_of_pair`: if a place is trivial on the fields of `{p}` and of `{q}`,
  but not on the field of `{p, q}`, then it is trivial on the field of every finite set of positions
  that does not contain both `p` and `q` (almost everywhere).
-/

@[expose] public section

open P0102 MeasureTheory Function

universe w

namespace P0160.System

variable {e : ℝ} {S : System.{w} e} {a b : ℚ} [Countable S.L] (R : S.H.Repr)

/-- The largest or smallest position can be moved out of the interval. -/
theorem ae_not_isTrivial_erase_of_extreme {J J' : Finset ℚ} (hJ : ∀ p ∈ J ∪ J', a < p ∧ p < b)
    {h : ℚ} (hh : h ∈ J') (hhJ : h ∉ J) (hm : (∀ p ∈ J ∪ J', p ≤ h) ∨ ∀ p ∈ J ∪ J', h ≤ p) :
    ∀ᵐ w ∂R.ν, ¬ IsTrivial R a b J w → ¬ IsTrivial R a b J' w →
      ¬ IsTrivial R a b (J'.erase h) w := by
  classical
  have hhab := hJ h (Finset.mem_union_right _ hh)
  have hne {f : ℚ} (hf : f ∈ J ∪ J'.erase h) : f ≠ h := by
    rintro rfl
    rcases Finset.mem_union.1 hf with hf | hf
    exacts [hhJ hf, Finset.notMem_erase _ _ hf]
  have hsub : J ∪ J'.erase h ⊆ J ∪ J' :=
    Finset.union_subset_union_right (Finset.erase_subset _ _)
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
    have hc' : c ∈ S.supp ((J ∪ J'.erase h) ∪ F) :=
      mem_supp_of_subset (Finset.union_subset_union_left Finset.subset_union_left) hc
    have hd' : d ∈ S.supp (insert h ((J ∪ J'.erase h) ∪ F)) :=
      mem_supp_of_subset (fun f hf => by
        rcases Finset.mem_union.1 hf with hf | hf
        · by_cases hfh : f = h
          · simp [hfh]
          · simp [hf, hfh]
        · simp [hf]) hd
    have h1 : ∀ᵐ w ∂R.ν, lg R w c ≠ 0 → ∀ ε > 0, ∃ ρ : ℚ ↪o ℚ,
        (∀ f ∈ (J ∪ J'.erase h) ∪ F, ρ f = f) ∧ (ρ h < a ∨ b < ρ h) ∧
          |lg R w (S.shift ρ d) - lg R w d| < ε := by
      rcases hm with hm | hm
      · refine (ae_exists_shift_right R (u := b) hhab.2.le (fun f hf => ?_) hc' hd').mono
          fun w hw h0 ε hε => ?_
        · rcases Finset.mem_union.1 hf with hf | hf
          · exact .inl (lt_of_le_of_ne (hm f (hsub hf)) (hne hf))
          · exact (hF f hf).imp_left fun h2 => h2.trans hhab.1
        · obtain ⟨ρ, h2, h3, h4⟩ := hw h0 ε hε
          exact ⟨ρ, h2, .inr h3, h4⟩
      · refine (ae_exists_shift_left R (u := a) hhab.1.le (fun f hf => ?_) hc' hd').mono
          fun w hw h0 ε hε => ?_
        · rcases Finset.mem_union.1 hf with hf | hf
          · exact .inr (lt_of_le_of_ne (hm f (hsub hf)) (hne hf).symm)
          · exact (hF f hf).imp_right fun h2 => hhab.2.trans h2
        · obtain ⟨ρ, h2, h3, h4⟩ := hw h0 ε hε
          exact ⟨ρ, h2, .inl h3, h4⟩
    refine h1.mono fun w hw _ _ _ hcw hdw htriv => ?_
    obtain ⟨ρ, hρ, hρh, h2⟩ := hw hcw _ (abs_pos.2 hdw)
    have h3 : S.shift ρ d ∈ S.sector a b (J'.erase h) := by
      refine ⟨insert (ρ h) F, ?_, mem_supp_of_subset ?_ (S.shift_mem_supp ρ hd)⟩
      · intro f hf
        rcases Finset.mem_insert.1 hf with rfl | hf
        exacts [hρh, hF f hf]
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

/-- Almost every place that is trivial on the field of the position `c` is trivial on the field of
`{c} ∪ J` or on the field of `{c} ∪ J'`, if `J` and `J'` are disjoint. -/
theorem ae_isTrivial_insert_or {c : ℚ} (hc : a < c ∧ c < b) {J J' : Finset ℚ}
    (hJ : ∀ p ∈ J ∪ J', a < p ∧ p < b) (hcJ : c ∉ J ∪ J') (hdis : Disjoint J J') :
    ∀ᵐ w ∂R.ν, IsTrivial R a b {c} w →
      IsTrivial R a b (insert c J) w ∨ IsTrivial R a b (insert c J') w := by
  classical
  induction hn : (J ∪ J').card using Nat.strong_induction_on generalizing J J' with
  | _ n ih =>
    rcases J.eq_empty_or_nonempty with rfl | hJne
    · exact .of_forall fun w h => .inl h
    rcases J'.eq_empty_or_nonempty with rfl | hJ'ne
    · exact .of_forall fun w h => .inr h
    have hne : (J ∪ J').Nonempty := hJne.mono Finset.subset_union_left
    -- the position that can be moved out of the interval
    obtain ⟨h, hh, hm⟩ : ∃ h ∈ J ∪ J',
        (∀ p ∈ insert c (J ∪ J'), p ≤ h) ∨ ∀ p ∈ insert c (J ∪ J'), h ≤ p := by
      obtain ⟨h, hh, hmax⟩ := (J ∪ J').exists_max_image id hne
      by_cases hch : c ≤ h
      · exact ⟨h, hh, .inl (Finset.forall_mem_insert _ _ _ |>.2 ⟨hch, hmax⟩)⟩
      · obtain ⟨h', hh', hmin⟩ := (J ∪ J').exists_min_image id hne
        refine ⟨h', hh', .inr (Finset.forall_mem_insert _ _ _ |>.2 ⟨?_, hmin⟩)⟩
        exact (hmax h' hh').trans (not_le.1 hch).le
    have key {I I' : Finset ℚ} (hI : I ∪ I' = J ∪ J') (hd : Disjoint I I') (hhI : h ∈ I') :
        ∀ᵐ w ∂R.ν, IsTrivial R a b {c} w →
          IsTrivial R a b (insert c I) w ∨ IsTrivial R a b (insert c I') w := by
      have hhc : h ≠ c := by
        rintro rfl
        exact hcJ hh
      have hu : insert c I ∪ insert c I' = insert c (J ∪ J') := by
        rw [← hI]
        ext f
        simp only [Finset.mem_union, Finset.mem_insert]
        tauto
      have h1 := ae_not_isTrivial_erase_of_extreme (a := a) (b := b) R (J := insert c I)
        (J' := insert c I') (h := h) (by
          rw [hu]
          exact Finset.forall_mem_insert _ _ _ |>.2 ⟨hc, hJ⟩)
        (Finset.mem_insert_of_mem hhI)
        (by
          rw [Finset.mem_insert, not_or]
          exact ⟨hhc, fun h0 => Finset.disjoint_left.1 hd h0 hhI⟩)
        (by rwa [hu])
      have hsub : I ∪ I'.erase h ⊆ (J ∪ J').erase h := by
        rw [← hI]
        exact Finset.union_subset
          (fun f hf => Finset.mem_erase.2
            ⟨fun h0 => Finset.disjoint_left.1 hd hf (h0 ▸ hhI), Finset.mem_union_left _ hf⟩)
          (Finset.erase_subset_erase _ Finset.subset_union_right)
      have h2 := ih (I ∪ I'.erase h).card (by
          rw [← hn]
          exact (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem hh))
        (J := I) (J' := I'.erase h) (fun p hp => hJ p (Finset.mem_of_mem_erase (hsub hp)))
        (fun h0 => hcJ (Finset.mem_of_mem_erase (hsub h0)))
        (hd.mono_right (Finset.erase_subset _ _)) rfl
      filter_upwards [h1, h2] with w h3 h4 h5
      by_contra h6
      push Not at h6
      rcases h4 h5 with h7 | h7
      · exact h6.1 h7
      · refine h3 h6.1 h6.2 ?_
        rwa [Finset.erase_insert_of_ne hhc.symm]
    rcases Finset.mem_union.1 hh with hhJ | hhJ
    · exact (key (Finset.union_comm _ _) hdis.symm hhJ).mono fun w hw h => (hw h).symm
    · exact key rfl hdis hhJ

/-- If a place is trivial on the fields of the positions `p` and `q`, but not on the field of
`{p, q}`, then it is trivial on the field of every finite set of positions that does not contain
both of them (almost everywhere). -/
theorem ae_isTrivial_of_pair {p q : ℚ} (hp : a < p ∧ p < b) (hq : a < q ∧ q < b) (hpq : p ≠ q)
    {J : Finset ℚ} (hJ : ∀ i ∈ J, a < i ∧ i < b) (hpqJ : ¬ (p ∈ J ∧ q ∈ J)) :
    ∀ᵐ w ∂R.ν, IsTrivial R a b {p} w → IsTrivial R a b {q} w → ¬ IsTrivial R a b {p, q} w →
      IsTrivial R a b J w := by
  classical
  have key {p q : ℚ} (hp : a < p ∧ p < b) (hq : a < q ∧ q < b) (hpq : p ≠ q) (hpJ : p ∈ J)
      (hqJ : q ∉ J) : ∀ᵐ w ∂R.ν, IsTrivial R a b {p} w → ¬ IsTrivial R a b {p, q} w →
        IsTrivial R a b J w := by
    have h1 := ae_isTrivial_insert_or (a := a) (b := b) R (c := p) hp (J := {q})
      (J' := J.erase p) (fun i hi => by
        rcases Finset.mem_union.1 hi with hi | hi
        · rwa [Finset.mem_singleton.1 hi]
        · exact hJ i (Finset.mem_of_mem_erase hi)) (by simp [hpq])
      (by simp [hqJ])
    refine h1.mono fun w hw h h' => ?_
    have h2 := (hw h).resolve_left h'
    rwa [Finset.insert_erase hpJ] at h2
  by_cases hpJ : p ∈ J
  · exact (key hp hq hpq hpJ fun h => hpqJ ⟨hpJ, h⟩).mono fun w hw h _ h' => hw h h'
  by_cases hqJ : q ∈ J
  · refine (key hq hp hpq.symm hqJ hpJ).mono fun w hw _ h h' => hw h ?_
    rwa [Finset.pair_comm]
  refine (ae_isTrivial_or_isTrivial (a := a) (b := b) R (J := {p, q}) (J' := J) (fun i hi => ?_)
    (by simp [hpJ, hqJ])).mono fun w hw h _ h' =>
      (hw (h.mono (Finset.empty_subset _))).resolve_left h'
  rcases Finset.mem_union.1 hi with hi | hi
  · rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hp
    · rwa [Finset.mem_singleton.1 hi]
  · exact hJ i hi

end P0160.System
