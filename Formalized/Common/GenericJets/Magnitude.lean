module

public import Formalized.Common.GenericJets.Internal

/-!
# Differences with independent orders of magnitude

An infinite internal set `E` of hyperreal numbers contains for every `s` pairs of elements
`a i > b i`, `i < s`, such that the differences `a i - b i` have independent orders of magnitude
over the real numbers. This follows by saturation from a statement on finite sets
(`exists_difference_independent`): if a finite set has many elements, then for given positive
numbers `d i` it has a difference that is independent of them up to a given bound.
-/

@[expose] public section

open Set

namespace GenericJets

/-- If all positive differences of a finite set `S` in an ordered field lie in the union of the
intervals `[e / n, e * n]`, `e ∈ T`, then `S` has at most `(n ^ 2 + 1) ^ #T` elements. -/
theorem card_le_of_differences {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (n : ℕ) (hn : 1 ≤ n) (T : Finset K) :
    (∀ e ∈ T, 0 < e) → ∀ S : Finset K,
      (∀ a ∈ S, ∀ b ∈ S, b < a → ∃ e ∈ T, e / n ≤ a - b ∧ a - b ≤ e * n) →
      S.card ≤ (n ^ 2 + 1) ^ T.card := by
  classical
  have hn0 : (0 : K) < n := by exact_mod_cast hn
  induction T using Finset.induction_on_max with
  | empty =>
    intro _ S h
    simp only [Finset.card_empty, pow_zero]
    refine Finset.card_le_one.2 fun a ha b hb ↦ ?_
    by_contra hab
    rcases lt_or_gt_of_ne hab with h1 | h1
    · obtain ⟨e, he, _⟩ := h b hb a ha h1; simp at he
    · obtain ⟨e, he, _⟩ := h a ha b hb h1; simp at he
  | insert e T hmax ih =>
    intro hpos S h
    have he0 : 0 < e := hpos e (Finset.mem_insert_self _ _)
    have hen : 0 < e / n := div_pos he0 hn0
    have heT : e ∉ T := fun he ↦ lt_irrefl _ (hmax e he)
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp
    set s₀ := S.min' hS with hs₀
    -- number of multiples `t * (e / n)`, `1 ≤ t ≤ n ^ 2`, below `s - s₀`
    let φ : K → ℕ := fun s ↦
      ((Finset.Icc 1 (n ^ 2)).filter fun t : ℕ ↦ (t : K) * (e / n) ≤ s - s₀).card
    have hφ : ∀ s ∈ S, φ s ∈ Finset.range (n ^ 2 + 1) := by
      intro s _
      refine Finset.mem_range.2 (Nat.lt_succ_of_le ?_)
      calc φ s ≤ (Finset.Icc 1 (n ^ 2)).card := Finset.card_filter_le _ _
        _ = n ^ 2 := by simp
    have hfib : ∀ i ∈ Finset.range (n ^ 2 + 1),
        (S.filter fun s ↦ φ s = i).card ≤ (n ^ 2 + 1) ^ T.card := by
      intro i _
      refine ih (fun x hx ↦ hpos x (Finset.mem_insert_of_mem hx)) _ ?_
      intro a ha b hb hba
      obtain ⟨haS, hai⟩ := Finset.mem_filter.1 ha
      obtain ⟨hbS, hbi⟩ := Finset.mem_filter.1 hb
      obtain ⟨x, hx, hx1, hx2⟩ := h a haS b hbS hba
      rcases Finset.mem_insert.1 hx with rfl | hxT
      · exfalso
        -- `a - b ≥ e / n`: then a multiple of `e / n` lies in `(b - s₀, a - s₀]`
        have hle : ∀ s ∈ S, s - s₀ ≤ x * n := by
          intro s hs
          rcases (S.min'_le s hs).eq_or_lt with h1 | h1
          · rw [← hs₀] at h1; rw [← h1, sub_self]; positivity
          · obtain ⟨y, hy, _, hy2⟩ := h s hs s₀ (S.min'_mem hS) h1
            refine hy2.trans ?_
            rcases Finset.mem_insert.1 hy with rfl | hyT
            · exact le_rfl
            · exact mul_le_mul_of_nonneg_right (hmax y hyT).le hn0.le
        have hb0 : 0 ≤ b - s₀ := sub_nonneg.2 (S.min'_le b hbS)
        have hsub : ((Finset.Icc 1 (n ^ 2)).filter fun t : ℕ ↦ (t : K) * (x / n) ≤ b - s₀) ⊆
            ((Finset.Icc 1 (n ^ 2)).filter fun t : ℕ ↦ (t : K) * (x / n) ≤ a - s₀) := by
          intro t ht
          obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
          exact Finset.mem_filter.2 ⟨h1, h2.trans (by linarith)⟩
        have heq := Finset.eq_of_subset_of_card_le hsub (by
          change φ a ≤ φ b
          rw [hai, hbi])
        -- least `t ≥ 1` with `t * (x / n) > b - s₀`
        have hex : ∃ t : ℕ, b - s₀ < (t : K) * (x / n) := by
          refine ⟨n ^ 2 + 1, ?_⟩
          have h1 := hle b hbS
          have h2 : ((n ^ 2 + 1 : ℕ) : K) * (x / n) = x * n + x / n := by
            push_cast; field_simp
          rw [h2]; linarith
        obtain ⟨t, ht, htmin⟩ : ∃ t : ℕ, b - s₀ < (t : K) * (x / n) ∧
            ∀ u < t, (u : K) * (x / n) ≤ b - s₀ :=
          ⟨Nat.find hex, Nat.find_spec hex, fun u hu ↦ not_lt.1 (Nat.find_min hex hu)⟩
        have ht0 : t ≠ 0 := by rintro rfl; simp at ht; linarith
        have h1 : ((t - 1 : ℕ) : K) * (x / n) ≤ b - s₀ := htmin _ (by omega)
        have h2 : (t : K) * (x / n) ≤ a - s₀ := by
          have : (t : K) = ((t - 1 : ℕ) : K) + 1 := by
            rw [← Nat.cast_succ]; congr 1; omega
          rw [this, add_mul, one_mul]; linarith
        have h3 : t ≤ n ^ 2 := by
          have h4 := h2.trans (hle a haS)
          have h5 : (t : K) ≤ (n ^ 2 : ℕ) := by
            have : x * (n : K) = ((n ^ 2 : ℕ) : K) * (x / n) := by push_cast; field_simp
            rw [this] at h4
            exact le_of_mul_le_mul_right h4 hen
          exact_mod_cast h5
        have h6 : t ∈ (Finset.Icc 1 (n ^ 2)).filter fun t : ℕ ↦ (t : K) * (x / n) ≤ a - s₀ :=
          Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, h3⟩, h2⟩
        rw [← heq] at h6
        exact absurd (Finset.mem_filter.1 h6).2 (not_le.2 ht)
      · exact ⟨x, hxT, hx1, hx2⟩
    calc S.card ≤ (Finset.range (n ^ 2 + 1)).card * (n ^ 2 + 1) ^ T.card := by
          rw [mul_comm]; exact Finset.card_le_mul_card_image_of_maps_to hφ _ hfib
      _ = (n ^ 2 + 1) ^ (insert e T).card := by
          rw [Finset.card_range, Finset.card_insert_of_notMem heT]; ring

/-- Two positive elements that satisfy the same monomial condition differ by a factor of at most
`H ^ 2`. -/
theorem le_mul_sq_of_same_class {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {H P x e : K} (hH : 1 ≤ H) (hP : 0 < P) (hx : 0 < x) (he : 0 < e) {l : ℤ} (hl : l ≠ 0)
    (hx1 : 1 / H ≤ P * x ^ l) (hx2 : P * x ^ l ≤ H) (he1 : 1 / H ≤ P * e ^ l)
    (he2 : P * e ^ l ≤ H) : x ≤ e * H ^ 2 := by
  have hH0 : 0 < H := by linarith
  by_contra hcon
  push Not at hcon
  have hr : H ^ 2 < x / e := by rw [lt_div_iff₀ he]; linarith [mul_comm e (H ^ 2)]
  have hr1 : 1 ≤ x / e := (one_le_pow₀ hH).trans hr.le
  have hxl : 0 < x ^ l := zpow_pos hx l
  have hel : 0 < e ^ l := zpow_pos he l
  -- both quotients are at most `H ^ 2`
  have key : ∀ u w : K, 0 < u → 0 < w → 1 / H ≤ P * w → P * u ≤ H → u / w ≤ H ^ 2 := by
    intro u w _ hw h1 h2
    rw [div_le_iff₀ hw]
    have h3 : 1 ≤ H * (P * w) := by
      have := mul_le_mul_of_nonneg_left h1 hH0.le
      rwa [mul_one_div_cancel hH0.ne'] at this
    have h4 : P * u ≤ P * (H ^ 2 * w) := by nlinarith
    exact le_of_mul_le_mul_left h4 hP
  rcases lt_or_gt_of_ne hl with hneg | hpos
  · have h1 : (x / e) ^ (-l) ≤ H ^ 2 := by
      have : (x / e) ^ (-l) = e ^ l / x ^ l := by
        rw [div_zpow, zpow_neg, zpow_neg]; field_simp
      rw [this]; exact key _ _ hel hxl hx1 he2
    have h2 : (x / e) ^ (1 : ℤ) ≤ (x / e) ^ (-l) := zpow_le_zpow_right₀ hr1 (by omega)
    rw [zpow_one] at h2; linarith
  · have h1 : (x / e) ^ l ≤ H ^ 2 := by
      rw [div_zpow]; exact key _ _ hxl hel he1 hx2
    have h2 : (x / e) ^ (1 : ℤ) ≤ (x / e) ^ l := zpow_le_zpow_right₀ hr1 (by omega)
    rw [zpow_one] at h2; linarith

/-- If `S` has many elements, then for given positive `d i` there is a positive difference `a - b`
of elements of `S` such that no monomial in the `d i` and `a - b`, with exponents bounded by `H` and
with `a - b` really occurring, lies in `[1 / H, H]`. -/
theorem exists_difference_independent {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {ι : Type*} [Fintype ι] (d : ι → K) (hd : ∀ i, 0 < d i) (H : ℕ)
    (hH : 1 ≤ H) (S : Finset K)
    (hS : ((H ^ 2) ^ 2 + 1) ^ (2 * H + 1) ^ (Fintype.card ι + 1) < S.card) :
    ∃ a ∈ S, ∃ b ∈ S, b < a ∧ ∀ (k : ι → ℤ) (l : ℤ), (∀ i, |k i| ≤ H) → |l| ≤ H → l ≠ 0 →
      ¬ (1 / (H : K) ≤ (∏ i, d i ^ k i) * (a - b) ^ l ∧
        (∏ i, d i ^ k i) * (a - b) ^ l ≤ H) := by
  classical
  by_contra hcon
  push Not at hcon
  have hHK : (1 : K) ≤ H := by exact_mod_cast hH
  let I : Finset ((ι → ℤ) × ℤ) :=
    (Fintype.piFinset fun _ ↦ Finset.Icc (-(H : ℤ)) H) ×ˢ Finset.Icc (-(H : ℤ)) H
  let Q : (ι → ℤ) × ℤ → K → Prop := fun κ x ↦
    κ.2 ≠ 0 ∧ 0 < x ∧ 1 / (H : K) ≤ (∏ i, d i ^ κ.1 i) * x ^ κ.2 ∧
      (∏ i, d i ^ κ.1 i) * x ^ κ.2 ≤ H
  let rep : (ι → ℤ) × ℤ → K := fun κ ↦ if h : ∃ x, Q κ x then h.choose else 1
  have hrep : ∀ κ x, Q κ x → Q κ (rep κ) := by
    intro κ x hx
    have h : ∃ x, Q κ x := ⟨x, hx⟩
    simp only [rep, h, ↓reduceDIte]; exact h.choose_spec
  have hI : I.card = (2 * H + 1) ^ (Fintype.card ι + 1) := by
    have h1 : (Finset.Icc (-(H : ℤ)) H).card = 2 * H + 1 := by rw [Int.card_Icc]; omega
    simp only [I, Finset.card_product, Fintype.card_piFinset, h1, Finset.prod_const,
      Finset.card_univ]
    ring
  have hpos : ∀ e ∈ I.image rep, 0 < e := by
    intro e he
    obtain ⟨κ, _, rfl⟩ := Finset.mem_image.1 he
    by_cases h : ∃ x, Q κ x
    · exact (hrep κ _ h.choose_spec).2.1
    · simp only [rep, h, ↓reduceDIte]; exact one_pos
  have hbound := card_le_of_differences (H ^ 2) (Nat.one_le_pow _ _ hH) (I.image rep) hpos S (by
    intro a ha b hb hba
    obtain ⟨k, l, hk, hl, hl0, h1, h2⟩ := hcon a ha b hb hba
    have hκ : (k, l) ∈ I := by
      refine Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun i ↦ ?_, ?_⟩
      · exact Finset.mem_Icc.2 (abs_le.1 (hk i))
      · exact Finset.mem_Icc.2 (abs_le.1 hl)
    have hQ : Q (k, l) (a - b) := ⟨hl0, sub_pos.2 hba, h1, h2⟩
    obtain ⟨_, hr0, hr1, hr2⟩ := hrep _ _ hQ
    have hP : (0 : K) < ∏ i, d i ^ k i := Finset.prod_pos fun i _ ↦ zpow_pos (hd i) _
    refine ⟨rep (k, l), Finset.mem_image_of_mem _ hκ, ?_, ?_⟩
    · have := le_mul_sq_of_same_class hHK hP hr0 (sub_pos.2 hba) hl0 hr1 hr2 h1 h2
      push_cast
      rw [div_le_iff₀ (by positivity)]; exact this
    · have := le_mul_sq_of_same_class hHK hP (sub_pos.2 hba) hr0 hl0 h1 h2 hr1 hr2
      push_cast; exact this)
  have hcard : (I.image rep).card ≤ (2 * H + 1) ^ (Fintype.card ι + 1) :=
    Finset.card_image_le.trans hI.le
  exact absurd (hbound.trans (Nat.pow_le_pow_right (Nat.succ_pos _) hcard)) (not_le.2 hS)

/-- The subfield of the real numbers in the hyperreal numbers. -/
noncomputable def realSubfield : Subfield ℝ* := Hyperreal.coeRingHom.toRingHom.fieldRange

theorem mem_realSubfield {x : ℝ*} : x ∈ realSubfield ↔ ∃ r : ℝ, (r : ℝ*) = x :=
  RingHom.mem_fieldRange

/-- The condition on one monomial in `exists_difference_independent` defines an internal set. -/
private theorem isInternal_not_between (P N : ℝ*) (l : ℤ) :
    IsInternal {v : Fin 2 → ℝ* | ¬ (1 / N ≤ P * (v 0 - v 1) ^ l ∧ P * (v 0 - v 1) ^ l ≤ N)} := by
  have hg : IsInternalFun fun v : Fin 2 → ℝ* => P * (v 0 - v 1) ^ l :=
    (isInternalFun_const P).mul (((isInternalFun_apply 0).sub (isInternalFun_apply 1)).zpow l)
  convert (hg.setOf_lt (isInternalFun_const (1 / N))).union ((isInternalFun_const N).setOf_lt hg)
    using 1
  ext v
  simp only [mem_ofPred_eq, mem_union, not_and_or, not_le]

/-- An infinite internal set `E` has a difference `x - y > 0` whose order of magnitude over the real
numbers is independent of those of given positive numbers `d i`. -/
private theorem exists_next_difference {E : Set ℝ*} (hE : IsInternal {v : Unit → ℝ* | v () ∈ E})
    (hinf : E.Infinite) {s : ℕ} {d : Fin s → ℝ*} (hd : ∀ i, 0 < d i) :
    ∃ x ∈ E, ∃ y ∈ E, y < x ∧ ∀ (k : Fin s → ℤ) (l : ℤ) (N : ℕ), l ≠ 0 → 1 ≤ N →
      ¬ (1 / (N : ℝ*) ≤ (∏ i, d i ^ k i) * (x - y) ^ l ∧
        (∏ i, d i ^ k i) * (x - y) ^ l ≤ N) := by
  let T : (Fin s → ℤ) × ℤ × ℕ → Set (Fin 2 → ℝ*) := fun κ =>
    {v | v 0 ∈ E} ∩ {v | v 1 ∈ E} ∩ {v | v 1 < v 0} ∩ {v | (κ.2.1 ≠ 0 ∧ 1 ≤ κ.2.2) →
      v ∈ {v : Fin 2 → ℝ* | ¬ (1 / (κ.2.2 : ℝ*) ≤ (∏ i, d i ^ κ.1 i) * (v 0 - v 1) ^ κ.2.1 ∧
        (∏ i, d i ^ κ.1 i) * (v 0 - v 1) ^ κ.2.1 ≤ κ.2.2)}}
  have hT : ∀ κ, IsInternal (T κ) := fun κ =>
    (((hE.preimage fun _ => isInternalFun_apply 0).inter
      (hE.preimage fun _ => isInternalFun_apply 1)).inter
      ((isInternalFun_apply 1).setOf_lt (isInternalFun_apply 0))).inter
      ((isInternal_not_between _ _ _).imp _)
  obtain ⟨v, hv⟩ := IsInternal.exists_mem_of_countable hT fun F => by
    -- finitely many of the conditions follow from those for one bound `H`
    have hZ (m : ℤ) : ∀ᶠ H : ℕ in Filter.atTop, |m| ≤ (H : ℤ) :=
      (Filter.eventually_ge_atTop m.natAbs).mono fun H hH => by rw [Int.abs_eq_natAbs]; omega
    obtain ⟨H, hH1, hH⟩ := ((Filter.eventually_ge_atTop 1).and
      ((Filter.eventually_all_finset F).2 fun κ _ => (Filter.eventually_all.2 fun i =>
        hZ (κ.1 i)).and ((hZ κ.2.1).and (Filter.eventually_ge_atTop κ.2.2)))).exists
    obtain ⟨F', hF', hcard⟩ := hinf.exists_subset_card_eq
      (((H ^ 2) ^ 2 + 1) ^ (2 * H + 1) ^ (Fintype.card (Fin s) + 1) + 1)
    obtain ⟨x, hx, y, hy, hyx, h⟩ := exists_difference_independent d hd H hH1 F' (by omega)
    refine ⟨![x, y], fun κ hκ => ⟨⟨⟨hF' hx, hF' hy⟩, hyx⟩, ?_⟩⟩
    rintro ⟨hl, hN⟩ ⟨h1, h2⟩
    obtain ⟨hk, hl', hNH⟩ := hH κ hκ
    have hNH' : (κ.2.2 : ℝ*) ≤ H := by exact_mod_cast hNH
    exact h κ.1 κ.2.1 hk hl' hl
      ⟨(one_div_le_one_div_of_le (by exact_mod_cast hN) hNH').trans h1, h2.trans hNH'⟩
  have h0 := (hv (0, 0, 0)).1
  exact ⟨v 0, h0.1.1, v 1, h0.1.2, h0.2, fun k l N hl hN => (hv (k, l, N)).2 ⟨hl, hN⟩⟩

/-- A number `e > 0` can be added to a family `d` with independent orders of magnitude over the real
numbers, if no monomial in which `e` occurs lies between `1 / N` and `N` for a natural number `N`.
-/
private theorem MagIndep.snoc {s : ℕ} {d : Fin s → ℝ*} (hd : MagIndep realSubfield d) {e : ℝ*}
    (he : 0 < e) (h : ∀ (k : Fin s → ℤ) (l : ℤ) (N : ℕ), l ≠ 0 → 1 ≤ N →
      ¬ (1 / (N : ℝ*) ≤ (∏ i, d i ^ k i) * e ^ l ∧ (∏ i, d i ^ k i) * e ^ l ≤ N)) :
    MagIndep realSubfield (Fin.snoc d e : Fin (s + 1) → ℝ*) where
  pos := Fin.lastCases (by simpa using he) fun i => by simpa using hd.pos i
  not_between k hk H hH hH0 := by
    simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    by_cases hl : k (Fin.last s) = 0
    · have hk' : (fun i => k (Fin.castSucc i)) ≠ 0 := fun h0 =>
        hk (funext (Fin.lastCases hl fun i => congrFun h0 i))
      simpa [hl] using hd.not_between _ hk' H hH hH0
    · obtain ⟨r, rfl⟩ := mem_realSubfield.1 hH
      obtain ⟨N, hN⟩ := exists_nat_ge r
      rintro ⟨h1, h2⟩
      have hN' : (r : ℝ*) ≤ N :=
        (Hyperreal.coe_le_coe.2 hN).trans_eq (map_natCast Hyperreal.coeRingHom N)
      have hN1 : 1 ≤ N := by
        have : (0 : ℝ*) < N := hH0.trans_le hN'
        exact_mod_cast this
      refine h (fun i => k (Fin.castSucc i)) _ N hl hN1 ⟨le_trans ?_ h1, h2.trans hN'⟩
      rw [one_div]
      exact inv_anti₀ hH0 hN'

/-- An infinite internal set of hyperreal numbers has for every `s` differences `a i - b i`,
`i < s`, with independent orders of magnitude over the real numbers. -/
theorem exists_magIndep {E : Set ℝ*} (hE : IsInternal {v : Unit → ℝ* | v () ∈ E})
    (hinf : E.Infinite) (s : ℕ) : ∃ a b : Fin s → ℝ*, (∀ i, a i ∈ E) ∧ (∀ i, b i ∈ E) ∧
      MagIndep realSubfield fun i => a i - b i := by
  induction s with
  | zero =>
    exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun k hk => absurd (funext fun i => i.elim0) hk⟩
  | succ s ih =>
    obtain ⟨a, b, ha, hb, hab⟩ := ih
    obtain ⟨x, hx, y, hy, hyx, h⟩ := exists_next_difference hE hinf hab.pos
    refine ⟨Fin.snoc a x, Fin.snoc b y, Fin.lastCases (by simpa) (by simpa),
      Fin.lastCases (by simpa) (by simpa), ?_⟩
    convert hab.snoc (sub_pos.2 hyx) h using 1
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

end GenericJets
