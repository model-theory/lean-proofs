module

public import Formalized.P0160.FamilyPairs
public import Formalized.P0160.Intervals
public import Formalized.P0160.KernelEntry
public import Formalized.P0160.PlaceIntegrals
public import Formalized.P0160.TrivialPlaces

/-!
# An upper bound for the determinant at almost every place

Let `Y` be a family of points of a plane curve. Every row and every column of the matrix that
belongs to a point of the family has its own position. So at almost every place that is trivial on
the field of the position `0` at most one pair of points is close to each other
(`P0160.System.CurveFamily.isTrivial_of_near`). The upper bound of the logarithm of the determinant
is `P0160.System.CurveFamily.bound`, see `P0160.System.CurveFamily.ae_lg_det_le`.
-/

@[expose] public section

open MvPolynomial P0102 MeasureTheory Function

universe w

namespace P0160.System.CurveFamily

variable {e : ℝ} {S : System.{w} e} {a b : ℚ} {ρ : Type} (Y : CurveFamily S a b ρ) (R : S.H.Repr)

/-- The sum of the functions `nearTrivial` over the ordered pairs of different positions of a finite
family. -/
noncomputable def pairSum {A : Type*} [Fintype A] [DecidableEq A] (x : A → ℚ × ρ) (w : R.Ω) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else Y.nearTrivial R (x i) (x j) w

/-- The number `log⁺ (1 / δ)`, where `δ` is the distance of the points `x` and `y`. -/
noncomputable abbrev near (x y : ℚ × ρ) (w : R.Ω) : ℝ := ptNear R (Y.pt x) (Y.pt y) w

variable {Y R}

theorem near_eq_zero_of_isTrivial (h0 : a < 0 ∧ 0 < b) {x y : ℚ × ρ} (hx : Good a b x)
    (hy : Good a b y) (hxy : x.1 ≠ y.1) {w : R.Ω} (h : IsTrivial R a b {0, x.1, y.1} w) :
    Y.near R x y w = 0 := by
  have h1 : 1 ≤ ptDist R (Y.pt x) (Y.pt y) w := by
    by_contra h1
    exact Y.not_isTrivial_of_ptDist_lt_one h0 hx hy hxy (not_le.1 h1) h
  rw [near, ptNear, max_eq_left]
  linarith [Real.log_nonneg h1]

theorem dist_lt_one_of_near_pos {x y : ℚ × ρ} {w : R.Ω} (h : 0 < Y.near R x y w) :
    ptDist R (Y.pt x) (Y.pt y) w < 1 ∧
      Real.log (ptDist R (Y.pt x) (Y.pt y) w) = -Y.near R x y w := by
  have h1 : 0 < -Real.log (ptDist R (Y.pt x) (Y.pt y) w) := by
    by_contra h1
    rw [near, ptNear, max_eq_left (not_lt.1 h1)] at h
    exact lt_irrefl _ h
  refine ⟨?_, by rw [near, ptNear, max_eq_right h1.le, neg_neg]⟩
  by_contra h2
  linarith [Real.log_nonneg (not_lt.1 h2)]

theorem pairSum_nonneg {A : Type*} [Fintype A] [DecidableEq A] (x : A → ℚ × ρ) (w : R.Ω) :
    0 ≤ Y.pairSum R x w :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
    split
    exacts [le_rfl, Y.nearTrivial_nonneg R _ _ _]

theorem nearTrivial_eq_zero {p q : ℚ × ρ} {w : R.Ω} (h : Y.near R p q w = 0) :
    Y.nearTrivial R p q w = 0 := by
  rw [nearTrivial]
  split
  exacts [h, rfl]

theorem pairSum_eq_zero {A : Type*} [Fintype A] [DecidableEq A] {x : A → ℚ × ρ} {w : R.Ω}
    (h : ∀ i j, i ≠ j → Y.near R (x i) (x j) w = 0) : Y.pairSum R x w = 0 := by
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  split
  · rfl
  · exact nearTrivial_eq_zero (h i j ‹_›)

/-- If only one pair of positions is not trivial, then the sum is twice the value of this pair. -/
theorem pairSum_le {A : Type*} [Fintype A] [DecidableEq A] {x : A → ℚ × ρ} {w : R.Ω} {i₁ i₂ : A}
    (h : ∀ i j, i ≠ j → ¬ (i = i₁ ∧ j = i₂) → ¬ (i = i₂ ∧ j = i₁) →
      Y.nearTrivial R (x i) (x j) w = 0) :
    Y.pairSum R x w ≤ 2 * Y.nearTrivial R (x i₁) (x i₂) w := by
  have h1 (i j : A) : (if i = j then 0 else Y.nearTrivial R (x i) (x j) w) ≤
      (if i = i₁ then if j = i₂ then Y.nearTrivial R (x i₁) (x i₂) w else 0 else 0) +
        if i = i₂ then if j = i₁ then Y.nearTrivial R (x i₁) (x i₂) w else 0 else 0 := by
    have h2 := Y.nearTrivial_nonneg R (x i₁) (x i₂) w
    by_cases hij : i = j
    · rw [ite_eq_left hij]
      positivity
    · rw [ite_eq_right hij]
      by_cases h3 : i = i₁ ∧ j = i₂
      · obtain ⟨rfl, rfl⟩ := h3
        simp only [ite_true]
        exact le_add_of_nonneg_right (by positivity)
      · by_cases h4 : i = i₂ ∧ j = i₁
        · obtain ⟨rfl, rfl⟩ := h4
          have h5 : Y.nearTrivial R (x i) (x j) w = Y.nearTrivial R (x j) (x i) w :=
            Y.nearTrivial_comm R _ _ _
          simp only [ite_true, h5]
          exact le_add_of_nonneg_left (by positivity)
        · rw [h i j hij h3 h4]
          positivity
  calc Y.pairSum R x w ≤ _ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j
    _ = 2 * Y.nearTrivial R (x i₁) (x i₂) w := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true, Finset.sum_const_zero]
        ring

/-! ### The estimate at almost every place -/

variable {ι : Type} (f : ι → MvPolynomial (Fin 2) (S.sector a b {0}))

theorem ptLogMax_eq_zero [Finite ι] {x : ℚ × ρ} (hx : Good a b x) {w : R.Ω}
    (hw : IsTrivial R a b {0, x.1} w) : ptLogMax R f (Y.pt x) w = 0 := by
  rw [ptLogMax]
  rcases isEmpty_or_nonempty ι with h | h
  · simp
  · obtain ⟨i, hi⟩ := exists_iSup_eq fun i => R.abv w (aeval (Y.pt x) (f i))
    rw [hi]
    refine hw _ ?_
    rw [aeval_def, eval₂_eq]
    exact sum_mem fun d _ => mul_mem (sector_mono (by simp) ((f i).coeff d).2)
      (prod_mem fun n _ => pow_mem (Y.pt_mem_sector hx n) _)

/-- The places that are trivial on the field of the position `0` and for which two points of the
family are close to each other. -/
theorem isTrivial_of_near {w : R.Ω} (hw : ∀ x y : ℚ × ρ, Good a b x → Good a b y → x.1 ≠ y.1 →
      ptDist R (Y.pt x) (Y.pt y) w < 1 → ∀ J : Finset ℚ, (∀ i ∈ J, a < i ∧ i < b) →
        ¬ (x.1 ∈ J ∧ y.1 ∈ J) → IsTrivial R a b (insert 0 J) w) (h0 : a < 0 ∧ 0 < b)
    {x₁ x₂ : ℚ × ρ} (h1 : Good a b x₁) (h2 : Good a b x₂) (h12 : x₁.1 ≠ x₂.1)
    (hd : ptDist R (Y.pt x₁) (Y.pt x₂) w < 1) :
    (∀ x : ℚ × ρ, Good a b x → IsTrivial R a b {0, x.1} w) ∧
      ∀ x y : ℚ × ρ, Good a b x → Good a b y → x.1 ≠ y.1 → ¬ (x.1 = x₁.1 ∧ y.1 = x₂.1) →
        ¬ (x.1 = x₂.1 ∧ y.1 = x₁.1) → Y.near R x y w = 0 := by
  refine ⟨fun x hx => hw _ _ h1 h2 h12 hd {x.1} (fun i hi => ?_) fun h => ?_,
    fun x y hx hy hxy h h' => near_eq_zero_of_isTrivial h0 hx hy hxy
      (hw _ _ h1 h2 h12 hd {x.1, y.1} (fun i hi => ?_) fun h3 => ?_)⟩
  · rw [Finset.mem_singleton.1 hi]
    exact hx.1
  · simp only [Finset.mem_singleton] at h
    exact h12 (h.1.trans h.2.symm)
  · rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hx.1
    · rw [Finset.mem_singleton.1 hi]
      exact hy.1
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h3
    rcases h3 with ⟨h4 | h4, h5 | h5⟩
    · exact h12 (h4.trans h5.symm)
    · exact h ⟨h4.symm, h5.symm⟩
    · exact h' ⟨h5.symm, h4.symm⟩
    · exact h12 (h4.trans h5.symm)

variable [Fintype ι] (𝔎 : Kernel S.L Y.equation) {J κ : Type*} [Fintype J] [DecidableEq J]
  [Fintype κ] [DecidableEq κ] {N B : ℕ} {p : J → ℚ × ρ}
  {ξ : κ → (ι × ι) × Fin N × Fin (B + 1) × Fin (B + 1)} {q : J ⊕ κ → ℚ × ρ} {δ : S.L} {g : R.Ω → ℝ}

/-- The upper bound for the logarithm of the determinant. -/
noncomputable def bound (Y : CurveFamily S a b ρ) (R : S.H.Repr)
    (f : ι → MvPolynomial (Fin 2) (S.sector a b {0})) (𝔎 : Kernel S.L Y.equation) (N B : ℕ)
    (p : J → ℚ × ρ) (q : J ⊕ κ → ℚ × ρ) (g : R.Ω → ℝ) (w : R.Ω) : ℝ :=
  N * (∑ t, ptLogMax R f (Y.pt (q t)) w - ∑ j, ptLogMax R f (Y.pt (p j)) w) +
    (∑ t, ptCost R 𝔎 f B (Y.pt (q t)) w + ∑ j, ptCost R 𝔎 f B (Y.pt (p j)) w +
      Real.logb 2 (Fintype.card (J ⊕ κ)).factorial * two R w) +
    (Fintype.card J * g w + ∑ j, ∑ t, Y.excess R g (p j) (q t) w) +
    (∑ j, ∑ t, Y.nearTrivial R (p j) (q t) w -
      (Y.pairSum R p w + Y.pairSum R q w) / 2)

theorem ae_lg_det_le [Countable S.L] [Countable ρ] (h0 : a < 0 ∧ 0 < b) {i₀ : ι}
    (hi₀ : ∀ j, aeval (Y.pt (p j)) (f i₀) ≠ 0) (hp : ∀ j, Good a b (p j))
    (hq : ∀ t, Good a b (q t)) (hpi : Injective fun j => (p j).1)
    (hqi : Injective fun t => (q t).1) (hpq : ∀ j t, (p j).1 ≠ (q t).1) (hδ : δ ≠ 0)
    (hdet : ∀ i : J → ι, (∀ j, aeval (Y.pt (p j)) (f (i j)) ≠ 0) →
      (𝔎.matrix f N B (fun j => Y.pt (p j)) i ξ fun t => Y.pt (q t)).det = δ)
    (hg : ∀ w, 0 ≤ g w) :
    ∀ᵐ w ∂R.ν, lg R w δ ≤ bound Y R f 𝔎 N B p q g w := by
  have hcurve {x : ℚ × ρ} (hx : Good a b x) : aeval (Y.pt x) Y.equation = 0 :=
    Y.aeval_equation hx.1 hx.2
  have hne (j : J) (t : J ⊕ κ) : Y.pt (p j) 0 ≠ Y.pt (q t) 0 := Y.pt_ne h0 (hp j) (hq t) (hpq j t)
  filter_upwards [Y.ae_isTrivial_of_ptDist_lt_one R h0] with w hw
  -- the general estimate
  have hgen {U : ℝ} (hU : ∀ τ : J → J ⊕ κ, Injective τ → ∑ j, Y.near R (p j) (q (τ j)) w ≤ U) :=
    lg_det_le R 𝔎 f hδ hdet (fun j => hcurve (hp j)) (fun t => hcurve (hq t)) hne
      (fun j => ⟨i₀, hi₀ j⟩) w hU
  by_cases htriv : IsTrivial R a b {0} w
  swap
  · -- places that are not trivial on the outer field
    have h1 (x y : ℚ × ρ) : Y.nearTrivial R x y w = 0 := by simp [nearTrivial, htriv]
    have h2 (x y : ℚ × ρ) : Y.near R x y w ≤ g w + Y.excess R g x y w := by
      have : Y.excess R g x y w = max 0 (Y.near R x y w - g w) := by simp [excess, htriv]
      rw [this]
      linarith [le_max_right 0 (Y.near R x y w - g w)]
    have h3 := hgen (U := Fintype.card J * g w + ∑ j, ∑ t, Y.excess R g (p j) (q t) w)
      fun τ _ => by
        calc ∑ j, Y.near R (p j) (q (τ j)) w
            ≤ ∑ j, (g w + Y.excess R g (p j) (q (τ j)) w) := Finset.sum_le_sum fun j _ => h2 _ _
          _ ≤ ∑ j, (g w + ∑ t, Y.excess R g (p j) (q t) w) := by
              refine Finset.sum_le_sum fun j _ => add_le_add_right ?_ _
              exact Finset.single_le_sum (f := fun t => Y.excess R g (p j) (q t) w)
                (fun _ _ => Y.excess_nonneg R _ _ _ _) (Finset.mem_univ _)
          _ = _ := by simp [Finset.sum_add_distrib]
    have h4 : Y.pairSum R p w = 0 := by simp [pairSum, h1]
    have h5 : Y.pairSum R q w = 0 := by simp [pairSum, h1]
    rw [bound, h4, h5]
    simp only [h1, Finset.sum_const_zero]
    linarith
  have h1 (x y : ℚ × ρ) : Y.nearTrivial R x y w = Y.near R x y w := by simp [nearTrivial, htriv]
  have h2 (x y : ℚ × ρ) : Y.excess R g x y w = 0 := by simp [excess, htriv]
  have hg' : 0 ≤ Fintype.card J * g w := mul_nonneg (Nat.cast_nonneg _) (hg w)
  have hcol : 0 ≤ ∑ j, ∑ t, Y.nearTrivial R (p j) (q t) w :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Y.nearTrivial_nonneg R _ _ _
  have hcost : 0 ≤ ∑ t, ptCost R 𝔎 f B (Y.pt (q t)) w + ∑ j, ptCost R 𝔎 f B (Y.pt (p j)) w +
      Real.logb 2 (Fintype.card (J ⊕ κ)).factorial * two R w :=
    add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => ptCost_nonneg R 𝔎 f B _ _)
      (Finset.sum_nonneg fun _ _ => ptCost_nonneg R 𝔎 f B _ _))
      (mul_nonneg (logb_natCast_nonneg _) (two_nonneg R w))
  -- the hypotheses of the estimates for two points of rows or of columns
  have hsep (hA : ∀ x : ℚ × ρ, Good a b x → IsTrivial R a b {0, x.1} w)
      (hB : ∀ j t, Y.near R (p j) (q t) w = 0) :
      IsSeparated R f i₀ (fun j => Y.pt (p j)) (fun t => Y.pt (q t)) w := by
    refine ⟨fun j n => (hA _ (hp j)).abv_le_one (Y.pt_mem_sector (hp j) n),
      fun t n => (hA _ (hq t)).abv_le_one (Y.pt_mem_sector (hq t) n), fun j t => ?_,
      fun c hc => htriv.abv_le_one hc, fun j => (hA _ (hp j)).abv_eq_one ?_ (hi₀ j),
      htriv.isNonarchimedean⟩
    · by_contra h3
      have h4 := Real.log_neg (ptDist_pos R (hne j t) w) (not_le.1 h3)
      have h5 := hB j t
      rw [near, ptNear, max_eq_right (by linarith)] at h5
      linarith
    · rw [aeval_def, eval₂_eq]
      exact sum_mem fun d _ => mul_mem (sector_mono (by simp) ((f i₀).coeff d).2)
        (prod_mem fun n _ => pow_mem (Y.pt_mem_sector (hp j) n) _)
  by_cases hrows : ∃ j₁ j₂, j₁ ≠ j₂ ∧ Y.near R (p j₁) (p j₂) w ≠ 0
  · -- the points of two rows are close to each other
    obtain ⟨j₁, j₂, hj, hnz⟩ := hrows
    obtain ⟨hd, hlog⟩ := dist_lt_one_of_near_pos ((ptNear_nonneg R _ _ w).lt_of_ne' hnz)
    obtain ⟨hA, hB⟩ := isTrivial_of_near (hw htriv) h0 (hp j₁) (hp j₂) (hpi.ne hj) hd
    have h3 := lg_det_le_of_dist_rows R 𝔎 f (fun j => hcurve (hp j)) (fun t => hcurve (hq t)) hne
      (hsep hA fun j t => hB _ _ (hp j) (hq t) (hpq j t)
        (fun h => hpq j₂ t h.2.symm) fun h => hpq j₁ t h.2.symm) hδ (hdet _ hi₀) hj hd
    have h4 := pairSum_le (Y := Y) (R := R) (x := p) (w := w) (i₁ := j₁) (i₂ := j₂)
      fun i j hij h h' => nearTrivial_eq_zero (hB _ _ (hp i) (hp j) (hpi.ne hij)
        (fun h'' => h ⟨hpi h''.1, hpi h''.2⟩) fun h'' => h' ⟨hpi h''.1, hpi h''.2⟩)
    have h5 : Y.pairSum R q w = 0 := pairSum_eq_zero fun i j hij => hB _ _ (hq i) (hq j)
      (hqi.ne hij) (fun h => hpq j₁ i h.1.symm) fun h => hpq j₂ i h.1.symm
    rw [h1] at h4
    rw [bound, h5]
    simp only [h2, Finset.sum_const_zero, ptLogMax_eq_zero f (hp _) (hA _ (hp _)),
      ptLogMax_eq_zero f (hq _) (hA _ (hq _))]
    linarith
  by_cases hcols : ∃ t₁ t₂, t₁ ≠ t₂ ∧ Y.near R (q t₁) (q t₂) w ≠ 0
  · -- the points of two columns are close to each other
    obtain ⟨t₁, t₂, ht, hnz⟩ := hcols
    obtain ⟨hd, hlog⟩ := dist_lt_one_of_near_pos ((ptNear_nonneg R _ _ w).lt_of_ne' hnz)
    obtain ⟨hA, hB⟩ := isTrivial_of_near (hw htriv) h0 (hq t₁) (hq t₂) (hqi.ne ht) hd
    have h3 := lg_det_le_of_dist_cols R 𝔎 f (fun j => hcurve (hp j)) (fun t => hcurve (hq t)) hne
      (hsep hA fun j t => hB _ _ (hp j) (hq t) (hpq j t)
        (fun h => hpq j t₁ h.1) fun h => hpq j t₂ h.1) hδ (hdet _ hi₀) ht hd
    have h4 := pairSum_le (Y := Y) (R := R) (x := q) (w := w) (i₁ := t₁) (i₂ := t₂)
      fun i j hij h h' => nearTrivial_eq_zero (hB _ _ (hq i) (hq j) (hqi.ne hij)
        (fun h'' => h ⟨hqi h''.1, hqi h''.2⟩) fun h'' => h' ⟨hqi h''.1, hqi h''.2⟩)
    have h5 : Y.pairSum R p w = 0 := pairSum_eq_zero fun i j hij => hB _ _ (hp i) (hp j)
      (hpi.ne hij) (fun h => hpq i t₁ h.1) fun h => hpq i t₂ h.1
    rw [h1] at h4
    rw [bound, h5]
    simp only [h2, Finset.sum_const_zero, ptLogMax_eq_zero f (hp _) (hA _ (hp _)),
      ptLogMax_eq_zero f (hq _) (hA _ (hq _))]
    linarith
  · -- only points of rows are close to points of columns
    push Not at hrows hcols
    rw [bound, pairSum_eq_zero hrows, pairSum_eq_zero hcols]
    simp only [h2, Finset.sum_const_zero]
    have h3 := hgen (U := ∑ j, ∑ t, Y.near R (p j) (q t) w) fun τ _ =>
      Finset.sum_le_sum fun j _ => Finset.single_le_sum (f := fun t => Y.near R (p j) (q t) w)
        (fun _ _ => ptNear_nonneg R _ _ _) (Finset.mem_univ _)
    simp only [h1]
    linarith

end P0160.System.CurveFamily
