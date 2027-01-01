module

public import Formalized.P0160.Upper
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The integral of a homogeneous function as a limit

Let `x` be an element with support in `{0}`, and let `β_j` be different elements with support in
`{s}`, where `s` is an end of an interval `[a, b]` that contains `0` in its interior. Let `Φ` be a
homogeneous function of the numbers `log |x - β_j|` and of the logarithms of the absolute values of
elements with support in `{0}` or in `{s}`. We write its integral as a limit of integrals of
homogeneous functions of logarithms of absolute values of elements that have a support in `F ∪ {0}`
or in `F ∪ {s}`, for finite sets `F` outside of the interval.

At the places that are Archimedean or not trivial on these elements, `log |x - β_j|` is the limit of
the minima of the upper bounds of `Formalized.P0160.Upper`. At the remaining places these minima are
`0`, and at most one of the numbers `log |x - β_j|` is not `0`. The contribution of these places is
computed by the product formula `∫ log |x - β_j| = 0`.

## Main definitions and results

* `P0160.infUpper`: the minimum of finitely many of the upper bounds.
* `P0160.System.Data.tendsto_integral`: the integral as a limit.
-/

@[expose] public section

open P0102 MeasureTheory Set ConeLaw Function Filter Topology

universe w

namespace P0160

section Field

variable {e : ℝ} {L : Type w} [Field L] {H : GVFHeight e L} (R : H.Repr)

/-- The product formula. -/
theorem integral_lg {c : L} (hc : c ≠ 0) : ∫ w, lg R w c ∂R.ν = 0 := by
  have h := R.toFun_eq (fun _ : Fin 1 => c) fun h => hc (congrFun h 0)
  simp only [ciSup_const] at h
  have h1 := H.toFun_single c hc
  rw [show (![c] : Fin 1 → L) = fun _ => c from funext fun i => by fin_cases i; rfl, h] at h1
  exact h1

theorem measurable_two : Measurable (two R) := (measurable_lg R 2).max measurable_const

theorem integrable_two : Integrable (two R) R.ν := (integrable_lg R 2).pos_part

theorem measurable_upper (x β : L) (q : L × ℕ) : Measurable (upper R x β q) :=
  ((measurable_lg R _).add (measurable_const.mul (measurable_two R))).max
    ((measurable_lg R _).add ((measurable_two R).div_const _))

theorem integrable_upper (x β : L) (q : L × ℕ) : Integrable (upper R x β q) R.ν :=
  ((integrable_lg R _).add ((integrable_two R).const_mul _)).sup
    ((integrable_lg R _).add ((integrable_two R).div_const _))

/-- The minimum of the first `n + 1` of a sequence of upper bounds. -/
noncomputable def infUpper (x β : L) (q : ℕ → L × ℕ) (n : ℕ) (w : R.Ω) : ℝ :=
  (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one fun i => upper R x β (q i) w

theorem measurable_infUpper (x β : L) (q : ℕ → L × ℕ) (n : ℕ) :
    Measurable (infUpper R x β q n) := by
  have h := Finset.inf'_induction (Finset.nonempty_range_add_one (n := n))
    (fun i w => upper R x β (q i) w) (p := fun f => Measurable f) (fun f hf g hg => hf.inf hg)
    fun i _ => measurable_upper R x β (q i)
  convert h using 1
  exact funext fun w => (Finset.inf'_apply _ (fun i w => upper R x β (q i) w) w).symm

theorem integrable_infUpper (x β : L) (q : ℕ → L × ℕ) (n : ℕ) :
    Integrable (infUpper R x β q n) R.ν := by
  have h := Finset.inf'_induction (Finset.nonempty_range_add_one (n := n))
    (fun i w => upper R x β (q i) w) (p := fun f => Integrable f R.ν)
    (fun f hf g hg => hf.inf hg) fun i _ => integrable_upper R x β (q i)
  convert h using 1
  exact funext fun w => (Finset.inf'_apply _ (fun i w => upper R x β (q i) w) w).symm

theorem infUpper_le (x β : L) (q : ℕ → L × ℕ) {n i : ℕ} (hi : i ≤ n) (w : R.Ω) :
    infUpper R x β q n w ≤ upper R x β (q i) w :=
  Finset.inf'_le _ (Finset.mem_range.2 (by lia))

theorem le_infUpper {x β : L} {q : ℕ → L × ℕ} (hx : ∀ n, x ≠ (q n).1) (hβ : ∀ n, (q n).1 ≠ β)
    (h : x ≠ β) (n : ℕ) (w : R.Ω) : lg R w (x - β) ≤ infUpper R x β q n w :=
  Finset.le_inf' _ _ fun i _ => lg_sub_le_upper R (hx i) (hβ i) h w

theorem abs_infUpper_le {x β : L} {q : ℕ → L × ℕ} (hx : ∀ n, x ≠ (q n).1) (hβ : ∀ n, (q n).1 ≠ β)
    (h : x ≠ β) (n : ℕ) (w : R.Ω) :
    |infUpper R x β q n w| ≤ |lg R w (x - β)| + |upper R x β (q 0) w| := by
  have h1 := le_infUpper R hx hβ h n w
  have h2 := infUpper_le R x β q (Nat.zero_le n) w
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (lg R w (x - β)), abs_nonneg (upper R x β (q 0) w)]
  · linarith [le_abs_self (upper R x β (q 0) w), abs_nonneg (lg R w (x - β))]

end Field

namespace System

variable {e : ℝ} {S : System.{w} e} [Countable S.L] {a b s : ℚ} {x : S.L}
  {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq J] {y : ι → S.L} {β : J → S.L}
  {q : ℕ → S.L × ℕ} {Φ : (ι ⊕ J → ℝ) → ℝ}

/-- The value of `Φ` at the negative of a basis vector that belongs to one of the `β_j`. -/
noncomputable def negBasis (Φ : (ι ⊕ J → ℝ) → ℝ) (j : J) : ℝ :=
  Φ (Sum.elim 0 (Pi.single j (-1)))

omit [Fintype ι] in
/-- At a place where at most one of the numbers `v_j ≤ 0` is not `0`, a homogeneous function of `v`
is a linear function. -/
theorem eq_sum_negBasis (hhom : IsHomogeneous Φ) {v : J → ℝ} (hv : ∀ j, v j ≤ 0)
    (hv' : ∀ j j', j ≠ j' → v j < 0 → v j' = 0) :
    Φ (Sum.elim 0 v) = ∑ j, negBasis Φ j * (0 - v j) := by
  by_cases h : ∃ j, v j < 0
  · obtain ⟨j, hj⟩ := h
    rw [Finset.sum_eq_single j (fun j' _ hj' => by rw [hv' j j' hj'.symm hj]; simp) (by simp)]
    have h1 := hhom (-v j) (Sum.elim 0 (Pi.single j (-1))) (by linarith)
    rw [negBasis, zero_sub, mul_comm, ← h1]
    congr 1
    funext i
    rcases i with i | i
    · simp
    · by_cases hi : i = j
      · subst hi
        simp
      · simp [hi, hv' j i (Ne.symm hi) hj]
  · push Not at h
    have h1 : v = 0 := funext fun j => le_antisymm (hv j) (h j)
    subst h1
    have h2 : (Sum.elim 0 0 : ι ⊕ J → ℝ) = 0 := by
      funext i
      cases i <;> rfl
    rw [h2, hhom.map_zero]
    simp

/-- The function whose integrals converge to the integral of `Φ`. -/
noncomputable def approximant (R : S.H.Repr) (x : S.L) (y : ι → S.L) (β : J → S.L)
    (q : ℕ → S.L × ℕ) (Φ : (ι ⊕ J → ℝ) → ℝ) (n : ℕ) (w : R.Ω) : ℝ :=
  Φ (Sum.elim (fun i => lg R w (y i)) fun j => infUpper R x (β j) q n w) +
    ∑ j, negBasis Φ j * infUpper R x (β j) q n w

/-- The hypotheses on the elements: `x` has support in `{0}`, the `β_j` are different elements with
support in `{s}`, where `s` is an end of the interval `[a, b]`, none of them has a support outside
of the interval, and the `y_i` have support in `{0}` or in `{s}`. -/
structure Data (S : System.{w} e) (a b s : ℚ) (x : S.L) (y : ι → S.L) (β : J → S.L) : Prop where
  ha : a < 0
  hb : 0 < b
  hs : s = a ∨ s = b
  hx : x ∈ S.supp {0}
  hxo : x ∉ S.outer a b
  hy : ∀ i, y i ∈ S.supp {0} ∨ y i ∈ S.supp {s}
  hβ : ∀ j, β j ∈ S.supp {s}
  hβo : ∀ j, β j ∉ S.outer a b
  injective : Injective β
  hxβ : ∀ j, x ≠ β j

omit [Countable S.L] [Fintype ι] [Fintype J] [DecidableEq J] in
theorem Data.lg_eq_zero (h : Data S a b s x y β) (R : S.H.Repr) {w : R.Ω}
    (h0 : ¬ IsActive R a b 0 w) (hs : ¬ IsActive R a b s w) (i : ι) : lg R w (y i) = 0 := by
  rcases h.hy i with hi | hi
  · exact lg_eq_zero_of_not_isActive R h0 (F := ∅) (by simp [IsOuter]) (by simpa using hi)
  · exact lg_eq_zero_of_not_isActive R hs (F := ∅) (by simp [IsOuter]) (by simpa using hi)

omit [Fintype ι] in
/-- At almost every place the approximants, corrected by multiples of the numbers
`log |x - β_j|`, converge to the value of `Φ`. -/
theorem Data.ae_tendsto (h : Data S a b s x y β) (hS : S.IsClosed) (R : S.H.Repr)
    (hq : ∀ n, (q n).1 ∈ S.outer a b) (hqs : ∀ κ ∈ S.outer a b, ∀ N, ∃ n, q n = (κ, N))
    (hΦ : Continuous Φ) (hhom : IsHomogeneous Φ) : ∀ᵐ w ∂R.ν,
      Tendsto (fun n => approximant R x y β q Φ n w - ∑ j, negBasis Φ j * lg R w (x - β j)) atTop
        (𝓝 (Φ (Sum.elim (fun i => lg R w (y i)) fun j => lg R w (x - β j)))) := by
  have hqx (n) : x ≠ (q n).1 := fun h1 => h.hxo (h1 ▸ hq n)
  have hqβ (j n) : (q n).1 ≠ β j := fun h1 => h.hβo j (h1 ▸ hq n)
  have hnear := ae_all_iff.2 fun j => ae_exists_outer_near R h.ha h.hb h.hs h.hx (h.hβ j)
  refine hnear.mono fun w hw => ?_
  by_cases hact : IsActive R a b 0 w ∨ IsActive R a b s w
  · -- the minima converge to the logarithms
    have h1 (j : J) : Tendsto (fun n => infUpper R x (β j) q n w) atTop
        (𝓝 (lg R w (x - β j))) := by
      refine tendsto_order.2 ⟨fun r hr => .of_forall fun n =>
        hr.trans_le (le_infUpper R hqx (hqβ j) (h.hxβ j) n w), fun r hr => ?_⟩
      obtain ⟨κ, hκ, N, hN⟩ := exists_upper_le hS R (h.hxβ j) (.inr (hw j hact)) h.hxo (h.hβo j)
        (half_pos (sub_pos.2 hr))
      obtain ⟨n₀, hn₀⟩ := hqs κ hκ N
      filter_upwards [eventually_ge_atTop n₀] with n hn
      refine (infUpper_le R x (β j) q hn w).trans_lt ?_
      rw [hn₀]
      linarith
    have h2 : Tendsto (fun n => approximant R x y β q Φ n w) atTop
        (𝓝 (Φ (Sum.elim (fun i => lg R w (y i)) fun j => lg R w (x - β j)) +
          ∑ j, negBasis Φ j * lg R w (x - β j))) := by
      refine ((hΦ.tendsto _).comp (tendsto_pi_nhds.2 fun i => ?_)).add
        (tendsto_finsetSum _ fun j _ => (h1 j).const_mul _)
      rcases i with i | j
      · exact tendsto_const_nhds
      · exact h1 j
    simpa using h2.sub_const (∑ j, negBasis Φ j * lg R w (x - β j))
  · push Not at hact
    obtain ⟨h0, hs⟩ := hact
    -- the minima and the other logarithms are `0`
    have h1 (j : J) (n : ℕ) : infUpper R x (β j) q n w = 0 := by
      refine le_antisymm ?_ (Finset.le_inf' _ _ fun i _ => ?_)
      · exact (infUpper_le R x (β j) q (Nat.zero_le n) w).trans_eq
          (upper_eq_zero R h0 hs h.hx (h.hβ j) (hq 0))
      · exact (upper_eq_zero R h0 hs h.hx (h.hβ j) (hq i)).ge
    have h2 := eq_sum_negBasis (Φ := Φ) hhom (v := fun j => lg R w (x - β j))
      (fun j => lg_sub_nonpos R h0 hs h.hx (h.hβ j) (h.hxβ j))
      fun j j' hj => lg_sub_eq_zero_of_lt R h0 hs h.hx (h.hβ j) (h.hβ j') (h.hxβ j')
        (h.injective.ne hj)
    have h3 : (fun i => lg R w (y i)) = 0 := funext (h.lg_eq_zero R h0 hs)
    have h4 : (Sum.elim 0 fun _ => 0 : ι ⊕ J → ℝ) = 0 := by
      funext i
      cases i <;> rfl
    refine tendsto_const_nhds.congr fun n => ?_
    rw [approximant, h3, h2]
    simp only [h1, h4, hhom.map_zero, mul_zero, Finset.sum_const_zero, zero_add, zero_sub, mul_neg,
      Finset.sum_neg_distrib]

omit [Countable S.L] [DecidableEq J] in
theorem measurable_comp_sumElim (R : S.H.Repr) (hΦ : Continuous Φ) {f : ι → R.Ω → ℝ}
    {g : J → R.Ω → ℝ} (hf : ∀ i, Measurable (f i)) (hg : ∀ j, Measurable (g j)) :
    Measurable fun w => Φ (Sum.elim (fun i => f i w) fun j => g j w) :=
  hΦ.measurable.comp (Measurable.of_eval fun i => by
    rcases i with i | j
    exacts [hf i, hg j])

omit [Countable S.L] in
theorem measurable_approximant (R : S.H.Repr) (hΦ : Continuous Φ) (n : ℕ) :
    Measurable (approximant R x y β q Φ n) :=
  (measurable_comp_sumElim R hΦ (fun i => measurable_lg R (y i))
    fun j => measurable_infUpper R x (β j) q n).add
      (Finset.measurable_sum _ fun j _ => (measurable_infUpper R x (β j) q n).const_mul _)

/-- A bound for the approximants that does not depend on `n`. -/
noncomputable def approximantBound (R : S.H.Repr) (x : S.L) (y : ι → S.L) (β : J → S.L)
    (q : ℕ → S.L × ℕ) (Φ : (ι ⊕ J → ℝ) → ℝ) (C : ℝ) (w : R.Ω) : ℝ :=
  C * (∑ i, |lg R w (y i)| + ∑ j, (|lg R w (x - β j)| + |upper R x (β j) (q 0) w|)) +
    ∑ j, |negBasis Φ j| * (|lg R w (x - β j)| + |upper R x (β j) (q 0) w|)

omit [Countable S.L] in
theorem integrable_approximantBound (R : S.H.Repr) (C : ℝ) :
    Integrable (approximantBound R x y β q Φ C) R.ν := by
  have h1 (j : J) : Integrable (fun w => |lg R w (x - β j)| + |upper R x (β j) (q 0) w|) R.ν :=
    (integrable_lg R _).abs.add (integrable_upper R x (β j) (q 0)).abs
  exact (((integrable_finsetSum _ fun i _ => (integrable_lg R (y i)).abs).add
    (integrable_finsetSum _ fun j _ => h1 j)).const_mul C).add
      (integrable_finsetSum _ fun j _ => (h1 j).const_mul _)

omit [Countable S.L] in
theorem Data.abs_approximant_le (h : Data S a b s x y β) (R : S.H.Repr)
    (hq : ∀ n, (q n).1 ∈ S.outer a b) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ v, |Φ v| ≤ C * ∑ i, |v i|)
    (n : ℕ) (w : R.Ω) : |approximant R x y β q Φ n w| ≤ approximantBound R x y β q Φ C w := by
  have h1 (j : J) := abs_infUpper_le R (q := q) (fun n h1 => h.hxo (by rw [h1]; exact hq n))
    (fun n h1 => h.hβo j (by rw [← h1]; exact hq n)) (h.hxβ j) n w
  refine (abs_add_le _ _).trans (add_le_add ((hC _).trans ?_) ?_)
  · rw [Fintype.sum_sum_type]
    exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (Finset.sum_le_sum fun j _ => h1 j)) hC0
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    gcongr
    exact h1 j

/-- **The integral of a homogeneous function as a limit.** The integral of `Φ`, at the logarithms of
the absolute values of the `y_i` and of the differences `x - β_j`, is the limit of the integrals of
the approximants. -/
theorem Data.tendsto_integral (h : Data S a b s x y β) (hS : S.IsClosed) (R : S.H.Repr)
    (hq : ∀ n, (q n).1 ∈ S.outer a b) (hqs : ∀ κ ∈ S.outer a b, ∀ N, ∃ n, q n = (κ, N))
    (hΦ : Continuous Φ) (hhom : IsHomogeneous Φ) :
    Tendsto (fun n => ∫ w, approximant R x y β q Φ n w ∂R.ν) atTop
      (𝓝 (∫ w, Φ (Sum.elim (fun i => lg R w (y i)) fun j => lg R w (x - β j)) ∂R.ν)) := by
  obtain ⟨C, hC0, hC⟩ := hhom.exists_bound hΦ
  have hlin : Integrable (fun w => ∑ j, negBasis Φ j * lg R w (x - β j)) R.ν :=
    integrable_finsetSum _ fun j _ => (integrable_lg R _).const_mul _
  have h0 : ∫ w, ∑ j, negBasis Φ j * lg R w (x - β j) ∂R.ν = 0 := by
    rw [integral_finsetSum _ fun j _ => (integrable_lg R _).const_mul _]
    exact Finset.sum_eq_zero fun j _ => by
      rw [integral_const_mul, integral_lg R (sub_ne_zero.2 (h.hxβ j)), mul_zero]
  have happ (n : ℕ) : Integrable (approximant R x y β q Φ n) R.ν :=
    (integrable_approximantBound R C).mono' (measurable_approximant R hΦ n).aestronglyMeasurable
      (.of_forall fun w => h.abs_approximant_le R hq hC0 hC n w)
  have h1 := tendsto_integral_of_dominated_convergence
    (F := fun n w => approximant R x y β q Φ n w - ∑ j, negBasis Φ j * lg R w (x - β j))
    (fun w => approximantBound R x y β q Φ C w + |∑ j, negBasis Φ j * lg R w (x - β j)|)
    (fun n => ((happ n).sub hlin).aestronglyMeasurable)
    ((integrable_approximantBound R C).add hlin.abs)
    (fun n => .of_forall fun w => (abs_sub _ _).trans
      (add_le_add_left (h.abs_approximant_le R hq hC0 hC n w) _))
    (h.ae_tendsto hS R hq hqs hΦ hhom)
  refine h1.congr fun n => ?_
  rw [integral_sub (happ n) hlin, h0, sub_zero]

end System

end P0160
