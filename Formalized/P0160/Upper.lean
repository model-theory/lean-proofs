module

public import Formalized.P0160.Outer
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Upper bounds for the absolute value of a difference

Let `x`, `β` and `κ` be elements of a field with an absolute value from the representation of a
global height, and let `N` be a natural number. We consider the number

`max(log |x - κ| + (N + 1) z, log |κ - β| + z / (N + 1))`, where `z = max(log |2|, 0)`.

It is an upper bound for `log |x - β|`. If the absolute value is not Archimedean, this is the
ultrametric inequality, and `z = 0`. If it is Archimedean, then `z = log 2`, and this follows from
the triangle inequality. The upper bounds are built from the logarithms of the absolute values of
elements by linear combinations and maxima. This is the reason why we use them, and not
`log (|x - κ| + |κ - β|)`.

## Main definitions and results

* `P0160.upper R x β q w`: the upper bound for `q = (κ, N)`.
* `P0160.lg_sub_le_upper`: it is an upper bound.
* `P0160.System.exists_upper_le`: at almost every place of the kind that is considered in
  `Formalized.P0160.Outer`, the number `log |x - β|` is the infimum of these upper bounds, for `κ`
  with support outside of the interval.
-/

@[expose] public section

open P0102 MeasureTheory Set ConeLaw Function Filter Topology

universe w

namespace P0160

section Field

variable {e : ℝ} {L : Type w} [Field L] {H : GVFHeight e L} (R : H.Repr)

theorem lg_le_lg (w : R.Ω) {c d : L} (hc : c ≠ 0) (h : R.abv w c ≤ R.abv w d) :
    lg R w c ≤ lg R w d :=
  Real.log_le_log ((R.abv w).pos hc) h

theorem lg_add_le_max {w : R.Ω} (hw : IsNonarchimedean (R.abv w)) {c d : L} (h : c + d ≠ 0) :
    lg R w (c + d) ≤ max (lg R w c) (lg R w d) := by
  rcases le_total (R.abv w c) (R.abv w d) with h1 | h1
  · exact (lg_le_lg R w h ((hw c d).trans (max_le h1 le_rfl))).trans (le_max_right _ _)
  · exact (lg_le_lg R w h ((hw c d).trans (max_le le_rfl h1))).trans (le_max_left _ _)

theorem lg_two_of_isNonarchimedean {w : R.Ω} (hw : IsNonarchimedean (R.abv w)) :
    lg R w 2 ≤ 0 := by
  refine Real.log_nonpos ((R.abv w).nonneg _) ?_
  have h := hw 1 1
  rwa [map_one, max_self, one_add_one_eq_two] at h

theorem lg_two_of_archimedean {w : R.Ω} (hw : ¬ IsNonarchimedean (R.abv w)) :
    lg R w 2 = Real.log 2 := by
  obtain ⟨φ, hφ⟩ := R.exists_ringHom w hw
  rw [lg, hφ, map_ofNat, Complex.norm_ofNat]

/-- The number `max(log |2|, 0)`, which is `log 2` at the Archimedean places and `0` at the other
ones. -/
noncomputable def two (w : R.Ω) : ℝ := max (lg R w 2) 0

theorem two_nonneg (w : R.Ω) : 0 ≤ two R w := le_max_right _ _

theorem two_of_isNonarchimedean {w : R.Ω} (hw : IsNonarchimedean (R.abv w)) : two R w = 0 :=
  max_eq_right (lg_two_of_isNonarchimedean R hw)

theorem two_of_archimedean {w : R.Ω} (hw : ¬ IsNonarchimedean (R.abv w)) :
    two R w = Real.log 2 := by
  rw [two, lg_two_of_archimedean R hw, max_eq_left (Real.log_nonneg one_le_two)]

/-- The upper bound for `log |x - β|` that belongs to `q = (κ, N)`. -/
noncomputable def upper (x β : L) (q : L × ℕ) (w : R.Ω) : ℝ :=
  max (lg R w (x - q.1) + (q.2 + 1) * two R w) (lg R w (q.1 - β) + two R w / (q.2 + 1))

theorem exp_add_exp_le_one (N : ℕ) :
    Real.exp (-((N + 1) * Real.log 2)) + Real.exp (-(Real.log 2 / (N + 1))) ≤ 1 := by
  have hN : (0 : ℝ) < N + 1 := by positivity
  have h1 : Real.exp (-((N + 1) * Real.log 2)) = (1 / 2) ^ (N + 1) := by
    rw [Real.exp_neg, show (N + 1) * Real.log 2 = ((N + 1 : ℕ) : ℝ) * Real.log 2 by push_cast; ring,
      Real.exp_natCast_mul, Real.exp_log two_pos, one_div, inv_pow]
  have h2 : Real.exp (-(Real.log 2 / (N + 1))) ^ (N + 1) = 1 / 2 := by
    rw [← Real.exp_natCast_mul]
    push_cast
    rw [mul_neg, mul_div_cancel₀ _ hN.ne', Real.exp_neg, Real.exp_log two_pos, one_div]
  have h3 := one_add_mul_le_pow (a := Real.exp (-(Real.log 2 / (N + 1))) - 1)
    (by linarith [Real.exp_pos (-(Real.log 2 / (N + 1)))]) (N + 1)
  rw [add_sub_cancel, h2] at h3
  push_cast at h3
  have h4 : ((1 : ℝ) / 2) ^ (N + 1) * (2 * (N + 1)) ≤ 1 := by
    have h5 : ((N : ℝ) + 1) ≤ 2 ^ N := by exact_mod_cast Nat.lt_two_pow_self (n := N)
    rw [one_div, inv_pow, pow_succ, inv_mul_le_iff₀ (by positivity)]
    linarith
  rw [h1]
  have h6 : (N + 1 : ℝ) * ((1 / 2) ^ (N + 1) + Real.exp (-(Real.log 2 / (N + 1)))) ≤
      (N + 1) * 1 := by
    linarith
  exact le_of_mul_le_mul_left h6 hN

theorem lg_sub_le_upper {x β : L} {q : L × ℕ} (hx : x ≠ q.1) (hβ : q.1 ≠ β) (h : x ≠ β)
    (w : R.Ω) : lg R w (x - β) ≤ upper R x β q w := by
  have hx' := sub_ne_zero.2 hx
  have hβ' := sub_ne_zero.2 hβ
  have h' : x - q.1 + (q.1 - β) = x - β := sub_add_sub_cancel _ _ _
  by_cases hw : IsNonarchimedean (R.abv w)
  · have h1 := lg_add_le_max R hw (by rw [h']; exact sub_ne_zero.2 h)
    rw [h'] at h1
    rw [upper, two_of_isNonarchimedean R hw]
    simpa using h1
  · rw [upper, two_of_archimedean R hw]
    set t := max (lg R w (x - q.1) + (q.2 + 1) * Real.log 2)
      (lg R w (q.1 - β) + Real.log 2 / (q.2 + 1)) with ht
    have h1 : R.abv w (x - q.1) ≤ Real.exp t * Real.exp (-((q.2 + 1) * Real.log 2)) := by
      rw [← Real.exp_add, ← exp_lg R w hx']
      have := le_max_left (lg R w (x - q.1) + (q.2 + 1) * Real.log 2)
        (lg R w (q.1 - β) + Real.log 2 / (q.2 + 1))
      exact Real.exp_le_exp.2 (by linarith)
    have h2 : R.abv w (q.1 - β) ≤ Real.exp t * Real.exp (-(Real.log 2 / (q.2 + 1))) := by
      rw [← Real.exp_add, ← exp_lg R w hβ']
      have := le_max_right (lg R w (x - q.1) + (q.2 + 1) * Real.log 2)
        (lg R w (q.1 - β) + Real.log 2 / (q.2 + 1))
      exact Real.exp_le_exp.2 (by linarith)
    refine (Real.log_le_iff_le_exp ((R.abv w).pos (sub_ne_zero.2 h))).2 ?_
    calc R.abv w (x - β) ≤ R.abv w (x - q.1) + R.abv w (q.1 - β) := by
          rw [← h']
          exact (R.abv w).add_le _ _
      _ ≤ Real.exp t * (Real.exp (-((q.2 + 1) * Real.log 2)) +
            Real.exp (-(Real.log 2 / (q.2 + 1)))) := by
          rw [mul_add]
          exact add_le_add h1 h2
      _ ≤ Real.exp t * 1 := by
          gcongr
          exact exp_add_exp_le_one q.2
      _ = Real.exp t := mul_one _

end Field

namespace System

variable {e : ℝ} {S : System.{w} e} {a b s : ℚ} {x β : S.L}

/-- Let `w` be an Archimedean place, or a place where `log |x - β|` is a limit as in
`P0160.System.ae_exists_outer_near`. Then `log |x - β|` is the infimum of the upper bounds. -/
theorem exists_upper_le (hS : S.IsClosed) (R : S.H.Repr) (hxβ : x ≠ β) {w : R.Ω}
    (hw : ¬ IsNonarchimedean (R.abv w) ∨ ∀ ε > 0, ∃ κ ∈ S.outer a b,
      |lg R w (x - κ) - lg R w (x - β)| < ε ∨ |lg R w (κ - β) - lg R w (x - β)| < ε)
    (hx : x ∉ S.outer a b) (hβ : β ∉ S.outer a b) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ ∈ S.outer a b, ∃ N : ℕ, upper R x β (κ, N) w ≤ lg R w (x - β) + ε := by
  have hxβ' := sub_ne_zero.2 hxβ
  by_cases hna : IsNonarchimedean (R.abv w)
  · obtain ⟨κ, hκ, h⟩ := hw.resolve_left (not_not.2 hna) ε hε
    have hxκ : x - κ ≠ 0 := sub_ne_zero.2 fun h => hx (h ▸ hκ)
    have hκβ : κ - β ≠ 0 := sub_ne_zero.2 fun h => hβ (h ▸ hκ)
    refine ⟨κ, hκ, 0, ?_⟩
    rw [upper, two_of_isNonarchimedean R hna, mul_zero, zero_div, add_zero, add_zero]
    rcases h with h | h
    · have h1 := (abs_lt.1 h).2
      have h2 : lg R w (κ - β) ≤ max (lg R w (κ - x)) (lg R w (x - β)) := by
        have := lg_add_le_max R hna (c := κ - x) (d := x - β) (by rwa [sub_add_sub_cancel])
        rwa [sub_add_sub_cancel] at this
      rw [lg_sub_comm R w κ x] at h2
      exact max_le (by linarith) (h2.trans (max_le (by linarith) (by linarith)))
    · have h1 := (abs_lt.1 h).2
      have h2 : lg R w (x - κ) ≤ max (lg R w (x - β)) (lg R w (β - κ)) := by
        have := lg_add_le_max R hna (c := x - β) (d := β - κ) (by rwa [sub_add_sub_cancel])
        rwa [sub_add_sub_cancel] at this
      rw [lg_sub_comm R w β κ] at h2
      exact max_le (h2.trans (max_le (by linarith) (by linarith))) (by linarith)
  · have h2 := Real.log_pos one_lt_two
    obtain ⟨N, hN⟩ := exists_nat_gt (Real.log 2 / (ε / 2))
    have hN' : Real.log 2 / (N + 1) ≤ ε / 2 := by
      rw [div_lt_iff₀ (by positivity)] at hN
      rw [div_le_iff₀ (by positivity)]
      linarith [mul_comm (N : ℝ) (ε / 2)]
    have hA : 0 < R.abv w (x - β) := (R.abv w).pos hxβ'
    obtain ⟨κ, hκ, h⟩ := exists_outer_near_of_archimedean hS R hna a b x
      (δ := min (R.abv w (x - β) * Real.exp (-((N + 1) * Real.log 2)))
        (R.abv w (x - β) * (Real.exp (ε / 2) - 1))) (lt_min (by positivity)
          (mul_pos hA (by linarith [Real.add_one_lt_exp (half_pos hε).ne'])))
    have hxκ : x - κ ≠ 0 := sub_ne_zero.2 fun h => hx (h ▸ hκ)
    have hκβ : κ - β ≠ 0 := sub_ne_zero.2 fun h => hβ (h ▸ hκ)
    refine ⟨κ, hκ, N, ?_⟩
    rw [upper, two_of_archimedean R hna]
    refine max_le ?_ ?_
    · have h3 := (Real.log_le_log ((R.abv w).pos hxκ) (h.le.trans (min_le_left _ _)))
      rw [Real.log_mul hA.ne' (Real.exp_ne_zero _), Real.log_exp] at h3
      change lg R w (x - κ) ≤ lg R w (x - β) + _ at h3
      change lg R w (x - κ) + _ ≤ _
      linarith
    · have h3 : R.abv w (κ - β) ≤ R.abv w (x - β) * Real.exp (ε / 2) := by
        calc R.abv w (κ - β) = R.abv w ((κ - x) + (x - β)) := by rw [sub_add_sub_cancel]
          _ ≤ R.abv w (κ - x) + R.abv w (x - β) := (R.abv w).add_le _ _
          _ ≤ R.abv w (x - β) * (Real.exp (ε / 2) - 1) + R.abv w (x - β) := by
              rw [(R.abv w).map_sub κ x]
              gcongr
              exact h.le.trans (min_le_right _ _)
          _ = R.abv w (x - β) * Real.exp (ε / 2) := by ring
      have h4 := Real.log_le_log ((R.abv w).pos hκβ) h3
      rw [Real.log_mul hA.ne' (Real.exp_ne_zero _), Real.log_exp] at h4
      change lg R w (κ - β) ≤ lg R w (x - β) + _ at h4
      change lg R w (κ - β) + _ ≤ _
      linarith

/-- A place that is trivial on all elements with support in `F ∪ {0}` or in `F ∪ {s}`, for all
finite sets `F` outside of the interval, is not Archimedean, and the upper bounds are `0`. -/
theorem isNonarchimedean_of_not_isActive (R : S.H.Repr) {w : R.Ω} {i : ℚ}
    (h : ¬ IsActive R a b i w) : IsNonarchimedean (R.abv w) := by
  by_contra hw
  refine h ⟨∅, by simp [IsOuter], 2, ofNat_mem _ 2, ?_⟩
  rw [lg_two_of_archimedean R hw]
  exact (Real.log_pos one_lt_two).ne'

theorem lg_eq_zero_of_not_isActive (R : S.H.Repr) {w : R.Ω} {i : ℚ} (h : ¬ IsActive R a b i w)
    {F : Finset ℚ} (hF : IsOuter a b F) {c : S.L} (hc : c ∈ S.supp (insert i F)) :
    lg R w c = 0 := by
  by_contra h1
  exact h ⟨F, hF, c, hc, h1⟩

theorem upper_eq_zero (R : S.H.Repr) {w : R.Ω} (h0 : ¬ IsActive R a b 0 w)
    (hs : ¬ IsActive R a b s w) (hx : x ∈ S.supp {0}) (hβ : β ∈ S.supp {s}) {q : S.L × ℕ}
    (hq : q.1 ∈ S.outer a b) : upper R x β q w = 0 := by
  obtain ⟨F, hF, hκ⟩ := hq
  rw [upper, two_of_isNonarchimedean R (isNonarchimedean_of_not_isActive R h0),
    lg_eq_zero_of_not_isActive R h0 hF (sub_mem (mem_supp_of_subset (by simp) hx)
      (mem_supp_of_subset (by simp) hκ)),
    lg_eq_zero_of_not_isActive R hs hF (sub_mem (mem_supp_of_subset (by simp) hκ)
      (mem_supp_of_subset (by simp) hβ))]
  simp

/-- At a place as in the previous theorem `log |x - β| ≤ 0`, and it is negative for at most one of
several different elements `β`. -/
theorem lg_sub_nonpos (R : S.H.Repr) {w : R.Ω} (h0 : ¬ IsActive R a b 0 w)
    (hs : ¬ IsActive R a b s w) (hx : x ∈ S.supp {0}) (hβ : β ∈ S.supp {s}) (hxβ : x ≠ β) :
    lg R w (x - β) ≤ 0 := by
  have h1 := lg_add_le_max R (isNonarchimedean_of_not_isActive R h0) (c := x) (d := -β)
    (by rwa [← sub_eq_add_neg, sub_ne_zero])
  rwa [← sub_eq_add_neg, lg_neg,
    lg_eq_zero_of_not_isActive R h0 (F := ∅) (c := x) (by simp [IsOuter]) (by simpa using hx),
    lg_eq_zero_of_not_isActive R hs (F := ∅) (c := β) (by simp [IsOuter]) (by simpa using hβ),
    max_self] at h1

theorem lg_sub_eq_zero_of_lt (R : S.H.Repr) {w : R.Ω} (h0 : ¬ IsActive R a b 0 w)
    (hs : ¬ IsActive R a b s w) (hx : x ∈ S.supp {0}) (hβ : β ∈ S.supp {s}) {β' : S.L}
    (hβ' : β' ∈ S.supp {s}) (hxβ' : x ≠ β') (hββ' : β ≠ β') (h : lg R w (x - β) < 0) :
    lg R w (x - β') = 0 := by
  refine le_antisymm (lg_sub_nonpos R h0 hs hx hβ' hxβ') ?_
  by_contra! h1
  have h2 := lg_add_le_max R (isNonarchimedean_of_not_isActive R h0) (c := β - x) (d := x - β')
    (by rwa [sub_add_sub_cancel, sub_ne_zero])
  rw [sub_add_sub_cancel, lg_sub_comm R w β x, lg_eq_zero_of_not_isActive R hs (F := ∅)
    (by simp [IsOuter]) (by simpa using sub_mem hβ hβ')] at h2
  exact absurd h2 (not_le.2 (max_lt h h1))

end System

end P0160
