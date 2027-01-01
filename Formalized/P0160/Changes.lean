module

public import Formalized.P0160.PlaceBounds
public import Formalized.P0160.TensorNorm
public import Formalized.P0160.Upper

/-!
# Upper bounds for sums of products that are attained at active places

Let `0` and `s` be two positions of a system, and let `K` be the field of the elements with support
outside of the interval. We consider sums `z i = ∑ k, x k * ψ i k` for elements `x k` with the
position `0` and elements `ψ i k` with the position `s`. Every other representation of the `z i`
that comes from a change of the `x k` by an affine map over `K` gives an upper bound for
`log (max i, |z i|)` (`P0160.Change.upper`, `P0160.Change.log_iSup_le_upper`). We show that
`log (max i, |z i|)` is the infimum of these bounds at almost all places at which the field of `0`
or the field of `s` is not trivial. Here this is proved for the places that are not Archimedean, by
the theorem of `Formalized.P0160.TensorNorm`
(`P0160.System.exists_change_upper_le_of_isNonarchimedean`); for the other places see
`Formalized.P0160.ActivePlaces`.

The logarithms of the absolute values of the elements with the position `0` and of those with the
position `s` appear separately in the bounds. This is used in the integration.
-/

@[expose] public section

open P0102 Function

universe w

namespace P0160

/-- An affine change of `r` elements over a field `K`: the new elements are
`∑ k, A j k * x k + α j`, and the matrix `B` describes the change of the coefficients. -/
structure Change {L : Type*} [Field L] (K : Subfield L) (r : ℕ) where
  n : ℕ
  A : Fin (n + 1) → Fin r → K
  α : Fin (n + 1) → K
  B : Fin r → Fin (n + 1) → K

namespace Change

section Algebra

variable {L : Type*} [Field L] {K : Subfield L} {r : ℕ} (c : Change K r)

/-- The new elements. -/
def left (x : Fin r → L) (j : Fin (c.n + 1)) : L := ∑ k, (c.A j k : L) * x k + c.α j

/-- The new coefficients. -/
def right (u : Fin r → L) (j : Fin (c.n + 1)) : L := ∑ k, u k * (c.B k j : L)

/-- The change does not change the sums of products. -/
def Valid : Prop :=
  (∀ k k', ∑ j, c.B k j * c.A j k' = if k = k' then 1 else 0) ∧ ∀ k, ∑ j, c.B k j * c.α j = 0

theorem Valid.sum_left_mul_right {c : Change K r} (h : c.Valid) (x u : Fin r → L) :
    ∑ j, c.left x j * c.right u j = ∑ k, x k * u k := by
  have h1 (k k' : Fin r) : ∑ j, (c.B k j : L) * c.A j k' = if k = k' then 1 else 0 := by
    have h2 := congrArg ((↑) : K → L) (h.1 k k')
    rw [AddSubmonoidClass.coe_finsetSum] at h2
    refine h2.trans ?_
    split <;> simp
  have h2 (k : Fin r) : ∑ j, (c.B k j : L) * c.α j = 0 := by
    have h3 := congrArg ((↑) : K → L) (h.2 k)
    rw [AddSubmonoidClass.coe_finsetSum] at h3
    exact h3
  calc ∑ j, c.left x j * c.right u j
      = ∑ k, u k * (∑ k', (∑ j, (c.B k j : L) * c.A j k') * x k' + ∑ j, (c.B k j : L) * c.α j) := by
        simp only [left, right, Finset.sum_mul, Finset.mul_sum, mul_add, add_mul,
          Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun _ => Finset.univ) (by simp)]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun j _ => ?_
          ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
          ring
    _ = ∑ k, x k * u k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [h1, h2, add_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true]
        ring

/-- The change is admissible for `x` and `ψ`: the sums do not change, and no new element and no new
family of coefficients is zero. -/
structure Good {ι : Type*} (x : Fin r → L) (ψ : ι → Fin r → L) : Prop where
  valid : c.Valid
  left_ne : ∀ j, c.left x j ≠ 0
  right_ne : ∀ j, ∃ i, c.right (ψ i) j ≠ 0

instance [Countable K] : Countable (Change K r) := by
  let f : Change K r → Σ n : ℕ, (Fin (n + 1) → Fin r → K) × (Fin (n + 1) → K) ×
    (Fin r → Fin (n + 1) → K) := fun c => ⟨c.n, c.A, c.α, c.B⟩
  refine Injective.countable (f := f) fun c c' h => ?_
  rcases c with ⟨n, A, α, B⟩
  rcases c' with ⟨n', A', α', B'⟩
  simp only [f, Sigma.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  simp only [heq_eq_eq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

end Algebra

variable {e : ℝ} {L : Type w} [Field L] {H : GVFHeight e L} (R : H.Repr) {K : Subfield L} {r : ℕ}
  (c : Change K r) {ι : Type*}

/-- The factor of `log 2` in the upper bound. -/
noncomputable def coef (n N : ℕ) (j : Fin (n + 1)) : ℝ :=
  if j = 0 then 1 / (N + 1) else (n + 1) * (N + 1)

/-- The upper bound that belongs to a change. -/
noncomputable def upper (x : Fin r → L) (ψ : ι → Fin r → L) (N : ℕ) (w : R.Ω) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j : Fin (c.n + 1) =>
    lg R w (c.left x j) + Real.log (⨆ i, R.abv w (c.right (ψ i) j)) + coef c.n N j * two R w

theorem sum_exp_coef_le (n N : ℕ) :
    ∑ j : Fin (n + 1), Real.exp (-(coef n N j * Real.log 2)) ≤ 1 := by
  rw [Fin.sum_univ_succ]
  have h1 (j : Fin n) : Real.exp (-(coef n N j.succ * Real.log 2)) =
      Real.exp (-((n + 1) * (N + 1) * Real.log 2)) := by simp [coef]
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 : (n : ℝ) ≤ Real.exp (n * (N + 1) * Real.log 2) := by
    have h3 : ((2 : ℝ) ^ n) = Real.exp (n * Real.log 2) := by
      rw [Real.exp_natCast_mul, Real.exp_log two_pos]
    calc (n : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
      _ = Real.exp (n * Real.log 2) := h3
      _ ≤ _ := by
          refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ (Real.log_pos one_lt_two).le)
          nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n), (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have h3 : n * Real.exp (-((n + 1) * (N + 1) * Real.log 2)) ≤
      Real.exp (-((N + 1) * Real.log 2)) := by
    calc n * Real.exp (-((n + 1) * (N + 1) * Real.log 2))
        ≤ Real.exp (n * (N + 1) * Real.log 2) * Real.exp (-((n + 1) * (N + 1) * Real.log 2)) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = Real.exp (-((N + 1) * Real.log 2)) := by
          rw [← Real.exp_add]
          congr 1
          ring
  have h4 : Real.exp (-(coef n N 0 * Real.log 2)) = Real.exp (-(Real.log 2 / (N + 1))) := by
    simp [coef, div_eq_inv_mul]
  rw [h4]
  linarith [exp_add_exp_le_one N]

variable {R c}

/-- The upper bound. -/
theorem log_iSup_le_upper [Finite ι] {x : Fin r → L} {ψ : ι → Fin r → L} (hc : c.Good x ψ)
    (hz : ∃ i, ∑ k, x k * ψ i k ≠ 0) (N : ℕ) (w : R.Ω) :
    Real.log (⨆ i, R.abv w (∑ k, x k * ψ i k)) ≤ c.upper R x ψ N w := by
  obtain ⟨i₀, hi₀⟩ := hz
  have hne : Nonempty ι := ⟨i₀⟩
  have hbdd (y : ι → L) : BddAbove (Set.range fun i => R.abv w (y i)) :=
    (Set.finite_range _).bddAbove
  have hpos : 0 < ⨆ i, R.abv w (∑ k, x k * ψ i k) :=
    ((R.abv w).pos hi₀).trans_le (le_ciSup (hbdd fun i => ∑ k, x k * ψ i k) i₀)
  rw [Real.log_le_iff_le_exp hpos]
  refine ciSup_le fun i => ?_
  rw [← hc.valid.sum_left_mul_right]
  -- the estimate of one summand
  have hterm (j : Fin (c.n + 1)) : R.abv w (c.left x j * c.right (ψ i) j) ≤
      Real.exp (c.upper R x ψ N w - coef c.n N j * two R w) := by
    obtain ⟨i', hi'⟩ := hc.right_ne j
    have h1 : 0 < ⨆ i, R.abv w (c.right (ψ i) j) :=
      ((R.abv w).pos hi').trans_le (le_ciSup (hbdd fun i => c.right (ψ i) j) i')
    have h2 : lg R w (c.left x j) + Real.log (⨆ i, R.abv w (c.right (ψ i) j)) +
        coef c.n N j * two R w ≤ c.upper R x ψ N w :=
      Finset.le_sup' (fun j => lg R w (c.left x j) +
        Real.log (⨆ i, R.abv w (c.right (ψ i) j)) + coef c.n N j * two R w) (Finset.mem_univ j)
    calc R.abv w (c.left x j * c.right (ψ i) j)
        ≤ Real.exp (lg R w (c.left x j)) * ⨆ i, R.abv w (c.right (ψ i) j) := by
          rw [map_mul, exp_lg R w (hc.left_ne j)]
          exact mul_le_mul_of_nonneg_left
            (le_ciSup (hbdd fun i => c.right (ψ i) j) i) ((R.abv w).nonneg _)
      _ = Real.exp (lg R w (c.left x j) + Real.log (⨆ i, R.abv w (c.right (ψ i) j))) := by
          rw [Real.exp_add, Real.exp_log h1]
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  by_cases hw : IsNonarchimedean (R.abv w)
  · refine isNonarchimedean_sum_le hw _ (Real.exp_pos _).le fun j _ => (hterm j).trans ?_
    rw [two_of_isNonarchimedean R hw, mul_zero, sub_zero]
  · calc R.abv w (∑ j, c.left x j * c.right (ψ i) j)
        ≤ ∑ j, R.abv w (c.left x j * c.right (ψ i) j) := (R.abv w).sum_le _ _
      _ ≤ ∑ j, Real.exp (c.upper R x ψ N w) * Real.exp (-(coef c.n N j * Real.log 2)) := by
          refine Finset.sum_le_sum fun j _ => (hterm j).trans (le_of_eq ?_)
          rw [two_of_archimedean R hw, ← Real.exp_add, sub_eq_add_neg]
      _ ≤ Real.exp (c.upper R x ψ N w) * 1 := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_exp_coef_le _ _) (Real.exp_pos _).le
      _ = _ := mul_one _

end Change

namespace System

variable {e : ℝ} {S : System.{w} e} {a b : ℚ} (R : S.H.Repr) {r : ℕ} {ι : Type*} [Finite ι]
  {x : Fin r → S.L} {ψ : ι → Fin r → S.L}

/-- The change that belongs to an invertible matrix. -/
noncomputable def matrixChange {K : Subfield S.L} {n : ℕ}
    (V W : Matrix (Fin (n + 1)) (Fin (n + 1)) K) : Change K (n + 1) where
  n := n
  A := V
  α := fun _ => 0
  B := W

theorem matrixChange_left {K : Subfield S.L} {n : ℕ}
    (V W : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (x : Fin (n + 1) → S.L) (j : Fin (n + 1)) :
    (matrixChange V W).left x j = ∑ k, (V j k : S.L) * x k :=
  add_zero _

theorem matrixChange_right {K : Subfield S.L} {n : ℕ}
    (V W : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (u : Fin (n + 1) → S.L) (j : Fin (n + 1)) :
    (matrixChange V W).right u j = ∑ k, u k * (W k j : S.L) := rfl

theorem matrixChange_valid {K : Subfield S.L} {n : ℕ} {V W : Matrix (Fin (n + 1)) (Fin (n + 1)) K}
    (h : W * V = 1) : (matrixChange V W).Valid := by
  refine ⟨fun k k' => ?_, fun k => by simp [matrixChange]⟩
  have h1 := congrFun (congrFun h k) k'
  rwa [Matrix.mul_apply, Matrix.one_apply] at h1

/-- The upper bound at a place that is not Archimedean. -/
theorem upper_le_of_bounds {K : Subfield S.L} {c : Change K r} {w : R.Ω}
    (hw : IsNonarchimedean (R.abv w)) (hc : c.Good x ψ) {u v : ℝ}
    (h1 : ∀ j, R.abv w (c.left x j) ≤ Real.exp u)
    (h2 : ∀ i j, R.abv w (c.right (ψ i) j) ≤ Real.exp v) (N : ℕ) :
    c.upper R x ψ N w ≤ u + v := by
  refine Finset.sup'_le _ _ fun j _ => ?_
  rw [two_of_isNonarchimedean R hw, mul_zero, add_zero]
  obtain ⟨i, hi⟩ := hc.right_ne j
  have : Nonempty ι := ⟨i⟩
  refine add_le_add ?_ ?_
  · exact (Real.log_le_iff_le_exp ((R.abv w).pos (hc.left_ne j))).2 (h1 j)
  · have h3 : 0 < ⨆ i, R.abv w (c.right (ψ i) j) := ((R.abv w).pos hi).trans_le
      (le_ciSup (f := fun i => R.abv w (c.right (ψ i) j)) (Set.finite_range _).bddAbove i)
    exact (Real.log_le_iff_le_exp h3).2 (ciSup_le fun i => h2 i j)

/-- The bounds are attained at the places that are not Archimedean, if one of the two fields is not
trivial. -/
theorem exists_change_upper_le_of_isNonarchimedean {s : ℚ} {w : R.Ω}
    (hw : IsNonarchimedean (R.abv w)) (hrec : Recurs R a b s 0 w ∨ Recurs R a b 0 s w)
    (hx : ∀ k, x k ∈ S.sector a b {0}) (hψ : ∀ i k, ψ i k ∈ S.sector a b {s})
    (hxli : ∀ c : Fin r → S.sector a b ∅, ∑ k, (c k : S.L) * x k = 0 → c = 0)
    (hψli : ∀ c : Fin r → S.sector a b ∅, (∀ i, ∑ k, (c k : S.L) * ψ i k = 0) → c = 0)
    (hz : ∃ i, ∑ k, x k * ψ i k ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : Change (S.sector a b ∅) r, c.Good x ψ ∧ ∃ N,
      c.upper R x ψ N w ≤ Real.log (⨆ i, R.abv w (∑ k, x k * ψ i k)) + ε := by
  obtain ⟨i₀, hi₀⟩ := hz
  have hne : Nonempty ι := ⟨i₀⟩
  have hpos : 0 < ⨆ i, R.abv w (∑ k, x k * ψ i k) := ((R.abv w).pos hi₀).trans_le
    (le_ciSup (f := fun i => R.abv w (∑ k, x k * ψ i k)) (Set.finite_range _).bddAbove i₀)
  rcases r with _ | n
  · simp at hi₀
  have hli0 {V : Matrix (Fin (n + 1)) (Fin (n + 1)) (S.sector a b ∅)} (hV : V.det ≠ 0) (j) :
      (fun k => V j k) ≠ 0 := fun h =>
    hV (Matrix.det_eq_zero_of_row_eq_zero j fun k => congrFun h k)
  have hinv {V : Matrix (Fin (n + 1)) (Fin (n + 1)) (S.sector a b ∅)} (hV : V.det ≠ 0) (j) :
      (fun k => V⁻¹ k j) ≠ 0 := fun h => by
    have h1 : V⁻¹.det = 0 := Matrix.det_eq_zero_of_column_eq_zero j fun k => congrFun h k
    have h2 := congrArg Matrix.det (Matrix.mul_nonsing_inv V (isUnit_iff_ne_zero.2 hV))
    rw [Matrix.det_mul, h1, mul_zero, Matrix.det_one] at h2
    exact zero_ne_one h2
  rcases hrec with hrec | hrec
  · obtain ⟨V, hV, h1, h2⟩ := exists_matrix_of_active R hrec (x := fun _ : Unit => x)
      (fun _ k => hx k) hψ hψli (half_pos hε)
    have hgood : (matrixChange V V⁻¹).Good x ψ := by
      refine ⟨matrixChange_valid (Matrix.nonsing_inv_mul V (isUnit_iff_ne_zero.2 hV)),
        fun j h => hli0 hV j (hxli _ ((matrixChange_left V V⁻¹ x j).symm.trans h)), fun j => ?_⟩
      · by_contra hcon
        push Not at hcon
        exact hinv hV j (hψli _ fun i => by
          rw [← hcon i]
          exact Finset.sum_congr rfl fun k _ => mul_comm _ _)
    refine ⟨_, hgood, 0, (upper_le_of_bounds R hw hgood
      (u := Real.log (⨆ i, R.abv w (∑ k, x k * ψ i k)) + ε / 2) (v := ε / 2) (fun j => ?_)
      (fun i j => h2 i j) 0).trans (by linarith)⟩
    rw [Real.exp_add, Real.exp_log hpos, mul_comm]
    exact (le_of_eq (congrArg _ (matrixChange_left V V⁻¹ x j))).trans (h1 () j)
  · obtain ⟨V, hV, h1, h2⟩ := exists_matrix_of_active R hrec (x := ψ) hψ
      (ψ := fun _ : Unit => x) (fun _ k => hx k) (fun c hc => hxli c (hc ())) (half_pos hε)
    have hgood : (matrixChange V⁻¹.transpose V.transpose).Good x ψ := by
      refine ⟨matrixChange_valid (by rw [← Matrix.transpose_mul,
        Matrix.nonsing_inv_mul V (isUnit_iff_ne_zero.2 hV), Matrix.transpose_one]),
        fun j h => hinv hV j
          (hxli _ ((matrixChange_left V⁻¹.transpose V.transpose x j).symm.trans h)), fun j => ?_⟩
      · by_contra hcon
        push Not at hcon
        exact hli0 hV j (hψli _ fun i => by
          rw [← hcon i]
          exact Finset.sum_congr rfl fun k _ => mul_comm _ _)
    refine ⟨_, hgood, 0, (upper_le_of_bounds R hw hgood (u := ε / 2)
      (v := ε / 2 + Real.log (⨆ i, R.abv w (∑ k, x k * ψ i k))) (fun j => ?_) (fun i j => ?_)
      0).trans (by linarith)⟩
    · refine le_trans (le_of_eq (congrArg _ ?_)) (h2 () j)
      exact (matrixChange_left V⁻¹.transpose V.transpose x j).trans
        (Finset.sum_congr rfl fun k _ => mul_comm _ _)
    · rw [Real.exp_add, Real.exp_log hpos]
      refine ((le_of_eq (congrArg _ ?_)).trans (h1 i j)).trans ?_
      · exact (matrixChange_right V⁻¹.transpose V.transpose (ψ i) j).trans
          (Finset.sum_congr rfl fun k _ => mul_comm _ _)
      · refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        rw [ciSup_unique]
        refine le_trans (le_of_eq ?_) (le_ciSup (f := fun i => R.abv w (∑ k, x k * ψ i k))
          (Set.finite_range _).bddAbove i)
        simp only [mul_comm]

end System

end P0160
