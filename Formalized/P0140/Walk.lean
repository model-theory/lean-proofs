module

public import Formalized.P0140.Mean
public import Mathlib.Analysis.Normed.Group.Basic

/-!
# Random walks in a normed space

Let `m` be a mean on `X`, and let `h : X → B` be a bounded map into a normed space. We consider the
expected norm of the sum of `h (a i)` for a random sample `a` of length `n`, that is, the number
`m.pow n (fun a => ‖∑ i, h (a i)‖)`.

* This number is subadditive in `n`, so it is bounded by a linear function of `n` whose slope is
  determined by one value (`P0140.Mean.pow_norm_sum_le`).
* If `F` is the barycentre of `h`, then the expected norm of `∑ i, (h (a i) - F)` for samples of
  length `n` is at most the expected norm of the difference of two independent samples of length `n`
  (`P0140.Mean.pow_symmetrization`).
* If the steps are real numbers of absolute value at most `1` and have mean zero, then the expected
  absolute value of the sum of `n` steps is at most `√n` (`P0140.Mean.pow_abs_sum_le`).

That `F` is the barycentre of `h` is expressed by the inequality `‖w + F‖ ≤ m (fun x => ‖w + h x‖)`
for all vectors `w`, which is what we need.
-/

public section

open Set Filter Topology

namespace P0140

namespace Mean

variable {X : Type*} {B : Type*} [SeminormedAddCommGroup B] (m : Mean X)
  {h : X → B} {H : ℝ}

/-- One step of the random walk, as an operator on the functions on `B`. -/
@[expose] def step (h : X → B) : Module.End ℝ (B → ℝ) where
  toFun g w := m fun x => g (w + h x)
  map_add' g g' := by ext w; exact map_add m _ _
  map_smul' r g := by ext w; exact map_smul m r _

theorem step_apply (h : X → B) (g : B → ℝ) (w : B) : m.step h g w = m fun x => g (w + h x) := rfl

/-- The expected value after `n` steps is given by the `n`-th power of the operator. -/
theorem pow_walk (h : X → B) (n : ℕ) (g : B → ℝ) (w : B) :
    m.pow n (fun a => g (w + ∑ i, h (a i))) = (m.step h ^ n) g w := by
  induction n generalizing g w with
  | zero => simp
  | succ n ih =>
    rw [pow_succ_apply, pow_succ, mul_apply_eq_comp, ← ih]
    congr 1
    ext c
    rw [step_apply]
    congr 1
    ext a
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    congr 1
    abel

theorem norm_sum_le_mul (hH : ∀ x, ‖h x‖ ≤ H) {n : ℕ} (a : Fin n → X) :
    ‖∑ i, h (a i)‖ ≤ n * H := by
  simpa using norm_sum_le_of_le Finset.univ fun i _ => hH (a i)

theorem abs_norm_add_sum_le (hH : ∀ x, ‖h x‖ ≤ H) {n : ℕ} (w : B) (a : Fin n → X) :
    |‖w + ∑ i, h (a i)‖| ≤ ‖w‖ + n * H := by
  rw [abs_norm]
  exact (norm_add_le _ _).trans (add_le_add_right (norm_sum_le_mul hH a) _)

theorem pow_norm_sum_nonneg (hH : ∀ x, ‖h x‖ ≤ H) (n : ℕ) :
    0 ≤ m.pow n fun a => ‖∑ i, h (a i)‖ :=
  (m.pow n).nonneg' _ ⟨n * H, norm_sum_le_mul hH⟩ fun _ => norm_nonneg _

/-- The expected norm is subadditive in the number of steps. -/
theorem pow_norm_sum_add_le (hH : ∀ x, ‖h x‖ ≤ H) (k l : ℕ) :
    m.pow (k + l) (fun a => ‖∑ i, h (a i)‖) ≤
      m.pow k (fun a => ‖∑ i, h (a i)‖) + m.pow l (fun a => ‖∑ i, h (a i)‖) := by
  have h1 := m.pow_walk h (k + l) norm 0
  rw [pow_add, mul_apply_eq_comp, ← pow_walk] at h1
  simp only [zero_add] at h1
  rw [h1, ← map_const (m.pow k) (m.pow l fun a => ‖∑ i, h (a i)‖), ← map_fun_add]
  have h2 : ∀ w : B, (m.step h ^ l) norm w ≤ ‖w‖ + m.pow l fun a => ‖∑ i, h (a i)‖ := by
    intro w
    rw [← pow_walk]
    refine ((m.pow l).mono (abs_norm_add_sum_le hH w) (D := ‖w‖ + l * H) (fun a => ?_)
      fun a => norm_add_le _ _).trans_eq ?_
    · rw [abs_of_nonneg (by positivity)]
      exact add_le_add_right (norm_sum_le_mul hH a) _
    · rw [map_fun_add, map_const]
  refine (m.pow k).mono (C := k * H + l * H) (D := k * H + l * H) (fun a => ?_) (fun a => ?_)
    fun a => h2 _
  · rw [← pow_walk]
    refine (m.pow l).abs_map_le fun b => (abs_norm_add_sum_le hH _ b).trans ?_
    exact add_le_add_left (norm_sum_le_mul hH a) _
  · refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_norm]
      exact norm_sum_le_mul hH a
    · refine (m.pow l).abs_map_le fun b => ?_
      rw [abs_norm]
      exact norm_sum_le_mul hH b

/-- One value of the expected norm bounds all others. -/
theorem pow_norm_sum_le (hH : ∀ x, ‖h x‖ ≤ H) (hH0 : 0 ≤ H) {k : ℕ} (hk : 0 < k) (n : ℕ) :
    m.pow n (fun a => ‖∑ i, h (a i)‖) ≤
      (m.pow k fun a => ‖∑ i, h (a i)‖) / k * n + k * H := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have h0 := m.pow_norm_sum_nonneg hH k
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n k with hn | hn
    · have h1 := (abs_le.1 ((m.pow n).abs_map_le (F := fun a => ‖∑ i, h (a i)‖) (C := n * H)
        fun a => by
          rw [abs_norm]
          exact norm_sum_le_mul hH a)).2
      have h2 : (n : ℝ) * H ≤ k * H :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.2 hn.le) hH0
      have h3 : 0 ≤ (m.pow k fun a => ‖∑ i, h (a i)‖) / k * n := by positivity
      linarith
    · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hn
      have h1 := ih l (by omega)
      have h2 := m.pow_norm_sum_add_le hH k l
      push_cast
      rw [mul_add, div_mul_cancel₀ _ hk'.ne']
      linarith

/-- Symmetrization: if `F` is the barycentre of `h`, then the expected distance between a sum of `k`
values of `h` and `k • F` is at most the expected distance between two such sums. -/
theorem pow_symmetrization (hH : ∀ x, ‖h x‖ ≤ H) {F : B}
    (hF : ∀ w, ‖w + F‖ ≤ m fun x => ‖w + h x‖) (k l : ℕ) (w : B) (g : ℕ → X → B)
    (hg : ∀ i < k, g i = h) (hg' : ∀ i, k ≤ i → g i = fun x => -h x) :
    m.pow l (fun a => ‖w + k • F - ∑ i, h (a i)‖) ≤
      m.pow (l + k) (fun a => ‖w + ∑ i : Fin (l + k), g i (a i)‖) := by
  have hgH : ∀ i x, ‖g i x‖ ≤ H := by
    intro i x
    rcases lt_or_ge i k with hi | hi
    · rw [hg i hi]
      exact hH x
    · rw [hg' i hi, norm_neg]
      exact hH x
  have hsum : ∀ (n : ℕ) (g : ℕ → X → B), (∀ i x, ‖g i x‖ ≤ H) → ∀ (w : B) (a : Fin n → X),
      |‖w + ∑ i : Fin n, g i (a i)‖| ≤ ‖w‖ + n * H := by
    intro n g hg w a
    rw [abs_norm]
    refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    simpa using norm_sum_le_of_le (Finset.univ : Finset (Fin n)) fun i _ => hg i.1 (a i)
  induction k generalizing w g with
  | zero =>
    refine le_of_eq (congrArg _ (funext fun a => congrArg _ ?_))
    simp only [fun i => hg' i (Nat.zero_le i), Finset.sum_neg_distrib, zero_smul, add_zero]
    exact sub_eq_add_neg _ _
  | succ k ih =>
    have h1 := ih (w + F) (fun i => g (i + 1)) (fun i hi => hg _ (by omega))
      (fun i hi => hg' _ (by omega)) fun i => hgH _
    refine le_trans (le_of_eq (congrArg _ (funext fun a => congrArg _ ?_))) (h1.trans ?_)
    · rw [succ_nsmul]
      abel
    · change _ ≤ m.pow (l + k + 1) fun a => ‖w + ∑ i : Fin (l + k + 1), g i (a i)‖
      rw [pow_succ_apply]
      have key : ∀ (c : Fin (l + k) → X) (x : X),
          w + ∑ i : Fin (l + k + 1), g i ((Fin.cons x c : Fin (l + k + 1) → X) i) =
            w + ∑ i : Fin (l + k), g (i + 1) (c i) + h x := by
        intro c x
        rw [Fin.sum_univ_succ, Fin.cons_zero, Fin.val_zero, hg 0 k.succ_pos]
        simp only [Fin.cons_succ, Fin.val_succ]
        abel
      simp only [key]
      refine (m.pow (l + k)).mono (hsum _ _ (fun i => hgH _) _)
        (D := ‖w‖ + (l + k : ℕ) * H + H) (fun c => m.abs_map_le fun x => ?_) fun c => ?_
      · rw [abs_norm]
        refine (norm_add_le _ _).trans (add_le_add ?_ (hH x))
        simpa using hsum _ _ (fun i => hgH (i + 1)) w c
      · rw [add_right_comm]
        exact hF _

/-- The variance of a sum of steps with mean zero. -/
theorem pow_sq_sum_le {u : X → ℝ} (hu : ∀ x, |u x| ≤ 1) (hu0 : m u = 0) (n : ℕ) (s : ℝ) :
    m.pow n (fun a => (s + ∑ i, u (a i)) ^ 2) ≤ s ^ 2 + n := by
  have hsum : ∀ {n : ℕ} (a : Fin n → X), |∑ i, u (a i)| ≤ n := fun {n} a => by
    simpa using norm_sum_le_mul (h := u) hu a
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    have h1 : ∀ t : ℝ, m (fun x => (t + u x) ^ 2) ≤ t ^ 2 + 1 := by
      intro t
      have h2 : m (fun x => (t + u x) ^ 2) = t ^ 2 + m fun x => u x ^ 2 := by
        have h3 : (fun x => (t + u x) ^ 2) = fun x => t ^ 2 + (2 * t * u x + u x ^ 2) := by
          ext x
          ring
        rw [h3, map_fun_add, map_const, map_fun_add, map_const_mul, hu0, mul_zero, zero_add]
      have h4 := (abs_le.1 (m.abs_map_le (F := fun x => u x ^ 2) (C := 1) fun x => by
        rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (hu x))).2
      linarith
    have h5 : ∀ (c : Fin n → X) (x : X),
        (s + ∑ i, u ((Fin.cons x c : Fin (n + 1) → X) i)) ^ 2 =
          ((s + ∑ i, u (c i)) + u x) ^ 2 := by
      intro c x
      rw [Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
      ring
    rw [pow_succ_apply]
    simp only [h5]
    have h6 : ∀ c : Fin n → X, |s + ∑ i, u (c i)| ≤ |s| + n := fun c =>
      (abs_add_le _ _).trans (add_le_add_right (hsum c) _)
    refine ((m.pow n).mono (C := (|s| + n + 1) ^ 2) (D := (|s| + n) ^ 2 + 1)
      (fun c => m.abs_map_le fun x => ?_) (fun c => ?_) fun c => h1 _).trans ?_
    · rw [abs_pow]
      gcongr
      exact (abs_add_le _ _).trans (add_le_add (h6 c) (hu x))
    · rw [abs_of_nonneg (by positivity), ← sq_abs]
      gcongr
      exact h6 c
    · rw [map_fun_add, map_const]
      push_cast
      linarith [ih s]

/-- The expected absolute value of a sum of `n` bounded steps with mean zero is at most `√n`. -/
theorem pow_abs_sum_le {u : X → ℝ} (hu : ∀ x, |u x| ≤ 1) (hu0 : m u = 0) (n : ℕ) :
    m.pow n (fun a => |∑ i, u (a i)|) ≤ √n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have hn' : (0 : ℝ) < √n := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  have hsum : ∀ {n : ℕ} (a : Fin n → X), |∑ i, u (a i)| ≤ n := fun {n} a => by
    simpa using norm_sum_le_mul (h := u) hu a
  have h1 := m.pow_sq_sum_le hu hu0 n 0
  simp only [zero_add] at h1
  have h2 : m.pow n (fun a => |∑ i, u (a i)|) ≤
      m.pow n fun a => (2 * √n)⁻¹ * (∑ i, u (a i)) ^ 2 + √n / 2 := by
    refine (m.pow n).mono (C := n) (D := (2 * √n)⁻¹ * (n : ℝ) ^ 2 + √n / 2)
      (fun a => by rw [abs_abs]; exact hsum a) (fun a => ?_) fun a => ?_
    · rw [abs_of_nonneg (by positivity), ← sq_abs]
      gcongr
      exact hsum a
    · rw [← sq_abs (∑ i, u (a i))]
      set t := |∑ i, u (a i)|
      have h3 : t = (2 * √n)⁻¹ * (2 * √n * t) := by field_simp
      have h4 : √n / 2 = (2 * √n)⁻¹ * √n ^ 2 := by field_simp
      rw [h4, ← mul_add]
      conv_lhs => rw [h3]
      gcongr
      nlinarith [sq_nonneg (t - √n)]
  refine h2.trans ?_
  rw [map_fun_add, map_const, map_const_mul]
  have h5 : (2 * √n)⁻¹ * (m.pow n fun a => (∑ i, u (a i)) ^ 2) ≤ (2 * √n)⁻¹ * n := by
    gcongr
    simpa using h1
  have h6 : (2 * √n)⁻¹ * (n : ℝ) = √n / 2 := by
    nth_rw 2 [← Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)]
    field_simp
  linarith

end Mean

end P0140
