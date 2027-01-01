module

public import Formalized.P0140.Mixture

/-!
# Conditional means that are approximated by given points

Let `ν j` be finitely many means on `X` with weights `c j`. Suppose that, on the average over `j`,
the mean `ν j` is approximated well by averages over certain finite families of points. We show
that then, on the average over `j`, random samples from `ν j` approximate `ν j` well.

* `P0140.sum_mul_iSup_le`: an estimate for all choice functions gives an estimate for suprema.
* `P0140.Mean.exists_index`: if averages over given points `ξ j l i` approximate the means of the
  functions of one variable that arise from `F j`, then, on the average over `j`, the numbers
  `(ν j).pow n (F j)` are at most the values of `F j` at suitable tuples of these points, up to a
  small error.
* `P0140.Mean.sum_pow_norm_le`: the result on random samples.
-/

public section

open Set Filter Topology

namespace P0140

/-- If a weighted sum is bounded for all choices of the arguments, then so is the weighted sum of
the suprema. -/
theorem sum_mul_iSup_le {J β : Type*} [Fintype J] [Nonempty β] {c : J → ℝ} (hc : ∀ j, 0 ≤ c j)
    {t : J → β → ℝ} {C : ℝ}
    (h : ∀ b : J → β, ∑ j, c j * t j (b j) ≤ C) : ∑ j, c j * ⨆ b, t j b ≤ C := by
  have h1 : ∀ δ : ℝ, 0 < δ → ∑ j, c j * ⨆ b, t j b ≤ C + δ * ∑ j, c j := by
    intro δ hδ
    choose b hb using fun j => exists_lt_of_lt_ciSup (sub_lt_self (⨆ b, t j b) hδ)
    calc ∑ j, c j * ⨆ b, t j b ≤ ∑ j, (c j * t j (b j) + δ * c j) :=
          Finset.sum_le_sum fun j _ => by nlinarith [hb j, hc j]
      _ = ∑ j, c j * t j (b j) + δ * ∑ j, c j := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ C + δ * ∑ j, c j := by linarith [h b]
  have h2 : Tendsto (fun δ : ℝ => C + δ * ∑ j, c j) (𝓝[>] 0) (𝓝 C) := by
    have : Tendsto (fun δ : ℝ => C + δ * ∑ j, c j) (𝓝 0) (𝓝 (C + 0 * ∑ j, c j)) :=
      Continuous.tendsto (by fun_prop) 0
    rw [zero_mul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto h2 ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact h1 δ hδ

namespace Mean

variable {X J ι : Type*} [Fintype J] [Fintype ι] [Nonempty ι] {c : J → ℝ} {ν : J → Mean X}

/-- Replacing the variables one after the other by given points. For all `j`, the same indices are
used. -/
theorem exists_index (hc : ∀ j, 0 ≤ c j) {n : ℕ} {F : J → (Fin n → X) → ℝ} {C : ℝ}
    (hF : ∀ j a, |F j a| ≤ C) (ξ : J → Fin n → ι → X) (d : J → Fin n → ℝ)
    (h : ∀ j l (y : Fin n → X), |∑ i, F j (Function.update y l (ξ j l i)) -
      Fintype.card ι * ν j (fun x => F j (Function.update y l x))| ≤ Fintype.card ι * d j l) :
    ∃ i : Fin n → ι, ∑ j, c j * (ν j).pow n (F j) ≤
      ∑ j, c j * (F j (fun l => ξ j l (i l)) + ∑ l, d j l) := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0, Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hc j)⟩
    rw [pow_zero_apply, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    exact le_of_eq (congrArg _ (Subsingleton.elim _ _))
  | succ n ih =>
    have hι : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
    -- the first variable
    have h1 : ∀ j, (ν j).pow (n + 1) (F j) ≤
        (Fintype.card ι : ℝ)⁻¹ * ∑ i, (ν j).pow n (fun a => F j (Fin.cons (ξ j 0 i) a)) +
          d j 0 := by
      intro j
      rw [pow_succ_apply, ← map_fun_sum, ← map_const_mul, ← map_const ((ν j).pow n) (d j 0),
        ← map_fun_add]
      refine ((ν j).pow n).mono (fun a => (ν j).abs_map_le fun x => hF j _)
        (D := (Fintype.card ι : ℝ)⁻¹ * ∑ _i : ι, C + |d j 0|) (fun a => ?_) fun a => ?_
      · refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
        rw [abs_mul, abs_of_pos (inv_pos.2 hι)]
        refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hι).le
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hF j _)
      · have h2 := h j 0 (Fin.cons (ξ j 0 (Classical.arbitrary ι)) a)
        simp only [Fin.update_cons_zero] at h2
        rw [inv_mul_eq_div, div_add' _ _ _ hι.ne', le_div_iff₀ hι]
        linarith [(abs_le.1 h2).1]
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ
      (fun i => ∑ j, c j * (ν j).pow n (fun a => F j (Fin.cons (ξ j 0 i) a)))
      Finset.univ_nonempty
    obtain ⟨i, hi⟩ := ih (F := fun j a => F j (Fin.cons (ξ j 0 i₀) a)) (fun j a => hF j _)
      (fun j l => ξ j l.succ) (fun j l => d j l.succ) fun j l y => by
        have := h j l.succ (Fin.cons (ξ j 0 i₀) y)
        simpa only [← Fin.cons_update] using this
    refine ⟨Fin.cons i₀ i, ?_⟩
    have h3 : ∀ j, (fun l => ξ j l ((Fin.cons i₀ i : Fin (n + 1) → ι) l)) =
        (Fin.cons (ξ j 0 i₀) (fun l => ξ j l.succ (i l)) : Fin (n + 1) → X) := by
      intro j
      funext l
      refine Fin.cases ?_ (fun l => ?_) l <;> simp
    calc ∑ j, c j * (ν j).pow (n + 1) (F j)
        ≤ ∑ j, c j * ((Fintype.card ι : ℝ)⁻¹ *
            ∑ i, (ν j).pow n (fun a => F j (Fin.cons (ξ j 0 i) a)) + d j 0) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h1 j) (hc j)
      _ = (Fintype.card ι : ℝ)⁻¹ *
            ∑ i, ∑ j, c j * (ν j).pow n (fun a => F j (Fin.cons (ξ j 0 i) a)) +
              ∑ j, c j * d j 0 := by
          simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          rw [Finset.sum_comm]
          simp only [mul_left_comm]
      _ ≤ (Fintype.card ι : ℝ)⁻¹ *
            ∑ _i : ι, ∑ j, c j * (ν j).pow n (fun a => F j (Fin.cons (ξ j 0 i₀) a)) +
              ∑ j, c j * d j 0 := by
          exact add_le_add_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hi₀)
            (inv_pos.2 hι).le) _
      _ = ∑ j, c j * (ν j).pow n (fun a => F j (Fin.cons (ξ j 0 i₀) a)) +
            ∑ j, c j * d j 0 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hι.ne']
      _ ≤ _ := by
          refine (add_le_add_left hi _).trans (le_of_eq ?_)
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [h3, Fin.sum_univ_succ]
          ring

variable {B : Type*} [SeminormedAddCommGroup B] {φ : X → B} {F : J → B} {C : ℝ}

/-- The norm of the difference between the sum of the vectors `φ (a i)` with `i < m` and the sum of
those with `i ≥ m`, for a tuple `a` of length `m + m`. -/
@[expose] def normDiff (φ : X → B) (m : ℕ) (a : Fin (m + m) → X) : ℝ :=
  ‖∑ i : Fin m, φ (a (Fin.castAdd m i)) - ∑ i : Fin m, φ (a (Fin.natAdd m i))‖

theorem abs_normDiff_le (hφ : ∀ x, ‖φ x‖ ≤ C) (m : ℕ) (a : Fin (m + m) → X) :
    |normDiff φ m a| ≤ m * C + m * C := by
  rw [normDiff, abs_norm]
  exact (norm_sub_le _ _).trans (add_le_add
    (norm_sum_le_mul hφ fun i => a (Fin.castAdd m i))
    (norm_sum_le_mul hφ fun i => a (Fin.natAdd m i)))

/-- The expected distance between a sample of length `m` and the barycentre is at most the expected
distance between two samples. -/
theorem pow_norm_sub_le (μ : Mean X) (hφ : ∀ x, ‖φ x‖ ≤ C) {b : B}
    (hb : ∀ w, ‖w + b‖ ≤ μ fun x => ‖w + φ x‖) (m : ℕ) :
    μ.pow m (fun a => ‖∑ i, (φ (a i) - b)‖) ≤ μ.pow (m + m) (normDiff φ m) := by
  have h1 := μ.pow_symmetrization hφ hb m m 0
    (fun i => if i < m then φ else fun x => -φ x) (fun i hi => ite_eq_left hi)
    fun i hi => ite_eq_right hi.not_gt
  refine le_trans (le_of_eq (congrArg _ (funext fun a => ?_)))
    (h1.trans (le_of_eq (congrArg _ (funext fun a => ?_))))
  · rw [zero_add, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      norm_sub_rev]
  · rw [zero_add, normDiff, Fin.sum_univ_add, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    simp

/-- Suppose that the averages over the points `ξ j l i` with `i : ι` approximate the mean `ν j` for
the functions of one variable that arise from `normDiff φ m`, and that all sums of `m` vectors
`φ (ξ j l i)` with different `l` are close to `m • F j`, on the average over `j`. Then the same
holds for random samples of length `m` from the means `ν j`. -/
theorem sum_pow_norm_le (hc : ∀ j, 0 ≤ c j) (hφ : ∀ x, ‖φ x‖ ≤ C)
    (hF : ∀ j w, ‖w + F j‖ ≤ ν j fun x => ‖w + φ x‖) {m : ℕ} (ξ : J → Fin (m + m) → ι → X)
    (d : J → Fin (m + m) → ℝ) {δ₁ δ₂ : ℝ}
    (hd : ∀ j l (y : Fin (m + m) → X), |∑ i, normDiff φ m (Function.update y l (ξ j l i)) -
      Fintype.card ι * ν j (fun x => normDiff φ m (Function.update y l x))| ≤
        Fintype.card ι * d j l)
    (hd' : ∀ l, ∑ j, c j * d j l ≤ δ₁)
    (h₁ : ∀ i : Fin (m + m) → ι, ∑ j, c j *
      ‖∑ l : Fin m, φ (ξ j (Fin.castAdd m l) (i (Fin.castAdd m l))) - m • F j‖ ≤ δ₂)
    (h₂ : ∀ i : Fin (m + m) → ι, ∑ j, c j *
      ‖∑ l : Fin m, φ (ξ j (Fin.natAdd m l) (i (Fin.natAdd m l))) - m • F j‖ ≤ δ₂) :
    ∑ j, c j * (ν j).pow m (fun a => ‖∑ i, (φ (a i) - F j)‖) ≤ 2 * δ₂ + 2 * m * δ₁ := by
  obtain ⟨i, hi⟩ := exists_index (ν := ν) hc (F := fun _ => normDiff φ m)
    (fun _ => abs_normDiff_le hφ m) ξ d hd
  calc ∑ j, c j * (ν j).pow m (fun a => ‖∑ i, (φ (a i) - F j)‖)
      ≤ ∑ j, c j * (ν j).pow (m + m) (normDiff φ m) := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left ((ν j).pow_norm_sub_le hφ (hF j) m) (hc j)
    _ ≤ ∑ j, c j * (normDiff φ m (fun l => ξ j l (i l)) + ∑ l, d j l) := hi
    _ ≤ ∑ j, (c j * ‖∑ l : Fin m, φ (ξ j (Fin.castAdd m l) (i (Fin.castAdd m l))) - m • F j‖ +
          c j * ‖∑ l : Fin m, φ (ξ j (Fin.natAdd m l) (i (Fin.natAdd m l))) - m • F j‖ +
            ∑ l, c j * d j l) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← Finset.mul_sum, ← mul_add, ← mul_add]
        refine mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) (hc j)
        rw [normDiff]
        refine (le_of_eq (congrArg _ ?_)).trans (norm_sub_le _ _)
        abel
    _ ≤ δ₂ + δ₂ + ∑ _l : Fin (m + m), δ₁ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        refine add_le_add (add_le_add (h₁ i) (h₂ i)) ?_
        rw [Finset.sum_comm]
        exact Finset.sum_le_sum fun l _ => hd' l
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

end Mean

end P0140
