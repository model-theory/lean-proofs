module

public import Formalized.P0066.Defs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import TauCeti.Analysis.Calculus.HermiteInterpolation

/-!
# P0066: the interpolation lemma

The vector `tau m` is the gradient of the number `T a = B a 1` in the first `m` coefficients of
`a`, and `W k m` is the closure of the set of all sums of `k` multiples of gradients of values
`F a (x, y)` of the cocycle. We show that `tau m` does not belong to `W k m` for `m = 3 * k + 1`
(`P0066.tau_notMem_W`). So for every `k` there is such an `m` (`P0066.exists_tau_notMem`).

It is enough to find, for all `x` and `y` in `ℝ ^ k`, a combination `g = ∑ j < m, q j * e j` with
`g (x i + y i) = g (x i) + g (y i)` for all `i` and with `g 1 = 1`, whose coefficients have a bound
that does not depend on `x` and `y` (`P0066.exists_bounded_solution`). For `u = 1 / (1 + |x|)` we
have `e j x = sign x * (1 - u) ^ 2 * e ^ (1 / u) * u ^ j`, so this is a question about the
interpolation by a polynomial in `u`.

* If there is no common bound, take a sequence of counterexamples and an ultrafilter. There is a
  linear map `s` on the space of all sequences of real numbers that vanishes on the sequences that
  tend to `0` along the ultrafilter, with `s 1 = 1` (`P0066.exists_functional`). We look for a `g`
  with the values `s z` at the points of the sequences `z = x i, y i, x i + y i, 1`. These values
  satisfy the equations because `s` is additive. Points with different values of `s` have a distance
  that is bounded from below.
* For such a `g` the polynomial `P` with the coefficients `q j` has to satisfy
  `(1 - u) ^ 2 * P u = ± s z * e ^ (-1 / u)`. So `P` has to interpolate the multiples `± s z * f` of
  a smooth function `f` that is flat at `u = 0` (`P0066.exists_smooth`): `f` and its derivatives are
  smaller than every power of `u` (`P0066.exists_abs_iteratedDeriv_le`).
* For points `u` in `(0, ρ]` with only one value of `s`, the coefficients of the interpolating
  polynomial in Newton's form are divided differences of a flat function. By Rolle's theorem they
  are values of its derivatives, divided by factorials. Hence they are at most a constant times
  `ρ ^ L`, for every `L` (`P0066.exists_coeffBound_eval_eq`).
* If there are several values, let `a` be the largest of the points and let `b` be a point with
  another value of `s`. By the step of Aitken and Neville, the interpolating polynomial is obtained
  from the polynomials for the points without `a` and for the points without `b`, with a division by
  `a - b`, which is at least a constant times `a ^ 2`. The bound with the exponent `L + 2` for the
  smaller sets gives the bound with the exponent `L` (`P0066.exists_coeffBound_eval_eq_mul`).
-/

@[expose] public section

namespace P0066

open Set Filter Topology Polynomial
open scoped ContDiff Finset

/-! ### Polynomials with small coefficients -/

/-- The polynomial `P` has degree less than `n`, and the absolute values of its coefficients are at
most `K`. -/
def CoeffBound (P : ℝ[X]) (n : ℕ) (K : ℝ) : Prop := P.degree < n ∧ ∀ j, |P.coeff j| ≤ K

namespace CoeffBound

variable {P Q : ℝ[X]} {n n' : ℕ} {K K' : ℝ}

theorem nonneg (h : CoeffBound P n K) : 0 ≤ K := (abs_nonneg _).trans (h.2 0)

theorem mono (h : CoeffBound P n K) (hn : n ≤ n') (hK : K ≤ K') : CoeffBound P n' K' :=
  ⟨h.1.trans_le (mod_cast hn), fun j ↦ (h.2 j).trans hK⟩

theorem zero (hK : 0 ≤ K) : CoeffBound 0 n K :=
  ⟨by simp, fun j ↦ by simpa using hK⟩

theorem add (hP : CoeffBound P n K) (hQ : CoeffBound Q n K') : CoeffBound (P + Q) n (K + K') :=
  ⟨(degree_add_le _ _).trans_lt (max_lt hP.1 hQ.1), fun j ↦ by
    rw [coeff_add]; exact (abs_add_le _ _).trans (add_le_add (hP.2 j) (hQ.2 j))⟩

theorem C_mul (c : ℝ) (hP : CoeffBound P n K) : CoeffBound (C c * P) n (|c| * K) :=
  ⟨(degree_lt_iff_coeff_zero _ _).2 fun j hj ↦ by
    rw [coeff_C_mul, (degree_lt_iff_coeff_zero _ _).1 hP.1 j hj, mul_zero], fun j ↦ by
    rw [coeff_C_mul, abs_mul]; exact mul_le_mul_of_nonneg_left (hP.2 j) (abs_nonneg c)⟩

theorem sub (hP : CoeffBound P n K) (hQ : CoeffBound Q n K') : CoeffBound (P - Q) n (K + K') := by
  simpa [sub_eq_add_neg] using hP.add (hQ.C_mul (-1))

/-- Multiplication with a linear factor at most doubles the bound. -/
theorem X_sub_C_mul {a : ℝ} (ha : |a| ≤ 1) (hP : CoeffBound P n K) :
    CoeffBound ((X - C a) * P) (n + 1) (2 * K) := by
  have hK := hP.nonneg
  have h (i : ℕ) : |a * P.coeff i| ≤ K := by
    rw [abs_mul]
    exact (mul_le_mul ha (hP.2 i) (abs_nonneg _) zero_le_one).trans_eq (one_mul K)
  have hdeg := (degree_lt_iff_coeff_zero _ _).1 hP.1
  refine ⟨(degree_lt_iff_coeff_zero _ _).2 fun j hj ↦ ?_, fun j ↦ ?_⟩
  · obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [coeff_X_sub_C_mul, hdeg j (by omega), hdeg (j + 1) (by omega), mul_zero, sub_zero]
  · cases j with
    | zero => simpa [sub_mul] using (h 0).trans (by linarith)
    | succ j =>
      rw [coeff_X_sub_C_mul, two_mul]
      exact (abs_sub _ _).trans (add_le_add (hP.2 j) (h (j + 1)))

/-- The coefficients of a product of linear factors. -/
theorem prod_X_sub_C {T : Finset ℝ} (hT : ∀ t ∈ T, |t| ≤ 1) :
    CoeffBound (∏ t ∈ T, (X - C t)) (#T + 1) (2 ^ #T) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨by simp, fun j ↦ ?_⟩
    rw [Finset.prod_empty, coeff_one]
    split_ifs <;> simp
  | insert s T hs ih =>
    rw [Finset.prod_insert hs, Finset.card_insert_of_notMem hs, pow_succ']
    exact (ih fun t ht ↦ hT t (Finset.mem_insert_of_mem ht)).X_sub_C_mul
      (hT s (Finset.mem_insert_self s T))

end CoeffBound

/-! ### Flat functions -/

/-- If a smooth function vanishes on the negative half-line, then its derivatives vanish at `0`. -/
theorem iteratedDeriv_eq_zero_of_flat {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (h0 : ∀ t ≤ 0, f t = 0)
    (l : ℕ) : iteratedDeriv l f 0 = 0 := by
  have hc : Continuous (iteratedDeriv l f) := hf.continuous_iteratedDeriv l (mod_cast le_top)
  have h : Iic (0 : ℝ) ⊆ {t | iteratedDeriv l f t = 0} := by
    rw [← closure_Iio]
    refine closure_minimal (fun t ht ↦ ?_) (isClosed_eq hc continuous_const)
    have : f =ᶠ[𝓝 t] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds ht] with s hs using h0 s hs.le
    simpa using this.iteratedDeriv_eq l
  exact h self_mem_Iic

/-- If a smooth function vanishes on the negative half-line, then each of its derivatives is on
`[0, 1]` bounded by a multiple of each power of `t`. -/
theorem exists_abs_iteratedDeriv_le {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (h0 : ∀ t ≤ 0, f t = 0)
    (L : ℕ) : ∀ l, ∃ K, ∀ t ∈ Icc (0 : ℝ) 1, |iteratedDeriv l f t| ≤ K * t ^ L := by
  induction L with
  | zero =>
    intro l
    have hc : Continuous (iteratedDeriv l f) := hf.continuous_iteratedDeriv l (mod_cast le_top)
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
      hc.continuousOn
    exact ⟨K, fun t ht ↦ by simpa using hK t ht⟩
  | succ L ih =>
    intro l
    obtain ⟨K, hK⟩ := ih (l + 1)
    refine ⟨K, fun t ht ↦ ?_⟩
    have hK0 : 0 ≤ K := by simpa using (abs_nonneg _).trans (hK 1 (by simp))
    have hd (s : ℝ) : HasDerivAt (iteratedDeriv l f) (iteratedDeriv (l + 1) f s) s := by
      rw [iteratedDeriv_succ]
      exact (hf.differentiable_iteratedDeriv l (mod_cast ENat.natCast_lt_top l) s).hasDerivAt
    have hb (s : ℝ) (hs : s ∈ Ico 0 t) : ‖iteratedDeriv (l + 1) f s‖ ≤ K * t ^ L := by
      rw [Real.norm_eq_abs]
      exact (hK s ⟨hs.1, hs.2.le.trans ht.2⟩).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1 hs.2.le L) hK0)
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun s _ ↦ (hd s).hasDerivWithinAt) hb t ⟨ht.1, le_rfl⟩
    rwa [iteratedDeriv_eq_zero_of_flat hf h0, sub_zero, sub_zero, Real.norm_eq_abs, mul_assoc,
      ← pow_succ] at h

/-- For `0 < η` there is a smooth function `f` with `(1 - t) ^ 2 * f t = e ^ (-1 / t)` for all
`0 < t ≤ 1 - η` that vanishes on the negative half-line. -/
theorem exists_smooth {η : ℝ} (hη : 0 < η) : ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ t ≤ 0, f t = 0) ∧
    ∀ t ≤ 1 - η, (1 - t) ^ 2 * f t = expNegInvGlue t := by
  have hpos (t : ℝ) : 0 < (1 - t) ^ 2 + expNegInvGlue (t - (1 - η)) := by
    rcases eq_or_ne t 1 with rfl | ht
    · simpa using expNegInvGlue.pos_of_pos hη
    · have h : 1 - t ≠ 0 := sub_ne_zero.2 ht.symm
      exact add_pos_of_pos_of_nonneg (by positivity) (expNegInvGlue.nonneg _)
  refine ⟨fun t ↦ expNegInvGlue t / ((1 - t) ^ 2 + expNegInvGlue (t - (1 - η))), ?_, ?_, ?_⟩
  · exact expNegInvGlue.contDiff.div (((contDiff_const.sub contDiff_id).pow 2).add
      (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const))) fun t ↦ (hpos t).ne'
  · intro t ht
    simp [expNegInvGlue.zero_of_nonpos ht]
  · intro t ht
    have h := (hpos t).ne'
    simp only [expNegInvGlue.zero_of_nonpos (sub_nonpos.2 ht), add_zero] at h ⊢
    exact mul_div_cancel₀ _ h

/-! ### Interpolation with bounded coefficients -/

/-- **Interpolation of a flat function.** The coefficients of the interpolating polynomial for at
most `n` points of `[0, ρ]` are bounded by a multiple of `ρ ^ L` that does not depend on the
points. -/
theorem exists_coeffBound_eval_eq {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (h0 : ∀ t ≤ 0, f t = 0)
    (L n : ℕ) : ∃ K, ∀ (T : Finset ℝ) (ρ : ℝ), #T ≤ n → 0 < ρ → ρ ≤ 1 → (∀ t ∈ T, t ∈ Icc 0 ρ) →
      ∃ P, CoeffBound P #T (K * ρ ^ L) ∧ ∀ t ∈ T, P.eval t = f t := by
  classical
  induction n with
  | zero =>
    refine ⟨0, fun T ρ hT _ _ _ ↦ ⟨0, CoeffBound.zero (by simp), ?_⟩⟩
    obtain rfl := Finset.card_eq_zero.1 (Nat.le_zero.1 hT)
    simp
  | succ n ih =>
    obtain ⟨K, hK⟩ := ih
    obtain ⟨K', hK'⟩ := exists_abs_iteratedDeriv_le hf h0 L n
    have hK0 : 0 ≤ K' := by simpa using (abs_nonneg _).trans (hK' 1 (by simp))
    refine ⟨K + K' * 2 ^ n, fun T ρ hT hρ hρ1 hTρ ↦ ?_⟩
    rcases hT.lt_or_eq with hT | hT
    · obtain ⟨P, hP, hPf⟩ := hK T ρ (Nat.lt_succ_iff.1 hT) hρ hρ1 hTρ
      refine ⟨P, hP.mono le_rfl ?_, hPf⟩
      rw [add_mul]
      exact le_add_of_nonneg_right (by positivity)
    obtain ⟨s, hs⟩ : T.Nonempty := Finset.card_pos.1 (by omega)
    have hT' : #(T.erase s) = n := by rw [Finset.card_erase_of_mem hs, hT]; rfl
    have hTρ' (t : ℝ) (ht : t ∈ T.erase s) : t ∈ Icc 0 ρ := hTρ t (Finset.mem_of_mem_erase ht)
    obtain ⟨P, hP, hPf⟩ := hK (T.erase s) ρ hT'.le hρ hρ1 hTρ'
    obtain ⟨ξ, hξ, h⟩ := TauCeti.exists_sub_eval_eq_hermite (s := T.erase s) (v := id)
      (injOn_id _) (fun _ ↦ 1) hTρ' (f := f) (hf.of_le (mod_cast le_top)).contDiffOn (p := P)
      (by simpa using hP.1)
      (fun t ht k hk ↦ by
        obtain rfl : k = 0 := by omega
        simpa using (hPf t ht).symm) (hTρ s hs)
    simp only [Finset.sum_const, smul_eq_mul, mul_one, hT', pow_one, id_eq] at h
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hρ)
      (hf.of_le (mod_cast le_top)).contDiffAt hξ] at h
    set c := iteratedDeriv n f ξ / (n.factorial : ℝ) with hc
    have hcK : |c| ≤ K' * ρ ^ L := by
      rw [hc, abs_div, Nat.abs_cast]
      refine (div_le_self (abs_nonneg _) (mod_cast n.factorial_pos)).trans ?_
      exact (hK' ξ ⟨hξ.1, hξ.2.trans hρ1⟩).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hξ.1 hξ.2 L) hK0)
    refine ⟨P + C c * ∏ t ∈ T.erase s, (X - C t), ?_, fun t ht ↦ ?_⟩
    · have hprod := (CoeffBound.prod_X_sub_C (T := T.erase s) fun t ht ↦ by
        rw [abs_of_nonneg (hTρ' t ht).1]; exact (hTρ' t ht).2.trans hρ1).C_mul c
      rw [hT'] at hP hprod
      refine ((hP.mono n.le_succ le_rfl).add hprod).mono hT.ge ?_
      rw [add_mul, mul_right_comm]
      gcongr
    · rw [eval_add, eval_mul, eval_C, eval_prod]
      rcases eq_or_ne t s with rfl | hts
      · simp only [eval_sub, eval_X, eval_C]
        linarith
      · have ht' : t ∈ T.erase s := Finset.mem_erase.2 ⟨hts, ht⟩
        rw [Finset.prod_eq_zero ht' (by simp), mul_zero, add_zero, hPf t ht']

/-- **Interpolation of multiples of a flat function.** Let `σ` be a bounded function on a finite set
`T ⊆ (0, ρ]` with at most `n` points, such that points `t ≤ s` with different values of `σ` have a
distance of at least `δ * s ^ 2`. Then the coefficients of the polynomial that interpolates `σ * f`
are bounded by a multiple of `ρ ^ L` that does not depend on `T`, `ρ` and `σ`. -/
theorem exists_coeffBound_eval_eq_mul {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (h0 : ∀ t ≤ 0, f t = 0)
    {δ : ℝ} (hδ : 0 < δ) (M : ℝ) (n : ℕ) : ∀ L : ℕ, ∃ K, ∀ (T : Finset ℝ) (ρ : ℝ) (σ : ℝ → ℝ),
      #T ≤ n → 0 < ρ → ρ ≤ 1 → (∀ t ∈ T, t ∈ Ioc 0 ρ) → (∀ t ∈ T, |σ t| ≤ M) →
      (∀ s ∈ T, ∀ t ∈ T, t ≤ s → σ t ≠ σ s → δ * s ^ 2 ≤ s - t) →
      ∃ P, CoeffBound P #T (K * ρ ^ L) ∧ ∀ t ∈ T, P.eval t = σ t * f t := by
  classical
  induction n with
  | zero =>
    refine fun L ↦ ⟨0, fun T ρ σ hT _ _ _ _ _ ↦ ⟨0, CoeffBound.zero (by simp), ?_⟩⟩
    obtain rfl := Finset.card_eq_zero.1 (Nat.le_zero.1 hT)
    simp
  | succ n ih =>
    intro L
    obtain ⟨K₁, hK₁⟩ := exists_coeffBound_eval_eq hf h0 L (n + 1)
    obtain ⟨K₂, hK₂⟩ := ih (L + 2)
    refine ⟨|M| * |K₁| + 4 * |K₂| / δ, fun T ρ σ hT hρ hρ1 hTρ hσ hsep ↦ ?_⟩
    rcases T.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, CoeffBound.zero (by positivity), by simp⟩
    set a := T.max' hne
    have haT : a ∈ T := T.max'_mem hne
    have hle (t : ℝ) (ht : t ∈ T) : t ≤ a := T.le_max' t ht
    obtain ⟨ha0, haρ⟩ := hTρ a haT
    by_cases hconst : ∀ t ∈ T, σ t = σ a
    · -- one value: interpolate `f`
      obtain ⟨P, hP, hPf⟩ := hK₁ T ρ hT hρ hρ1 fun t ht ↦ Ioc_subset_Icc_self (hTρ t ht)
      refine ⟨C (σ a) * P, (hP.C_mul _).mono le_rfl ?_, fun t ht ↦ by simp [hPf t ht, hconst t ht]⟩
      rw [add_mul, mul_assoc]
      exact le_add_of_le_of_nonneg (mul_le_mul ((hσ a haT).trans (le_abs_self M))
        (mul_le_mul_of_nonneg_right (le_abs_self K₁) (by positivity)) hP.nonneg (abs_nonneg M))
        (by positivity)
    · -- several values: the step of Aitken and Neville
      push Not at hconst
      obtain ⟨b, hbT, hb⟩ := hconst
      have hab : δ * a ^ 2 ≤ a - b := hsep a haT b hbT (hle b hbT) hb
      have hab0 : 0 < a - b := (by positivity : 0 < δ * a ^ 2).trans_le hab
      have key (c : ℝ) (hc : c ∈ T) : ∃ P, CoeffBound P (#T - 1) (|K₂| * a ^ (L + 2)) ∧
          ∀ t ∈ T.erase c, P.eval t = σ t * f t := by
        obtain ⟨P, hP, hPf⟩ := hK₂ (T.erase c) a σ
          (by rw [Finset.card_erase_of_mem hc]; omega) ha0 (haρ.trans hρ1)
          (fun t ht ↦ ⟨(hTρ t (Finset.mem_of_mem_erase ht)).1,
            hle t (Finset.mem_of_mem_erase ht)⟩)
          (fun t ht ↦ hσ t (Finset.mem_of_mem_erase ht))
          (fun s hs t ht ↦ hsep s (Finset.mem_of_mem_erase hs) t (Finset.mem_of_mem_erase ht))
        rw [Finset.card_erase_of_mem hc] at hP
        refine ⟨P, hP.mono le_rfl ?_, hPf⟩
        gcongr
        exact le_abs_self K₂
      obtain ⟨Pa, hPa, hPaf⟩ := key a haT
      obtain ⟨Pb, hPb, hPbf⟩ := key b hbT
      have habs (t : ℝ) (ht : t ∈ T) : |t| ≤ 1 := by
        rw [abs_of_pos (hTρ t ht).1]; exact (hTρ t ht).2.trans hρ1
      refine ⟨C (a - b)⁻¹ * ((X - C b) * Pb - (X - C a) * Pa), ?_, fun t ht ↦ ?_⟩
      · refine (((hPb.X_sub_C_mul (habs b hbT)).sub
          (hPa.X_sub_C_mul (habs a haT))).C_mul (a - b)⁻¹).mono
            (Nat.sub_add_cancel (Finset.card_pos.2 hne)).le ?_
        rw [abs_of_pos (inv_pos.2 hab0), add_mul]
        calc (a - b)⁻¹ * (2 * (|K₂| * a ^ (L + 2)) + 2 * (|K₂| * a ^ (L + 2)))
            ≤ (δ * a ^ 2)⁻¹ * (2 * (|K₂| * a ^ (L + 2)) + 2 * (|K₂| * a ^ (L + 2))) := by gcongr
          _ = 4 * |K₂| / δ * a ^ L := by field_simp; ring
          _ ≤ 4 * |K₂| / δ * ρ ^ L := by gcongr
          _ ≤ _ := le_add_of_nonneg_left (by positivity)
      · simp only [eval_mul, eval_C, eval_sub, eval_X]
        rw [inv_mul_eq_iff_eq_mul₀ hab0.ne']
        rcases eq_or_ne t a with rfl | hta
        · rw [hPbf _ (Finset.mem_erase.2 ⟨by linarith, ht⟩)]
          ring
        · rw [hPaf t (Finset.mem_erase.2 ⟨hta, ht⟩)]
          rcases eq_or_ne t b with rfl | htb
          · ring
          · rw [hPbf t (Finset.mem_erase.2 ⟨htb, ht⟩)]
            ring

/-- Let `S i` be bounded values at the points `v i ≥ 0`, such that points with different values have
a distance of at least `η`, and points with nonzero values are at least `η`. Then there is a
polynomial `P` with `(1 - θ i) ^ 2 * P (θ i) = S i * e ^ (-1 / θ i)` for `θ i = 1 / (1 + v i)` whose
coefficients are bounded independently of the values and of the points. -/
theorem exists_poly (I : Type*) [Fintype I] {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (M : ℝ) :
    ∃ C : ℝ, ∀ S v : I → ℝ, (∀ i, 0 ≤ v i) → (∀ i, |S i| ≤ M) →
      (∀ i j, S i ≠ S j → η ≤ |v i - v j|) → (∀ i, S i ≠ 0 → η ≤ v i) →
      ∃ P : ℝ[X], CoeffBound P (Fintype.card I) C ∧
        ∀ i, (1 - (1 + v i)⁻¹) ^ 2 * P.eval (1 + v i)⁻¹ = S i * expNegInvGlue (1 + v i)⁻¹ := by
  classical
  obtain ⟨f, hf, h0, hfω⟩ := exists_smooth (half_pos hη)
  obtain ⟨K, hK⟩ := exists_coeffBound_eval_eq_mul hf h0 (half_pos hη) M (Fintype.card I) 0
  refine ⟨K, fun S v hv hS hsep hne ↦ ?_⟩
  have hv1 (i : I) : 0 < 1 + v i := by linarith [hv i]
  set θ : I → ℝ := fun i ↦ (1 + v i)⁻¹ with hθ
  have hpos (i : I) : 0 < θ i := inv_pos.2 (hv1 i)
  have hle (i : I) : θ i ≤ 1 := inv_le_one_of_one_le₀ (by linarith [hv i])
  have hfac : S.FactorsThrough θ := fun i j hij ↦ by
    by_contra h
    have hvij : v i = v j := by simpa [hθ] using hij
    have := hsep i j h
    rw [hvij, sub_self, abs_zero] at this
    linarith
  set σ : ℝ → ℝ := Function.extend θ S 0
  have hσ (i : I) : σ (θ i) = S i := hfac.extend_apply 0 i
  obtain ⟨P, hP, hPf⟩ := hK (Finset.univ.image θ) 1 σ Finset.card_image_le one_pos le_rfl
    (by simpa using fun i ↦ ⟨hpos i, hle i⟩) (by simpa [hσ] using hS) (by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
        forall_apply_eq_imp_iff, hσ]
      intro i j hij hS'
      have hvij : v i ≤ v j := by
        have := (inv_le_inv₀ (hv1 j) (hv1 i)).1 hij
        linarith
      have hd := hsep j i hS'
      rw [abs_of_nonneg (sub_nonneg.2 hvij)] at hd
      have h1 : θ i - θ j - η / 2 * θ i ^ 2 =
          ((v j - v i - η) * (1 + v i) + (v j - v i) * (1 + v i - η)) / 2 * θ i ^ 2 * θ j := by
        have := (hv1 i).ne'
        have := (hv1 j).ne'
        simp only [hθ]
        field_simp
        ring
      have h2 : 0 ≤ (v j - v i - η) * (1 + v i) + (v j - v i) * (1 + v i - η) :=
        add_nonneg (mul_nonneg (by linarith) (hv1 i).le)
          (mul_nonneg (by linarith) (by linarith [hv i]))
      have h3 : 0 ≤ θ i - θ j - η / 2 * θ i ^ 2 := by
        rw [h1]
        have := hpos i
        have := hpos j
        positivity
      linarith)
  refine ⟨P, hP.mono Finset.card_image_le (by simp), fun i ↦ ?_⟩
  rw [hPf (θ i) (Finset.mem_image_of_mem θ (Finset.mem_univ i)), hσ]
  by_cases h : S i = 0
  · simp [h]
  rw [mul_left_comm, hfω]
  have h1 : 1 - θ i = v i * θ i := by
    have := (hv1 i).ne'
    simp only [hθ]
    field_simp
    ring
  have h2 : η * θ i ≤ v i * θ i := mul_le_mul_of_nonneg_right (hne i h) (hpos i).le
  nlinarith [hpos i, hle i]

/-! ### An additive function on sequences -/

/-- There is a linear map on the space of all sequences that maps the constant sequence `1` to `1`
and vanishes on the sequences that tend to `0` along the ultrafilter `𝒰`. -/
theorem exists_functional (𝒰 : Ultrafilter ℕ) : ∃ s : (ℕ → ℝ) →ₗ[ℝ] ℝ, s (fun _ ↦ 1) = 1 ∧
    ∀ z : ℕ → ℝ, Tendsto z 𝒰 (𝓝 0) → s z = 0 := by
  let p : Submodule ℝ (ℕ → ℝ) :=
    { carrier := {z | Tendsto z 𝒰 (𝓝 0)}
      add_mem' := fun h h' ↦ by simpa using! Tendsto.add h h'
      zero_mem' := tendsto_const_nhds
      smul_mem' := fun c z h ↦ by simpa using! Tendsto.const_mul c h }
  have h1 : (fun _ ↦ 1 : ℕ → ℝ) ∉ p := fun h ↦
    zero_ne_one (tendsto_nhds_unique (h : Tendsto (fun _ ↦ 1 : ℕ → ℝ) 𝒰 (𝓝 0)) tendsto_const_nhds)
  obtain ⟨s, hs, hs1⟩ := LinearMap.exists_extend_of_notMem (0 : p →ₗ[ℝ] ℝ) h1 1
  exact ⟨s, hs1, fun z hz ↦ by simpa using congr($hs ⟨z, hz⟩)⟩

section

variable {𝒰 : Ultrafilter ℕ} {s : (ℕ → ℝ) →ₗ[ℝ] ℝ}

/-- The map `s` has the same value at sequences that are equal almost everywhere. -/
theorem eq_of_eventuallyEq (hs : ∀ z : ℕ → ℝ, Tendsto z 𝒰 (𝓝 0) → s z = 0) {z w : ℕ → ℝ}
    (h : ∀ᶠ n in 𝒰, z n = w n) : s z = s w := by
  rw [← sub_eq_zero, ← map_sub]
  refine hs _ (tendsto_const_nhds.congr' ?_)
  filter_upwards [h] with n hn
  simp [hn]

/-- If `s` does not vanish on some of finitely many sequences, then these are bounded away from `0`
almost everywhere. -/
theorem exists_pos_le_abs (hs : ∀ z : ℕ → ℝ, Tendsto z 𝒰 (𝓝 0) → s z = 0) {J : Type*} [Finite J]
    (w : J → ℕ → ℝ) :
    ∃ η, 0 < η ∧ η ≤ 1 ∧ ∀ᶠ n in 𝒰, ∀ j, s (w j) ≠ 0 → η ≤ |w j n| := by
  have h1 (j : J) : ∃ η > 0, s (w j) ≠ 0 → ∀ᶠ n in 𝒰, η ≤ |w j n| := by
    by_contra! hcon
    refine (hcon 1 one_pos).1 (hs _ (Metric.tendsto_nhds.2 fun ε hε ↦ ?_))
    filter_upwards [(hcon ε hε).2] with n hn
    simpa [Real.dist_eq] using hn
  choose η hη hη' using h1
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j, t ≤ η j :=
    eventually_all.2 fun j ↦ mem_of_superset (Ioc_mem_nhdsGT (hη j)) fun t ht ↦ ht.2
  obtain ⟨t, ht, ht0, ht1⟩ := (h2.and (Ioc_mem_nhdsGT one_pos)).exists
  refine ⟨t, ht0, ht1, eventually_all.2 fun j ↦ ?_⟩
  by_cases h : s (w j) = 0
  · simp [h]
  · filter_upwards [hη' j h] with n hn _ using (ht j).trans hn

/-- The value of `s` at the sequence of absolute values. -/
theorem eventually_sign_mul (hs : ∀ z : ℕ → ℝ, Tendsto z 𝒰 (𝓝 0) → s z = 0) (z : ℕ → ℝ) :
    ∀ᶠ n in 𝒰, (SignType.sign (z n) : ℝ) * s (fun n ↦ |z n|) = s z := by
  rcases 𝒰.em fun n ↦ 0 < z n with h | h
  · have h1 : s (fun n ↦ |z n|) = s z :=
      eq_of_eventuallyEq hs (h.mono fun n hn ↦ abs_of_pos hn)
    filter_upwards [h] with n hn
    simp [sign_pos hn, h1]
  rcases 𝒰.em fun n ↦ z n < 0 with h' | h'
  · have h1 : s (fun n ↦ |z n|) = s (-z) :=
      eq_of_eventuallyEq hs (h'.mono fun n hn ↦ abs_of_neg hn)
    filter_upwards [h'] with n hn
    simp [sign_neg hn, h1]
  · have h2 : ∀ᶠ n in 𝒰, z n = 0 := by
      filter_upwards [h, h'] with n h1 h2 using le_antisymm (not_lt.1 h1) (not_lt.1 h2)
    have h1 : s z = 0 := by
      simpa using eq_of_eventuallyEq hs (w := 0) h2
    filter_upwards [h2] with n hn
    simp [hn, h1]

end

/-! ### The functions `e j` -/

/-- A combination of the functions `e j` in terms of the polynomial with the same coefficients. -/
theorem sum_coeff_mul_e {P : ℝ[X]} {N : ℕ} (hP : P.degree < N) (x : ℝ) :
    ∑ j : Fin N, P.coeff j * e j x =
      SignType.sign x * Real.exp (1 + |x|) * ((1 - u x) ^ 2 * P.eval (u x)) := by
  have h1 : 1 - u x = |x| * u x := by
    have : 1 + |x| ≠ 0 := by positivity
    simp only [u]
    field_simp
    ring
  have h2 : x * |x| = SignType.sign x * |x| ^ 2 := by
    rw [sq, ← mul_assoc, sign_mul_abs]
  rw [eval_eq_sum, ← sum_fin (fun i a ↦ a * u x ^ i) (by simp) hP, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [e, h1, h2]
  ring

/-- **Interpolation along an ultrafilter.** For finitely many sequences `z i` there are, for almost
all `n`, coefficients `q j` with a bound that does not depend on `n`, such that the function
`∑ j, q j * e j` has the values `s (z i)` at the points `z i n`. -/
theorem exists_bounded_interpolation {𝒰 : Ultrafilter ℕ} {s : (ℕ → ℝ) →ₗ[ℝ] ℝ}
    (hs : ∀ z : ℕ → ℝ, Tendsto z 𝒰 (𝓝 0) → s z = 0) {I : Type*} [Fintype I] (z : I → ℕ → ℝ) :
    ∃ C, ∀ᶠ n in 𝒰, ∃ q : Fin (Fintype.card I) → ℝ, (∀ j, |q j| ≤ C) ∧
      ∀ i, ∑ j, q j * e j (z i n) = s (z i) := by
  set S : I → ℝ := fun i ↦ s fun n ↦ |z i n| with hS
  obtain ⟨η, hη, hη1, h⟩ := exists_pos_le_abs hs
    (Sum.elim (fun (i : I) n ↦ |z i n|) fun (p : I × I) n ↦ |z p.1 n| - |z p.2 n|)
  obtain ⟨C, hC⟩ := exists_poly I hη hη1 (∑ i, |S i|)
  refine ⟨C, ?_⟩
  filter_upwards [h, eventually_all.2 fun i ↦ eventually_sign_mul hs (z i)] with n hn hsign
  obtain ⟨P, hP, hPz⟩ := hC S (fun i ↦ |z i n|) (fun i ↦ abs_nonneg _)
    (fun i ↦ Finset.single_le_sum (f := fun i ↦ |S i|) (fun i _ ↦ abs_nonneg _) (Finset.mem_univ i))
    (fun i j hij ↦ hn (.inr (i, j)) (by
      have : s (fun n ↦ |z i n| - |z j n|) = S i - S j := map_sub s _ _
      simpa [this, sub_eq_zero] using hij))
    (fun i hi ↦ by simpa using hn (.inl i) (by simpa using hi))
  refine ⟨fun j ↦ P.coeff j, fun j ↦ hP.2 j, fun i ↦ ?_⟩
  have h1 : (1 - u (z i n)) ^ 2 * P.eval (u (z i n)) = S i * expNegInvGlue (u (z i n)) := hPz i
  have h2 : expNegInvGlue (u (z i n)) = Real.exp (-(1 + |z i n|)) := by
    have hu : 0 < u (z i n) := inv_pos.2 (by positivity)
    rw [expNegInvGlue, ite_eq_right (not_le.2 hu), u, inv_inv]
  have h3 := Real.exp_ne_zero (1 + |z i n|)
  calc ∑ j : Fin (Fintype.card I), P.coeff j * e j (z i n)
      = SignType.sign (z i n) * S i := by
        rw [sum_coeff_mul_e hP.1, h1, h2, Real.exp_neg]
        field_simp
    _ = s (z i) := hsign i

/-- For all `x` and `y` in `ℝ ^ k` there is a combination `g` of the first `3 * k + 1` functions
`e j` with `g (x i + y i) = g (x i) + g (y i)` for all `i` and `g 1 = 1`, whose coefficients are
bounded independently of `x` and `y`. -/
theorem exists_bounded_solution (k : ℕ) : ∃ C : ℝ, ∀ x y : Fin k → ℝ, ∃ q : Fin (3 * k + 1) → ℝ,
    (∀ j, |q j| ≤ C) ∧ (∀ i, ∑ j, q j * (e j (x i + y i) - e j (x i) - e j (y i)) = 0) ∧
      ∑ j, q j * e j 1 = 1 := by
  by_contra! hcon
  choose x y hxy using fun n : ℕ ↦ hcon n
  obtain ⟨s, hs1, hs⟩ := exists_functional (hyperfilter ℕ)
  let z : Option (Fin k × Fin 3) → ℕ → ℝ := fun o n ↦
    o.elim 1 fun p ↦ ![x n p.1, y n p.1, x n p.1 + y n p.1] p.2
  have hcard : Fintype.card (Option (Fin k × Fin 3)) = 3 * k + 1 := by simp [mul_comm]
  obtain ⟨C, hC⟩ := exists_bounded_interpolation hs z
  rw [hcard] at hC
  have hatTop : ∀ᶠ n : ℕ in hyperfilter ℕ, C ≤ n :=
    ((eventually_ge_atTop ⌈C⌉₊).filter_mono Nat.hyperfilter_le_atTop).mono fun n hn ↦
      Nat.ceil_le.1 hn
  obtain ⟨n, ⟨q, hqC, hq⟩, hn⟩ := (hC.and hatTop).exists
  refine hxy n q (fun j ↦ (hqC j).trans hn) (fun i ↦ ?_) ?_
  · have h0 := hq (some (i, 0))
    have h1 := hq (some (i, 1))
    have h2 := hq (some (i, 2))
    have h3 : s (z (some (i, 2))) = s (z (some (i, 0))) + s (z (some (i, 1))) :=
      map_add s (z (some (i, 0))) (z (some (i, 1)))
    simp only [z, Option.elim_some, Matrix.cons_val] at h0 h1 h2 h3
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [h0, h1, h2]
    linarith
  · exact (hq none).trans hs1

/-! ### The vector `tau m` and the cone `W k m` -/

/-- **The interpolation lemma.** The gradient of `T a` in the first `m = 3 * k + 1` coefficients of
`a` is not a limit of sums of `k` multiples of gradients of values of the cocycle. -/
theorem tau_notMem_W (k : ℕ) : tau (3 * k + 1) ∉ W k (3 * k + 1) := by
  set m := 3 * k + 1
  obtain ⟨C, hC⟩ := exists_bounded_solution k
  have hC0 : 0 ≤ C := by
    obtain ⟨q, hq, -⟩ := hC 0 0
    exact (abs_nonneg _).trans (hq 0)
  intro h
  obtain ⟨_, ⟨c, x, y, rfl⟩, hw⟩ := Metric.mem_closure_iff.1 h
    ((∑ j : Fin m, 4 ^ (j : ℕ) * C + 1)⁻¹) (by positivity)
  obtain ⟨q, hq, hq0, hq1⟩ := hC x y
  set w := ∑ i, c i • lam m (x i) (y i)
  have h4 (j : Fin m) (t : ℝ) : 4 ^ (j : ℕ) * q j * ((4⁻¹ : ℝ) ^ (j : ℕ) * t) = q j * t := by
    rw [inv_pow]
    field_simp
  have h0 : ∑ j : Fin m, 4 ^ (j : ℕ) * q j * w j = 0 := by
    simp only [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp only [lam, mul_left_comm _ (c i), h4, ← Finset.mul_sum]
    rw [hq0 i, mul_zero]
  have h1 : ∑ j : Fin m, 4 ^ (j : ℕ) * q j * tau m j = 1 := by
    simp only [tau, h4]
    exact hq1
  have h2 : (1 : ℝ) ≤ (∑ j : Fin m, 4 ^ (j : ℕ) * C) * dist (tau m) w := by
    calc (1 : ℝ) = |∑ j : Fin m, 4 ^ (j : ℕ) * q j * (tau m j - w j)| := by
          simp only [mul_sub, Finset.sum_sub_distrib]
          rw [h0, h1, sub_zero, abs_one]
      _ ≤ ∑ j : Fin m, |4 ^ (j : ℕ) * q j * (tau m j - w j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin m, 4 ^ (j : ℕ) * C * dist (tau m) w := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ (j : ℕ)), ← Real.dist_eq]
          gcongr
          · exact hq j
          · exact dist_le_pi_dist (tau m) w j
      _ = _ := by rw [Finset.sum_mul]
  have h3 : 0 < ∑ j : Fin m, 4 ^ (j : ℕ) * C + 1 := by positivity
  have h5 := mul_lt_mul_of_pos_left hw h3
  rw [mul_inv_cancel₀ h3.ne', add_mul, one_mul] at h5
  linarith [dist_nonneg (x := tau m) (y := w)]

/-- For every `k` there is an `m` such that `tau m` does not belong to `W k m`. -/
theorem exists_tau_notMem (k : ℕ) : ∃ m, tau m ∉ W k m := ⟨_, tau_notMem_W k⟩

end P0066
