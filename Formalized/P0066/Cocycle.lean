module

public import Formalized.P0066.Family
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# P0066: the functions `e j` and `B a`, and the cocycle `F a`

This file has the basic properties of the functions that define the counterexample.

* The function `e j` is continuous and odd, and `|e j x| ≤ x ^ 2 * e ^ (1 + |x|)`. So, for a bounded
  sequence `a`, the series `B a` converges, `B a` is continuous and odd, and `|B a x|` is at most a
  constant times `x ^ 2` for `|x| ≤ 1` (`P0066.exists_abs_B_le`). In particular the derivative of
  `B a` at `0` is `0`.
* `F a` is a symmetric cocycle: `P0066.F_comm`, `P0066.F_cocycle`.
* `B a x`, `F a (x, y)` and `T a` are affine functions of the first `m` coefficients of `a`. The
  linear parts of the last two are given by the vectors `lam m x y` and `tau m` (`P0066.F_mix`,
  `P0066.T_mix`).
* Let `D` be an o-minimal structure on the real field in which the exponential function is definable
  and in which the power series `∑ c j * 4 ^ (-j) * x ^ j` with bounded `c` are definable on
  `[0, 1]`. Then `B a` and `F a` are uniformly definable (`P0066.uDefFun_B`, `P0066.uDefFun_F`), and
  the functions `F a (w i) (w j) - w l` form a family of weight `1` (`P0066.wt_F_sub`).
-/

@[expose] public section

namespace P0066

open Set Real MeasureTheory

/-! ### The functions `u` and `e j` -/

theorem u_pos (x : ℝ) : 0 < u x := inv_pos.2 (by positivity)

theorem u_le_one (x : ℝ) : u x ≤ 1 := inv_le_one_of_one_le₀ (by linarith [abs_nonneg x])

theorem u_neg (x : ℝ) : u (-x) = u x := by simp [u]

theorem continuous_u : Continuous u :=
  Continuous.inv₀ (by fun_prop) fun x ↦ by positivity

theorem continuous_e (j : ℕ) : Continuous (e j) := by
  have := continuous_u
  unfold e
  fun_prop

theorem e_zero (j : ℕ) : e j 0 = 0 := by simp [e]

theorem e_neg (j : ℕ) (x : ℝ) : e j (-x) = -e j x := by simp [e, u_neg]

theorem e_one (j : ℕ) : e j 1 = exp 2 * 2⁻¹ ^ (2 + j) := by
  simp [e, u, one_add_one_eq_two]

theorem abs_e_le (j : ℕ) (x : ℝ) : |e j x| ≤ x ^ 2 * exp (1 + |x|) := by
  rw [e, abs_mul, abs_mul, abs_mul, abs_abs, abs_exp, abs_of_pos (pow_pos (u_pos x) _), ← sq,
    sq_abs]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (u_pos x).le (u_le_one x))

/-! ### The series `B a` -/

private theorem hasSum_four : HasSum (fun j : ℕ ↦ (4⁻¹ : ℝ) ^ j) (4 / 3) := by
  have h := hasSum_geometric_of_lt_one (r := (4⁻¹ : ℝ)) (by norm_num) (by norm_num)
  rwa [show (1 - (4⁻¹ : ℝ))⁻¹ = 4 / 3 by norm_num] at h

theorem abs_term_le {a : Seq} {C : ℝ} (hC : ∀ j, |a j| ≤ C) (x : ℝ) (j : ℕ) :
    |a j * (4⁻¹ : ℝ) ^ j * e j x| ≤ C * (x ^ 2 * exp (1 + |x|)) * 4⁻¹ ^ j := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4⁻¹ ^ j)]
  calc |a j| * 4⁻¹ ^ j * |e j x| ≤ C * 4⁻¹ ^ j * (x ^ 2 * exp (1 + |x|)) := by
        gcongr
        · exact hC j
        · exact abs_e_le j x
    _ = _ := by ring

theorem summable_B {a : Seq} (ha : Bdd a) (x : ℝ) :
    Summable fun j ↦ a j * (4⁻¹ : ℝ) ^ j * e j x := by
  obtain ⟨C, hC⟩ := ha
  exact Summable.of_norm_bounded (hasSum_four.summable.mul_left _) (abs_term_le hC x)

theorem abs_B_le {a : Seq} {C : ℝ} (hC : ∀ j, |a j| ≤ C) (x : ℝ) :
    |B a x| ≤ C * (x ^ 2 * exp (1 + |x|)) * (4 / 3) := by
  rw [← norm_eq_abs, B]
  exact tsum_of_norm_bounded (hasSum_four.mul_left _) (abs_term_le hC x)

/-- Near `0` the function `B a` is at most a multiple of `x ^ 2`. -/
theorem exists_abs_B_le {a : Seq} (ha : Bdd a) : ∃ K, ∀ x, |x| ≤ 1 → |B a x| ≤ K * x ^ 2 := by
  obtain ⟨C, hC⟩ := ha
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  refine ⟨C * exp 2 * (4 / 3), fun x hx ↦ (abs_B_le hC x).trans ?_⟩
  calc C * (x ^ 2 * exp (1 + |x|)) * (4 / 3) ≤ C * (x ^ 2 * exp 2) * (4 / 3) := by
        gcongr
        linarith
    _ = C * exp 2 * (4 / 3) * x ^ 2 := by ring

/-- `B a x` is an elementary factor times a power series in `u x`. -/
theorem B_eq (a : Seq) (x : ℝ) :
    B a x = x * |x| * exp (1 + |x|) * u x ^ 2 * ∑' j, a j * (4⁻¹ : ℝ) ^ j * u x ^ j := by
  rw [B, ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  rw [e, pow_add]
  ring

theorem continuous_B {a : Seq} (ha : Bdd a) : Continuous (B a) := by
  obtain ⟨C, hC⟩ := ha
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hu := continuous_u
  have h : Continuous fun x ↦ ∑' j, a j * (4⁻¹ : ℝ) ^ j * u x ^ j := by
    refine continuous_tsum (fun j ↦ by fun_prop) (hasSum_four.summable.mul_left C) fun j x ↦ ?_
    rw [norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4⁻¹ ^ j),
      abs_of_pos (pow_pos (u_pos x) j)]
    exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (u_pos x).le (u_le_one x))).trans
      (mul_le_mul_of_nonneg_right (hC j) (by positivity))
  rw [show B a = _ from funext (B_eq a)]
  fun_prop

theorem B_zero (a : Seq) : B a 0 = 0 := by simp [B, e_zero]

theorem B_neg (a : Seq) (x : ℝ) : B a (-x) = -B a x := by
  simp only [B, e_neg, mul_neg, tsum_neg]

/-! ### The cocycle -/

theorem F_comm (a : Seq) (x y : ℝ) : F a x y = F a y x := by
  rw [F, F, add_comm x y]
  ring

theorem F_zero_left (a : Seq) (y : ℝ) : F a 0 y = 0 := by simp [F, B_zero]

theorem F_zero_right (a : Seq) (x : ℝ) : F a x 0 = 0 := by simp [F, B_zero]

theorem F_neg_right (a : Seq) (x : ℝ) : F a x (-x) = 0 := by simp [F, B_zero, B_neg]

/-- The equation of a cocycle. -/
theorem F_cocycle (a : Seq) (x y z : ℝ) :
    F a x y + F a (x + y) z = F a y z + F a x (y + z) := by
  simp only [F, add_assoc]
  ring

theorem continuous_F {a : Seq} (ha : Bdd a) : Continuous fun p : ℝ × ℝ ↦ F a p.1 p.2 := by
  have := continuous_B ha
  unfold F
  fun_prop

/-! ### Dependence on the coefficients -/

section Mix

variable {m : ℕ} (p : Fin m → ℝ) {b : Seq} (hb : Bdd b)

include hb

/-- `B a x` is an affine function of the first `m` coefficients. -/
theorem B_mix (x : ℝ) :
    B (mix p b) x = ∑ i, p i * ((4⁻¹ : ℝ) ^ (i : ℕ) * e i x) + B (mix (0 : Fin m → ℝ) b) x := by
  have h (j : ℕ) (hj : j ∉ Finset.range m) :
      (mix p b j - mix (0 : Fin m → ℝ) b j) * (4⁻¹ : ℝ) ^ j * e j x = 0 := by
    have hj' : m ≤ j := by simpa using hj
    rw [mix_of_le p b hj', mix_of_le 0 b hj', sub_self, zero_mul, zero_mul]
  rw [← sub_eq_iff_eq_add, B, B, ← (summable_B (hb.mix p) x).tsum_sub (summable_B (hb.mix 0) x)]
  simp only [← sub_mul]
  rw [tsum_eq_sum h, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mix_of_lt, mix_of_lt, Pi.zero_apply, sub_zero, mul_assoc]

/-- `F a (x, y)` is an affine function of the first `m` coefficients, with the gradient
`lam m x y`. -/
theorem F_mix (x y : ℝ) :
    F (mix p b) x y = ∑ i, p i * lam m x y i + F (mix (0 : Fin m → ℝ) b) x y := by
  simp only [F, B_mix p hb, lam, mul_sub, Finset.sum_sub_distrib]
  ring

/-- `T a` is an affine function of the first `m` coefficients, with the gradient `tau m`. -/
theorem T_mix : T (mix p b) = ∑ i, p i * tau m i + T (mix (0 : Fin m → ℝ) b) := B_mix p hb 1

omit hb in
private theorem hasDerivAt_sum_update (v : Fin m → ℝ) (c : ℝ) (i : Fin m) (t : ℝ) :
    HasDerivAt (fun t ↦ ∑ k, Function.update p i t k * v k + c) (v i) t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
    (hasDerivAt_pi.1 (hasDerivAt_update p i t) k).mul_const (v k)
  simpa [Pi.single_apply] using h.add_const c

theorem hasDerivAt_F_mix (x y : ℝ) (i : Fin m) (t : ℝ) :
    HasDerivAt (fun t ↦ F (mix (Function.update p i t) b) x y) (lam m x y i) t :=
  (hasDerivAt_sum_update p (lam m x y) _ i t).congr_of_eventuallyEq
    (.of_forall fun _ ↦ F_mix _ hb x y)

theorem hasDerivAt_T_mix (i : Fin m) (t : ℝ) :
    HasDerivAt (fun t ↦ T (mix (Function.update p i t) b)) (tau m i) t :=
  (hasDerivAt_sum_update p (tau m) _ i t).congr_of_eventuallyEq (.of_forall fun _ ↦ T_mix _ hb)

end Mix

/-! ### Measurability -/

theorem measurable_B (x : ℝ) : Measurable fun ω : ℕ → unitInterval ↦ B (fun j ↦ (ω j : ℝ)) x := by
  refine Continuous.measurable (continuous_tsum (fun j ↦ by fun_prop)
    (hasSum_four.summable.mul_left (1 * (x ^ 2 * exp (1 + |x|)))) fun j ω ↦ ?_)
  refine abs_term_le (a := fun j ↦ (ω j : ℝ)) (fun j ↦ ?_) x j
  rw [abs_of_nonneg (ω j).2.1]
  exact (ω j).2.2

theorem measurable_F (x y : ℝ) :
    Measurable fun ω : ℕ → unitInterval ↦ F (fun j ↦ (ω j : ℝ)) x y :=
  ((measurable_B _).sub (measurable_B x)).sub (measurable_B y)

theorem measurable_T : Measurable fun ω : ℕ → unitInterval ↦ T fun j ↦ (ω j : ℝ) := measurable_B 1

/-! ### Definability -/

section Definable

open Real.OMinimalStructure

variable {D : Real.OMinimalStructure} {d n : ℕ}

private theorem isDefinableFun_comp {V : Set (Fin 1 → ℝ)} {g : (Fin 1 → ℝ) → ℝ}
    (hg : D.IsDefinableFun V g) {f : (Fin n → ℝ) → ℝ} (hf : D.IsDefinableFun univ f)
    (hV : ∀ x, ![f x] ∈ V) : D.IsDefinableFun univ fun x ↦ g ![f x] :=
  hg.comp_map (f := fun x ↦ ![f x])
    ⟨hf.definable_domain, fun i ↦ by fin_cases i; exact hf⟩ fun x _ ↦ hV x

private theorem isDefinableFun_pow {f : (Fin n → ℝ) → ℝ} (hf : D.IsDefinableFun univ f) (k : ℕ) :
    D.IsDefinableFun univ fun x ↦ f x ^ k := by
  induction k with
  | zero => simpa using IsDefinableFun.const (IsDefinable.univ D n) 1
  | succ k ih => simpa only [pow_succ] using ih.mul hf

private theorem isDefinableFun_sum {ι : Type*} (s : Finset ι) {f : ι → (Fin n → ℝ) → ℝ}
    (hf : ∀ i, D.IsDefinableFun univ (f i)) : D.IsDefinableFun univ fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsDefinableFun.const (IsDefinable.univ D n) 0
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (hf i).add ih

theorem isDefinableFun_u {f : (Fin n → ℝ) → ℝ} (hf : D.IsDefinableFun univ f) :
    D.IsDefinableFun univ fun x ↦ u (f x) :=
  ((IsDefinableFun.const (IsDefinable.univ D n) 1).add hf.abs).inv fun x _ ↦ by positivity

variable (hexp : D.IsDefinableFun univ fun x : Fin 1 → ℝ ↦ exp (x 0))

include hexp

theorem isDefinableFun_e (j : ℕ) {f : (Fin n → ℝ) → ℝ} (hf : D.IsDefinableFun univ f) :
    D.IsDefinableFun univ fun x ↦ e j (f x) :=
  ((hf.mul hf.abs).mul (isDefinableFun_comp hexp
    ((IsDefinableFun.const (IsDefinable.univ D n) 1).add hf.abs) fun _ ↦ mem_univ _)).mul
      (isDefinableFun_pow (isDefinableFun_u hf) (2 + j))

variable (han : ∀ c : Seq, Bdd c → D.IsDefinableFun {x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1}
  fun x ↦ ∑' j, c j * (4⁻¹ : ℝ) ^ j * x 0 ^ j)

include han

/-- For a bounded sequence `a`, the function `B a` is definable. -/
theorem isDefinableFun_B {a : Seq} (ha : Bdd a) {f : (Fin n → ℝ) → ℝ}
    (hf : D.IsDefinableFun univ f) : D.IsDefinableFun univ fun x ↦ B a (f x) := by
  simp only [B_eq]
  exact (((hf.mul hf.abs).mul (isDefinableFun_comp hexp
    ((IsDefinableFun.const (IsDefinable.univ D n) 1).add hf.abs) fun _ ↦ mem_univ _)).mul
      (isDefinableFun_pow (isDefinableFun_u hf) 2)).mul
    (isDefinableFun_comp (han a ha) (isDefinableFun_u hf) fun x ↦ ⟨(u_pos _).le, u_le_one _⟩)

/-- For a bounded sequence `a`, the cocycle `F a` is definable. -/
theorem isDefinableFun_F {a : Seq} (ha : Bdd a) {f g : (Fin n → ℝ) → ℝ}
    (hf : D.IsDefinableFun univ f) (hg : D.IsDefinableFun univ g) :
    D.IsDefinableFun univ fun x ↦ F a (f x) (g x) :=
  ((isDefinableFun_B hexp han ha (hf.add hg)).sub (isDefinableFun_B hexp han ha hf)).sub
    (isDefinableFun_B hexp han ha hg)

/-- `B a x` is definable as a function of `x` and of finitely many coefficients of `a`. -/
theorem isDefinableFun_B_mix {m : ℕ} {b : Seq} (hb : Bdd b) {p : (Fin n → ℝ) → Fin m → ℝ}
    (hp : ∀ i, D.IsDefinableFun univ fun x ↦ p x i) {f : (Fin n → ℝ) → ℝ}
    (hf : D.IsDefinableFun univ f) : D.IsDefinableFun univ fun x ↦ B (mix (p x) b) (f x) :=
  ((isDefinableFun_sum Finset.univ fun i : Fin m ↦ (hp i).mul
    ((IsDefinableFun.const (IsDefinable.univ D n) ((4⁻¹ : ℝ) ^ (i : ℕ))).mul
      (isDefinableFun_e hexp i hf))).add
        (isDefinableFun_B hexp han (hb.mix (0 : Fin m → ℝ)) hf)).congr
          fun _ _ ↦ (B_mix _ hb _).symm

theorem uDefFun_B (i : Fin d) : UDefFun D fun a w ↦ B a (w i) := fun m _ hb ↦
  isDefinableFun_B_mix hexp han hb (p := splitLeft)
    (fun k ↦ IsDefinableFun.proj (IsDefinable.univ D _) (Fin.castAdd d k))
    (IsDefinableFun.proj (IsDefinable.univ D _) (Fin.natAdd m i))

theorem uDefFun_F (i j : Fin d) : UDefFun D fun a w ↦ F a (w i) (w j) := fun m _ hb ↦ by
  have hp (k : Fin m) : D.IsDefinableFun univ fun z : Fin (m + d) → ℝ ↦ splitLeft z k :=
    IsDefinableFun.proj (IsDefinable.univ D _) (Fin.castAdd d k)
  have hw (k : Fin d) : D.IsDefinableFun univ fun z : Fin (m + d) → ℝ ↦ splitRight z k :=
    IsDefinableFun.proj (IsDefinable.univ D _) (Fin.natAdd m k)
  exact ((isDefinableFun_B_mix hexp han hb hp ((hw i).add (hw j))).sub
    (isDefinableFun_B_mix hexp han hb hp (hw i))).sub (isDefinableFun_B_mix hexp han hb hp (hw j))

theorem uDefFun_T : UDefFun D fun a (_ : Fin d → ℝ) ↦ T a := fun m _ hb ↦
  isDefinableFun_B_mix hexp han hb (p := splitLeft)
    (fun k ↦ IsDefinableFun.proj (IsDefinable.univ D _) (Fin.castAdd d k))
    (IsDefinableFun.const (IsDefinable.univ D (m + d)) 1)

omit hexp han in
/-- The gradient of `F a (w i) (w j) - w l` in the coefficients is `lam m (w i) (w j)`, at every
point. -/
theorem pgrad_F_sub {m : ℕ} {b : Seq} (hb : Bdd b) (i j l : Fin d) (z : Fin (m + d) → ℝ) :
    pgrad m (fun a w ↦ F a (w i) (w j) - w l) b z = lam m (splitRight z i) (splitRight z j) := by
  ext k
  have h1 (t : ℝ) : splitLeft (Function.update z (Fin.castAdd d k) t) =
      Function.update (splitLeft z) k t := by
    ext k'
    rcases eq_or_ne k' k with rfl | h
    · simp [splitLeft]
    · have h' : Fin.castAdd d k' ≠ Fin.castAdd d k := fun h' ↦ h (Fin.castAdd_injective m d h')
      simp [splitLeft, h, h']
  have h2 (t : ℝ) : splitRight (Function.update z (Fin.castAdd d k) t) = splitRight z := by
    ext k'
    have h' : Fin.natAdd m k' ≠ Fin.castAdd d k := by
      rw [Ne, Fin.ext_iff, Fin.val_natAdd, Fin.val_castAdd]
      omega
    simp [splitRight, h']
  simp only [pgrad, partialDeriv, h1, h2]
  exact ((hasDerivAt_F_mix (splitLeft z) hb _ _ k _).sub_const _).deriv

/-- The functions `F a (w i) (w j) - w l` form a family of weight `1`. The indices `i`, `j`, `l`
need not be different. -/
theorem wt_F_sub (i j l : Fin d) : Wt D 1 fun a w ↦ F a (w i) (w j) - w l where
  cont a ha := by
    have h : Continuous fun w : Fin d → ℝ ↦ (w i, w j) := by fun_prop
    exact ((continuous_F ha).comp h).sub (continuous_apply l)
  meas w := (measurable_F (w i) (w j)).sub_const (w l)
  udef m b hb := by
    have h := uDefFun_F hexp han i j m b hb
    exact h.sub (IsDefinableFun.proj (IsDefinable.univ D (m + d)) (Fin.natAdd m l))
  wt m b hb := by
    refine .of_forall fun z ↦ ?_
    rw [pgrad_F_sub hb i j l z]
    exact lam_mem_W m _ _

end Definable

end P0066
