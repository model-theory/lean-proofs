module

public import Formalized.P0151.Fourier
public import PaperLib.NumberTheory.Prime.Goldbach.CircleMethodArcs

/-!
# Major arcs for the von Mangoldt sum

PaperLib gives an estimate near each reduced fraction with sufficiently small denominator.
We apply it at a reduced rational frequency itself and, separately, to all points of the
major arcs, taking periodicity into account.
-/

@[expose] public section

namespace P0151.Arc
open Filter CircleMethod PaperLib.Goldbach

/-- The scale on which we use the major-arc estimate. -/
def Bound (η : ℝ) (N : ℕ) : Prop :=
  ∀ (a b : ℕ), 0 < b → (b : ℝ) ≤ Real.log (N : ℝ) ^ (16 : ℕ) →
    Nat.Coprime a b → ∀ β : ℝ, |β| ≤ Real.log (N : ℝ) ^ (34 : ℕ) / N →
      ‖primeExpSum (N : ℝ) ((a : ℝ) / b + β) -
        ((ArithmeticFunction.moebius b : ℂ) / (b.totient : ℂ)) * geomExpSum N β‖ ≤ η * N

lemma eventually_bound {η : ℝ} (hη : 0 < η) : ∀ᶠ N : ℕ in atTop, Bound η N := by
  obtain ⟨C, hC, h⟩ := exists_primeExpSum_majorArc_approx ((16 : ℕ) : ℝ)
    ((35 : ℕ) : ℝ) (by norm_num) (by norm_num)
  simp only [Real.rpow_natCast] at h
  have hl : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (3:ℕ), hl.eventually (eventually_ge_atTop 1),
    hl.eventually (eventually_ge_atTop (2 * C / η))] with N hN3 hL1 hCη
  intro a b hb hbL hcop β hβ
  have hN : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  set L := Real.log (N : ℝ)
  have hL : 0 < L := by linarith
  have hβ' : (N : ℝ) * |β| ≤ L ^ (34 : ℕ) := by
    rw [mul_comm]; exact (le_div_iff₀ hN).mp hβ
  have hA : 1 + (N : ℝ) * |β| ≤ 2 * L ^ (34 : ℕ) := by
    have h1 : 1 ≤ L ^ (34 : ℕ) := one_le_pow₀ hL1
    linarith
  have hC' := (div_le_iff₀ hη).mp hCη
  refine (h N b a β hN3 hb hbL hcop).trans ?_
  rw [div_le_iff₀ (by positivity : 0 < L ^ (35 : ℕ))]
  calc
    _ ≤ C * N * (2 * L ^ (34 : ℕ)) := by gcongr
    _ = (2 * C) * N * L ^ (34 : ℕ) := by ring
    _ ≤ L * η * N * L ^ (34 : ℕ) := by gcongr
    _ = _ := by ring

lemma geom_zero (N : ℕ) : geomExpSum N 0 = N := by
  simp [geomExpSum_def, stdExp_zero, Nat.card_Icc]

/-- Reduction to lowest terms at a rational frequency. -/
lemma center_bound {η : ℝ} {N : ℕ} [NeZero N] (h : Bound η N) (j : ZMod N)
    (hle : ((N / Nat.gcd N j.val : ℕ) : ℝ) ≤ Real.log (N : ℝ) ^ (16 : ℕ)) :
    let b := N / Nat.gcd N j.val
    ‖primeExpSum (N : ℝ) ((j.val : ℝ) / N) -
      ((ArithmeticFunction.moebius b : ℂ) / (b.totient : ℂ)) * N‖ ≤ η * N := by
  let a := j.val / Nat.gcd N j.val
  let b := N / Nat.gcd N j.val
  have hN := NeZero.pos N
  have hg := Nat.gcd_pos_of_pos_left j.val hN
  have hb : 0 < b := Nat.div_pos (Nat.gcd_le_left j.val hN) hg
  have hc : Nat.Coprime a b := (Nat.coprime_div_gcd_div_gcd hg).symm
  have hf : (a : ℝ) / b = (j.val : ℝ) / N := by
    dsimp only [a, b]
    rw [Nat.cast_div_charZero (Nat.gcd_dvd_right ..), Nat.cast_div_charZero (Nat.gcd_dvd_left ..)]
    field_simp
  have hzero : |(0 : ℝ)| ≤ Real.log (N : ℝ) ^ (34 : ℕ) / N := by
    rw [abs_zero]; positivity
  have he := h a b hb hle hc 0 hzero
  rw [add_zero, geom_zero, hf] at he
  exact he

/-- Approximation at an arbitrary point in the major arcs. -/
lemma neighbor_bound {η : ℝ} {N : ℕ} [NeZero N] (h : Bound η N)
    (hL : 1 ≤ Real.log (N : ℝ)) {α : ℝ} (hα : α ∈ majorArcUnion
      ⌊(Real.log (N : ℝ)) ^ (16 : ℕ)⌋₊ ((N : ℝ) / (Real.log (N : ℝ)) ^ (34 : ℕ))) :
    ∃ (a b : ℕ) (m : ℤ), 0 < b ∧
      ‖primeExpSum (N : ℝ) α - ((ArithmeticFunction.moebius b : ℂ) / (b.totient : ℂ)) *
        geomExpSum N (α - a/b - m)‖ ≤ η * N := by
  set L := Real.log (N : ℝ)
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hN := NeZero.pos N
  obtain ⟨b, hb, a, _, hc, harc⟩ := mem_majorArcUnion_iff.mp hα
  obtain ⟨hb1, hb'⟩ := Finset.mem_Icc.mp hb
  have hbL : (b : ℝ) ≤ L ^ (16 : ℕ) :=
    (show (b : ℝ) ≤ ⌊L ^ (16 : ℕ)⌋₊ by exact_mod_cast hb').trans (Nat.floor_le (by positivity))
  obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq (α - a/b)
  refine ⟨a, b, m, hb1,?_⟩
  have hβ : |α - (a : ℝ)/b - m| ≤ L ^ (34 : ℕ) / N := by
    rw [← hm]
    refine (mem_majorArc_iff.mp harc).2.trans ?_
    have hk : 0 < (N : ℝ) / L ^ (34 : ℕ) := by positivity
    have he : (N : ℝ) / L ^ (34 : ℕ) ≤ b * ((N : ℝ) / L ^ (34 : ℕ)) :=
      le_mul_of_one_le_left hk.le (by exact_mod_cast hb1)
    exact (div_le_div_of_nonneg_left zero_le_one hk he).trans_eq (by rw [one_div, inv_div])
  have he := h a b hb1 hbL hc _ hβ
  rw [show (a : ℝ)/b + (α - a/b - m) = α - m * 1 by ring,
    ((primeExpSum_periodic _).int_mul m).sub_eq] at he
  exact he

end P0151.Arc
