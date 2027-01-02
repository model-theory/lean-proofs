module

public import Formalized.P0151.Fourier
public import Formalized.P0151.Progression
public import PaperLib.NumberTheory.DirichletCharacter.RamanujanSum
public import TauCeti.Analysis.Fourier.ZMod

/-!
# Local factors of a cyclic progression

We calculate the normalized Fourier transform of the reduced-residue weight
using Hölder's formula for Ramanujan sums. Restricting to a progression with
step q removes precisely the local factor at q, up to a constant. The remaining
modulus R has no small prime divisor.
-/

@[expose] public section

noncomputable section
namespace P0151
namespace LocalModel

/-- The periodically extended, mean-one weight on reduced residues. -/
def weight (N Q : ℕ) [NeZero N] (x : ZMod N) : ℝ :=
  if x.val.Coprime Q then (Q : ℝ) / Q.totient else 0

variable {N Q : ℕ} [NeZero N]

/-- A character of denominator dividing Q descends to the quotient modulo Q. -/
lemma denom_dvd (hQ : Q ∣ N) (k : ℕ) :
    N / Nat.gcd N k ∣ Q ↔ N / Q ∣ k := by
  have hN := NeZero.pos N
  rw [Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left ..) (Nat.gcd_pos_of_pos_left k hN),
      mul_comm _ Q, ← Nat.div_dvd_iff_dvd_mul hQ (Nat.pos_of_dvd_of_pos hQ hN),
      Nat.dvd_gcd_iff, and_iff_right (Nat.div_dvd_of_dvd hQ)]

lemma denom_eq (hQ : Q ∣ N) {k : ℕ} (hk : N / Q ∣ k) :
    N / Nat.gcd N k = Q / Nat.gcd (k / (N / Q)) Q := by
  let L := N / Q
  have hL : 0 < L := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hQ) (NeZero.pos N)
  have hN : N = L * Q := (Nat.div_mul_cancel hQ).symm
  obtain ⟨a, ha⟩ := hk
  change k = L * a at ha
  change N / Nat.gcd N k = Q / Nat.gcd (k / L) Q
  rw [ha, hN, Nat.gcd_mul_left, Nat.mul_div_mul_left _ _ hL, Nat.mul_div_cancel_left _ hL,
      Nat.gcd_comm]

/-- Conversion between the positive-sign transform and the usual DFT. -/
lemma hat_weight_dft [NeZero Q] (j : ZMod N) :
    hat (weight N Q) j =
      ((Q : ℂ) / Q.totient) *
        ZMod.dft (fun x : ZMod N => (1 : DirichletCharacter ℂ Q) (x.val : ZMod Q))
          ((-(j.val : ℤ) : ℤ) : ZMod N) / (N : ℂ) := by
  rw [hat, ZMod.dft_apply, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val, mul_neg, neg_neg, smul_eq_mul,
      weight]
  by_cases hx : x.val.Coprime Q
  · rw [ite_eq_left hx, MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr hx), mul_one,
        Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast]
  · rw [ite_eq_right hx, MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp hx),
        Complex.ofReal_zero, zero_mul, mul_zero, mul_zero]

/-- Exact Fourier coefficients at every frequency, including the zero mode. -/
theorem hat_weight (hQ : Q ∣ N) (j : ZMod N) :
    hat (weight N Q) j = model Q j := by
  have hN := NeZero.pos N
  have hQp := Nat.pos_of_dvd_of_pos hQ hN
  let : NeZero Q := ⟨hQp.ne'⟩
  rw [hat_weight_dft, ZMod.dft_comp_natCast_val hQ (1 : DirichletCharacter ℂ Q)]
  unfold model
  dsimp only
  by_cases hj : N / Q ∣ j.val
  · have hi : ((N / Q : ℕ) : ℤ) ∣ (j.val : ℤ) := Int.ofNat_dvd.mpr hj
    rw [ite_eq_left (dvd_neg.mpr hi), ite_eq_left ((denom_dvd hQ _).mpr hj), denom_eq hQ hj,
        Int.neg_ediv_of_dvd hi, ← Int.natCast_ediv, Int.cast_neg, Int.cast_natCast,
        ZMod.dft_one_dirichletCharacter, ZMod.ramanujanSum_neg,
        ZMod.ramanujanSum_natCast_eq_holder, nsmul_eq_mul]
    have hd := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right (j.val / (N / Q)) Q)
    have ht := Nat.totient_pos.mpr (Nat.pos_of_dvd_of_pos hd hQp)
    have htQ := Nat.totient_pos.mpr hQp
    rw [Nat.cast_div (Nat.totient_dvd_of_dvd hd) (by positivity : (_ : ℂ) ≠ 0),
        Nat.cast_div hQ (by positivity : (Q : ℂ) ≠ 0)]
    field_simp
  · have hi := mt Int.ofNat_dvd.mp hj
    rw [ite_eq_right (mt dvd_neg.mp hi), ite_eq_right (mt (denom_dvd hQ _).mp hj),
      mul_zero, zero_div]

lemma model_zero : model (N := N) Q 0 = 1 := by
  simp [model, Nat.div_self (NeZero.pos N)]

variable {w q R M r : ℕ} [NeZero M]

/-- Every nontrivial divisor of R has totient at least w. -/
lemma totient_large (hs : ContainsSmallPrimes w q) (hc : Nat.Coprime q R)
    {b : ℕ} (hb : b ∣ R) (hb1 : b ≠ 1) (hbp : 0 < b) : w ≤ b.totient := by
  obtain ⟨p, hp, hpb⟩ := Nat.exists_prime_and_dvd hb1
  have hpw : w < p := by
    by_contra! he
    have hpc : p.Coprime R := hc.of_dvd_left (hs p hp he)
    exact hp.ne_one (hpc.eq_one_of_dvd (hpb.trans hb))
  have hle := Nat.le_of_dvd (Nat.totient_pos.mpr hbp) (Nat.totient_dvd_of_dvd hpb)
  rw [Nat.totient_prime hp] at hle
  omega

/-- The coefficients away from the mean are small when R avoids the small primes. -/
lemma model_nonzero {ε : ℝ} (hε : 0 < ε) (hw : 8 ≤ ε * w)
    (hs : ContainsSmallPrimes w q) (hc : Nat.Coprime q R) (j : ZMod M) (hj : j ≠ 0) :
    ‖model R j‖ ≤ ε / 8 := by
  let b := M / Nat.gcd M j.val
  change ‖if b ∣ R then (ArithmeticFunction.moebius b : ℂ) / (b.totient : ℂ) else 0‖ ≤ _
  by_cases hb : b ∣ R
  · have hb1 : b ≠ 1 := by
      intro h
      have ha : Nat.gcd M j.val * b = M := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
      rw [h, mul_one] at ha
      have hp : 0 < j.val := Nat.pos_of_ne_zero ((ZMod.val_eq_zero j).not.mpr hj)
      exact (ZMod.val_lt j).not_ge (ha.ge.trans (Nat.gcd_le_right M hp))
    have hbp : 0 < b :=
      Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)) (NeZero.pos M)
    have hφ : (w : ℝ) ≤ b.totient := by exact_mod_cast totient_large hs hc hb hb1 hbp
    have hφp := Nat.totient_pos.mpr hbp
    have hμ : |(ArithmeticFunction.moebius b : ℝ)| ≤ 1 := by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := b))
    rw [ite_eq_left hb, norm_div, Complex.norm_intCast, Complex.norm_natCast,
        div_le_iff₀ (by positivity : (0 : ℝ) < b.totient)]
    linarith [mul_le_mul_of_nonneg_left hφ hε.le]
  · rw [ite_eq_right hb, norm_zero]
    positivity

variable [NeZero (q * M)]

/-- A unit modulo R absorbs the step q. Lift the resulting translation to ZMod M. -/
lemma restricted_weight (hr : Nat.Coprime r q) (hc : Nat.Coprime q R) (hR : R ∣ M) :
    ∃ t : ZMod M, ∀ y : ZMod M,
      weight (q * M) (q * R) ((r : ZMod (q * M)) + q * (y.val : ZMod (q * M))) =
        ((q : ℝ) / q.totient) * weight M R (y + t) := by
  have hQR : q * R ∣ q * M := Nat.mul_dvd_mul_left q hR
  let u := ZMod.unitOfCoprime q hc
  obtain ⟨t, ht⟩ := ZMod.castHom_surjective hR ((↑u⁻¹ : ZMod R) * (r : ZMod R))
  have hu : (q : ZMod R) * t.cast = (r : ZMod R) := by
    rw [ZMod.castHom_apply] at ht
    rw [ht]
    exact u.mul_inv_cancel_left _
  refine ⟨t, fun y => ?_⟩
  have hy : ((r : ZMod (q * M)) + q * (y.val : ZMod (q * M))).val.Coprime (q * R) ↔
      (y + t).val.Coprime R := by
    have he : (r : ZMod R) + q * (y.val : ZMod R) = (q : ZMod R) * ((y + t).val : ZMod R) := by
      rw [ZMod.natCast_val, ZMod.natCast_val, ZMod.cast_add hR, mul_add, hu, add_comm]
    rw [← Nat.cast_mul, ← Nat.cast_add, ← ZMod.isUnit_iff_coprime, ZMod.natCast_val,
        ZMod.cast_natCast hQR, ZMod.isUnit_iff_coprime, Nat.coprime_mul_iff_right,
        Nat.coprime_add_mul_left_left, and_iff_right hr, ← ZMod.isUnit_iff_coprime, Nat.cast_add,
        Nat.cast_mul, he, IsUnit.mul_iff, and_iff_right ((ZMod.isUnit_iff_coprime q R).mpr hc),
        ZMod.isUnit_iff_coprime]
  simp only [weight, hy, Nat.totient_mul hc]
  split
  · rw [Nat.cast_mul, Nat.cast_mul, div_mul_div_comm]
  · rw [mul_zero]

/-- Translation contributes only a phase to a Fourier coefficient. -/
lemma hat_translate (c : ℝ) (f : ZMod M → ℝ) (t j : ZMod M) :
    hat (fun y => c * f (y + t)) j =
      (c : ℂ) * ZMod.stdAddChar (-(t * j)) * hat f j := by
  rw [hat, hat, ← mul_div_assoc, Finset.mul_sum]
  congr 1
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight t)]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Equiv.coe_addRight, Complex.ofReal_mul]
  rw [mul_mul_mul_comm (c : ℂ) (ZMod.stdAddChar (-(t * j))),
      ← AddChar.map_add_eq_mul, add_mul, add_left_comm, neg_add_cancel, add_zero]

lemma hat_at_zero (b : ZMod M → ℝ) :
    hat b 0 = (((∑ y, b y) / M : ℝ) : ℂ) := by
  simp [hat]

/-- Restrict the exact model to an admissible progression. The constant at the
zero mode is q/φ(q), and at every other mode the remaining factor is a phase
times the reduced-residue coefficient of modulus R. -/
theorem restricted_hat (hr : Nat.Coprime r q) (hc : Nat.Coprime q R) (hR : R ∣ M) :
    ∃ t : ZMod M, ∀ j : ZMod M,
      hat (fun y : ZMod M => weight (q * M) (q * R)
          ((r : ZMod (q * M)) + q * (y.val : ZMod (q * M)))) j =
        (((q : ℝ) / q.totient : ℝ) : ℂ) * ZMod.stdAddChar (-(t * j)) * model R j := by
  obtain ⟨t, ht⟩ := restricted_weight hr hc hR
  refine ⟨t, fun j => ?_⟩
  simp_rw [ht, hat_translate, hat_weight hR]

end LocalModel

open LocalModel in
/-- Uniform Fourier control on all admissible progressions of step q. -/
theorem local_model {ε : ℝ} (hε : 0 < ε) (he : ε ≤ 1)
    {w q R M r : ℕ} [NeZero M] [NeZero q] [NeZero (q * M)]
    (hw : 8 ≤ ε * w) (hs : ContainsSmallPrimes w q)
    (hr : Nat.Coprime r q) (hc : Nat.Coprime q R) (hR : R ∣ M)
    (a : ZMod (q * M) → ℝ)
    (h : ∀ j, ‖hat a j - model (q * R) j‖ ≤ ε / (8 * q)) :
    let b : ZMod M → ℝ := fun y => a ((r : ZMod (q * M)) + q * (y.val : ZMod (q * M)))
    0 < (∑ y, b y) ∧ ∀ j : ZMod M, j ≠ 0 → ‖hat b j‖ ≤ ε * ((∑ y, b y) / M) := by
  intro b
  let c : ℝ := (q : ℝ) / q.totient
  have htq := Nat.totient_pos.mpr (NeZero.pos q)
  have hc1 : 1 ≤ c := by
    exact (one_le_div (by positivity : 0 < (q.totient : ℝ))).mpr
      (by exact_mod_cast Nat.totient_le q)
  obtain ⟨t, ht⟩ := restricted_hat hr hc hR
  have hd (j : ZMod M) :
      ‖hat b j - (c : ℂ) * ZMod.stdAddChar (-(t * j)) * model R j‖ ≤ ε / 8 := by
    rw [show (c : ℂ) * ZMod.stdAddChar (-(t * j)) * model R j = _ from (ht j).symm]
    refine thin_hat hε r a _ (fun k => ?_) j
    rw [hat_weight (Nat.mul_dvd_mul_left q hR)]
    exact h k
  have hm : (c + 1)/8 ≤ (∑ y, b y) / (M : ℝ) := by
    have h0 := hd 0
    rw [hat_at_zero, model_zero, mul_zero, neg_zero, AddChar.map_zero_eq_one, mul_one,
        mul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h0
    linarith [(abs_le.mp h0).1]
  constructor
  · have hm' : 0 < (∑ y, b y) / (M : ℝ) := lt_of_lt_of_le (by linarith) hm
    rwa [lt_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos M) : (0 : ℝ) < M), zero_mul] at hm'
  · intro j hj
    refine (norm_le_norm_sub_add _ _).trans (add_le_add (hd j) le_rfl |>.trans ?_)
    rw [norm_mul, norm_mul, AddChar.norm_apply, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith : 0 ≤ c)]
    have hj' := model_nonzero hε hw hs hc j hj
    linarith [mul_le_mul_of_nonneg_left hj' (by linarith : 0 ≤ c),
              mul_le_mul_of_nonneg_left hm hε.le]

end P0151
end
