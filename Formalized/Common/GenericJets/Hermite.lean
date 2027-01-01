module

public import Formalized.Common.GenericJets.Near
public import Formalized.Common.GenericJets.Rank
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.LocalExtr.Rolle
import TauCeti.LinearAlgebra.HermiteInterpolation

/-!
# Several points with the same limit

Let `z₀` be a number in the interval of the function number `j`, and let `T` different points for
this function be infinitely close to `z₀`. Their coordinates with numbers at most `h` determine
approximately more coordinates of `z₀`, namely those with numbers at most `T * h`
(`exists_near_crd`).

If `z₀` is not the left end point, take the polynomial `Q` of degree less than `T * h` that has at
the `T` points the same derivatives of order less than `h` as the function `f j` (Hermite
interpolation).

* The coefficients of `Q` lie in every field that contains the coordinates of the points. So the
  derivatives of `Q` at the points are algebraic over these coordinates.
* By Rolle's theorem, with multiplicities, every derivative of `f j - Q` of order less than `T * h`
  has a zero in every interval that contains the points. The derivative of order `T * h` is that of
  `f j`, so it is bounded. Going down from it one gets that all derivatives of smaller order are
  small if the interval is short. So the derivatives of `Q` at one of the points are infinitely
  close to those of `f j` at `z₀`.

The estimate is proved for real points, with a constant that depends only on the distance of the
points from the left end point. It follows for hyperreal points, because a polynomial over `ℝ*` is
given by a sequence of real polynomials.

If `z₀` is the left end point, then the powers in the expansion of `f j` take the place of the
powers in `Q` (`Formalized.Common.GenericJets.LeftEnd`).
-/

@[expose] public section

open Filter Set

namespace GenericJets

/-! ### Rolle's theorem -/

/-- Rolle's theorem with multiplicities for a sequence of functions `F i` on `[a, b]`, where
`F (i + 1)` is the derivative of `F i`: if `F 0, …, F (h - 1)` vanish at `T` different points, then
`F i` has a zero for every `i < T * h`. -/
theorem exists_zero_of_hasDerivWithinAt {a b : ℝ} (hab : a < b) {F : ℕ → ℝ → ℝ}
    (hF : ∀ i, ∀ x ∈ Icc a b, HasDerivWithinAt (F i) (F (i + 1) x) (Icc a b) x) {T h : ℕ}
    {w : Fin T → ℝ} (hw : Function.Injective w) (hwI : ∀ t, w t ∈ Icc a b)
    (h0 : ∀ t, ∀ i < h, F i (w t) = 0) {i : ℕ} (hi : i < T * h) : ∃ ξ ∈ Icc a b, F i ξ = 0 := by
  have h1 (k : ℕ) : ∀ x ∈ Icc a b, iteratedDerivWithin k (F 0) (Icc a b) x = F k x := by
    induction k with
    | zero => exact fun x _ => by rw [iteratedDerivWithin_zero]
    | succ k ih =>
      intro x hx
      rw [iteratedDerivWithin_succ, derivWithin_congr ih (ih x hx)]
      exact (hF k x hx).derivWithin (uniqueDiffOn_Icc hab x hx)
  obtain ⟨ξ, hξ, h2⟩ := TauCeti.exists_iteratedDerivWithin_eq_zero_of_continuousOn (t := Icc a b)
    (N := i) (g := F 0)
    (fun k _ => ContinuousOn.congr (fun x hx => (hF k x hx).continuousWithinAt) (h1 k))
    (s := Finset.univ) (z := w) hw.injOn (fun t _ => hwI t) (fun _ => h) (by simpa using hi)
    (fun t _ k hk => (h1 k _ (hwI t)).trans (h0 t k hk))
  exact ⟨ξ, hξ, (h1 i ξ hξ).symm.trans h2⟩

/-- If in addition `F (T * h)` is bounded by `B`, then `F i` is bounded by `B * (b - a) ^ n` for
`i + n = T * h`. So the functions before `F (T * h)` are small on short intervals. -/
theorem abs_le_mul_pow_of_hasDerivWithinAt {a b : ℝ} (hab : a < b) {F : ℕ → ℝ → ℝ}
    (hF : ∀ i, ∀ x ∈ Icc a b, HasDerivWithinAt (F i) (F (i + 1) x) (Icc a b) x) {T h : ℕ}
    {w : Fin T → ℝ} (hw : Function.Injective w) (hwI : ∀ t, w t ∈ Icc a b)
    (h0 : ∀ t, ∀ i < h, F i (w t) = 0) {B : ℝ} (hB : ∀ x ∈ Icc a b, |F (T * h) x| ≤ B) (n i : ℕ)
    (hi : i + n = T * h) : ∀ x ∈ Icc a b, |F i x| ≤ B * (b - a) ^ n := by
  induction n generalizing i with
  | zero => rw [← hi] at hB; simpa using hB
  | succ n ih =>
    intro x hx
    obtain ⟨ξ, hξ, h1⟩ := exists_zero_of_hasDerivWithinAt hab hF hw hwI h0 (i := i) (by omega)
    have h2 := ih (i + 1) (by omega)
    have h3 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (hF i) h2 (convex_Icc a b) hξ hx
    rw [h1, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h3
    refine h3.trans ?_
    rw [pow_succ, ← mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ ((abs_nonneg _).trans (h2 x hx))
    exact abs_sub_le_iff.2 ⟨by linarith [hx.2, hξ.1], by linarith [hx.1, hξ.2]⟩

/-- The estimate on an interval `[a, b]` on which the function `f 0` is smooth, with the derivatives
`f i`. Let `Q` be a polynomial of degree less than `T * h` that has at `T` different points `w t`
the same derivatives of order less than `h` as `f 0`. If the points have at most the distance `ρ`
from `z`, then the derivatives of `Q` of order less than `T * h` at the points differ from those of
`f 0` at `z` by at most a multiple of `ρ`. The factor depends only on a bound `B` for the
derivatives and on the length of the interval. -/
theorem hermite_bound {a b : ℝ} (hab : a < b) {f : ℕ → ℝ → ℝ}
    (hder : ∀ i, ∀ x ∈ Icc a b, HasDerivWithinAt (f i) (f (i + 1) x) (Icc a b) x) {T h : ℕ} {B : ℝ}
    (hB : ∀ i ≤ T * h, ∀ x ∈ Icc a b, |f i x| ≤ B) {z : ℝ} (hz : z ∈ Icc a b) {w : Fin T → ℝ}
    (hw : Function.Injective w) (hwI : ∀ t, w t ∈ Icc a b) {Q : Polynomial ℝ}
    (hQ : Q.degree < (T * h : ℕ))
    (hfit : ∀ t, ∀ i < h, (Polynomial.derivative^[i] Q).eval (w t) = f i (w t)) {ρ₀ : ℝ}
    (hρ₀ : ∀ t, |w t - z| ≤ ρ₀) (t : Fin T) {i : ℕ} (hi : i < T * h) :
    |(Polynomial.derivative^[i] Q).eval (w t) - f i z| ≤
      B * (2 * (1 + 2 * (b - a)) ^ (T * h) + 1) * ρ₀ := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (Nat.zero_le _) z hz)
  have hK := pow_nonneg (by linarith : 0 ≤ 1 + 2 * (b - a)) (T * h)
  -- we may assume that `ρ ≤ b - a`
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (min_le_left ρ₀ (b - a))
    (mul_nonneg hB0 (by linarith)))
  have hρ (s) : |w s - z| ≤ min ρ₀ (b - a) := le_min (hρ₀ s)
    (abs_sub_le_iff.2 ⟨by linarith [(hwI s).2, hz.1], by linarith [(hwI s).1, hz.2]⟩)
  have hρL : min ρ₀ (b - a) ≤ b - a := min_le_right _ _
  generalize min ρ₀ (b - a) = ρ at hρ hρL ⊢
  rcases ((abs_nonneg _).trans (hρ t)).eq_or_lt with rfl | hρ0
  · -- all points are equal to `z`, so there is only one
    have h1 (s) : w s = z := sub_eq_zero.1 (abs_nonpos_iff.1 (hρ s))
    have h2 : Subsingleton (Fin T) := ⟨fun s s' => hw ((h1 s).trans (h1 s').symm)⟩
    have h3 : T ≤ 1 := by simpa using Fintype.card_le_one_iff_subsingleton.2 h2
    rw [hfit t i (hi.trans_le (by simpa using Nat.mul_le_mul_right h h3)), h1 t]
    simp
  · -- the interval `[a', b']` of all numbers in `[a, b]` with distance at most `ρ` from `z`
    obtain ⟨a', ha'⟩ : ∃ a', a' = max a (z - ρ) := ⟨_, rfl⟩
    obtain ⟨b', hb'⟩ : ∃ b', b' = min b (z + ρ) := ⟨_, rfl⟩
    have hab' : a' < b' := by
      rw [ha', hb']
      exact max_lt (lt_min hab (by linarith [hz.1])) (lt_min (by linarith [hz.2]) (by linarith))
    have hsub : Icc a' b' ⊆ Icc a b :=
      Icc_subset_Icc (ha' ▸ le_max_left _ _) (hb' ▸ min_le_left _ _)
    have hlen : b' - a' ≤ 2 * ρ := by
      linarith [le_max_right a (z - ρ), min_le_right b (z + ρ)]
    have hwI' (s) : w s ∈ Icc a' b' := by
      have h1 := abs_sub_le_iff.1 (hρ s)
      rw [ha', hb']
      exact ⟨max_le (hwI s).1 (by linarith), le_min (hwI s).2 (by linarith)⟩
    have h1 := abs_le_mul_pow_of_hasDerivWithinAt hab'
      (F := fun i x => (Polynomial.derivative^[i] Q).eval x - f i x) (fun k x hx => by
        rw [Function.iterate_succ_apply']
        exact (Polynomial.hasDerivAt _ x).hasDerivWithinAt.sub ((hder k x (hsub hx)).mono hsub))
      hw hwI' (fun s k hk => sub_eq_zero.2 (hfit s k hk)) (B := B) (fun x hx => by
        rw [Polynomial.iterate_derivative_eq_zero_of_degree_lt hQ, Polynomial.eval_zero, zero_sub,
          abs_neg]
        exact hB _ le_rfl x (hsub hx)) (T * h - i) i (by omega) (w t) (hwI' t)
    have h2 : |f i (w t) - f i z| ≤ B * |w t - z| :=
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (hder i) (hB (i + 1) hi) (convex_Icc _ _)
        hz (hwI t)
    have h3 : (b' - a') ^ (T * h - i) ≤ 2 * ρ * (1 + 2 * (b - a)) ^ (T * h) := by
      obtain ⟨n, hn⟩ : ∃ n, T * h - i = n + 1 := ⟨T * h - i - 1, by omega⟩
      rw [hn]
      refine (pow_le_pow_left₀ (by linarith) hlen _).trans ?_
      rw [pow_succ']
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      exact (pow_le_pow_left₀ (by linarith) (by linarith) n).trans
        (pow_le_pow_right₀ (by linarith) (by omega))
    have h4 := mul_le_mul_of_nonneg_left h3 hB0
    have h5 := mul_le_mul_of_nonneg_left (hρ t) hB0
    calc |(Polynomial.derivative^[i] Q).eval (w t) - f i z|
        ≤ |(Polynomial.derivative^[i] Q).eval (w t) - f i (w t)| +
          |f i (w t) - f i z| := abs_sub_le _ _ _
      _ ≤ B * (2 * ρ * (1 + 2 * (b - a)) ^ (T * h)) + B * ρ :=
          add_le_add (h1.trans h4) (h2.trans h5)
      _ = _ := by ring

variable {J : Type} (D : JetData J)

/-- The estimate of `hermite_bound` for the function number `j` on the interval `[a j + c, b j]`.
The factor is a multiple of a power of `1 / c`. -/
theorem exists_hermite_bound (j : J) (T h : ℕ) : ∃ C N : ℕ, ∀ c > 0, c ≤ 1 →
    ∀ z ∈ Icc (D.a j : ℝ) (D.b j), D.a j + c < z → ∀ w : Fin T → ℝ, Function.Injective w →
    (∀ t, w t ∈ Icc (D.a j : ℝ) (D.b j)) → (∀ t, D.a j + c < w t) →
    ∀ Q : Polynomial ℝ, Q.degree < (T * h : ℕ) →
    (∀ t, ∀ i < h, (Polynomial.derivative^[i] Q).eval (w t) = D.f j i (w t)) →
    ∀ ρ, (∀ t, |w t - z| ≤ ρ) → ∀ t, ∀ i < T * h,
      |(Polynomial.derivative^[i] Q).eval (w t) - D.f j i z| ≤ C * c⁻¹ ^ N * ρ := by
  have hab : (D.a j : ℝ) < D.b j := by exact_mod_cast D.a_lt_b j
  choose C N hCN using fun i =>
    (D.hasLeftExpansion j).exists_bound hab (D.hasDerivWithinAt j) i
  obtain ⟨K, hK⟩ := exists_nat_ge (2 * (1 + 2 * ((D.b j : ℝ) - D.a j)) ^ (T * h) + 1)
  refine ⟨(∑ i ∈ Finset.range (T * h + 1), C i) * K, ∑ i ∈ Finset.range (T * h + 1), N i,
    fun c hc hc1 z hz hcz w hw hwI hcw Q hQ hfit ρ hρ t i hi => ?_⟩
  have hsub : Icc (D.a j + c : ℝ) (D.b j) ⊆ Icc (D.a j : ℝ) (D.b j) :=
    Icc_subset_Icc_left (by linarith)
  have hc' : 1 ≤ c⁻¹ := (one_le_inv₀ hc).2 hc1
  have h1 := hermite_bound (a := D.a j + c) (hcz.trans_le hz.2) (fun i x hx =>
    (D.hasDerivWithinAt j i x ⟨by linarith [hx.1], hx.2⟩).mono hsub) (T := T) (h := h)
    (B := (∑ i ∈ Finset.range (T * h + 1), C i : ℕ) * c⁻¹ ^ ∑ i ∈ Finset.range (T * h + 1), N i)
    (fun i hi x hx => by
      have h2 : i ∈ Finset.range (T * h + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hi)
      refine (hCN i x ⟨by linarith [hx.1], hx.2⟩).trans (mul_le_mul ?_ ?_ ?_ (Nat.cast_nonneg _))
      · exact_mod_cast Finset.single_le_sum (fun i _ => Nat.zero_le (C i)) h2
      · refine (pow_le_pow_left₀ (inv_nonneg.2 (by linarith [hx.1])) (inv_anti₀ hc
          (by linarith [hx.1])) _).trans (pow_le_pow_right₀ hc' ?_)
        exact Finset.single_le_sum (fun i _ => Nat.zero_le (N i)) h2
      · exact pow_nonneg (inv_nonneg.2 (by linarith [hx.1])) _)
    ⟨hcz.le, hz.2⟩ hw (fun t => ⟨(hcw t).le, (hwI t).2⟩) hQ hfit hρ t hi
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ ((abs_nonneg _).trans (hρ t)))
  have h3 : 2 * (1 + 2 * ((D.b j : ℝ) - (D.a j + c))) ^ (T * h) + 1 ≤ K := by
    refine le_trans ?_ hK
    have h4 := pow_le_pow_left₀ (by linarith [hcz.trans_le hz.2] :
      0 ≤ 1 + 2 * ((D.b j : ℝ) - (D.a j + c))) (by linarith :
      1 + 2 * ((D.b j : ℝ) - (D.a j + c)) ≤ 1 + 2 * ((D.b j : ℝ) - D.a j)) (T * h)
    linarith
  refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
  push_cast
  ring

/-! ### Hyperreal numbers -/

/-- A polynomial over the hyperreal numbers is given by a sequence of real polynomials. -/
theorem exists_polynomial_seq {Q : Polynomial ℝ*} {N : ℕ} (hQ : Q.degree < N) :
    ∃ q : ℕ → Polynomial ℝ, (∀ n, (q n).degree < N) ∧ ∀ (k : ℕ) (v : ℕ → ℝ),
      (Polynomial.derivative^[k] Q).eval (Hyperreal.ofSeq v) =
        Hyperreal.ofSeq fun n => (Polynomial.derivative^[k] (q n)).eval (v n) := by
  let e : (ℕ → ℝ) →+* ℝ* := ⟨⟨⟨Hyperreal.ofSeq, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩
  obtain ⟨Q', rfl, hd⟩ := Polynomial.exists_degree_eq_of_mem_lifts
    (Polynomial.mem_lifts_of_surjective (f := e) Hyperreal.ofSeq_surjective Q)
  refine ⟨fun n => Q'.map (Pi.evalRingHom _ n),
    fun n => Polynomial.degree_map_le.trans_lt (hd ▸ hQ), fun k v => ?_⟩
  rw [Polynomial.iterate_derivative_map]
  refine (Polynomial.eval_map_apply (f := e) v).trans
    (congrArg Hyperreal.ofSeq (funext fun n => ?_))
  rw [Polynomial.iterate_derivative_map]
  exact (Polynomial.eval_map_apply (f := Pi.evalRingHom _ n) v).symm

/-- The estimate of `exists_hermite_bound` for hyperreal points. -/
theorem exists_hermite_bound_star (j : J) (T h : ℕ) : ∃ C N : ℕ, ∀ c > 0, c ≤ 1 →
    ∀ z ∈ D.I j, D.a j + c < z → ∀ w : Fin T → ℝ*, Function.Injective w →
    (∀ t, w t ∈ D.I j) → (∀ t, D.a j + c < w t) →
    ∀ Q : Polynomial ℝ*, Q.degree < (T * h : ℕ) →
    (∀ t, ∀ i < h, (Polynomial.derivative^[i] Q).eval (w t) = D.F j i (w t)) →
    ∀ ρ, (∀ t, |w t - z| ≤ ρ) → ∀ t, ∀ i < T * h,
      |(Polynomial.derivative^[i] Q).eval (w t) - D.F j i z| ≤ C * c⁻¹ ^ N * ρ := by
  obtain ⟨C, N, hC⟩ := exists_hermite_bound D j T h
  refine ⟨C, N, fun c hc hc1 z hz hcz w hw hwI hcw Q hQ hfit ρ hρ t i hi => ?_⟩
  -- representatives
  obtain ⟨c, rfl⟩ := Hyperreal.ofSeq_surjective c
  obtain ⟨z, rfl⟩ := Hyperreal.ofSeq_surjective z
  obtain ⟨ρ, rfl⟩ := Hyperreal.ofSeq_surjective ρ
  choose v hv using fun t => Hyperreal.ofSeq_surjective (w t)
  obtain rfl : (fun t => Hyperreal.ofSeq (v t)) = w := funext hv
  obtain ⟨q, hq, hqe⟩ := exists_polynomial_seq hQ
  have habs (s r : ℕ → ℝ) : |Hyperreal.ofSeq s - Hyperreal.ofSeq r| =
    Hyperreal.ofSeq fun n => |s n - r n| := Germ.abs_def _
  have hac : (D.a j : ℝ*) + Hyperreal.ofSeq c = Hyperreal.ofSeq fun m => (D.a j : ℝ) + c m := by
    rw [ratCast_eq_ofSeq]; rfl
  rw [hac, Hyperreal.ofSeq_lt_ofSeq] at hcz
  simp only [hac, Hyperreal.ofSeq_lt_ofSeq] at hcw
  -- almost all of them satisfy the conditions
  have h1 : ∀ᶠ n in hyperfilter ℕ, ∀ t s, v t n = v s n → t = s :=
    eventually_all.2 fun t => eventually_all.2 fun s => Ultrafilter.eventually_imp.2 fun h1 =>
      .of_forall fun _ => hw (Germ.coe_eq.2 h1)
  have h2 : ∀ᶠ n in hyperfilter ℕ, ∀ t, v t n ∈ Icc (D.a j : ℝ) (D.b j) :=
    eventually_all.2 fun t => D.ofSeq_mem_I.1 (hwI t)
  have h3 : ∀ᶠ n in hyperfilter ℕ, ∀ t, ∀ k ∈ Finset.range h,
      (Polynomial.derivative^[k] (q n)).eval (v t n) = D.f j k (v t n) :=
    eventually_all.2 fun t => (eventually_all_finset _).2 fun k hk =>
      Germ.coe_eq.1 ((hqe k (v t)).symm.trans (hfit t k (Finset.mem_range.1 hk)))
  have h4 : ∀ᶠ n in hyperfilter ℕ, ∀ t, |v t n - z n| ≤ ρ n :=
    eventually_all.2 fun t => Hyperreal.ofSeq_le_ofSeq.1 ((habs _ _).symm.trans_le (hρ t))
  have h5 : ∀ᶠ n in hyperfilter ℕ, 0 < c n := Hyperreal.ofSeq_lt_ofSeq.1 hc
  have h6 : ∀ᶠ n in hyperfilter ℕ, c n ≤ 1 := Hyperreal.ofSeq_le_ofSeq.1 hc1
  rw [hqe, JetData.F, star_ofSeq, habs]
  refine Hyperreal.ofSeq_le_ofSeq.2 (?_ : ∀ᶠ n in hyperfilter ℕ, _ ≤ (C : ℝ) * (c n)⁻¹ ^ N * ρ n)
  filter_upwards [h1, h2, h3, h4, h5, h6, D.ofSeq_mem_I.1 hz, hcz, eventually_all.2 hcw]
    with n h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact hC _ h5 h6 _ h7 h8 (fun t => v t n) (fun t s => h1 t s) h2 h9 (q n) (hq n)
    (fun t k hk => h3 t k (Finset.mem_range.2 hk)) (ρ n) h4 t i hi

/-- Let the points of the nonempty set `Y` belong to the same function as the point `P₀`, which is
not at the left end point, and let them be infinitely close to it. Then the coordinates of `P₀` with
numbers at most `#Y * h` are infinitely close to numbers that are algebraic over the coordinates of
`Y` with numbers at most `h`. -/
theorem exists_near_crd_of_lt {S : Subfield ℝ*} {Y : Finset D.Pt} (hY : Y.Nonempty) {P₀ : D.Pt}
    (hP₀ : P₀.val ∈ S) (ha : (D.a P₀.idx : ℝ*) < P₀.val) (hidx : ∀ P ∈ Y, P.idx = P₀.idx)
    (hnear : ∀ P ∈ Y, Near S P.val P₀.val) {h i : ℕ} (hi : i ≤ Y.card * h) :
    ∃ u ∈ acl ℝ* (D.E h Y), Near S u (P₀.crd i) := by
  obtain _ | m := i
  · obtain ⟨P, hP⟩ := hY
    exact ⟨P.val, (acl ℝ*).le_closure _ ⟨P, hP, 0, Nat.zero_le _, rfl⟩, hnear P hP⟩
  obtain ⟨C, N, hC⟩ := exists_hermite_bound_star D P₀.idx Y.card h
  -- the coordinates of the points of `Y` lie in the field `K`
  let K := aclField (D.E h Y)
  let e := Y.equivFin.symm
  have hK (t : Fin Y.card) (k : ℕ) (hk : k ≤ h) : (e t).1.crd k ∈ K :=
    (acl ℝ*).le_closure _ ⟨e t, (e t).2, k, hk, rfl⟩
  let w : Fin Y.card → K := fun t => ⟨(e t).1.crd 0, hK t 0 (Nat.zero_le _)⟩
  have hw : Function.Injective w := fun s t hst => e.injective (Subtype.ext (JetData.Pt.ext
    ((hidx _ (e s).2).trans (hidx _ (e t).2).symm) (congrArg Subtype.val hst)))
  -- the Hermite polynomial over `K`
  obtain ⟨⟨Q, hQd⟩, hQ⟩ := (Polynomial.ordinaryHermiteJet_bijective_iff_of_charZero (K := K)
    (a := w) (m := fun _ => h)).2 (fun s t hst _ _ he => hst (hw he)) |>.2
    fun t k => ⟨(e t).1.crd (k + 1), hK t (k + 1) k.2⟩
  have hev (t : Fin Y.card) (k : ℕ) : (Polynomial.derivative^[k] (Q.map K.subtype)).eval
      (e t).1.val = ((Polynomial.derivative^[k] Q).eval (w t) : K) := by
    rw [Polynomial.iterate_derivative_map]
    exact Polynomial.eval_map_apply (f := K.subtype) (w t)
  have hfit (t : Fin Y.card) (k : ℕ) (hk : k < h) : (Polynomial.derivative^[k]
      (Q.map K.subtype)).eval (e t).1.val = D.F P₀.idx k (e t).1.val := by
    have h1 := congrFun (congrFun hQ t) ⟨k, hk⟩
    rw [Polynomial.ordinaryHermiteJet_apply] at h1
    rw [hev, h1, ← hidx _ (e t).2]
    rfl
  -- a distance `c` in `S` from the left end point
  obtain ⟨c, hcS, hc, hc1, hca⟩ : ∃ c ∈ S, 0 < c ∧ c ≤ 1 ∧ D.a P₀.idx + c + c ≤ P₀.val := by
    have h1 := half_pos (sub_pos.2 ha)
    refine ⟨min 1 ((P₀.val - D.a P₀.idx) / 2), ?_, lt_min one_pos h1, min_le_left _ _, ?_⟩
    · rcases min_choice 1 ((P₀.val - D.a P₀.idx) / 2) with h | h <;> rw [h]
      exacts [S.one_mem, S.div_mem (S.sub_mem hP₀ (SubfieldClass.ratCast_mem S _)) (ofNat_mem S 2)]
    · linarith [min_le_right 1 ((P₀.val - D.a P₀.idx) / 2)]
  have hca' (t : Fin Y.card) : D.a P₀.idx + c < (e t).1.val := by
    linarith [(abs_lt.1 (hnear _ (e t).2 c hcS hc)).1]
  -- its derivatives at one of the points of `Y`
  let t₀ : Fin Y.card := ⟨0, hY.card_pos⟩
  refine ⟨_, ((Polynomial.derivative^[m] Q).eval (w t₀)).2, fun δ hδS hδ => ?_⟩
  set M : ℝ* := C * c⁻¹ ^ N with hM
  have hM0 : 0 ≤ M := by positivity
  have hMS : M ∈ S := S.mul_mem (natCast_mem S C) (S.pow_mem (S.inv_mem hcS) N)
  have hM1 : 0 < M + 1 := by linarith
  have h2 := hC c hc hc1 P₀.val P₀.mem (by linarith) (fun t => (e t).1.val)
    (fun s t hst => hw (Subtype.ext hst)) (fun t => hidx _ (e t).2 ▸ (e t).1.mem) hca'
    (Q.map K.subtype) (Polynomial.degree_map_le.trans_lt
      (by simpa using Polynomial.mem_degreeLT.1 hQd)) hfit
    (δ / (M + 1)) (fun t => (hnear _ (e t).2 _
      (S.div_mem hδS (S.add_mem hMS S.one_mem)) (div_pos hδ hM1)).le) t₀ m hi
  rw [hev] at h2
  calc _ ≤ M * (δ / (M + 1)) := h2
    _ < (M + 1) * (δ / (M + 1)) := mul_lt_mul_of_pos_right (lt_add_one _) (div_pos hδ hM1)
    _ = δ := mul_div_cancel₀ _ hM1.ne'

/-! ### The left end point -/

/-- A rational power of a hyperreal number `z ≥ 0` is algebraic over `z`. -/
theorem star_rpow_mem_aclField {W : Set ℝ*} {z : ℝ*} (hz : 0 ≤ z) (hzW : z ∈ aclField W) (q : ℚ) :
    star (fun s => s ^ (q : ℝ)) z ∈ aclField W := by
  have h1 : star (fun s => s ^ (q : ℝ)) z ^ q.den = z ^ q.num := by
    obtain ⟨u, rfl⟩ := Hyperreal.ofSeq_surjective z
    have hu : ∀ᶠ n in hyperfilter ℕ, 0 ≤ u n := Hyperreal.ofSeq_le_ofSeq.1 hz
    refine Germ.coe_eq.2 (hu.mono fun n hn => ?_)
    change (u n ^ (q : ℝ)) ^ q.den = u n ^ q.num
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn, ← Real.rpow_intCast]
    congr 1
    exact_mod_cast Rat.mul_den_eq_num q
  have h2 : star (fun s => s ^ (q : ℝ)) z ^ q.den ∈ aclField W := h1 ▸ zpow_mem hzW _
  exact mem_acl_iff.2 (.of_pow q.den_pos (mem_acl_iff.1 h2))

/-- A combination of the functions of a chain has at a point `z > a` a value that is algebraic over
`z` and the values of the functions of the chain. -/
theorem Comb.star_mem_aclField {a b : ℚ} {G : ℝ → ℝ} {F : ℕ → ℝ → ℝ} {k : ℕ}
    (hG : Comb a b F k G) {W : Set ℝ*} {z : ℝ*} (hz : z ∈ Ioc (a : ℝ*) b) (hzW : z ∈ aclField W)
    (hF : ∀ i ≤ k, star (F i) z ∈ aclField W) : star G z ∈ aclField W := by
  have h0 : 0 ≤ z - a := sub_nonneg.2 hz.1.le
  have h1 : z - a ∈ aclField W := sub_mem hzW (SubfieldClass.ratCast_mem _ a)
  obtain ⟨u, rfl⟩ := Hyperreal.ofSeq_surjective z
  rw [ratCast_eq_ofSeq, ratCast_eq_ofSeq, mem_Ioc, Hyperreal.ofSeq_lt_ofSeq,
    Hyperreal.ofSeq_le_ofSeq] at hz
  rw [ratCast_eq_ofSeq] at h0 h1
  induction hG with
  | base q i hi => exact mul_mem (star_rpow_mem_aclField h0 h1 q) (hF i hi)
  | add _ _ h₁ h₂ => exact add_mem h₁ h₂
  | smul r _ h =>
    have h2 : (r : ℝ*) ∈ aclField W := SubfieldClass.ratCast_mem _ r
    rw [ratCast_eq_ofSeq] at h2
    exact mul_mem h2 h
  | congr _ h h' =>
    convert h' using 1
    exact Germ.coe_eq.2 ((hz.1.and hz.2).mono fun n hn => (h _ hn).symm)

/-- The values of the chain of powers are algebraic over the argument. -/
theorem star_chainPow_mem_aclField (ν : ℕ → ℚ) (m k : ℕ) {W : Set ℝ*} {z : ℝ*} (hz : 0 ≤ z)
    (hzW : z ∈ aclField W) : star (chainPow ν m k) z ∈ aclField W := by
  by_cases h : m < k
  · have h1 : star (chainPow ν m k) z = 0 := by
      obtain ⟨u, rfl⟩ := Hyperreal.ofSeq_surjective z
      exact Germ.coe_eq.2 (.of_forall fun n => chainPow_of_lt h _)
    rw [h1]
    exact zero_mem _
  · have h1 : star (chainPow ν m k) z =
        ((∏ i ∈ Finset.Ico k m, (expo ν m - expo ν i)⁻¹ : ℚ) : ℝ*) *
          star (fun s => s ^ ((expo ν m - expo ν k : ℚ) : ℝ)) z := by
      obtain ⟨u, rfl⟩ := Hyperreal.ofSeq_surjective z
      rw [ratCast_eq_ofSeq]
      exact Germ.coe_eq.2 (.of_forall fun n => ite_eq_right h)
    rw [h1]
    exact mul_mem (SubfieldClass.ratCast_mem _ _) (star_rpow_mem_aclField hz hzW _)

open Matrix in
/-- **Interpolation by powers for hyperreal points.** Let the functions `g i` be a chain of
continuous functions on `[a, b]`, and let `w t` be `T` different hyperreal points of this interval.
If a field `K` contains the values that occur in the linear equations for the interpolation, then it
contains the coefficients `u i`, and if the points are close to `a`, then these are close to the
numbers `g i a`. -/
theorem exists_interpolation_star {a b : ℚ} {ν : ℕ → ℚ} {g : ℕ → ℝ → ℝ} (hg : IsChain a b ν g)
    (hν : ∀ i, 0 < ν i) (hc : ∀ i, ContinuousOn (g i) (Icc (a : ℝ) b)) (T h : ℕ) :
    ∃ n C : ℕ, 0 < n ∧ ∀ w : Fin T → ℝ*, Function.Injective w → (∀ t, w t ∈ Icc (a : ℝ*) b) →
      ∀ K : Subfield ℝ*, (∀ t m k, star (chainPow ν m k) (w t - a) ∈ K) →
      (∀ t, ∀ k < h, star (g k) (w t) ∈ K) →
      ∃ u : Fin (T * h) → ℝ*, (∀ i, u i ∈ K) ∧ ∀ ρ > 0, ρ ≤ 1 → ρ ≤ (b : ℝ*) - a →
        (∀ t, w t ≤ a + ρ) → ∀ i : Fin (T * h), |star (g i) a - u i| ^ n ≤ C * ρ := by
  obtain ⟨n, C, hn, hC⟩ := hg.exists_interpolation_bound hν hc T h
  refine ⟨n, C, hn, fun w hw hwI K hwK hgK => ?_⟩
  choose v hv using fun t => Hyperreal.ofSeq_surjective (w t)
  obtain rfl : (fun t => Hyperreal.ofSeq (v t)) = w := funext hv
  let E : (ℕ → ℝ) →+* ℝ* := ⟨⟨⟨Hyperreal.ofSeq, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩
  have hsub (t) : Hyperreal.ofSeq (v t) - a = Hyperreal.ofSeq fun n => v t n - a := by
    rw [ratCast_eq_ofSeq]; rfl
  have hinj : ∀ᶠ n in hyperfilter ℕ, ∀ t s, v t n = v s n → t = s :=
    eventually_all.2 fun t => eventually_all.2 fun s => Ultrafilter.eventually_imp.2 fun h1 =>
      .of_forall fun _ => hw (Germ.coe_eq.2 h1)
  have hvI : ∀ᶠ n in hyperfilter ℕ, ∀ t, v t n ∈ Icc (a : ℝ) b := by
    refine eventually_all.2 fun t => ?_
    have := hwI t
    rw [ratCast_eq_ofSeq, ratCast_eq_ofSeq, mem_Icc, Hyperreal.ofSeq_le_ofSeq,
      Hyperreal.ofSeq_le_ofSeq] at this
    exact this.1.and this.2
  -- the matrix of the linear equations
  let ε : Fin T × Fin h ≃ Fin (T * h) := finProdFinEquiv
  let M' : Matrix (Fin T × Fin h) (Fin T × Fin h) (ℕ → ℝ) :=
    Matrix.of fun s s' n => chainPow ν (ε s') s.2 (v s.1 n - a)
  let M : Matrix (Fin T × Fin h) (Fin T × Fin h) K :=
    Matrix.of fun s s' => ⟨_, hwK s.1 (ε s') s.2⟩
  have hM (s s') : ((M s s' : K) : ℝ*) = E (M' s s') := by
    change star (chainPow ν (ε s') s.2) (Hyperreal.ofSeq (v s.1) - a) = _
    rw [hsub]; rfl
  have hdet : M.det ≠ 0 := by
    intro h0
    have h1 : E M'.det = 0 := by
      have h2 : E.mapMatrix M' = K.subtype.mapMatrix M := Matrix.ext fun s s' => (hM s s').symm
      rw [RingHom.map_det, h2, ← RingHom.map_det, h0, map_zero]
    have h2 : ∀ᶠ n in hyperfilter ℕ, M'.det n = 0 := Germ.coe_eq.1 h1
    obtain ⟨n, h2, h3, h4⟩ := (h2.and (hinj.and hvI)).exists
    have h5 : ((Pi.evalRingHom (fun _ : ℕ => ℝ) n).mapMatrix M').det = 0 := by
      rw [← RingHom.map_det]; exact h2
    obtain ⟨x, hx, hx0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h5
    refine hx (funext fun s => ?_)
    have h6 := eq_zero_of_interpolation (w := fun t => v t n - a) (u := x ∘ ε.symm) hν
      (fun t s hts => h3 t s (sub_left_injective hts)) (fun t => sub_nonneg.2 (h4 t).1)
      fun t k hk => by
        have h7 := congrFun hx0 (t, ⟨k, hk⟩)
        rw [Pi.zero_apply, Matrix.mulVec, dotProduct] at h7
        rw [powSum, ← ε.sum_comp, ← h7]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [Function.comp_apply, Equiv.symm_apply_apply]
        exact mul_comm _ _
    simpa using congrFun h6 (ε s)
  -- the solution in the field `K`
  let r : Fin T × Fin h → K := fun s => ⟨_, hgK s.1 s.2 s.2.2⟩
  let u : Fin T × Fin h → K := M⁻¹ *ᵥ r
  have hu : M *ᵥ u = r := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet),
      Matrix.one_mulVec]
  refine ⟨fun i => u (ε.symm i), fun i => (u (ε.symm i)).2, fun ρ hρ hρ1 hρb hwρ i => ?_⟩
  choose U hU using fun s => Hyperreal.ofSeq_surjective ((u s : K) : ℝ*)
  obtain ⟨ρ, rfl⟩ := Hyperreal.ofSeq_surjective ρ
  have h1 : ∀ᶠ n in hyperfilter ℕ, ∀ s : Fin T × Fin h,
      ∑ s', M' s s' n * U s' n = g s.2 (v s.1 n) := by
    refine eventually_all.2 fun s => Germ.coe_eq.1 ?_
    have h2 := congrArg (Subtype.val) (congrFun hu s)
    rw [Matrix.mulVec, dotProduct] at h2
    have h3 : E (∑ s', M' s s' * U s') = star (g s.2) (Hyperreal.ofSeq (v s.1)) := by
      rw [map_sum]
      refine (Eq.trans ?_ h2)
      push_cast
      refine Finset.sum_congr rfl fun s' _ => ?_
      rw [map_mul, ← hM, ← hU]; rfl
    have h4 : ∑ s', M' s s' * U s' = fun n => ∑ s', M' s s' n * U s' n := funext fun n => by simp
    rw [h4] at h3
    exact h3
  have h2 : ∀ᶠ n in hyperfilter ℕ, 0 < ρ n := Hyperreal.ofSeq_lt_ofSeq.1 hρ
  have h3 : ∀ᶠ n in hyperfilter ℕ, ρ n ≤ 1 := Hyperreal.ofSeq_le_ofSeq.1 hρ1
  have h4 : ∀ᶠ n in hyperfilter ℕ, ρ n ≤ (b : ℝ) - a := by
    rw [ratCast_eq_ofSeq, ratCast_eq_ofSeq] at hρb
    exact Hyperreal.ofSeq_le_ofSeq.1 hρb
  have h5 : ∀ᶠ n in hyperfilter ℕ, ∀ t, v t n ≤ a + ρ n := eventually_all.2 fun t => by
    have := hwρ t
    rw [ratCast_eq_ofSeq] at this
    exact Hyperreal.ofSeq_le_ofSeq.1 this
  have h6 : |star (g i) a - (u (ε.symm i) : ℝ*)| =
      Hyperreal.ofSeq fun n => |g i a - U (ε.symm i) n| := by
    rw [← hU, ratCast_eq_ofSeq]
    exact Germ.abs_def _
  rw [h6]
  refine Hyperreal.ofSeq_le_ofSeq.2 (?_ : ∀ᶠ m in hyperfilter ℕ, _ ≤ (C : ℝ) * ρ m)
  filter_upwards [h1, h2, h3, h4, h5, hinj, hvI] with m h1 h2 h3 h4 h5 h6 h7
  have h8 := hC (ρ m) h2 h3 h4 (fun t => v t m) (fun t s => h6 t s)
    (fun t => ⟨(h7 t).1, h5 t⟩) (fun i => U (ε.symm i) m) (fun t k hk => ?_) i
  · exact h8
  · rw [← h1 (t, ⟨k, hk⟩), powSum, ← ε.sum_comp]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Equiv.symm_apply_apply]
    exact mul_comm _ _

/-- The statement of `exists_near_crd_of_lt` for a point `P₀` at the left end point of its interval.
One of the points of `Y` may be `P₀` itself. -/
theorem exists_near_crd_of_eq {S : Subfield ℝ*} {Y : Finset D.Pt} (hY : Y.Nonempty) {P₀ : D.Pt}
    (ha : P₀.val = D.a P₀.idx) (hidx : ∀ P ∈ Y, P.idx = P₀.idx)
    (hnear : ∀ P ∈ Y, Near S P.val P₀.val) {h i : ℕ} (hi : i ≤ Y.card * h) :
    ∃ u ∈ acl ℝ* (D.E h Y), Near S u (P₀.crd i) := by
  obtain _ | m := i
  · obtain ⟨P, hP⟩ := hY
    exact ⟨P.val, (acl ℝ*).le_closure _ ⟨P, hP, 0, Nat.zero_le _, rfl⟩, hnear P hP⟩
  have hab : D.a P₀.idx < D.b P₀.idx := D.a_lt_b _
  obtain ⟨ν, g, hν, h0, hga, hgc, hg⟩ := D.hasLeftExpansion P₀.idx
  have hg : IsChain (D.a P₀.idx) (D.b P₀.idx) ν g := hg
  have hf : IsChain (D.a P₀.idx) (D.b P₀.idx) (fun _ => 1) (D.f P₀.idx) := fun i x hx => by
    simpa using D.hasDerivWithinAt P₀.idx i x hx
  have hcomb := comb_of_isChain (by exact_mod_cast hab) hf hg fun x hx =>
    (h0 x (Ioc_subset_Icc_self hx)).symm
  obtain ⟨n, C, hn, hC⟩ := exists_interpolation_star hg hν hgc Y.card h
  -- the coordinates of the points of `Y` lie in the field `K`
  let K := aclField (D.E h Y)
  let e := Y.equivFin.symm
  have hK (t : Fin Y.card) (k : ℕ) (hk : k ≤ h) : (e t).1.crd k ∈ K :=
    (acl ℝ*).le_closure _ ⟨e t, (e t).2, k, hk, rfl⟩
  have hKF (t : Fin Y.card) (k : ℕ) (hk : k < h) : D.F P₀.idx k (e t).1.val ∈ K := by
    have := hK t (k + 1) hk
    rwa [JetData.Pt.crd, crd_succ, hidx _ (e t).2] at this
  have hw : Function.Injective fun t => (e t).1.val := fun s t hst => e.injective (Subtype.ext
    (JetData.Pt.ext ((hidx _ (e s).2).trans (hidx _ (e t).2).symm) hst))
  have hwI (t) : (e t).1.val ∈ Icc (D.a P₀.idx : ℝ*) (D.b P₀.idx) := hidx _ (e t).2 ▸ (e t).1.mem
  have hstar (f : ℝ → ℝ) (r : ℚ) : star f (r : ℝ*) = (f r : ℝ) := by rw [ratCast_eq_ofSeq]; rfl
  obtain ⟨u, huK, hu⟩ := hC _ hw hwI K (fun t m k => star_chainPow_mem_aclField ν m k
    (sub_nonneg.2 (hwI t).1) (sub_mem (hK t 0 (Nat.zero_le _)) (SubfieldClass.ratCast_mem _ _)))
    fun t k hk => by
      rcases (hwI t).1.eq_or_lt with h1 | h1
      · have h2 := hKF t k hk
        rwa [← h1, JetData.F, hstar, ← hga k, ← hstar, h1] at h2
      · exact (hcomb k).star_mem_aclField ⟨h1, (hwI t).2⟩ (hK t 0 (Nat.zero_le _))
          fun i hi => hKF t i (hi.trans_lt hk)
  refine ⟨u ⟨m, hi⟩, huK _, fun δ hδS hδ => ?_⟩
  -- a distance `ρ` in `S`
  have hC1 : (0 : ℝ*) < C + 1 := by positivity
  have hab' : (0 : ℝ*) < (D.b P₀.idx : ℝ*) - D.a P₀.idx := sub_pos.2 (by exact_mod_cast hab)
  obtain ⟨ρ, hρS, hρ, hρ1, hρb, hρδ⟩ : ∃ ρ ∈ S, 0 < ρ ∧ ρ ≤ 1 ∧ ρ ≤ (D.b P₀.idx : ℝ*) - D.a P₀.idx ∧
      ρ ≤ δ ^ n / (C + 1) := by
    have hmin {x y : ℝ*} (hx : x ∈ S) (hy : y ∈ S) : min x y ∈ S := by
      rcases min_choice x y with h | h <;> rwa [h]
    refine ⟨min (min 1 ((D.b P₀.idx : ℝ*) - D.a P₀.idx)) (δ ^ n / (C + 1)), hmin (hmin S.one_mem
      (S.sub_mem (SubfieldClass.ratCast_mem S _) (SubfieldClass.ratCast_mem S _)))
      (S.div_mem (S.pow_mem hδS n) (S.add_mem (natCast_mem S C) S.one_mem)),
      lt_min (lt_min one_pos hab') (by positivity), (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩
  have h2 := hu ρ hρ hρ1 hρb (fun t => by
    linarith [(abs_lt.1 (hnear _ (e t).2 ρ hρS hρ)).2, ha.le]) ⟨m, hi⟩
  have h3 : P₀.crd (m + 1) = star (g m) (D.a P₀.idx) := by
    rw [JetData.Pt.crd, crd_succ, ha, JetData.F, hstar, hstar, hga]
  rw [abs_sub_comm, h3]
  refine lt_of_pow_lt_pow_left₀ n hδ.le (h2.trans_lt ?_)
  calc (C : ℝ*) * ρ ≤ C * (δ ^ n / (C + 1)) := mul_le_mul_of_nonneg_left hρδ (Nat.cast_nonneg C)
    _ < (C + 1) * (δ ^ n / (C + 1)) := mul_lt_mul_of_pos_right (lt_add_one _) (by positivity)
    _ = δ ^ n := mul_div_cancel₀ _ hC1.ne'

/-- **Several points with the same limit.** If the points of the nonempty set `Y` belong to the same
function as the point `P₀` and are infinitely close to it with respect to a subfield that contains
the number of `P₀`, then the coordinates of `P₀` with numbers at most `#Y * h` are infinitely close
to numbers that are algebraic over the coordinates of `Y` with numbers at most `h`. -/
theorem exists_near_crd {S : Subfield ℝ*} {Y : Finset D.Pt} (hY : Y.Nonempty) {P₀ : D.Pt}
    (hP₀ : P₀.val ∈ S) (hidx : ∀ P ∈ Y, P.idx = P₀.idx) (hnear : ∀ P ∈ Y, Near S P.val P₀.val)
    {h i : ℕ} (hi : i ≤ Y.card * h) : ∃ u ∈ acl ℝ* (D.E h Y), Near S u (P₀.crd i) := by
  rcases P₀.mem.1.eq_or_lt with ha | ha
  exacts [exists_near_crd_of_eq D hY ha.symm hidx hnear hi,
    exists_near_crd_of_lt D hY hP₀ ha hidx hnear hi]

end GenericJets
