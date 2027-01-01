module

public import Formalized.P0160.FamilyIntegral

/-!
# Symmetry for a family of points of a curve

Let `Y` be a family of points of a plane curve over the field `k` of the position `0`, with finitely
many types `r < s`, and let `near x y = log⁺ (1 / δ)`, where `δ` is the distance of the points `x`
and `y`. Suppose that the number

`∑ r, ∑ r', ∫ near (p, r) (q, r')`,

where the integral is over the places that are trivial on `k`, is the same for all pairs of
different positions `p` and `q`, on both sides of `0`. Then for finitely many polynomials `f i` over
`k` the number

`∑ r, ∫ log (max i, |f i (pt (p, r))|)`

is the same for all positions `p ≠ 0` (`P0160.System.CurveFamily.sum_integral_ptLogMax_eq`).

The proof compares the determinants of large matrices at all places. The rows and the columns belong
to points in different positions, and the types of the points repeat periodically. At the places
that are trivial on `k` the pairs of points that are close to each other contribute
`n m I - n² I / 2 - m² I / 2` up to terms of order `n + m`, where `n` and `m` are the numbers of
points of one type in the rows and in the columns. Since `m - n` is small, this is small.
-/

@[expose] public section

open MvPolynomial P0102 MeasureTheory Function

universe w

namespace P0160.System.CurveFamily

variable {e : ℝ} {S : System.{w} e} {a b : ℚ} {s : ℕ} [NeZero s] (Y : CurveFamily S a b (Fin s))
  (R : S.H.Repr) {ι : Type} [Fintype ι] (f : ι → MvPolynomial (Fin 2) (S.sector a b {0}))
  [Countable S.L]

/-- The integral over the pairs of a point of a row and a point of a column. -/
theorem sum_integral_nearTrivial_le (h0 : a < 0 ∧ 0 < b) {I : ℝ} {p₀ q₀ : ℚ}
    (hside : p₀ < 0 ∧ 0 < q₀ ∨ q₀ < 0 ∧ 0 < p₀)
    (hI : ∑ r, ∑ r', ∫ w, Y.nearTrivial R (p₀, r) (q₀, r') w ∂R.ν = I) {n : ℕ}
    {p : Fin (n * s) → ℚ} (hp : ∀ j, SameSide a b (p j) p₀) {A : Type*} [Fintype A] {M : ℕ}
    (E : A ≃ Fin M) {q : A → ℚ} (hq : ∀ t, SameSide a b (q t) q₀) :
    ∑ j, ∑ t, ∫ w, Y.nearTrivial R (p j, Fin.ofNat s j) (q t, Fin.ofNat s (E t)) w ∂R.ν ≤
      n * (((M / s : ℕ) + 1) * I) := by
  let X (r r' : Fin s) : ℝ := ∫ w, Y.nearTrivial R (p₀, r) (q₀, r') w ∂R.ν
  have hX (r r') : 0 ≤ X r r' := integral_nonneg fun w => Y.nearTrivial_nonneg R _ _ w
  have h1 (j t) : ∫ w, Y.nearTrivial R (p j, Fin.ofNat s j) (q t, Fin.ofNat s (E t)) w ∂R.ν =
      X (Fin.ofNat s j) (Fin.ofNat s (E t)) := by
    refine Y.integral_nearTrivial_eq R h0 ⟨hp j, hq t, ?_, ?_, ?_⟩ _ _
    · rcases hp j with h2 | h2 <;> rcases hq t with h3 | h3 <;> rcases hside with h | h <;>
        refine ne_of_apply_ne id fun h4 => ?_ <;> simp only [id] at h4 <;>
        linarith [h2.1, h2.2.1, h2.2.2.1, h2.2.2.2, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2]
    · rcases hside with h | h
      exacts [(h.1.trans h.2).ne, (h.1.trans h.2).ne']
    · rcases hp j with h2 | h2 <;> rcases hq t with h3 | h3 <;> rcases hside with h | h <;>
        constructor <;> intro <;>
        linarith [h2.1, h2.2.1, h2.2.2.1, h2.2.2.2, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2]
  simp only [h1]
  have h2 (t : A) : ∑ j : Fin (n * s), X (Fin.ofNat s j) (Fin.ofNat s (E t)) =
      n * ∑ r, X r (Fin.ofNat s (E t)) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => X (Fin.ofNat s k) (Fin.ofNat s (E t))) (n * s),
      mul_comm n s, sum_range_types fun r => X r (Fin.ofNat s (E t))]
  rw [Finset.sum_comm]
  simp only [h2, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
  have h3 := sum_types_le (g := fun r' => ∑ r, X r r')
    (fun r' => Finset.sum_nonneg fun r _ => hX r r') M
  rw [Finset.sum_comm (f := fun r' r => X r r'), hI] at h3
  refine le_trans (le_of_eq ?_) h3
  exact E.sum_comp fun k => ∑ r, X r (Fin.ofNat s k)

/-- The integral of the upper bound. Here `M` is the number of the columns. -/
theorem integral_bound_le (h0 : a < 0 ∧ 0 < b) {I : ℝ} {p₀ q₀ : ℚ}
    (hp₀ : (a < p₀ ∧ p₀ < b) ∧ p₀ ≠ 0) (hq₀ : (a < q₀ ∧ q₀ < b) ∧ q₀ ≠ 0)
    (hside : p₀ < 0 ∧ 0 < q₀ ∨ q₀ < 0 ∧ 0 < p₀)
    (hI : ∑ r, ∑ r', ∫ w, Y.nearTrivial R (p₀, r) (q₀, r') w ∂R.ν = I)
    (hIp : ∑ r, ∑ r', ∫ w, Y.nearTrivial R (p₀, r) (p₀ / 2, r') w ∂R.ν = I)
    (hIq : ∑ r, ∑ r', ∫ w, Y.nearTrivial R (q₀, r) (q₀ / 2, r') w ∂R.ν = I)
    (𝔎 : Kernel S.L Y.equation) {N B n : ℕ} {p : Fin (n * s) → ℚ}
    (hp : ∀ j, SameSide a b (p j) p₀) (hpE : ∀ j j' : Fin (n * s), j' < j → |p j| < |p j'|)
    {κ : Type} [Fintype κ] [DecidableEq κ] {M : ℕ} (E : Fin (n * s) ⊕ κ ≃ Fin M)
    (hM : M = Fintype.card (Fin (n * s) ⊕ κ)) {q : Fin (n * s) ⊕ κ → ℚ}
    (hq : ∀ t, SameSide a b (q t) q₀) (hqE : ∀ t t', E t' < E t → |q t| < |q t'|)
    (hpq : ∀ j t, p j ≠ q t) {g : R.Ω → ℝ} (hg : Integrable g R.ν) {ε : ℝ}
    (hgε : ∀ x y : ℚ × Fin s, Good a b x → Good a b y → x.1 ≠ y.1 →
      ∫ w, Y.excess R g x y w ∂R.ν ≤ ε) :
    Integrable (bound Y R f 𝔎 N B (fun j : Fin (n * s) => (p j, Fin.ofNat s j))
      (fun t => (q t, Fin.ofNat s (E t))) g) R.ν ∧
    ∫ w, bound Y R f 𝔎 N B (fun j : Fin (n * s) => (p j, Fin.ofNat s j))
      (fun t => (q t, Fin.ofNat s (E t))) g w ∂R.ν ≤
      N * ((M / s : ℕ) * ∑ r, ∫ w, ptLogMax R f (Y.pt (q₀, r)) w ∂R.ν +
        ∑ r, |∫ w, ptLogMax R f (Y.pt (q₀, r)) w ∂R.ν| -
          n * ∑ r, ∫ w, ptLogMax R f (Y.pt (p₀, r)) w ∂R.ν) +
      (((M / s : ℕ) + 1) * ∑ r, ∫ w, ptCost R 𝔎 f B (Y.pt (q₀, r)) w ∂R.ν +
        n * ∑ r, ∫ w, ptCost R 𝔎 f B (Y.pt (p₀, r)) w ∂R.ν +
          Real.logb 2 M.factorial * ∫ w, two R w ∂R.ν) +
      (n * s * ∫ w, g w ∂R.ν + n * s * (M * ε)) +
      (n * (((M / s : ℕ) + 1) * I) -
        (n * (n - 1) * I + (M / s : ℕ) * ((M / s : ℕ) - 1) * I) / 2) := by
  have hs : 0 < s := NeZero.pos s
  have hgp (j : Fin (n * s)) : Good a b (p j, Fin.ofNat s j) := ((hp j).good h0).1
  have hgq (t) : Good a b (q t, Fin.ofNat s (E t)) := ((hq t).good h0).1
  have hlog {z x : ℚ} (hx : SameSide a b x z) (r : Fin s) :
      HasInt R.ν (ptLogMax R f (Y.pt (x, r))) (∫ w, ptLogMax R f (Y.pt (z, r)) w ∂R.ν) :=
    ⟨integrable_ptLogMax R f _, Y.integral_ptLogMax_eq R f h0 hx r⟩
  have hcost {z x : ℚ} (hx : SameSide a b x z) (r : Fin s) :
      HasInt R.ν (ptCost R 𝔎 f B (Y.pt (x, r))) (∫ w, ptCost R 𝔎 f B (Y.pt (z, r)) w ∂R.ν) :=
    ⟨Y.integrable_ptCost R f 𝔎 B _, Y.integral_ptCost_eq R f 𝔎 B h0 hx r⟩
  have i1 := ((HasInt.finsetSum fun t => hlog (hq t) (Fin.ofNat s (E t))).sub
    (HasInt.finsetSum fun j => hlog (hp j) (Fin.ofNat s j))).const_mul N
  have i2 := ((HasInt.finsetSum fun t => hcost (hq t) (Fin.ofNat s (E t))).add
    (HasInt.finsetSum fun j => hcost (hp j) (Fin.ofNat s j))).add
      (HasInt.const_mul (f := two R) ⟨integrable_two R, rfl⟩
        (Real.logb 2 (Fintype.card (Fin (n * s) ⊕ κ)).factorial))
  have i3 := (HasInt.const_mul (f := g) (ν := R.ν) ⟨hg, rfl⟩ (Fintype.card (Fin (n * s)))).add
    (HasInt.finsetSum fun j => HasInt.finsetSum fun t =>
      (⟨Y.integrable_excess R hg (p j, Fin.ofNat s j) (q t, Fin.ofNat s (E t)), rfl⟩ :
        HasInt R.ν (Y.excess R g (p j, Fin.ofNat s j) (q t, Fin.ofNat s (E t))) _))
  have k1 : HasInt R.ν (Y.pairSum R fun j => (p j, Fin.ofNat s j))
      (∫ w, Y.pairSum R (fun j => (p j, Fin.ofNat s j)) w ∂R.ν) :=
    ⟨(Y.hasInt_pairSum R fun j => (p j, Fin.ofNat s j)).1, rfl⟩
  have k2 : HasInt R.ν (Y.pairSum R fun t => (q t, Fin.ofNat s (E t)))
      (∫ w, Y.pairSum R (fun t => (q t, Fin.ofNat s (E t))) w ∂R.ν) :=
    ⟨(Y.hasInt_pairSum R fun t => (q t, Fin.ofNat s (E t))).1, rfl⟩
  have i4 := (HasInt.finsetSum fun j => HasInt.finsetSum fun t =>
    (⟨Y.integrable_nearTrivial R (p j, Fin.ofNat s j) (q t, Fin.ofNat s (E t)), rfl⟩ :
      HasInt R.ν (Y.nearTrivial R (p j, Fin.ofNat s j) (q t, Fin.ofNat s (E t))) _)).sub
    ((k1.add k2).div_const 2)
  have h2 := ((i1.add i2).add i3).add i4
  refine ⟨h2.1, h2.2.trans_le ?_⟩
  have j1 : ∑ t, ∫ w, ptLogMax R f (Y.pt (q₀, Fin.ofNat s (E t))) w ∂R.ν ≤
      (M / s : ℕ) * ∑ r, ∫ w, ptLogMax R f (Y.pt (q₀, r)) w ∂R.ν +
        ∑ r, |∫ w, ptLogMax R f (Y.pt (q₀, r)) w ∂R.ν| := by
    rw [E.sum_comp fun k => ∫ w, ptLogMax R f (Y.pt (q₀, Fin.ofNat s k)) w ∂R.ν]
    exact sum_types_le_abs (fun r => ∫ w, ptLogMax R f (Y.pt (q₀, r)) w ∂R.ν) M
  have j2 : ∑ j : Fin (n * s), ∫ w, ptLogMax R f (Y.pt (p₀, Fin.ofNat s j)) w ∂R.ν =
      n * ∑ r, ∫ w, ptLogMax R f (Y.pt (p₀, r)) w ∂R.ν := by
    rw [Fin.sum_univ_eq_sum_range (fun k => ∫ w, ptLogMax R f (Y.pt (p₀, Fin.ofNat s k)) w ∂R.ν)
      (n * s), mul_comm n s, sum_range_types fun r => ∫ w, ptLogMax R f (Y.pt (p₀, r)) w ∂R.ν]
  have j3 : ∑ t, ∫ w, ptCost R 𝔎 f B (Y.pt (q₀, Fin.ofNat s (E t))) w ∂R.ν ≤
      ((M / s : ℕ) + 1) * ∑ r, ∫ w, ptCost R 𝔎 f B (Y.pt (q₀, r)) w ∂R.ν := by
    rw [E.sum_comp fun k => ∫ w, ptCost R 𝔎 f B (Y.pt (q₀, Fin.ofNat s k)) w ∂R.ν]
    exact sum_types_le (g := fun r => ∫ w, ptCost R 𝔎 f B (Y.pt (q₀, r)) w ∂R.ν)
      (fun _ => integral_nonneg fun w => ptCost_nonneg R 𝔎 f B _ w) M
  have j4 : ∑ j : Fin (n * s), ∫ w, ptCost R 𝔎 f B (Y.pt (p₀, Fin.ofNat s j)) w ∂R.ν =
      n * ∑ r, ∫ w, ptCost R 𝔎 f B (Y.pt (p₀, r)) w ∂R.ν := by
    rw [Fin.sum_univ_eq_sum_range
      (fun k => ∫ w, ptCost R 𝔎 f B (Y.pt (p₀, Fin.ofNat s k)) w ∂R.ν) (n * s), mul_comm n s,
      sum_range_types fun r => ∫ w, ptCost R 𝔎 f B (Y.pt (p₀, r)) w ∂R.ν]
  have j6 : ∑ j, ∑ t, ∫ w, Y.excess R g (p j, Fin.ofNat s j) (q t, Fin.ofNat s (E t)) w ∂R.ν ≤
      n * s * (M * ε) := by
    calc _ ≤ ∑ _ : Fin (n * s), ∑ _ : Fin (n * s) ⊕ κ, ε :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun t _ =>
            hgε _ _ (hgp j) (hgq t) (hpq j t)
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin, hM]
          push_cast
          ring
  have j7 := Y.sum_integral_nearTrivial_le R h0 hside hI hp E hq
  have j8 := le_integral_pairSum R h0 hp₀ hIp (Equiv.refl (Fin (n * s))) hp hpE
  have j9 := le_integral_pairSum R h0 hq₀ hIq E hq hqE
  rw [Nat.mul_div_cancel n hs] at j8
  simp only [Equiv.refl_apply] at j8
  rw [j2, j4, Fintype.card_fin, ← hM]
  push_cast
  have j10 := mul_le_mul_of_nonneg_left
    (sub_le_sub_right j1 (n * ∑ r, ∫ w, ptLogMax R f (Y.pt (p₀, r)) w ∂R.ν))
    (Nat.cast_nonneg (α := ℝ) N)
  refine add_le_add (add_le_add (add_le_add j10 ?_) ?_) ?_
  · linarith
  · linarith
  · linarith

omit [NeZero s] in
/-- The estimate of the preceding theorem in the form that is needed for the limit. -/
theorem bound_le_of_le {Hc Hr Cc Cr CF h G I ε : ℝ} {N n m M : ℕ} (hs : 0 < s) (hN : 1 ≤ N)
    (hNn : N ≤ n) (hnm : n ≤ m) (hMm : M ≤ 2 * s * m) (hM1 : 1 ≤ M) (hCF : 0 ≤ CF) (hCc : 0 ≤ Cc)
    (hh : 0 ≤ h) (hε : 0 < ε)
    (H : 0 ≤ N * (m * Hc + CF - n * Hr) + ((m + 1) * Cc + n * Cr + Real.logb 2 M.factorial * h) +
      (n * s * G + n * s * (M * (ε / (2 * s ^ 2)))) +
      (n * ((m + 1) * I) - (n * (n - 1) * I + m * (m - 1) * I) / 2)) :
    0 ≤ N * (m * Hc - n * Hr) + (m * (2 * Cc + CF + 2 * s * Real.logb 2 (2 * s) * h) +
      n * (Cr + I) + m * Real.logb 2 m * (2 * s * h)) + (n * (s * G) + n * (m * ε)) +
      (n * m * I - (n * (n - 1) * I + m * (m - 1) * I) / 2) := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hN.trans (hNn.trans hnm)
  have hmpos : (0 : ℝ) < m := by linarith
  have hMm' : (M : ℝ) ≤ 2 * s * m := by exact_mod_cast hMm
  have hM1' : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have j5 : Real.logb 2 M.factorial * h ≤
      m * (2 * s * Real.logb 2 (2 * s) * h) + m * Real.logb 2 m * (2 * s * h) := by
    have h5 : Real.logb 2 M.factorial ≤ 2 * s * m * (Real.logb 2 (2 * s) + Real.logb 2 m) := by
      refine (logb_factorial_le M).trans ?_
      rw [← Real.logb_mul (by positivity) hmpos.ne']
      exact mul_le_mul hMm' (Real.logb_le_logb_of_le one_lt_two (by linarith) hMm')
        (Real.logb_nonneg one_lt_two hM1') (by positivity)
    calc Real.logb 2 M.factorial * h ≤
          2 * s * m * (Real.logb 2 (2 * s) + Real.logb 2 m) * h := mul_le_mul_of_nonneg_right h5 hh
      _ = _ := by ring
  have j6 : n * s * (M * (ε / (2 * s ^ 2))) ≤ n * (m * ε) := by
    calc n * s * (M * (ε / (2 * s ^ 2))) ≤ n * s * (2 * s * m * (ε / (2 * s ^ 2))) := by
          gcongr
      _ = n * (m * ε) := by field_simp
  have hNm : (N : ℝ) * CF ≤ m * CF :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hNn.trans hnm) hCF
  have j11 : (1 : ℝ) * Cc ≤ m * Cc := mul_le_mul_of_nonneg_right hm1' hCc
  linarith

/-- One half of the symmetry. -/
theorem sum_integral_ptLogMax_le (h0 : a < 0 ∧ 0 < b) {I : ℝ}
    (hI : ∀ p q : ℚ, (a < p ∧ p < b) ∧ p ≠ 0 → (a < q ∧ q < b) ∧ q ≠ 0 → p ≠ q →
      ∑ r, ∑ r', ∫ w, Y.nearTrivial R (p, r) (q, r') w ∂R.ν = I)
    {P : Fin 2 → S.L} (hP : aeval P Y.equation = 0) {i₀ : ι} (hi₀ : aeval P (f i₀) ≠ 0)
    {p₀ q₀ : ℚ} (hp₀ : (a < p₀ ∧ p₀ < b) ∧ p₀ ≠ 0) (hq₀ : (a < q₀ ∧ q₀ < b) ∧ q₀ ≠ 0)
    (hside : p₀ < 0 ∧ 0 < q₀ ∨ q₀ < 0 ∧ 0 < p₀) :
    ∑ r, ∫ w, ptLogMax R f (Y.pt (p₀, r)) w ∂R.ν ≤
      ∑ r, ∫ w, ptLogMax R f (Y.pt (q₀, r)) w ∂R.ν := by
  classical
  obtain ⟨𝔎⟩ := exists_kernel (L := S.L) Y.equation
  obtain ⟨B, hB⟩ := exists_matrix 𝔎 f h0
  have hs : 0 < s := NeZero.pos s
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hpq₀ : p₀ ≠ q₀ := by rintro rfl; rcases hside with h | h <;> linarith
  have hhalf {z : ℚ} (hz : (a < z ∧ z < b) ∧ z ≠ 0) :
      ∑ r, ∑ r', ∫ w, Y.nearTrivial R (z, r) (z / 2, r') w ∂R.ν = I := by
    have h1 := (sameSide_div hz 1).good h0
    rw [show ((1 : ℕ) : ℚ) + 1 = 2 by norm_num] at h1
    exact hI _ _ hz h1.1 fun h => hz.2 (by linarith)
  have hI0 : 0 ≤ I := by
    rw [← hhalf hp₀]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      integral_nonneg fun w => Y.nearTrivial_nonneg R _ _ w
  have hh : 0 ≤ ∫ w, two R w ∂R.ν := integral_nonneg fun w => two_nonneg R w
  have hCc : 0 ≤ ∑ r, ∫ w, ptCost R 𝔎 f B (Y.pt (q₀, r)) w ∂R.ν :=
    Finset.sum_nonneg fun _ _ => integral_nonneg fun w => ptCost_nonneg R 𝔎 f B _ w
  have hCF : 0 ≤ ∑ r, |∫ w, ptLogMax R f (Y.pt (q₀, r)) w ∂R.ν| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hlogs : 0 ≤ Real.logb 2 (2 * s) := Real.logb_nonneg one_lt_two (by linarith)
  refine le_of_forall_inequality
    (Cc := 2 * ∑ r, ∫ w, ptCost R 𝔎 f B (Y.pt (q₀, r)) w ∂R.ν +
      ∑ r, |∫ w, ptLogMax R f (Y.pt (q₀, r)) w ∂R.ν| +
        2 * s * Real.logb 2 (2 * s) * ∫ w, two R w ∂R.ν)
    (Cr := ∑ r, ∫ w, ptCost R 𝔎 f B (Y.pt (p₀, r)) w ∂R.ν + I) (h := 2 * s * ∫ w, two R w ∂R.ν)
    (I := I) (by positivity) (by positivity) hI0
    (Fintype.card (ι × ι) * ((B + 1) * (B + 1))) fun ε hε => ?_
  obtain ⟨g, hg0, hg, hgε⟩ := Y.exists_integral_excess_le R h0 (ε := ε / (2 * s ^ 2))
    (by positivity)
  refine ⟨s * ∫ w, g w ∂R.ν, mul_nonneg (by positivity) (integral_nonneg hg0),
    fun N n hN hNn => ?_⟩
  -- the positions of the rows
  let p (j : Fin (n * s)) : ℚ := p₀ / ((j : ℕ) + 1)
  have hp (j) : SameSide a b (p j) p₀ := sameSide_div hp₀ j
  have hpE (j j' : Fin (n * s)) (hjj' : j' < j) : |p j| < |p j'| := abs_div_lt hp₀.2 hjj'
  have hpi : Injective p := fun j j' hjj' => by
    rcases lt_trichotomy j j' with h1 | h1 | h1
    · exact absurd (hpE _ _ h1) (by rw [hjj']; exact lt_irrefl _)
    · exact h1
    · exact absurd (hpE _ _ h1) (by rw [hjj']; exact lt_irrefl _)
  have hgp (j) : Good a b (p j, Fin.ofNat s j) := ((hp j).good h0).1
  obtain ⟨κ, _, _, ξ, E, q, δ, hξ, hq, hqE, hpq, hδ, hdet⟩ := hB N
    (fun j => (p j, Fin.ofNat s j)) hgp hpi (fun _ => i₀)
    (fun j => Y.aeval_pt_ne_zero h0 hP hi₀ (hgp j)) q₀ hq₀ (Fin.ofNat s)
  have hqi : Injective q := fun t t' htt' => by
    refine E.injective ?_
    rcases lt_trichotomy (E t) (E t') with h1 | h1 | h1
    · exact absurd (hqE _ _ h1) (by rw [htt']; exact lt_irrefl _)
    · exact h1
    · exact absurd (hqE _ _ h1) (by rw [htt']; exact lt_irrefl _)
  have hgq (t) : Good a b (q t, Fin.ofNat s (E t)) := ((hq t).good h0).1
  have h1 := ae_lg_det_le (Y := Y) (R := R) f 𝔎 (g := g) h0
    (fun j => Y.aeval_pt_ne_zero h0 hP hi₀ (hgp j)) hgp hgq hpi hqi hpq hδ hdet hg0
  obtain ⟨h2, h3⟩ := Y.integral_bound_le R f h0 hp₀ hq₀ hside (hI _ _ hp₀ hq₀ hpq₀) (hhalf hp₀)
    (hhalf hq₀) 𝔎 (N := N) (B := B) hp hpE E rfl hq hqE hpq hg hgε
  have h4 := integral_mono_ae (integrable_lg R δ) h2 h1
  rw [integral_lg R hδ] at h4
  have hκ : Fintype.card κ ≤ Fintype.card (ι × ι) * ((B + 1) * (B + 1)) * N := by
    have h5 := Fintype.card_le_of_injective ξ hξ
    simp only [Fintype.card_prod, Fintype.card_fin] at h5 ⊢
    nlinarith
  have hMκ : Fintype.card (Fin (n * s) ⊕ κ) = n * s + Fintype.card κ := by simp
  have hnm : n ≤ Fintype.card (Fin (n * s) ⊕ κ) / s :=
    (Nat.le_div_iff_mul_le hs).2 (by rw [hMκ]; exact Nat.le_add_right _ _)
  have hn1 : 1 ≤ n := hN.trans hNn
  refine ⟨Fintype.card (Fin (n * s) ⊕ κ) / s, hnm, ?_, ?_⟩
  · refine Nat.div_le_of_le_mul ?_
    rw [hMκ, Nat.mul_add, mul_comm s n]
    exact Nat.add_le_add_left (hκ.trans (Nat.le_mul_of_pos_left _ hs)) _
  · refine bound_le_of_le hs hN hNn hnm ?_ ?_ hCF hCc hh hε (h4.trans h3)
    · have h5 := Nat.lt_mul_div_succ (Fintype.card (Fin (n * s) ⊕ κ)) hs
      have h6 := hn1.trans hnm
      nlinarith
    · rw [hMκ]
      nlinarith

/-- **Symmetry for a family of points of a curve.** -/
theorem sum_integral_ptLogMax_eq (h0 : a < 0 ∧ 0 < b) {I : ℝ}
    (hI : ∀ p q : ℚ, (a < p ∧ p < b) ∧ p ≠ 0 → (a < q ∧ q < b) ∧ q ≠ 0 → p ≠ q →
      ∑ r, ∑ r', ∫ w, Y.nearTrivial R (p, r) (q, r') w ∂R.ν = I)
    {p₀ q₀ : ℚ} (hp₀ : (a < p₀ ∧ p₀ < b) ∧ p₀ ≠ 0) (hq₀ : (a < q₀ ∧ q₀ < b) ∧ q₀ ≠ 0) :
    ∑ r, ∫ w, ptLogMax R f (Y.pt (p₀, r)) w ∂R.ν =
      ∑ r, ∫ w, ptLogMax R f (Y.pt (q₀, r)) w ∂R.ν := by
  by_cases hne : ∃ (i₀ : ι) (P : Fin 2 → S.L), aeval P Y.equation = 0 ∧ aeval P (f i₀) ≠ 0
  · obtain ⟨i₀, P, hP, hi₀⟩ := hne
    rcases lt_or_gt_of_ne hp₀.2 with h1 | h1 <;> rcases lt_or_gt_of_ne hq₀.2 with h2 | h2
    · exact Finset.sum_congr rfl fun r _ =>
        Y.integral_ptLogMax_eq R f h0 (.inl ⟨hp₀.1.1, h1, hq₀.1.1, h2⟩) r
    · exact le_antisymm (Y.sum_integral_ptLogMax_le R f h0 hI hP hi₀ hp₀ hq₀ (.inl ⟨h1, h2⟩))
        (Y.sum_integral_ptLogMax_le R f h0 hI hP hi₀ hq₀ hp₀ (.inr ⟨h1, h2⟩))
    · exact le_antisymm (Y.sum_integral_ptLogMax_le R f h0 hI hP hi₀ hp₀ hq₀ (.inr ⟨h2, h1⟩))
        (Y.sum_integral_ptLogMax_le R f h0 hI hP hi₀ hq₀ hp₀ (.inl ⟨h2, h1⟩))
    · exact Finset.sum_congr rfl fun r _ =>
        Y.integral_ptLogMax_eq R f h0 (.inr ⟨h1, hp₀.1.2, h2, hq₀.1.2⟩) r
  · -- all polynomials vanish on the curve
    push Not at hne
    have h1 (x : ℚ × Fin s) (hx : Good a b x) (i : ι) : aeval (Y.pt x) (f i) = 0 :=
      hne i _ (Y.aeval_equation hx.1 hx.2)
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [ptLogMax, h1 (p₀, r) hp₀, h1 (q₀, r) hq₀]

end P0160.System.CurveFamily
