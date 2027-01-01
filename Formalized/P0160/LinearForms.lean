module

public import Formalized.P0160.Divisor
public import Mathlib.RingTheory.Polynomial.GaussNorm

/-!
# Products of linear forms and the distances of points

For finitely many points `P r` of the plane and a further point `x` we consider two polynomials in
one variable: `P0160.sizePoly`, the product of `1 + u x_r U + u y_r U ^ 2` for the points
`P r = (x_r, y_r)`, and `P0160.distPoly`, the product of `(x 0 - x_r) + u (x 1 - y_r) U`. At a place
that is not Archimedean the maxima of the absolute values of their coefficients are the products of
the sizes of the points and of the distances between `x` and the points, by the lemma of Gauss. At
the other places there is an error for the distances, which is small if the absolute value of `u` is
small (`P0160.abs_log_iSup_distPoly_sub_le`).

If the points are the images of points over the common field of all positions, and the product of
the linear forms is defined over the ring of the functions of the position, then the coefficients of
these polynomials belong to this ring, up to a common factor
(`P0160.System.RationalPoints.sizeFun_mem`, `P0160.System.RationalPoints.distFun_mem`).
-/

@[expose] public section

open Polynomial Function

universe w

namespace P0160

section GaussNorm

variable {L : Type*} [Field L] {v : AbsoluteValue L ℝ}

theorem iSup_coeff_eq_gaussNorm (v : AbsoluteValue L ℝ) {P : L[X]} {n : ℕ} (h : P.natDegree ≤ n) :
    ⨆ j : Fin (n + 1), v (P.coeff j) = P.gaussNorm v 1 := by
  refine le_antisymm (ciSup_le fun j => ?_) ?_
  · have h1 := P.le_gaussNorm v zero_le_one (j : ℕ)
    rwa [one_pow, mul_one] at h1
  · obtain ⟨i, hi⟩ := P.exists_eq_gaussNorm v 1
    rw [hi, one_pow, mul_one]
    by_cases hin : i < n + 1
    · exact le_ciSup (f := fun j : Fin (n + 1) => v (P.coeff j)) (Set.finite_range _).bddAbove
        ⟨i, hin⟩
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
      exact Real.iSup_nonneg fun _ => v.nonneg _

theorem gaussNorm_prod (hv : IsNonarchimedean v) {ι : Type*} (s : Finset ι) (F : ι → L[X]) :
    (∏ r ∈ s, F r).gaussNorm v 1 = ∏ r ∈ s, (F r).gaussNorm v 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, ← C_1, gaussNorm_C, map_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, gaussNorm_mul hv zero_lt_one, ih]

theorem natDegree_prod_le' {s : ℕ} {F : Fin s → L[X]} (h : ∀ r, (F r).natDegree ≤ 2) :
    (∏ r, F r).natDegree ≤ 2 * s := by
  refine (natDegree_prod_le _ _).trans ((Finset.sum_le_sum fun r _ => h r).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

theorem iSup_fin_three (f : ℕ → ℝ) : ⨆ j : Fin 3, f j = max (f 0) (max (f 1) (f 2)) := by
  have h (j : Fin 3) : f j ≤ ⨆ j : Fin 3, f j :=
    le_ciSup (f := fun j : Fin 3 => f j) (Set.finite_range _).bddAbove j
  refine le_antisymm (ciSup_le fun j => ?_) (max_le (h 0) (max_le (h 1) (h 2)))
  fin_cases j
  · exact le_max_left _ _
  · exact le_max_of_le_right (le_max_left _ _)
  · exact le_max_of_le_right (le_max_right _ _)

theorem natDegree_quadratic_le (α β γ : L) : (C α + C β * X + C γ * X ^ 2).natDegree ≤ 2 := by
  compute_degree

theorem gaussNorm_quadratic (α β γ : L) : (C α + C β * X + C γ * X ^ 2).gaussNorm v 1 =
    max (v α) (max (v β) (v γ)) := by
  rw [← iSup_coeff_eq_gaussNorm v (natDegree_quadratic_le α β γ)]
  refine (iSup_fin_three fun j => v ((C α + C β * X + C γ * X ^ 2).coeff j)).trans ?_
  simp [coeff_X, coeff_C]

/-- The product of the polynomials that measure the sizes of the points. -/
noncomputable def sizePoly {s : ℕ} (u : L) (P : Fin s → Fin 2 → L) : L[X] :=
  ∏ r, (C 1 + C (u * P r 0) * X + C (u * P r 1) * X ^ 2)

/-- The product of the polynomials that measure the distances from `x` to the points. -/
noncomputable def distPoly {s : ℕ} (u : L) (x : Fin 2 → L) (P : Fin s → Fin 2 → L) : L[X] :=
  ∏ r, (C (x 0 - P r 0) + C (u * (x 1 - P r 1)) * X + C 0 * X ^ 2)

theorem iSup_coeff_sizePoly (hv : IsNonarchimedean v) {s : ℕ} (u : L) (P : Fin s → Fin 2 → L) :
    ⨆ j : Fin (2 * s + 1), v ((sizePoly u P).coeff j) =
      ∏ r, max 1 (max (v (u * P r 0)) (v (u * P r 1))) := by
  rw [sizePoly, iSup_coeff_eq_gaussNorm v (natDegree_prod_le'
    fun r => natDegree_quadratic_le _ _ _), gaussNorm_prod hv]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [gaussNorm_quadratic, map_one]

theorem iSup_coeff_distPoly (hv : IsNonarchimedean v) {s : ℕ} (u : L) (x : Fin 2 → L)
    (P : Fin s → Fin 2 → L) : ⨆ j : Fin (2 * s + 1), v ((distPoly u x P).coeff j) =
      ∏ r, max (v (x 0 - P r 0)) (v (u * (x 1 - P r 1))) := by
  rw [distPoly, iSup_coeff_eq_gaussNorm v (natDegree_prod_le'
    fun r => natDegree_quadratic_le _ _ _), gaussNorm_prod hv]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [gaussNorm_quadratic, map_zero, max_eq_left (v.nonneg (u * (x 1 - P r 1)))]

/-- An upper bound for the coefficients of a product of linear polynomials. -/
theorem abv_coeff_prod_le (v : AbsoluteValue L ℝ) {ι : Type*} (s : Finset ι) (α β : ι → L) (j : ℕ) :
    v ((∏ r ∈ s, (C (α r) + C (β r) * X)).coeff j) ≤ ∏ r ∈ s, (v (α r) + v (β r)) := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, coeff_one]
    split <;> simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, add_mul, add_mul, coeff_add, coeff_C_mul]
    refine (v.add_le _ _).trans (add_le_add ?_ ?_)
    · rw [map_mul]
      exact mul_le_mul_of_nonneg_left (ih j) (v.nonneg _)
    · rw [mul_assoc, coeff_C_mul, map_mul]
      refine mul_le_mul_of_nonneg_left ?_ (v.nonneg _)
      cases j with
      | zero =>
        rw [coeff_X_mul_zero, map_zero]
        exact Finset.prod_nonneg fun _ _ => add_nonneg (v.nonneg _) (v.nonneg _)
      | succ j =>
        rw [coeff_X_mul]
        exact ih j

/-- **The distances at an arbitrary place.** -/
theorem abs_log_iSup_distPoly_sub_le (v : AbsoluteValue L ℝ) {s : ℕ} (u : L) (x : Fin 2 → L)
    {P : Fin s → Fin 2 → L} (hP : ∀ r, x 0 ≠ P r 0) :
    |Real.log (⨆ j : Fin (2 * s + 1), v ((distPoly u x P).coeff j)) -
      ∑ r, Real.log (max (v (x 0 - P r 0)) (v (u * (x 1 - P r 1))))| ≤
        ∑ r, Real.log (1 + v (u * (x 1 - P r 1)) / v (x 0 - P r 0)) := by
  have hα (r) : 0 < v (x 0 - P r 0) := v.pos (sub_ne_zero.2 (hP r))
  have hprod : 0 < ∏ r, v (x 0 - P r 0) := Finset.prod_pos fun r _ => hα r
  have hD : distPoly u x P = ∏ r, (C (x 0 - P r 0) + C (u * (x 1 - P r 1)) * X) := by
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [C_0, zero_mul, add_zero]
  -- lower bounds
  have h1 : ∏ r, v (x 0 - P r 0) ≤ ⨆ j : Fin (2 * s + 1), v ((distPoly u x P).coeff j) := by
    refine le_trans (le_of_eq ?_) (le_ciSup
      (f := fun j : Fin (2 * s + 1) => v ((distPoly u x P).coeff j))
        (Set.finite_range _).bddAbove ⟨0, Nat.succ_pos _⟩)
    change _ = v ((distPoly u x P).coeff 0)
    rw [coeff_zero_eq_eval_zero, hD, eval_prod, map_prod]
    simp
  have h2 : ∏ r, v (x 0 - P r 0) ≤ ∏ r, max (v (x 0 - P r 0)) (v (u * (x 1 - P r 1))) :=
    Finset.prod_le_prod₀ (fun r _ => (hα r).le) fun r _ => le_max_left _ _
  -- upper bounds
  have h3 : ⨆ j : Fin (2 * s + 1), v ((distPoly u x P).coeff j) ≤
      ∏ r, (v (x 0 - P r 0) + v (u * (x 1 - P r 1))) := by
    refine ciSup_le fun j => ?_
    rw [hD]
    exact abv_coeff_prod_le v _ _ _ _
  have h4 : ∏ r, max (v (x 0 - P r 0)) (v (u * (x 1 - P r 1))) ≤
      ∏ r, (v (x 0 - P r 0) + v (u * (x 1 - P r 1))) :=
    Finset.prod_le_prod₀ (fun r _ => (hα r).le.trans (le_max_left _ _)) fun r _ =>
      max_le (le_add_of_nonneg_right (v.nonneg _)) (le_add_of_nonneg_left (v.nonneg _))
  have h5 : Real.log (∏ r, (v (x 0 - P r 0) + v (u * (x 1 - P r 1)))) =
      Real.log (∏ r, v (x 0 - P r 0)) +
        ∑ r, Real.log (1 + v (u * (x 1 - P r 1)) / v (x 0 - P r 0)) := by
    have h6 (r) : 0 < 1 + v (u * (x 1 - P r 1)) / v (x 0 - P r 0) :=
      add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (v.nonneg _) (hα r).le)
    rw [← Real.log_prod fun r _ => (h6 r).ne', ← Real.log_mul hprod.ne'
      (Finset.prod_pos fun r _ => h6 r).ne', ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [mul_add, mul_one, mul_div_cancel₀ _ (hα r).ne']
  rw [← Real.log_prod fun r _ => ((hα r).trans_le (le_max_left _ _)).ne']
  have h6 := Real.log_le_log hprod h1
  have h7 := Real.log_le_log hprod h2
  have h8 := Real.log_le_log (hprod.trans_le h1) h3
  have h9 := Real.log_le_log (hprod.trans_le h2) h4
  rw [h5] at h8 h9
  rw [abs_le]
  constructor <;> linarith

end GaussNorm

/-! ### The dependence on the position -/

namespace System

variable {e : ℝ} {S : System.{w} e} {a b : ℚ} {T T' : Subfield S.L}

/-- The evaluation of the functions at a position. -/
noncomputable def evalAt (T : Subfield S.L) (p : Pos a b) : rep S a b T →+* S.L :=
  (Pi.evalRingHom (fun _ : Pos a b => S.L) p).comp (rep S a b T).subtype

theorem evalAt_apply (p : Pos a b) (z : rep S a b T) : evalAt T p z = (z : Pos a b → S.L) p := rfl

theorem θ_comp_ι (𝔄 : Amalgam S a b T) (p : Pos a b) : (𝔄.θ p).comp 𝔄.ι = evalAt T p :=
  RingHom.ext (𝔄.θ_ι p)

/-- The coefficients of the value of a polynomial over the ring of the functions of the position at
polynomials over `T'`. -/
theorem coeff_eval₂_mem_rep (hT : T ≤ T') (Q : MvPolynomial (Fin 3) (rep S a b T))
    {V : Fin 3 → S.L[X]} (hV : ∀ i j, (V i).coeff j ∈ T') (j : ℕ) :
    (fun p : Pos a b => (MvPolynomial.eval₂ (C.comp (evalAt T p)) V Q).coeff j) ∈
      rep S a b T' := by
  -- the polynomials with coefficients in `T'` form a ring
  have hring (F : S.L[X]) : F ∈ Polynomial.liftsRing T'.subtype ↔ ∀ j, F.coeff j ∈ T' := by
    rw [← Polynomial.lifts_iff_liftsRing, Polynomial.lifts_iff_coeff_lifts]
    exact forall_congr' fun j => ⟨fun ⟨c, hc⟩ => hc ▸ c.2, fun h => ⟨⟨_, h⟩, rfl⟩⟩
  have h1 (d : Fin 3 →₀ ℕ) : ∀ j, (∏ i ∈ d.support, V i ^ d i).coeff j ∈ T' :=
    (hring _).1 (prod_mem fun i _ => pow_mem ((hring _).2 (hV i)) _)
  have h2 : (fun p : Pos a b => (MvPolynomial.eval₂ (C.comp (evalAt T p)) V Q).coeff j) =
      ∑ d ∈ Q.support, (Q.coeff d : Pos a b → S.L) *
        fun _ => (∏ i ∈ d.support, V i ^ d i).coeff j := by
    funext p
    rw [MvPolynomial.eval₂_eq, finsetSum_coeff, Finset.sum_apply]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [RingHom.comp_apply, coeff_C_mul]
    rfl
  rw [h2]
  exact sum_mem fun d _ => mul_mem (rep_mono hT (Q.coeff d).2) (const_mem_rep (h1 d j))

/-- Finitely many points of the curve over the common field, such that the product of the linear
forms is defined over the ring of the functions of the position. -/
structure RationalPoints (Γ : GenericPoint S a b T) (𝔄 : Amalgam S a b T) where
  /-- The number of the points. -/
  s : ℕ
  /-- The points. -/
  P : Fin s → Fin 2 → 𝔄.Ω
  /-- The common denominator. -/
  δ : rep S a b T
  /-- The product of the linear forms. -/
  Q : MvPolynomial (Fin 3) (rep S a b T)
  isPoint : ∀ r, Γ.IsPoint 𝔄 (P r)
  δ_ne_zero : 𝔄.ι δ ≠ 0
  map_Q : MvPolynomial.map 𝔄.ι Q = MvPolynomial.C (𝔄.ι δ) * ∏ r, (MvPolynomial.X 0 +
    MvPolynomial.X 1 * MvPolynomial.C (P r 0) + MvPolynomial.X 2 * MvPolynomial.C (P r 1))

namespace RationalPoints

variable {Γ : GenericPoint S a b T} {𝔄 : Amalgam S a b T} (𝔓 : RationalPoints Γ 𝔄)

/-- The images of the points for a position. -/
noncomputable def pt (p : Pos a b) (r : Fin 𝔓.s) (k : Fin 2) : S.L := 𝔄.θ p (𝔓.P r k)

/-- The common denominator at a position. -/
noncomputable def den (p : Pos a b) : S.L := evalAt T p 𝔓.δ

theorem den_ne_zero (p : Pos a b) : 𝔓.den p ≠ 0 := by
  have h1 := (map_ne_zero (𝔄.θ p)).2 𝔓.δ_ne_zero
  rwa [𝔄.θ_ι] at h1

theorem eval₂_Q (p : Pos a b) (V : Fin 3 → S.L[X]) :
    MvPolynomial.eval₂ (C.comp (evalAt T p)) V 𝔓.Q =
      C (𝔓.den p) * ∏ r, (V 0 + V 1 * C (𝔓.pt p r 0) + V 2 * C (𝔓.pt p r 1)) := by
  have h1 := congrArg (MvPolynomial.eval₂Hom (C.comp (𝔄.θ p)) V) 𝔓.map_Q
  simp only [map_mul, map_prod, map_add, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C,
    MvPolynomial.eval₂_X, MvPolynomial.eval₂_map] at h1
  rw [RingHom.comp_assoc, θ_comp_ι] at h1
  rw [h1]
  congr 1
  exact congrArg C (𝔄.θ_ι p 𝔓.δ)

/-- The coefficients of the polynomial for the sizes of the points. -/
noncomputable def sizeFun (u : S.L) (j : Fin (2 * 𝔓.s + 1)) (p : Pos a b) : S.L :=
  (MvPolynomial.eval₂ (C.comp (evalAt T p)) ![1, C u * X, C u * X ^ 2] 𝔓.Q).coeff j

/-- The coefficients of the polynomial for the distances from `x` to the points. -/
noncomputable def distFun (u : S.L) (x : Fin 2 → S.L) (j : Fin (2 * 𝔓.s + 1)) (p : Pos a b) :
    S.L :=
  (MvPolynomial.eval₂ (C.comp (evalAt T p)) ![C (x 0) + C (u * x 1) * X, -1, -(C u * X)]
    𝔓.Q).coeff j

theorem sizeFun_eq (u : S.L) (j) (p : Pos a b) :
    𝔓.sizeFun u j p = 𝔓.den p * (sizePoly u (𝔓.pt p)).coeff j := by
  rw [sizeFun, eval₂_Q, coeff_C_mul]
  refine congrArg (fun F : S.L[X] => 𝔓.den p * F.coeff j) ?_
  refine Finset.prod_congr rfl fun r _ => ?_
  simp only [Matrix.cons_val, C_1, C_mul]
  ring

theorem distFun_eq (u : S.L) (x : Fin 2 → S.L) (j) (p : Pos a b) :
    𝔓.distFun u x j p = 𝔓.den p * (distPoly u x (𝔓.pt p)).coeff j := by
  rw [distFun, eval₂_Q, coeff_C_mul]
  refine congrArg (fun F : S.L[X] => 𝔓.den p * F.coeff j) ?_
  refine Finset.prod_congr rfl fun r _ => ?_
  simp only [Matrix.cons_val, C_mul, C_sub, C_0]
  ring

theorem sizeFun_mem (hT : T ≤ T') {u : S.L} (hu : u ∈ T') (j) : 𝔓.sizeFun u j ∈ rep S a b T' := by
  refine coeff_eval₂_mem_rep hT 𝔓.Q (fun i j => ?_) j
  fin_cases i
  · change (1 : S.L[X]).coeff j ∈ T'
    rw [coeff_one]
    split
    exacts [one_mem _, zero_mem _]
  · change (C u * X).coeff j ∈ T'
    rw [coeff_C_mul, coeff_X]
    split
    exacts [mul_mem hu (one_mem _), mul_mem hu (zero_mem _)]
  · change (C u * X ^ 2).coeff j ∈ T'
    rw [coeff_C_mul, coeff_X_pow]
    split
    exacts [mul_mem hu (one_mem _), mul_mem hu (zero_mem _)]

theorem distFun_mem (hT : T ≤ T') {u : S.L} (hu : u ∈ T') {x : Fin 2 → S.L} (hx : ∀ k, x k ∈ T')
    (j) : 𝔓.distFun u x j ∈ rep S a b T' := by
  refine coeff_eval₂_mem_rep hT 𝔓.Q (fun i j => ?_) j
  fin_cases i
  · change (C (x 0) + C (u * x 1) * X).coeff j ∈ T'
    rw [coeff_add, coeff_C, coeff_C_mul, coeff_X]
    refine add_mem ?_ (mul_mem (mul_mem hu (hx 1)) ?_)
    · split
      exacts [hx 0, zero_mem _]
    · split
      exacts [one_mem _, zero_mem _]
  · change (-1 : S.L[X]).coeff j ∈ T'
    rw [coeff_neg, coeff_one]
    refine neg_mem ?_
    split
    exacts [one_mem _, zero_mem _]
  · change (-(C u * X)).coeff j ∈ T'
    rw [coeff_neg, coeff_C_mul, coeff_X]
    refine neg_mem (mul_mem hu ?_)
    split
    exacts [one_mem _, zero_mem _]

variable (v : AbsoluteValue S.L ℝ)

theorem log_iSup_mul {c : S.L} (hc : c ≠ 0) {n : ℕ} {f : Fin n → S.L} (hf : 0 < ⨆ j, v (f j)) :
    Real.log (⨆ j, v (c * f j)) = Real.log (v c) + Real.log (⨆ j, v (f j)) := by
  simp only [map_mul]
  rw [← Real.mul_iSup_of_nonneg (v.nonneg _), Real.log_mul (v.ne_zero hc) hf.ne']

/-- **The sizes of the points.** -/
theorem log_iSup_sizeFun (hv : IsNonarchimedean v) (u : S.L) (p : Pos a b) :
    Real.log (⨆ j, v (𝔓.sizeFun u j p)) = Real.log (v (𝔓.den p)) +
      ∑ r, Real.log (max 1 (max (v (u * 𝔓.pt p r 0)) (v (u * 𝔓.pt p r 1)))) := by
  have h1 (r) : (0 : ℝ) < max 1 (max (v (u * 𝔓.pt p r 0)) (v (u * 𝔓.pt p r 1))) :=
    lt_max_of_lt_left zero_lt_one
  simp only [𝔓.sizeFun_eq]
  rw [log_iSup_mul v (𝔓.den_ne_zero p) (by
    rw [iSup_coeff_sizePoly hv]
    exact Finset.prod_pos fun r _ => h1 r), iSup_coeff_sizePoly hv,
      Real.log_prod fun r _ => (h1 r).ne']

/-- **The distances at the places that are not Archimedean.** -/
theorem log_iSup_distFun (hv : IsNonarchimedean v) {u : S.L} (hu : u ≠ 0) {x : Fin 2 → S.L}
    {p : Pos a b} (hx : ∀ r, x ≠ 𝔓.pt p r) :
    Real.log (⨆ j, v (𝔓.distFun u x j p)) = Real.log (v (𝔓.den p)) +
      ∑ r, Real.log (max (v (x 0 - 𝔓.pt p r 0)) (v (u * (x 1 - 𝔓.pt p r 1)))) := by
  have h1 (r) : 0 < max (v (x 0 - 𝔓.pt p r 0)) (v (u * (x 1 - 𝔓.pt p r 1))) := by
    by_contra h
    rw [not_lt] at h
    have h2 := v.eq_zero.1 (le_antisymm ((le_max_left _ _).trans h) (v.nonneg _))
    have h3 := v.eq_zero.1 (le_antisymm ((le_max_right _ _).trans h) (v.nonneg _))
    refine hx r (funext fun k => ?_)
    fin_cases k
    · exact sub_eq_zero.1 h2
    · exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hu)
  simp only [𝔓.distFun_eq]
  rw [log_iSup_mul v (𝔓.den_ne_zero p) (by
    rw [iSup_coeff_distPoly hv]
    exact Finset.prod_pos fun r _ => h1 r), iSup_coeff_distPoly hv,
      Real.log_prod fun r _ => (h1 r).ne']

/-- **The distances at an arbitrary place.** -/
theorem abs_log_iSup_distFun_sub_le (u : S.L) {x : Fin 2 → S.L} {p : Pos a b}
    (hx : ∀ r, x 0 ≠ 𝔓.pt p r 0) :
    |Real.log (⨆ j, v (𝔓.distFun u x j p)) - (Real.log (v (𝔓.den p)) +
      ∑ r, Real.log (max (v (x 0 - 𝔓.pt p r 0)) (v (u * (x 1 - 𝔓.pt p r 1)))))| ≤
        ∑ r, Real.log (1 + v (u * (x 1 - 𝔓.pt p r 1)) / v (x 0 - 𝔓.pt p r 0)) := by
  have h1 : 0 < ⨆ j : Fin (2 * 𝔓.s + 1), v ((distPoly u x (𝔓.pt p)).coeff j) := by
    refine (v.pos ((Finset.prod_ne_zero_iff (s := Finset.univ)
      (f := fun r => x 0 - 𝔓.pt p r 0)).2 fun r _ => sub_ne_zero.2 (hx r))).trans_le
      (le_trans (le_of_eq ?_) (le_ciSup
        (f := fun j : Fin (2 * 𝔓.s + 1) => v ((distPoly u x (𝔓.pt p)).coeff j))
          (Set.finite_range _).bddAbove ⟨0, Nat.succ_pos _⟩))
    change _ = v ((distPoly u x (𝔓.pt p)).coeff 0)
    rw [coeff_zero_eq_eval_zero, distPoly, eval_prod]
    simp
  simp only [𝔓.distFun_eq]
  rw [log_iSup_mul v (𝔓.den_ne_zero p) h1, add_sub_add_left_eq_sub]
  exact abs_log_iSup_distPoly_sub_le v u x hx

end RationalPoints

end System

end P0160
