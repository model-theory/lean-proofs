module

public import Formalized.P0102.PlaneLift.Local
public import Formalized.P0102.PropertyU.Step
public import Mathlib.Data.Fintype.Order
public import Mathlib.NumberTheory.Height.MvPolynomial

/-!
# Local norms of matrices and of polynomials, and the Plücker inequality

This file has the notation and Step 2 of the proof that is described in
`Formalized.P0102.BigLift.Main`.

Let `K` be a field with a global height that is an integral over the absolute values `|·|_v` of a
family `R` (`P0102.GVFHeight.Repr`). The norm `P0102.BigLift.locNorm v c` of a finite family `c` is
the sum of the `|c i|_v` if `v` is Archimedean (`1 < |2|_v`) and their maximum otherwise. The norm
of a matrix is the largest norm of a row (`matNorm`), and the norm of a polynomial is the norm of
the family of its coefficients (`polyNorm`). The cost of a matrix (`P0102.BigLift.matCost`) and the
cost of a finite family of polynomials (`P0102.BigLift.polyCost`) are the integrals of the
logarithm of the largest norm.

* `polyNorm_mul_le`, `polyNorm_add_le` (L2), `polyNorm_C`, `polyNorm_X` (L3), `abv_det_le`: the
  local estimates for products and sums of polynomials, for constants and variables, and for
  determinants.
* `integrable_log_iSup_locNorm`, `integrable_log_iSup_polyNorm`: the integrands of the costs are
  integrable.
* `polyCost_C`, `polyCost_comp_le`, `polyCost_mul_le`, `polyCost_add_le`, `polyCost_X`: the five
  rules for the cost that the duality (`Formalized.P0102.BigLift.Duality`) uses.
* `P0102.BigLift.subHeight_ker_add_subHeight_map_le_cost` (Proposition 2): for a subspace `U` and a
  matrix `Θ ≠ 0`, `h(U ∩ ker Θ) + h(Θ U) ≤ h(U) + dim (Θ U) * cost Θ`. The proof is the one of
  `P0102.GVFHeight.subHeight_ker_add_subHeight_map_le` in `Formalized.P0102.PropertyU.Step`, with
  the local estimate `abv_sum_prod_mul_le` for the minors of a product.
-/

@[expose] public section

universe w

open MeasureTheory
open scoped Pointwise

namespace P0102.BigLift

variable {e : ℝ} {K : Type w} [Field K]

open Classical in
/-- The local norm of a finite family: the sum of the absolute values at an Archimedean absolute
value, the maximum otherwise. -/
noncomputable def locNorm (v : AbsoluteValue K ℝ) {ι : Type*} [Fintype ι] (c : ι → K) : ℝ :=
  if 1 < v 2 then ∑ i, v (c i) else ⨆ i, v (c i)

/-- The local norm of a matrix: the largest norm of a row. -/
noncomputable def matNorm (v : AbsoluteValue K ℝ) {ι κ : Type*} [Fintype ι]
    (Θ : Matrix κ ι K) : ℝ :=
  ⨆ b, locNorm v (Θ b)

/-- The local norm of a polynomial: the norm of the family of its coefficients. -/
noncomputable def polyNorm (v : AbsoluteValue K ℝ) {σ : Type*} (P : MvPolynomial σ K) : ℝ :=
  locNorm v fun a : P.support => P.coeff a

/-- The local norm is not negative. -/
theorem locNorm_nonneg (v : AbsoluteValue K ℝ) {ι : Type*} [Fintype ι] (c : ι → K) :
    0 ≤ locNorm v c := by
  unfold locNorm
  split_ifs
  · exact Finset.sum_nonneg fun i _ => v.nonneg _
  · exact Real.iSup_nonneg fun i => v.nonneg _

/-- Every absolute value of a family is at most its local norm. -/
theorem abv_le_locNorm (v : AbsoluteValue K ℝ) {ι : Type*} [Fintype ι] (c : ι → K) (i : ι) :
    v (c i) ≤ locNorm v c := by
  unfold locNorm
  split_ifs
  · exact Finset.single_le_sum (f := fun i => v (c i)) (fun j _ => v.nonneg _)
      (Finset.mem_univ i)
  · exact le_ciSup (Finite.bddAbove_range fun i => v (c i)) i

/-- The local norm of a family that is `0` outside of a finite set `T` is the local norm of its
restriction to `T`, for every injective enumeration that reaches `T`. -/
theorem locNorm_comp_eq (v : AbsoluteValue K ℝ) {α ι : Type*} [Fintype ι] (c : α → K)
    (j : ι → α) (hj : Function.Injective j) (T : Finset α) (hT : ∀ a, c a ≠ 0 → a ∈ T)
    (hTj : ∀ a ∈ T, a ∈ Set.range j) :
    locNorm v (fun i => c (j i)) = locNorm v (fun a : T => c a) := by
  classical
  unfold locNorm
  split_ifs
  · rw [Finset.sum_coe_sort T (fun a => v (c a)),
      ← Finset.sum_image (f := fun a => v (c a)) (s := Finset.univ) (g := j)
        (fun x _ y _ h => hj h)]
    symm
    refine Finset.sum_subset (fun a ha => ?_) (fun a _ ha => ?_)
    · obtain ⟨i, rfl⟩ := hTj a ha
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · by_contra h
      exact ha (hT a fun h0 => h (by rw [h0, map_zero]))
  · refine le_antisymm (Real.iSup_le (fun i => ?_) (Real.iSup_nonneg fun _ => v.nonneg _))
      (Real.iSup_le (fun a => ?_) (Real.iSup_nonneg fun _ => v.nonneg _)) <;> beta_reduce
    · by_cases h : c (j i) = 0
      · rw [h, map_zero]
        exact Real.iSup_nonneg fun _ => v.nonneg _
      · exact le_ciSup (Finite.bddAbove_range fun a : T => v (c a)) ⟨j i, hT _ h⟩
    · obtain ⟨i, hi⟩ := hTj a a.2
      rw [← hi]
      exact le_ciSup (Finite.bddAbove_range fun i => v (c (j i))) i

/-- The local norm of a polynomial is the local norm of any family of its coefficients that
contains every coefficient different from `0` once. -/
theorem locNorm_coeff (v : AbsoluteValue K ℝ) {σ ι : Type*} [Fintype ι] (P : MvPolynomial σ K)
    (j : ι → σ →₀ ℕ) (hj : Function.Injective j) (hP : ∀ a ∈ P.support, a ∈ Set.range j) :
    locNorm v (fun i => P.coeff (j i)) = polyNorm v P :=
  locNorm_comp_eq v (fun a => P.coeff a) j hj P.support
    (fun _ h => MvPolynomial.mem_support_iff.2 h) hP

/-- The local norm of a polynomial, computed on a finite set that contains its support. -/
theorem polyNorm_eq_locNorm (v : AbsoluteValue K ℝ) {σ : Type*} (P : MvPolynomial σ K)
    {S : Finset (σ →₀ ℕ)} (hS : P.support ⊆ S) :
    polyNorm v P = locNorm v fun a : S => P.coeff a :=
  (locNorm_coeff v P (fun a : S => (a : σ →₀ ℕ)) Subtype.val_injective
    fun a ha => ⟨⟨a, hS ha⟩, rfl⟩).symm

/-- At an Archimedean absolute value the local norm of a polynomial is the sum of the absolute
values of its coefficients. -/
theorem polyNorm_eq_sum {v : AbsoluteValue K ℝ} (hv : 1 < v 2) {σ : Type*}
    (P : MvPolynomial σ K) {S : Finset (σ →₀ ℕ)} (hS : P.support ⊆ S) :
    polyNorm v P = ∑ a ∈ S, v (P.coeff a) := by
  rw [polyNorm_eq_locNorm v P hS, locNorm, ite_eq_left hv,
    Finset.sum_coe_sort S fun a => v (P.coeff a)]

/-- The absolute value of a coefficient is at most the local norm of the polynomial. -/
theorem abv_coeff_le_polyNorm (v : AbsoluteValue K ℝ) {σ : Type*} (P : MvPolynomial σ K)
    (a : σ →₀ ℕ) : v (P.coeff a) ≤ polyNorm v P := by
  by_cases h : a ∈ P.support
  · exact abv_le_locNorm v (fun a : P.support => P.coeff a) ⟨a, h⟩
  · rw [MvPolynomial.notMem_support_iff.1 h, map_zero]
    exact locNorm_nonneg _ _

/-- At a non-Archimedean absolute value a bound for all coefficients is a bound for the local
norm. -/
theorem polyNorm_le_of_forall {v : AbsoluteValue K ℝ} (hv : ¬ 1 < v 2) {σ : Type*}
    (P : MvPolynomial σ K) {B : ℝ} (hB : 0 ≤ B) (h : ∀ a, v (P.coeff a) ≤ B) :
    polyNorm v P ≤ B := by
  rw [polyNorm, locNorm, ite_eq_right hv]
  exact Real.iSup_le (fun a => h a) hB

/-- The local norm of a polynomial is not negative. -/
theorem polyNorm_nonneg (v : AbsoluteValue K ℝ) {σ : Type*} (P : MvPolynomial σ K) :
    0 ≤ polyNorm v P :=
  locNorm_nonneg v _

/-- The local norm of a polynomial different from `0` is positive. -/
theorem polyNorm_pos (v : AbsoluteValue K ℝ) {σ : Type*} {P : MvPolynomial σ K} (hP : P ≠ 0) :
    0 < polyNorm v P := by
  obtain ⟨a, ha⟩ := MvPolynomial.ne_zero_iff.1 hP
  exact (v.pos ha).trans_le (abv_coeff_le_polyNorm v P a)

/-- (L3) The local norm of a constant is its absolute value. -/
theorem polyNorm_C (v : AbsoluteValue K ℝ) {σ : Type*} (a : K) :
    polyNorm v (MvPolynomial.C a : MvPolynomial σ K) = v a := by
  classical
  have h := locNorm_coeff v (MvPolynomial.C a : MvPolynomial σ K) (fun _ : Unit => 0)
    (fun _ _ _ => rfl) (fun b hb => ⟨(), by
      by_contra h0
      exact MvPolynomial.mem_support_iff.1 hb (by
        rw [MvPolynomial.coeff_C]
        exact ite_eq_right fun h => h0 h.symm)⟩)
  rw [← h, locNorm]
  simp

/-- (L3) The local norm of a variable is `1`. -/
theorem polyNorm_X (v : AbsoluteValue K ℝ) {σ : Type*} (i : σ) :
    polyNorm v (MvPolynomial.X i : MvPolynomial σ K) = 1 := by
  classical
  have h := locNorm_coeff v (MvPolynomial.X i : MvPolynomial σ K)
    (fun _ : Unit => Finsupp.single i 1) (fun _ _ _ => rfl) (fun b hb => ⟨(), by
      by_contra h0
      exact MvPolynomial.mem_support_iff.1 hb (by
        rw [MvPolynomial.coeff_X]
        exact ite_eq_right fun h => h0 h.symm)⟩)
  rw [← h, locNorm]
  simp

/-- The product with a monomial has the same local norm. -/
theorem polyNorm_monomial_mul (v : AbsoluteValue K ℝ) {σ : Type*} (a : σ →₀ ℕ)
    (P : MvPolynomial σ K) : polyNorm v (MvPolynomial.monomial a 1 * P) = polyNorm v P := by
  classical
  have h := locNorm_coeff v (MvPolynomial.monomial a 1 * P) (fun b : P.support => a + (b : σ →₀ ℕ))
    (fun b c h => Subtype.ext (add_left_cancel h)) (fun b hb => by
      have hb' := MvPolynomial.mem_support_iff.1 hb
      rw [MvPolynomial.coeff_monomial_mul', one_mul] at hb'
      have hab : a ≤ b := by
        by_contra h0
        exact hb' (ite_eq_right h0)
      rw [ite_eq_left hab] at hb'
      exact ⟨⟨b - a, MvPolynomial.mem_support_iff.2 hb'⟩, add_tsub_cancel_of_le hab⟩)
  rw [← h]
  simp only [MvPolynomial.coeff_monomial_mul, one_mul]
  rfl

/-- At a non-Archimedean absolute value a bound for the terms is a bound for the sum. -/
theorem abv_sum_le_of_isNonarchimedean {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    {ι : Type*} (s : Finset ι) (x : ι → K) {B : ℝ} (hB : 0 ≤ B) (h : ∀ i ∈ s, v (x i) ≤ B) :
    v (∑ i ∈ s, x i) ≤ B :=
  (IsNonarchimedean.apply_sum_le hv).trans (Real.iSup_le (fun i => h i i.2) hB)

variable {H : GVFHeight e K} (R : H.Repr)

/-- The cost of a matrix. -/
noncomputable def matCost {ι κ : Type*} [Fintype ι] (Θ : Matrix κ ι K) : ℝ :=
  ∫ v, Real.log (matNorm (R.abv v) Θ) ∂R.ν

/-- The cost of a finite family of polynomials. -/
noncomputable def polyCost {σ τ : Type*} (G : τ → MvPolynomial σ K) : ℝ :=
  ∫ v, Real.log (⨆ s, polyNorm (R.abv v) (G s)) ∂R.ν

/-- (L2) The local norm of polynomials is submultiplicative. -/
theorem polyNorm_mul_le (v : R.Ω) {σ : Type*} (P Q : MvPolynomial σ K) :
    polyNorm (R.abv v) (P * Q) ≤ polyNorm (R.abv v) P * polyNorm (R.abv v) Q := by
  classical
  by_cases hv : 1 < R.abv v 2
  · have hS : (P * Q).support ⊆ P.support + Q.support := MvPolynomial.support_mul P Q
    rw [polyNorm_eq_sum hv _ hS, polyNorm_eq_sum hv P subset_rfl, polyNorm_eq_sum hv Q subset_rfl,
      Finset.sum_mul_sum, ← Finset.sum_product',
      ← Finset.sum_fiberwise_of_maps_to (s := P.support ×ˢ Q.support) (t := P.support + Q.support)
        (g := fun x => x.1 + x.2)
        (fun x hx => Finset.add_mem_add (Finset.mem_product.1 hx).1 (Finset.mem_product.1 hx).2)]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [MvPolynomial.coeff_mul]
    refine ((R.abv v).sum_le _ _).trans_eq ?_
    simp only [map_mul]
    refine (Finset.sum_subset (fun x hx => ?_) fun x hx hx' => ?_).symm
    · exact Finset.mem_antidiagonal.2 (Finset.mem_filter.1 hx).2
    · by_contra h0
      refine hx' (Finset.mem_filter.2
        ⟨Finset.mem_product.2 ⟨?_, ?_⟩, Finset.mem_antidiagonal.1 hx⟩)
      · exact MvPolynomial.mem_support_iff.2 fun h => h0 (by rw [h, map_zero, zero_mul])
      · exact MvPolynomial.mem_support_iff.2 fun h => h0 (by rw [h, map_zero, mul_zero])
  · have hB := mul_nonneg (locNorm_nonneg (R.abv v) fun a : P.support => P.coeff a)
      (locNorm_nonneg (R.abv v) fun a : Q.support => Q.coeff a)
    refine polyNorm_le_of_forall hv _ hB fun a => ?_
    rw [MvPolynomial.coeff_mul]
    refine abv_sum_le_of_isNonarchimedean (R.isNonarchimedean_of_notMem_arch hv) _ _ hB
      fun x _ => ?_
    rw [map_mul]
    exact mul_le_mul (abv_coeff_le_polyNorm _ _ _) (abv_coeff_le_polyNorm _ _ _)
      ((R.abv v).nonneg _) (locNorm_nonneg _ _)

/-- (L2) The local norm of a sum of two polynomials is at most twice the larger norm at an
Archimedean absolute value, and at most the larger norm otherwise. -/
theorem polyNorm_add_le (v : R.Ω) {σ : Type*} (P Q : MvPolynomial σ K) :
    polyNorm (R.abv v) (P + Q) ≤ (if 1 < R.abv v 2 then 2 else 1) *
      max (polyNorm (R.abv v) P) (polyNorm (R.abv v) Q) := by
  classical
  by_cases hv : 1 < R.abv v 2
  · rw [ite_eq_left hv, polyNorm_eq_sum hv _ (MvPolynomial.support_add (p := P) (q := Q)),
      polyNorm_eq_sum hv P Finset.subset_union_left, polyNorm_eq_sum hv Q Finset.subset_union_right]
    have h : ∑ a ∈ P.support ∪ Q.support, R.abv v ((P + Q).coeff a) ≤
        ∑ a ∈ P.support ∪ Q.support, R.abv v (P.coeff a) +
          ∑ a ∈ P.support ∪ Q.support, R.abv v (Q.coeff a) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun a _ => by
        rw [AddMonoidAlgebra.coeff_add]
        exact (R.abv v).add_le _ _
    linarith [le_max_left (∑ a ∈ P.support ∪ Q.support, R.abv v (P.coeff a))
      (∑ a ∈ P.support ∪ Q.support, R.abv v (Q.coeff a)),
      le_max_right (∑ a ∈ P.support ∪ Q.support, R.abv v (P.coeff a))
      (∑ a ∈ P.support ∪ Q.support, R.abv v (Q.coeff a))]
  · rw [ite_eq_right hv, one_mul]
    refine polyNorm_le_of_forall hv _ (le_max_of_le_left (locNorm_nonneg _ _)) fun a => ?_
    rw [AddMonoidAlgebra.coeff_add]
    exact (R.isNonarchimedean_of_notMem_arch hv _ _).trans
      (max_le_max (abv_coeff_le_polyNorm _ _ _) (abv_coeff_le_polyNorm _ _ _))

/-- The local norm of a family is at most the number of its members times the largest absolute
value at an Archimedean absolute value, and equal to the largest absolute value otherwise. -/
theorem locNorm_le_card_mul (v : AbsoluteValue K ℝ) {ι : Type*} [Fintype ι] (c : ι → K) :
    locNorm v c ≤ (if 1 < v 2 then (Fintype.card ι : ℝ) else 1) * ⨆ i, v (c i) := by
  have hb : ∀ i, v (c i) ≤ ⨆ i, v (c i) := fun i =>
    le_ciSup (Finite.bddAbove_range fun i => v (c i)) i
  unfold locNorm
  split_ifs
  · calc ∑ i, v (c i) ≤ ∑ _i : ι, ⨆ i, v (c i) := Finset.sum_le_sum fun i _ => hb i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · rw [one_mul]

/-- The local norm of a family is a measurable function of the absolute value. -/
theorem measurable_locNorm {ι : Type*} [Fintype ι] (c : ι → K) :
    Measurable fun v => locNorm (R.abv v) c := by
  unfold locNorm
  exact Measurable.ite R.measurableSet_arch
    (Finset.measurable_fun_sum _ fun i _ => R.measurable_abv (c i))
    (Measurable.iSup fun i => R.measurable_abv (c i))

/-- The logarithm of the largest local norm of a finite family of families, not all `0`, is
integrable. -/
theorem integrable_log_iSup_locNorm {τ ι : Type*} [Finite τ] [Fintype ι] {c : τ → ι → K}
    (hc : c ≠ 0) : Integrable (fun v => Real.log (⨆ s, locNorm (R.abv v) (c s))) R.ν := by
  classical
  have hx : (fun p : τ × ι => c p.1 p.2) ≠ 0 := fun h =>
    hc (funext fun s => funext fun i => congrFun h (s, i))
  have hint := (R.height_eq hx).1
  have hcard : (1 : ℝ) ≤ Fintype.card ι := by
    obtain ⟨p, -⟩ := Function.ne_iff.1 hx
    exact_mod_cast Fintype.card_pos_iff.2 ⟨p.2⟩
  have hmeas : Measurable fun v => Real.log (⨆ s, locNorm (R.abv v) (c s)) :=
    Real.measurable_log.comp (Measurable.iSup fun s => measurable_locNorm R (c s))
  have hind : Integrable (R.arch.indicator fun _ => Real.log (Fintype.card ι)) R.ν :=
    (integrable_indicator_iff R.measurableSet_arch).2
      (integrableOn_const R.measure_arch_lt_top.ne)
  refine Integrable.mono' (hint.abs.add hind) hmeas.aestronglyMeasurable (.of_forall fun v => ?_)
  have hpos := PlaneLift.supNorm_pos (R.abv v) hx
  have hN : (0 : ℝ) < if 1 < R.abv v 2 then (Fintype.card ι : ℝ) else 1 := by
    split_ifs
    exacts [lt_of_lt_of_le one_pos hcard, one_pos]
  have hlow : PlaneLift.supNorm (R.abv v) (fun p : τ × ι => c p.1 p.2) ≤
      ⨆ s, locNorm (R.abv v) (c s) :=
    Real.iSup_le (fun p => (abv_le_locNorm _ (c p.1) p.2).trans
      (le_ciSup (Finite.bddAbove_range fun s => locNorm (R.abv v) (c s)) p.1))
      (Real.iSup_nonneg fun _ => locNorm_nonneg _ _)
  have hup : (⨆ s, locNorm (R.abv v) (c s)) ≤ (if 1 < R.abv v 2 then (Fintype.card ι : ℝ) else 1) *
      PlaneLift.supNorm (R.abv v) (fun p : τ × ι => c p.1 p.2) :=
    Real.iSup_le (fun s => (locNorm_le_card_mul _ (c s)).trans
      (mul_le_mul_of_nonneg_left (Real.iSup_le
        (fun i => PlaneLift.le_supNorm (R.abv v) (fun p : τ × ι => c p.1 p.2) (s, i)) hpos.le)
        hN.le)) (mul_nonneg hN.le hpos.le)
  have h1 := Real.log_le_log hpos hlow
  have h2 := Real.log_le_log (hpos.trans_le hlow) hup
  rw [Real.log_mul hN.ne' hpos.ne'] at h2
  have h3 : Real.log (if 1 < R.abv v 2 then (Fintype.card ι : ℝ) else 1) =
      R.arch.indicator (fun _ => Real.log (Fintype.card ι)) v := by
    by_cases hv : 1 < R.abv v 2
    · rw [ite_eq_left hv, Set.indicator_of_mem (show v ∈ R.arch from hv)]
    · rw [ite_eq_right hv, Set.indicator_of_notMem (show v ∉ R.arch from hv), Real.log_one]
  rw [Real.norm_eq_abs, Pi.add_apply, ← h3]
  have h4 : 0 ≤ Real.log (if 1 < R.abv v 2 then (Fintype.card ι : ℝ) else 1) := by
    split_ifs
    exacts [Real.log_nonneg hcard, Real.log_one.ge]
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (Real.log (PlaneLift.supNorm (R.abv v) fun p : τ × ι => c p.1 p.2))]
  · linarith [le_abs_self (Real.log (PlaneLift.supNorm (R.abv v) fun p : τ × ι => c p.1 p.2))]

/-- The integrand of the cost of a finite family of polynomials, not all `0`, is integrable. -/
theorem integrable_log_iSup_polyNorm {σ τ : Type*} [Finite τ] {G : τ → MvPolynomial σ K}
    (hG : G ≠ 0) : Integrable (fun v => Real.log (⨆ s, polyNorm (R.abv v) (G s))) R.ν := by
  classical
  have := Fintype.ofFinite τ
  let S : Finset (σ →₀ ℕ) := Finset.univ.biUnion fun s => (G s).support
  have hS : ∀ s, (G s).support ⊆ S := fun s =>
    Finset.subset_biUnion_of_mem (fun s => (G s).support) (Finset.mem_univ s)
  have hc : (fun s (a : S) => (G s).coeff a) ≠ 0 := by
    obtain ⟨s, hs⟩ := Function.ne_iff.1 hG
    obtain ⟨a, ha⟩ := MvPolynomial.ne_zero_iff.1 hs
    exact Function.ne_iff.2 ⟨s, Function.ne_iff.2
      ⟨⟨a, hS s (MvPolynomial.mem_support_iff.2 ha)⟩, ha⟩⟩
  refine (integrable_log_iSup_locNorm R hc).congr (.of_forall fun v => ?_)
  exact congrArg Real.log (congrArg iSup (funext fun s => (polyNorm_eq_locNorm _ _ (hS s)).symm))

/-- The largest local norm of a finite family of polynomials is positive if one of them is not
`0`. -/
theorem iSup_polyNorm_pos (v : AbsoluteValue K ℝ) {σ τ : Type*} [Finite τ]
    {G : τ → MvPolynomial σ K} {s : τ} (hs : G s ≠ 0) : 0 < ⨆ s, polyNorm v (G s) :=
  (polyNorm_pos v hs).trans_le (le_ciSup (Finite.bddAbove_range fun s => polyNorm v (G s)) s)

/-- The cost of a family of constants is the height of the family. -/
theorem polyCost_C {σ τ : Type*} [Finite τ] {a : τ → K} (ha : a ≠ 0) :
    polyCost R (fun s => (MvPolynomial.C (a s) : MvPolynomial σ K)) = H.height a := by
  unfold polyCost
  simp only [polyNorm_C]
  exact (R.height_eq ha).2.symm

/-- The cost of a subfamily, or of a family with repetitions, is at most the cost of the family. -/
theorem polyCost_comp_le {σ τ τ' : Type*} [Finite τ] (G : τ → MvPolynomial σ K) (g : τ' → τ)
    (h : ∃ s, G (g s) ≠ 0) : polyCost R (fun s => G (g s)) ≤ polyCost R G := by
  classical
  obtain ⟨s₀, hs₀⟩ := h
  have hG : G ≠ 0 := fun h0 => hs₀ (congrFun h0 (g s₀))
  have hbdd : ∀ v : R.Ω, BddAbove (Set.range fun s => polyNorm (R.abv v) (G (g s))) := fun v =>
    BddAbove.mono (Set.range_comp_subset_range g fun t => polyNorm (R.abv v) (G t))
      (Finite.bddAbove_range fun t => polyNorm (R.abv v) (G t))
  have hpos : ∀ v : R.Ω, 0 < ⨆ s, polyNorm (R.abv v) (G (g s)) := fun v =>
    (polyNorm_pos _ hs₀).trans_le (le_ciSup (hbdd v) s₀)
  have hle : ∀ v : R.Ω, (⨆ s, polyNorm (R.abv v) (G (g s))) ≤ ⨆ t, polyNorm (R.abv v) (G t) :=
    fun v => Real.iSup_le (fun s =>
      le_ciSup (Finite.bddAbove_range fun t => polyNorm (R.abv v) (G t)) (g s))
      (Real.iSup_nonneg fun _ => locNorm_nonneg _ _)
  have heq : ∀ v : R.Ω, (⨆ s, polyNorm (R.abv v) (G (g s))) =
      ⨆ t : Set.range g, polyNorm (R.abv v) (G t) := fun v =>
    le_antisymm
      (Real.iSup_le (fun s => le_ciSup
        (Finite.bddAbove_range fun t : Set.range g => polyNorm (R.abv v) (G t)) ⟨g s, s, rfl⟩)
        (Real.iSup_nonneg fun _ => locNorm_nonneg _ _))
      (Real.iSup_le (fun t => by
        obtain ⟨s, hs⟩ := t.2
        rw [← hs]
        exact le_ciSup (hbdd v) s) (Real.iSup_nonneg fun _ => locNorm_nonneg _ _))
  have hint : Integrable (fun v => Real.log (⨆ s, polyNorm (R.abv v) (G (g s)))) R.ν := by
    simp only [heq]
    exact integrable_log_iSup_polyNorm R (G := fun t : Set.range g => G t)
      (Function.ne_iff.2 ⟨⟨g s₀, s₀, rfl⟩, hs₀⟩)
  exact integral_mono hint (integrable_log_iSup_polyNorm R hG) fun v =>
    Real.log_le_log (hpos v) (hle v)

/-- The cost of the family of all products is at most the sum of the costs. -/
theorem polyCost_mul_le {σ τ τ' : Type*} [Finite τ] [Finite τ'] {G : τ → MvPolynomial σ K}
    {G' : τ' → MvPolynomial σ K} (hG : G ≠ 0) (hG' : G' ≠ 0) :
    polyCost R (fun p : τ × τ' => G p.1 * G' p.2) ≤ polyCost R G + polyCost R G' := by
  obtain ⟨s₀, hs₀⟩ := Function.ne_iff.1 hG
  obtain ⟨t₀, ht₀⟩ := Function.ne_iff.1 hG'
  have hGG : (fun p : τ × τ' => G p.1 * G' p.2) ≠ 0 :=
    Function.ne_iff.2 ⟨(s₀, t₀), mul_ne_zero hs₀ ht₀⟩
  unfold polyCost
  rw [← integral_add (integrable_log_iSup_polyNorm R hG) (integrable_log_iSup_polyNorm R hG')]
  refine integral_mono (integrable_log_iSup_polyNorm R hGG)
    ((integrable_log_iSup_polyNorm R hG).add (integrable_log_iSup_polyNorm R hG')) fun v => ?_
  have h1 := iSup_polyNorm_pos (R.abv v) hs₀
  have h2 := iSup_polyNorm_pos (R.abv v) ht₀
  change _ ≤ Real.log _ + Real.log _
  rw [← Real.log_mul h1.ne' h2.ne']
  refine Real.log_le_log (iSup_polyNorm_pos (R.abv v) (G := fun p : τ × τ' => G p.1 * G' p.2)
    (s := (s₀, t₀)) (mul_ne_zero hs₀ ht₀)) (Real.iSup_le (fun p => ?_) (mul_nonneg h1.le h2.le))
  exact (polyNorm_mul_le R v _ _).trans (mul_le_mul
    (le_ciSup (Finite.bddAbove_range fun s => polyNorm (R.abv v) (G s)) p.1)
    (le_ciSup (Finite.bddAbove_range fun s => polyNorm (R.abv v) (G' s)) p.2)
    (locNorm_nonneg _ _) h1.le)

/-- The cost of the family of all sums of two members is at most the cost plus `ht 2`
(which is `ρ log 2`). -/
theorem polyCost_add_le {σ τ : Type*} [Finite τ] (G : τ → MvPolynomial σ K)
    (h : ∃ s t, G s + G t ≠ 0) :
    polyCost R (fun p : τ × τ => G p.1 + G p.2) ≤ polyCost R G + H.ht 2 := by
  obtain ⟨s₀, t₀, h0⟩ := h
  have hG : G ≠ 0 := fun hz => h0 (by rw [hz]; simp)
  obtain ⟨s₁, hs₁⟩ := Function.ne_iff.1 hG
  have hGG : (fun p : τ × τ => G p.1 + G p.2) ≠ 0 := Function.ne_iff.2 ⟨(s₀, t₀), h0⟩
  have harch : Integrable (R.arch.indicator fun _ => Real.log 2) R.ν :=
    (integrable_indicator_iff R.measurableSet_arch).2
      (integrableOn_const R.measure_arch_lt_top.ne)
  have h2 : ∫ v, R.arch.indicator (fun _ => Real.log 2) v ∂R.ν = H.ht 2 := by
    rw [integral_indicator_const _ R.measurableSet_arch, R.measureReal_arch, GVFHeight.rho,
      smul_eq_mul, div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne']
  unfold polyCost
  rw [← h2, ← integral_add (integrable_log_iSup_polyNorm R hG) harch]
  refine integral_mono (integrable_log_iSup_polyNorm R hGG)
    ((integrable_log_iSup_polyNorm R hG).add harch) fun v => ?_
  have h1 := iSup_polyNorm_pos (R.abv v) hs₁
  have hN : (0 : ℝ) ≤ if 1 < R.abv v 2 then 2 else 1 := by
    split_ifs <;> norm_num
  have hle : (⨆ p : τ × τ, polyNorm (R.abv v) (G p.1 + G p.2)) ≤
      (if 1 < R.abv v 2 then 2 else 1) * ⨆ s, polyNorm (R.abv v) (G s) :=
    Real.iSup_le (fun p => (polyNorm_add_le R v _ _).trans (mul_le_mul_of_nonneg_left
      (max_le (le_ciSup (Finite.bddAbove_range fun s => polyNorm (R.abv v) (G s)) p.1)
        (le_ciSup (Finite.bddAbove_range fun s => polyNorm (R.abv v) (G s)) p.2)) hN))
      (mul_nonneg hN h1.le)
  refine (Real.log_le_log (iSup_polyNorm_pos (R.abv v) (G := fun p : τ × τ => G p.1 + G p.2)
    (s := (s₀, t₀)) h0) hle).trans_eq ?_
  change _ = Real.log _ + R.arch.indicator (fun _ => Real.log 2) v
  by_cases hv : 1 < R.abv v 2
  · rw [ite_eq_left hv, Real.log_mul two_ne_zero h1.ne',
      Set.indicator_of_mem (show v ∈ R.arch from hv), add_comm]
  · rw [ite_eq_right hv, one_mul, Set.indicator_of_notMem (show v ∉ R.arch from hv), add_zero]

/-- The cost of the family of the variables is `0`. -/
theorem polyCost_X (σ : Type*) :
    polyCost R (fun i : σ => (MvPolynomial.X i : MvPolynomial σ K)) = 0 := by
  unfold polyCost
  simp only [polyNorm_X]
  rcases isEmpty_or_nonempty σ with h | h
  · simp
  · simp [ciSup_const]

/-- The absolute value of a determinant is at most the product of the local norms of the rows. -/
theorem abv_det_le (v : R.Ω) {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n K) :
    R.abv v M.det ≤ ∏ i, locNorm (R.abv v) (M i) := by
  have hterm : ∀ σ : Equiv.Perm n, R.abv v (Equiv.Perm.sign σ • ∏ i, M.transpose (σ i) i) =
      ∏ i, R.abv v (M i (σ i)) := fun σ => by
    rw [← (R.abv v).map_prod]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [← Matrix.det_transpose, Matrix.det_apply]
  by_cases hv : 1 < R.abv v 2
  · refine ((R.abv v).sum_le _ _).trans ?_
    simp only [hterm, locNorm, ite_eq_left hv]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ,
      ← Finset.sum_image (f := fun k : n → n => ∏ i, R.abv v (M i (k i))) (s := Finset.univ)
        (g := fun σ : Equiv.Perm n => (σ : n → n)) fun x _ y _ h => DFunLike.coe_injective h]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ =>
      Finset.prod_nonneg fun _ _ => (R.abv v).nonneg _
  · refine abv_sum_le_of_isNonarchimedean (R.isNonarchimedean_of_notMem_arch hv) _ _
      (Finset.prod_nonneg fun _ _ => locNorm_nonneg _ _) fun σ _ => ?_
    rw [hterm]
    exact Finset.prod_le_prod₀ (fun _ _ => (R.abv v).nonneg _) fun i _ => abv_le_locNorm _ _ _

/-- The minor of a product `Θ * Y` with the rows `g 0, …, g (r - 1)` is the sum over all choices of
one column `k t` of `Θ` for every `t`: the product of the entries of `Θ` times the minor of `Y`
with the rows `k t`. -/
theorem minors_mul_eq_sum_pi {ι ρ : Type*} [Fintype ι] {r : ℕ}
    (Θ : Matrix ρ ι K) (Y : Matrix ι (Fin r) K) (g : Fin r → ρ) :
    minors (Θ * Y) g = ∑ k : Fin r → ι, (∏ t, Θ (g t) (k t)) * minors Y k := by
  have hrows : ((Θ * Y).submatrix g id : Matrix (Fin r) (Fin r) K) =
      fun t => ∑ j, Θ (g t) j • Y j := by
    funext t
    ext s
    simp [Matrix.mul_apply]
  have hsum := (Matrix.detRowAlternating (R := K) (n := Fin r)).toMultilinearMap.map_sum
    fun t j => Θ (g t) j • (Y j : Fin r → K)
  simp only [AlternatingMap.coe_multilinearMap, MultilinearMap.map_smul_univ] at hsum
  rw [minors, hrows]
  exact hsum

/-- A sum of products of entries of families `c t` with coefficients `b k` is at most the product
of the local norms of the `c t` times the largest absolute value of the `b k`. -/
theorem abv_sum_prod_mul_le (v : R.Ω) {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    (c : n → ι → K) (b : (n → ι) → K) :
    R.abv v (∑ k : n → ι, (∏ t, c t (k t)) * b k) ≤
      (∏ t, locNorm (R.abv v) (c t)) * ⨆ k, R.abv v (b k) := by
  have hb : ∀ k, R.abv v (b k) ≤ ⨆ k, R.abv v (b k) := fun k =>
    le_ciSup (Finite.bddAbove_range fun k => R.abv v (b k)) k
  have hb0 : 0 ≤ ⨆ k, R.abv v (b k) := Real.iSup_nonneg fun _ => (R.abv v).nonneg _
  have hterm : ∀ k : n → ι, R.abv v ((∏ t, c t (k t)) * b k) ≤
      (∏ t, R.abv v (c t (k t))) * ⨆ k, R.abv v (b k) := fun k => by
    rw [map_mul, (R.abv v).map_prod]
    exact mul_le_mul_of_nonneg_left (hb k) (Finset.prod_nonneg fun _ _ => (R.abv v).nonneg _)
  by_cases hv : 1 < R.abv v 2
  · calc R.abv v (∑ k : n → ι, (∏ t, c t (k t)) * b k)
        ≤ ∑ k : n → ι, R.abv v ((∏ t, c t (k t)) * b k) := (R.abv v).sum_le _ _
      _ ≤ ∑ k : n → ι, (∏ t, R.abv v (c t (k t))) * ⨆ k, R.abv v (b k) :=
        Finset.sum_le_sum fun k _ => hterm k
      _ = _ := by
        rw [← Finset.sum_mul]
        simp only [locNorm, ite_eq_left hv]
        rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  · refine abv_sum_le_of_isNonarchimedean (R.isNonarchimedean_of_notMem_arch hv) _ _
      (mul_nonneg (Finset.prod_nonneg fun _ _ => locNorm_nonneg _ _) hb0) fun k _ =>
        (hterm k).trans ?_
    exact mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun _ _ => (R.abv v).nonneg _)
      fun t _ => abv_le_locNorm _ _ _) hb0

/-- The local norm of a row of the identity matrix is `1`. -/
theorem locNorm_one_row (v : AbsoluteValue K ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    locNorm v ((1 : Matrix ι ι K) i) = 1 := by
  unfold locNorm
  split_ifs
  · simp [Matrix.one_apply, apply_ite v]
  · refine le_antisymm (Real.iSup_le (fun j => ?_) zero_le_one) ?_
    · by_cases h : i = j <;> simp [Matrix.one_apply, h]
    · refine le_of_eq_of_le ?_
        (le_ciSup (Finite.bddAbove_range fun j => v ((1 : Matrix ι ι K) i j)) i)
      simp

/-- **Proposition 2.** For a subspace `U` of `K ^ ι` and a matrix `Θ ≠ 0`:
`h(U ∩ ker Θ) + h(Θ U) ≤ h(U) + dim (Θ U) * cost Θ`, for the Plücker heights. -/
theorem subHeight_ker_add_subHeight_map_le_cost {ι κ : Type*} [Fintype ι] [Finite κ]
    (U : Submodule K (ι → K)) (Θ : Matrix κ ι K) (hΘ : Θ ≠ 0) :
    H.subHeight (U ⊓ LinearMap.ker Θ.mulVecLin) + H.subHeight (U.map Θ.mulVecLin) ≤
      H.subHeight U + Module.finrank K (U.map Θ.mulVecLin) * matCost R Θ := by
  classical
  -- the matrices of the two parts of the basis, and the matrix of the whole basis
  obtain ⟨u₀, u₁, ⟨hi₀, hs₀⟩, ⟨hi₁, hs₁⟩, hi, hs⟩ := exists_basis_ker_map Θ.mulVecLin U
  let E₀ := Matrix.of fun i j => u₀ j i
  let E₁ := Matrix.of fun i j => u₁ j i
  let E := (Matrix.fromCols E₀ E₁).submatrix id finSumFinEquiv.symm
  have hE : E.col = Sum.elim u₀ u₁ ∘ finSumFinEquiv.symm := by
    ext j i
    change Matrix.fromCols E₀ E₁ i (finSumFinEquiv.symm j) =
      Sum.elim u₀ u₁ (finSumFinEquiv.symm j) i
    rcases finSumFinEquiv.symm j with j | j <;> rfl
  have hiE : LinearIndependent K E.col := by
    rw [hE]
    exact hi.comp _ finSumFinEquiv.symm.injective
  have hsE : Submodule.span K (Set.range E.col) = U := by
    rw [hE, finSumFinEquiv.symm.surjective.range_comp, hs]
  have hE₀ : Θ * E₀ = 0 := by
    ext i j
    have h1 : u₀ j ∈ U ⊓ LinearMap.ker Θ.mulVecLin :=
      hs₀ ▸ Submodule.subset_span (Set.mem_range_self j)
    exact congrFun (LinearMap.mem_ker.1 h1.2) i
  -- the three Plücker heights
  have e₀ : H.subHeight (U ⊓ LinearMap.ker Θ.mulVecLin) = H.plucker E₀ :=
    (congrArg H.subHeight hs₀).symm.trans (H.subHeight_eq_plucker E₀ hi₀)
  have e₁ : H.subHeight (U.map Θ.mulVecLin) = H.plucker (Θ * E₁) :=
    (congrArg H.subHeight hs₁).symm.trans (H.subHeight_eq_plucker (Θ * E₁) hi₁)
  have e₂ : H.subHeight U = H.plucker E :=
    (congrArg H.subHeight hsE).symm.trans (H.subHeight_eq_plucker E hiE)
  -- the three heights as integrals
  have hm₀ := GVFHeight.minors_ne_zero (Y := E₀) hi₀
  have hm₁ := GVFHeight.minors_ne_zero (Y := Θ * E₁) hi₁
  have hm := GVFHeight.minors_ne_zero (Y := E) hiE
  obtain ⟨f₀, hf₀⟩ := Function.ne_iff.1 hm₀
  obtain ⟨f₁, hf₁⟩ := Function.ne_iff.1 hm₁
  have hne : (fun f : (Fin _ → ι) × (Fin _ → κ) => minors E₀ f.1 * minors (Θ * E₁) f.2) ≠ 0 :=
    Function.ne_iff.2 ⟨(f₀, f₁), mul_ne_zero hf₀ hf₁⟩
  obtain ⟨hI1, hE1⟩ := R.height_eq hne
  obtain ⟨hI2, hE2⟩ := R.height_eq hm
  have hI3 : Integrable (fun v => Real.log (matNorm (R.abv v) Θ)) R.ν :=
    integrable_log_iSup_locNorm R (c := Θ) hΘ
  rw [e₀, e₁, e₂, GVFHeight.plucker, GVFHeight.plucker, GVFHeight.plucker,
    ← H.height_prod hm₀ hm₁, hE1, hE2, matCost, ← integral_const_mul,
    ← integral_add hI2 (hI3.const_mul _)]
  refine integral_mono hI1 (hI2.add (hI3.const_mul _)) fun v => ?_
  -- the estimate at one absolute value
  have hM : 0 < matNorm (R.abv v) Θ := by
    obtain ⟨b, hb⟩ := Function.ne_iff.1 hΘ
    obtain ⟨i, hbi⟩ := Function.ne_iff.1 hb
    exact ((R.abv v).pos hbi).trans_le ((abv_le_locNorm _ (Θ b) i).trans
      (le_ciSup (Finite.bddAbove_range fun b => locNorm (R.abv v) (Θ b)) b))
  have hY := PlaneLift.supNorm_pos (R.abv v) hm
  change _ ≤ Real.log _ + _ * Real.log (matNorm (R.abv v) Θ)
  rw [← Real.log_pow, ← Real.log_mul hY.ne' (pow_pos hM _).ne']
  refine Real.log_le_log (PlaneLift.supNorm_pos (R.abv v) hne)
    (Real.iSup_le (fun f => ?_) (mul_nonneg hY.le (pow_pos hM _).le))
  beta_reduce
  rw [← minors_fromRows_one_mul Θ E₀ E₁ hE₀ f.1 f.2, minors_mul_eq_sum_pi, mul_comm]
  refine (abv_sum_prod_mul_le R v _ _).trans (mul_le_mul_of_nonneg_right ?_ hY.le)
  rw [← Equiv.prod_comp finSumFinEquiv, Fintype.prod_sum_type]
  simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.map_inl, Sum.map_inr]
  have h1 : ∀ x, locNorm (R.abv v) (Matrix.fromRows (1 : Matrix ι ι K) Θ (Sum.inl (f.1 x))) = 1 :=
    fun x => locNorm_one_row (R.abv v) (f.1 x)
  rw [Finset.prod_congr rfl fun x _ => h1 x, Finset.prod_const_one, one_mul]
  refine (Finset.prod_le_prod₀ (fun _ _ => locNorm_nonneg _ _) fun x _ =>
    le_ciSup (Finite.bddAbove_range fun b => locNorm (R.abv v) (Θ b)) (f.2 x)).trans_eq ?_
  simp [matNorm]

end P0102.BigLift
