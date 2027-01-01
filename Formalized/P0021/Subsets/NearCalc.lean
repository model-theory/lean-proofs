module

public import Formalized.P0021.Subsets.SameType
import Mathlib.Algebra.BigOperators.Field
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-!
# Rules for elements that are infinitely near to each other

Let `K` be a valued field and `E` a subfield. The elements of `K` that are infinitely near to zero
over `E` form the maximal ideal of the valuation ring `P0021.coarse E`. This file has the rules for
sums, products and quotients, and two theorems on algebraic elements.

* `P0021.eq_of_near`: let `a` be a point with coordinates in `E'`, and let `a'` be infinitely near
  to `a` over `E'`, with the same rank over the subfield `E`. Two elements that are algebraic over
  `E` and `a'` and infinitely near to the same element of `E'` are equal.
* `P0021.exists_near_of_isAlgebraic`: let `k` be a subfield of `K` such that every element of `k` in
  `coarse E'` is infinitely near over `E'` to an element of the algebraically closed field `E`. Then
  the elements that are algebraic over `k` have the same property.
-/

@[expose] public section

open Set FirstOrder FieldClosure TauCeti

universe u

namespace P0021

variable {K : Type u} [Field K] [ValuedField K] {E E' : Subfield K} {x y z x' y' : K}

/-! ### Sums, products and quotients -/

theorem Near.add (h : Near E x y) (h' : Near E x' y') : Near E (x + x') (y + y') :=
  fun e he he₀ => by
    rw [add_sub_add_comm]
    exact v.map_add_lt (h e he he₀) (h' e he he₀)

theorem Near.neg (h : Near E x y) : Near E (-x) (-y) := fun e he he₀ => by
  rw [neg_sub_neg]
  exact h.symm e he he₀

theorem Near.sub (h : Near E x y) (h' : Near E x' y') : Near E (x - x') (y - y') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add h'.neg

theorem near_iff_sub : Near E x y ↔ Near E (x - y) 0 := by
  rw [near_iff, near_iff, sub_zero]

theorem near_zero_iff : Near E x 0 ↔ (coarse E).valuation x < 1 := by
  rw [near_iff, sub_zero]

theorem mem_coarse_iff : x ∈ coarse E ↔ (coarse E).valuation x ≤ 1 :=
  ((coarse E).valuation_le_one_iff x).symm

theorem Near.zero_mul (h : Near E x 0) (hy : y ∈ coarse E) : Near E (x * y) 0 := by
  rw [near_zero_iff, map_mul]
  rw [near_zero_iff] at h
  exact mul_lt_one_of_lt_of_le h (mem_coarse_iff.1 hy)

theorem Near.mul_zero (h : Near E x 0) (hy : y ∈ coarse E) : Near E (y * x) 0 := by
  rw [mul_comm]
  exact h.zero_mul hy

theorem Near.mul (h : Near E x y) (h' : Near E x' y') (hy : y ∈ coarse E) (hy' : y' ∈ coarse E) :
    Near E (x * x') (y * y') := by
  rw [near_iff_sub] at h h' ⊢
  have h₁ : x' ∈ coarse E := (near_iff_sub.2 h').mem_coarse hy'
  have h₂ : x * x' - y * y' = (x - y) * x' + y * (x' - y') := by ring
  rw [h₂]
  simpa using (h.zero_mul h₁).add (h'.mul_zero hy)

theorem Near.pow (h : Near E x y) (hy : y ∈ coarse E) (n : ℕ) : Near E (x ^ n) (y ^ n) := by
  induction n with
  | zero => simpa using Near.refl 1
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul h (pow_mem hy n) hy

/-- A product that is infinitely near to zero has a factor that is infinitely near to zero. -/
theorem near_zero_of_mul (h : Near E (x * y) 0) : Near E x 0 ∨ Near E y 0 := by
  rw [near_zero_iff, map_mul] at h
  rw [near_zero_iff, near_zero_iff]
  by_contra! h'
  exact h.not_ge (one_le_mul_of_one_le_of_one_le h'.1 h'.2)

theorem inv_mem_coarse (h : ¬ Near E x 0) : x⁻¹ ∈ coarse E := by
  rw [near_zero_iff, not_lt] at h
  rw [mem_coarse_iff, map_inv₀]
  exact inv_le_one_of_one_le₀ h

theorem not_near_zero (hx : x ∈ E) (h : x ≠ 0) : ¬ Near E x 0 := fun h' =>
  h (h'.eq hx E.zero_mem)

theorem ne_zero_of_not_near (h : ¬ Near E x 0) : x ≠ 0 := by
  rintro rfl
  exact h (Near.refl 0)

theorem Near.not_near_zero (h : Near E x y) (hy : ¬ Near E y 0) : ¬ Near E x 0 := fun h' =>
  hy (h.symm.trans h')

theorem Near.inv (h : Near E x y) (hy : ¬ Near E y 0) : Near E x⁻¹ y⁻¹ := by
  have hx := h.not_near_zero hy
  have h₁ : x⁻¹ - y⁻¹ = -((x - y) * (x⁻¹ * y⁻¹)) := by
    have := ne_zero_of_not_near hx
    have := ne_zero_of_not_near hy
    field_simp
    ring
  rw [near_iff_sub, h₁, ← neg_zero]
  exact ((near_iff_sub.1 h).zero_mul (mul_mem (inv_mem_coarse hx) (inv_mem_coarse hy))).neg

theorem Near.div (h : Near E x y) (h' : Near E x' y') (hy : y ∈ coarse E) (hy' : ¬ Near E y' 0) :
    Near E (x / x') (y / y') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact h.mul (h'.inv hy') hy (inv_mem_coarse hy')

/-- If a power of `x` is infinitely near to zero, then `x` is infinitely near to zero. -/
theorem near_zero_of_pow {n : ℕ} (h : Near E (x ^ n) 0) : Near E x 0 := by
  rw [near_zero_iff, map_pow] at h
  rw [near_zero_iff]
  by_contra! h'
  exact h.not_ge (one_le_pow₀ h')

/-! ### Algebraic elements that are infinitely near to the same element -/

/-- **Uniqueness of near algebraic elements.** Let `a` be a point with coordinates in `E'`, and let
`a'` be infinitely near to `a` over `E'` such that the rank of `a'` over the subfield `E` is not
larger than the rank of `a`. If `b'` and `b''` are algebraic over `E` and `a'` and infinitely near
to the same element `b` of `E'`, then `b' = b''`. -/
theorem eq_of_near (hE : E ≤ E') {α : Type} [Finite α] {a a' : α → K} (ha : ∀ i, a i ∈ E')
    (h : ∀ i, Near E' (a' i) (a i)) (hr : (fcl K).rk E (range a') ≤ (fcl K).rk E (range a))
    {b b' b'' : K} (hb : b ∈ E') (hb' : Near E' b' b) (hb'' : Near E' b'' b)
    (h₁ : b' ∈ fcl K (E ∪ range a')) (h₂ : b'' ∈ fcl K (E ∪ range a')) : b' = b'' := by
  have hK := isPregeometry_fcl K
  let c : α ⊕ Bool → K := Sum.elim a fun _ => b
  let c' : α ⊕ Bool → K := Sum.elim a' fun i => bif i then b' else b''
  have h₃ : ideal E c' = ideal E c := by
    refine ideal_eq_of_near hE (a := c) ?_ ?_ ?_
    · rintro (i | i)
      exacts [ha i, hb]
    · rintro (i | _ | _)
      exacts [h i, hb'', hb']
    · refine (hK.rk_mono (finite_range _) ?_).trans (hr.trans (hK.rk_mono (finite_range _) ?_))
      · rintro _ ⟨i | _ | _, rfl⟩
        exacts [(fcl K).le_closure _ (.inr ⟨i, rfl⟩), h₂, h₁]
      · rintro _ ⟨i, rfl⟩
        exact (fcl K).le_closure _ (.inr ⟨.inl i, rfl⟩)
  have h₄ : (MvPolynomial.X (.inr true) - MvPolynomial.X (.inr false) :
      MvPolynomial (α ⊕ Bool) E) ∈ ideal E c := by
    rw [mem_ideal, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    exact sub_self _
  rw [← h₃, mem_ideal, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_X] at h₄
  exact sub_eq_zero.1 h₄

/-! ### Polynomials over a subfield with small residues -/

theorem Near.sum {ι : Type*} (s : Finset ι) {f g : ι → K} (h : ∀ i ∈ s, Near E (f i) (g i)) :
    Near E (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Near.refl 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- The values of a polynomial over a subfield of `E'` at infinitely near elements are infinitely
near. -/
theorem near_polynomial_aeval (hE : E ≤ E') (h : Near E' x y) (hy : y ∈ coarse E')
    (H : Polynomial E) : Near E' (Polynomial.aeval x H) (Polynomial.aeval y H) := by
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range]
  refine Near.sum _ fun i _ => ?_
  rw [Algebra.smul_def, Algebra.smul_def]
  exact (Near.refl _).mul (h.pow hy i) (mem_coarse_of_mem (hE (H.coeff i).2)) (pow_mem hy i)

/-- Let `k` be a subfield of `K` such that every element of `k` in `coarse E'` is infinitely near to
an element of `E`. For every nonzero polynomial `H` over `k` there are a nonzero constant `c` in `k`
and a nonzero polynomial `H₀` over `E` such that the values of `c⁻¹ * H` and of `H₀` are infinitely
near for all arguments in `coarse E'`. -/
theorem exists_normalization {k : Subfield K} (hE : E ≤ E')
    (hk : ∀ z ∈ k, z ∈ coarse E' → ∃ e ∈ E, Near E' z e) {H : Polynomial k} (hH : H ≠ 0) :
    ∃ c ∈ k, c ≠ 0 ∧ ∃ H₀ : Polynomial E, H₀ ≠ 0 ∧ ∀ a ∈ coarse E',
      Near E' (Polynomial.aeval a H / c) (Polynomial.aeval a H₀) := by
  -- divide by a coefficient with the largest value
  obtain ⟨i₀, hi₀, hmax⟩ := H.support.exists_max_image
    (fun i => (coarse E').valuation (H.coeff i : K)) (Polynomial.support_nonempty.2 hH)
  have hc : (H.coeff i₀ : K) ≠ 0 := by
    simpa using Polynomial.mem_support_iff.1 hi₀
  have hco (i) : ∃ e ∈ E, Near E' ((H.coeff i : K) / H.coeff i₀) e := by
    refine hk _ (k.div_mem (H.coeff i).2 (H.coeff i₀).2) ?_
    rw [mem_coarse_iff, map_div₀]
    by_cases hi : i ∈ H.support
    · exact div_le_one_of_le₀ (hmax i hi) zero_le
    · rw [Polynomial.notMem_support_iff.1 hi]
      simp
  choose e heE he using hco
  let H₀ : Polynomial E := ∑ i ∈ H.support, Polynomial.monomial i ⟨e i, heE i⟩
  have hcoeff (i) (hi : i ∈ H.support) : H₀.coeff i = ⟨e i, heE i⟩ := by
    simp only [H₀, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single_of_mem i hi fun l _ hl => Polynomial.coeff_monomial_of_ne _ hl.symm,
      Polynomial.coeff_monomial_same]
  refine ⟨H.coeff i₀, (H.coeff i₀).2, hc, H₀, fun h => ?_, fun a ha => ?_⟩
  · have h₁ := hcoeff i₀ hi₀
    rw [h, Polynomial.coeff_zero] at h₁
    have h₂ := he i₀
    rw [← show (0 : K) = e i₀ from congrArg Subtype.val h₁, div_self hc] at h₂
    exact not_near_zero E'.one_mem one_ne_zero h₂
  · have h₁ : Polynomial.aeval a H / (H.coeff i₀ : K) =
        ∑ i ∈ H.support, (H.coeff i : K) / H.coeff i₀ * a ^ i := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => mul_div_right_comm _ _ _
    have h₂ : Polynomial.aeval a H₀ = ∑ i ∈ H.support, e i * a ^ i := by
      simp only [H₀, map_sum, Polynomial.aeval_monomial]
      rfl
    rw [h₁, h₂]
    exact Near.sum _ fun i _ => (he i).mul (Near.refl _) (mem_coarse_of_mem (hE (heE i)))
      (pow_mem ha i)

/-- Let `k` be a subfield of `K` such that every element of `k` in `coarse E'` is infinitely near to
an element of the algebraically closed field `E`. Then every element of `coarse E'` that is
algebraic over `k` is infinitely near to an element of `E`. -/
theorem exists_near_of_isAlgebraic {k : Subfield K} [IsAlgClosed E] (hE : E ≤ E')
    (hk : ∀ z ∈ k, z ∈ coarse E' → ∃ e ∈ E, Near E' z e) {u : K} (hu : IsAlgebraic k u)
    (hu' : u ∈ coarse E') : ∃ e ∈ E, Near E' u e := by
  obtain ⟨H, hH, hHu⟩ := hu
  obtain ⟨c, -, hc, H₀, hH₀, h⟩ := exists_normalization hE hk hH
  have h₁ := h u hu'
  rw [hHu, zero_div] at h₁
  -- the residue of `u` is a root of a polynomial over `E`
  let r : E →+* IsLocalRing.ResidueField (coarse E') :=
    (IsLocalRing.residue (coarse E')).comp (inclCoarse hE)
  have h₂ : (H₀.map r).IsRoot (IsLocalRing.residue (coarse E') ⟨u, hu'⟩) := by
    rw [Polynomial.IsRoot, Polynomial.eval_map]
    have h₃ : ((Polynomial.eval₂ (inclCoarse hE) ⟨u, hu'⟩ H₀ : coarse E') : K) =
        Polynomial.aeval u H₀ := by
      change (coarse E').subtype _ = _
      rw [Polynomial.hom_eval₂]
      rfl
    have h₄ : Polynomial.eval₂ r (IsLocalRing.residue (coarse E') ⟨u, hu'⟩) H₀ =
        IsLocalRing.residue (coarse E') (Polynomial.eval₂ (inclCoarse hE) ⟨u, hu'⟩ H₀) := by
      rw [Polynomial.hom_eval₂]
    rw [h₄, ← map_zero (IsLocalRing.residue (coarse E')), ← near_iff_residue, h₃]
    exact h₁.symm
  obtain ⟨e, he⟩ := (IsAlgClosed.splits H₀).mem_range_of_isRoot (f := H₀) hH₀ h₂
  have h₅ : IsLocalRing.residue (coarse E') ⟨u, hu'⟩ =
      IsLocalRing.residue (coarse E') (inclCoarse hE e) := he.symm
  exact ⟨e, e.2, near_iff_residue.2 h₅⟩

end P0021
