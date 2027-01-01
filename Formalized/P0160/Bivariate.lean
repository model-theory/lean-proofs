module

public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Algebra.Polynomial.Bivariate

/-!
# Polynomials in two variables

Lemmas on the values of polynomials in two variables, which are regarded as polynomials over a ring
of polynomials or as elements of `MvPolynomial (Fin 2) R`.
-/

@[expose] public section

open MvPolynomial

namespace P0160

/-- The isomorphism between the polynomials in two variables and the polynomials over a ring of
polynomials is compatible with a map of the coefficients. -/
theorem equivMvPolynomial_symm_map {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R')
    (p : MvPolynomial (Fin 2) R) :
    (Polynomial.Bivariate.equivMvPolynomial R').symm (map f p) =
      ((Polynomial.Bivariate.equivMvPolynomial R).symm p).map (Polynomial.mapRingHom f) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, Polynomial.map_add]
  | mul_X p i hp =>
    simp only [map_mul, hp, Polynomial.map_mul, map_X]
    fin_cases i <;> simp

theorem aevalAeval_equivMvPolynomial_symm {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (P : Fin 2 → A) (p : MvPolynomial (Fin 2) R) :
    Polynomial.aevalAeval (P 0) (P 1) ((Polynomial.Bivariate.equivMvPolynomial R).symm p) =
      aeval P p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    fin_cases i <;> simp

/-- The value of a polynomial in two variables as a sum of monomials. -/
theorem aevalAeval_eq_sum {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (q : Polynomial (Polynomial R)) {D : ℕ} (hD : q.natDegree < D) {M : ℕ}
    (hM : ∀ n, (q.coeff n).natDegree < M) (x y : A) : Polynomial.aevalAeval x y q =
      ∑ ν ∈ Finset.range M ×ˢ (Finset.univ : Finset (Fin D)),
        (q.coeff ν.2).coeff ν.1 • (x ^ ν.1 * y ^ (ν.2 : ℕ)) := by
  conv_lhs => rw [q.as_sum_range_C_mul_X_pow' hD]
  rw [map_sum, Finset.sum_product_right, ← Fin.sum_univ_eq_sum_range (fun n =>
    Polynomial.aevalAeval x y (Polynomial.C (q.coeff n) * Polynomial.X ^ n)) D]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_mul, map_pow, Polynomial.aevalAeval_C, Polynomial.aevalAeval_Y,
    Polynomial.aeval_eq_sum_range' (hM n), Finset.sum_mul]
  exact Finset.sum_congr rfl fun m _ => smul_mul_assoc _ _ _

/-- A polynomial whose coefficients belong to a subfield is the image of a polynomial over the
subfield. -/
theorem exists_map_eq {L ι : Type*} [Field L] {k : Subfield L} {Φ : MvPolynomial ι L}
    (h : ∀ m, Φ.coeff m ∈ k) : ∃ Φ' : MvPolynomial ι k, map k.subtype Φ' = Φ := by
  refine mem_range_map_iff_coeffs_subset.2 fun c hc => ?_
  obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hc
  exact ⟨⟨_, h m⟩, rfl⟩

/-- The value of a polynomial over a subfield. -/
theorem aeval_eq_eval_map {L ι : Type*} [Field L] {k : Subfield L} (Φ : MvPolynomial ι k)
    (P : ι → L) : aeval P Φ = eval P (map k.subtype Φ) := by
  rw [aeval_def, eval_map]
  rfl

end P0160
