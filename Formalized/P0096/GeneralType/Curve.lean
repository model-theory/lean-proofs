module

public import Formalized.P0096.GeneralType.Deriv
public import Formalized.P0096.GeneralType.Integral
public import Formalized.P0096.GeneralType.Rank
import Mathlib.RingTheory.Adjoin.Polynomial.Transcendental
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# P0096: derivations on the function fields of some curves

Let `z` be transcendental over `M`, let `y` be a root of the equation `y² = f(z)` with a squarefree
polynomial `f`, and let `E = M(z, y)`. The elements of `E` that are integral over `M[z]` are the
elements of `M[z, y]`. So every valuation ring `V` of `E` over `M` that contains `z` is a
localization of `M[z, y]`, and a derivation of `E` that maps `M`, `z` and `y` into `V` maps `V` into
`V`.

## Main statements

* `P0096.exists_polynomial_of_isIntegral`: the integral elements of `M(z)`.
* `P0096.exists_polynomials_of_isIntegral`: the integral elements of `M(z, y)`.
* `P0096.stable_line` and `P0096.stable_curve`: the statements on derivations.
-/

@[expose] public section

namespace P0096

open Polynomial

open scoped IntermediateField IntermediateField.algebraAdjoinAdjoin

variable {Ω : Type} [Field Ω]

/-- Finitely many polynomials that are not all zero are multiples of polynomials without a common
divisor. -/
theorem exists_coprime_family {K : Type*} [Field K] (S : Finset ℕ) (p : ℕ → K[X])
    (h : ∃ i ∈ S, p i ≠ 0) : ∃ (g : K[X]) (q a : ℕ → K[X]), g ≠ 0 ∧ (∀ i ∈ S, p i = g * q i) ∧
      ∑ i ∈ S, a i * q i = 1 := by
  classical
  obtain ⟨i₀, hi₀, h0⟩ := h
  let I : Ideal K[X] := Ideal.span (p '' (S : Set ℕ))
  let g := Submodule.IsPrincipal.generator I
  have hpI : ∀ i ∈ S, g ∣ p i := fun i hi ↦
    (Submodule.IsPrincipal.mem_iff_generator_dvd I).1 (Ideal.subset_span ⟨i, hi, rfl⟩)
  have hg : g ≠ 0 := by
    intro h1
    have h2 := hpI i₀ hi₀
    rw [h1] at h2
    exact h0 (zero_dvd_iff.1 h2)
  choose! q hq using hpI
  obtain ⟨a, ha⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' K[X]).1
    (Submodule.IsPrincipal.generator_mem I)
  refine ⟨g, q, a, hg, hq, mul_left_cancel₀ hg ?_⟩
  rw [mul_one, Finset.mul_sum]
  refine Eq.trans (Finset.sum_congr rfl fun i hi ↦ ?_) ha
  rw [smul_eq_mul, hq i hi]
  ring

/-! ### Integral elements -/

section Integral

variable {M : Subfield Ω} {z : Ω}

theorem mem_adjoin_iff {x : Ω} : x ∈ Algebra.adjoin M {z} ↔ ∃ p : M[X], aeval z p = x := by
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  rfl

theorem aeval_mem_sup (p : M[X]) : aeval z p ∈ M ⊔ Subfield.closure {z} := by
  have h1 : z ∈ M ⊔ Subfield.closure {z} := mem_sup_closure rfl
  rw [aeval_eq_sum_range]
  exact Subfield.sum_mem _ fun i _ ↦ Subfield.mul_mem _
    ((le_sup_left : M ≤ M ⊔ Subfield.closure {z}) (p.coeff i).2) (Subfield.pow_mem _ h1 i)

theorem exists_fraction {x : Ω} (hx : x ∈ M ⊔ Subfield.closure {z}) :
    ∃ p q : M[X], aeval z q ≠ 0 ∧ x * aeval z q = aeval z p ∧ IsCoprime p q := by
  rw [sup_closure_eq] at hx
  obtain ⟨p, q, hpq⟩ := (IntermediateField.mem_adjoin_simple_iff M x).1 hx
  by_cases hq : aeval z q = 0
  · refine ⟨0, 1, by simp, ?_, isCoprime_one_right⟩
    rw [hpq, hq]
    simp
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact hq (map_zero _)
  obtain ⟨g, r, a, hg, hr, ha⟩ := exists_coprime_family {0, 1} (fun i ↦ if i = 0 then p else q)
    ⟨1, by simp, by simpa using hq0⟩
  have h0 : p = g * r 0 := by simpa using hr 0 (by simp)
  have h1 : q = g * r 1 := by simpa using hr 1 (by simp)
  rw [Finset.sum_pair zero_ne_one] at ha
  have h2 : aeval z g ≠ 0 ∧ aeval z (r 1) ≠ 0 := by
    rw [h1, map_mul] at hq
    exact mul_ne_zero_iff.1 hq
  refine ⟨r 0, r 1, h2.2, ?_, a 0, a 1, ha⟩
  rw [hpq, h0, h1, map_mul, map_mul]
  field_simp [h2.1, h2.2]

/-- The elements of `M(z)` that are integral over `M[z]` are polynomials in `z`. -/
theorem exists_polynomial_of_isIntegral (hz : Transcendental M z) {x : Ω}
    (hx : x ∈ M ⊔ Subfield.closure {z}) (hi : IsIntegral (Algebra.adjoin M {z}) x) :
    ∃ p : M[X], aeval z p = x := by
  have h1 : IsIntegrallyClosed (Algebra.adjoin M {z}) :=
    IsIntegrallyClosed.of_equiv (Polynomial.algEquivOfTranscendental M z hz).toRingEquiv
  rw [sup_closure_eq] at hx
  have h2 : IsIntegral (Algebra.adjoin M {z}) (⟨x, hx⟩ : M⟮z⟯) := by
    obtain ⟨p, hp, hpx⟩ := hi
    refine ⟨p, hp, Subtype.ext ?_⟩
    have h3 := Polynomial.hom_eval₂ p (algebraMap (Algebra.adjoin M {z}) M⟮z⟯)
      (algebraMap M⟮z⟯ Ω) ⟨x, hx⟩
    exact h3.trans hpx
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.1 h2
  obtain ⟨p, hp⟩ := mem_adjoin_iff.1 r.2
  exact ⟨p, hp.trans (congrArg Subtype.val hr)⟩

/-- The elements of `M(z, y)` that are integral over `M[z]`, where `y² = f(z)` with a squarefree
polynomial `f`. -/
theorem exists_polynomials_of_isIntegral [CharZero Ω] (hz : Transcendental M z) {f : M[X]}
    (hf : Squarefree f) {y : Ω} (hy : y ^ 2 = aeval z f) {x : Ω}
    (hx : x ∈ M ⊔ Subfield.closure {y, z}) (hi : IsIntegral (Algebra.adjoin M {z}) x) :
    ∃ p q : M[X], x = aeval z p + aeval z q * y := by
  let K := M ⊔ Subfield.closure {z}
  let R := Algebra.adjoin M {z}
  rw [sup_closure_insert] at hx
  have hfK : aeval z f ∈ K := aeval_mem_sup f
  by_cases hyK : y ∈ K
  · have h1 : x ∈ K := (sup_closure_le.2 ⟨le_rfl, Set.singleton_subset_iff.2 hyK⟩ :
      K ⊔ Subfield.closure {y} ≤ K) hx
    obtain ⟨p, hp⟩ := exists_polynomial_of_isIntegral hz h1 hi
    exact ⟨p, 0, by rw [hp, map_zero, zero_mul, add_zero]⟩
  obtain ⟨g, hg, hxg⟩ := (mem_sup_closure_singleton (F := K) (d := 2) (w := y)
    (c := ![-aeval z f, 0]) (fun i ↦ by
      fin_cases i
      · exact K.neg_mem hfK
      · exact K.zero_mem) (by simp [hy])).1 hx
  rw [Fin.sum_univ_two] at hxg
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one] at hxg
  set a := g 0
  set b := g 1
  have haK : a ∈ K := hg 0
  have hbK : b ∈ K := hg 1
  -- the conjugate
  have hconj : IsIntegral R (a - b * y) := by
    obtain ⟨P, hP, hPx⟩ := hi
    have h1 : ∀ Q : R[X], ∃ c ∈ K, ∃ e ∈ K, Q.eval₂ (algebraMap R Ω) x = c + e * y ∧
        Q.eval₂ (algebraMap R Ω) (a - b * y) = c - e * y := by
      intro Q
      induction Q using Polynomial.induction_on with
      | C r =>
        obtain ⟨p, hp⟩ := mem_adjoin_iff.1 r.2
        refine ⟨r, hp ▸ aeval_mem_sup p, 0, K.zero_mem, ?_, ?_⟩ <;> simp
      | add Q₁ Q₂ h1 h2 =>
        obtain ⟨c, hc, e, he, h3, h4⟩ := h1
        obtain ⟨c', hc', e', he', h3', h4'⟩ := h2
        refine ⟨c + c', K.add_mem hc hc', e + e', K.add_mem he he', ?_, ?_⟩
        · rw [eval₂_add, h3, h3']
          ring
        · rw [eval₂_add, h4, h4']
          ring
      | monomial n r h1 =>
        obtain ⟨c, hc, e, he, h3, h4⟩ := h1
        refine ⟨c * a + e * b * aeval z f, K.add_mem (K.mul_mem hc haK)
          (K.mul_mem (K.mul_mem he hbK) hfK), c * b + e * a,
          K.add_mem (K.mul_mem hc hbK) (K.mul_mem he haK), ?_, ?_⟩
        · rw [pow_succ, ← mul_assoc, eval₂_mul, h3, eval₂_X, ← hy, hxg]
          ring
        · rw [pow_succ, ← mul_assoc, eval₂_mul, h4, eval₂_X, ← hy]
          ring
    refine ⟨P, hP, ?_⟩
    obtain ⟨c, hc, e, he, h2, h3⟩ := h1 P
    rw [hPx] at h2
    have he0 : e = 0 := by
      by_contra he0
      refine hyK ?_
      have h4 : y = -c / e := by
        rw [eq_div_iff he0]
        linear_combination -h2
      rw [h4]
      exact K.div_mem (K.neg_mem hc) he
    rw [h3, he0]
    rw [he0] at h2
    linear_combination -h2
  -- the first coordinate
  obtain ⟨p, hp⟩ := exists_polynomial_of_isIntegral hz (x := x + (a - b * y)) (by
    have h1 : x + (a - b * y) = a + a := by rw [hxg]; ring
    rw [h1]
    exact K.add_mem haK haK) (hi.add hconj)
  have hpa : aeval z (C 2⁻¹ * p) = a := by
    rw [map_mul, aeval_C, hp, hxg]
    have h1 : algebraMap M Ω 2⁻¹ = 2⁻¹ := by
      rw [map_inv₀]
      rfl
    rw [h1]
    ring
  -- the second coordinate
  have haR : IsIntegral R a := by
    have h1 : IsIntegral R (algebraMap R Ω ⟨a, mem_adjoin_iff.2 ⟨_, hpa⟩⟩) := isIntegral_algebraMap
    exact h1
  obtain ⟨B, hB⟩ := exists_polynomial_of_isIntegral hz (x := b ^ 2 * aeval z f)
    (K.mul_mem (K.pow_mem hbK 2) hfK) (by
      have h1 : b ^ 2 * aeval z f = (x - a) ^ 2 := by
        rw [← hy, hxg]
        ring
      rw [h1]
      exact (hi.sub haR).pow 2)
  obtain ⟨P, Q, hQ, hbQ, hPQ⟩ := exists_fraction hbK
  have h1 : P ^ 2 * f = Q ^ 2 * B := by
    refine (transcendental_iff_injective.1 hz) ?_
    rw [map_mul, map_mul, map_pow, map_pow, hB, ← hbQ]
    ring
  have h2 : Q * Q ∣ f := by
    have h3 : Q ^ 2 ∣ P ^ 2 * f := ⟨B, h1⟩
    rw [← sq]
    exact (hPQ.symm.pow).dvd_of_dvd_mul_left h3
  obtain ⟨u, hu⟩ := hf Q h2
  refine ⟨C 2⁻¹ * p, P * ((u⁻¹ : M[X]ˣ) : M[X]), ?_⟩
  have h3 : aeval z Q * aeval z ((u⁻¹ : M[X]ˣ) : M[X]) = 1 := by
    rw [← map_mul, ← hu, Units.mul_inv, map_one]
  rw [hpa, map_mul, ← hbQ, mul_assoc b, h3, mul_one]
  exact hxg

end Integral

/-! ### Derivations -/

section Derivations

variable {M E F₀ : Subfield Ω} {z : Ω} {V : Subring Ω} {D : Ω → Ω}

/-- Let the valuation ring `V` of `E` contain `M` and `z`, and let `E` be algebraic over `M(z)`. A
derivation that maps the elements that are integral over `M[z]` into `V` maps `V` into `V`. -/
theorem IsValRing.stable_of_integral (h : IsValRing E V) (hM : ∀ x ∈ M, x ∈ V) (hzV : z ∈ V)
    (halg : ∀ x ∈ E, IsAlgebraic ↥(M ⊔ Subfield.closure {z}) x) (hD : IsDer F₀ E D)
    (hDi : ∀ x ∈ E, IsIntegral (Algebra.adjoin M {z}) x → D x ∈ V) : ∀ v ∈ V, D v ∈ V := by
  classical
  intro v hv
  have hpV : ∀ (W : Subring Ω), (∀ x ∈ M, x ∈ W) → z ∈ W → ∀ p : M[X], aeval z p ∈ W := by
    intro W hMW hzW p
    rw [aeval_eq_sum_range]
    exact W.sum_mem fun i _ ↦ W.mul_mem (hMW _ (p.coeff i).2) (W.pow_mem hzW i)
  obtain ⟨P, hP, hPv⟩ := isAlgebraic_adjoin_of_isAlgebraic (halg v (h.le v hv))
  choose p hp using fun i ↦ mem_adjoin_iff.1 (P.coeff i).2
  let S := Finset.range (P.natDegree + 1)
  obtain ⟨g, q, a, hg, hq, ha⟩ := exists_coprime_family S p ⟨P.natDegree,
    Finset.mem_range.2 (Nat.lt_succ_self _), fun h1 ↦ by
      have h2 := hp P.natDegree
      rw [h1, map_zero] at h2
      exact leadingCoeff_ne_zero.2 hP (Subtype.ext h2.symm)⟩
  have hgz : aeval z g ≠ 0 := by
    intro h1
    have h2 := hp P.natDegree
    rw [hq _ (Finset.mem_range.2 (Nat.lt_succ_self _)), map_mul, h1, zero_mul] at h2
    exact leadingCoeff_ne_zero.2 hP (Subtype.ext h2.symm)
  have h0 : ∑ i ∈ S, aeval z (q i) * v ^ i = 0 := by
    refine mul_left_cancel₀ hgz ?_
    have h1 : aeval v P = ∑ i ∈ S, aeval z g * (aeval z (q i) * v ^ i) := by
      rw [aeval_eq_sum_range]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← mul_assoc, ← map_mul, ← hq i hi, hp]
      rfl
    rw [mul_zero, Finset.mul_sum, ← h1, hPv]
  -- one of the coefficients is a unit
  have hu : ∃ i ∈ S, aeval z (q i) ≠ 0 ∧ (aeval z (q i))⁻¹ ∈ V := by
    obtain ⟨κ, _, ρ, hρ⟩ := h.exists_residue
    by_contra h1
    push Not at h1
    have h2 : ∀ i ∈ S, ρ ⟨_, hpV V hM hzV (q i)⟩ = 0 := fun i hi ↦ (hρ _).2 (by
      by_contra h3
      push Not at h3
      exact h1 i hi h3.1 h3.2)
    have h3 : (1 : V) =
        ∑ i ∈ S, (⟨_, hpV V hM hzV (a i)⟩ * ⟨_, hpV V hM hzV (q i)⟩ : V) := by
      refine Subtype.ext ?_
      push_cast
      have h4 := congrArg (aeval z) ha
      rw [map_sum, map_one] at h4
      rw [← h4]
      exact Finset.sum_congr rfl fun i _ ↦ map_mul _ _ _
    have h4 := congrArg ρ h3
    rw [map_one, map_sum, Finset.sum_eq_zero fun i hi ↦ by rw [map_mul, h2 i hi, mul_zero]] at h4
    exact one_ne_zero h4
  obtain ⟨s, hsV, hs0, hsi, hsW⟩ := h.exists_denominator hv
    (fun i _ ↦ hpV V hM hzV (q i)) h0 hu
  have hS : ((M : Set Ω) ∪ {z}) ⊆ E := by
    rintro x (hx | rfl)
    · exact h.le x (hM x hx)
    · exact h.le _ hzV
  have hB : ((M : Set Ω) ∪ {z}) ⊆ (Algebra.adjoin M {z}).toSubring := by
    rintro x (hx | rfl)
    · exact (Algebra.adjoin M {z}).algebraMap_mem ⟨x, hx⟩
    · exact Algebra.subset_adjoin rfl
  have hsE := h.le s hsV
  have hvE := h.le v hv
  have h1 : D s ∈ V := hDi s hsE (isIntegral_of_forall hS hB hsE fun W hW hSW ↦
    (hsW W hW fun i _ ↦ hpV W (fun x hx ↦ hSW (Or.inl hx)) (hSW (Or.inr rfl)) (q i)).1)
  have h2 : D (s * v) ∈ V := hDi _ (E.mul_mem hsE hvE)
    (isIntegral_of_forall hS hB (E.mul_mem hsE hvE) fun W hW hSW ↦
      (hsW W hW fun i _ ↦ hpV W (fun x hx ↦ hSW (Or.inl hx)) (hSW (Or.inr rfl)) (q i)).2)
  have h3 : D v = s⁻¹ * (D (s * v) - v * D s) := by
    rw [hD.mul s hsE v hvE]
    field_simp
    ring
  rw [h3]
  exact V.mul_mem hsi (V.sub_mem h2 (V.mul_mem hv h1))

theorem IsValRing.der_aeval_mem (h : IsValRing E V) (hM : ∀ x ∈ M, x ∈ V) (hzV : z ∈ V)
    (hD : IsDer F₀ E D) (hDM : ∀ x ∈ M, D x ∈ V) (hDz : D z ∈ V) (p : M[X]) :
    aeval z p ∈ V ∧ D (aeval z p) ∈ V := by
  have hzE := h.le z hzV
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hD.add _ (h.le _ hp.1) _ (h.le _ hq.1)]
    exact ⟨V.add_mem hp.1 hq.1, V.add_mem hp.2 hq.2⟩
  | monomial n c =>
    have hcV := hM c c.2
    have h1 : aeval z (monomial n c) = (c : Ω) * z ^ n := aeval_monomial _
    have h2 : ((n : ℕ) : Ω) ∈ V := natCast_mem V n
    rw [h1, hD.mul _ (h.le _ hcV) _ (E.pow_mem hzE n), hD.pow hzE]
    exact ⟨V.mul_mem hcV (V.pow_mem hzV n), V.add_mem
      (V.mul_mem hcV (V.mul_mem (V.mul_mem h2 (V.pow_mem hzV _)) hDz))
      (V.mul_mem (V.pow_mem hzV n) (hDM c c.2))⟩

/-- Derivations of `M(z)` that map `M` and `z` into a valuation ring `V` over `M` that contains `z`
map `V` into `V`. -/
theorem IsValRing.stable_line (h : IsValRing (M ⊔ Subfield.closure {z}) V)
    (hz : Transcendental M z) (hM : ∀ x ∈ M, x ∈ V) (hzV : z ∈ V)
    (hD : IsDer F₀ (M ⊔ Subfield.closure {z}) D) (hDM : ∀ x ∈ M, D x ∈ V) (hDz : D z ∈ V) :
    ∀ v ∈ V, D v ∈ V := by
  refine h.stable_of_integral hM hzV (fun x hx ↦ isAlgebraic_algebraMap
    (⟨x, hx⟩ : ↥(M ⊔ Subfield.closure {z}))) hD fun x hx hi ↦ ?_
  obtain ⟨p, rfl⟩ := exists_polynomial_of_isIntegral hz hx hi
  exact (h.der_aeval_mem hM hzV hD hDM hDz p).2

/-- Derivations of the function field `M(z, y)` of the curve `y² = f(z)` with a squarefree
polynomial `f` that map `M`, `z` and `y` into a valuation ring `V` over `M` that contains `z` map
`V` into `V`. -/
theorem IsValRing.stable_curve [CharZero Ω] {y : Ω}
    (h : IsValRing (M ⊔ Subfield.closure {y, z}) V) (hz : Transcendental M z) {f : M[X]}
    (hf : Squarefree f) (hy : y ^ 2 = aeval z f) (hM : ∀ x ∈ M, x ∈ V) (hzV : z ∈ V)
    (hD : IsDer F₀ (M ⊔ Subfield.closure {y, z}) D) (hDM : ∀ x ∈ M, D x ∈ V) (hDz : D z ∈ V)
    (hDy : D y ∈ V) : ∀ v ∈ V, D v ∈ V := by
  let E := M ⊔ Subfield.closure {y, z}
  have hyE : y ∈ E := mem_sup_closure (by simp)
  have hyV : y ∈ V := by
    refine h.mem_of_monic (n := 2) (c := ![-y ^ 2, 0]) (fun i ↦ ?_) hyE (by simp)
    fin_cases i
    · refine V.neg_mem ?_
      rw [hy]
      exact (h.der_aeval_mem hM hzV hD hDM hDz f).1
    · exact V.zero_mem
  refine h.stable_of_integral hM hzV (fun x hx ↦ ?_) hD fun x hx hi ↦ ?_
  · rw [sup_closure_insert] at hx
    refine isAlgebraic_sup_closure ?_ hx
    rintro _ rfl
    refine IsAlgebraic.of_pow (n := 2) (by norm_num) ?_
    rw [hy]
    exact isAlgebraic_algebraMap (⟨_, aeval_mem_sup f⟩ : ↥(M ⊔ Subfield.closure {z}))
  · obtain ⟨p, q, rfl⟩ := exists_polynomials_of_isIntegral hz hf hy hx hi
    obtain ⟨h1, h2⟩ := h.der_aeval_mem hM hzV hD hDM hDz p
    obtain ⟨h3, h4⟩ := h.der_aeval_mem hM hzV hD hDM hDz q
    rw [hD.add _ (h.le _ h1) _ (h.le _ (V.mul_mem h3 hyV)), hD.mul _ (h.le _ h3) _ hyE]
    exact V.add_mem h2 (V.add_mem (V.mul_mem h3 hDy) (V.mul_mem hyV h4))

end Derivations

end P0096
