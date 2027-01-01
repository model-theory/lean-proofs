module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Order.Filter.FilterProduct
public import Mathlib.RingTheory.Ideal.Basic
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Finsupp.Weight
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# P0048: polynomials over ultrapowers

A family of polynomials `g t` over a field `A`, for `t ∈ ι`, whose degrees are bounded gives a
polynomial over every ultrapower of `A` (`P0048.exists_coeff_eq`). If this polynomial generates a
prime ideal, then so does `g t` for almost all `t` (`P0048.eventually_isPrime`).
-/

@[expose] public section

open Filter MvPolynomial

namespace P0048

variable {ι : Type*} {A : Type*} [Field A] {n : ℕ}

/-- The polynomial `G` over the ring of germs has the coefficients of the polynomials `g t`. -/
def HasCoeffs (D : Filter ι) (g : ι → MvPolynomial (Fin n) A)
    (G : MvPolynomial (Fin n) (D.Germ A)) : Prop :=
  ∀ m, G.coeff m = ((fun t => (g t).coeff m : ι → A) : D.Germ A)

/-- Polynomials of bounded degree give a polynomial over the ring of germs. -/
theorem exists_coeff_eq (D : Filter ι) (g : ι → MvPolynomial (Fin n) A) {d : ℕ}
    (hd : ∀ t, (g t).totalDegree ≤ d) : ∃ G, HasCoeffs D g G := by
  classical
  let S := (Finsupp.finite_of_degree_le (σ := Fin n) d).toFinset
  refine ⟨∑ m ∈ S, monomial m ((fun t => (g t).coeff m : ι → A) : D.Germ A), fun m => ?_⟩
  rw [coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq]
  split_ifs with hm
  · rfl
  · have h : ∀ t, (g t).coeff m = 0 := fun t => by
      refine coeff_eq_zero_of_totalDegree_lt ((hd t).trans_lt ?_)
      have : ¬ m.degree ≤ d := fun h => hm ((Set.Finite.mem_toFinset _).2 h)
      exact not_le.1 this
    simp only [h]
    rfl

/-- If each coefficient vanishes for almost all `t`, then almost all polynomials vanish at all these
coefficients. -/
theorem eventually_forall_coeff_eq_zero {D : Filter ι} {g : ι → MvPolynomial (Fin n) A} {d : ℕ}
    (hd : ∀ t, (g t).totalDegree ≤ d) {M : Set (Fin n →₀ ℕ)}
    (h : ∀ m ∈ M, ∀ᶠ t in D, (g t).coeff m = 0) : ∀ᶠ t in D, ∀ m ∈ M, (g t).coeff m = 0 := by
  have hfin : {m ∈ M | m.degree ≤ d}.Finite :=
    (Finsupp.finite_of_degree_le (σ := Fin n) d).subset fun m hm => hm.2
  filter_upwards [(eventually_all_finite hfin).2 fun m hm => h m hm.1] with t ht m hm
  by_cases hmd : m.degree ≤ d
  · exact ht m ⟨hm, hmd⟩
  · exact coeff_eq_zero_of_totalDegree_lt ((hd t).trans_lt (not_le.1 hmd))

/-- Over a field the units of a polynomial ring are the nonzero constants. -/
theorem isUnit_iff_coeff {g : MvPolynomial (Fin n) A} :
    IsUnit g ↔ g.coeff 0 ≠ 0 ∧ ∀ m ∈ ({0}ᶜ : Set (Fin n →₀ ℕ)), g.coeff m = 0 := by
  rw [MvPolynomial.isUnit_iff]
  simp [isUnit_iff_ne_zero]

theorem HasCoeffs.coeff_eq_zero_iff {D : Filter ι} {g : ι → MvPolynomial (Fin n) A}
    {G : MvPolynomial (Fin n) (D.Germ A)} (h : HasCoeffs D g G) (m : Fin n →₀ ℕ) :
    G.coeff m = 0 ↔ ∀ᶠ t in D, (g t).coeff m = 0 := by
  rw [h m]
  exact Germ.coe_eq

/-- The value of a polynomial over the ring of germs. -/
theorem HasCoeffs.eval {D : Filter ι} {g : ι → MvPolynomial (Fin n) A} {d : ℕ}
    (hd : ∀ t, (g t).totalDegree ≤ d) {G : MvPolynomial (Fin n) (D.Germ A)}
    (h : HasCoeffs D g G) (y : Fin n → ι → A) :
    MvPolynomial.eval (fun i => ((y i : ι → A) : D.Germ A)) G =
      ((fun t => MvPolynomial.eval (fun i => y i t) (g t) : ι → A) : D.Germ A) := by
  classical
  let S := (Finsupp.finite_of_degree_le (σ := Fin n) d).toFinset
  have hS : ∀ m, m ∉ S → ∀ t, (g t).coeff m = 0 := fun m hm t => by
    refine coeff_eq_zero_of_totalDegree_lt ((hd t).trans_lt ?_)
    have : ¬ m.degree ≤ d := fun h => hm ((Set.Finite.mem_toFinset _).2 h)
    exact not_le.1 this
  have hG : G.support ⊆ S := fun m hm => by
    by_contra hmS
    refine (mem_support_iff.1 hm) ?_
    rw [h m]
    simp only [hS m hmS]
    rfl
  have hg : ∀ t, (g t).support ⊆ S := fun t m hm => by
    by_contra hmS
    exact (mem_support_iff.1 hm) (hS m hmS t)
  have h₁ : (fun t => MvPolynomial.eval (fun i => y i t) (g t) : ι → A) =
      ∑ m ∈ S, (fun t => (g t).coeff m) * ∏ i, y i ^ m i := by
    funext t
    rw [eval_eq', Finset.sum_apply]
    refine (Finset.sum_subset (hg t) fun m _ hm => ?_).trans (Finset.sum_congr rfl fun m _ => ?_)
    · rw [notMem_support_iff.1 hm, zero_mul]
    · rw [Pi.mul_apply, Finset.prod_apply]
      rfl
  rw [h₁, eval_eq']
  refine Eq.trans ?_ (map_sum (Germ.coeRingHom (R := A) D) _ _).symm
  refine (Finset.sum_subset hG fun m _ hm => ?_).trans (Finset.sum_congr rfl fun m _ => ?_)
  · rw [notMem_support_iff.1 hm, zero_mul]
  · rw [map_mul, map_prod, h m]
    rfl

/-- The partial derivatives of a polynomial over the ring of germs. -/
theorem HasCoeffs.pderiv {D : Filter ι} {g : ι → MvPolynomial (Fin n) A}
    {G : MvPolynomial (Fin n) (D.Germ A)} (h : HasCoeffs D g G) (i : Fin n) :
    HasCoeffs D (fun t => MvPolynomial.pderiv i (g t)) (MvPolynomial.pderiv i G) := by
  intro m
  rw [coeff_pderiv, h]
  simp only [coeff_pderiv]
  rfl

variable {D : Ultrafilter ι}

theorem HasCoeffs.isUnit_iff {g : ι → MvPolynomial (Fin n) A} {d : ℕ}
    (hd : ∀ t, (g t).totalDegree ≤ d) {G : MvPolynomial (Fin n) ((D : Filter ι).Germ A)}
    (h : HasCoeffs (D : Filter ι) g G) : IsUnit G ↔ ∀ᶠ t in (D : Filter ι), IsUnit (g t) := by
  simp only [isUnit_iff_coeff, eventually_and]
  refine and_congr ?_ ⟨fun h₁ => eventually_forall_coeff_eq_zero hd fun m hm =>
    (h.coeff_eq_zero_iff m).1 (h₁ m hm), fun h₁ m hm => (h.coeff_eq_zero_iff m).2
      (h₁.mono fun t ht => ht m hm)⟩
  rw [ne_eq, h.coeff_eq_zero_iff, ← Ultrafilter.eventually_not]

/-- **Prime polynomials over an ultrapower.** If a polynomial over the ultrapower of a field `A`
generates a prime ideal, then so do almost all of the polynomials over `A` from which it comes. -/
theorem HasCoeffs.eventually_isPrime {p : ι → MvPolynomial (Fin n) A} {d : ℕ}
    (hd : ∀ t, (p t).totalDegree ≤ d) {P : MvPolynomial (Fin n) ((D : Filter ι).Germ A)}
    (h : HasCoeffs (D : Filter ι) p P) (hP : (Ideal.span {P}).IsPrime) :
    ∀ᶠ t in (D : Filter ι), (Ideal.span {p t}).IsPrime := by
  classical
  by_contra hcon
  have hbad := Ultrafilter.eventually_not.2 hcon
  -- A nonzero polynomial that does not generate a prime ideal is a unit or a product.
  have hsplit : ∀ t, ¬ (Ideal.span {p t}).IsPrime → p t ≠ 0 ∧ (IsUnit (p t) ∨
      ∃ a b, p t = a * b ∧ ¬ IsUnit a ∧ ¬ IsUnit b) := by
    intro t ht
    have h0 : p t ≠ 0 := by
      intro h0
      refine ht ?_
      rw [h0, Ideal.span_singleton_eq_bot.2 rfl]
      exact Ideal.isPrime_bot
    refine ⟨h0, ?_⟩
    rw [Ideal.span_singleton_prime h0, ← UniqueFactorizationMonoid.irreducible_iff_prime,
      irreducible_iff] at ht
    by_contra! hc
    exact ht ⟨hc.1, fun a b hab => or_iff_not_imp_left.2 fun ha => hc.2 a b hab ha⟩
  have hP0 : P ≠ 0 := by
    rintro rfl
    have h₁ := eventually_forall_coeff_eq_zero (M := Set.univ) hd fun m _ =>
      (h.coeff_eq_zero_iff m).1 rfl
    obtain ⟨t, ht₁, ht₂⟩ := (h₁.and hbad).exists
    exact (hsplit t ht₂).1 (MvPolynomial.ext _ _ fun m => ht₁ m (Set.mem_univ m))
  have hunit : ¬ ∀ᶠ t in (D : Filter ι), IsUnit (p t) := fun hu =>
    hP.ne_top (Ideal.span_singleton_eq_top.2 ((h.isUnit_iff hd).2 hu))
  have hfac : ∀ᶠ t in (D : Filter ι), ∃ a b, p t = a * b ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
    filter_upwards [hbad, Ultrafilter.eventually_not.2 hunit] with t ht₁ ht₂
    exact (hsplit t ht₁).2.resolve_left ht₂
  -- The factors define polynomials over the ultrapower.
  -- We change the factors where the polynomial is not a product, so that all degrees are bounded.
  have hex : ∀ t, ∃ a' b' : MvPolynomial (Fin n) A, a'.totalDegree ≤ d ∧ b'.totalDegree ≤ d ∧
      (p t ≠ 0 → (∃ a b, p t = a * b ∧ ¬ IsUnit a ∧ ¬ IsUnit b) →
        p t = a' * b' ∧ ¬ IsUnit a' ∧ ¬ IsUnit b') := by
    intro t
    by_cases h₁ : p t ≠ 0 ∧ ∃ a b, p t = a * b ∧ ¬ IsUnit a ∧ ¬ IsUnit b
    · obtain ⟨h0, a, b, hab, ha, hb⟩ := h₁
      have ha0 : a ≠ 0 := by
        rintro rfl
        exact h0 (by rw [hab, zero_mul])
      have hb0 : b ≠ 0 := by
        rintro rfl
        exact h0 (by rw [hab, mul_zero])
      have hdeg := hd t
      rw [hab, totalDegree_mul_of_isDomain ha0 hb0] at hdeg
      exact ⟨a, b, (Nat.le_add_right _ _).trans hdeg, (Nat.le_add_left _ _).trans hdeg,
        fun _ _ => ⟨hab, ha, hb⟩⟩
    · exact ⟨0, 0, by simp, by simp, fun h₂ h₃ => absurd ⟨h₂, h₃⟩ h₁⟩
  choose a b ha hb hab using hex
  obtain ⟨A', hA⟩ := exists_coeff_eq (D : Filter ι) a ha
  obtain ⟨B', hB⟩ := exists_coeff_eq (D : Filter ι) b hb
  have hgood : ∀ᶠ t in (D : Filter ι), p t = a t * b t ∧ ¬ IsUnit (a t) ∧ ¬ IsUnit (b t) := by
    filter_upwards [hbad, hfac] with t ht₁ ht₂
    exact hab t (hsplit t ht₁).1 ht₂
  have hPAB : P = A' * B' := by
    refine MvPolynomial.ext _ _ fun m => ?_
    rw [h m, coeff_mul]
    have h₁ : (fun t => (p t).coeff m : ι → A) =ᶠ[(D : Filter ι)]
        fun t => ∑ x ∈ Finset.antidiagonal m, (a t).coeff x.1 * (b t).coeff x.2 := by
      filter_upwards [hgood] with t ht
      rw [ht.1, coeff_mul]
    rw [Germ.coe_eq.2 h₁]
    have h₂ : (fun t => ∑ x ∈ Finset.antidiagonal m, (a t).coeff x.1 * (b t).coeff x.2 : ι → A) =
        ∑ x ∈ Finset.antidiagonal m, (fun t => (a t).coeff x.1) * fun t => (b t).coeff x.2 := by
      funext t
      rw [Finset.sum_apply]
      rfl
    rw [h₂]
    refine (map_sum (Germ.coeRingHom (R := A) (D : Filter ι)) _ _).trans ?_
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hA, hB]
    rfl
  have hirr : Irreducible P := ((Ideal.span_singleton_prime hP0).1 hP).irreducible
  rcases hirr.isUnit_or_isUnit hPAB with hu | hu
  · obtain ⟨t, ht₁, ht₂⟩ := (((hA.isUnit_iff ha).1 hu).and hgood).exists
    exact ht₂.2.1 ht₁
  · obtain ⟨t, ht₁, ht₂⟩ := (((hB.isUnit_iff hb).1 hu).and hgood).exists
    exact ht₂.2.2 ht₁

end P0048
