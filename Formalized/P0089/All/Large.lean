module

public import Formalized.P0089.Defs
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.RingTheory.HahnSeries.Map
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Polynomial.Basic

/-!
# P0089: large fields

A field `k` is *large* if it is existentially closed in the field `k((t))` of Laurent series: if
finitely many polynomial equations with coefficients in `k` have a common solution in `k((t))`, then
they have a common solution in `k` (`P0089.IsLarge`). This notion is due to F. Pop. Large fields can
be described in several equivalent ways; see S. Anscombe and A. Fehm, *Characterizing diophantine
henselian valuation rings and valuation ideals*, arXiv:1602.01233v1, Proposition 6.8.

* Every pseudo-algebraically closed field `k` is large (`P0089.IsPAC.isLarge`). Let `a` be a tuple
  of elements of `k((t))`. The polynomials over `k` that vanish at `a` generate a prime ideal over
  the algebraic closure of `k`. To see this we compare the coefficients of series: the ideal that
  they generate over an extension field `E` consists of all polynomials over `E` that vanish at `a`
  (`P0089.map_ker_eval₂Hom`). So these polynomials have a common zero in `k`.
* Every large field is infinite (`P0089.IsLarge.infinite`).
* Let `F` be a subfield of a large field `k`, and let `B` be a finitely generated `F`-algebra that
  has a homomorphism to `k((t))` over `F`. Then `B` has a homomorphism to `k` over `F`
  (`P0089.IsLarge.nonempty_algHom`).
-/

@[expose] public section

open MvPolynomial
open scoped HahnSeries LaurentSeries

namespace P0089

/-! ### Polynomials that vanish at a tuple of series -/

variable {F E k Γ : Type*} [Field F] [Field E] [Field k] [Algebra F E] [Algebra F k]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- The polynomials over `F` that vanish at a tuple of series over `F` generate, over an extension
field `E`, the ideal of all polynomials over `E` that vanish at this tuple. -/
theorem map_ker_eval₂Hom {n : ℕ} (a : Fin n → F⟦Γ⟧) :
    (RingHom.ker (eval₂Hom HahnSeries.C a)).map (map (algebraMap F E)) = RingHom.ker
      (eval₂Hom HahnSeries.C fun j => HahnSeries.mapRingHom (algebraMap F E) (a j)) := by
  classical
  let φ : F⟦Γ⟧ →+* E⟦Γ⟧ := HahnSeries.mapRingHom (algebraMap F E)
  let mon (m : Fin n →₀ ℕ) : F⟦Γ⟧ := ∏ j, a j ^ m j
  have hmon (m : Fin n →₀ ℕ) : ∏ j, φ (a j) ^ m j = φ (mon m) := by
    simp [mon]
  refine le_antisymm ?_ fun P hP => ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro g hg
    rw [RingHom.mem_ker, coe_eval₂Hom] at hg
    rw [Ideal.mem_comap, RingHom.mem_ker, coe_eval₂Hom, eval₂_map]
    have h1 : (HahnSeries.C : E →+* E⟦Γ⟧).comp (algebraMap F E) = φ.comp HahnSeries.C :=
      RingHom.ext fun c => (HahnSeries.mapRingHom_single (algebraMap F E) 0 c).symm
    have h2 := eval₂_comp_left φ HahnSeries.C a g
    rw [hg, map_zero] at h2
    rw [h1]
    exact h2.symm
  · rw [RingHom.mem_ker, coe_eval₂Hom, eval₂_eq'] at hP
    -- the coefficients of `P`, in coordinates with respect to a basis of `E` over `F`
    let e := Module.Basis.ofVectorSpace F E
    let Q (i : Module.Basis.ofVectorSpaceIndex F E) : MvPolynomial (Fin n) F :=
      ∑ m ∈ P.support, monomial m (e.repr (P.coeff m) i)
    have hQ (i) : Q i ∈ RingHom.ker (eval₂Hom HahnSeries.C a) := by
      rw [RingHom.mem_ker, map_sum]
      simp only [coe_eval₂Hom, eval₂_monomial]
      ext q
      have h0 : ∑ m ∈ P.support, (mon m).coeff q • P.coeff m = 0 := by
        have h1 := congrArg (fun y : E⟦Γ⟧ => y.coeff q) hP
        simp only [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_sum, HahnSeries.coeff_smul] at h1
        refine (Finset.sum_congr rfl fun m _ => ?_).trans h1
        rw [Algebra.smul_def, mul_comm, smul_eq_mul]
        congr 1
        exact ((congrArg (fun y : E⟦Γ⟧ => y.coeff q) (hmon m)).trans
          (HahnSeries.coeff_mapRingHom _ _ _)).symm
      have h1 := congrArg (fun y => e.repr y i) h0
      simpa [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_sum, mul_comm, mon] using h1
    let J := P.support.biUnion fun m => (e.repr (P.coeff m)).support
    have hPQ : P = ∑ i ∈ J, C (e i) * map (algebraMap F E) (Q i) := by
      ext m
      have h1 (i) : (map (algebraMap F E) (Q i)).coeff m =
          algebraMap F E (e.repr (P.coeff m) i) := by
        rw [coeff_map, coeff_sum]
        congr 1
        by_cases hm : m ∈ P.support
        · simp [coeff_monomial, hm]
        · simp [coeff_monomial, notMem_support_iff.1 hm]
      have h2 : ∑ i ∈ J, e.repr (P.coeff m) i • e i = P.coeff m := by
        by_cases hm : m ∈ P.support
        · refine (Finset.sum_subset (Finset.subset_biUnion_of_mem _ hm) fun i _ hi => ?_).symm.trans
            (e.linearCombination_repr (P.coeff m))
          rw [Finsupp.notMem_support_iff.1 hi, zero_smul]
        · simp [notMem_support_iff.1 hm]
      rw [coeff_sum, ← h2]
      exact Finset.sum_congr rfl fun i _ => by
        rw [coeff_C_mul, h1, Algebra.smul_def, mul_comm]
    rw [hPQ]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hQ i))

/-- The polynomials over `F` that vanish at a tuple of series over `F` generate a prime ideal over
every extension field. -/
theorem isPrime_map_ker_eval₂Hom {n : ℕ} (a : Fin n → F⟦Γ⟧) :
    ((RingHom.ker (eval₂Hom HahnSeries.C a)).map (map (algebraMap F E))).IsPrime := by
  rw [map_ker_eval₂Hom]
  exact RingHom.ker_isPrime _

/-! ### Large fields -/

/-- The field `k` is *large*: it is existentially closed in the field `k((t))`. That is, if finitely
many polynomial equations with coefficients in `k` have a common solution in `k((t))`, then they
have a common solution in `k`. Inequations need not be mentioned, because `q(X) ≠ 0` can be replaced
by `q(X) W = 1` with a new variable `W`. -/
def IsLarge (k : Type*) [Field k] : Prop :=
  ∀ (n : ℕ) (H : Finset (MvPolynomial (Fin n) k)),
    (∃ x : Fin n → k⸨X⸩, ∀ h ∈ H, eval₂ HahnSeries.C x h = 0) →
      ∃ x : Fin n → k, ∀ h ∈ H, eval x h = 0

/-- Every pseudo-algebraically closed field is large. -/
theorem IsPAC.isLarge (hk : IsPAC k) : IsLarge k := by
  rintro n H ⟨a, ha⟩
  obtain ⟨x, hx⟩ := hk n _ (isPrime_map_ker_eval₂Hom a)
  exact ⟨x, fun h hh => hx h (ha h hh)⟩

/-- Every large field is infinite: the product of all `t - c` with `c` in a finite field `k` is
invertible in `k((t))`, but the product of all `a - c` is zero for every `a` in `k`. -/
theorem IsLarge.infinite (hk : IsLarge k) : Infinite k := by
  by_contra h
  have : Finite k := not_infinite_iff_finite.1 h
  have : Fintype k := Fintype.ofFinite k
  let t : k⸨X⸩ := HahnSeries.single 1 1
  have ht : ∏ c : k, (t - HahnSeries.C c) ≠ 0 := Finset.prod_ne_zero_iff.2 fun c _ h => by
    have h1 := congrArg (fun f : k⸨X⸩ => f.coeff 1) h
    simp [t] at h1
  obtain ⟨x, hx⟩ := hk 2 {(∏ c : k, (X 0 - C c)) * X 1 - 1}
    ⟨![t, (∏ c : k, (t - HahnSeries.C c))⁻¹], by
      simpa [← coe_eval₂Hom] using sub_eq_zero.2 (mul_inv_cancel₀ ht)⟩
  have h1 := hx _ (Finset.mem_singleton_self _)
  have h2 : ∏ c : k, (x 0 - c) = 0 := Finset.prod_eq_zero (Finset.mem_univ (x 0)) (sub_self _)
  simp [h2] at h1

/-- **Specialization.** Let `k` be a large extension field of `F`, and let `B` be a finitely
generated `F`-algebra. If `B` has a homomorphism to `k((t))` over `F`, then it has a homomorphism to
`k` over `F`. -/
theorem IsLarge.nonempty_algHom (hk : IsLarge k) {B : Type*} [CommRing B] [Algebra F B]
    [Algebra.FiniteType F B] (κ : B →+* k⸨X⸩)
    (hκ : ∀ c : F, κ (algebraMap F B c) = HahnSeries.C (algebraMap F k c)) :
    Nonempty (B →ₐ[F] k) := by
  classical
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 ‹Algebra.FiniteType F B›
  obtain ⟨G, hG⟩ := (isNoetherianRing_iff_ideal_fg _).1 inferInstance (RingHom.ker f.toRingHom)
  have hκf : eval₂Hom (HahnSeries.C.comp (algebraMap F k)) (fun j => κ (f (X j))) =
      κ.comp f.toRingHom := ringHom_ext (fun c => by
        rw [coe_eval₂Hom, eval₂_C]
        exact (hκ c).symm.trans (congrArg κ (f.commutes c).symm)) fun j => by
        rw [coe_eval₂Hom, eval₂_X]
        rfl
  obtain ⟨x, hx⟩ := hk n (G.image (map (algebraMap F k))) ⟨fun j => κ (f (X j)), fun h hh => by
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hh
    have hg' : g ∈ RingHom.ker f.toRingHom := hG ▸ Ideal.subset_span hg
    rw [eval₂_map, ← coe_eval₂Hom, hκf, RingHom.comp_apply, RingHom.mem_ker.1 hg', map_zero]⟩
  refine ⟨f.liftOfSurjective hf (aeval x) ?_⟩
  rw [← hG, Ideal.span_le]
  intro g hg
  have h1 := hx _ (Finset.mem_image_of_mem _ hg)
  rw [eval_map] at h1
  exact h1

end P0089
