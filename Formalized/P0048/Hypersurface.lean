module

public import Formalized.P0048.Defs
import Formalized.P0089.PACExtension
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# P0048: pseudo real closed fields and hypersurfaces

For the points of a pseudo real closed field on varieties it is enough to know the points on
hypersurfaces. The property `P0048.HasHypersurfacePoints K` is the definition of pseudo real closed
fields for the varieties that are given by one equation `f = 0`. Here a point is nonsingular if
one of the partial derivatives of `f` is not zero.
-/

@[expose] public section

open MvPolynomial

universe u

namespace P0048

/-- Every absolutely irreducible hypersurface over `K` that has a nonsingular point in every real
closure of `K` has a rational point. -/
def HasHypersurfacePoints (K : Type u) [Field K] : Prop :=
  ∀ (n : ℕ) (f : MvPolynomial (Fin n) K),
    ((Ideal.span {f}).map (MvPolynomial.map (algebraMap K (AlgebraicClosure K)))).IsPrime →
      (∀ (R : Type u) [Field R] [Algebra K R], IsRealClosed R → Algebra.IsAlgebraic K R →
        ∃ x : Fin n → R, aeval x f = 0 ∧ ∃ i, aeval x (pderiv i f) ≠ 0) →
      ∃ x : Fin n → K, eval x f = 0

/-- A point of an irreducible hypersurface is nonsingular if a partial derivative does not vanish
there. -/
theorem isNonsingularZero_span_singleton {K R : Type*} [Field K] [Field R] [Algebra K R] {n : ℕ}
    {f : MvPolynomial (Fin n) K} (hf : f ≠ 0) (hI : (Ideal.span {f}).IsPrime) {x : Fin n → R}
    (hx : aeval x f = 0) {i : Fin n} (hi : aeval x (pderiv i f) ≠ 0) :
    IsNonsingularZero (Ideal.span {f}) x := by
  refine ⟨fun g hg => ?_, ?_⟩
  · obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.1 hg
    rw [map_mul, hx, zero_mul]
  let w : Fin n → R := fun i => aeval x (pderiv i f)
  have hw : w ≠ 0 := fun h => hi (congrFun h i)
  have hspan : Submodule.span R {v : Fin n → R | ∃ g ∈ Ideal.span {f},
      v = fun i => aeval x (pderiv i g)} = Submodule.span R {w} := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
    · rintro _ ⟨g, hg, rfl⟩
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.1 hg
      refine Submodule.mem_span_singleton.2 ⟨aeval x q, funext fun i => ?_⟩
      simp only [Pi.smul_apply, w, smul_eq_mul, Derivation.leibniz, map_add, map_mul, hx, zero_mul,
        zero_add]
    · rintro _ rfl
      exact ⟨f, Ideal.mem_span_singleton_self f, rfl⟩
  rw [hspan, finrank_span_singleton hw]
  have hheight : (Ideal.span {f}).height = 1 :=
    Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hf)
      fun h => hI.ne_top (Ideal.span_singleton_eq_top.2 h)
  have := Ideal.height_add_ringKrullDim_quotient_of_finiteType K (Ideal.span {f})
  rw [hheight, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite] at this
  simpa using this

/-- A polynomial that generates a prime ideal over the algebraic closure generates a prime ideal. -/
theorem isPrime_of_map {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {I : Ideal (MvPolynomial (Fin n) K)}
    (h : (I.map (MvPolynomial.map (algebraMap K L))).IsPrime) : I.IsPrime := by
  have := (P0089.isPrime_map_iff (L := L) I).1 h
  rw [← Ideal.Quotient.isDomain_iff_prime]
  exact (Algebra.TensorProduct.includeLeft_injective (S := K) (A := MvPolynomial (Fin n) K ⧸ I)
    (B := L) (algebraMap K L).injective).isDomain
      (Algebra.TensorProduct.includeLeft (R := K) (S := K) (A := MvPolynomial (Fin n) K ⧸ I)
        (B := L))

/-- Pseudo real closed fields have points on hypersurfaces. -/
theorem IsPRC.hasHypersurfacePoints {K : Type u} [Field K] (hK : IsPRC K) :
    HasHypersurfacePoints K := by
  intro n f hf hreal
  rcases eq_or_ne f 0 with rfl | hf0
  · exact ⟨0, map_zero _⟩
  obtain ⟨x, hx⟩ := hK n _ hf fun R _ _ h₁ h₂ => by
    obtain ⟨x, hx, i, hi⟩ := hreal R h₁ h₂
    exact ⟨x, isNonsingularZero_span_singleton hf0 (isPrime_of_map hf) hx hi⟩
  exact ⟨x, hx f (Ideal.mem_span_singleton_self f)⟩

end P0048
