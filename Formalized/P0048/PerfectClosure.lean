module

public import Formalized.P0048.Hypersurface
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.FieldTheory.IsRealClosed.Basic

/-!
# P0048: points over the perfect closure

Let `K` be a field of characteristic `p > 0`, and let `K'` be its perfect closure. It consists of
the elements `x` of the algebraic closure of `K` such that `x ^ p ^ e` belongs to `K` for some `e`.
If `K` has points on hypersurfaces, then so does `K'`
(`P0048.HasHypersurfacePoints.perfectClosure`). For the proof apply the automorphism `x ↦ x ^ p ^ e`
to the coefficients of a polynomial `f` over `K'`. If `e` is large, then the result is a polynomial
over `K`, and the roots of the order `p ^ e` of the coordinates of a zero of it are a zero of `f`.
-/

@[expose] public section

open MvPolynomial

universe u

namespace P0048

/-- A field of positive characteristic has no real closed extension field. -/
theorem not_isRealClosed_of_charP {K R : Type*} [Field K] [Field R] [Algebra K R] (p : ℕ)
    [hp : Fact p.Prime] [CharP K p] : ¬ IsRealClosed R := fun _ =>
  have : CharZero K := ((algebraMap K R).charZero_iff (algebraMap K R).injective).2 inferInstance
  hp.out.ne_zero (CharP.eq K ‹CharP K p› (CharP.ofCharZero K))

section

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] (p : ℕ) [Fact p.Prime] [CharP K p]

/-- For finitely many elements of the perfect closure of `K` there is a number `e` such that their
powers with the exponent `p ^ e` belong to `K`. -/
theorem exists_forall_pow_mem (S : Finset (perfectClosure K Ω)) :
    ∃ e : ℕ, ∀ x ∈ S, ∃ a : K, algebraMap K (perfectClosure K Ω) a = x ^ p ^ e := by
  classical
  have h₁ (x : perfectClosure K Ω) :
      ∃ e : ℕ, ∃ a : K, algebraMap K (perfectClosure K Ω) a = x ^ p ^ e := by
    obtain ⟨e, a, ha⟩ := (mem_perfectClosure_iff_pow_mem p).1 x.2
    exact ⟨e, a, Subtype.ext ha⟩
  choose e he using h₁
  refine ⟨S.sup e, fun x hx => ?_⟩
  obtain ⟨a, ha⟩ := he x
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := e) hx)
  exact ⟨a ^ p ^ d, by rw [map_pow, ha, ← pow_mul, ← pow_add, ← hd]⟩

/-- Let `s` be a polynomial over the perfect closure of `K` such that the powers of its coefficients
with the exponent `p ^ e` belong to `K`. Then these powers are the coefficients of a polynomial over
`K`. -/
theorem exists_map_eq_map_iterateFrobenius [CharP (perfectClosure K Ω) p] {e : ℕ}
    {s : Polynomial (perfectClosure K Ω)}
    (h : ∀ x ∈ s.coeffs, ∃ a : K, algebraMap K (perfectClosure K Ω) a = x ^ p ^ e) :
    ∃ s' : Polynomial K, s'.map (algebraMap K (perfectClosure K Ω)) =
      s.map (iterateFrobenius (perfectClosure K Ω) p e) := by
  refine (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts _).2 fun k => ?_)
  rw [Polynomial.coeff_map]
  by_cases hk : s.coeff k = 0
  · exact ⟨0, by rw [hk, map_zero, map_zero]⟩
  · exact h _ (Polynomial.coeff_mem_coeffs hk)

end

/-- **Points over the perfect closure.** If a field of positive characteristic has points on
hypersurfaces, then so does its perfect closure. -/
theorem HasHypersurfacePoints.perfectClosure {K : Type u} [Field K] (p : ℕ) [Fact p.Prime]
    [CharP K p] (hK : HasHypersurfacePoints K) :
    HasHypersurfacePoints (perfectClosure K (AlgebraicClosure K)) := by
  classical
  let Ω := AlgebraicClosure K
  let K' := _root_.perfectClosure K Ω
  have hΩ : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have hK' : CharP K' p := charP_of_injective_algebraMap (algebraMap K K').injective p
  intro n f hf _
  -- a polynomial `g` over `K`, whose coefficients are powers of those of `f`
  obtain ⟨e, he⟩ := exists_forall_pow_mem (K := K) (Ω := Ω) p (f.coeffs)
  obtain ⟨g, hg⟩ : ∃ g : MvPolynomial (Fin n) K,
      g.map (algebraMap K K') = f.map (iterateFrobenius K' p e) := by
    refine MvPolynomial.mem_range_map_iff_coeffs_subset.2 fun b hb => ?_
    obtain ⟨d, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hb
    rw [coeff_map]
    by_cases hd : f.coeff d = 0
    · exact ⟨0, by rw [hd, map_zero, map_zero]⟩
    · exact he _ (MvPolynomial.coeff_mem_coeffs d hd)
  -- the polynomial `g` defines an absolutely irreducible hypersurface
  have : IsAlgClosure K' Ω := ⟨inferInstance, inferInstance⟩
  let θ : AlgebraicClosure K' ≃ₐ[K'] Ω := IsAlgClosure.equiv K' _ _
  let ψ : AlgebraicClosure K' ≃+* Ω := θ.toRingEquiv.trans (iterateFrobeniusEquiv Ω p e)
  have hψ : g.map (algebraMap K Ω) =
      mapEquiv (Fin n) ψ (f.map (algebraMap K' (AlgebraicClosure K'))) := by
    have h₁ : algebraMap K Ω = (algebraMap K' Ω).comp (algebraMap K K') := rfl
    rw [h₁, ← MvPolynomial.map_map, hg, MvPolynomial.map_map, mapEquiv_apply, MvPolynomial.map_map]
    refine congrArg (fun φ : K' →+* Ω => f.map φ) (RingHom.ext fun a => ?_)
    change algebraMap K' Ω (a ^ p ^ e) = θ (algebraMap K' _ a) ^ p ^ e
    rw [θ.commutes, map_pow]
  have hg' : ((Ideal.span {g}).map (MvPolynomial.map (algebraMap K Ω))).IsPrime := by
    rw [Ideal.map_span, Set.image_singleton] at hf ⊢
    have h₁ := Ideal.map_isPrime_of_equiv (mapEquiv (Fin n) ψ) (I := Ideal.span
      {f.map (algebraMap K' (AlgebraicClosure K'))})
    rw [Ideal.map_span, Set.image_singleton] at h₁
    rw [hψ]
    exact h₁
  obtain ⟨x, hx⟩ := hK n g hg' fun R _ _ hR _ => (not_isRealClosed_of_charP (K := K) p hR).elim
  -- take roots of the coordinates
  let y (i : Fin n) : K' := (iterateFrobeniusEquiv K' p e).symm (algebraMap K K' (x i))
  have hy (i : Fin n) : iterateFrobenius K' p e (y i) = algebraMap K K' (x i) :=
    (iterateFrobeniusEquiv K' p e).apply_symm_apply _
  refine ⟨y, (iterateFrobenius K' p e).injective ?_⟩
  rw [map_zero, ← map_zero (algebraMap K K'), ← hx]
  have h₁ := MvPolynomial.map_eval (iterateFrobenius K' p e) y f
  have h₂ := MvPolynomial.map_eval (algebraMap K K') x g
  rw [h₁, h₂, hg]
  exact congrArg (fun z => eval z (f.map (iterateFrobenius K' p e))) (funext hy)

end P0048
