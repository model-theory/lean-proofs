module

public import Formalized.P0048.Defs
public import Formalized.P0089.Defs
import Formalized.P0048.Hypersurface
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Data.Nat.PadicValNat
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion

/-!
# P0048: tests of the definitions

The theorems of this file are not used in the proof. They show by examples that the definitions of
`Formalized.P0048.Defs` mean what they should.

* `P0048.isPRC_iff_isPAC`: a field without orders is pseudo real closed if and only if it is
  pseudo-algebraically closed in the sense of `Formalized.P0089.Defs`.
* `P0048.isPRC_of_isRealClosed` and `P0048.isPRC_of_isAlgClosed`: real closed fields and
  algebraically closed fields are pseudo real closed.
* `P0048.not_isPRC_rat`: the field of the rational numbers is not pseudo real closed. The curve
  `x ^ 2 + y ^ 2 = 3` has real points, but no rational points.
* `P0048.isBounded_of_finite`: a field that has only finitely many algebraic extensions in its
  algebraic closure is bounded.
-/

@[expose] public section

open MvPolynomial

universe u

namespace P0048

/-- A field without orders is pseudo real closed if and only if it is pseudo-algebraically closed. A
field `K` has no orders if and only if no extension field of `K` is real closed. -/
theorem isPRC_iff_isPAC (K : Type u) [Field K]
    (hK : ∀ (R : Type u) [Field R] [Algebra K R], ¬ IsRealClosed R) :
    IsPRC K ↔ P0089.IsPAC K :=
  ⟨fun h n I hI => h n I hI fun R _ _ hR => absurd hR (hK R), fun h n I hI _ => h n I hI⟩

/-- Real closed fields are pseudo real closed. -/
theorem isPRC_of_isRealClosed (K : Type u) [Field K] [IsRealClosed K] : IsPRC K := by
  intro n I _ h
  obtain ⟨x, hx, -⟩ := h K inferInstance inferInstance
  exact ⟨x, fun f hf => hx f hf⟩

/-- Algebraically closed fields are pseudo real closed. -/
theorem isPRC_of_isAlgClosed (K : Type u) [Field K] [IsAlgClosed K] : IsPRC K := by
  intro n I hI _
  have hne : I ≠ ⊤ := fun h => hI.ne_top (by rw [h, Ideal.map_top])
  by_contra! hno
  refine hne ?_
  have hzero : zeroLocus K I = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    obtain ⟨f, hf, hfx⟩ := hno x
    exact hfx (by simpa using (mem_zeroLocus_iff.1 hx) f hf)
  have h₁ := vanishingIdeal_zeroLocus_eq_radical (k := K) (K := K) I
  rw [hzero] at h₁
  have h₂ : I.radical = ⊤ := h₁.symm.trans vanishingIdeal_empty
  exact Ideal.radical_eq_top.1 h₂

/-- A field with only finitely many algebraic extensions in its algebraic closure is bounded. -/
theorem isBounded_of_finite (K : Type u) [Field K]
    [Finite (IntermediateField K (AlgebraicClosure K))] : IsBounded K := fun _ => Set.toFinite _

/-! ### The rational numbers -/

/-- No rational numbers satisfy `x ^ 2 + y ^ 2 = 3`. -/
theorem rat_sq_add_sq_ne_three (x y : ℚ) : x ^ 2 + y ^ 2 ≠ 3 := by
  intro h
  have hx : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have hy : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_nz
  have h₁ : ((x.num * y.den) ^ 2 + (y.num * x.den) ^ 2 : ℤ) = 3 * (x.den * y.den) ^ 2 := by
    have h₂ : ((x.num / x.den) ^ 2 + (y.num / y.den) ^ 2 : ℚ) = 3 := by
      rw [Rat.num_div_den, Rat.num_div_den, h]
    field_simp at h₂
    have h₃ : ((x.num * y.den) ^ 2 + (y.num * x.den) ^ 2 : ℚ) = 3 * (x.den * y.den) ^ 2 := by
      linear_combination h₂
    exact_mod_cast h₃
  have h₂ : 3 * (x.den * y.den) ^ 2 =
      (x.num * y.den).natAbs ^ 2 + (y.num * x.den).natAbs ^ 2 := by
    zify
    rw [sq_abs, sq_abs]
    exact_mod_cast h₁.symm
  have hd : (x.den * y.den) ^ 2 ≠ 0 := pow_ne_zero _ (mul_ne_zero x.den_nz y.den_nz)
  have h₃ := Nat.eq_sq_add_sq_iff.1 ⟨_, _, h₂⟩ (q := 3)
    (Nat.mem_primeFactors.2 ⟨Nat.prime_three, dvd_mul_right _ _, mul_ne_zero three_ne_zero hd⟩)
    (by norm_num)
  rw [Nat.padicValNat_def, ← Nat.factorization_def _ Nat.prime_three,
    Nat.factorization_mul three_ne_zero hd, Nat.factorization_pow, add_apply,
    smul_apply, Nat.Prime.factorization_self Nat.prime_three, smul_eq_mul] at h₃
  exact (Nat.not_even_iff_odd.2 ⟨_, add_comm _ _⟩) h₃

/-- The polynomial `X₀ ^ 2 + X₁ ^ 2 - 3`. -/
noncomputable def conic (K : Type*) [CommRing K] : MvPolynomial (Fin 2) K :=
  X 0 ^ 2 + X 1 ^ 2 - 3

/-- The polynomial `X₀ ^ 2 + X₁ ^ 2 - 3` is irreducible over every algebraically closed field of
characteristic zero. -/
theorem irreducible_conic (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] :
    Irreducible (conic K) := by
  obtain ⟨s, hs⟩ := IsAlgClosed.isSquare (3 : K)
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hs
  let P : Ideal (MvPolynomial (Fin 1) K) := RingHom.ker (eval fun _ => s)
  have hP : P.IsPrime := RingHom.ker_isPrime _
  let b : MvPolynomial (Fin 1) K := X 0 ^ 2 - 3
  let f : Polynomial (MvPolynomial (Fin 1) K) := Polynomial.X ^ 2 + Polynomial.C b
  have hf : finSuccEquiv K 1 (rename (Equiv.swap 0 1) (conic K)) = f := by
    have h1 : (1 : Fin 2) = Fin.succ 0 := rfl
    simp only [conic, map_sub, map_add, map_pow, rename_X, Equiv.swap_apply_left,
      Equiv.swap_apply_right, h1, finSuccEquiv_X_succ, finSuccEquiv_X_zero, map_ofNat, f, b]
    ring
  have hs2 : s ^ 2 = 3 := by rw [pow_two, ← hs]
  have hbP : b ∈ P := by
    rw [RingHom.mem_ker]
    simp [b, hs2]
  -- a homomorphism to the dual numbers shows that `b` has a simple zero at `s`
  have hb : b ∉ P ^ 2 := by
    intro h
    let d : MvPolynomial (Fin 1) K →ₐ[K] DualNumber K :=
      aeval fun _ => TrivSqZeroExt.inl s + DualNumber.eps
    have hd (q : MvPolynomial (Fin 1) K) : (d q).fst = eval (fun _ => s) q := by
      have : (TrivSqZeroExt.fstHom K K K).comp d = aeval fun _ => s := by
        ext i
        simp [d]
      exact (DFunLike.congr_fun this q).trans (by rw [aeval_eq_eval])
    have hker : P ^ 2 ≤ RingHom.ker d.toRingHom := by
      rw [pow_two, Ideal.mul_le]
      intro q hq r hr
      rw [RingHom.mem_ker] at hq hr ⊢
      have hq' := (hd q).trans hq
      have hr' := (hd r).trans hr
      refine (map_mul d q r).trans ?_
      ext <;> simp [hq', hr']
    have h₂ := congrArg TrivSqZeroExt.snd (RingHom.mem_ker.1 (hker h))
    have h3 : (3 : DualNumber K) = TrivSqZeroExt.inl 3 := rfl
    simp [d, b, pow_two, h3, ← two_mul, hs0] at h₂
  have hmonic : f.Monic := Polynomial.monic_X_pow_add_C b two_ne_zero
  have hdeg : f.degree = 2 := Polynomial.degree_X_pow_add_C two_pos b
  have hirr : Irreducible f := by
    refine Polynomial.irreducible_of_eisenstein_criterion hP ?_ (fun n hn => ?_) ?_ ?_
      hmonic.isPrimitive
    · rw [hmonic.leadingCoeff]
      exact fun h => hP.ne_top (P.eq_top_iff_one.2 h)
    · rw [hdeg] at hn
      have hn2 : n < 2 := by exact_mod_cast hn
      interval_cases n
      · simpa [f] using hbP
      · simp [f, Polynomial.coeff_X_pow]
    · rw [hdeg]
      exact two_pos
    · simpa [f] using hb
  rw [← hf] at hirr
  exact (MulEquiv.irreducible_iff ((renameEquiv K (Equiv.swap (0 : Fin 2) 1)).trans
    (finSuccEquiv K 1))).1 hirr

/-- **The field of the rational numbers is not pseudo real closed.** -/
theorem not_isPRC_rat : ¬ IsPRC ℚ := by
  intro h
  obtain ⟨x, hx⟩ := h.hasHypersurfacePoints 2 (conic ℚ) (by
    have h₁ : (Ideal.span {conic ℚ}).map (MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ))) =
        Ideal.span {conic (AlgebraicClosure ℚ)} := by
      rw [Ideal.map_span, Set.image_singleton]
      simp [conic]
    rw [h₁]
    have h₂ := irreducible_conic (AlgebraicClosure ℚ)
    exact (Ideal.span_singleton_prime h₂.ne_zero).2 h₂.prime) fun R _ _ hR _ => by
      have h3 : IsSquare (3 : R) := by
        refine (IsRealClosed.isSquare_or_isSquare_neg (3 : R)).resolve_right fun h => ?_
        have hsum : IsSumSq ((1 : R) + (1 + -3)) :=
          (IsSquare.one.isSumSq).add ((IsSquare.one.isSumSq).add h.isSumSq)
        refine IsSumSq.one_add_ne_zero hsum ?_
        norm_num
      obtain ⟨s, hs⟩ := h3
      have hchar : CharZero R := charZero_of_injective_algebraMap (algebraMap ℚ R).injective
      have hs0 : s ≠ 0 := by
        rintro rfl
        simp at hs
      refine ⟨![s, 0], ?_, 0, ?_⟩
      · simp [conic, pow_two, ← hs]
      · have h₂ : pderiv (0 : Fin 2) (3 : MvPolynomial (Fin 2) ℚ) = 0 :=
          Derivation.map_natCast (pderiv 0) 3
        simpa [conic, pderiv_X, Derivation.leibniz_pow, h₂] using hs0
  refine rat_sq_add_sq_ne_three (x 0) (x 1) ?_
  have h₁ : x 0 ^ 2 + x 1 ^ 2 - 3 = 0 := by simpa [conic] using hx
  exact sub_eq_zero.1 h₁

end P0048
