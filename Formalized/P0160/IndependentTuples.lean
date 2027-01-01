module

public import Formalized.P0160.CodimensionLimit
public import Formalized.P0160.Independence
public import Mathlib.Data.Finsupp.Encodable

/-!
# Algebraically independent tuples and places

Let `x` be a family of elements of a system with the position `0` that is algebraically independent
over the field `K` of the elements with support outside of an interval. Then it is algebraically
independent over the field of every other position
(`P0160.System.algebraicIndependent_sector`).

Let `p ≠ 0` be a position. By the theorem on two independent conditions
(`P0160.System.CodimData.ae_coll_eq_zero`) almost every place that is trivial on the fields of the
positions `0` and `p` has the following property: if `x i` and `x j` are two different members of
the family and `I` is a set of other members, then it is not possible that two polynomials with
coefficients of the position `p` give algebraic relations between the residues of `x i` and `x I`,
and between the residues of `x j` and `x I`, whose leading coefficients have nonzero residues
(`P0160.System.ae_not_two_relations`).
-/

@[expose] public section

open P0102 MeasureTheory Function

universe u w

namespace P0160

instance countable_addMonoidAlgebra (R G : Type*) [Semiring R] [Countable R] [Countable G] :
    Countable (AddMonoidAlgebra R G) :=
  Injective.countable (f := AddMonoidAlgebra.coeff) fun _ _ h => AddMonoidAlgebra.ext h

instance countable_mvPolynomial (σ R : Type*) [CommSemiring R] [Countable R] [Countable σ] :
    Countable (MvPolynomial σ R) :=
  countable_addMonoidAlgebra R (σ →₀ ℕ)

theorem countable_polynomial (R : Type*) [Semiring R] [Countable R] : Countable (Polynomial R) :=
  Injective.countable (f := fun q : Polynomial R => AddMonoidAlgebra.coeff q)
    fun _ _ h => AddMonoidAlgebra.ext h

/-- The value of a polynomial whose coefficients are polynomials in algebraically independent
elements. -/
theorem eval₂_aeval_eq {M L : Type*} [Field M] [Field L] [Algebra M L] {ι : Type*} {z : ι → L}
    (hz : AlgebraicIndependent M z) (y : L) (P : Polynomial (MvPolynomial ι M)) :
    P.eval₂ (MvPolynomial.aeval z : MvPolynomial ι M →ₐ[M] L).toRingHom y =
      Polynomial.aeval y (P.map hz.aevalEquiv.toRingEquiv.toRingHom) := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  rfl

/-- A relation between algebraically independent elements and an element that is algebraic over
them. -/
theorem exists_relation {M L : Type*} [Field M] [Field L] [Algebra M L] {ι : Type*} {z : ι → L}
    (hz : AlgebraicIndependent M z) {y : L}
    (hy : IsAlgebraic (Algebra.adjoin M (Set.range z)) y) :
    ∃ P : Polynomial (MvPolynomial ι M), P.natDegree ≠ 0 ∧
      MvPolynomial.aeval z P.leadingCoeff ≠ 0 ∧
        P.eval₂ (MvPolynomial.aeval z : MvPolynomial ι M →ₐ[M] L).toRingHom y = 0 := by
  obtain ⟨q, hq, hqy⟩ := hy
  let P := q.map hz.aevalEquiv.symm.toRingEquiv.toRingHom
  have hP : P ≠ 0 := (Polynomial.map_ne_zero_iff hz.aevalEquiv.symm.injective).2 hq
  have h1 : P.map hz.aevalEquiv.toRingEquiv.toRingHom = q := by
    have h2 : hz.aevalEquiv.toRingEquiv.toRingHom.comp hz.aevalEquiv.symm.toRingEquiv.toRingHom =
        RingHom.id _ := RingHom.ext fun c => hz.aevalEquiv.apply_symm_apply c
    rw [Polynomial.map_map, h2, Polynomial.map_id]
  have h2 : P.eval₂ (MvPolynomial.aeval z : MvPolynomial ι M →ₐ[M] L).toRingHom y = 0 := by
    rw [eval₂_aeval_eq hz, h1, hqy]
  have h3 : MvPolynomial.aeval z P.leadingCoeff ≠ 0 := fun h =>
    hP (Polynomial.leadingCoeff_eq_zero.1 ((injective_iff_map_eq_zero _).1 hz _ h))
  refine ⟨P, fun h => h3 ?_, h3, h2⟩
  rw [Polynomial.eq_C_of_natDegree_eq_zero h, Polynomial.eval₂_C] at h2
  rwa [Polynomial.leadingCoeff, h]

namespace System

variable {e : ℝ} {S : System.{w} e} {a b : ℚ}

/-- The monomials of an algebraically independent family are linearly independent. -/
theorem linearIndependent_monomials {K L : Type*} [Field K] [Field L] [Algebra K L] {ι : Type*}
    {x : ι → L} (h : AlgebraicIndependent K x) :
    LinearIndependent K fun m : ι →₀ ℕ => m.prod fun k n => x k ^ n := by
  have h1 := (MvPolynomial.basisMonomials ι K).linearIndependent.map'
    (MvPolynomial.aeval x).toLinearMap (LinearMap.ker_eq_bot.2 h)
  have h2 : (MvPolynomial.aeval x).toLinearMap ∘ MvPolynomial.basisMonomials ι K =
      fun m : ι →₀ ℕ => m.prod fun k n => x k ^ n := by
    funext m
    change MvPolynomial.aeval x (MvPolynomial.basisMonomials ι K m) = _
    rw [MvPolynomial.coe_basisMonomials, MvPolynomial.aeval_monomial, map_one, one_mul]
  rwa [h2] at h1

/-- If the monomials of a family are linearly independent, then the family is algebraically
independent. -/
theorem algebraicIndependent_of_monomials {K L : Type*} [Field K] [Field L] [Algebra K L]
    {ι : Type*} {x : ι → L}
    (h : LinearIndependent K fun m : ι →₀ ℕ => m.prod fun k n => x k ^ n) :
    AlgebraicIndependent K x := by
  refine (injective_iff_map_eq_zero _).2 fun g hg => ?_
  ext m
  by_cases hm : m ∈ g.support
  · refine (linearIndependent_iff'.1 h g.support (fun m => g.coeff m) ?_ m hm).trans (by simp)
    rw [← hg, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    exact Finset.sum_congr rfl fun m _ => Algebra.smul_def _ _
  · rw [MvPolynomial.notMem_support_iff.1 hm]
    simp

theorem algebraicIndependent_sector {i j : ℚ} (hi : a < i ∧ i < b) (hij : i ≠ j) {ι : Type*}
    {x : ι → S.L} (hx : ∀ k, x k ∈ S.sector a b {i})
    (h : AlgebraicIndependent (S.sector a b ∅) x) : AlgebraicIndependent (S.sector a b {j}) x :=
  algebraicIndependent_of_monomials (linearIndependent_sector hi hij
    (fun _ => prod_mem fun k _ => pow_mem (hx k) _) (linearIndependent_monomials h))

section Data

variable {ι : Type*} {x : ι → S.L} {d : ℕ} {f : Fin d → ι} {i j : ι}

/-- The monomials in some members of an algebraically independent family are linearly
independent. -/
theorem linearIndependent_boxMon (h : AlgebraicIndependent (S.sector a b ∅) x) (hf : Injective f)
    (hij : i ≠ j) (hi : ∀ l, f l ≠ i) (hj : ∀ l, f l ≠ j) (D : ℕ) :
    LinearIndependent (S.sector a b ∅) fun ν : (Fin d → Fin (D + 1)) × Fin (D + 1) × Fin (D + 1) =>
      boxMon (fun l => x (f l)) (x i) (x j) ν := by
  classical
  let E (ν : (Fin d → Fin (D + 1)) × Fin (D + 1) × Fin (D + 1)) : ι →₀ ℕ :=
    ∑ l, Finsupp.single (f l) (ν.1 l : ℕ) + (Finsupp.single i (ν.2.1 : ℕ) +
      Finsupp.single j (ν.2.2 : ℕ))
  have hE1 (ν) (l) : E ν (f l) = ν.1 l := by
    simp only [E, add_apply, sum_apply, Finsupp.single_apply, hf.eq_iff, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, hi l, hj l, ite_false, add_zero]
  have hE2 (ν) : E ν i = ν.2.1 := by
    simp only [E, add_apply, sum_apply, Finsupp.single_apply, fun l => (hi l).symm, hij, ite_true,
      ite_false, Finset.sum_const_zero, zero_add, add_zero]
  have hE3 (ν) : E ν j = ν.2.2 := by
    simp only [E, add_apply, sum_apply, Finsupp.single_apply, fun l => (hj l).symm, hij.symm,
      ite_true, ite_false, Finset.sum_const_zero, zero_add]
  have hEinj : Injective E := fun ν ν' hν => by
    refine Prod.ext (funext fun l => Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
    · rw [← hE1, ← hE1, hν]
    · rw [← hE2, ← hE2, hν]
    · rw [← hE3, ← hE3, hν]
  have h3 := (linearIndependent_monomials h).comp E hEinj
  convert h3 with ν
  have h1 := MvPolynomial.aeval_monomial x (E ν) (1 : S.sector a b ∅)
  rw [map_one (algebraMap (S.sector a b ∅) S.L), one_mul] at h1
  refine Eq.trans ?_ h1
  have h2 : MvPolynomial.monomial (E ν) (1 : S.sector a b ∅) =
      (∏ l, MvPolynomial.X (f l) ^ (ν.1 l : ℕ)) *
        (MvPolynomial.X i ^ (ν.2.1 : ℕ) * MvPolynomial.X j ^ (ν.2.2 : ℕ)) := by
    simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul,
      ← MvPolynomial.monomial_sum_one]
    rfl
  rw [h2, boxMon]
  simp only [map_mul, map_prod, map_pow, MvPolynomial.aeval_X]

/-- The data for the theorem on two independent conditions. -/
noncomputable def relationData {p : ℚ} (hx : ∀ k, x k ∈ S.sector a b {0})
    (h : AlgebraicIndependent (S.sector a b ∅) x) (hf : Injective f) (hij : i ≠ j)
    (hi : ∀ l, f l ≠ i) (hj : ∀ l, f l ≠ j)
    {P Q : Polynomial (MvPolynomial (Fin d) (S.sector a b {p}))} (hP : P.natDegree ≠ 0)
    (hQ : Q.natDegree ≠ 0) : CodimData S a b p d where
  z l := x (f l)
  y₁ := x i
  y₂ := x j
  p := P
  r := Q
  δ₁ := P.natDegree - 1
  δ₂ := Q.natDegree - 1
  hδ₁ := (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hP)).symm
  hδ₂ := (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hQ)).symm
  hz _ := hx _
  hy₁ := hx i
  hy₂ := hx j
  hli := linearIndependent_boxMon h hf hij hi hj

end Data

/-- The property of almost all places that are trivial on the fields of two positions. -/
theorem ae_not_two_relations [Countable S.L] (R : S.H.Repr) (h0 : a < 0 ∧ 0 < b) {ι : Type}
    [Countable ι] {x : ι → S.L} (hx : ∀ k, x k ∈ S.sector a b {0})
    (h : AlgebraicIndependent (S.sector a b ∅) x) (p : Pos a b) :
    ∀ᵐ w ∂R.ν, IsTrivial R a b {0} w → IsTrivial R a b {p.1} w →
      ∀ (d : ℕ) (f : Fin d → ι) (i j : ι)
        (P Q : Polynomial (MvPolynomial (Fin d) (S.sector a b {p.1}))),
        Injective f → i ≠ j → (∀ l, f l ≠ i) → (∀ l, f l ≠ j) → P.natDegree ≠ 0 →
          Q.natDegree ≠ 0 → R.abv w (MvPolynomial.aeval (fun l => x (f l)) P.leadingCoeff) = 1 →
            R.abv w (MvPolynomial.aeval (fun l => x (f l)) Q.leadingCoeff) = 1 →
              R.abv w (val (fun l => x (f l)) (x i) P) < 1 →
                ¬ R.abv w (val (fun l => x (f l)) (x j) Q) < 1 := by
  have h1 : ∀ᵐ w ∂R.ν, ∀ (d : ℕ) (f : Fin d → ι) (i j : ι)
      (P Q : Polynomial (MvPolynomial (Fin d) (S.sector a b {p.1}))) (hf : Injective f)
        (hij : i ≠ j) (hi : ∀ l, f l ≠ i) (hj : ∀ l, f l ≠ j) (hP : P.natDegree ≠ 0)
          (hQ : Q.natDegree ≠ 0),
            (relationData hx h hf hij hi hj hP hQ).coll R (RingHom.id S.L) w = 0 := by
    have hcount (d : ℕ) := countable_polynomial (MvPolynomial (Fin d) (S.sector a b {p.1}))
    refine ae_all_iff.2 fun d => ae_all_iff.2 fun f => ae_all_iff.2 fun i => ae_all_iff.2 fun j =>
      ae_all_iff.2 fun P => ae_all_iff.2 fun Q => ?_
    by_cases hc : Injective f ∧ i ≠ j ∧ (∀ l, f l ≠ i) ∧ (∀ l, f l ≠ j) ∧ P.natDegree ≠ 0 ∧
        Q.natDegree ≠ 0
    · obtain ⟨hf, hij, hi, hj, hP, hQ⟩ := hc
      exact ((relationData hx h hf hij hi hj hP hQ).ae_coll_eq_zero R h0 p.2).mono
        fun w hw _ _ _ _ _ _ => hw
    · exact .of_forall fun w h1 h2 h3 h4 h5 h6 => absurd ⟨h1, h2, h3, h4, h5, h6⟩ hc
  have hM := algebraicIndependent_sector h0 p.2.2.symm hx h
  filter_upwards [h1] with w hw hw0 hwp d f i j P Q hf hij hi hj hP hQ hlP hlQ hvP hvQ
  -- the values do not vanish
  have key {i : ι} (hi : ∀ l, f l ≠ i) {P : Polynomial (MvPolynomial (Fin d) (S.sector a b {p.1}))}
      (hP : P.natDegree ≠ 0) : val (fun l => x (f l)) (x i) P ≠ 0 := by
    have h2 : AlgebraicIndependent (S.sector a b {p.1}) fun l => x (f l) := hM.comp f hf
    rw [val, eval₂_aeval_eq h2]
    have h3 : Transcendental (Algebra.adjoin (S.sector a b {p.1}) (Set.range fun l => x (f l)))
        (x i) := by
      have h4 := hM.transcendental_adjoin (s := Set.range f) (i := i) (by
        rintro ⟨l, hl⟩
        exact hi l hl)
      rwa [← Set.range_comp] at h4
    refine (transcendental_iff.1 h3 _).mt ?_
    rw [Polynomial.map_eq_zero_iff h2.aevalEquiv.injective]
    rintro rfl
    exact hP Polynomial.natDegree_zero
  have h2 := hw d f i j P Q hf hij hi hj hP hQ
  have h3 {c : S.L} (hc : c ≠ 0) (hc1 : R.abv w c < 1) : 0 < -lg R w c :=
    neg_pos.2 (Real.log_neg ((R.abv w).pos hc) hc1)
  have h4 : 0 < (relationData hx h hf hij hi hj hP hQ).coll R (RingHom.id S.L) w := by
    rw [CodimData.coll, ite_eq_left ⟨hw0, hwp, hlP, hlQ⟩]
    exact lt_max_of_lt_right (lt_min (h3 (key hi hP) hvP) (h3 (key hj hQ) hvQ))
  exact h4.ne' h2

end System

end P0160
