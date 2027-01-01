module

public import Formalized.P0160.Divisor

/-!
# Functions over an extension of transcendence degree one

Let `T` be an algebraically closed field of elements with the position `0`, and let `t` be a further
element with the position `0`. We consider finitely many functions of the position whose constants
are algebraic over `T(t)`. There is a generic point of a plane curve over `T` such that a common
multiple of these functions consists of polynomials in this point whose coefficients are functions
of the position with constants in `T` (`P0160.System.exists_genericPoint`).
-/

@[expose] public section

open P0102 Function
open scoped IntermediateField

universe w

namespace P0160.System

variable {e : ℝ} {S : System.{w} e} {a b : ℚ} {T : Subfield S.L}

/-- **The reduction to a curve.** -/
theorem exists_genericPoint (hT : T ≤ S.sector a b {0}) [IsAlgClosed T] {t : S.L}
    (ht : t ∈ S.sector a b {0}) (htT : t ∉ T) {T₁ : Subfield S.L} (hT₁ : T₁ ≤ S.sector a b {0})
    (halg : ∀ c ∈ T₁, IsAlgebraic T⟮t⟯ c) {k : ℕ} {z : Fin k → Pos a b → S.L}
    (hz : ∀ i, z i ∈ rep S a b T₁) :
    ∃ (Γ : GenericPoint S a b T) (h : S.L) (N : ℕ) (Φ : Fin k → Fin N × Fin Γ.D → rep S a b T),
      h ≠ 0 ∧ ∀ i p, Γ.polyVal (Φ i) p = h * z i p := by
  classical
  choose ι hι X Y hX hY hzXY using fun i => exists_sum_of_mem_rep (hz i)
  have htr : Transcendental T t := fun h => htT (mem_of_isAlgebraic h)
  obtain ⟨t', ht', z', hz', G, hG, h1, h2, h3, h4⟩ := exists_curve_model_of_isAlgebraic htr
    (y := fun j : Σ i, ι i => X j.1 j.2) fun j => halg _ (hX _ _)
  -- the generic point belongs to the position `0`
  have hle {c : S.L}
      (hc : c ∈ IntermediateField.adjoin T (insert t (Set.range fun j : Σ i, ι i => X j.1 j.2))) :
      c ∈ S.sector a b {0} := by
    let M : IntermediateField T S.L :=
      { S.sector a b {0} with algebraMap_mem' := fun c => hT c.2 }
    have h5 : IntermediateField.adjoin T (insert t (Set.range fun j : Σ i, ι i => X j.1 j.2)) ≤
        M := by
      rw [IntermediateField.adjoin_le_iff]
      rintro x (rfl | ⟨j, rfl⟩)
      exacts [ht, hT₁ (hX _ _)]
    exact h5 hc
  have hD : 0 < G.natDegree := by
    rcases Nat.eq_zero_or_pos G.natDegree with h | h
    · rw [Polynomial.eq_one_of_monic_natDegree_zero hG h, map_one] at h1
      exact absurd h1 one_ne_zero
    · exact h
  have ht'T : t' ∉ T := by
    intro h
    have h5 := linearIndependent_iff'.1 h3 {(0, ⟨0, hD⟩), (1, ⟨0, hD⟩)}
      (fun ν => if ν.1 = 0 then -⟨t', h⟩ else 1) (by
        rw [Finset.sum_pair (fun h => by simp at h)]
        simp only [ite_true, pow_zero, mul_one, one_ne_zero, ite_false, pow_one, one_smul]
        change -t' * 1 + t' = 0
        ring) (1, ⟨0, hD⟩) (by simp)
    simp at h5
  let E := Polynomial.Bivariate.equivMvPolynomial T
  have hev (P : Polynomial (Polynomial T)) :
      MvPolynomial.aeval ![t', z'] (E P) = Polynomial.aevalAeval t' z' P := by
    have h5 := aevalAeval_equivMvPolynomial_symm ![t', z'] (E P)
    rw [E.symm_apply_apply] at h5
    exact h5.symm
  let Γ : GenericPoint S a b T :=
    { x := ![t', z']
      x_mem := fun k => by
        fin_cases k
        exacts [hle ht', hle hz']
      x_notMem := ht'T
      G := E G
      monic := by
        rw [E.symm_apply_apply]
        exact hG
      D := G.natDegree
      natDegree_eq := by rw [E.symm_apply_apply]
      aeval_eq := by rw [hev, h1]
      aeval_pderiv := by
        rw [Polynomial.Bivariate.pderiv_one_equivMvPolynomial, hev]
        exact h2
      linearIndependent := h3 }
  -- the constants as polynomials in the generic point
  choose P Q hQ hPQ using h4
  let h : S.L := ∏ j, Polynomial.aeval t' (Q j)
  let F (j : Σ i, ι i) : Polynomial (Polynomial T) :=
    (P j * Polynomial.C (∏ i ∈ Finset.univ.erase j, Q i)) %ₘ G
  have hF (j : Σ i, ι i) : Polynomial.aevalAeval t' z' (F j) = h * X j.1 j.2 := by
    have h5 : Polynomial.aevalAeval t' z' (P j * Polynomial.C (∏ i ∈ Finset.univ.erase j, Q i)) =
        h * X j.1 j.2 := by
      rw [map_mul, ← hPQ, Polynomial.aevalAeval_C, map_prod, mul_right_comm,
        Finset.mul_prod_erase _ (fun i => Polynomial.aeval t' (Q i)) (Finset.mem_univ j)]
    rw [← h5]
    conv_rhs => rw [← Polynomial.modByMonic_add_div (P j *
      Polynomial.C (∏ i ∈ Finset.univ.erase j, Q i)) G, map_add, map_mul, h1, zero_mul, add_zero]
  have hFdeg (j) : (F j).natDegree < G.natDegree := by
    refine Polynomial.natDegree_modByMonic_lt _ hG fun h => ?_
    rw [h, Polynomial.natDegree_one] at hD
    exact lt_irrefl _ hD
  let N := (Finset.univ.sup fun j => (F j).support.sup fun n => ((F j).coeff n).natDegree) + 1
  have hN (j n) : ((F j).coeff n).natDegree < N := by
    by_cases hn : n ∈ (F j).support
    · exact Nat.lt_succ_of_le ((Finset.le_sup (f := fun n => ((F j).coeff n).natDegree) hn).trans
        (Finset.le_sup (f := fun j => (F j).support.sup fun n => ((F j).coeff n).natDegree)
          (Finset.mem_univ j)))
    · simp [Polynomial.notMem_support_iff.1 hn, N]
  let Φ (i : Fin k) (ν : Fin N × Fin G.natDegree) : rep S a b T :=
    ⟨∑ l, (fun _ => ((((F ⟨i, l⟩).coeff ν.2).coeff ν.1 : T) : S.L)) *
      fun p : Pos a b => S.copy a b 0 p (Y i l), sum_mem fun l _ =>
        mul_mem (const_mem_rep (Subtype.coe_prop _)) (copy_mem_rep (hY i l))⟩
  refine ⟨Γ, h, N, Φ, Finset.prod_ne_zero_iff.2 fun j _ => hQ j, fun i p => ?_⟩
  have h5 (l : ι i) : h * X i l = ∑ ν : Fin N × Fin G.natDegree,
      ((((F ⟨i, l⟩).coeff ν.2).coeff ν.1 : T) : S.L) * (t' ^ (ν.1 : ℕ) * z' ^ (ν.2 : ℕ)) := by
    rw [← hF ⟨i, l⟩, aevalAeval_eq_sum _ (hFdeg _) (hN _), Finset.sum_product,
      Fintype.sum_prod_type, Finset.sum_range]
    rfl
  have h6 : Γ.polyVal (Φ i) p = ∑ ν : Fin N × Fin G.natDegree, (∑ l,
      ((((F ⟨i, l⟩).coeff ν.2).coeff ν.1 : T) : S.L) * S.copy a b 0 p (Y i l)) *
        (t' ^ (ν.1 : ℕ) * z' ^ (ν.2 : ℕ)) := by
    refine Finset.sum_congr rfl fun ν _ => ?_
    congr 1
    exact Finset.sum_apply _ _ _
  rw [h6, hzXY, Finset.mul_sum]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← mul_assoc, h5, Finset.sum_mul]
  exact Finset.sum_congr rfl fun ν _ => by ring

end P0160.System
