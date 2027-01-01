module

public import Formalized.P0087.Additive
public import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots

/-!
# Additive polynomials with given zeros, and sums over orbits

* `P0087.isAdditive_prod_X_sub_C`: let `V` be a finite additive subgroup of a field. Then the
  polynomial `∏ v ∈ V, (X - v)` is additive.
* `P0087.exists_linearIndependent_inv_sub`: let `z i` be finitely many different elements of a field
  `Ω` of characteristic `p`, and let `F` be an infinite subfield. Then there is an element `u` of
  `F` such that the elements `1 / (u - z i)` are linearly independent over the prime field.
* `P0087.sum_eq_zero_of_forall_dvd`: let `π` be a permutation of a finite set, all of whose orbits
  have a length that is divisible by `p`, and let `c` be a function with values in a ring of
  characteristic `p` that is constant on the orbits. Then the sum of all values of `c` is `0`.
-/

@[expose] public section

open Polynomial

namespace P0087

/-! ### The polynomial with a given group of zeros -/

/-- Let `V` be a finite additive subgroup of a field. Then the polynomial `∏ v ∈ V, (X - v)` is
additive. -/
theorem isAdditive_prod_X_sub_C {Ω : Type*} [Field Ω] (V : AddSubgroup Ω) [Fintype V] :
    IsAdditive (∏ v : V, (X - C (v : Ω))) := by
  have h1 (a : Ω[X][X]) :
      aeval a (∏ v : V, (X - C (v : Ω))) = ∏ v : V, (a - C (C (v : Ω))) := by
    rw [map_prod]
    exact Finset.prod_congr rfl fun v _ => by
      rw [map_sub, aeval_X, aeval_C]; rfl
  rw [IsAdditive, h1, h1, h1]
  -- both sides have the same leading term, and they agree at the elements of `V`
  set A : Ω[X][X] := ∏ v : V, (X + C X - C (C (v : Ω))) with hA
  set B : Ω[X][X] := ∏ v : V, (X - C (C (v : Ω))) with hB
  set c : Ω[X] := ∏ v : V, (X - C (v : Ω)) with hc
  have hc' : ∏ v : V, (C X - C (C (v : Ω)) : Ω[X][X]) = C c := by
    rw [hc, map_prod]
    exact Finset.prod_congr rfl fun v _ => by rw [C_sub]
  have hA' : A = ∏ v : V, (X - C (C (v : Ω) - X)) :=
    Finset.prod_congr rfl fun v _ => by rw [C_sub]; ring
  have hAm : A.Monic := hA' ▸ monic_prod_X_sub_C _ _
  have hBm : B.Monic := monic_prod_X_sub_C _ _
  have hAn : A.natDegree = Fintype.card V := by
    rw [hA', natDegree_finsetProd_X_sub_C_eq_card]; rfl
  have hBn : B.natDegree = Fintype.card V := by
    rw [hB, natDegree_finsetProd_X_sub_C_eq_card]; rfl
  have hV : 0 < Fintype.card V := Fintype.card_pos
  rw [hc', ← sub_eq_zero]
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun v : V => C (v : Ω))
    (fun v w h => Subtype.ext (C_injective h)) (fun v => ?_) ?_
  · have h2 : A.eval (C (v : Ω)) = c := by
      rw [hA, eval_prod, hc]
      refine Fintype.prod_equiv (Equiv.subRight v) _ _ fun w => ?_
      simp only [eval_sub, eval_add, eval_X, eval_C, Equiv.subRight_apply, AddSubgroup.coe_sub,
        map_sub]
      ring
    have h3 : B.eval (C (v : Ω)) = 0 := by
      rw [hB, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp)
    rw [eval_sub, eval_add, h2, h3, eval_C, zero_add, sub_self]
  · rw [show A - (B + C c) = (A - B) - C c by ring, natDegree_sub_C]
    rcases eq_or_ne (A - B) 0 with h0 | h0
    · rw [h0, natDegree_zero]; exact hV
    · have h2 : (A - B).degree < A.degree :=
        degree_sub_lt_left (by rw [degree_eq_natDegree hAm.ne_zero, degree_eq_natDegree hBm.ne_zero,
          hAn, hBn]) hAm.ne_zero (by rw [hAm.leadingCoeff, hBm.leadingCoeff])
      rw [← hAn]
      exact natDegree_lt_natDegree h0 h2

/-! ### Linear independence -/

/-- Let `z i` be finitely many different elements of a field `Ω` of characteristic `p`, and let `F`
be an infinite subfield. Then there is an element `u` of `F` such that the elements `1 / (u - z i)`
are linearly independent over the prime field. -/
theorem exists_linearIndependent_inv_sub {p : ℕ} [Fact p.Prime] {F Ω : Type*} [Field F] [Field Ω]
    [Algebra F Ω] [Infinite F] [Algebra (ZMod p) Ω] {I : Type*} [Fintype I] {z : I → Ω}
    (hz : Function.Injective z) :
    ∃ u : F, (∀ i, algebraMap F Ω u ≠ z i) ∧
      LinearIndependent (ZMod p) fun i => (algebraMap F Ω u - z i)⁻¹ := by
  classical
  -- for every linear combination of the functions `1 / (X - z i)`, its numerator
  let Q (c : I → ZMod p) : Ω[X] :=
    ∑ i, C (algebraMap (ZMod p) Ω (c i)) * ∏ j ∈ Finset.univ.erase i, (X - C (z j))
  have hQ (c : I → ZMod p) (i : I) (hi : c i ≠ 0) : Q c ≠ 0 := fun h0 => by
    have h1 : (Q c).eval (z i) =
        algebraMap (ZMod p) Ω (c i) * ∏ j ∈ Finset.univ.erase i, (z i - z j) := by
      rw [eval_finsetSum, Finset.sum_eq_single i]
      · simp [eval_prod]
      · intro j _ hj
        rw [eval_mul, eval_prod, Finset.prod_eq_zero (i := i) (Finset.mem_erase.2 ⟨hj.symm,
          Finset.mem_univ i⟩) (by simp), mul_zero]
      · exact fun h => absurd (Finset.mem_univ i) h
    rw [h0, eval_zero] at h1
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.2 fun j hj => ?_) h1.symm
    · rwa [Ne, map_eq_zero]
    · exact sub_ne_zero.2 fun h => (Finset.ne_of_mem_erase hj) (hz h).symm
  -- an element of `F` that is not a zero of these polynomials
  let R : Ω[X] := (∏ i, (X - C (z i))) * ∏ c ∈ Finset.univ.filter fun c => Q c ≠ 0, Q c
  have hR : R ≠ 0 := mul_ne_zero (monic_prod_X_sub_C _ _).ne_zero
    (Finset.prod_ne_zero_iff.2 fun c hc => (Finset.mem_filter.1 hc).2)
  obtain ⟨u, hu⟩ : ∃ u : F, R.eval (algebraMap F Ω u) ≠ 0 := by
    have h1 : {u : F | R.eval (algebraMap F Ω u) = 0}.Finite :=
      (R.roots.toFinset.finite_toSet.preimage
        (algebraMap F Ω).injective.injOn).subset fun u hu => by
          simpa [hR] using hu
    obtain ⟨u, hu⟩ := h1.infinite_compl.nonempty
    exact ⟨u, hu⟩
  rw [eval_mul, mul_ne_zero_iff, eval_prod, eval_prod, Finset.prod_ne_zero_iff,
    Finset.prod_ne_zero_iff] at hu
  have hu1 (i : I) : algebraMap F Ω u - z i ≠ 0 := by simpa using hu.1 i (Finset.mem_univ i)
  refine ⟨u, fun i h => hu1 i (sub_eq_zero.2 h), Fintype.linearIndependent_iff.2 fun c hc i => ?_⟩
  by_contra hi
  refine hu.2 c (Finset.mem_filter.2 ⟨Finset.mem_univ _, hQ c i hi⟩) ?_
  have h1 : (Q c).eval (algebraMap F Ω u) =
      (∏ j, (algebraMap F Ω u - z j)) * ∑ i, c i • (algebraMap F Ω u - z i)⁻¹ := by
    rw [eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_mul, eval_C, eval_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      Algebra.smul_def]
    simp only [eval_sub, eval_X, eval_C]
    have := hu1 i
    field_simp
  rw [h1, hc, mul_zero]

/-! ### Sums over orbits -/

/-- Let `π` be a permutation of a finite set, and let the length of every orbit be divisible by `p`.
Let `c` be a function with values in a ring of characteristic `p` that is constant on the orbits.
Then the sum of all values of `c` is `0`. -/
theorem sum_eq_zero_of_forall_dvd {I R : Type*} [Fintype I] [CommRing R] (p : ℕ) [CharP R p]
    {π : I → I} (hπ : Function.Injective π) {c : I → R} (hc : ∀ i, c (π i) = c i)
    (h : ∀ i n, π^[n] i = i → p ∣ n) : ∑ i, c i = 0 := by
  classical
  suffices ∀ T : Finset I, (∀ i ∈ T, π i ∈ T) → ∑ i ∈ T, c i = 0 from
    this Finset.univ fun i _ => Finset.mem_univ _
  intro T
  induction T using Finset.strongInduction with
  | H T ih =>
    intro hT
    rcases T.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    -- the orbit of `a`
    let n := Function.minimalPeriod π a
    have hn : 0 < n := Function.minimalPeriod_pos_of_mem_periodicPts (hπ.mem_periodicPts a)
    have hna : π^[n] a = a := Function.iterate_minimalPeriod
    let O := (Finset.range n).image fun j => π^[j] a
    have hmem (j : ℕ) : π^[j] a ∈ T := by
      induction j with
      | zero => exact ha
      | succ j ihj => rw [Function.iterate_succ_apply']; exact hT _ ihj
    have hOT : O ⊆ T := Finset.image_subset_iff.2 fun j _ => hmem j
    have hO : ∑ i ∈ O, c i = 0 := by
      have h1 (j : ℕ) : c (π^[j] a) = c a := by
        induction j with
        | zero => rfl
        | succ j ihj => rw [Function.iterate_succ_apply', hc, ihj]
      rw [Finset.sum_image fun i hi j hj hij => Function.iterate_injOn_Iio_minimalPeriod
        (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) hij]
      simp only [h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [(CharP.cast_eq_zero_iff R p n).2 (h a n hna), zero_mul]
    have haO : a ∈ O := Finset.mem_image.2 ⟨0, Finset.mem_range.2 hn, rfl⟩
    rw [← Finset.sum_sdiff hOT, hO, add_zero]
    refine ih _ (Finset.sdiff_ssubset hOT ⟨a, haO⟩) fun i hi => ?_
    rw [Finset.mem_sdiff] at hi ⊢
    refine ⟨hT i hi.1, fun hiO => hi.2 ?_⟩
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 hiO
    rcases j with _ | j
    · refine Finset.mem_image.2 ⟨n - 1, Finset.mem_range.2 (by omega), hπ ?_⟩
      rw [← hji, ← Function.iterate_succ_apply' π, Nat.succ_eq_add_one, Nat.sub_add_cancel hn, hna]
      rfl
    · refine Finset.mem_image.2 ⟨j, Finset.mem_range.2 ?_, hπ ?_⟩
      · have := Finset.mem_range.1 hj
        omega
      · rw [← hji, ← Function.iterate_succ_apply' π]

end P0087
