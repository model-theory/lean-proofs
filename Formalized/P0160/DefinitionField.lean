module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Finitely many coefficients defining polynomial relations

Given a finite set of elements of an extension of `D`, choose generators for the ideal of their
polynomial relations over `D`. Their coefficients suffice to preserve linear independence upon
extending scalars to `D`. The proof applies a linear functional to each coefficient of a relation.
-/

@[expose] public section

namespace P0160

open MvPolynomial

variable {D U σ : Type*} [Field D] [Field U] [Algebra D U]

namespace DefinitionField

variable {K : Subfield D}

/-- Apply a linear functional to every coefficient of a polynomial. -/
noncomputable def project (φ : Module.Dual K D) :
    MvPolynomial σ D →+ MvPolynomial σ K where
  toFun p := .ofCoeff (Finsupp.mapRange φ (map_zero φ) (AddMonoidAlgebra.coeff p))
  map_zero' := by
    ext m : 1
    exact map_zero φ
  map_add' p q := by
    ext m : 1
    exact map_add φ (p.coeff m) (q.coeff m)

theorem coeff_project (φ : Module.Dual K D) (p : MvPolynomial σ D) (m : σ →₀ ℕ) :
    (project φ p).coeff m = φ (p.coeff m) := rfl

theorem project_mul (φ : Module.Dual K D) (p : MvPolynomial σ K) (q : MvPolynomial σ D) :
    project φ (MvPolynomial.map K.subtype p * q) = p * project φ q := by
  classical
  ext m : 1
  rw [coeff_project, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_map, coeff_project]
  exact φ.map_smul (p.coeff i.1) (q.coeff i.2)

theorem project_C (φ : Module.Dual K D) (c : D) :
    project φ (C c : MvPolynomial σ D) = C (φ c) := by
  classical
  ext m : 1
  rw [coeff_project, coeff_C, coeff_C]
  split <;> simp

theorem aeval_map_subtype (x : σ → U) (p : MvPolynomial σ K) :
    aeval x (MvPolynomial.map K.subtype p) = aeval x p := by
  rw [aeval_eq_eval₂Hom, eval₂Hom_map_hom, aeval_eq_eval₂Hom]
  rfl

/-- The projections of all relations are relations once the generators are defined over `K`. -/
theorem exists_relation_coefficients [Finite σ] (x : σ → U) :
    ∃ B : Finset D, ∀ K : Subfield D, (∀ b ∈ B, b ∈ K) →
      ∀ (φ : Module.Dual K D) (p : MvPolynomial σ D),
        aeval x p = 0 → aeval x (project φ p) = 0 := by
  classical
  let I := RingHom.ker (aeval x : MvPolynomial σ D →ₐ[D] U).toRingHom
  obtain ⟨G, hG⟩ := I.fg_of_isNoetherianRing
  refine ⟨G.biUnion MvPolynomial.coeffs, fun K hK φ p hp => ?_⟩
  have hI : p ∈ I := RingHom.mem_ker.2 hp
  rw [← hG] at hI
  clear hp
  suffices h : ∀ q, aeval x (project φ (p * q)) = 0 by simpa using h 1
  induction hI using Submodule.span_induction with
  | mem p h =>
    have hp' : p ∈ I := hG ▸ (Ideal.subset_span h : p ∈ Ideal.span (G : Set _))
    have hmap : p ∈ Set.range (MvPolynomial.map K.subtype) := by
      refine mem_range_map_iff_coeffs_subset.2 fun b hb => ?_
      exact ⟨⟨b, hK b (Finset.mem_biUnion.2 ⟨p, h, hb⟩)⟩, rfl⟩
    obtain ⟨r, rfl⟩ := hmap
    have hr : aeval x r = 0 := (aeval_map_subtype x r).symm.trans (RingHom.mem_ker.1 hp')
    intro q
    rw [project_mul, map_mul, hr, zero_mul]
  | zero => simp
  | add a b _ _ ha hb =>
    intro q
    rw [add_mul, map_add, map_add, ha q, hb q, add_zero]
  | smul a b _ hb =>
    intro q
    rw [smul_eq_mul, mul_comm a, mul_assoc]
    exact hb _

/-- Clear denominators in a finite family of nonzero elements of an adjoined field. -/
theorem exists_polynomials {F : Type*} [Field F] [Algebra F U] {S : Set U} {n : ℕ}
    {f : Fin n → ↥(IntermediateField.adjoin F S)} (hf : LinearIndependent F f) :
    ∃ d : U, d ≠ 0 ∧ ∃ p : Fin n → MvPolynomial S F,
      ∀ i, aeval (Subtype.val : S → U) (p i) = d * (f i : U) := by
  classical
  let x : S → U := Subtype.val
  choose r s h using fun i => (IntermediateField.mem_adjoin_iff F _).1 (f i).2
  have hs (i) : aeval x (s i) ≠ 0 := by
    intro hi
    apply hf.ne_zero i
    apply Subtype.ext
    change (f i : U) = 0
    rw [h i]
    exact (congrArg (_ / ·) hi).trans (div_zero _)
  let t := fun i => aeval x (s i)
  refine ⟨∏ i, t i, Finset.prod_ne_zero_iff.2 (fun i _ => hs i),
    fun i => (∏ j ∈ Finset.univ.erase i, s j) * r i, fun i => ?_⟩
  rw [map_mul, map_prod, ← Finset.prod_erase_mul _ t (Finset.mem_univ i), h i, mul_assoc]
  change _ = _ * (aeval x (s i) * (aeval x (r i) / aeval x (s i)))
  rw [mul_div_cancel₀ _ (hs i)]

end DefinitionField

open DefinitionField

/-- For a finite subset `X` of an extension of `D`, there is a finite set of coefficients in
`D` such that, over any subfield `K` containing those coefficients, a linearly independent
family of elements of `K(X)` remains linearly independent over `D`. -/
theorem exists_definitionField (X : Finset U) :
    ∃ B : Finset D, ∀ K : Subfield D, (∀ b ∈ B, b ∈ K) →
      ∀ (n : ℕ) (f : Fin n → ↥(IntermediateField.adjoin K (X : Set U))),
        LinearIndependent K f → LinearIndependent D (fun i => (f i : U)) := by
  let x : ↥(X : Set U) → U := Subtype.val
  obtain ⟨B, hB⟩ := exists_relation_coefficients (D := D) x
  refine ⟨B, fun K hK n f hf => ?_⟩
  obtain ⟨d, hd, p, hp⟩ := exists_polynomials hf
  refine Fintype.linearIndependent_iff.2 fun c hc i => ?_
  let P := ∑ j, MvPolynomial.map K.subtype (p j) * C (c j)
  have hP : aeval x P = 0 := by
    unfold P
    rw [map_sum]
    refine Eq.trans ?_ ((congrArg (d * ·) hc).trans (mul_zero _))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, aeval_map_subtype, aeval_C, Algebra.smul_def, hp j, mul_assoc, mul_comm (f j : U)]
  refine (Module.forall_dual_apply_eq_zero_iff K (c i)).1 fun φ => ?_
  have hφ := hB K hK φ P hP
  refine Fintype.linearIndependent_iff.1 hf (fun j => φ (c j)) ?_ i
  apply Subtype.ext
  rw [IntermediateField.coe_sum, IntermediateField.coe_zero]
  apply mul_left_cancel₀ hd
  rw [mul_zero, ← hφ, Finset.mul_sum]
  unfold P
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [project_mul, project_C, map_mul, aeval_C, hp j, IntermediateField.coe_smul,
    Algebra.smul_def, mul_assoc, mul_comm (f j : U)]

end P0160
