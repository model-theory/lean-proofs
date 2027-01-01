/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE of PaperLib
(Formalized/Vendor/PaperLib/LICENSE).
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.FieldTheory.IsRealClosed.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Order
import Mathlib.Algebra.Order.Field.Subfield
import PaperLib.FieldTheory.IsRealClosed.Polynomial
import PaperLib.FieldTheory.IsRealClosed.RealClosure
import TauCeti.Algebra.Polynomial.RealClosed.Map
import TauCeti.Algebra.Polynomial.RealClosed.Quadratic
import TauCeti.FieldTheory.RealClosure.Hom

/-!
# Signs of polynomials at tuples of elements of real closed fields

Copied from PaperLib (<https://github.com/google-deepmind/formal-papers>, Apache-2.0), commit
`a83cc06f`, file `PaperLib/ModelTheory/Algebra/IsRealClosed/QuantifierElimination.lean`. The
original file has no copyright header; the one above is the usual header of those files of PaperLib
that have one. Changes: only the algebraic part of the proof of quantifier elimination was kept. The
last lemma speaks about the signs of finitely many polynomials instead of a quantifier-free formula,
and it is not private any more. The original file cannot be imported together with
`TauCeti.ModelTheory.Saturation.Basic`, because it imports another definition of saturated
structures with the same name.

## Main declarations

- `PaperLib.IsRealClosed.exists_sign_aeval_eq`: if two tuples from real closed fields give the same
  signs to all polynomials with integer coefficients, then for every additional element of the
  first field and finitely many polynomials there is an element of the second field with the same
  signs.
-/

@[expose] public section

universe w₁ w₂

open Polynomial Set
open scoped Polynomial

namespace PaperLib.IsRealClosed

private noncomputable def mvToPoly {k : ℕ} {E : Type*} [CommRing E] (a : Fin k → E) :
    MvPolynomial (Fin k ⊕ Fin 1) ℤ →+* E[X] :=
  (MvPolynomial.aeval (R := ℤ)
    (Sum.elim (fun i : Fin k ↦ Polynomial.C (a i)) (fun _ : Fin 1 ↦ Polynomial.X))).toRingHom

private lemma eval_mvToPoly {k : ℕ} {E R : Type*} [CommRing E] [CommRing R]
    (ι : E →+* R) (a : Fin k → E) (P : MvPolynomial (Fin k ⊕ Fin 1) ℤ) (y : R) :
    ((mvToPoly a P).map ι).eval y = MvPolynomial.aeval (Sum.elim (ι ∘ a) ![y]) P := by
  rw [Polynomial.eval_map, ← Polynomial.coe_eval₂RingHom]
  have hcomp : (Polynomial.eval₂RingHom ι y).comp (mvToPoly a) =
      (MvPolynomial.aeval (R := ℤ) (Sum.elim (ι ∘ a) ![y])).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro _; simp [mvToPoly]
    · rintro (_ | j)
      · simp [mvToPoly]
      · rw [Subsingleton.elim j 0]; simp [mvToPoly]
  exact RingHom.congr_fun hcomp P

private lemma map_mvToPoly {k : ℕ} {E₁ E₂ : Type*} [CommRing E₁] [CommRing E₂]
    (f : E₁ →+* E₂) (a : Fin k → E₁) (P : MvPolynomial (Fin k ⊕ Fin 1) ℤ) :
    (mvToPoly a P).map f = mvToPoly (f ∘ a) P := by
  rw [← Polynomial.coe_mapRingHom]
  have hcomp : (Polynomial.mapRingHom f).comp (mvToPoly a) = mvToPoly (f ∘ a) := by
    apply MvPolynomial.ringHom_ext
    · intro _; simp [mvToPoly]
    · rintro (_ | _) <;> simp [mvToPoly]
  exact RingHom.congr_fun hcomp P

private lemma sign_eval_eq_of_roots_cut {E R : Type*}
    [Field E] [LinearOrder E] [IsStrictOrderedRing E] [IsRealClosed E]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    (ι : E →+* R) (hι : StrictMono ι) {p : E[X]} (hp0 : p ≠ 0) {y₀ : E} {y₁ : R}
    (hcut : ∀ r ∈ p.roots, SignType.sign (y₀ - r) = SignType.sign (y₁ - ι r)) :
    SignType.sign (p.eval y₀) = SignType.sign ((p.map ι).eval y₁) := by
  obtain ⟨Q, hQ, hp_eq⟩ := Polynomial.exists_prod_linear_mul_quadratics_of_isRealClosed hp0
  have hQ_pos_E : 0 < Q.prod.eval y₀ := by
    rw [eval_multiset_prod]
    refine Multiset.prod_pos fun v hv ↦ ?_
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hv
    exact (TauCeti.irreducible_quadratic_eval_pos_iff_leadingCoeff_pos (hQ q hq).2.1
      (hQ q hq).2.2 y₀).mpr (by rw [(hQ q hq).1.leadingCoeff]; exact zero_lt_one)
  have hQ_pos_R : 0 < (Q.prod.map ι).eval y₁ := by
    rw [Polynomial.map_multiset_prod, eval_multiset_prod]
    refine Multiset.prod_pos fun v hv ↦ ?_
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hv
    rcases Multiset.mem_map.mp hq with ⟨q₀, hq₀, rfl⟩
    have hqm : (q₀.map ι).Monic := (hQ q₀ hq₀).1.map ι
    have hqd : (q₀.map ι).natDegree = 2 := by rw [(hQ q₀ hq₀).1.natDegree_map, (hQ q₀ hq₀).2.2]
    have hqi : Irreducible (q₀.map ι) := Polynomial.irreducible_iff_of_isRealClosed.mpr
      (.inr ⟨hqd, fun z ↦ (hQ q₀ hq₀).2.1.not_isRoot_map_of_natDegree_ne_one
        (by rw [(hQ q₀ hq₀).2.2]; decide) ι z⟩)
    exact (TauCeti.irreducible_quadratic_eval_pos_iff_leadingCoeff_pos hqi hqd y₁).mpr
      (by rw [hqm.leadingCoeff]; exact zero_lt_one)
  have hlin_sign :
      SignType.sign ((p.roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod.eval y₀) =
      SignType.sign (((p.roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod.map ι).eval y₁) := by
    rw [Polynomial.map_multiset_prod, eval_multiset_prod, eval_multiset_prod]
    change signHom _ = signHom _
    rw [map_multiset_prod, map_multiset_prod]
    congr 1
    simp only [Multiset.map_map, Function.comp_apply, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact Multiset.map_congr rfl hcut
  conv_lhs => rw [hp_eq]
  conv_rhs => rw [hp_eq]
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C,
    sign_mul, sign_pos hQ_pos_E, sign_pos hQ_pos_R, mul_one, hι.sign_comp, hlin_sign]

private lemma exists_same_cut_finset {E R : Type*}
    [Field E] [LinearOrder E] [IsStrictOrderedRing E]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (ι : E →+* R) (hι : StrictMono ι) (Z : Finset E) {y₁ : R} (hy₁ : ∀ r ∈ Z, y₁ ≠ ι r) :
    ∃ y₀ : E, ∀ r ∈ Z, SignType.sign (y₀ - r) = SignType.sign (y₁ - ι r) := by
  classical
  have hsign_of_lt {a b : E} {c d : R} :
      ((a < b ∧ c < d) ∨ (b < a ∧ d < c)) → SignType.sign (a - b) = SignType.sign (c - d) := by
    rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · rw [sign_neg (sub_neg.mpr h₁), sign_neg (sub_neg.mpr h₂)]
    · rw [sign_pos (sub_pos.mpr h₁), sign_pos (sub_pos.mpr h₂)]
  let Zlt : Finset E := Z.filter fun r ↦ ι r < y₁
  let Zgt : Finset E := Z.filter fun r ↦ y₁ < ι r
  have hsplit : ∀ r ∈ Z, r ∈ Zlt ∨ r ∈ Zgt := fun r hr ↦ by
    rcases (hy₁ r hr).symm.lt_or_gt with hlt | hgt
    · exact .inl (Finset.mem_filter.mpr ⟨hr, hlt⟩)
    · exact .inr (Finset.mem_filter.mpr ⟨hr, hgt⟩)
  rcases Zlt.eq_empty_or_nonempty with hlt_e | hlt_ne
  · rcases Zgt.eq_empty_or_nonempty with hgt_e | hgt_ne
    · refine ⟨0, fun r hr ↦ ?_⟩
      rcases hsplit r hr with h | h <;> simp [hlt_e, hgt_e] at h
    · refine ⟨Zgt.min' hgt_ne - 1, fun r hr ↦ hsign_of_lt (.inl ⟨?_, ?_⟩)⟩
      · linarith [Zgt.min'_le r ((hsplit r hr).resolve_left (by simp [hlt_e]))]
      · exact (Finset.mem_filter.mp ((hsplit r hr).resolve_left (by simp [hlt_e]))).2
  · rcases Zgt.eq_empty_or_nonempty with hgt_e | hgt_ne
    · refine ⟨Zlt.max' hlt_ne + 1, fun r hr ↦ hsign_of_lt (.inr ⟨?_, ?_⟩)⟩
      · linarith [Zlt.le_max' r ((hsplit r hr).resolve_right (by simp [hgt_e]))]
      · exact (Finset.mem_filter.mp ((hsplit r hr).resolve_right (by simp [hgt_e]))).2
    · let r₁ : E := Zlt.max' hlt_ne
      let r₂ : E := Zgt.min' hgt_ne
      have hr₁_lt_y₁ : ι r₁ < y₁ := (Finset.mem_filter.mp (Zlt.max'_mem hlt_ne)).2
      have hy₁_lt_r₂ : y₁ < ι r₂ := (Finset.mem_filter.mp (Zgt.min'_mem hgt_ne)).2
      have hr₁₂ : r₁ < r₂ := hι.lt_iff_lt.mp (hr₁_lt_y₁.trans hy₁_lt_r₂)
      refine ⟨(r₁ + r₂) / 2, fun r hr ↦ ?_⟩
      rcases hsplit r hr with h | h
      · exact hsign_of_lt (.inr ⟨by linarith [Zlt.le_max' r h], (Finset.mem_filter.mp h).2⟩)
      · exact hsign_of_lt (.inl ⟨by linarith [Zgt.min'_le r h], (Finset.mem_filter.mp h).2⟩)

private lemma exists_pos_denom_of_mem_subfield_closure {k : ℕ} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] (a : Fin k → R) {x : R}
    (hx : x ∈ Subfield.closure (range a)) :
    ∃ P Q : MvPolynomial (Fin k) ℤ,
      0 < MvPolynomial.aeval a Q ∧ MvPolynomial.aeval a P / MvPolynomial.aeval a Q = x := by
  have hsub : ∀ y : R, y ∈ Subring.closure (range a) ↔
      ∃ P : MvPolynomial (Fin k) ℤ, MvPolynomial.aeval a P = y := fun y ↦ by
    have h := SetLike.ext_iff.mp (MvPolynomial.aeval_range (R := ℤ) a) y
    rw [Algebra.adjoin_int] at h
    exact h.symm
  obtain ⟨u, hu, v, hv, rfl⟩ := Subfield.mem_closure_iff.mp hx
  obtain ⟨P, rfl⟩ := (hsub u).mp hu
  obtain ⟨Q, rfl⟩ := (hsub v).mp hv
  by_cases hQ0 : MvPolynomial.aeval a Q = 0
  · exact ⟨0, 1, by simp, by simp [hQ0]⟩
  · refine ⟨P * Q, Q * Q, ?_, ?_⟩
    · simpa only [map_mul] using mul_self_pos.mpr hQ0
    · simp only [map_mul]; exact mul_div_mul_right _ _ hQ0

private lemma aeval_mem_subfield_closure {k : ℕ} {R : Type*} [Field R]
    (a : Fin k → R) (P : MvPolynomial (Fin k) ℤ) :
    MvPolynomial.aeval a P ∈ Subfield.closure (range a) := by
  induction P using MvPolynomial.induction_on with
  | C _ => simp
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.aeval_X]
    exact mul_mem hp (Subfield.subset_closure (mem_range_self i))

private noncomputable def subfieldClosureMap {k : ℕ} {R₁ : Type w₁} {R₂ : Type w₂}
    [Field R₁] [LinearOrder R₁] [IsStrictOrderedRing R₁] [Field R₂]
    (a₁ : Fin k → R₁) (a₂ : Fin k → R₂) (x : Subfield.closure (range a₁)) :
    Subfield.closure (range a₂) :=
  let h := exists_pos_denom_of_mem_subfield_closure a₁ x.property
  ⟨MvPolynomial.aeval a₂ h.choose / MvPolynomial.aeval a₂ h.choose_spec.choose,
    div_mem (aeval_mem_subfield_closure a₂ _) (aeval_mem_subfield_closure a₂ _)⟩

private lemma subfieldClosureMap_spec {k : ℕ} {R₁ : Type w₁} {R₂ : Type w₂}
    [Field R₁] [LinearOrder R₁] [IsStrictOrderedRing R₁]
    [Field R₂] [LinearOrder R₂]
    {a₁ : Fin k → R₁} {a₂ : Fin k → R₂}
    (hsign : ∀ P : MvPolynomial (Fin k) ℤ,
      SignType.sign (MvPolynomial.aeval a₁ P) = SignType.sign (MvPolynomial.aeval a₂ P))
    (x : Subfield.closure (range a₁)) {P Q : MvPolynomial (Fin k) ℤ}
    (hQ : 0 < MvPolynomial.aeval a₁ Q)
    (hx : MvPolynomial.aeval a₁ P / MvPolynomial.aeval a₁ Q = x.val) :
    (subfieldClosureMap a₁ a₂ x : R₂) = MvPolynomial.aeval a₂ P / MvPolynomial.aeval a₂ Q := by
  have hpos {S : MvPolynomial (Fin k) ℤ} (hS : 0 < MvPolynomial.aeval a₁ S) :
      0 < MvPolynomial.aeval a₂ S :=
    sign_eq_one_iff.mp ((hsign S).symm.trans (sign_eq_one_iff.mpr hS))
  let h := exists_pos_denom_of_mem_subfield_closure a₁ x.property
  have hQ₀ : 0 < MvPolynomial.aeval a₁ h.choose_spec.choose := h.choose_spec.choose_spec.1
  have heq₁ := (div_eq_div_iff hQ₀.ne' hQ.ne').mp (h.choose_spec.choose_spec.2.trans hx.symm)
  change MvPolynomial.aeval a₂ h.choose / MvPolynomial.aeval a₂ h.choose_spec.choose = _
  rw [div_eq_div_iff (hpos hQ₀).ne' (hpos hQ).ne']
  have hsub0 : MvPolynomial.aeval a₁ (h.choose * Q - P * h.choose_spec.choose) = 0 := by
    simpa [sub_eq_zero] using heq₁
  have hsub2 : MvPolynomial.aeval a₂ (h.choose * Q - P * h.choose_spec.choose) = 0 :=
    sign_eq_zero_iff.mp ((hsign _).symm.trans (sign_eq_zero_iff.mpr hsub0))
  simpa [sub_eq_zero] using hsub2

private noncomputable def subfieldClosureOrderIso {k : ℕ} {R₁ : Type w₁} {R₂ : Type w₂}
    [Field R₁] [LinearOrder R₁] [IsStrictOrderedRing R₁]
    [Field R₂] [LinearOrder R₂] [IsStrictOrderedRing R₂]
    (a₁ : Fin k → R₁) (a₂ : Fin k → R₂)
    (hsign : ∀ P : MvPolynomial (Fin k) ℤ,
      SignType.sign (MvPolynomial.aeval a₁ P) = SignType.sign (MvPolynomial.aeval a₂ P)) :
    {e : Subfield.closure (range a₁) ≃+*o Subfield.closure (range a₂) //
      ∀ i : Fin k, (e ⟨a₁ i, Subfield.subset_closure (mem_range_self i)⟩ : R₂) = a₂ i} := by
  have hpos_iff (Q : MvPolynomial (Fin k) ℤ) :
      0 < MvPolynomial.aeval a₁ Q ↔ 0 < MvPolynomial.aeval a₂ Q := by
    rw [← sign_eq_one_iff, hsign Q, sign_eq_one_iff]
  have hle_iff (P Q : MvPolynomial (Fin k) ℤ) :
      MvPolynomial.aeval a₁ P ≤ MvPolynomial.aeval a₁ Q ↔
        MvPolynomial.aeval a₂ P ≤ MvPolynomial.aeval a₂ Q := by
    rw [← sub_nonneg, ← sign_nonneg_iff, ← map_sub, hsign (Q - P), map_sub,
      sign_nonneg_iff, sub_nonneg]
  have hsymm : ∀ P, SignType.sign (MvPolynomial.aeval a₂ P) =
      SignType.sign (MvPolynomial.aeval a₁ P) := fun P ↦ (hsign P).symm
  refine ⟨{
    toFun := subfieldClosureMap a₁ a₂
    invFun := subfieldClosureMap a₂ a₁
    left_inv := fun x ↦ by
      obtain ⟨P, Q, hQ, hPQ⟩ := exists_pos_denom_of_mem_subfield_closure a₁ x.property
      exact Subtype.ext ((subfieldClosureMap_spec hsymm _ ((hpos_iff Q).mp hQ)
        (subfieldClosureMap_spec hsign x hQ hPQ).symm).trans hPQ)
    right_inv := fun y ↦ by
      obtain ⟨P, Q, hQ, hPQ⟩ := exists_pos_denom_of_mem_subfield_closure a₂ y.property
      exact Subtype.ext ((subfieldClosureMap_spec hsign _ ((hpos_iff Q).mpr hQ)
        (subfieldClosureMap_spec hsymm y hQ hPQ).symm).trans hPQ)
    map_mul' := fun x y ↦ by
      obtain ⟨Px, Qx, hQx, hPx⟩ := exists_pos_denom_of_mem_subfield_closure a₁ x.property
      obtain ⟨Py, Qy, hQy, hPy⟩ := exists_pos_denom_of_mem_subfield_closure a₁ y.property
      have hQxy : 0 < MvPolynomial.aeval a₁ (Qx * Qy) := by
        simpa only [map_mul] using mul_pos hQx hQy
      have hxy : MvPolynomial.aeval a₁ (Px * Py) / MvPolynomial.aeval a₁ (Qx * Qy) =
          (x * y).val := by
        change _ = x.val * y.val; rw [map_mul, map_mul, ← div_mul_div_comm, hPx, hPy]
      apply Subtype.ext
      change (subfieldClosureMap a₁ a₂ (x * y) : R₂) = _ * _
      rw [subfieldClosureMap_spec hsign (x * y) hQxy hxy, subfieldClosureMap_spec hsign x hQx hPx,
        subfieldClosureMap_spec hsign y hQy hPy, map_mul, map_mul, div_mul_div_comm]
    map_add' := fun x y ↦ by
      obtain ⟨Px, Qx, hQx, hPx⟩ := exists_pos_denom_of_mem_subfield_closure a₁ x.property
      obtain ⟨Py, Qy, hQy, hPy⟩ := exists_pos_denom_of_mem_subfield_closure a₁ y.property
      have hQxy : 0 < MvPolynomial.aeval a₁ (Qx * Qy) := by
        simpa only [map_mul] using mul_pos hQx hQy
      have hxy : MvPolynomial.aeval a₁ (Px * Qy + Qx * Py) /
          MvPolynomial.aeval a₁ (Qx * Qy) = (x + y).val := by
        change _ = x.val + y.val; rw [← hPx, ← hPy, div_add_div _ _ hQx.ne' hQy.ne']; simp
      apply Subtype.ext
      change (subfieldClosureMap a₁ a₂ (x + y) : R₂) = _ + _
      rw [subfieldClosureMap_spec hsign (x + y) hQxy hxy, subfieldClosureMap_spec hsign x hQx hPx,
        subfieldClosureMap_spec hsign y hQy hPy,
        div_add_div _ _ ((hpos_iff Qx).mp hQx).ne' ((hpos_iff Qy).mp hQy).ne']; simp
    map_le_map_iff' := fun {x y} ↦ by
      obtain ⟨Px, Qx, hQx, hPx⟩ := exists_pos_denom_of_mem_subfield_closure a₁ x.property
      obtain ⟨Py, Qy, hQy, hPy⟩ := exists_pos_denom_of_mem_subfield_closure a₁ y.property
      change (subfieldClosureMap a₁ a₂ x : R₂) ≤ (subfieldClosureMap a₁ a₂ y : R₂) ↔ x.val ≤ y.val
      rw [subfieldClosureMap_spec hsign x hQx hPx, subfieldClosureMap_spec hsign y hQy hPy,
        ← hPx, ← hPy, div_le_div_iff₀ ((hpos_iff Qx).mp hQx) ((hpos_iff Qy).mp hQy),
        div_le_div_iff₀ hQx hQy]
      simpa only [map_mul] using (hle_iff (Px * Qy) (Py * Qx)).symm },
    fun i ↦ by
      have h1 : 0 < MvPolynomial.aeval (R := ℤ) a₁ (1 : MvPolynomial (Fin k) ℤ) := by simp
      have hi : MvPolynomial.aeval (R := ℤ) a₁ (MvPolynomial.X i) /
          MvPolynomial.aeval (R := ℤ) a₁ 1 = a₁ i := by simp
      simpa using subfieldClosureMap_spec hsign
        ⟨a₁ i, Subfield.subset_closure (mem_range_self i)⟩ h1 hi⟩

/-- Let `a₁` and `a₂` be tuples of elements of real closed fields `R₁` and `R₂` such that every
polynomial with integer coefficients has the same sign at `a₁` and at `a₂`. Then for every `y₁ : R₁`
and all finite families of polynomials `p j` there is `y₂ : R₂` such that `p j` has the same sign at
`(a₁, y₁)` and at `(a₂, y₂)`. -/
theorem exists_sign_aeval_eq {k : ℕ} {R₁ : Type w₁} {R₂ : Type w₂}
    [Field R₁] [LinearOrder R₁] [IsStrictOrderedRing R₁] [IsRealClosed R₁]
    [Field R₂] [LinearOrder R₂] [IsStrictOrderedRing R₂] [IsRealClosed R₂]
    {a₁ : Fin k → R₁} {a₂ : Fin k → R₂}
    (hsign : ∀ P : MvPolynomial (Fin k) ℤ,
      SignType.sign (MvPolynomial.aeval a₁ P) = SignType.sign (MvPolynomial.aeval a₂ P))
    {m : ℕ} (p : Fin m → MvPolynomial (Fin k ⊕ Fin 1) ℤ) (y₁ : R₁) :
    ∃ y₂ : R₂, ∀ j, SignType.sign (MvPolynomial.aeval (Sum.elim a₂ ![y₂]) (p j)) =
      SignType.sign (MvPolynomial.aeval (Sum.elim a₁ ![y₁]) (p j)) := by
  classical
  obtain ⟨eF, heF_a⟩ := subfieldClosureOrderIso a₁ a₂ hsign
  let F₁ := Subfield.closure (range a₁)
  let F₂ := Subfield.closure (range a₂)
  let E₁ := algebraicClosure F₁ R₁
  let E₂ := algebraicClosure F₂ R₂
  have _ : IsStrictOrderedRing E₁ := E₁.toSubalgebra.toIsStrictOrderedRing
  have _ : IsStrictOrderedRing E₂ := E₂.toSubalgebra.toIsStrictOrderedRing
  have _ : IsRealClosure F₁ E₁ :=
    algebraicClosure.isRealClosure fun x hx ↦ IsSquare.of_nonneg (R := R₁) hx
  have _ : IsRealClosure F₂ E₂ :=
    algebraicClosure.isRealClosure fun x hx ↦ IsSquare.of_nonneg (R := R₂) hx
  let f₁₂_base : F₁ →+* E₂ := (algebraMap F₂ E₂).comp eF.toRingEquiv.toRingHom
  let f₂₁_base : F₂ →+* E₁ := (algebraMap F₁ E₁).comp eF.symm.toRingEquiv.toRingHom
  have hf₁₂_sq : ∀ x : F₁, 0 ≤ x → IsSquare (f₁₂_base x) := fun _ hx ↦
    IsRealClosure.isSquare_algebraMap_of_nonneg (by simpa using (map_le_map_iff eF).mpr hx)
  have hf₂₁_sq : ∀ x : F₂, 0 ≤ x → IsSquare (f₂₁_base x) := fun _ hx ↦
    IsRealClosure.isSquare_algebraMap_of_nonneg (by simpa using (map_le_map_iff eF.symm).mpr hx)
  let g₁₂ : E₁ →+* E₂ := IsRealClosure.liftRingHom (R := E₁) f₁₂_base hf₁₂_sq
  let g₂₁ : E₂ →+* E₁ := IsRealClosure.liftRingHom (R := E₂) f₂₁_base hf₂₁_sq
  have hg_id₁ : g₂₁.comp g₁₂ = RingHom.id E₁ :=
    IsRealClosed.ringHom_ext_of_isAlgebraic_of_linearOrder (K := F₁)
      (by ext x; simp [g₁₂, g₂₁, f₁₂_base, f₂₁_base])
  have hg_id₂ : g₁₂.comp g₂₁ = RingHom.id E₂ :=
    IsRealClosed.ringHom_ext_of_isAlgebraic_of_linearOrder (K := F₂)
      (by ext x; simp [g₁₂, g₂₁, f₁₂_base, f₂₁_base])
  let eE : E₁ ≃+*o E₂ := (RingEquiv.ofRingHom g₁₂ g₂₁ hg_id₂ hg_id₁).toOrderRingIsoOfIsRealClosed
  let aE₁ : Fin k → E₁ := fun i ↦
    algebraMap F₁ E₁ ⟨a₁ i, Subfield.subset_closure (mem_range_self i)⟩
  let aE₂ : Fin k → E₂ := fun i ↦
    algebraMap F₂ E₂ ⟨a₂ i, Subfield.subset_closure (mem_range_self i)⟩
  have heE_a : g₁₂ ∘ aE₁ = aE₂ := funext fun i ↦ by
    dsimp only [Function.comp_apply, aE₁, aE₂, g₁₂]
    rw [IsRealClosure.liftRingHom_algebraMap]
    exact congrArg (algebraMap F₂ E₂) (Subtype.ext (heF_a i))
  let ι₁ : E₁ →+* R₁ := algebraMap E₁ R₁
  let ι₂ : E₂ →+* R₂ := algebraMap E₂ R₂
  have hι₁_mono : StrictMono ι₁ := fun _ _ h ↦ h
  have hι₂_mono : StrictMono ι₂ := fun _ _ h ↦ h
  have hg₁₂_mono : StrictMono g₁₂ := eE.toOrderIso.strictMono
  let q : Fin m → E₁[X] := fun j ↦ mvToPoly aE₁ (p j)
  have hq_eval₁ (j : Fin m) :
      ((q j).map ι₁).eval y₁ = MvPolynomial.aeval (Sum.elim a₁ ![y₁]) (p j) :=
    eval_mvToPoly ι₁ aE₁ (p j) y₁
  have hex_y₀ : ∃ y₀ : E₁, ∀ j : Fin m,
      SignType.sign ((q j).eval y₀) = SignType.sign (((q j).map ι₁).eval y₁) := by
    by_cases hroot : ∃ j : Fin m, q j ≠ 0 ∧ ((q j).map ι₁).eval y₁ = 0
    · obtain ⟨j₀, hqj₀, hy₁_root⟩ := hroot
      have halg_E₁ : IsAlgebraic E₁ y₁ :=
        ⟨q j₀, hqj₀, by rwa [Polynomial.eval_map_algebraMap] at hy₁_root⟩
      have hy₁_mem_ac : y₁ ∈ algebraicClosure E₁ R₁ := mem_algebraicClosure_iff.mpr halg_E₁
      rw [IsRealClosed.algebraicClosure_eq_bot (F := E₁) (E := R₁),
        IntermediateField.mem_bot] at hy₁_mem_ac
      obtain ⟨y₀, rfl⟩ := hy₁_mem_ac
      refine ⟨y₀, fun j ↦ ?_⟩
      change SignType.sign ((q j).eval y₀) = SignType.sign (((q j).map ι₁).eval (ι₁ y₀))
      rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, hι₁_mono.sign_comp]
    · push Not at hroot
      let Z : Finset E₁ := Finset.univ.biUnion fun j : Fin m ↦
        if q j = 0 then ∅ else (q j).roots.toFinset
      have hy₁_not_Z : ∀ r ∈ Z, y₁ ≠ ι₁ r := by
        intro r hr heq
        rcases Finset.mem_biUnion.mp hr with ⟨j, _, hrj⟩
        by_cases hqj : q j = 0
        · simp [hqj] at hrj
        · rw [ite_eq_right hqj] at hrj
          have hr_eval : (q j).eval r = 0 :=
            (Polynomial.mem_roots hqj).mp (Multiset.mem_toFinset.mp hrj)
          refine hroot j hqj ?_
          rw [heq, Polynomial.eval_map, Polynomial.eval₂_at_apply, hr_eval, map_zero]
      obtain ⟨y₀, hy₀_cut⟩ := exists_same_cut_finset ι₁ hι₁_mono Z hy₁_not_Z
      refine ⟨y₀, fun j ↦ ?_⟩
      by_cases hqj : q j = 0
      · simp [hqj]
      · refine sign_eval_eq_of_roots_cut ι₁ hι₁_mono hqj fun r hr ↦ hy₀_cut r ?_
        exact Finset.mem_biUnion.mpr
          ⟨j, Finset.mem_univ j, by rw [ite_eq_right hqj, Multiset.mem_toFinset]; exact hr⟩
  obtain ⟨y₀, hy₀_sign⟩ := hex_y₀
  refine ⟨ι₂ (g₁₂ y₀), fun j ↦ ?_⟩
  · have hev₂ : MvPolynomial.aeval (Sum.elim a₂ ![ι₂ (g₁₂ y₀)]) (p j) =
        ι₂ (g₁₂ ((q j).eval y₀)) := by
      have h1 : MvPolynomial.aeval (Sum.elim (ι₂ ∘ aE₂) ![ι₂ (g₁₂ y₀)]) (p j) =
          (((mvToPoly aE₂ (p j)).map ι₂).eval (ι₂ (g₁₂ y₀))) :=
        (eval_mvToPoly ι₂ aE₂ (p j) (ι₂ (g₁₂ y₀))).symm
      change MvPolynomial.aeval (Sum.elim (ι₂ ∘ aE₂) ![ι₂ (g₁₂ y₀)]) (p j) = _
      rw [h1, ← heE_a, ← map_mvToPoly g₁₂ aE₁ (p j), Polynomial.map_map,
        Polynomial.eval_map, ← RingHom.comp_apply, Polynomial.eval₂_at_apply]; rfl
    rw [hev₂, hι₂_mono.sign_comp, hg₁₂_mono.sign_comp, hy₀_sign j, hq_eval₁ j]

end PaperLib.IsRealClosed
