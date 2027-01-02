module

public import Formalized.P0096.Lang.VolumeCriterion
public import Formalized.Vendor.OAI.NumberTheory.Vojta.Geometry.Logarithmic.LocalFormula
public import Formalized.Vendor.OAI.NumberTheory.Vojta.Geometry.LineBundle.RationalFunctions
public import Formalized.Vendor.OAI.NumberTheory.Vojta.Geometry.LineBundle.SectionOperations

/-! # The geometric canonical bundle and the field criterion of P0096 -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory KaehlerDifferential
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

namespace P0096.RatioCriterion

variable {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
  [X.Over (Spec (.of k))]

/-- The two scalar maps agree since both describe the generic point over k. -/
theorem spFn_eq_base :
    (X ↘ Spec (.of k)).spFn = (algebraMap k X.functionField : k →+* X.functionField) := by
  apply (CommRingCat.hom_ext_iff (f := CommRingCat.ofHom (X ↘ Spec (.of k)).spFn)
    (g := CommRingCat.ofHom (algebraMap k X.functionField))).mp
  apply Spec.map_injective
  refine Eq.trans ?_ (X.fromSpecStalk_genericPoint_comp_over (k := k))
  exact (X ↘ Spec (.of k)).ptFn_comp_sp.symm

theorem volume_formula {d : ℕ} (h : SmoothN (X ↘ Spec (.of k)) d) :
    ∃ (b : Module.Basis (Fin d) X.functionField Ω[X.functionField⁄k]) (a : X.functionField),
      IsUnit a ∧ ∀ z,
        h.volume (genericPoint X) z = a * b.det (D k X.functionField ∘ z) := by
  have hs : (X ↘ Spec (.of k)).spFn.toAlgebra =
      (inferInstance : Algebra k X.functionField) := by
    apply Algebra.algebra_ext
    intro x
    exact DFunLike.congr_fun (spFn_eq_base (k := k) (X := X)) x
  have hdet := h.genericVolume_det
  rw [hs] at hdet
  exact hdet

omit [X.Over (Spec (.of k))] in
theorem volume_toFn {π : X ⟶ Sp k} {d : ℕ} (h : SmoothN π d)
    (x : X) (z : Fin d → X.presheaf.stalk x) :
    algebraMap (X.presheaf.stalk x) X.functionField (h.volume x z) =
      (show X.functionField from (canonical π).coeff x) *
        (show X.functionField from h.volume (genericPoint X)
          (algebraMap (X.presheaf.stalk x) X.functionField ∘ z)) := by
  refine volume_specializes h.volume (canonical π).coeff X.RegAt (canonical π).RegAt
    (fun x z => X.exists_regAt z) (fun _ _ hs => Scheme.RegAt.toFn hs)
    (fun _ _ hs => LineBundle.RegAt.toFn hs) ?_ x z
  intro y s hs
  exact h.cot.regAt_volume (fun i => cotangent.regAt_dx π (hs i))

omit [X.Over (Spec (.of k))] in
theorem reg_iff_coeff (L : X.Line) (m : ℕ) (f : X.functionField) :
    (∃ s : Raw X, (L ^ m).Reg s ∧ s (genericPoint X) = f) ↔
      ∀ x, (show X.functionField from L.coeff x) ^ m * f ∈ stalkRing X x := by
  refine (LineBundle.regular_everywhere_iff (L := L ^ m) (f := f)).symm.trans ?_
  apply forall_congr'
  intro x
  unfold LineBundle.Regular
  rw [LineBundle.coeff_pow]
  rfl

/-- For a smooth proper integral model, the field-theoretic criterion in the
problem is equivalent to bigness of the canonical line in `openai/math`. -/
theorem generalType_iff_big_canonical [CharZero k] [Smooth (X ↘ Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))] :
    GeneralType k X.functionField ↔ Big (canonical (X ↘ Spec (.of k))) := by
  let π := X ↘ Spec (.of k)
  let L := canonical π
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := quasiSeparatedSpace_of_quasiSeparated π
  obtain ⟨d, hd⟩ := constRdim π
  have h : SmoothN π d := ⟨inferInstance, hd⟩
  have hunit : ∀ x, ∃ z, IsUnit (h.volume x z) := by
    intro x
    obtain ⟨z, hz⟩ := h.exists_chart x
    exact ⟨z, h.volume_chart hz⟩
  refine (generalType_iff_volume_ratios (k := k) (X := X) h.volume L.coeff
    (volume_formula h) hunit (volume_toFn h) (fun m => (L ^ m).Reg) (ratioField L)
    (fun _ => Iff.rfl) (reg_iff_coeff L)).trans ?_
  refine Iff.trans ?_ (big_iff (L := L)).symm
  refine and_congr_left' ?_
  exact exists_congr fun m => and_congr_right' eff_iff_atGen.symm

end P0096.RatioCriterion
