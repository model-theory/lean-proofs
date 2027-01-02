module

public import Formalized.P0096.Lang.CanonicalCriterion

/-!
# Stalk volumes and canonical-line sections

The hypotheses here follow the types of `openai/math` at d8a83e95 (Lean 4.34.1).
This file checks their use abstractly against P0096 in Lean 4.37.0. Neither
imports from `openai/math` nor compatibility of the two toolchains are assumed.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry KaehlerDifferential

namespace P0096.RatioCriterion

variable {X : Scheme.{0}} [IsIntegral X] {d : ℕ}

/-- Sections before imposing the sheaf's regularity predicate. -/
abbrev Raw (X : Scheme.{0}) := ∀ x : X, X.presheaf.stalk x

variable (vol : ∀ x : X, (Fin d → X.presheaf.stalk x) → X.presheaf.stalk x)
  (coeff : X → X.functionField)

/-- Compatibility of stalk volumes with generization from regularity
of the pointwise exterior product. -/
theorem volume_specializes
    (func line : X → Raw X → Prop)
    (hex : ∀ (x : X) (z : X.presheaf.stalk x), ∃ s, func x s ∧ s x = z)
    (hf : ∀ x s, func x s →
      algebraMap (X.presheaf.stalk x) X.functionField (s x) = s (genericPoint X))
    (hl : ∀ x s, line x s →
      algebraMap (X.presheaf.stalk x) X.functionField (s x) = coeff x * s (genericPoint X))
    (hv : ∀ x (s : Fin d → Raw X), (∀ i, func x (s i)) →
      line x (fun y ↦ vol y (fun i ↦ s i y)))
    (x : X) (z : Fin d → X.presheaf.stalk x) :
    algebraMap (X.presheaf.stalk x) X.functionField (vol x z) =
      coeff x * vol (genericPoint X) (algebraMap (X.presheaf.stalk x) X.functionField ∘ z) := by
  choose s hs he using fun i ↦ hex x (z i)
  have h₁ : (fun i ↦ s i x) = z := funext he
  have h₂ : (fun i ↦ s i (genericPoint X)) =
      algebraMap (X.presheaf.stalk x) X.functionField ∘ z := by
    funext i
    rw [Function.comp_apply, ← he i]
    exact (hf x (s i) (hs i)).symm
  change algebraMap (X.presheaf.stalk x) X.functionField (vol x z) =
      coeff x * vol (genericPoint X) _
  rw [← h₂, ← h₁]
  exact hl x _ (hv x s hs)

variable {k : Type} [Field k] [X.Over (Spec (.of k))]

theorem generators_of_volume (w : VolumeForm k X d)
    (hw : ∀ z, vol (genericPoint X) z = w (D k X.functionField ∘ z))
    (hunit : ∀ x, ∃ z, IsUnit (vol x z))
    (hs : ∀ (x : X) (z : Fin d → X.presheaf.stalk x),
      algebraMap (X.presheaf.stalk x) X.functionField (vol x z) =
        coeff x * vol (genericPoint X) (algebraMap (X.presheaf.stalk x) X.functionField ∘ z)) :
    LocalGenerators w coeff := by
  constructor
  · intro x y hy
    choose z hz using hy
    have he : algebraMap (X.presheaf.stalk x) X.functionField ∘ z = y := funext hz
    exact ⟨vol x z, by rw [hs, he, hw]⟩
  · intro x
    obtain ⟨z, hz⟩ := hunit x
    let f := algebraMap (X.presheaf.stalk x) X.functionField
    refine ⟨f ∘ z, fun i ↦ ⟨z i, rfl⟩, ?_⟩
    rw [← hw, ← hs]
    obtain ⟨b, hb⟩ := hz.exists_right_inv
    exact ⟨(hz.map f).ne_zero, b,
      (inv_eq_of_mul_eq_one_right (by rw [← map_mul, hb, map_one])).symm⟩

variable [CharZero k] [Smooth (X ↘ Spec (.of k))] [IsProper (X ↘ Spec (.of k))]

omit [Smooth (X ↘ Spec (.of k))] in
theorem dimension_of_generic_basis
    (B : Module.Basis (Fin d) X.functionField Ω[X.functionField⁄k]) :
    topologicalKrullDim X = d := by
  have : CharZero X.functionField := charZero_of_injective_algebraMap
    (algebraMap k X.functionField).injective
  obtain ⟨e, ⟨c⟩⟩ := exists_coordinates_model k X
  have he := (Module.finrank_eq_card_basis (differentialBasis c)).symm.trans
    (Module.finrank_eq_card_basis B)
  rw [Fintype.card_fin, Fintype.card_fin] at he
  rw [TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_toNat_trdeg_functionField k,
    ← c.isTranscendenceBasis.cardinalMk_eq_trdeg, Cardinal.mk_fin, Cardinal.toNat_natCast, he]

/-- Five concrete inputs matching the pre-existing scheme-level lemmas:
generic volume formula, local coordinates with unit volume, specialization
of volume (above), the definition of ratios, and regularity via stalks. -/
theorem generalType_iff_volume_ratios
    (hdet : ∃ (B : Module.Basis (Fin d) X.functionField Ω[X.functionField⁄k])
        (a : X.functionField), IsUnit a ∧ ∀ z,
      vol (genericPoint X) z = a * B.det (D k X.functionField ∘ z))
    (hunit : ∀ x, ∃ z, IsUnit (vol x z))
    (hs : ∀ (x : X) (z : Fin d → X.presheaf.stalk x),
      algebraMap (X.presheaf.stalk x) X.functionField (vol x z) =
        coeff x * vol (genericPoint X) (algebraMap (X.presheaf.stalk x) X.functionField ∘ z))
    (reg : ℕ → Raw X → Prop) (R : Subfield X.functionField)
    (hratio : ∀ x, x ∈ R ↔ ∃ (m : ℕ) (s t : Raw X), reg m s ∧ reg m t ∧
      s (genericPoint X) ≠ 0 ∧ t (genericPoint X) = x * s (genericPoint X))
    (hreg : ∀ m f, (∃ s, reg m s ∧ s (genericPoint X) = f) ↔
      ∀ x, coeff x ^ m * f ∈ stalkRing X x) :
    GeneralType k X.functionField ↔
      (∃ m, 0 < m ∧ ∃ s, reg m s ∧ s (genericPoint X) ≠ 0) ∧
      Algebra.IsAlgebraic R X.functionField := by
  obtain ⟨B, a, -, ha⟩ := hdet
  have hgen := generators_of_volume vol coeff (a • B.det) ha hunit hs
  exact generalType_iff_canonical_ratios (dimension_of_generic_basis B) hgen
    (fun s : Raw X ↦ s (genericPoint X)) reg R hratio hreg

end P0096.RatioCriterion
