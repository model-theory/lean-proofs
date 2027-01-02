module

public import Formalized.P0096.Lang.WedgeComparison

/-!
# A general type criterion using only local generators of the canonical line

For smooth integral proper models, the two local tests below suffice:
wedges of differentials of local functions are regular, and at each point
some such wedge generates the canonical line. No chart, coordinates,
valuation or choice of scalar is required in the input to the final theorem.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry KaehlerDifferential

namespace P0096.RatioCriterion

variable {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
  [X.Over (Spec (.of k))] {d : ℕ}

abbrev VolumeForm (k : Type) [Field k] (X : Scheme.{0}) [IsIntegral X]
    [X.Over (Spec (.of k))] (d : ℕ) :=
  Ω[X.functionField⁄k] [⋀^Fin d]→ₗ[X.functionField] X.functionField

/-- A choice of generic trivialization, evaluated at each stalk using the
line-bundle coefficients. The two tests apply to ordinary local functions. -/
structure LocalGenerators (w : VolumeForm k X d) (coeff : X → X.functionField) : Prop where
  regular : ∀ (x : X) (y : Fin d → X.functionField), (∀ i, y i ∈ stalkRing X x) →
    coeff x * w (D k X.functionField ∘ y) ∈ stalkRing X x
  generator : ∀ x : X, ∃ y : Fin d → X.functionField, (∀ i, y i ∈ stalkRing X x) ∧
    coeff x * w (D k X.functionField ∘ y) ≠ 0 ∧
    (coeff x * w (D k X.functionField ∘ y))⁻¹ ∈ stalkRing X x

variable {w : VolumeForm k X d} {coeff : X → X.functionField}

theorem LocalGenerators.ne_zero (h : LocalGenerators w coeff) : w ≠ 0 := by
  obtain ⟨x⟩ : Nonempty X := inferInstance
  obtain ⟨y, -, hn, -⟩ := h.generator x
  intro he
  simp [he] at hn

theorem LocalGenerators.ne_zero_on_coordinates [CharZero X.functionField]
    (h : LocalGenerators w coeff) (c : Coordinates k X.functionField d) :
    w (D k X.functionField ∘ c.x) ≠ 0 := by
  have hb : ⇑(differentialBasis c) = D k X.functionField ∘ c.x :=
    funext (differentialBasis_apply c)
  exact fun hz ↦ h.ne_zero ((w.map_basis_eq_zero_iff (differentialBasis c)).mp (hb.symm ▸ hz))

variable [CharZero k] [Smooth (X ↘ Spec (.of k))] [IsProper (X ↘ Spec (.of k))]

/-- Characterization including the conversion of a fixed generic frame.
The reverse direction uses only the valuative criterion and a local generator. -/
theorem regular_iff_generators (c : Coordinates k X.functionField d)
    (h : LocalGenerators w coeff) (m : ℕ) (f : X.functionField) :
    (∀ x, coeff x ^ m * f ∈ stalkRing X x) ↔
      c.IsRegular m (f * (w (D k X.functionField ∘ c.x))⁻¹ ^ m) := by
  have : CharZero X.functionField := charZero_of_injective_algebraMap
    (algebraMap k X.functionField).injective
  let a := w (D k X.functionField ∘ c.x)
  have ha : a ≠ 0 := h.ne_zero_on_coordinates c
  constructor
  · intro hf V hV
    obtain ⟨x, hx⟩ := exists_stalk_le V hV.algebraMap_mem
    obtain ⟨y, hy, hu, hi⟩ := h.generator x
    rw [wedge_jacobian c] at hu hi
    have hj := right_ne_zero_of_mul (right_ne_zero_of_mul hu)
    have hc := left_ne_zero_of_mul hu
    refine ⟨_, hx ((stalkRing X x).mul_mem (hf x) ((stalkRing X x).pow_mem hi m)),
      y, fun i ↦ hx (hy i), ?_⟩
    change f * a⁻¹ ^ m = coeff x ^ m * f * (coeff x * (a * c.jacobian y))⁻¹ ^ m *
      c.jacobian y ^ m
    simp only [inv_pow, mul_pow]
    field_simp
  · intro hf x
    obtain ⟨A⟩ := exists_atlas c
    let u := (A x).chart.frame
    have hr := h.regular x u.x (fun i ↦ (A x).le_stalk (u.regular i))
    rw [wedge_jacobian c] at hr
    have ht := (regular_iff_stalk c A m _).mp hf x
    have hm := (stalkRing X x).mul_mem ((stalkRing X x).pow_mem hr m) ht
    convert hm using 1
    change coeff x ^ m * f = (coeff x * (a * c.jacobian u.x)) ^ m *
      (f * a⁻¹ ^ m / c.jacobian u.x ^ m)
    have hj := u.jac_ne_zero c
    simp only [inv_pow, mul_pow]
    field_simp

/-- A version ready for the big-line-bundle criterion. The auxiliary
hypotheses `hratio` and `hreg` are respectively the definition of the ratio
field and the stalk criterion for global sections of powers of a line bundle.
Only `hgen` concerns the identification with the canonical sheaf. -/
theorem generalType_iff_canonical_ratios
    (hdim : topologicalKrullDim X = d)
    (hgen : LocalGenerators w coeff)
    {Raw : Type} (atGen : Raw → X.functionField) (reg : ℕ → Raw → Prop)
    (R : Subfield X.functionField)
    (hratio : ∀ x, x ∈ R ↔ ∃ (m : ℕ) (s t : Raw), reg m s ∧ reg m t ∧
      atGen s ≠ 0 ∧ atGen t = x * atGen s)
    (hreg : ∀ m f, (∃ s, reg m s ∧ atGen s = f) ↔
      ∀ x, coeff x ^ m * f ∈ stalkRing X x) :
    GeneralType k X.functionField ↔
      (∃ m, 0 < m ∧ ∃ s, reg m s ∧ atGen s ≠ 0) ∧
      Algebra.IsAlgebraic R X.functionField := by
  have : CharZero X.functionField := charZero_of_injective_algebraMap
    (algebraMap k X.functionField).injective
  obtain ⟨e, ⟨c⟩⟩ := exists_coordinates_model k X
  have hed : e = d := by
    rw [TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_toNat_trdeg_functionField k,
      ← c.isTranscendenceBasis.cardinalMk_eq_trdeg, Cardinal.mk_fin, Cardinal.toNat_natCast] at hdim
    exact_mod_cast hdim
  subst e
  exact generalType_iff_raw c atGen reg R hratio _ (inv_ne_zero (hgen.ne_zero_on_coordinates c))
    (fun m f ↦ (hreg m f).trans (regular_iff_generators c hgen m f))
    (IntermediateField.fg_top_iff.mpr inferInstance)

end P0096.RatioCriterion
