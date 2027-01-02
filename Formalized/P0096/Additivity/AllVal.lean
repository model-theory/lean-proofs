module

public import Formalized.P0096.Bridge
public import Formalized.P0096.Lang.GeometricLang

/-!
# Regular pluricanonical forms at arbitrary valuations

On a smooth proper model a valuation has a center. One differential frame
near the center gives a nonzero Jacobian which tests every regular form of
every degree at this valuation. The ground field need not be algebraically closed.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory P0096.RatioCriterion

namespace P0096.Cover

variable {Ω : Type} [Field Ω] [CharZero Ω] {F E : Subfield Ω}

/-- A finite set of field generators gives an affine model. Compactify it
and resolve its projective closure, keeping the original embedding into Ω. -/
theorem exists_smooth_proper_model
    (hFG : ∃ S : Finset Ω, E = F ⊔ Subfield.closure S) :
    ∃ (X : Scheme.{0}) (_ : X.Over (Spec (.of F))) (_ : IsIntegral X)
      (_ : Smooth (X ↘ Spec (.of F))) (_ : IsProper (X ↘ Spec (.of F)))
      (j : X.functionField →ₐ[F] Ω), j.toRingHom.fieldRange = E := by
  obtain ⟨S, hS⟩ := hFG
  let a : S → Ω := fun i ↦ i
  let A := Algebra.adjoin F (Set.range a)
  have : Algebra.FiniteType F A := coordRing_finiteType F a
  obtain ⟨Y, _, _, _, _, _, _, _, ⟨eY⟩⟩ := ProjectiveModel.exists_projectiveModel F A
  let π := Y ↘ Spec (.of F)
  obtain ⟨X, f, hr⟩ := empty_resolution π
  let o : X.Over (Spec (.of F)) := ⟨f ≫ π⟩
  have := hr.integral
  have := hr.projective
  let e := ((biratFunctionFieldEquivOver π f hr.birat).symm.trans eY).trans
    (coordFractionEquiv F a)
  let K := IntermediateField.adjoin F (Set.range a)
  let j : X.functionField →ₐ[F] Ω := K.val.comp e.toAlgHom
  refine ⟨X, o, inferInstance, hr.snc.smooth, IsProjective.isProper (f ≫ π), j, ?_⟩
  have ha : Set.range a = (S : Set Ω) := by
    ext x
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ i.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  rw [hS, sup_closure_eq, ← ha]
  change j.toRingHom.fieldRange = K.toSubfield
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact (e y).2
  · intro hx
    obtain ⟨y, hy⟩ := e.surjective ⟨x, hx⟩
    exact ⟨y, congrArg Subtype.val hy⟩

variable {d : ℕ}

/-- A single frame near a center works in all degrees. -/
theorem exists_valuation_frame {k : Type} [Field k] [CharZero k] {X : Scheme.{0}}
    [IsIntegral X] [X.Over (Spec (.of k))] [Smooth (X ↘ Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))] (c : Coordinates k X.functionField d)
    (V : ValuationSubring X.functionField) (hF : ∀ a : k, algebraMap k X.functionField a ∈ V) :
    ∃ u : Fin d → X.functionField, (∀ i, u i ∈ V) ∧ c.jacobian u ≠ 0 ∧
      ∀ (m : ℕ) (g : X.functionField), c.IsRegular m g → g / c.jacobian u ^ m ∈ V := by
  have : CharZero X.functionField := charZero_of_injective_algebraMap
    (algebraMap k X.functionField).injective
  obtain ⟨A⟩ := exists_atlas c
  obtain ⟨x, hx⟩ := exists_stalk_le V hF
  let u := (A x).chart.frame
  exact ⟨u.x, fun i ↦ hx ((A x).le_stalk (u.regular i)), u.jac_ne_zero c,
    fun m g hg ↦ hx ((regular_iff_stalk c A m g).mp hg x)⟩

variable {t : Fin d → Ω} {δ : Fin d → Ω → Ω}

/-- Uniformly over all regular forms and all degrees, one tuple in the
valuation ring gives a local generator with nonzero Jacobian. -/
theorem exists_regForm_frame
    (hFG : ∃ S : Finset Ω, E = F ⊔ Subfield.closure S)
    (hC : Coord F E t δ) (V : Subring Ω) (hV : IsValRing E V) (hF : ∀ z ∈ F, z ∈ V) :
    ∃ u : Fin d → Ω, (∀ i, u i ∈ V) ∧ jac δ u ≠ 0 ∧
      ∀ (m : ℕ) (g : Ω), RegForm F E δ m g → g / jac δ u ^ m ∈ V := by
  obtain ⟨X, _, _, _, _, j, hj⟩ := exists_smooth_proper_model hFG
  have : CharZero X.functionField := charZero_of_injective_algebraMap
    (algebraMap F X.functionField).injective
  let J := j.toRingHom
  have hFJ : (algebraMap F X.functionField).fieldRange.map J = F := by
    rw [RingHom.map_fieldRange]
    have he : J.comp (algebraMap F X.functionField) = F.subtype := RingHom.ext j.commutes
    rw [he, Subfield.fieldRange_subtype]
  have hEJ : (⊤ : Subfield X.functionField).map J = E := by
    rw [← RingHom.fieldRange_eq_map]
    exact hj
  have hi := fldIso_map (F := (algebraMap F X.functionField).fieldRange) (E := ⊤) J le_top
  rw [hFJ, hEJ] at hi
  obtain ⟨c, _, hδ⟩ := exists_coordinates (F := F) (E := X.functionField) (hi.symm.coord hC)
  let W : ValuationSubring X.functionField :=
    { toSubring := V.comap J
      mem_or_inv_mem' x := by
        change J x ∈ V ∨ J x⁻¹ ∈ V
        rw [map_inv₀]
        exact hV.total _ (hi.maps x trivial) }
  have hW : ∀ a : F, algebraMap F X.functionField a ∈ W :=
    fun a ↦ hF _ (hi.base _ ⟨a, rfl⟩)
  obtain ⟨u, hu, hn, hreg⟩ := exists_valuation_frame c W hW
  have hJac : J (c.jacobian u) = jac δ (fun i ↦ J (u i)) := by
    unfold Coordinates.jacobian jac
    rw [RingHom.map_det]
    congr 1
    ext i l
    change J (c.partialDeriv i (u l)) = δ i (J (u l))
    have he : c.partialDeriv i (u l) = Function.invFun J (δ i (J (u l))) :=
      congrFun (congrFun hδ i) (u l)
    rw [he]
    exact hi.right _ (hC.maps i _ (hi.maps _ trivial))
  refine ⟨fun i ↦ J (u i), fun i ↦ hu i, hJac ▸ (map_ne_zero J).mpr hn, ?_⟩
  intro m g hg
  have hg' : c.IsRegular m (Function.invFun J g) := by
    rw [c.isRegular_iff, hδ]
    exact hi.symm.regForm hC hg
  have hmem : J (Function.invFun J g / c.jacobian u ^ m) ∈ V := hreg m _ hg'
  rwa [map_div₀, map_pow, hi.right g hg.1, hJac] at hmem

/-- Regularity along prime divisors implies regularity at every valuation
of E trivial on F, including the trivial valuation and valuations of higher rank. -/
theorem regForm_at_valuation {m : ℕ} {g : Ω}
    (hFG : ∃ S : Finset Ω, E = F ⊔ Subfield.closure S)
    (hC : Coord F E t δ) (hg : RegForm F E δ m g)
    (V : Subring Ω) (hV : IsValRing E V) (hF : ∀ z ∈ F, z ∈ V) :
    ∃ b ∈ V, ∃ u : Fin d → Ω, (∀ i, u i ∈ V) ∧ g = b * jac δ u ^ m := by
  obtain ⟨u, hu, hn, hreg⟩ := exists_regForm_frame hFG hC V hV hF
  exact ⟨_, hreg m g hg, u, hu, (div_mul_cancel₀ _ (pow_ne_zero m hn)).symm⟩

end P0096.Cover
