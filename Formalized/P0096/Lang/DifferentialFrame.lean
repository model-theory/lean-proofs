module

public import Formalized.P0096.Lang.ChartCriterion
public import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
public import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
public import TauCeti.RingTheory.Derivation.Localization

/-!
# From a basis of exact Kähler differentials on a chart to a frame

The dual coordinate functionals on the module of differentials give
derivations of the coordinate ring. They extend to the function field.
In characteristic zero the resulting duality forces algebraic independence.
-/

@[expose] public section
noncomputable section

namespace P0096.RatioCriterion

open scoped nonZeroDivisors
open KaehlerDifferential

variable {k K : Type} [Field k] [Field K] [Algebra k K] {d : ℕ}

theorem isDer_derivation (D : Derivation k K K) :
    IsDer (algebraMap k K).fieldRange ⊤ D := by
  refine ⟨fun x _ y _ ↦ map_add _ _ _, fun x _ y _ ↦ ?_, ?_⟩
  · simp [Derivation.leibniz]
  · rintro x ⟨a, rfl⟩
    exact D.map_algebraMap a

/-- A dual system of derivations on the function field determines a system
of coordinates whenever its size is the transcendence degree. -/
theorem coord_of_dual [CharZero K] (c : Coordinates k K d) (y : Fin d → K)
    (D : Fin d → Derivation k K K)
    (hdual : ∀ i j, D i (y j) = if i = j then 1 else 0) :
    Coord (algebraMap k K).fieldRange ⊤ y (fun i ↦ D i) := by
  let F := (algebraMap k K).fieldRange
  have hy : AlgebraicIndependent F y := by
    refine algebraicIndependent_of_transcendental fun S _ i hi h ↦ ?_
    have hz := (isDer_derivation (D i)).eq_zero le_top (S := y '' S)
      (fun _ _ ↦ trivial) (by
        rintro _ ⟨j, hj, rfl⟩
        have hij : i ≠ j := fun he ↦ hi (he.symm ▸ hj)
        simp [hdual, hij])
      (x := y i) trivial h
    simp [hdual] at hz
  exact ⟨le_top, fun _ ↦ trivial,
    fun x _ ↦ isAlgebraic_of_independent hy (fun i ↦ c.coord.alg _ trivial)
      (c.coord.alg x trivial),
    fun i ↦ isDer_derivation (D i), fun _ _ _ ↦ trivial, hdual⟩

variable {A : Subring K} [Algebra k A] [IsScalarTower k A K] [IsFractionRing A K]

/-- Exact coordinate differentials on a smooth affine chart give partial
derivatives of the function field which preserve the chart ring. -/
theorem exists_frame_of_basis [CharZero K] (c : Coordinates k K d)
    (x : Fin d → A) (B : Module.Basis (Fin d) A Ω[A⁄k])
    (hB : ∀ i, D k A (x i) = B i) :
    ∃ u : Frame k A d, u.x = algebraMap A K ∘ x := by
  let v : Fin d → Derivation k A K := fun i ↦
    ((Algebra.linearMap A K).comp (B.coord i)).compDer (D k A)
  let w : Fin d → Derivation k K K := fun i ↦ (v i).extendOfIsLocalization A⁰
  have hext : ∀ i (a : A), w i (algebraMap A K a) = algebraMap A K (B.coord i (D k A a)) := by
    intro i a
    exact Derivation.extendOfIsLocalization_algebraMap A⁰ (v i) a
  have hdual : ∀ i j, w i ((algebraMap A K ∘ x) j) = if i = j then 1 else 0 := by
    intro i j
    rw [Function.comp_apply, hext, hB, Module.Basis.coord_apply, B.repr_self,
      Finsupp.single_apply]
    by_cases h : i = j
    · subst j
      simp
    · simp [h]
  obtain ⟨u, hu, hw⟩ := exists_coordinates (coord_of_dual c _ w hdual)
  refine ⟨⟨u, fun i ↦ ?_, fun i z hz ↦ ?_⟩, hu⟩
  · rw [hu]
    exact (x i).property
  · have hwi : ⇑(u.partialDeriv i) = ⇑(w i) := congrFun hw i
    rw [hwi]
    change w i (algebraMap A K ⟨z, hz⟩) ∈ A
    rw [hext]
    exact (B.coord i (D k A ⟨z, hz⟩)).property

/-- Standard smooth affine charts have a frame, and one may choose the
frame so that the differentials are a basis of the cotangent module. -/
theorem exists_frame_standard_smooth [CharZero K] (c : Coordinates k K d)
    [Algebra.IsStandardSmoothOfRelativeDimension d k A] :
    ∃ (u : Frame k A d) (x : Fin d → A) (B : Module.Basis (Fin d) A Ω[A⁄k]),
      u.x = algebraMap A K ∘ x ∧ ∀ i, D k A (x i) = B i := by
  classical
  have : Algebra.IsStandardSmooth k A :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth d
  obtain ⟨-, I, B, hB⟩ :=
    (Algebra.IsStandardSmooth.iff_exists_basis_kaehlerDifferential (R := k) (S := A)).1
      inferInstance
  have : Finite I := Module.Finite.finite_basis B
  let _ := Fintype.ofFinite I
  have hcard : Fintype.card I = d :=
    (Module.finrank_eq_card_basis B).symm.trans
      (Module.finrank_eq_of_rank_eq
        (Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential d))
  let e := Fintype.equivFinOfCardEq hcard
  choose x hx using fun i ↦ hB (Set.mem_range_self i)
  have hx' : ∀ i, D k A (x (e.symm i)) = B.reindex e i := by
    intro i
    rw [Module.Basis.reindex_apply, hx]
  obtain ⟨u, hu⟩ := exists_frame_of_basis c (fun i ↦ x (e.symm i)) (B.reindex e) hx'
  exact ⟨u, _, _, hu, hx'⟩

end P0096.RatioCriterion
