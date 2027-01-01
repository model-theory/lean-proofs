module

public import Formalized.P0117.Defs
public import Formalized.P0117.Statement
import Formalized.Common.DCF.Saturated
import Formalized.Common.StronglyMinimalSet
import Formalized.P0117.Constants
import Formalized.P0117.Minimal
import Formalized.P0117.Solutions
import Mathlib.Algebra.Order.Monoid.Prod
import PaperLib.RingTheory.HahnSeries.Closure

/-!
# P0117: a criterion for strongly minimal vector fields

`P0117.Frame.isStronglyMinimal`: let `D` be a vector field on the affine variety with the ring of
functions `A`. If `D` is of the special form `P0117.Frame`, and if the zero ideal is the only prime
ideal of `A` that is stable under `D`, then `D` is strongly minimal.

The proof is as follows. Let `𝕌` be a differentially closed field whose constants contain `k`, and
let `Ω` be a saturated extension of it.

* There are new solutions in `Ω`: such a solution exists in a field of Hahn series over `𝕌`, and
  this field embeds in `Ω` (`P0117.Frame.exists_isSolution_notMem`).
* Every new solution is generic over `𝕌`. Indeed, its kernel is a stable prime ideal, so it extends
  to the field of fractions of `A`, and there `P0117.Frame.le_or_generic` applies.
* Any two generic solutions satisfy the same formulas with parameters from `𝕌`
  (`P0117.realize_iff_of_generic`).

So the set of solutions in `𝕌` is infinite and has no definable subset that is infinite and has an
infinite complement.
-/

@[expose] public section

open Cardinal FirstOrder FirstOrder.Language

namespace P0117

universe u

variable {k F : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F]
  {D : Derivation k F F}

open HahnSeries in
/-- Let `D` be a vector field of the special form. Every differential field `𝕌` whose constants
contain `k` has an extension with a solution of `D` that is not in `𝕌`. -/
theorem Frame.exists_isSolution_notMem (fr : Frame D) {𝕌 : Type u} [Field 𝕌] [Algebra k 𝕌]
    (δ : Derivation k 𝕌 𝕌) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra k L) (_ : Algebra 𝕌 L) (_ : IsScalarTower k 𝕌 L)
      (δ' : Derivation k L L) (a : F →ₐ[k] L),
      (∀ x, δ' (algebraMap 𝕌 L x) = algebraMap 𝕌 L (δ x)) ∧ IsSolution D δ' a ∧
        ∀ x, a fr.t ≠ algebraMap 𝕌 L x := by
  have _ : CharZero 𝕌 := charZero_of_injective_algebraMap (algebraMap k 𝕌).injective
  obtain ⟨E⟩ := fr.nonempty_expansion lexWeights
  refine ⟨𝕌⟦ℚ ×ₗ ℚ⟧, inferInstance, inferInstance, inferInstance, inferInstance, E.deriv δ,
    E.series 𝕌, fun x => E.deriv_C δ x, fun f => E.deriv_series δ f, fun x hx => ?_⟩
  -- otherwise `t` would be a constant
  have h1 : E.ι fr.t = E.ι (algebraMap k F ((E.ι fr.t).coeff 0)) := by
    rw [E.ι.commutes]
    ext γ
    by_cases hγ : γ = 0
    · rw [hγ]
      exact (coeff_single_same _ _).symm
    · refine Eq.trans ?_ (coeff_single_of_ne hγ).symm
      have h2 := congrArg (fun y : 𝕌⟦ℚ ×ₗ ℚ⟧ => y.coeff γ) hx
      simp only [E.coeff_series] at h2
      exact (algebraMap k 𝕌).injective ((h2.trans (coeff_single_of_ne hγ)).trans
        (map_zero _).symm)
  refine fr.algebraicIndependent.transcendental 0 ?_
  change IsAlgebraic k fr.t
  rw [E.ι.injective h1]
  exact isAlgebraic_algebraMap _

/-- **A criterion for strongly minimal vector fields.** Let `D` be a vector field on the affine
variety with the ring of functions `A`. If `D` is of the special form, and if the zero ideal is the
only prime ideal of `A` that is stable under `D`, then `D` is strongly minimal. -/
theorem Frame.isStronglyMinimal (fr : Frame D) {A : Subalgebra k F} [IsFractionRing A F]
    {DA : Derivation k A A} (hDA : ∀ f : A, (DA f : F) = D f)
    (hprime : ∀ P : Ideal A, P.IsPrime → (∀ f ∈ P, DA f ∈ P) → P = ⊥) :
    IsStronglyMinimal.{u} DA := by
  intro 𝕌 _ _ δ hδ n g hg
  let := diffStructure (δ.restrictScalars ℤ)
  -- a new solution in a differential field `L`, and a saturated extension `Ω` of `𝕌`
  obtain ⟨L, _, _, _, _, δL, b, hδL, hb, hbt⟩ := fr.exists_isSolution_notMem δ
  obtain ⟨κ, hκ, hκU, hκL⟩ : ∃ κ : Cardinal.{u}, ℵ₀ ≤ κ ∧ #𝕌 < κ ∧ #L < κ :=
    ⟨Order.succ (max ℵ₀ (max #𝕌 #L)), (le_max_left _ _).trans (Order.le_succ _),
      Order.lt_succ_of_le ((le_max_left _ _).trans (le_max_right _ _)),
      Order.lt_succ_of_le ((le_max_right _ _).trans (le_max_right _ _))⟩
  obtain ⟨Ω, _, _, _, _, δΩ, hδΩ, h𝕌, hsat⟩ := DCF.exists_isSaturated_linear.{u, u} hδ κ
  let := diffStructure (δΩ.restrictScalars ℤ)
  let j : 𝕌 ↪ₑ[diffLang] Ω := DCF.elementaryEmbedding hδ hδΩ (algebraMap 𝕌 Ω) h𝕌
  have hj : ⇑j = algebraMap 𝕌 Ω := DCF.coe_elementaryEmbedding hδ hδΩ (algebraMap 𝕌 Ω) h𝕌
  let K : IntermediateField k Ω := (IsScalarTower.toAlgHom k 𝕌 Ω).fieldRange
  have hK : Stable δΩ K := by
    rintro _ ⟨x, rfl⟩
    exact ⟨δ x, (h𝕌 x).symm⟩
  have : IsAlgClosed 𝕌 := hδ.isAlgClosed
  have : IsAlgClosed K := IsAlgClosed.of_ringEquiv 𝕌 K
    (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom k 𝕌 Ω)).toRingEquiv
  -- the solutions are given by one formula
  obtain ⟨σ₀, hσ₀⟩ := exists_formula_solSet.{u} DA g hg
  let σ : diffLang.Formula (𝕌 ⊕ Fin n) := σ₀.relabel (Sum.map (algebraMap k 𝕌) id)
  have hσ (x : Fin n → 𝕌) : σ.Realize (Sum.elim id x) ↔ x ∈ solSet DA δ g := by
    rw [← hσ₀ 𝕌 δ x, Formula.realize_relabel, Sum.elim_comp_map]
    rfl
  have hσΩ (x : Fin n → Ω) : σ.Realize (Sum.elim j x) ↔ x ∈ solSet DA δΩ g := by
    rw [← hσ₀ Ω δΩ x, Formula.realize_relabel, Sum.elim_comp_map, hj,
      IsScalarTower.algebraMap_eq k 𝕌 Ω]
    rfl
  have hnew {a : F →ₐ[k] Ω} (ha : ¬ a.fieldRange ≤ K) : ¬ ∃ y, (fun i => a (g i)) = j ∘ y := by
    rintro ⟨y, hy⟩
    refine ha (fieldRange_le_of_adjoin_eq_top hg fun i => ⟨y i, ?_⟩)
    rw [congrFun hy i, hj]
    rfl
  -- a new solution is generic
  have hgen (x : Fin n → Ω) (hx : σ.Realize (Sum.elim j x)) (hx' : ¬ ∃ y, x = j ∘ y) :
      ∃ a : F →ₐ[k] Ω, IsSolution D δΩ a ∧ Generic a K ∧ x = fun i => a (g i) := by
    obtain ⟨a, ha, rfl⟩ := (hσΩ x).1 hx
    have hker : RingHom.ker a.toRingHom = ⊥ := hprime _ (RingHom.ker_isPrime _) fun f hf => by
      change a (DA f) = 0
      rw [← ha, show a f = 0 from hf, map_zero]
    obtain ⟨a', ha', haa'⟩ := exists_isSolution_of_injective hDA ha
      ((RingHom.injective_iff_ker_eq_bot _).2 hker)
    refine ⟨a', ha', (fr.le_or_generic ha' hK).resolve_left fun h => hx' ?_, funext fun i =>
      (haa' (g i)).symm⟩
    choose y hy using fun i => h ⟨g i, rfl⟩
    refine ⟨y, funext fun i => ?_⟩
    rw [Function.comp_apply, Function.comp_apply, hj, ← haa']
    exact (hy i).symm
  have main := j.infinite_and_finite_or_finite_diff hsat hκ hκU (σ := σ) ?_ ?_
  · simp only [hσ] at main
    exact main
  · -- there is a new solution
    obtain ⟨ψ, hψ⟩ := DCF.exists_algHom (δK := δ.restrictScalars ℤ)
      (δL := δL.restrictScalars ℤ) hδL h𝕌 hδΩ hsat hκ (lift_lt.2 hκL)
    let a : F →ₐ[k] Ω := (ψ.restrictScalars k).comp b
    have ha : IsSolution D δΩ a := fun f => (hψ (b f)).trans (congrArg ψ (hb f))
    refine ⟨fun i => a (g i), (hσΩ _).2 ⟨a.comp A.val, fun f => ?_, rfl⟩, hnew fun h => ?_⟩
    · change δΩ (a f) = a (DA f)
      rw [ha, hDA]
    · obtain ⟨x, hx⟩ := h ⟨fr.t, rfl⟩
      exact hbt x (ψ.injective ((ψ.commutes x).trans hx).symm)
  · -- two new solutions satisfy the same formulas
    intro x x' hx hxn hx' hxn' φ hφ
    obtain ⟨a, ha, hag, rfl⟩ := hgen x hx hxn
    obtain ⟨a', ha', hag', rfl⟩ := hgen x' hx' hxn'
    have h1 := realize_iff_of_generic hδΩ hK ha ha' hag hag' φ
      (fun m => ⟨algebraMap 𝕌 Ω m, m, rfl⟩) fun i => (g i : F)
    rw [hj] at hφ ⊢
    exact h1.1 hφ

end P0117
