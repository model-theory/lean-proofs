module

public import Formalized.P0117.Foliation
public import Formalized.P0117.Statement
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Topology.KrullDimension
public import TauCeti.RingTheory.HahnSeries.Derivation
import Formalized.Common.DCF.Existence
import Formalized.Common.DCF.QuantifierElimination
import Formalized.P0117.Affine
import Formalized.P0117.HahnClosed
import Formalized.P0117.Solutions
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import TauCeti.RingTheory.Derivation.Localization

/-!
# P0117: tests of the definitions

This file has an example for the hypotheses of `P0117.main`, and tests of the definition of strongly
minimal vector fields.

* `P0117.exists_foliation_not_isAlgebraicallyIntegrable`: the hypotheses of `P0117.main` can be
  satisfied. The example in the proof is the affine plane over `ℂ` with the foliation that is
  defined by the vector field `x ∂/∂x + √2 y ∂/∂y`.
* `P0117.IsStronglyMinimal.exists_infinite`: a strongly minimal vector field on an affine variety
  has infinitely many solutions in some differentially closed field. So the definition is not true
  for trivial reasons.
* `P0117.mem_solSet_X`: the set of solutions of a vector field on the affine space, in coordinates.
* `P0117.not_isStronglyMinimal_zero`: the vector field `0` on the affine plane is not strongly
  minimal.
* `P0117.not_isStronglyMinimal_linear`: the vector field `x ∂/∂x + μ y ∂/∂y` on the affine plane is
  not strongly minimal. For `μ = √2` it defines the foliation of the first example. So a foliation
  as in `P0117.main` can also be defined by a vector field that is not strongly minimal.

For the first statement, we embed the field `ℂ(x, y)` in the field `ℂ⟦ℝ⟧` of Hahn series in one
variable `T` with real exponents. Here `x` goes to `T`, and `y` goes to `T ^ √2`. This is an
embedding, because `√2` is irrational. The vector field becomes the derivation of `ℂ⟦ℝ⟧` that
multiplies the coefficient at `T ^ γ` by `γ`. A series is a constant of this derivation only if it
is in `ℂ`.
-/

@[expose] public section

open AlgebraicGeometry FirstOrder FirstOrder.Language HahnSeries MvPolynomial

universe u v w

namespace P0117

/-! ### The hypotheses of the theorem -/

/-- The numbers `m + n √2` with natural numbers `m` and `n` are distinct. -/
theorem injective_sum_sqrt_two :
    Function.Injective fun m : Fin 2 →₀ ℕ => m.sum fun i n => n • (![1, √2] i : ℝ) := by
  intro m n h
  have h1 (m : Fin 2 →₀ ℕ) : (m.sum fun i n => n • (![1, √2] i : ℝ)) = m 0 + m 1 * √2 := by
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
    simp
  simp only [h1] at h
  have h2 : m 1 = n 1 := by
    by_contra hne
    have h3 : ((m 1 : ℚ) - n 1 : ℚ) ≠ 0 := sub_ne_zero.2 (Nat.cast_injective.ne hne)
    refine irrational_sqrt_two ⟨((n 0 : ℚ) - m 0) / ((m 1 : ℚ) - n 1), ?_⟩
    have h4 : ((m 1 : ℝ) - n 1) ≠ 0 := by exact_mod_cast h3
    push_cast
    rw [div_eq_iff h4]
    linear_combination -h
  have h3 : m 0 = n 0 := by
    rw [h2] at h
    exact_mod_cast add_right_cancel h
  ext i
  fin_cases i
  exacts [h3, h2]

section Weight

variable {K Γ : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  (w : Γ →+ K) (e : Fin 2 → Γ)

/-- The homomorphism from the polynomial ring `K[x, y]` to the field of Hahn series that maps `x`
and `y` to the monomials with the exponents `e₀` and `e₁`. It is injective if these exponents are
independent. -/
noncomputable def monomialHom : MvPolynomial (Fin 2) K →ₐ[K] K⟦Γ⟧ := aeval fun i => single (e i) 1

/-- The vector field `w(e₀) x ∂/∂x + w(e₁) y ∂/∂y` on the plane. -/
noncomputable def linearField : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
  mkDerivation K fun i => C (w (e i)) * X i

theorem weightDerivation_monomialHom (p : MvPolynomial (Fin 2) K) :
    weightDerivation w (monomialHom e p) = monomialHom e (linearField w e p) := by
  have hX (i : Fin 2) : monomialHom (K := K) e (X i) = single (e i) 1 := aeval_X _ i
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← algebraMap_eq, AlgHom.commutes, Derivation.map_algebraMap, Derivation.map_algebraMap,
      map_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p i hp =>
    have hc : algebraMap K K⟦Γ⟧ (w (e i)) = single 0 (w (e i)) := rfl
    have hi : weightDerivation w (monomialHom e (X i)) = monomialHom e (linearField w e (X i)) := by
      rw [linearField, mkDerivation_X, map_mul, ← algebraMap_eq, AlgHom.commutes, hX,
        weightDerivation_single, hc, single_mul_single, zero_add]
    rw [map_mul, Derivation.leibniz, hp, hi, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_mul, map_mul]

variable {w e}

/-- Let `w` be an injective homomorphism from the ordered group `Γ` to the field `K`, and let `e₀`
and `e₁` be independent elements of `Γ`. Then the field `L` of rational functions in `x` and `y` has
a derivation `v ≠ 0` over `K` without nonconstant first integrals. In the proof, `v` is the
extension of the vector field `w(e₀) x ∂/∂x + w(e₁) y ∂/∂y`. -/
theorem exists_derivation_fractionRing (hw : Function.Injective w)
    (he : Function.Injective fun m : Fin 2 →₀ ℕ => m.sum fun i n => n • e i) (he0 : e 0 ≠ 0)
    (L : Type*) [Field L] [Algebra K L] [Algebra (MvPolynomial (Fin 2) K) L]
    [IsScalarTower K (MvPolynomial (Fin 2) K) L] [IsFractionRing (MvPolynomial (Fin 2) K) L] :
    ∃ v : Derivation K L L, v ≠ 0 ∧ ∀ f, v f = 0 → f ∈ (algebraMap K L).range := by
  have hφ : Function.Injective (monomialHom (K := K) e).toRingHom := algebraicIndependent_single he
  let v₀ : Derivation K (MvPolynomial (Fin 2) K) L :=
    (Algebra.linearMap (MvPolynomial (Fin 2) K) L).compDer (linearField w e)
  let v : Derivation K L L :=
    v₀.extendOfIsLocalization (nonZeroDivisors (MvPolynomial (Fin 2) K))
  have hv (p : MvPolynomial (Fin 2) K) :
      v (algebraMap _ L p) = algebraMap _ L (linearField w e p) :=
    Derivation.extendOfIsLocalization_algebraMap _ _ p
  have key (f : L) : weightDerivation w (IsFractionRing.lift hφ f) = IsFractionRing.lift hφ (v f) :=
    DCF.deriv_lift (δ := (linearField w e).restrictScalars ℤ) (δ' := v.restrictScalars ℤ)
      (δM := (weightDerivation w).restrictScalars ℤ) hv hφ (weightDerivation_monomialHom w e) f
  refine ⟨v, fun h => ?_, fun f hf => ⟨(IsFractionRing.lift hφ f).coeff 0, ?_⟩⟩
  · have h1 : v (algebraMap (MvPolynomial (Fin 2) K) L (X 0)) = 0 := by rw [h]; rfl
    rw [hv, linearField, mkDerivation_X, map_eq_zero_iff _ (IsFractionRing.injective _ L)] at h1
    refine mul_ne_zero ?_ (X_ne_zero 0) h1
    rw [Ne, C_eq_zero, map_eq_zero_iff w hw]
    exact he0
  · refine (IsFractionRing.lift hφ).injective ?_
    rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 2) K), IsFractionRing.lift_algebraMap]
    refine ((monomialHom e).commutes _).trans ?_
    ext γ
    have h1 : w γ * (IsFractionRing.lift hφ f).coeff γ = 0 := by
      rw [← coeff_weightDerivation, key, hf, map_zero, coeff_zero]
    by_cases hγ : γ = 0
    · rw [hγ]
      exact coeff_single_same _ _
    · refine (coeff_single_of_ne hγ).trans ?_
      exact ((mul_eq_zero.1 h1).resolve_left fun h => hγ (hw (h.trans (map_zero w).symm))).symm

end Weight

/-- **The hypotheses of the main theorem can be satisfied.** There are an integral scheme of
dimension two that is locally of finite type over the complex numbers and a foliation on it that is
not algebraically integrable. In the proof, the scheme is the affine plane, and the foliation is
defined by the vector field `x ∂/∂x + √2 y ∂/∂y`. -/
theorem exists_foliation_not_isAlgebraicallyIntegrable :
    ∃ (X : Scheme.{0}) (_ : X.Over (Spec (.of ℂ))) (_ : IsIntegral X),
      LocallyOfFiniteType (X ↘ Spec (.of ℂ)) ∧ topologicalKrullDim X = 2 ∧
        ∃ ℱ : Foliation ℂ X, ¬ ℱ.IsAlgebraicallyIntegrable := by
  obtain ⟨v, hv0, hv⟩ := exists_derivation_fractionRing (w := (Complex.ofRealHom : ℝ →+ ℂ))
    Complex.ofReal_injective injective_sum_sqrt_two one_ne_zero
    (FractionRing (MvPolynomial (Fin 2) ℂ))
  let X : Scheme.{0} := Spec (.of (MvPolynomial (Fin 2) ℂ))
  let : X.Over (Spec (.of ℂ)) :=
    ⟨Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin 2) ℂ)))⟩
  have : IsIntegral X := inferInstanceAs (IsIntegral (Spec (.of (MvPolynomial (Fin 2) ℂ))))
  refine ⟨X, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · refine HasRingHomProperty.Spec_iff.2 ?_
    exact RingHom.finiteType_algebraMap.2 inferInstance
  · refine (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans ?_
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      Nat.card_fin, zero_add]
    rfl
  · let e := Scheme.Hom.functionFieldAlgEquivOfIsOpenImmersion (k := ℂ) (Y := X)
      (CategoryTheory.CategoryStruct.id X) (CategoryTheory.Category.id_comp _)
      (FractionRing (MvPolynomial (Fin 2) ℂ))
    obtain ⟨v', hv'⟩ := exists_derivation_of_equiv v e
    have hv'0 : v' ≠ 0 := fun h => hv0 (Derivation.ext fun f => by
      obtain ⟨g, rfl⟩ := e.surjective f
      rw [← hv', h]
      exact map_zero e)
    refine ⟨⟨Submodule.span _ {v'}, finrank_span_singleton hv'0⟩, ?_⟩
    rintro ⟨f, hf, hf'⟩
    have h1 : v (e f) = 0 := by
      rw [← hv', hf v' (Submodule.mem_span_singleton_self v'), map_zero]
    obtain ⟨c, hc⟩ := hv _ h1
    exact hf' ⟨c, e.injective ((e.commutes c).trans hc)⟩

/-! ### The definition of strongly minimal vector fields -/

/-- A strongly minimal vector field on an affine variety has infinitely many solutions in some
differentially closed field. -/
theorem IsStronglyMinimal.exists_infinite {k : Type v} {A : Type w} [Field k] [CharZero k]
    [CommRing A] [Algebra k A] [Algebra.FiniteType k A] {D : Derivation k A A}
    (h : IsStronglyMinimal.{max v u} D) :
    ∃ (𝕌 : Type (max v u)) (_ : Field 𝕌) (_ : Algebra k 𝕌) (δ : Derivation k 𝕌 𝕌) (n : ℕ)
      (g : Fin n → A), IsDifferentiallyClosed (δ.restrictScalars ℤ) ∧
        Algebra.adjoin k (Set.range g) = ⊤ ∧ (solSet D δ g).Infinite := by
  obtain ⟨𝕌, _, _, δ, hδ⟩ := DCF.exists_isDifferentiallyClosed_constants.{v, u} k
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := A)
  have hg : Algebra.adjoin k (Set.range fun i => (s.equivFin.symm i : A)) = ⊤ := by
    rw [← hs]
    congr 1
    ext x
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (s.equivFin.symm i).2, fun hx => ⟨s.equivFin ⟨x, hx⟩, by simp⟩⟩
  exact ⟨𝕌, _, _, δ, _, _, hδ, hg, (h 𝕌 δ hδ _ _ hg).1⟩

/-- The solutions of the vector field `D` on the affine space, in coordinates: these are the tuples
`p` such that `δ pᵢ` is the value of the polynomial `D xᵢ` at `p` for every `i`. -/
theorem mem_solSet_X {k 𝕌 : Type*} [Field k] [Field 𝕌] [Algebra k 𝕌] {n : ℕ}
    {D : Derivation k (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k)} {δ : Derivation k 𝕌 𝕌}
    {p : Fin n → 𝕌} : p ∈ solSet D δ X ↔ ∀ i, δ (p i) = aeval p (D (X i)) := by
  constructor
  · rintro ⟨a, ha, rfl⟩ i
    rw [← aeval_unique a]
    exact ha (X i)
  · intro h
    refine ⟨aeval p, fun f => ?_, funext fun i => (aeval_X p i).symm⟩
    induction f using MvPolynomial.induction_on with
    | C c => rw [aeval_C, δ.map_algebraMap, ← algebraMap_eq, D.map_algebraMap, map_zero]
    | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]
    | mul_X f i hf =>
      rw [map_mul, δ.leibniz, hf, D.leibniz, map_add, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, map_mul, map_mul, aeval_X, h i]

/-- If infinitely many solutions of the vector field `D` on the affine space satisfy `xᵢ = 0`, and
infinitely many solutions do not, then `D` is not strongly minimal. -/
theorem not_isStronglyMinimal_of_infinite {k : Type v} {𝕌 : Type u} [Field k] [Field 𝕌]
    [Algebra k 𝕌] {n : ℕ} {D : Derivation k (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k)}
    {δ : Derivation k 𝕌 𝕌} (hδ : IsDifferentiallyClosed (δ.restrictScalars ℤ)) (i : Fin n)
    (h₁ : {p ∈ solSet D δ X | p i = 0}.Infinite) (h₂ : {p ∈ solSet D δ X | p i ≠ 0}.Infinite) :
    ¬ IsStronglyMinimal.{u} D := fun h => by
  let := diffStructure (δ.restrictScalars ℤ)
  obtain ⟨σ, hσ⟩ := exists_formula_solSet D X adjoin_range_X
  have hY : (Set.univ : Set 𝕌).Definable diffLang {p ∈ solSet D δ X | p i = 0} := by
    rw [Set.definable_iff_exists_formula_sum]
    refine ⟨σ.relabel (Sum.map (fun c => ⟨algebraMap k 𝕌 c, trivial⟩) id) ⊓
      (Term.var (Sum.inr i)).equal (Term.var (Sum.inl ⟨0, trivial⟩)), Set.ext fun p => ?_⟩
    refine (and_congr (hσ 𝕌 δ p).symm Iff.rfl).trans (Iff.trans ?_ Formula.realize_inf.symm)
    rw [Formula.realize_relabel, Sum.elim_comp_map, Formula.realize_equal]
    rfl
  rcases (h 𝕌 δ hδ n X adjoin_range_X).2 _ (Set.sep_subset _ _) hY with h3 | h3
  · exact h₁ h3
  · exact h₂ (h3.subset fun p hp => ⟨hp.1, fun h4 => hp.2 h4.2⟩)

/-- **Not every vector field is strongly minimal.** The solutions of the vector field `0` on the
affine plane are the points with constant coordinates. The solutions on the line `x = 0` form an
infinite definable subset with an infinite complement. -/
theorem not_isStronglyMinimal_zero (k : Type v) [Field k] [CharZero k] :
    ¬ IsStronglyMinimal.{max v u}
      (0 : Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k)) := by
  obtain ⟨𝕌, _, _, δ, hδ⟩ := DCF.exists_isDifferentiallyClosed_constants.{v, u} k
  have hS (b c : k) : ![algebraMap k 𝕌 b, algebraMap k 𝕌 c] ∈
      solSet (0 : Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k)) δ X :=
    mem_solSet_X.2 <| Fin.forall_fin_two.2 ⟨(δ.map_algebraMap b).trans (map_zero _).symm,
      (δ.map_algebraMap c).trans (map_zero _).symm⟩
  have hinj (b : k) : Function.Injective fun c : k => ![algebraMap k 𝕌 b, algebraMap k 𝕌 c] :=
    fun c d h => (algebraMap k 𝕌).injective (congrFun h 1)
  exact not_isStronglyMinimal_of_infinite hδ 0
    (Set.infinite_of_injective_forall_mem (hinj 0) fun c => ⟨hS 0 c, map_zero _⟩)
    (Set.infinite_of_injective_forall_mem (hinj 1) fun c => ⟨hS 1 c, fun h =>
      one_ne_zero ((map_one (algebraMap k 𝕌)).symm.trans h)⟩)

/-- In a differentially closed field the equation `y' = μ y` has a solution `y ≠ 0`. -/
theorem exists_deriv_eq_mul {𝕌 : Type*} [Field 𝕌] {δ : Derivation ℤ 𝕌 𝕌}
    (h : IsDifferentiallyClosed δ) (μ : 𝕌) : ∃ y, y ≠ 0 ∧ δ y = μ * y := by
  have h1 : (Finsupp.single 1 1 : Fin 2 →₀ ℕ) ∈
      (X 1 - MvPolynomial.C μ * X 0 : MvPolynomial (Fin 2) 𝕌).support := by
    rw [mem_support_iff]
    simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, Finsupp.single_left_inj]
  obtain ⟨y, h2, h3⟩ := h.exists_root 1 (X 1 - MvPolynomial.C μ * X 0) (X 0)
    (lt_of_lt_of_le (by simp) (monomial_le_degreeOf (Fin.last 1) h1)) (X_ne_zero 0)
  exact ⟨y, by simpa using h3, by simpa [sub_eq_zero] using h2⟩

/-- **The choice of the vector field matters.** The vector field `x ∂/∂x + μ y ∂/∂y` on the affine
plane is not strongly minimal. The solutions on the line `y = 0` form an infinite definable subset
with an infinite complement. For `μ = √2` this vector field defines the foliation in the proof of
`P0117.exists_foliation_not_isAlgebraicallyIntegrable`, which satisfies the hypotheses of
`P0117.main`. -/
theorem not_isStronglyMinimal_linear (k : Type v) [Field k] [CharZero k] (μ : k) :
    ¬ IsStronglyMinimal.{max v u} (mkDerivation k ![X 0, MvPolynomial.C μ * X 1] :
      Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k)) := by
  obtain ⟨𝕌, _, _, δ, hδ⟩ := DCF.exists_isDifferentiallyClosed_constants.{v, u} k
  obtain ⟨x, hx, hx'⟩ := exists_deriv_eq_mul hδ 1
  obtain ⟨y, hy, hy'⟩ := exists_deriv_eq_mul hδ (algebraMap k 𝕌 μ)
  have hS (c : k) (z : 𝕌) (hz : δ z = algebraMap k 𝕌 μ * z) : ![algebraMap k 𝕌 c * x, z] ∈
      solSet (mkDerivation k ![X 0, MvPolynomial.C μ * X 1]) δ X := by
    refine mem_solSet_X.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · have h1 : δ x = x := hx'.trans (one_mul x)
      simp [h1]
    · simp [hz]
  have hinj (z : 𝕌) : Function.Injective fun c : k => ![algebraMap k 𝕌 c * x, z] :=
    fun c d h => (algebraMap k 𝕌).injective (mul_right_cancel₀ hx (congrFun h 0))
  exact not_isStronglyMinimal_of_infinite hδ 1
    (Set.infinite_of_injective_forall_mem (hinj 0) fun c => ⟨hS c 0 (by simp), rfl⟩)
    (Set.infinite_of_injective_forall_mem (hinj y) fun c => ⟨hS c y hy', hy⟩)

end P0117
