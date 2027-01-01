module

public import Formalized.P0117.ZeroCurve.Scheme
public import Mathlib.RingTheory.Smooth.Basic
import Formalized.P0117.Frame
import Formalized.P0117.Minimal
import Formalized.P0117.Scheme
import Formalized.P0117.ZeroCurve.GenericType
import TauCeti.AlgebraicGeometry.Scheme.Regular.LocalRing
import TauCeti.RingTheory.Smooth.Regular

/-!
# P0117: the construction of vector fields with a minimal generic type

Let `X` be an integral scheme of dimension two that is locally of finite type over the algebraically
closed field `k` of characteristic zero, and let `v` be a rational vector field on `X` that has no
nonconstant rational first integrals.

* `P0117.hasMinimalGenericType_smul`: **Proposition 4.1** of the paper on P0117. Let `N` be a smooth
  affine open set on which `v` is regular, and let `x` be a function on `N` such that `v(x)` has no
  zeros on `N`. Let `c` be in `k`, and let `Γ` be an irreducible component of the curve `x = c` in
  `N`. Let `h` be a function on `N` that is not constant on `Γ`. Then the vector field
  `(x - c) / (h v(x)) • v` vanishes along `Γ`, its transversal eigenvalue is the restriction of
  `1 / h` to `Γ`, and its generic type is minimal.
* `P0117.exists_smul_hasMinimalGenericType`: some multiple `f • v` with a rational function `f ≠ 0`
  has a minimal generic type. This is Theorem 7.1 of the paper for surfaces. The multiple is here
  the vector field of the special form `P0117.Frame`.

In the paper, `c` is the value of `x` at a point `q` of `N`, and `Γ` is the component that contains
`q`. In Lean the curve `Γ` is given by its generic point `γ`. That `Γ` is a component of the curve
`x = c` means that `γ` is a point of codimension one of `N` at which the value of `x` is `c`. The
value of a function at `γ`, which is its restriction to `Γ`, is given by `X.evaluation`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace P0117

section Algebra

variable {k F R : Type*} [Field k] [Field F] [Algebra k F] [CommRing R] [IsDomain R]
  [IsDiscreteValuationRing R] [Algebra R F] [IsFractionRing R F] {v : Derivation k F F}

/-- Let the derivation `v` map the discrete valuation ring `R` into itself. If `t` is in the maximal
ideal and `v t` is a unit, then `t` is a generator of the maximal ideal. -/
theorem irreducible_of_isUnit_derivation
    (hv : ∀ r : R, ∃ s : R, v (algebraMap R F r) = algebraMap R F s) {t w : R}
    (ht : t ∈ maximalIdeal R) (hw : IsUnit w) (htw : v (algebraMap R F t) = algebraMap R F w) :
    Irreducible t := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton] at ht
  obtain ⟨s, rfl⟩ := ht
  have hs : IsUnit s := by
    by_contra hs
    have hs' : s ∈ maximalIdeal R := (mem_maximalIdeal s).2 hs
    rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton] at hs'
    obtain ⟨r, rfl⟩ := hs'
    obtain ⟨a, ha⟩ := hv π
    obtain ⟨b, hb⟩ := hv (π * r)
    have h1 : w = π * (b + r * a) := by
      refine IsFractionRing.injective R F ?_
      rw [← htw, map_mul, v.leibniz, ha, hb, smul_eq_mul, smul_eq_mul, ← map_mul, ← map_mul,
        ← map_add]
      congr 1
      ring
    exact hπ.not_isUnit (isUnit_of_mul_isUnit_left (h1 ▸ hw))
  exact (associated_mul_unit_right π s hs).irreducible hπ

end Algebra

section Construction

attribute [local instance] Scheme.algebraOfOver

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]

omit [IsIntegral X] in
/-- The value of a constant function at a point is the constant. -/
theorem evaluation_algebraMap {N : X.Opens} {γ : X} (hγ : γ ∈ N) (c : k) :
    X.evaluation N γ hγ (algebraMap k Γ(X, N) c) = algebraMap k (X.residueField γ) c := by
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨γ, hγ⟩
  have _ : IsScalarTower k Γ(X, N) (X.presheaf.stalk γ) :=
    Scheme.isScalarTower_base_section_stalk k X (⟨γ, hγ⟩ : N)
  exact congrArg (X.residue γ)
    (IsScalarTower.algebraMap_apply k Γ(X, N) (X.presheaf.stalk γ) c).symm

/-- A rational vector field that is regular on an affine open set maps the local rings at the points
of this set into themselves. -/
theorem exists_eq_algebraMap_stalk {v : Derivation k X.functionField X.functionField}
    {N : X.Opens} [Nonempty N] (hN : IsAffineOpen N)
    (hv : ∀ f : Γ(X, N), ∃ g : Γ(X, N), v (X.germToFunctionField N f) = X.germToFunctionField N g)
    {γ : X} (hγ : γ ∈ N) (f : X.presheaf.stalk γ) :
    ∃ g : X.presheaf.stalk γ, v (algebraMap _ X.functionField f) =
      algebraMap _ X.functionField g := by
  have hgerm (f : Γ(X, N)) : algebraMap _ X.functionField (X.presheaf.germ N γ hγ f) =
      X.germToFunctionField N f := X.algebraMap_germ_eq_germToFunctionField hγ f
  -- the element `f` is a quotient `a / s` of functions on `N`
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨γ, hγ⟩
  have _ := hN.isLocalization_stalk ⟨γ, hγ⟩
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (hN.primeIdealOf ⟨γ, hγ⟩).asIdeal.primeCompl f
  obtain ⟨y, hy⟩ := IsLocalization.map_units (X.presheaf.stalk γ) s
  change f * X.presheaf.germ N γ hγ s = X.presheaf.germ N γ hγ a at hs
  change (y : X.presheaf.stalk γ) = X.presheaf.germ N γ hγ s at hy
  obtain ⟨b, hb⟩ := hv a
  obtain ⟨r, hr⟩ := hv s
  refine ⟨(X.presheaf.germ N γ hγ b - f * X.presheaf.germ N γ hγ r) * ↑y⁻¹, ?_⟩
  have hy0 : algebraMap _ X.functionField (y : X.presheaf.stalk γ) ≠ 0 :=
    (y.isUnit.map (algebraMap _ X.functionField)).ne_zero
  refine mul_right_cancel₀ hy0 ?_
  rw [← map_mul, mul_assoc, Units.inv_mul, mul_one, map_sub, map_mul, hgerm, hgerm, ← hb, ← hr, hy,
    hgerm, ← hgerm a, ← hs, map_mul, hgerm, v.leibniz, smul_eq_mul, smul_eq_mul]
  ring

/-- **The construction of a vector field with a minimal generic type** (Proposition 4.1 of the paper
on P0117). Let `X` be a surface over the algebraically closed field `k` of characteristic zero, and
let `v` be a rational vector field on `X` that has no nonconstant rational first integrals. Let `N`
be a smooth affine open set on which `v` is regular, and let `x` be a function on `N` such that the
function `w = v(x)` has no zeros on `N`. Let `γ` be the generic point of an irreducible component
`Γ` of the curve `x = c` in `N`, where `c` is in `k`, and let `h` be a function on `N` that is not
constant on `Γ`. Then the vector field `D = (x - c) / (h v(x)) • v` vanishes along `Γ`, its
transversal eigenvalue is the restriction of `1 / h` to `Γ`, and its generic type is minimal. -/
theorem hasMinimalGenericType_smul [IsAlgClosed k] [CharZero k]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] (hX : topologicalKrullDim X = 2)
    (v : Derivation k X.functionField X.functionField)
    (hv : ∀ f, v f = 0 → f ∈ Set.range (algebraMap k X.functionField)) (N : X.Opens) [Nonempty N]
    (hN : IsAffineOpen N) [Algebra.Smooth k Γ(X, N)]
    (hvN : ∀ f : Γ(X, N), ∃ g : Γ(X, N),
      v (X.germToFunctionField N f) = X.germToFunctionField N g) (x w : Γ(X, N)) (hw : IsUnit w)
    (hxw : v (X.germToFunctionField N x) = X.germToFunctionField N w) (c : k) (γ : X)
    (hγN : γ ∈ N) (hγ : Order.coheight γ = 1)
    (hxγ : X.evaluation N γ hγN x = algebraMap k (X.residueField γ) c) (h : Γ(X, N))
    (hh : X.evaluation N γ hγN h ∉ Set.range (algebraMap k (X.residueField γ))) :
    let D : Derivation k X.functionField X.functionField :=
      (X.germToFunctionField N (x - algebraMap k _ c) /
        (X.germToFunctionField N h * X.germToFunctionField N w)) • v
    VanishesAlong D γ ∧ IsTransversalEigenvalue D γ (X.evaluation N γ hγN h)⁻¹ ∧
      HasMinimalGenericType.{u} D := by
  intro D
  -- the local ring at `γ` is a discrete valuation ring
  have _ : IsRegularRing Γ(X, N) := TauCeti.IsRegularRing.of_smooth (R := k)
  have _ := TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_isRegularRing hN hγN
  have _ : IsDiscreteValuationRing (X.presheaf.stalk γ) :=
    TauCeti.IsRegularLocalRing.isDiscreteValuationRing_iff_ringKrullDim_eq_one.2
      (by rw [ringKrullDim_stalk_eq_coheight, hγ]; rfl)
  have hgerm (f : Γ(X, N)) : algebraMap _ X.functionField (X.presheaf.germ N γ hγN f) =
      X.germToFunctionField N f := X.algebraMap_germ_eq_germToFunctionField hγN f
  have _ := isScalarTower_functionField (k := k) N
  have hconst : v (X.germToFunctionField N (algebraMap k _ c)) = 0 := by
    rw [show X.germToFunctionField N (algebraMap k _ c) = algebraMap k X.functionField c from
      (IsScalarTower.algebraMap_apply k Γ(X, N) X.functionField c).symm, v.map_algebraMap]
  have hconst' : X.evaluation N γ hγN (algebraMap k _ c) = algebraMap k (X.residueField γ) c :=
    evaluation_algebraMap hγN c
  let t : X.presheaf.stalk γ := X.presheaf.germ N γ hγN (x - algebraMap k _ c)
  have hvt : v (algebraMap _ X.functionField t) =
      algebraMap _ X.functionField (X.presheaf.germ N γ hγN w) := by
    rw [hgerm, hgerm, map_sub, map_sub, hconst, sub_zero, hxw]
  have ht : Irreducible t := by
    refine irreducible_of_isUnit_derivation (F := X.functionField) (v := v)
      (exists_eq_algebraMap_stalk hN hvN hγN) ((residue_eq_zero_iff t).1 ?_)
      (hw.map (X.presheaf.germ N γ hγN).hom) hvt
    change X.evaluation N γ hγN (x - algebraMap k _ c) = 0
    rw [map_sub, hxγ, hconst', sub_self]
  have hh0 : X.evaluation N γ hγN h ≠ 0 := fun h0 => hh ⟨0, by rw [map_zero, h0]⟩
  obtain ⟨h', hh'⟩ : IsUnit (X.presheaf.germ N γ hγN h) := (residue_ne_zero_iff_isUnit _).1 hh0
  obtain ⟨w', hw'⟩ := hw.map (X.presheaf.germ N γ hγN).hom
  change (w' : X.presheaf.stalk γ) = X.presheaf.germ N γ hγN w at hw'
  have hD (f : X.functionField) : D f =
      algebraMap _ X.functionField (t * (↑h'⁻¹ * ↑w'⁻¹)) * v f := by
    change _ / _ * v f = _
    rw [map_mul, map_mul, map_units_inv, map_units_inv, hh', hw', hgerm, hgerm, hgerm,
      div_eq_mul_inv, mul_inv]
  have h1 : VanishesAlong D γ := by
    intro f
    obtain ⟨g, hg⟩ := exists_eq_algebraMap_stalk hN hvN hγN f
    refine ⟨t * (↑h'⁻¹ * ↑w'⁻¹ * g),
      Ideal.mul_mem_right _ _ ((mem_maximalIdeal t).2 ht.not_isUnit), ?_⟩
    rw [hD, hg, ← map_mul, mul_assoc]
  have h2 : IsTransversalEigenvalue D γ (X.evaluation N γ hγN h)⁻¹ := by
    refine ⟨t, ↑h'⁻¹, ht.ne_zero, ht.maximalIdeal_eq, ?_, ?_⟩
    · rw [hD, hvt, ← hw', ← map_mul, mul_assoc, mul_assoc, Units.inv_mul, mul_one]
    · change (X.residue γ (X.presheaf.germ N γ hγN h))⁻¹ = _
      rw [← hh']
      exact (map_units_inv (X.residue γ).hom h').symm
  refine ⟨h1, h2, hasMinimalGenericType_of_vanishesAlong X hX D (fun f hf => hv f ?_) γ h1 h2 ?_⟩
  · rw [hD] at hf
    refine (mul_eq_zero.1 hf).resolve_left fun h0 => ?_
    have h3 := IsFractionRing.injective (X.presheaf.stalk γ) X.functionField
      (h0.trans (map_zero _).symm)
    exact mul_ne_zero ht.ne_zero (mul_ne_zero h'⁻¹.ne_zero w'⁻¹.ne_zero) h3
  · rintro ⟨a, ha⟩
    exact hh ⟨a⁻¹, by rw [map_inv₀, ha, inv_inv]⟩

end Construction

/-! ### The existence of a multiple with a minimal generic type -/

/-- Let `F` be a finitely generated field of transcendence degree two over `k`, the field of
fractions of the finitely generated algebra `R`. Every derivation `v` of `F` over `k` whose only
constants are the elements of `k` has a multiple with a minimal generic type. -/
theorem exists_smul_hasMinimalGenericType_of_finiteType {k : Type*} {F : Type u} (R : Type*)
    [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F] [CommRing R] [Algebra k R]
    [Algebra R F] [IsScalarTower k R F] [IsFractionRing R F] [Algebra.FiniteType k R]
    (hF : Algebra.trdeg k F = 2) (v : Derivation k F F)
    (hv : ∀ f, v f = 0 → f ∈ (algebraMap k F).range) :
    ∃ φ : F, φ ≠ 0 ∧ HasMinimalGenericType.{u} (φ • v) := by
  have hfg : (IsScalarTower.toAlgHom k R F).range.FG := by
    rw [← Algebra.map_top]
    exact Algebra.FiniteType.out.map _
  have hfrac : IsFractionRing (IsScalarTower.toAlgHom k R F).range F := by
    refine IsFractionRing.of_field _ _ fun z => ?_
    obtain ⟨x, y, -, rfl⟩ := IsFractionRing.div_surjective (A := R) z
    exact ⟨⟨_, x, rfl⟩, ⟨_, y, rfl⟩, rfl⟩
  have hne : ∃ f : F, f ∉ (algebraMap k F).range := by
    by_contra! h
    have _ : Algebra.IsAlgebraic k F := ⟨fun f => by
      obtain ⟨c, rfl⟩ := h f
      exact isAlgebraic_algebraMap c⟩
    exact two_ne_zero (hF.symm.trans trdeg_eq_zero)
  have hv0 : v ≠ 0 := by
    rintro rfl
    obtain ⟨f, hf⟩ := hne
    exact hf (hv f rfl)
  obtain ⟨φ, hφ, fr, -⟩ := exists_frame hF _ hfg hfrac v hv0 hv
  exact ⟨φ, hφ, hasMinimalGenericType_of_le_or_generic _ hne fun Ω _ _ δ _ a K _ ha hK =>
    fr.le_or_generic ha hK⟩

/-- **Foliations and minimal generic types.** Let `v` be a rational vector field on a surface that
has no nonconstant rational first integrals. Then some multiple of `v` by a rational function has a
minimal generic type. In other words, every one-dimensional foliation on a surface that is not
algebraically integrable is defined by a rational vector field with a minimal generic type. -/
theorem exists_smul_hasMinimalGenericType {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] [IsIntegral X]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] (hX : topologicalKrullDim X = 2)
    (v : Derivation k X.functionField X.functionField)
    (hv : ∀ f, v f = 0 → f ∈ Set.range (algebraMap k X.functionField)) :
    ∃ f : X.functionField, f ≠ 0 ∧ HasMinimalGenericType.{u} (f • v) := by
  let _ (U : X.Opens) : Algebra k Γ(X, U) := Scheme.algebraOfOver X k U
  obtain ⟨x⟩ : Nonempty X := inferInstance
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have _ : Nonempty V := ⟨⟨x, hxV⟩⟩
  replace hV : IsAffineOpen V := hV
  have _ := isScalarTower_functionField (k := k) V
  have _ := functionField_isFractionRing_of_isAffineOpen X V hV
  have _ : Algebra.FiniteType k Γ(X, V) :=
    TauCeti.AlgebraicGeometry.finiteType_sections_of_locallyOfFiniteType k X ⟨V, hV⟩
  exact exists_smul_hasMinimalGenericType_of_finiteType Γ(X, V) (trdeg_functionField_eq_two hX) v hv

end P0117
