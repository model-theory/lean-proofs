module

public import Formalized.P0117.ZeroCurve.Statement
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Topology.KrullDimension
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import Formalized.P0117.ZeroCurve.Minimal
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Scheme.FunctionField

/-!
# P0117: rational vector fields that vanish along a curve of a surface

Let `X` be an integral scheme of dimension two that is locally of finite type over the algebraically
closed field `k` of characteristic zero, for example a smooth irreducible surface. A curve on `X` is
given by its generic point `γ`. The local ring of `X` at `γ` is `X.presheaf.stalk γ`, and the field
of rational functions on the curve is the residue field `X.residueField γ`. A rational vector field
on `X` is a derivation `D` of the field `X.functionField` over `k`.

* `P0117.VanishesAlong D γ`: the vector field `D` vanishes along the curve, that is, it maps the
  local ring into its maximal ideal.
* `P0117.IsTransversalEigenvalue D γ l`: the function `l` on the curve is the transversal eigenvalue
  of `D`. This means that `l` is the residue class of `D(t) / t`, where `t` is a generator of the
  maximal ideal. It does not depend on `t` (`P0117.IsTransversalEigenvalue.unique`). If `X` is
  smooth, then there is such a generator for every curve, and the eigenvalue exists
  (`P0117.VanishesAlong.exists_isTransversalEigenvalue`).
* `P0117.hasMinimalGenericType_of_vanishesAlong`: **Theorem 1.3** of the paper on P0117. If `D` has
  no nonconstant rational first integrals and vanishes along a curve, and if its transversal
  eigenvalue along this curve is not constant, then the generic type of `D` is minimal.

The paper states the theorem for smooth surfaces. Here the surface is arbitrary, but there has to be
a generator `t` of the maximal ideal. So the surface has to be smooth only at the generic point of
the curve.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace P0117

section Definitions

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]

/-- The rational vector field `D` **vanishes along** the curve with the generic point `γ`: it maps
the local ring at `γ` into the maximal ideal. -/
def VanishesAlong (D : Derivation k X.functionField X.functionField) (γ : X) : Prop :=
  ∀ f : X.presheaf.stalk γ, ∃ g ∈ maximalIdeal (X.presheaf.stalk γ),
    D (algebraMap _ X.functionField f) = algebraMap _ X.functionField g

/-- The rational function `l` on the curve with the generic point `γ` is the **transversal
eigenvalue** of the rational vector field `D` along this curve: if `t` is a generator of the maximal
ideal of the local ring at `γ`, then `l` is the residue class of `D(t) / t`. -/
def IsTransversalEigenvalue (D : Derivation k X.functionField X.functionField) (γ : X)
    (l : X.residueField γ) : Prop :=
  ∃ t u : X.presheaf.stalk γ, t ≠ 0 ∧ maximalIdeal (X.presheaf.stalk γ) = Ideal.span {t} ∧
    D (algebraMap _ X.functionField t) = algebraMap _ X.functionField (t * u) ∧
      l = X.residue γ u

end Definitions

theorem trdeg_functionField_eq_two {k : Type u} [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    (hdim : topologicalKrullDim X = 2) : Algebra.trdeg k X.functionField = 2 := by
  rw [TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_toNat_trdeg_functionField k] at hdim
  have h : (Algebra.trdeg k X.functionField).toNat = 2 := by exact_mod_cast hdim
  exact (Cardinal.toNat_eq_ofNat (n := 2)).1 h

theorem isDiscreteValuationRing_stalk {k : Type u} [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of k))] {γ : X}
    {t : X.presheaf.stalk γ} (ht : t ≠ 0)
    (hγ : maximalIdeal (X.presheaf.stalk γ) = Ideal.span {t}) :
    IsDiscreteValuationRing (X.presheaf.stalk γ) := by
  have _ : IsNoetherianRing (X.presheaf.stalk γ) :=
    Algebra.EssFiniteType.isNoetherianRing k (X.presheaf.stalk γ)
  have h1 : ¬ IsField (X.presheaf.stalk γ) := fun h => ht <| by
    have h2 := isField_iff_maximalIdeal_eq.1 h
    rw [hγ] at h2
    exact Ideal.span_singleton_eq_bot.1 h2
  have h2 : (maximalIdeal (X.presheaf.stalk γ)).IsPrincipal := ⟨t, hγ⟩
  exact ((IsDiscreteValuationRing.TFAE (X.presheaf.stalk γ) h1).out 1 5 rfl rfl).2 h2

section Eigenvalue

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]
  {D : Derivation k X.functionField X.functionField} {γ : X}

/-- The transversal eigenvalue does not depend on the choice of the generator `t`. -/
theorem IsTransversalEigenvalue.unique (hD : VanishesAlong D γ) {l l' : X.residueField γ}
    (hl : IsTransversalEigenvalue D γ l) (hl' : IsTransversalEigenvalue D γ l') : l = l' := by
  obtain ⟨t, u, ht, hm, hu, rfl⟩ := hl
  obtain ⟨t', u', ht', hm', hu', rfl⟩ := hl'
  obtain ⟨w, rfl⟩ : Associated t t' := Ideal.span_singleton_eq_span_singleton.1 (hm.symm.trans hm')
  obtain ⟨d, hd, hwd⟩ := hD (w : X.presheaf.stalk γ)
  have hinj := IsFractionRing.injective (X.presheaf.stalk γ) X.functionField
  have h1 : (w : X.presheaf.stalk γ) * u' = d + w * u := by
    refine mul_left_cancel₀ ht (hinj ?_)
    rw [← mul_assoc, ← hu', map_mul, D.leibniz, hu, hwd, smul_eq_mul, smul_eq_mul, ← map_mul,
      ← map_mul, ← map_add]
    congr 1
    ring
  have h2 := congrArg (X.residue γ) h1
  rw [map_mul, map_add, map_mul, show X.residue γ d = 0 from (residue_eq_zero_iff d).2 hd,
    zero_add] at h2
  exact (mul_left_cancel₀ ((w.isUnit.map (X.residue γ).hom).ne_zero) h2).symm

/-- On a smooth surface, a rational vector field that vanishes along a curve has a transversal
eigenvalue along this curve. -/
theorem VanishesAlong.exists_isTransversalEigenvalue [Smooth (X ↘ Spec (.of k))]
    (hγ : Order.coheight γ = 1) (hD : VanishesAlong D γ) : ∃ l, IsTransversalEigenvalue D γ l := by
  have h1 : IsDiscreteValuationRing (X.presheaf.stalk γ) :=
    TauCeti.AlgebraicGeometry.isDiscreteValuationRing_stalk_of_smooth k ⟨γ, hγ⟩
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible (X.presheaf.stalk γ)
  obtain ⟨s, hs, hts⟩ := hD t
  rw [ht.maximalIdeal_eq, Ideal.mem_span_singleton] at hs
  obtain ⟨u, rfl⟩ := hs
  exact ⟨X.residue γ u, t, u, ht.ne_zero, ht.maximalIdeal_eq, hts, rfl⟩

end Eigenvalue

/-- **Vector fields that vanish along a curve have minimal generic types** (Theorem 1.3 of the paper
on P0117). Let `X` be a surface over the algebraically closed field `k` of characteristic zero, and
let `D` be a rational vector field on `X` that has no nonconstant rational first integrals. Suppose
that `D` vanishes along the curve with the generic point `γ`, and that its transversal eigenvalue
`l` along this curve is not constant. Then the generic type of `D` is minimal. -/
theorem hasMinimalGenericType_of_vanishesAlong {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] [IsIntegral X]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] (hX : topologicalKrullDim X = 2)
    (D : Derivation k X.functionField X.functionField)
    (hD : ∀ f, D f = 0 → f ∈ Set.range (algebraMap k X.functionField)) (γ : X)
    (hγ : VanishesAlong D γ) {l : X.residueField γ} (hl : IsTransversalEigenvalue D γ l)
    (hlk : l ∉ Set.range (algebraMap k (X.residueField γ))) : HasMinimalGenericType.{u} D := by
  obtain ⟨t, u, ht, hm, hu, rfl⟩ := hl
  have := isDiscreteValuationRing_stalk (k := k) ht hm
  exact hasMinimalGenericType_of_residue_notMem (trdeg_functionField_eq_two hX) hD hγ
    (IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal t ht hm) hu hlk

end P0117
