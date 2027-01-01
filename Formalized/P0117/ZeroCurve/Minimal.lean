module

public import Formalized.P0117.Defs
public import Formalized.P0117.ZeroCurve.Statement
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Formalized.Common.DCF.Theory
import Formalized.P0117.ZeroCurve.GenericType
import Formalized.P0117.ZeroCurve.NormalForm
import Formalized.P0117.ZeroCurve.Step
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import PaperLib.RingTheory.HahnSeries.Closure

/-!
# P0117: vector fields that vanish along a curve have minimal generic types

Let `F` be a field of transcendence degree two over the algebraically closed field `k` of
characteristic zero, the field of rational functions on a surface. Let `D` be a derivation of `F`
over `k`, a rational vector field, whose only constants are the elements of `k`. Let `R` be a
discrete valuation ring with the field of fractions `F`, for example the local ring of the surface
at the generic point of a curve. Suppose that `D` vanishes along this curve, that is, `D` maps `R`
into the maximal ideal. Let `t` be a generator of the maximal ideal. The residue class `l` of
`D t / t` is called the transversal eigenvalue of `D` along the curve.

* `P0117.le_or_generic_of_residue_notMem`: if `l` is not in `k`, then every solution of `D` is
  algebraic or generic over every algebraically closed differential field.
* `P0117.hasMinimalGenericType_of_residue_notMem`: if `l` is not in `k`, then the generic type of
  `D` is minimal.

The second theorem is Theorem 1.3 of the paper on P0117 in the language of fields. The file
`Formalized.P0117.ZeroCurve.Scheme` states it for surfaces.

## The proof

The paper derives the theorem from a theorem of R. Jaoui and R. Moosa on types without proper
almost-fibrations (*Abelian reduction in differential-algebraic and bimeromorphic geometry*, Ann.
Inst. Fourier 75 (2025), 1811–1853, Theorem 6.8). The proof here is direct and does not use this
theorem.

1. *Linearization* (`Formalized.P0117.ZeroCurve.Linearize` and
   `Formalized.P0117.ZeroCurve.NormalForm`). The field `F` embeds in a field of iterated series in
   two variables `t` and `s` such that `D` becomes `s⁻¹ t ∂/∂t`. Here `s⁻¹` is the transversal
   eigenvalue. This is possible because the eigenvalue is not constant.
2. *The valuation step* (`Formalized.P0117.ZeroCurve.Series`,
   `Formalized.P0117.ZeroCurve.Valuation` and `Formalized.P0117.ZeroCurve.Step`). Let the solution
   `a` be generic over the differential field `B`. Then the algebraic closure of `B(a)` embeds in
   the field of iterated series over `B`. Let `K` be a differential subfield of this closure whose
   constants are in `B`. A comparison of orders and residues shows that `a` is generic over `K`, or
   `a` is algebraic over `K B`.
3. *The induction* (`Formalized.P0117.ZeroCurve.LinearDisjoint`,
   `Formalized.P0117.ZeroCurve.Copies`, `Formalized.P0117.ZeroCurve.Induction`). The valuation step
   is about fields `K` that are algebraic over `B(a)`. An induction on the coefficients of a linear
   relation between the values of `a` reduces the general case to this one. It uses two independent
   copies of the solution.
4. *The generic type* (`Formalized.P0117.ZeroCurve.Acl`, `Formalized.P0117.ZeroCurve.GenericType`).
   If a solution is generic over a differential field, then its type over this field does not fork
   over `k`. So the types that fork are algebraic.
-/

@[expose] public section

open IsLocalRing

namespace P0117

universe u

/-- **Solutions are algebraic or generic.** Let `F` have transcendence degree two over `k`, and let
`D` be a derivation of `F` whose constants are in `k`. Let `R` be a discrete valuation ring with the
field of fractions `F`, such that `D` maps `R` into the maximal ideal. Let `t` be a generator of
this ideal, and let `D t = t u`. Suppose that the residue class of `u` is not in `k`. Let `K` be an
algebraically closed subfield of a differential field that is closed under the derivation. Then a
solution `a` of `D` in the differential field has all its values in `K`, or it is generic over `K`.
-/
theorem le_or_generic_of_residue_notMem {k F R : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    [Field F] [Algebra k F] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra k R]
    [Algebra R F] [IsScalarTower k R F] [IsFractionRing R F] {D : Derivation k F F}
    (hF : Algebra.trdeg k F = 2) (hconst : ∀ f, D f = 0 → f ∈ (algebraMap k F).range)
    (hD : ∀ r : R, ∃ s ∈ maximalIdeal R, D (algebraMap R F r) = algebraMap R F s) {t u : R}
    (ht : Irreducible t) (hu : D (algebraMap R F t) = algebraMap R F (t * u))
    (hl : IsLocalRing.residue R u ∉ Set.range (algebraMap k (ResidueField R))) {Ω : Type u}
    [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] {δ : Derivation k Ω Ω} {a : F →ₐ[k] Ω}
    (ha : IsSolution D δ a) {K : IntermediateField k Ω} [IsAlgClosed K] (hK : Stable δ K) :
    a.fieldRange ≤ K ∨ Generic a K := by
  obtain ⟨X⟩ := nonempty_zeroExpansion (Γ := ℚ) hF hD ht hu hl (w := AddMonoidHom.id ℚ)
    (e₁ := 1) (e := -1) one_pos rfl (by norm_num)
  exact le_or_generic_of_valuationStep
    (X.valuationStep (by norm_num) (fun γ h => h) hF) hF hconst ha hK

/-- **Vector fields that vanish along a curve have minimal generic types.** Let `F` have
transcendence degree two over `k`, and let `D` be a derivation of `F` whose constants are in `k`.
Let `R` be a discrete valuation ring with the field of fractions `F`, such that `D` maps `R` into
the maximal ideal. Let `t` be a generator of this ideal, and let `D t = t u`. If the residue class
of `u` is not in `k`, then the generic type of `D` is minimal. -/
theorem hasMinimalGenericType_of_residue_notMem {k : Type*} {F : Type u} {R : Type*} [Field k]
    [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F] [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra k R] [Algebra R F] [IsScalarTower k R F]
    [IsFractionRing R F] {D : Derivation k F F} (hF : Algebra.trdeg k F = 2)
    (hconst : ∀ f, D f = 0 → f ∈ (algebraMap k F).range)
    (hD : ∀ r : R, ∃ s ∈ maximalIdeal R, D (algebraMap R F r) = algebraMap R F s) {t u : R}
    (ht : Irreducible t) (hu : D (algebraMap R F t) = algebraMap R F (t * u))
    (hl : IsLocalRing.residue R u ∉ Set.range (algebraMap k (ResidueField R))) :
    HasMinimalGenericType.{u} D := by
  refine hasMinimalGenericType_of_le_or_generic D ?_ fun Ω _ _ δ hδ a K _ ha hK =>
    have _ : IsAlgClosed Ω := hδ.isAlgClosed
    le_or_generic_of_residue_notMem hF hconst hD ht hu hl ha hK
  by_contra! h
  have h1 : Algebra.trdeg k F = 0 := by
    have _ : Algebra.IsAlgebraic k F := ⟨fun f => by
      obtain ⟨c, rfl⟩ := h f
      exact isAlgebraic_algebraMap c⟩
    exact trdeg_eq_zero
  exact two_ne_zero (hF.symm.trans h1)

end P0117
