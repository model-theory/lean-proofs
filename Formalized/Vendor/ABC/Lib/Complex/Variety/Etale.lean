/-
Copyright 2026 Anthropic, PBC
Distributed under the Apache License, Version 2.0. See Formalized/Vendor/ABC/LICENSE.

Source: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Complex/Variety/Etale.lean
Changed for Lean and mathlib 4.37.0. Added module declarations, updated imports and
recorded the setup from the original project. See Formalized/Vendor/ABC/NOTICE.
-/
module

public import Formalized.Vendor.ABC.Lib.LinearAlgebra.Determinant.MaximalMinors
public import Formalized.Vendor.ABC.Lib.CommAlg.Etale.Coordinates
public import Formalized.Vendor.ABC.Lib.Complex.RiemannDomain.Holomorphic
public import Formalized.Vendor.ABC.Lib.Complex.Variety.Point
public import Formalized.Vendor.ABC.Lib.Complex.RiemannDomain.Sheet
public import Formalized.Vendor.ABC.Lib.Topology.ProperCovering

@[expose] public section

set_option maxSynthPendingDepth 3

/-!
# The separability idempotent on complex points

This file separates the points in a fibre of an étale map to affine space. Here `k` is a subfield of
`ℂ`, and `z` is a family of elements of a `k`-algebra `A` such that `A` is étale over the polynomial
ring `k[z]` (*étale coordinates*).

The separability idempotent of `A ⊗ A` over `k[z]` gives a function of two complex points which, on
each fibre of `z`, is the indicator function of the diagonal
(`ComplexPoint.exists_sum_mul_eq_indicator_diagonal`). `Lib.Complex.Multivalued.Galois` and
`Lib.Complex.Multivalued.Transfer` use it to interpolate on the fibres of a finite cover.
-/

open MvPolynomial

namespace ComplexPoint

variable {k A σ : Type*} [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A]
  {z : σ → A} (hz : Algebra.IsEtaleCoordinates k z)
include hz

open Classical Algebra.FormallyUnramified in
/-- There are finitely many pairs `(a, b)` in `A` such that, for complex points `x` and `y` with the
same étale coordinates, `∑ x a * y b` is `1` if `y = x` and `0` otherwise. The sum `∑ a ⊗ b` is the
separability idempotent of `A` over `k[z]`. -/
theorem exists_sum_mul_eq_indicator_diagonal : ∃ S : Finset (A × A), ∀ x y : ComplexPoint k A,
    y ∘ z = x ∘ z → ∑ q ∈ S, x q.1 * y q.2 = if y = x then 1 else 0 := by
  let R := MvPolynomial σ k
  let := (aeval z : R →ₐ[k] A).toAlgebra
  have : Algebra.Etale R A := hz
  obtain ⟨S, idempotent⟩ := (elem R A).exists_finset
  refine ⟨S, fun x y same ↦ ?_⟩
  -- The points agree on `R = k[z]`, so they are homomorphisms `x'` and `y'` over `R`.
  let := (aeval (x ∘ z) : R →ₐ[k] ℂ).toAlgebra
  let x' : A →ₐ[R] ℂ := { toRingHom := x.toRingHom, commutes' := comp_aeval_apply z x }
  let y' : A →ₐ[R] ℂ := { toRingHom := y.toRingHom, commutes' := fun P ↦ (comp_aeval_apply z y P).trans congr(aeval $same P) }
  -- The sum is the value `e` of the idempotent at this pair. It is `1` just if the points are
  -- equal.
  let e := equalizerIdempotent x' y'
  have sum_eq : ∑ q ∈ S, x' q.1 * y' q.2 = e := by simp [e, equalizerIdempotent, idempotent]
  have one_iff : e = 1 ↔ ∀ a, x a = y a := equalizerIdempotent_eq_one_iff.trans AlgHom.ext_iff
  refine sum_eq.trans ?_
  split_ifs with eq
  · simp [one_iff, eq]
  · -- The only other idempotent of `ℂ` is `0`.
    exact (isIdempotentElem_equalizerIdempotent x' y').eq_zero_or_one.resolve_right
      fun one ↦ eq (AlgHom.ext (one_iff.1 one)).symm

end ComplexPoint
