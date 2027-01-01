module

public import Mathlib.RingTheory.Derivation.Basic
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra

/-!
# P0117: foliations

Let `X` be an integral scheme that is locally of finite type over the field `k`, for example a
complex projective surface. A *one-dimensional foliation* on `X` is a saturated coherent subsheaf of
rank one of the tangent sheaf of `X`. (It may have singularities. The condition of integrability is
automatic in rank one.) Such a sheaf is determined by its stalk at the generic point of `X`. This
stalk is a one-dimensional subspace of the vector space of all derivations of the function field
`k(X)` over `k`, and every one-dimensional subspace is the stalk of exactly one foliation. We take
this subspace as the definition (`P0117.Foliation`).

* `P0117.Foliation.IsAlgebraicallyIntegrable`: the foliation has a rational first integral that is
  not constant.
* `P0117.Foliation.vectorFields`: the vector fields on an open set that are tangent to the
  foliation. On an affine open set `U` these are the sections of the saturated sheaf.
* `P0117.Foliation.IsGeneratedBy`: the foliation is generated on `U` by one vector field.
-/

@[expose] public section

open AlgebraicGeometry

universe u

namespace P0117

attribute [local instance] Scheme.algebraOfOver

/-- A **one-dimensional foliation** on the integral scheme `X` over `k`, given by the rational
vector fields that are tangent to it. These form a subspace of dimension one of the vector space of
all derivations of the function field `k(X)` over `k`. -/
structure Foliation (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [IsIntegral X] where
  /-- The rational vector fields that are tangent to the foliation. -/
  rational : Submodule X.functionField (Derivation k X.functionField X.functionField)
  finrank_rational : Module.finrank X.functionField rational = 1

namespace Foliation

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]
  (ℱ : Foliation k X)

/-- The foliation is **algebraically integrable** if it has a rational first integral that is not
constant. A rational first integral is a rational function `f` with `D f = 0` for all vector fields
`D` that are tangent to the foliation. -/
def IsAlgebraicallyIntegrable : Prop :=
  ∃ f : X.functionField, (∀ D ∈ ℱ.rational, D f = 0) ∧ f ∉ (algebraMap k X.functionField).range

/-- The vector fields on the open set `U` that are **tangent to the foliation**, as a module over
the ring of functions on `U`. A vector field on `U` is tangent to the foliation if its extension to
the function field is. -/
def vectorFields (U : X.Opens) [Nonempty U] :
    Submodule Γ(X, U) (Derivation k Γ(X, U) Γ(X, U)) where
  carrier := {D | ∃ D' ∈ ℱ.rational, ∀ f : Γ(X, U),
    D' (X.germToFunctionField U f) = X.germToFunctionField U (D f)}
  zero_mem' := ⟨0, ℱ.rational.zero_mem, fun _ => (map_zero _).symm⟩
  add_mem' := by
    rintro D E ⟨D', hD, hD'⟩ ⟨E', hE, hE'⟩
    exact ⟨D' + E', ℱ.rational.add_mem hD hE, fun f =>
      (congrArg₂ (· + ·) (hD' f) (hE' f)).trans (map_add _ _ _).symm⟩
  smul_mem' := by
    rintro c D ⟨D', hD, hD'⟩
    exact ⟨X.germToFunctionField U c • D', ℱ.rational.smul_mem _ hD, fun f =>
      (congrArg (X.germToFunctionField U c * ·) (hD' f)).trans (map_mul _ _ _).symm⟩

/-- The foliation is **generated** on the open set `U` by the vector field `D`: the vector fields on
`U` that are tangent to the foliation are exactly the multiples of `D` by functions on `U`. -/
def IsGeneratedBy (U : X.Opens) [Nonempty U] (D : Derivation k Γ(X, U) Γ(X, U)) : Prop :=
  ℱ.vectorFields U = Submodule.span Γ(X, U) {D}

end Foliation

end P0117
