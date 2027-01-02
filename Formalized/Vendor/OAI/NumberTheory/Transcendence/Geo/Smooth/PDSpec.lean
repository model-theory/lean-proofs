/-
Authors: OpenAI
Licensed under the Apache License, Version 2.0. See Formalized/Vendor/OAI/LICENSE.

Copied from math (https://github.com/openai/math), commit d8a83e95f278,
file lean/OAI/NumberTheory/Transcendence/Geo/Smooth/PDSpec.lean.
Changed: added this attribution.
See Formalized/Vendor/OAI/NOTICE for details of the port.
-/
module

public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension

/-! # Assembly statement: finite projective dimension over smooth algebras -/

@[expose] public section

universe u

namespace OAI.NumberTheory.Transcendence

/-- Finite modules over smooth algebras over fields have finite projective dimension. -/
def SmoothPD : Prop :=
  ∀ (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R] [Algebra.Smooth k R]
    (M : ModuleCat.{u} R) [Module.Finite R M],
    ∃ n : ℕ, CategoryTheory.HasProjectiveDimensionLE M n

end OAI.NumberTheory.Transcendence
