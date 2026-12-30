/-
Copyright (c) 2026 clareLab. Released under the MIT licence as described in the file LICENSE of
the folder Formalized/Vendor/ClareLabMath.

Copied from math (https://github.com/clareLab/math), commit 5b9b74b10407,
file batches/B0177/B0177/Realization/Regular.lean.
Changed: the names of the imports; only the definition `RankedAlgebra` and the lemma
`inducedBy_comp` are kept.
-/
module

public import Formalized.Vendor.ClareLabMath.B0177.Realization.OneInverse
public import Formalized.Vendor.ClareLabMath.B0177.Realization.Ultraproduct
public import Formalized.Vendor.ClareLabMath.B0177.Rank.NullQuotient
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public noncomputable section

namespace B0177

open Matrix Filter

universe u

structure RankedAlgebra (K : Type u) [Field K] where
  carrier : Type u
  [ring : Ring carrier]
  [algebra : Algebra K carrier]
  rank : SylvesterRank carrier

attribute [instance] RankedAlgebra.ring RankedAlgebra.algebra

namespace RankedAlgebra

variable {K : Type u} [Field K]

theorem inducedBy_comp {R S T : Type u} [Ring R] [Ring S] [Ring T] {r : SylvesterRank R}
    {s : SylvesterRank S} {t : SylvesterRank T} {f : R →+* S} {g : S →+* T}
    (hf : r.InducedBy f s) (hg : s.InducedBy g t) : r.InducedBy (g.comp f) t := by
  intro m n X
  rw [← hf X, ← hg (X.map f), Matrix.map_map]
  rfl

end RankedAlgebra

end B0177
