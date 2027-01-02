/-
Authors: OpenAI
Licensed under the Apache License, Version 2.0. See Formalized/Vendor/OAI/LICENSE.

Copied from math (https://github.com/openai/math), commit d8a83e95f278,
file lean/OAI/NumberTheory/Vojta/Noetherian.lean.
Changed: added this attribution.
See Formalized/Vendor/OAI/NOTICE for details of the port.
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian

/-! Noetherian schemes of finite type -/

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta

public lemma isNoetherian_of_finiteType {X Y : Scheme} (p : X ⟶ Y)
    [IsLocallyNoetherian Y] [CompactSpace Y] [LocallyOfFiniteType p] [QuasiCompact p] :
    AlgebraicGeometry.IsNoetherian X :=
  { LocallyOfFiniteType.isLocallyNoetherian p,
    QuasiCompact.compactSpace_of_compactSpace p with }

end OAI.NumberTheory.Vojta
