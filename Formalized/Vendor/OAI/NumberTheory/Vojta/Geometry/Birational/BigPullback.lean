/-
Authors: OpenAI
Licensed under the Apache License, Version 2.0. See Formalized/Vendor/OAI/LICENSE.

Copied from math (https://github.com/openai/math), commit d8a83e95f278,
file lean/OAI/NumberTheory/Vojta/Geometry/Birational/BigPullback.lean.
Changed: added this attribution, adjusted local import paths.
See Formalized/Vendor/OAI/NOTICE for details of the port.
-/
module

public import Formalized.Vendor.OAI.NumberTheory.Vojta.Geometry.Birational.IsomorphismLocus
public import Formalized.Vendor.OAI.NumberTheory.Vojta.Geometry.LineBundle.Big

/-!
# Big pullback along a birational morphism
-/

public section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Geometry

lemma Birat.genericPoint_mem_isoLocus {X Y : Scheme} {f : Y ⟶ X}
    [IrreducibleSpace X] [AlgebraicGeometry.IsReduced Y] [IsSeparated f]
    (hf : Birat f) : genericPoint X ∈ isoLocus f := by
  obtain ⟨x, hx⟩ := hf.dense_isoLocus.nonempty
  exact (genericPoint_specializes x).mem_open (isoLocus f).isOpen hx

lemma Big.pull_birat {X Y : Scheme.{0}} {f : Y ⟶ X} {L : X.Line}
    [IrreducibleSpace X] [AlgebraicGeometry.IsReduced Y] [IsSeparated f]
    [CompactSpace X] [QuasiSeparatedSpace X]
    (h : Big L) (hf : Birat f) : Big (f.lineMap L) :=
  have := hf.isDominant
  h.pull_isAffineHom f hf.genericPoint_mem_isoLocus

end OAI.NumberTheory.Vojta.Geometry
