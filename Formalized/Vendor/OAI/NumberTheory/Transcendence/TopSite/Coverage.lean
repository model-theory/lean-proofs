/-
Authors: OpenAI
Licensed under the Apache License, Version 2.0. See Formalized/Vendor/OAI/LICENSE.

Copied from math (https://github.com/openai/math), commit d8a83e95f278,
file lean/OAI/NumberTheory/Transcendence/TopSite/Coverage.lean.
Changed: added this attribution, adjusted local import paths.
See Formalized/Vendor/OAI/NOTICE for details of the port.
-/
module

public import Formalized.Vendor.OAI.NumberTheory.Transcendence.ToposInterop.AbelianSheaves
public import Formalized.Vendor.OAI.NumberTheory.Transcendence.Geo.TopSite.Basic
public import Mathlib.Topology.Sheaves.Sheaf

/-! TopSite has the ordinary coverage. Comparison with ordinary sheaves. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.TopSite
open CategoryTheory
open scoped ToposInterop

universe v

theorem topology_eq (X : Type) [TopologicalSpace X] :
    (TopSite X).topology = Opens.grothendieckTopology X := by
  ext U R
  rw [(TopSite X).mem_topology_iff, Opens.mem_grothendieckTopology]
  constructor
  · intro h x hx
    obtain ⟨V,y,f,_,hf⟩ := h x ⟨hx⟩
    exact ⟨V,f,hf,y.down⟩
  · intro h x hx
    obtain ⟨V,f,hf,hx'⟩ := h x hx.down
    exact ⟨V,⟨hx'⟩,f,rfl,hf⟩

variable (X : TopCat.{0})

def equivTopCat :
    Sh.{0,v} (TopSite X) ≌ TopCat.Sheaf (Type v) X :=
  Site.shEquivSheaf.{0,v} (TopSite X) (topology_eq X)

def abEquivTopCat :
    AbSh.{0,v} (TopSite X) ≌ TopCat.Sheaf AddCommGrpCat.{v} X :=
  Site.abEquivSheaf.{0,v} (TopSite X) (topology_eq X)

end OAI.NumberTheory.Transcendence.TopSite
