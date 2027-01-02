/-
Authors: OpenAI
Licensed under the Apache License, Version 2.0. See Formalized/Vendor/OAI/LICENSE.

Copied from math (https://github.com/openai/math), commit d8a83e95f278,
file lean/OAI/NumberTheory/Transcendence/TopSite/FunctorComparison.lean.
Changed: added this attribution, adjusted local import paths.
See Formalized/Vendor/OAI/NOTICE for details of the port.
-/
module

public import Formalized.Vendor.OAI.NumberTheory.Transcendence.ToposInterop.ChartMaps
public import Formalized.Vendor.OAI.NumberTheory.Transcendence.TopSite.Coverage
public import Mathlib.Topology.Sheaves.Functors

/-! Identification with pull and push of TopCat sheaves.
For pullback at higher coefficient universes than the TopCat API,
apply the general `pullbackIso` / `pullbackAbIso` for site functors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.TopSite

open CategoryTheory TopologicalSpace
open scoped ToposInterop

universe v

variable {X Y : TopCat.{0}} (f : X ⟶ Y)

def model : (map f.hom).Models (Opens.map f) where
  sec _ := ⟨fun _ x => x, fun _ _ _ => trivial⟩
  bijective _ _ := Function.bijective_id
  natural _ _ _ := rfl

def pushIso :
    (map f.hom).pushFunctor ⋙ (equivTopCat Y).functor ≅
    (equivTopCat X).functor ⋙ TopCat.Sheaf.pushforward (Type v) f :=
  (model f).pushIso (topology_eq X) (topology_eq Y)

def pullbackIso :
    (equivTopCat Y).functor ⋙ TopCat.Sheaf.pullback (Type 0) f ≅
    (map f.hom).pullFunctor ⋙ (equivTopCat X).functor :=
  (model f).pullbackIso (topology_eq X) (topology_eq Y)

def pushAbIso :
    (map f.hom).pushAbFunctor ⋙ (abEquivTopCat Y).functor ≅
    (abEquivTopCat X).functor ⋙ TopCat.Sheaf.pushforward AddCommGrpCat.{v} f :=
  (model f).pushAbIso (topology_eq X) (topology_eq Y)

def pullbackAbIso :
    (abEquivTopCat Y).functor ⋙ TopCat.Sheaf.pullback AddCommGrpCat.{0} f ≅
    (map f.hom).pullAbFunctor ⋙ (abEquivTopCat X).functor :=
  (model f).pullbackAbIso (topology_eq X) (topology_eq Y)

end OAI.NumberTheory.Transcendence.TopSite
