/-
Authors: OpenAI
Licensed under the Apache License, Version 2.0. See Formalized/Vendor/OAI/LICENSE.

Copied from math (https://github.com/openai/math), commit d8a83e95f278,
file lean/OAI/NumberTheory/Transcendence/Geo/Scheme/FP.lean.
Changed: added this attribution, adjusted local import paths.
See Formalized/Vendor/OAI/NOTICE for details of the port.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Formalized.Vendor.OAI.NumberTheory.Transcendence.Deep.Primitive.ValPair

/-! # Morphisms of finite presentation

Terminology as in Stacks: locally of finite presentation + quasi-compact + quasi-separated.
-/

@[expose] public section
noncomputable section
open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

variable {X Y Z : Scheme.{u}}

/-- Finite presentation (including quasi-separatedness). -/
@[mk_iff]
class IsFP (f : X ⟶ Y) : Prop extends
    QuasiCompact f, QuasiSeparated f, LocallyOfFinitePresentation f

attribute [instance 100] IsFP.toQuasiCompact IsFP.toQuasiSeparated IsFP.toLocallyOfFinitePresentation

namespace IsFP

lemma eq_inf : @IsFP =
    (@QuasiCompact ⊓ (@QuasiSeparated ⊓ @LocallyOfFinitePresentation)
     : MorphismProperty Scheme) := by
  ext X Y f
  exact isFP_iff f

set_option backward.isDefEq.respectTransparency.types false in
instance : MorphismProperty.IsStableUnderBaseChange @IsFP := by
  rw [eq_inf]
  infer_instance

set_option backward.isDefEq.respectTransparency.types false in
instance : IsZariskiLocalAtTarget @IsFP := by
  rw [eq_inf]
  infer_instance

instance : IsFP (𝟙 X) where

instance (f : X ⟶ Y) (g : Y ⟶ Z) [IsFP f] [IsFP g] : IsFP (f ≫ g) where

instance : MorphismProperty.IsMultiplicative @IsFP where
  id_mem _ := inferInstance
  comp_mem _ _ _ _ := inferInstance

instance (f : X ⟶ Z) (g : Y ⟶ Z) [IsFP g] : IsFP (pullback.fst f g) where

instance (f : X ⟶ Z) (g : Y ⟶ Z) [IsFP f] : IsFP (pullback.snd f g) where

lemma lfp_of_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    [LocallyOfFinitePresentation (f ≫ g)] [LocallyOfFiniteType g] :
    LocallyOfFinitePresentation f :=
  LocallyOfFinitePresentation.of_comp f g

lemma of_comp (f : X ⟶ Y) (g : Y ⟶ Z) [IsFP (f ≫ g)]
    [QuasiSeparated g] [LocallyOfFiniteType g] :
    IsFP f where
  toQuasiCompact := QuasiCompact.of_comp f g
  toQuasiSeparated := QuasiSeparated.of_comp f g
  toLocallyOfFinitePresentation := lfp_of_comp f g

instance : MorphismProperty.HasOfPostcompProperty @IsFP @IsFP where
  of_postcomp f g _ _ := of_comp f g

end IsFP

end AlgebraicGeometry
