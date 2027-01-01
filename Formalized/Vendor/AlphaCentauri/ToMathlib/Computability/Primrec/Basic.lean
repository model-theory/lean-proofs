/-
Copyright 2026 Formalized Formal Logic
Licensed under the Apache License, Version 2.0; see the file LICENSE in Formalized/Vendor/AlphaCentauri.

Copied from AlphaCentauri (https://github.com/FormalizedFormalLogic/AlphaCentauri), commit 69eab0b9,
file AlphaCentauri/ToMathlib/Computability/Primrec/Basic.lean.
Changed: the names of the imports.
-/
module

public import Foundation.Vorspiel.Computability.Primrec

/-!
# Primitive recursion for vector encodings

The correspondence between `Fin k → ℕ` and `List.Vector ℕ k` argument forms.
-/

@[expose] public section


variable {k : ℕ}

theorem PrimrecPred.comp_get_iff {p : (Fin k → ℕ) → Prop} :
    PrimrecPred (fun v : List.Vector ℕ k ↦ p v.get) ↔ PrimrecPred p :=
  ⟨fun h ↦ (h.comp Primrec.vector_ofFn').of_eq fun v ↦ by
      rw [funext (List.Vector.get_ofFn v)], fun h ↦ h.comp Primrec.vector_get'⟩

