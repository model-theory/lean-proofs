/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor

Copied from VaughtTransfer (https://github.com/MatthewHT/Vaughts-conjecture), commit 7caf260b,
file lean/Transfer/Source.lean.
Changed for Lean 4.37.0: module, imports, visibility, options and diagnostics.
-/
module

public import Mathlib.Topology.Perfect

@[expose] public section

set_option maxHeartbeats 2000000

/-! The input to the counting and perfect-set argument, on an arbitrary code space. -/
namespace Transfer

universe u
structure ThinSource {X : Type u} [TopologicalSpace X] (K : Set X) (r : Setoid K) : Prop where
  many : Uncountable (Quotient r)
  thin : ¬ ∃ P : Set X, P ⊆ K ∧ P.Nonempty ∧ Perfect P ∧
    ∀ x y : K, x.val ∈ P → y.val ∈ P → r.r x y → x = y

end Transfer
