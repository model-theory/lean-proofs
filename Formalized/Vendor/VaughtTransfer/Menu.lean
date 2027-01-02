/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor

Copied from VaughtTransfer (https://github.com/MatthewHT/Vaughts-conjecture), commit 7caf260b,
file lean/Transfer/Menu.lean.
Changed for Lean 4.37.0: module, imports, visibility, options and diagnostics.
-/
module

public import Formalized.Vendor.VaughtTransfer.Language

@[expose] public section

set_option maxHeartbeats 2000000

namespace Transfer.Concrete

structure Menu where
  list : ℕ → Finset (ℕ × ℕ)
  N : ℕ → ℕ
  F : ℕ → ℕ → ℕ
  span : ∀ {k : ℕ}, ℕ → Finset (Fin k) → Finset (Fin k)
  part : ∀ {k m : ℕ}, ℕ → ℕ → (Fin m → Fin k) → Prop

end Transfer.Concrete
