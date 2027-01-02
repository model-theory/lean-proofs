/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor

Copied from VaughtTransfer (https://github.com/MatthewHT/Vaughts-conjecture), commit 7caf260b,
file lean/Transfer/PathLift.lean.
Changed for Lean 4.37.0: module, imports, visibility, options and diagnostics.
-/
module

public import Formalized.Vendor.VaughtTransfer.ModelBorelActual
public import Formalized.Vendor.VaughtTransfer.PathCompare
public import Formalized.Vendor.VaughtTransfer.PathMatchLift
public import Formalized.Vendor.VaughtTransfer.NodeConcreteCanon

@[expose] public section

set_option maxHeartbeats 2000000

/-!
# Lifting an isomorphism on the decoded diagram

Use the ordered set decoded on the target as the common set of labels.
The two cofinal sequences of thresholds determine isomorphic orders.
At each finite cut the lifted pairs form a partial map. Their union
supplies the coherent map used in the row classification.
-/

namespace Transfer.Concrete.Readout
open Normal Normal.Admission DiagramTypes

universe v
variable {R : ℕ → Type v} {σ : Formula R 0} {c : Codes σ}
    (C : Coding c)

theorem lifts : Lifts C := by
  intro A B iso
  obtain ⟨e⟩ := scale A B
  obtain ⟨g⟩ := Spine.transport A.val.property B.val.property e
    (actualUses C B A iso.carries e.f) (selfUses C B id)
  exact g.match_path e (fun _ _ _ _ h => h) (fun _ _ => rfl)
    (fun _ => rfl) (fun _ => rfl)

end Transfer.Concrete.Readout
