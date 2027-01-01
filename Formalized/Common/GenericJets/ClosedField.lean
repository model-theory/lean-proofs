module

public import Formalized.Common.GenericJets.Closed
public import Formalized.Common.GenericJets.Rank

/-!
# Closed sets of hyperreal numbers as fields

A closed set of hyperreal numbers is the set of elements of a subfield of `ℝ*`. It contains the
rational numbers, and it is closed under all functions `D.F j i`, also at places outside of the
intervals, where these functions are zero.
-/

@[expose] public section

open Set

noncomputable section

namespace GenericJets

variable {J : Type} {D : JetData J}

/-- A closed set as a subfield of `ℝ*`. -/
def closedField {A : Set ℝ*} (hA : D.Closed A) : Subfield ℝ* :=
  (aclField A).copy A (hA.closure_subset.antisymm ((acl ℝ*).le_closure A)).symm

@[simp] theorem coe_closedField {A : Set ℝ*} (hA : D.Closed A) : (closedField hA : Set ℝ*) = A :=
  rfl

@[simp] theorem mem_closedField {A : Set ℝ*} (hA : D.Closed A) {x : ℝ*} :
    x ∈ closedField hA ↔ x ∈ A :=
  Iff.rfl

theorem JetData.Closed.ratCast_mem {A : Set ℝ*} (hA : D.Closed A) (r : ℚ) : (r : ℝ*) ∈ A :=
  SubfieldClass.ratCast_mem (closedField hA) r

/-- A closed set is closed under the functions. -/
theorem JetData.Closed.F_mem {A : Set ℝ*} (hA : D.Closed A) (j : J) (i : ℕ) {z : ℝ*} (hz : z ∈ A) :
    D.F j i z ∈ A := by
  by_cases h : z ∈ D.I j
  · exact hA.jet_mem ⟨j, z, h⟩ hz (i + 1)
  · rw [D.F_of_notMem h]
    exact (closedField hA).zero_mem

/-- A closed set contains with a number all coordinates of the points with this number. -/
theorem JetData.Closed.crd_mem {A : Set ℝ*} (hA : D.Closed A) (j : J) {z : ℝ*} (hz : z ∈ A)
    (i : ℕ) : crd D.F j z i ∈ A := by
  cases i with
  | zero => exact hz
  | succ i => exact hA.F_mem j i hz

/-- A point outside of a closed set is in the interior of its interval. -/
theorem mem_Ioo_of_notMem {A : Set ℝ*} (hA : D.Closed A) (P : D.Pt) (hP : P.val ∉ A) :
    P.val ∈ Ioo (D.a P.idx : ℝ*) (D.b P.idx) :=
  ⟨P.mem.1.lt_of_ne fun h => hP (h ▸ hA.ratCast_mem _),
    P.mem.2.lt_of_ne fun h => hP (h ▸ hA.ratCast_mem _)⟩

end GenericJets
