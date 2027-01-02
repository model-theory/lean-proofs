module

public import Formalized.P0160.MainEstimate.SmallVectorsInduction
public import Formalized.P0160.LocalEstimate
public import Formalized.P0160.Reflection

/-!
# The local lower bound in a system

Every finite set of coefficients of the compositum lies in the compositum of a base field of
finite transcendence degree at zero with the whole field at the other position. This permits the
constant from the induction on transcendence degree to depend on the finite set. Independence of
the values of the linear map is required over the original compositum. Reflection treats the
positions to the left of zero.
-/

@[expose] public section

open P0102 Function

universe w

namespace P0160.System

variable {e : ℝ} {S : System.{w} e} {a b p : ℚ}

private theorem exists_finite_sup {L : Type*} [Field L] {A B : Subfield L}
    {x : L} (hx : x ∈ A ⊔ B) :
    ∃ I : Finset A, ∀ T : Subfield L, (∀ i ∈ I, (i : L) ∈ T) → x ∈ T ⊔ B := by
  classical
  have h : x ∈ Subfield.closure ((A : Set L) ∪ B) := by
    rwa [Subfield.closure_union, Subfield.closure_eq, Subfield.closure_eq]
  clear hx
  induction h using Subfield.closure_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · let i : A := ⟨x, hx⟩
      exact ⟨{i}, fun T hT => (le_sup_left : T ≤ T ⊔ B) (hT i (Finset.mem_singleton_self _))⟩
    · exact ⟨∅, fun T _ => (le_sup_right : B ≤ T ⊔ B) hx⟩
  | one => exact ⟨∅, fun _ _ => one_mem _⟩
  | neg _ _ ih =>
    obtain ⟨I, hI⟩ := ih
    exact ⟨I, fun T hT => neg_mem (hI T hT)⟩
  | inv _ _ ih =>
    obtain ⟨I, hI⟩ := ih
    exact ⟨I, fun T hT => inv_mem (hI T hT)⟩
  | add _ _ _ _ h₁ h₂ =>
    obtain ⟨I, hI⟩ := h₁
    obtain ⟨J, hJ⟩ := h₂
    exact ⟨I ∪ J, fun T hT => add_mem (hI T fun _ h => hT _ (Finset.mem_union_left _ h))
      (hJ T fun _ h => hT _ (Finset.mem_union_right _ h))⟩
  | mul _ _ _ _ h₁ h₂ =>
    obtain ⟨I, hI⟩ := h₁
    obtain ⟨J, hJ⟩ := h₂
    exact ⟨I ∪ J, fun T hT => mul_mem (hI T fun _ h => hT _ (Finset.mem_union_left _ h))
      (hJ T fun _ h => hT _ (Finset.mem_union_right _ h))⟩

/-- Finitely many coefficients of the compositum can be treated with one base at zero. -/
theorem exists_isBase_sup (hS : S.IsClosed) (B : Subfield S.L)
    (X : Finset ↥(S.sector a b {0} ⊔ B)) :
    ∃ T, IsBase S a b T ∧ ∀ x ∈ X, (x : S.L) ∈ T ⊔ B := by
  classical
  let A := S.sector a b {0}
  choose I hI using fun x : X => exists_finite_sup (A := A) (B := B) x.val.2
  let J := Finset.univ.biUnion I
  obtain ⟨T, hT, hJ⟩ := exists_isBase (a := a) (b := b) hS
    (x := fun j : J => ((j : A) : S.L)) (fun j => (j : A).2)
  refine ⟨T, hT, fun x hx => hI ⟨x, hx⟩ T fun i hi => ?_⟩
  exact hJ ⟨i, Finset.mem_biUnion.2 ⟨⟨x, hx⟩, Finset.mem_univ _, hi⟩⟩

/-- A form convenient for transporting the statement through reflection. -/
def LocalOn {L : Type*} [Field L] (H : GVFHeight e L) (A B U : Subfield L) : Prop :=
  ∀ h : A ⊔ B ≤ U, HasLocalEstimate (Subfield.inclusion h) (H.comap U.subtype)

variable [Countable S.L]

/-- The local lower bound for a position to the right of zero. -/
theorem hasLocalEstimate_pos (hS : S.IsClosed) (hsb : S.HasSmallBases)
    (hpos : ∃ c ∈ S.supp ∅, 0 < S.H.ht c) (h0 : a < 0 ∧ 0 < b) (hp : 0 < p ∧ p < b) :
    LocalOn S.H (S.sector a b {0}) (S.sector a b {p}) (S.sector a b {0, p}) := by
  intro h X
  obtain ⟨T, hT, hX⟩ := exists_isBase_sup hS (S.sector a b {p}) X
  obtain ⟨R⟩ := hasRepr S.H
  obtain ⟨C, -, hC⟩ := hT.smallVectors R hS hsb hpos h0
  let U := S.sector a b {0, p}
  let D := S.sector a b {0} ⊔ S.sector a b {p}
  have hXT : Subfield.closure (X : Set D) ≤ (T ⊔ S.sector a b {p}).comap D.subtype :=
    Subfield.closure_le.2 fun x hx => hX x hx
  refine ⟨C + S.H.rho, fun n m Y u hY hY' hu => ?_⟩
  rw [comap_plucker_eq, comap_rowDet_eq]
  have hdet := minors_map_ne_zero D.subtype (linearIndependent_col_iff.1 hY')
  have hi : Indep D (U.subtype ∘ u) := by
    intro c hc hsum i
    let d : Fin (n + 1) → D := fun i => ⟨c i, hc i⟩
    have hd : ∑ i, Subfield.inclusion h (d i) * u i = 0 := by
      apply U.subtype.injective
      rw [map_sum, map_zero]
      simp only [map_mul]
      exact hsum
    exact congrArg Subtype.val (congrFun (hu d hd) i)
  exact hC.lower_bound h0 hT.le (P := {p}) (by simpa using hp)
    (Y := Y.map D.subtype) (fun i k => hXT (hY i k)) (Function.ne_iff.1 hdet)
    (fun i => (u i).2) hi

/-- **The main estimate for finite sets of coefficients.** Either side of zero is allowed. -/
theorem hasLocalEstimate (hS : S.IsClosed) (hsb : S.HasSmallBases)
    (hpos : ∃ c ∈ S.supp ∅, 0 < S.H.ht c) (h0 : a < 0 ∧ 0 < b)
    (hp : (a < p ∧ p < b) ∧ p ≠ 0)
    (h : S.sector a b {0} ⊔ S.sector a b {p} ≤ S.sector a b {0, p}) :
    HasLocalEstimate (Subfield.inclusion h) (S.H.comap (S.sector a b {0, p}).subtype) := by
  rcases hp.2.lt_or_gt with hneg | hpos'
  · have h1 := hasLocalEstimate_pos hS.reflect hsb.reflect (exists_pos_reflect hpos)
      (a := -b) (b := -a) (p := -p) ⟨neg_neg_of_pos h0.2, neg_pos.2 h0.1⟩
      ⟨neg_pos.2 hneg, neg_lt_neg hp.1.1⟩
    simp only [reflect_sector, Finset.image_insert, Finset.image_singleton, neg_zero, neg_neg] at h1
    exact h1 h
  · exact hasLocalEstimate_pos hS hsb hpos h0 ⟨hpos', hp.1.2⟩ h

end P0160.System
