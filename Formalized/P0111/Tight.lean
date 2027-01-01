module

public import Formalized.P0111.Closure
import Formalized.P0111.Gap

/-!
# P0111: a criterion for independence

Let `A` and `B` be strong sets in a good structure. If the inequality of submodularity is almost an
equality for suitable large finite parts of `A` and `B`, then `A` and `B` are independent over
`A ∩ B` (`P0111.Str.Good.ind_of_tight`). Indeed, every violation of one of the conditions in the
definition of independence would cost a fixed positive amount.
-/

@[expose] public section

namespace P0111

open Finset

namespace Str

variable {Ω : Type*} [DecidableEq Ω] {S : Str Ω} {A B : Set Ω}

/-- The finite sets `U₁ ⊆ A` and `U₂ ⊆ B` are closed and contain the given finite sets `T₁` and
`T₂`. -/
structure Parts (S : Str Ω) (A B : Set Ω) (T₁ T₂ U₁ U₂ : Finset Ω) : Prop where
  /-- The first set contains the first given set. -/
  sub₁ : T₁ ⊆ U₁
  /-- The second set contains the second given set. -/
  sub₂ : T₂ ⊆ U₂
  /-- The first set is a part of `A`. -/
  le₁ : (U₁ : Set Ω) ⊆ A
  /-- The second set is a part of `B`. -/
  le₂ : (U₂ : Set Ω) ⊆ B
  /-- The first set is closed. -/
  closed₁ : S.ClosedIn Set.univ (U₁ : Set Ω)
  /-- The second set is closed. -/
  closed₂ : S.ClosedIn Set.univ (U₂ : Set Ω)

/-- Finite subsets of the union are contained in the union of all large finite parts. -/
theorem Parts.subset_union {T U₁ U₂ : Finset Ω} (hU : S.Parts A B (cut T A) (cut T B) U₁ U₂)
    (hT : (T : Set Ω) ⊆ A ∪ B) : T ⊆ U₁ ∪ U₂ := fun _ hx =>
  mem_union.2 <| (hT (mem_coe.2 hx)).imp (fun h => hU.sub₁ (mem_cut.2 ⟨hx, h⟩))
    fun h => hU.sub₂ (mem_cut.2 ⟨hx, h⟩)

/-- The inequality of submodularity for finite parts of `A` and `B` is almost an equality, for
arbitrarily large finite parts. -/
def Tight (S : Str Ω) (A B : Set Ω) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∀ T₁ T₂ : Finset Ω, (T₁ : Set Ω) ⊆ A → (T₂ : Set Ω) ⊆ B →
    ∃ U₁ U₂ : Finset Ω, S.Parts A B T₁ T₂ U₁ U₂ ∧ ∀ Z : Finset Ω, S.ClosedIn Set.univ (Z : Set Ω) →
      U₁ ∪ U₂ ⊆ Z → S.δ U₁ + S.δ U₂ ≤ S.δ (U₁ ∩ U₂) + S.δ Z + ρ

/-- A fixed loss in the inequality of submodularity for all large finite parts is impossible. -/
theorem Tight.false_of_loss (h : S.Tight A B) {κ : ℝ} (hκ : 0 < κ) {T₁ T₂ : Finset Ω}
    (hT₁ : (T₁ : Set Ω) ⊆ A) (hT₂ : (T₂ : Set Ω) ⊆ B)
    (hloss : ∀ U₁ U₂, S.Parts A B T₁ T₂ U₁ U₂ → ∃ Z : Finset Ω,
      S.ClosedIn Set.univ (Z : Set Ω) ∧ U₁ ∪ U₂ ⊆ Z ∧
        S.δ Z + S.δ (U₁ ∩ U₂) + κ ≤ S.δ U₁ + S.δ U₂) : False := by
  obtain ⟨U₁, U₂, hU, hd⟩ := h (κ / 2) (half_pos hκ) T₁ T₂ hT₁ hT₂
  obtain ⟨Z, hZ, hsub, hle⟩ := hloss U₁ U₂ hU
  linarith [hd Z hZ hsub]

namespace Good

variable (hS : S.Good Set.univ) (h : S.Tight A B)

include hS h

/-- There are no incidences between `A \ B` and `B \ A`. -/
theorem not_inc_of_tight {x l : Ω} (hxl : S.I x l) :
    (x ∈ A → x ∉ B → l ∈ B → l ∉ A → False) ∧ (x ∈ B → x ∉ A → l ∈ A → l ∉ B → False) := by
  have hc : 0 < c (S.lev l) / 2 := half_pos (c_pos _)
  constructor <;> intro hx hx' hl hl'
  · refine h.false_of_loss hc (T₁ := {x}) (T₂ := {l}) (by simpa using hx) (by simpa using hl)
      fun U₁ U₂ hU => ?_
    obtain ⟨Z, h₁, h₂, h₃⟩ := hS.submodular hU.closed₁ hU.closed₂
    have h₄ : x ∈ U₁ \ U₂ := mem_sdiff.2 ⟨hU.sub₁ (mem_singleton_self x), fun h => hx' (hU.le₂ h)⟩
    have h₅ : l ∈ U₂ \ U₁ := mem_sdiff.2 ⟨hU.sub₂ (mem_singleton_self l), fun h => hl' (hU.le₁ h)⟩
    exact ⟨Z, h₂, h₁, by linarith [le_loss_of_inc hxl (.inl ⟨h₄, h₅⟩)]⟩
  · refine h.false_of_loss hc (T₁ := {l}) (T₂ := {x}) (by simpa using hl) (by simpa using hx)
      fun U₁ U₂ hU => ?_
    obtain ⟨Z, h₁, h₂, h₃⟩ := hS.submodular hU.closed₁ hU.closed₂
    have h₄ : l ∈ U₁ \ U₂ := mem_sdiff.2 ⟨hU.sub₁ (mem_singleton_self l), fun h => hl' (hU.le₂ h)⟩
    have h₅ : x ∈ U₂ \ U₁ := mem_sdiff.2 ⟨hU.sub₂ (mem_singleton_self x), fun h => hx' (hU.le₁ h)⟩
    exact ⟨Z, h₂, h₁, by linarith [le_loss_of_inc hxl (.inr ⟨h₅, h₄⟩)]⟩

/-- Every edge between `A \ B` and `B \ A` is fully supported by `A ∩ B`. -/
theorem fullySupported_of_tight (hA : S.StrongIn Set.univ A) (hB : S.StrongIn Set.univ B)
    {x y : Ω} (hx : x ∈ A) (hx' : x ∉ B) (hy : y ∈ B) (hy' : y ∉ A) (hxy : S.R x y) :
    S.FullySupported (A ∩ B) x y := by
  intro i hi
  by_contra! hno
  refine h.false_of_loss (half_pos (ε_pos i)) (T₁ := {x}) (T₂ := {y}) (by simpa using hx)
    (by simpa using hy) fun U₁ U₂ hU => ?_
  obtain ⟨Z, h₁, h₂, h₃⟩ := hS.submodular hU.closed₁ hU.closed₂
  refine ⟨Z, h₂, h₁, ?_⟩
  have h₄ : x ∈ U₁ \ U₂ := mem_sdiff.2 ⟨hU.sub₁ (mem_singleton_self x), fun h => hx' (hU.le₂ h)⟩
  have h₅ : y ∈ U₂ \ U₁ := mem_sdiff.2 ⟨hU.sub₂ (mem_singleton_self y), fun h => hy' (hU.le₁ h)⟩
  have hloss := le_loss_of_adj h₄ h₅ hxy
  -- all lines through both points belong to `A ∩ B`
  have hD : ∀ l ∈ U₁ ∪ U₂, S.I x l → S.I y l → l ∈ A ∩ B := by
    intro l hl hxl hyl
    rcases mem_union.1 hl with hl | hl
    · refine ⟨hU.le₁ hl, ?_⟩
      by_contra hlB
      exact (hS.not_inc_of_tight h hyl).2 hy hy' (hU.le₁ hl) hlB
    · refine ⟨?_, hU.le₂ hl⟩
      by_contra hlA
      exact (hS.not_inc_of_tight h hxl).1 hx hx' (hU.le₂ hl) hlA
  have hsupp : S.support (U₁ ∪ U₂) x y = S.support (cut (U₁ ∪ U₂) (A ∩ B)) x y := by
    unfold support
    refine (sum_subset (cut_subset _ _) fun l hl hl' => ?_).symm
    refine ite_eq_right ?_
    rintro ⟨h₁, h₂⟩
    exact hl' (mem_cut.2 ⟨hl, hD l hl h₁ h₂⟩)
  have hle : S.support (cut (U₁ ∪ U₂) (A ∩ B)) x y ≤ θ 1 - ε i / 2 := by
    refine support_le_of_missing ?_ hi fun l hl hli h₁ => hno l (mem_cut.1 hl).2 hli h₁
    exact (hA.inter hB).closed.point x (Set.mem_univ x) (fun h => hx' h.2) _
      (coe_cut_subset _ _)
  rw [hsupp] at hloss
  linarith

/-- The union of the two sets is closed. -/
theorem closedIn_union_of_tight : S.ClosedIn Set.univ (A ∪ B) := by
  -- an element outside the union that is forced by a finite part costs a fixed amount
  have key : ∀ (z : Ω) (T : Finset Ω) (κ : ℝ), 0 < κ → z ∉ A ∪ B → (T : Set Ω) ⊆ A ∪ B →
      (∀ W : Finset Ω, T ⊆ W → S.Forced W z ∧ κ ≤ S.surplus W z) → False := by
    intro z T κ hκ hz hT hforced
    refine h.false_of_loss hκ (T₁ := cut T A) (T₂ := cut T B) (coe_cut_subset T A)
      (coe_cut_subset T B) fun U₁ U₂ hU => ?_
    obtain ⟨Z₁, h₁, h₂⟩ := hS.exists_closed (U₁ ∪ U₂) (Set.subset_univ _)
    obtain ⟨hf, hle⟩ := hforced _ (hU.subset_union hT)
    have hz' : z ∉ U₁ ∪ U₂ := fun h => hz <| (mem_union.1 h).imp
      (fun h => hU.le₁ h) fun h => hU.le₂ h
    obtain ⟨Z, k₁, -, k₂, k₃⟩ := submodular_forced hS.sparse_four hU.closed₁ hU.closed₂ h₂ h₁
      (Set.mem_univ z) hz' hf
    exact ⟨Z, k₂, k₁, by linarith⟩
  refine ⟨Set.subset_univ _, fun l _ hl T hT hTl => ?_, fun x _ hx F hF => ?_⟩
  · by_contra! hcard
    obtain ⟨x, hx⟩ : T.Nonempty := card_pos.1 ((N_pos _).trans_le hcard)
    have hlev := S.I_right (hTl x hx)
    refine key l T _ (div_pos (c_pos (S.lev l)) four_pos) hl hT fun W hW => ⟨.inr ⟨hlev, ?_⟩, ?_⟩
    · exact hcard.trans (card_le_card fun x hx => mem_ptsOn.2 ⟨hW hx, hTl x hx⟩)
    · rw [surplus, ite_eq_right hlev]
  · by_contra! hload
    have hlev : S.lev x = 0 := by
      by_contra hlev
      rw [load_of_lev_ne hlev] at hload
      linarith [a_pos]
    refine key x F _ (half_pos (sub_pos.2 hload)) hx hF fun W hW => ?_
    have hle := S.load_mono hW x
    refine ⟨.inl ⟨hlev, hload.trans_le hle⟩, ?_⟩
    rw [surplus, ite_eq_left hlev]
    linarith

/-- The union of the two sets is strong. -/
theorem strongIn_union_of_tight : S.StrongIn Set.univ (A ∪ B) := by
  have hJ := hS.closedIn_union_of_tight h
  refine ⟨hJ, fun X hX hXJ => ?_⟩
  have hcut : ∀ Y : Finset Ω, S.ClosedIn Set.univ (Y : Set Ω) →
      S.ClosedIn Set.univ (cut Y (A ∪ B) : Set Ω) := fun Y hY => closedIn_cut hY hJ
  -- the inequality with an arbitrarily small error
  have hle : S.δ (cut X (A ∪ B)) ≤ S.δ X := by
    refine le_of_forall_pos_le_add fun ρ hρ => ?_
    obtain ⟨U₁, U₂, hU, hd⟩ := h ρ hρ (cut (cut X (A ∪ B)) A) (cut (cut X (A ∪ B)) B)
      (coe_cut_subset _ A) (coe_cut_subset _ B)
    have hXU := hU.subset_union (coe_cut_subset X _)
    obtain ⟨Z₀, h₁, h₂⟩ := hS.exists_closed (U₁ ∪ U₂) (Set.subset_univ _)
    have h₃ : U₁ ∪ U₂ ⊆ cut Z₀ (A ∪ B) := fun z hz => mem_cut.2 ⟨h₁ hz,
      (mem_union.1 hz).imp (fun h => hU.le₁ h) fun h => hU.le₂ h⟩
    obtain ⟨Z, k₁, k₂, k₃, k₄⟩ := Str.submodular hS.sparse_four hU.closed₁ hU.closed₂
      (hcut Z₀ h₂) h₃
    obtain ⟨Z', l₁, l₂, l₃⟩ := hS.submodular hX k₃
    have hXZ : X ∩ Z = cut X (A ∪ B) := by
      ext z
      rw [mem_inter, mem_cut]
      exact ⟨fun h => ⟨h.1, (mem_cut.1 (k₂ h.2)).2⟩, fun h => ⟨h.1, k₁ (hXU (mem_cut.2 h))⟩⟩
    have := hd Z' l₂ (k₁.trans (subset_union_right.trans l₁))
    rw [hXZ] at l₃
    linarith [S.loss_nonneg X Z, S.loss_nonneg U₁ U₂]
  refine lt_of_le_of_ne hle (δ_ne ((hcut X hX).mono (coe_subset.2 (cut_subset X _))
    (Set.subset_univ _)) ⟨cut_subset X _, fun h => hXJ fun z hz => ?_⟩)
  exact (mem_cut.1 (h (mem_coe.1 hz))).2

/-- **A criterion for independence.** If the inequality of submodularity for finite parts of the
strong sets `A` and `B` is almost an equality, for arbitrarily large finite parts, then `A` and `B`
are independent over their intersection. -/
theorem ind_of_tight (hA : S.StrongIn Set.univ A) (hB : S.StrongIn Set.univ B) :
    S.Ind (A ∩ B) A B := by
  refine ⟨hA, hB, rfl, hS.strongIn_union_of_tight h, fun x hx l hl hxl => ?_,
    fun x hx hx' y hy hy' hxy => hS.fullySupported_of_tight h hA hB hx hx' hy hy' hxy⟩
  have h₁ := hS.not_inc_of_tight h hxl
  by_cases hxA : x ∈ A
  · by_cases hlA : l ∈ A
    · exact .inl ⟨hxA, hlA⟩
    · have hlB := hl.resolve_left hlA
      by_cases hxB : x ∈ B
      · exact .inr ⟨hxB, hlB⟩
      · exact (h₁.1 hxA hxB hlB hlA).elim
  · have hxB := hx.resolve_left hxA
    by_cases hlB : l ∈ B
    · exact .inr ⟨hxB, hlB⟩
    · exact (h₁.2 hxB hxA (hl.resolve_right hlB) hlB).elim

end Good

end Str

end P0111
