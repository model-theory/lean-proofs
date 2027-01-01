module

public import Formalized.Common.CountablyCategorical
public import Formalized.P0111.Graph
public import Formalized.P0111.Lines
import Formalized.Vendor.PaperLib.ModelTheory.RyllNardzewski

/-!
# P0111: lines as definable sets of points

Let `S` be a rich structure. By `P0111.Rich.exists_autFix_of_isGraphAut` the automorphisms of the
graph of the points are the automorphisms of `S`. So the lines are imaginaries of this graph.

* `P0111.Rich.exists_support`: every element `z` of `S` is fixed by all automorphisms that fix the
  points in a suitable finite set.
* `P0111.Str.trace`: an element is represented by a set of points. A line is represented by the set
  of the points on it, and a point `z` is represented by the set `{z}`.
* `P0111.Rich.definable_trace`: these sets are definable with parameters in the graph.
-/

@[expose] public section

namespace P0111

open Finset Str FirstOrder FirstOrder.Language

variable {S : Str ℕ}

/-! ### Supports -/

/-- There are infinitely many points on every line. -/
theorem Rich.infinite_line (hS : Rich S) {l : ℕ} (hl : S.lev l ≠ 0) :
    {x | S.I x l}.Infinite := by
  refine (hS.infinite_onFlag_levels (Nat.pos_of_ne_zero hl) (isFlag_levels_zero hl)).mono ?_
  exact fun x hx => onFlag_levels_zero.1 hx

/-- Every element of a rich structure is fixed by all automorphisms that fix the points in a
suitable finite set. -/
theorem Rich.exists_support (hS : Rich S) (z : ℕ) : ∃ F : Finset ℕ, (∀ x ∈ F, S.lev x = 0) ∧
    ∀ σ ∈ S.autFix ∅, (∀ x ∈ F, σ x = x) → σ z = z := by
  by_cases hz : S.lev z = 0
  · exact ⟨{z}, by simpa using hz, fun σ _ h => h z (mem_singleton_self z)⟩
  -- many points on the line `z`
  obtain ⟨T, hT, hTc⟩ := (hS.infinite_line hz).exists_subset_card_eq (N (S.lev z))
  have hT : ∀ x ∈ T, S.I x z := fun x hx => hT (mem_coe.2 hx)
  have hsub := hS.good.subset_hull (X := T) (Set.subset_univ _)
  have hst := hS.good.strongIn_hull (X := T) (Set.subset_univ _)
  have hzT : z ∈ S.hull Set.univ T := mem_coe.1 <| hst.closed.mem_of_forced (W := T)
    (coe_subset.2 hsub) (Set.mem_univ z) (.inr ⟨hz, by
      rw [show S.ptsOn T z = T from Finset.ext fun x =>
        mem_ptsOn.trans ⟨And.left, fun hx => ⟨hx, hT x hx⟩⟩, hTc]⟩)
  -- points that distinguish `z` from the other lines in the hull
  have h : ∀ l, ∃ x, S.lev l = S.lev z → l ≠ z → S.I x z ∧ ¬ S.I x l := fun l => by
    by_cases hl : S.lev l = S.lev z ∧ l ≠ z
    · by_contra! hno
      refine hl.2 (hS.line_unique hz hl.1 fun x hx => ?_).symm
      exact (hno x).2.2 hx
    · exact ⟨0, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ hl⟩
  choose x hx using h
  refine ⟨T ∪ ({l ∈ S.hull Set.univ T | S.lev l = S.lev z ∧ l ≠ z}.image x), fun y hy => ?_,
    fun σ hσ hfix => ?_⟩
  · obtain hy | hy := mem_union.1 hy
    · exact S.I_left (hT y hy)
    · obtain ⟨l, hl, rfl⟩ := mem_image.1 hy
      obtain ⟨-, h₁, h₂⟩ := mem_filter.1 hl
      exact S.I_left (hx l h₁ h₂).1
  · by_contra hne
    have h₁ : T.image σ = T := by
      refine (image_congr fun y hy => hfix y (mem_union_left _ (mem_coe.1 hy))).trans ?_
      exact image_id
    have h₂ : σ z ∈ S.hull Set.univ T := by
      rw [← h₁, hull_image_perm hS.good hσ]
      exact mem_image_of_mem σ hzT
    have h₃ := hσ.1 z
    obtain ⟨h₄, h₅⟩ := hx (σ z) h₃ hne
    have h₆ : σ (x (σ z)) = x (σ z) :=
      hfix _ (mem_union_right _ (mem_image_of_mem x (mem_filter.2 ⟨h₂, h₃, hne⟩)))
    refine h₅ ?_
    rw [← h₆]
    exact (hσ.2.1 _ _).2 h₄

/-! ### Automorphisms of the graph -/

/-- Every automorphism of the graph of the points extends to an automorphism of the rich
structure. -/
theorem Rich.exists_extension (hS : Rich S) (g : S.Pt ≃[Language.graph] S.Pt) :
    ∃ σ ∈ S.autFix ∅, ∀ x : S.Pt, σ x.1 = (g x).1 := by
  classical
  have h₁ : ∀ x : S.Pt, Equiv.Perm.ofSubtype g.toEquiv x.1 = (g x).1 := fun x =>
    Equiv.Perm.ofSubtype_apply_coe (p := fun z => S.lev z = 0) g.toEquiv x
  have h₂ : ∀ x, S.lev x ≠ 0 → Equiv.Perm.ofSubtype g.toEquiv x = x := fun x hx =>
    Equiv.Perm.ofSubtype_apply_of_not_mem (p := fun z => S.lev z = 0) g.toEquiv hx
  have hlev : ∀ x, S.lev (Equiv.Perm.ofSubtype g.toEquiv x) = 0 ↔ S.lev x = 0 := fun x => by
    by_cases hx : S.lev x = 0
    · rw [h₁ ⟨x, hx⟩]
      exact iff_of_true (g ⟨x, hx⟩).2 hx
    · rw [h₂ x hx]
  have hadj : ∀ x y, S.R (Equiv.Perm.ofSubtype g.toEquiv x) (Equiv.Perm.ofSubtype g.toEquiv y) ↔
      S.R x y := fun x y => by
    by_cases hx : S.lev x = 0
    · by_cases hy : S.lev y = 0
      · rw [h₁ ⟨x, hx⟩, h₁ ⟨y, hy⟩]
        exact g.map_rel' Language.adj ![⟨x, hx⟩, ⟨y, hy⟩]
      · exact iff_of_false (fun h => hy ((hlev y).1 (S.R_left (S.R_symm h))))
          fun h => hy (S.R_left (S.R_symm h))
    · exact iff_of_false (fun h => hx ((hlev x).1 (S.R_left h))) fun h => hx (S.R_left h)
  obtain ⟨σ, hσ, h⟩ := hS.exists_autFix_of_isGraphAut ⟨hlev, hadj⟩
  exact ⟨σ, hσ, fun x => (h x.1 x.2).trans (h₁ x)⟩

theorem Rich.finite_completeType (hS : Rich S) (k : ℕ) :
    Finite ((Language.graph.completeTheory S.Pt).CompleteType (Fin k)) :=
  have := hS.infinite_pt
  PaperLib.ModelTheory.finite_completeType_of_hasFinitelyManyOrbits hS.hasFinitelyManyOrbits k

theorem Rich.exists_equiv_of_sameType (hS : Rich S) (k : ℕ) (a b : Fin k → S.Pt)
    (h : Language.graph.SameType a b) :
    ∃ σ : S.Pt ≃[Language.graph] S.Pt, ∀ i, σ (a i) = b i :=
  have := hS.infinite_pt
  (CountablyCategorical.exists_equiv_of_sameType hS.hasFinitelyManyOrbits h).imp
    fun _ h => congrFun h

/-! ### Traces -/

/-- The set of points that represents an element `z`: the set `{z}` if `z` is a point, and the set
of the points on `z` if `z` is a line. -/
def Str.trace {Ω : Type*} (S : Str Ω) (z : Ω) : Set S.Pt := {x | x.1 = z ∨ S.I x.1 z}

theorem mem_trace_of_lev {Ω : Type*} {S : Str Ω} {z : Ω} (hz : S.lev z = 0) {x : S.Pt} :
    x ∈ S.trace z ↔ x.1 = z :=
  or_iff_left fun h => S.I_right h hz

theorem mem_trace_of_lev_ne {Ω : Type*} {S : Str Ω} {z : Ω} (hz : S.lev z ≠ 0) {x : S.Pt} :
    x ∈ S.trace z ↔ S.I x.1 z :=
  or_iff_right fun h => hz (h ▸ x.2)

/-- An element is determined by its level and its trace. -/
theorem Rich.trace_injective (hS : Rich S) {z z' : ℕ} (hlev : S.lev z = S.lev z')
    (h : S.trace z = S.trace z') : z = z' := by
  by_cases hz : S.lev z = 0
  · have : (⟨z, hz⟩ : S.Pt) ∈ S.trace z' := h ▸ (mem_trace_of_lev hz).2 rfl
    exact (mem_trace_of_lev (hlev ▸ hz)).1 this
  · refine hS.line_unique hz hlev.symm fun x hx => ?_
    have : (⟨x, S.I_left hx⟩ : S.Pt) ∈ S.trace z' := h ▸ (mem_trace_of_lev_ne hz).2 hx
    exact (mem_trace_of_lev_ne (hlev ▸ hz)).1 this

theorem inc_iff_trace_subset {Ω : Type*} {S : Str Ω} {x l : Ω} :
    S.I x l ↔ S.lev x = 0 ∧ S.lev l ≠ 0 ∧ S.trace x ⊆ S.trace l := by
  constructor
  · intro h
    refine ⟨S.I_left h, S.I_right h, fun y hy => (mem_trace_of_lev_ne (S.I_right h)).2 ?_⟩
    rwa [(mem_trace_of_lev (S.I_left h)).1 hy]
  · rintro ⟨hx, hl, h⟩
    exact (mem_trace_of_lev_ne hl).1 (@h ⟨x, hx⟩ ((mem_trace_of_lev hx).2 rfl))

/-- The trace of every element is definable in the graph with finitely many parameters. -/
theorem Rich.definable_trace (hS : Rich S) (z : ℕ) : ∃ F : Set S.Pt, F.Finite ∧
    F.Definable Language.graph {x : Fin 1 → S.Pt | x 0 ∈ S.trace z} := by
  have := hS.infinite_pt
  obtain ⟨F, hF, h⟩ := hS.exists_support z
  refine ⟨{x | x.1 ∈ F}, F.finite_toSet.preimage Subtype.val_injective.injOn,
    definable_of_forall_equiv hS.finite_completeType hS.exists_equiv_of_sameType
      (F.finite_toSet.preimage Subtype.val_injective.injOn) fun σ hσ x hx => ?_⟩
  obtain ⟨τ, hτ, hτσ⟩ := hS.exists_extension σ
  have hz : τ z = z := h τ hτ fun y hy =>
    (hτσ ⟨y, hF y hy⟩).trans (congrArg Subtype.val (hσ ⟨y, hF y hy⟩ hy))
  change (σ (x 0)).1 = z ∨ S.I (σ (x 0)).1 z
  rw [← hτσ, ← hz]
  exact hx.imp (congrArg τ) (hτ.2.1 _ _).2

end P0111
