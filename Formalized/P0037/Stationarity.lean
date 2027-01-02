module

public import Formalized.P0037.Weight
public import Formalized.Common.StableCompleteTheory
public import Formalized.Common.StableSimple
public import Formalized.Common.NSOP1.DefinableClosure
import Formalized.Common.Monster.Size

/-!
# Nonforking extensions over models in stable theories

Two different nonforking extensions over a model would give arbitrarily long half-graphs by
the independence theorem. We use stationarity to pass from the independence criterion for
a generic of the additive group to translation invariance of its type.
-/

@[expose] public section

universe u v w u₁

open FirstOrder FirstOrder.Language Cardinal Set

namespace P0037

variable {L : Language.{u, v}} {K : Type w} [L.Structure K] {κ : Cardinal.{w}}
  {C D X : Set K} [BigMonster L κ K] [RegularUncountable κ]

include κ

/-- Independent copies of a small tuple over a small base. -/
theorem copies [IsSimpleIn L K] (C X : Set K) [SmallerThan κ C] [SmallerThan κ X]
    (ι : Type u₁) [Finite ι] : ∃ σ : ι → K ≃[L] K,
      (∀ i, (σ i).Fixes C) ∧ L.IndepFam C fun i => σ i '' X := by
  obtain ⟨σ, hσ, hi⟩ := exists_attached (L := L) (C := C) (W := ∅)
    (u := fun _ : ι => ∅) (v := fun _ => X) fun _ => Subset.rfl
  simp only [union_empty, empty_union] at hσ hi
  exact ⟨σ, hσ, .of_forall_ne hi⟩

variable [Nonempty K] [IsModelSet L C] [SmallerThan κ C] [SmallerThan κ D]

/-- Stationarity over models. -/
theorem stationary (ht : (L.completeTheory K).IsStable) {ι : Type u₁} [SmallerThan κ ι]
    {a a' : ι → K} (hp : L.ConjOver C a a') (ha : L.ForkIndep C (range a) D)
    (ha' : L.ForkIndep C (range a') D) : L.ConjOver (C ∪ D) a a' := by
  have : IsSimpleIn L K := ⟨ht.isSimple⟩
  refine conjOver_of_forall_realize fun n m φ f d hd hφ => ?_
  by_contra hn
  obtain ⟨k, hk⟩ := Theory.isStable_completeTheory_iff.1 ht n m φ
  obtain ⟨σ, hσ, hi⟩ := copies (L := L) C D (Fin k)
  have row (i : Fin k) : ∃ x : ι → K, ∀ j : Fin k,
      φ.Realize (Sum.elim (x ∘ f) (σ j ∘ d)) ↔ i < j := by
    let b (j : Fin k) := if i < j then a else a'
    have h₁ (j : Fin k) : L.ConjOver C a (σ j ∘ b j) := by
      refine ConjOver.trans (b := b j) ?_ ⟨σ j, hσ j, rfl⟩
      unfold b
      split
      · exact .refl _ _
      exact hp
    have h₂ (j : Fin k) : L.ForkIndep C (range (σ j ∘ b j)) (σ j '' D) := by
      have hj : L.ForkIndep C (range (b j)) D := by
        unfold b
        split <;> assumption
      rw [range_comp]
      exact hj.image_of_fixes forkSmall_isInvariant (hσ j)
    obtain ⟨x, _, hx, _⟩ := hi.exists_conjOver h₁ h₂
    refine ⟨x, fun j => ?_⟩
    have hd' (l) : (σ j ∘ d) l ∈ C ∪ (σ j '' D) := (hd l).elim
      (fun h => .inl (by simpa only [Function.comp_apply, hσ j _ h] using h))
      (fun h => .inr (mem_image_of_mem _ h))
    rw [← ((hx j).comp f).realize_iff φ hd', Function.comp_assoc,
      ← Sum.comp_elim, StrongHomClass.realize_formula]
    by_cases h : i < j
    · simpa [b, h] using hφ
    simp [b, h, hn]
  choose x hx using row
  exact hk ⟨fun i => x i ∘ f, fun j => σ j ∘ d, hx⟩

/-- Stationarity for individual elements. -/
theorem stationary_one (ht : (L.completeTheory K).IsStable) {x y : K}
    (hp : ∃ σ : K ≃[L] K, σ.Fixes C ∧ σ x = y) (hx : L.ForkIndep C {x} D)
    (hy : L.ForkIndep C {y} D) : ∃ σ : K ≃[L] K, σ.Fixes (C ∪ D) ∧ σ x = y := by
  have hc : L.ConjOver C (fun _ : Unit => x) (fun _ => y) := by
    obtain ⟨σ, hσ, rfl⟩ := hp
    exact ⟨σ, hσ, rfl⟩
  obtain ⟨σ, hσ, he⟩ := stationary ht hc (D := D) (by simpa) (by simpa)
  exact ⟨σ, hσ, congr_fun he ()⟩

omit [SmallerThan κ D] [IsModelSet L C] [Nonempty K] in
/-- Over any small base in an infinite monster there are distinct conjugate elements. -/
theorem conjugates [Infinite K] : ∃ z t : K, t ≠ z ∧ ∃ σ : K ≃[L] K, σ.Fixes C ∧ σ z = t := by
  have h : κ ≤ #K := (BigMonster.isSaturated (L := L)).le_mk RegularUncountable.aleph0_lt.le
  have h' : #(L.dcl K C) < κ := SmallerThan.mk_lt _ _
  obtain ⟨z, hz⟩ : ∃ z : K, z ∉ L.dcl K C := by
    by_contra! ha
    rw [eq_univ_of_forall ha, mk_univ] at h'
    exact h.not_gt h'
  rw [mem_dcl_iff_forall_fixes] at hz
  push Not at hz
  obtain ⟨σ, hσ, hne⟩ := hz
  exact ⟨z, σ z, hne, σ, hσ, rfl⟩

end P0037
