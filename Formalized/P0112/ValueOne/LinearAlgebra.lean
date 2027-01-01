module

public import Mathlib.LinearAlgebra.Transvection.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.ZMod

/-!
# Vector spaces over the field with two elements with a marked independent set

Let `V` be a vector space over the field with two elements, and let `Γ` be a linearly independent
subset of `V`. We construct the linear automorphisms of `V` that preserve `Γ` and are needed in the
example of a regular type without algebraic forking. All of them are transvections
`x ↦ x + φ(x) t` with a linear form `φ` and a vector `t` such that `φ(t) = 0`.

* `P0112.Space.mem_span_iff`: the elements of the span of `X` are the sums of the finite subsets
  of `X`.
* `P0112.Space.exists_equiv_of_notMem`: if `a` and `a'` are outside of the subspace `S`, then there
  is an automorphism that fixes `S` and maps `a` to `a'`.
* `P0112.Space.exists_equiv_exchange`: two elements `γ` and `γ'` of `Γ` can be exchanged by an
  automorphism that fixes the other elements of `Γ` and a given subspace `B`, if neither `γ` nor
  `γ'` occurs in a finite sum of elements of `Γ` that belongs to `B`.
-/

@[expose] public section

open Set Submodule
open scoped symmDiff

namespace P0112.Space

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {Γ X : Set V} {x y a a' γ γ' : V}

theorem eq_zero_or_eq_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  revert c
  decide

/-- The elements of the span of `X` are the sums of the finite subsets of `X`. -/
theorem mem_span_iff : x ∈ span (ZMod 2) X ↔ ∃ s : Finset V, ↑s ⊆ X ∧ ∑ y ∈ s, y = x := by
  classical
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨f, t, ht, -, rfl⟩ := mem_span_iff_exists_finset_subset.1 h
    refine ⟨{y ∈ t | f y = 1}, fun y hy => ht (Finset.mem_filter.1 hy).1, ?_⟩
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    obtain h | h := eq_zero_or_eq_one (f y) <;> simp [h]
  · rintro ⟨s, hs, rfl⟩
    exact sum_mem fun y hy => subset_span (hs hy)

theorem sum_add_sum [DecidableEq V] (s t : Finset V) :
    ∑ y ∈ s, y + ∑ y ∈ t, y = ∑ y ∈ s ∆ t, y := by
  rw [← Finset.sum_sdiff (Finset.inter_subset_left : s ∩ t ⊆ s),
    ← Finset.sum_sdiff (Finset.inter_subset_right : s ∩ t ⊆ t), Finset.symmDiff_def,
    Finset.sum_union (Finset.disjoint_left.2 fun x => by simp; tauto)]
  have := ZModModule.add_self (∑ y ∈ s ∩ t, y)
  simp only [Finset.sdiff_inter_self_left, Finset.sdiff_inter_self_right]
  rw [add_add_add_comm, this, add_zero]

variable (Γ) in
/-- The set `Γ` is linearly independent: no sum of a nonempty finite subset is zero. -/
def Indep : Prop := ∀ s : Finset V, ↑s ⊆ Γ → ∑ y ∈ s, y = 0 → s = ∅

theorem Indep.sum_injective (h : Indep Γ) {s t : Finset V} (hs : ↑s ⊆ Γ) (ht : ↑t ⊆ Γ)
    (hst : ∑ y ∈ s, y = ∑ y ∈ t, y) : s = t := by
  classical
  have h₀ : ∑ y ∈ s ∆ t, y = 0 := by rw [← sum_add_sum, hst, ZModModule.add_self]
  have h₁ : (↑(s ∆ t) : Set V) ⊆ Γ := fun x hx => by
    rw [Finset.mem_coe, Finset.mem_symmDiff] at hx
    obtain hx | hx := hx
    exacts [hs hx.1, ht hx.1]
  exact symmDiff_eq_bot.1 (h _ h₁ h₀)

/-- If `a` and `a'` are outside of the subspace `S`, then a transvection that is the identity on `S`
maps `a` to `a'`. -/
theorem exists_equiv_of_notMem {S : Submodule (ZMod 2) V} (ha : a ∉ S) (ha' : a' ∉ S) :
    ∃ g : V ≃ₗ[ZMod 2] V, (∀ x ∈ S, g x = x) ∧ g a = a' := by
  have h : a ∉ S ⊔ span (ZMod 2) {a + a'} := by
    intro h
    obtain ⟨s, hs, t, ht, hst⟩ := Submodule.mem_sup.1 h
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 ht
    obtain rfl | rfl := eq_zero_or_eq_one c
    · rw [zero_smul, add_zero] at hst
      exact ha (hst ▸ hs)
    · refine ha' ?_
      have : a' = -s := by
        rw [one_smul] at hst
        linear_combination (norm := module) hst
      exact this ▸ S.neg_mem hs
  obtain ⟨φ, hφ, hφ'⟩ := exists_le_ker_of_notMem (K := ZMod 2) h
  have h₁ : φ a = 1 := (eq_zero_or_eq_one _).resolve_left hφ
  have h₂ : φ (a + a') = 0 := hφ' (mem_sup_right (mem_span_singleton_self _))
  refine ⟨LinearEquiv.transvection h₂, fun x hx => ?_, ?_⟩
  · have : φ x = 0 := hφ' (mem_sup_left hx)
    rw [LinearEquiv.transvection.apply, this, zero_smul, add_zero]
  · rw [LinearEquiv.transvection.apply, h₁, one_smul, ← add_assoc, ZModModule.add_self, zero_add]

/-- Two elements `γ` and `γ'` of `Γ` can be exchanged by a transvection that is the identity on the
other elements of `Γ` and on the subspace `B`, if neither `γ` nor `γ'` occurs in a finite sum of
elements of `Γ` that belongs to `B`. -/
theorem exists_equiv_exchange {B : Submodule (ZMod 2) V} (hγ : γ ∈ Γ) (hγ' : γ' ∈ Γ)
    (h : ∀ s : Finset V, ↑s ⊆ Γ → ∑ y ∈ s, y ∈ B → γ ∉ s ∧ γ' ∉ s) :
    ∃ g : V ≃ₗ[ZMod 2] V, (∀ x ∈ B, g x = x) ∧ (∀ x ∈ Γ, x ≠ γ → x ≠ γ' → g x = x) ∧
      g γ = γ' ∧ g γ' = γ := by
  classical
  have key : γ ∉ (B ⊔ span (ZMod 2) (Γ \ {γ, γ'})) ⊔ span (ZMod 2) {γ + γ'} := by
    intro h'
    obtain ⟨u, hu, t, ht, hut⟩ := Submodule.mem_sup.1 h'
    obtain ⟨b, hb, v, hv, rfl⟩ := Submodule.mem_sup.1 hu
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 ht
    obtain ⟨s, hs, rfl⟩ := mem_span_iff.1 hv
    have hsΓ : ↑s ⊆ Γ := hs.trans sdiff_subset
    obtain rfl | rfl := eq_zero_or_eq_one c
    · have hγs : γ ∉ s := fun hm => (hs hm).2 (by simp)
      refine (h (insert γ s) ?_ ?_).1 (Finset.mem_insert_self _ _)
      · rw [Finset.coe_insert]
        exact insert_subset hγ hsΓ
      · rw [Finset.sum_insert hγs]
        have : γ + ∑ y ∈ s, y = b + (2 : ZMod 2) • ∑ y ∈ s, y := by
          rw [zero_smul] at hut
          linear_combination (norm := module) -hut
        rw [this, show (2 : ZMod 2) = 0 from rfl, zero_smul, add_zero]
        exact hb
    · have hγs : γ' ∉ s := fun hm => (hs hm).2 (by simp)
      refine (h (insert γ' s) ?_ ?_).2 (Finset.mem_insert_self _ _)
      · rw [Finset.coe_insert]
        exact insert_subset hγ' hsΓ
      · rw [Finset.sum_insert hγs]
        have : γ' + ∑ y ∈ s, y = -b := by
          rw [one_smul] at hut
          linear_combination (norm := module) hut
        rw [this]
        exact B.neg_mem hb
  obtain ⟨φ, hφ, hφ'⟩ := exists_le_ker_of_notMem (K := ZMod 2) key
  have h₁ : φ γ = 1 := (eq_zero_or_eq_one _).resolve_left hφ
  have h₂ : φ (γ + γ') = 0 := hφ' (mem_sup_right (mem_span_singleton_self _))
  have h₃ : φ γ' = 1 := by
    rw [map_add, h₁] at h₂
    refine (eq_zero_or_eq_one _).resolve_left fun h₀ => ?_
    simp [h₀] at h₂
  refine ⟨LinearEquiv.transvection h₂, fun x hx => ?_, fun x hx hx₁ hx₂ => ?_, ?_, ?_⟩
  · have : φ x = 0 := hφ' (mem_sup_left (mem_sup_left hx))
    rw [LinearEquiv.transvection.apply, this, zero_smul, add_zero]
  · have : φ x = 0 := hφ' (mem_sup_left (mem_sup_right (subset_span ⟨hx, by simp [hx₁, hx₂]⟩)))
    rw [LinearEquiv.transvection.apply, this, zero_smul, add_zero]
  · rw [LinearEquiv.transvection.apply, h₁, one_smul, ← add_assoc, ZModModule.add_self, zero_add]
  · rw [LinearEquiv.transvection.apply, h₃, one_smul, add_comm γ, ← add_assoc,
      ZModModule.add_self, zero_add]

end P0112.Space
