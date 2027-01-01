/-
Copyright 2026 Formalized Formal Logic
Licensed under the Apache License, Version 2.0; see the file LICENSE in Formalized/Vendor/AlphaCentauri.

Copied from AlphaCentauri (https://github.com/FormalizedFormalLogic/AlphaCentauri), commit 69eab0b9,
file AlphaCentauri/FirstOrder/Arithmetic/HFS/Basic.lean.
Changed: the names of the imports; the part about the number of elements of a coded set is left out.
-/
module

public import Foundation.FirstOrder.Arithmetic.HFS.Vec

/-!
# Hereditarily finite sets in models of arithmetic

Basic operations on coded hereditarily finite sets.
-/

@[expose] public section

/-! ## Elementary facts about coded sets -/

namespace FFL.FirstOrder
namespace Arithmetic

open scoped FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {a n p s v x y Γ : V}

attribute [local grind =] mem_bitInsert_iff mem_bitRemove_iff

lemma insert_comm (x y s : V) : insert x (insert y s) = insert y (insert x s) :=
  mem_ext fun _ ↦ by grind

lemma insert_insert_self (x s : V) : insert x (insert x s) = insert x s :=
  mem_ext fun _ ↦ by grind

lemma insert_pair_absorb (x y s : V) :
    insert x (insert y (insert x (insert y s))) = insert x (insert y s) :=
  mem_ext fun _ ↦ by grind

lemma insert_pair_comm (x y a s : V) :
    insert x (insert y (insert a s)) = insert a (insert x (insert y s)) :=
  mem_ext fun _ ↦ by grind

lemma insert_pair_comm₂ (x y a b s : V) :
    insert x (insert y (insert a (insert b s))) = insert a (insert b (insert x (insert y s))) :=
  mem_ext fun _ ↦ by grind

lemma mem_of_mem_insert_of_ne (h : x ∈ insert y s) (hne : x ≠ y) : x ∈ s :=
  (mem_bitInsert_iff.mp h).resolve_left hne

lemma insert_subset_insert_insert (h : Γ ⊆ insert p s) : insert a Γ ⊆ insert p (insert a s) := by
  intro x hx
  rcases mem_bitInsert_iff.mp hx with rfl | hx
  · simp
  · rcases mem_bitInsert_iff.mp (h hx) with rfl | hx
    · simp
    · simp [hx]

/-! ## Removing an element -/

def _root_.FFL.FirstOrder.Arithmetic.bitRemoveDef : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  “y i a. (i ∈ a ∧ ∃ e <⁺ a, !expDef e i ∧ y + e = a) ∨ (i ∉ a ∧ y = a)”

instance bitRemove_defined : 𝚺ᴬ₀-Function₂ (bitRemove : V → V → V) via bitRemoveDef :=
  .mk fun v ↦ by
    by_cases h : v 1 ∈ v 2
    · simp [bitRemoveDef, bitRemove, h, exp_le_of_mem h,
        eq_tsub_iff_add_eq_of_le (exp_le_of_mem h)]
    · simp [bitRemoveDef, bitRemove, h]

instance bitRemove_definable : 𝚺ᴬ₀-Function₂ (bitRemove : V → V → V) :=
  bitRemove_defined.to_definable

/-! ## Concatenation of coded lists -/

namespace VecAppend

def blueprint : VecRec.Blueprint 1 where
  nil := .mkSigma “y r. y = r”
  adjoin := .mkSigma “y x xs ih r. !adjoinDef y x ih”

noncomputable def construction : VecRec.Construction V blueprint where
  nil param := param 0
  adjoin _ x _ ih := x ∷ ih
  nil_defined := .mk fun v ↦ by simp [blueprint]
  adjoin_defined := .mk fun v ↦ by simp [blueprint]

end VecAppend

/-- The concatenation of the lists `v` and `r`, with the entries of `v` first. -/
noncomputable def vecAppend (v r : V) : V := VecAppend.construction.result ![r] v

@[simp]
lemma vecAppend_nil (r : V) : vecAppend 0 r = r := by
  simp [vecAppend, VecAppend.construction]

@[simp]
lemma vecAppend_adjoin (x v r : V) : vecAppend (x ∷ v) r = x ∷ vecAppend v r := by
  simp [vecAppend, VecAppend.construction]

def vecAppendDef : 𝚺ᴬ₁.Semisentence 3 :=
  VecAppend.blueprint.resultDef

instance vecAppend_defined : 𝚺ᴬ₁-Function₂ (vecAppend : V → V → V) via vecAppendDef :=
  VecAppend.construction.result_defined

instance vecAppend_definable : 𝚺ᴬ₁-Function₂ (vecAppend : V → V → V) :=
  vecAppend_defined.to_definable

@[simp]
lemma vecAppend_singleton (x r : V) : vecAppend ?[x] r = x ∷ r := by
  simp

lemma vecAppend_eq_zero_iff {v r : V} : vecAppend v r = 0 ↔ v = 0 ∧ r = 0 := by
  rcases nil_or_adjoin v with (rfl | ⟨x, v, rfl⟩) <;> simp

lemma two_mul_add_two_le_pair {a : V} (ha : 2 ≤ a) (b : V) : 2 * b + 2 ≤ ⟪a, b⟫ := by
  unfold pair
  split_ifs with h
  · have h3 : 2 + 1 ≤ b := lt_iff_succ_le.mp (lt_of_le_of_lt ha h)
    calc 2 * b + 2 ≤ 2 * b + b := by
          gcongr
          exact le_trans le_self_add h3
      _ = (2 + 1) * b := by grind
      _ ≤ b * b := mul_le_mul_of_nonneg_right h3 (by simp)
      _ ≤ b * b + a := le_self_add
  · have h2 : a + 2 ≤ a * a := calc
      a + 2 ≤ a + a := by gcongr
      _ = 2 * a := by grind
      _ ≤ a * a := mul_le_mul_of_nonneg_right ha (by simp)
    calc 2 * b + 2 = (b + 2) + b := by grind
      _ ≤ a * a + a + b := by
        gcongr
        exact le_trans (not_lt.mp h) (le_trans le_self_add h2)

section adjoin

variable {c : V}

lemma sndIdx_lt (hc : c ≠ 0) : sndIdx c < c := by
  obtain ⟨x, v, rfl⟩ := (nil_or_adjoin c).resolve_left hc
  simp

lemma pi₁_sndIdx_lt (hc : c ≠ 0) : π₁ (sndIdx c) < c :=
  lt_of_le_of_lt (pi₁_le_self _) (sndIdx_lt hc)

lemma pi₂_sndIdx_lt (hc : c ≠ 0) : π₂ (sndIdx c) < c :=
  lt_of_le_of_lt (pi₂_le_self _) (sndIdx_lt hc)

lemma fstIdx_zero : fstIdx (0 : V) = 0 := nonpos_iff_eq_zero.mp (fstIdx_le_self 0)

lemma sndIdx_zero : sndIdx (0 : V) = 0 := nonpos_iff_eq_zero.mp (sndIdx_le_self 0)

end adjoin

end Arithmetic
end FFL.FirstOrder
