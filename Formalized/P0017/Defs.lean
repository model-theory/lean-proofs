module

public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Lattice.Nat

import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Word metrics and quasi-isometries of quotients of free groups

A group with a marked generating family `(gᵢ)`, `i : ι`, is given by a normal subgroup `N` of the
free group on `ι`: the group is `FreeGroup ι ⧸ N`, and `gᵢ` is the class of the letter `i`.

## Main definitions

* `P0017.wordLength N g`: the least length of a word in the letters and their inverses that
  represents `g`.
* `P0017.wordDist N g h`: the word metric, the length of `g⁻¹ * h`.
* `P0017.QuasiIsometric N M`: the groups `FreeGroup ι ⧸ N` and `FreeGroup κ ⧸ M` with their word
  metrics are quasi-isometric.
* `P0017.BiLipschitzEquivalent N M`: there is a bi-Lipschitz bijection between them.

## Main results

* `P0017.quasiIsometric_iff`: the same with one natural number as constant, and with the lengths of
  `x * y⁻¹` in place of those of `x⁻¹ * y`.
-/

@[expose] public section

namespace P0017

variable {ι κ τ : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq τ]

/-- The **length** of an element `g` of `FreeGroup ι ⧸ N`: the least length of a word in the letters
and their inverses that represents `g`. -/
noncomputable def wordLength (N : Subgroup (FreeGroup ι)) (g : FreeGroup ι ⧸ N) : ℕ :=
  sInf {n | ∃ w : FreeGroup ι, (w : FreeGroup ι ⧸ N) = g ∧ w.norm = n}

/-- The **word metric** on `FreeGroup ι ⧸ N`. -/
noncomputable def wordDist (N : Subgroup (FreeGroup ι)) [N.Normal] (g h : FreeGroup ι ⧸ N) : ℕ :=
  wordLength N (g⁻¹ * h)

/-- The groups `FreeGroup ι ⧸ N` and `FreeGroup κ ⧸ M` with their word metrics are
**quasi-isometric**: there are a map `φ` and constants `A ≥ 1` and `B ≥ 0` with
`A⁻¹ * d(g, h) - B ≤ d(φ g, φ h) ≤ A * d(g, h) + B`, such that every element has distance at most
`B` from the image of `φ`. -/
def QuasiIsometric (N : Subgroup (FreeGroup ι)) [N.Normal] (M : Subgroup (FreeGroup κ))
    [M.Normal] : Prop :=
  ∃ (φ : FreeGroup ι ⧸ N → FreeGroup κ ⧸ M) (A B : ℝ), 1 ≤ A ∧ 0 ≤ B ∧
    (∀ g h, A⁻¹ * wordDist N g h - B ≤ wordDist M (φ g) (φ h) ∧
      (wordDist M (φ g) (φ h) : ℝ) ≤ A * wordDist N g h + B) ∧
    ∀ y, ∃ g, (wordDist M (φ g) y : ℝ) ≤ B

/-- The groups `FreeGroup ι ⧸ N` and `FreeGroup κ ⧸ M` with their word metrics are **bi-Lipschitz
equivalent**: there are a bijection `φ` and a constant `A ≥ 1` with
`A⁻¹ * d(g, h) ≤ d(φ g, φ h) ≤ A * d(g, h)`. -/
def BiLipschitzEquivalent (N : Subgroup (FreeGroup ι)) [N.Normal] (M : Subgroup (FreeGroup κ))
    [M.Normal] : Prop :=
  ∃ (φ : FreeGroup ι ⧸ N ≃ FreeGroup κ ⧸ M) (A : ℝ), 1 ≤ A ∧
    ∀ g h, A⁻¹ * wordDist N g h ≤ wordDist M (φ g) (φ h) ∧
      (wordDist M (φ g) (φ h) : ℝ) ≤ A * wordDist N g h

section WordLength

variable (N : Subgroup (FreeGroup ι))

theorem exists_word (g : FreeGroup ι ⧸ N) :
    ∃ w : FreeGroup ι, (w : FreeGroup ι ⧸ N) = g ∧ w.norm = wordLength N g := by
  have h : {n | ∃ w : FreeGroup ι, (w : FreeGroup ι ⧸ N) = g ∧ w.norm = n}.Nonempty := by
    obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective g
    exact ⟨_, w, rfl, rfl⟩
  exact Nat.sInf_mem h

theorem wordLength_mk_le (w : FreeGroup ι) : wordLength N (w : FreeGroup ι ⧸ N) ≤ w.norm :=
  Nat.sInf_le ⟨w, rfl, rfl⟩

theorem wordLength_le_iff {g : FreeGroup ι ⧸ N} {n : ℕ} :
    wordLength N g ≤ n ↔ ∃ w : FreeGroup ι, (w : FreeGroup ι ⧸ N) = g ∧ w.norm ≤ n := by
  constructor
  · intro h
    obtain ⟨w, hw, hn⟩ := exists_word N g
    exact ⟨w, hw, hn.trans_le h⟩
  · rintro ⟨w, rfl, hn⟩
    exact (wordLength_mk_le N w).trans hn

variable [N.Normal]

@[simp] theorem wordLength_one : wordLength N 1 = 0 := by
  have := wordLength_mk_le N 1
  simpa using this

@[simp] theorem wordLength_inv (g : FreeGroup ι ⧸ N) : wordLength N g⁻¹ = wordLength N g := by
  have key : ∀ g : FreeGroup ι ⧸ N, wordLength N g⁻¹ ≤ wordLength N g := by
    intro g
    obtain ⟨w, rfl, hn⟩ := exists_word N g
    rw [← hn, ← FreeGroup.norm_inv_eq (x := w)]
    exact wordLength_mk_le N w⁻¹
  exact le_antisymm (key g) (by simpa using key g⁻¹)

theorem wordLength_mul_le (g h : FreeGroup ι ⧸ N) :
    wordLength N (g * h) ≤ wordLength N g + wordLength N h := by
  obtain ⟨v, rfl, hv⟩ := exists_word N g
  obtain ⟨w, rfl, hw⟩ := exists_word N h
  rw [← hv, ← hw]
  exact (wordLength_mk_le N (v * w)).trans (FreeGroup.norm_mul_le v w)

theorem wordLength_eq_zero {g : FreeGroup ι ⧸ N} : wordLength N g = 0 ↔ g = 1 := by
  constructor
  · intro h
    obtain ⟨w, rfl, hw⟩ := exists_word N g
    rw [h, FreeGroup.norm_eq_zero] at hw
    rw [hw, QuotientGroup.mk_one]
  · rintro rfl
    exact wordLength_one N

theorem wordDist_self (g : FreeGroup ι ⧸ N) : wordDist N g g = 0 := by
  simp [wordDist]

theorem wordDist_comm (g h : FreeGroup ι ⧸ N) : wordDist N g h = wordDist N h g := by
  rw [wordDist, wordDist, ← wordLength_inv, mul_inv_rev, inv_inv]

theorem wordDist_triangle (g h k : FreeGroup ι ⧸ N) :
    wordDist N g k ≤ wordDist N g h + wordDist N h k := by
  have := wordLength_mul_le N (g⁻¹ * h) (h⁻¹ * k)
  rwa [show g⁻¹ * h * (h⁻¹ * k) = g⁻¹ * k by group] at this

end WordLength

section QuasiIsometric

variable {N : Subgroup (FreeGroup ι)} [N.Normal] {M : Subgroup (FreeGroup κ)} [M.Normal]
  {P : Subgroup (FreeGroup τ)} [P.Normal]

/-- One constant suffices, a natural number, and the lengths of `x * y⁻¹` can take the place of the
distances. -/
theorem quasiIsometric_iff :
    QuasiIsometric N M ↔ ∃ (K : ℕ) (φ : FreeGroup ι ⧸ N → FreeGroup κ ⧸ M),
      (∀ x y, wordLength M (φ x * (φ y)⁻¹) ≤ K * wordLength N (x * y⁻¹) + K) ∧
      (∀ x y, wordLength N (x * y⁻¹) ≤ K * wordLength M (φ x * (φ y)⁻¹) + K) ∧
      ∀ y, ∃ x, wordLength M (φ x * y⁻¹) ≤ K := by
  constructor
  · rintro ⟨φ, A, B, hA, hB, h, hd⟩
    have hA0 : (0 : ℝ) < A := by linarith
    have hK : A * B + A + B ≤ ⌈A * B + A + B⌉₊ := Nat.le_ceil _
    have hAB : 0 ≤ A * B := by positivity
    have hKA : A ≤ (⌈A * B + A + B⌉₊ : ℝ) := by linarith
    have hKB : B ≤ (⌈A * B + A + B⌉₊ : ℝ) := by linarith
    have hKC : A * B ≤ (⌈A * B + A + B⌉₊ : ℝ) := by linarith
    have e1 : ∀ x y : FreeGroup ι ⧸ N, wordLength N (x * y⁻¹) = wordDist N x⁻¹ y⁻¹ := by
      intro x y; rw [wordDist, inv_inv]
    have e2 : ∀ x y : FreeGroup ι ⧸ N,
        wordLength M ((φ x⁻¹)⁻¹ * ((φ y⁻¹)⁻¹)⁻¹) = wordDist M (φ x⁻¹) (φ y⁻¹) := by
      intro x y; rw [wordDist, inv_inv]
    refine ⟨⌈A * B + A + B⌉₊, fun x => (φ x⁻¹)⁻¹, fun x y => ?_, fun x y => ?_, fun y => ?_⟩
    · rw [e1, e2]
      have := (h x⁻¹ y⁻¹).2
      have h0 : (0 : ℝ) ≤ wordDist N x⁻¹ y⁻¹ := Nat.cast_nonneg _
      exact_mod_cast this.trans (add_le_add (mul_le_mul_of_nonneg_right hKA h0) hKB)
    · rw [e1, e2]
      have h1 := (h x⁻¹ y⁻¹).1
      have h0 : (0 : ℝ) ≤ wordDist M (φ x⁻¹) (φ y⁻¹) := Nat.cast_nonneg _
      have h2 : (wordDist N x⁻¹ y⁻¹ : ℝ) ≤ A * wordDist M (φ x⁻¹) (φ y⁻¹) + A * B := by
        have := mul_le_mul_of_nonneg_left h1 hA0.le
        rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hA0.ne', one_mul] at this
        linarith
      exact_mod_cast h2.trans (add_le_add (mul_le_mul_of_nonneg_right hKA h0) hKC)
    · obtain ⟨x, hx⟩ := hd y⁻¹
      refine ⟨x⁻¹, ?_⟩
      have : wordLength M ((φ x⁻¹⁻¹)⁻¹ * y⁻¹) = wordDist M (φ x) y⁻¹ := by
        rw [wordDist, inv_inv]
      rw [this]
      exact_mod_cast hx.trans hKB
  · rintro ⟨K, φ, h1, h2, h3⟩
    have hK : (0 : ℝ) < K + 1 := by positivity
    have e1 : ∀ x y : FreeGroup ι ⧸ N, wordDist N x y = wordLength N (x⁻¹ * y⁻¹⁻¹) := by
      intro x y; rw [wordDist, inv_inv]
    have e2 : ∀ x y : FreeGroup ι ⧸ N,
        wordDist M (φ x⁻¹)⁻¹ (φ y⁻¹)⁻¹ = wordLength M (φ x⁻¹ * (φ y⁻¹)⁻¹) := by
      intro x y; rw [wordDist, inv_inv]
    refine ⟨fun x => (φ x⁻¹)⁻¹, K + 1, K + 1, by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)],
      hK.le, fun x y => ⟨?_, ?_⟩, fun y => ?_⟩
    · rw [e1, e2]
      have h : (wordLength N (x⁻¹ * y⁻¹⁻¹) : ℝ) ≤
          K * wordLength M (φ x⁻¹ * (φ y⁻¹)⁻¹) + K := by exact_mod_cast h2 x⁻¹ y⁻¹
      set a : ℝ := (wordLength N (x⁻¹ * y⁻¹⁻¹) : ℝ)
      set b : ℝ := (wordLength M (φ x⁻¹ * (φ y⁻¹)⁻¹) : ℝ)
      have hb : 0 ≤ b := Nat.cast_nonneg _
      have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
      rw [sub_le_iff_le_add, inv_mul_le_iff₀ hK]
      nlinarith
    · rw [e1, e2]
      have h : (wordLength M (φ x⁻¹ * (φ y⁻¹)⁻¹) : ℝ) ≤
          K * wordLength N (x⁻¹ * y⁻¹⁻¹) + K := by exact_mod_cast h1 x⁻¹ y⁻¹
      have ha : (0 : ℝ) ≤ wordLength N (x⁻¹ * y⁻¹⁻¹) := Nat.cast_nonneg _
      linarith
    · obtain ⟨x, hx⟩ := h3 y⁻¹
      refine ⟨x⁻¹, ?_⟩
      have : wordDist M (φ x⁻¹⁻¹)⁻¹ y = wordLength M (φ x * y⁻¹⁻¹) := by
        rw [wordDist, inv_inv, inv_inv, inv_inv]
      rw [this]
      have : (wordLength M (φ x * y⁻¹⁻¹) : ℝ) ≤ K := by exact_mod_cast hx
      linarith

/-- A bijection that is Lipschitz in both directions. -/
theorem BiLipschitzEquivalent.of_le (φ : FreeGroup ι ⧸ N ≃ FreeGroup κ ⧸ M) {K : ℕ}
    (h1 : ∀ x y, wordDist M (φ x) (φ y) ≤ K * wordDist N x y)
    (h2 : ∀ x y, wordDist N x y ≤ K * wordDist M (φ x) (φ y)) : BiLipschitzEquivalent N M := by
  have hK : (0 : ℝ) < K + 1 := by positivity
  have hK1 : (1 : ℝ) ≤ K + 1 := by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  refine ⟨φ, K + 1, hK1, fun x y => ⟨?_, ?_⟩⟩
  · have h : (wordDist N x y : ℝ) ≤ K * wordDist M (φ x) (φ y) := by exact_mod_cast h2 x y
    have h0 : (0 : ℝ) ≤ wordDist M (φ x) (φ y) := Nat.cast_nonneg _
    rw [inv_mul_le_iff₀ hK]
    linarith
  · have h : (wordDist M (φ x) (φ y) : ℝ) ≤ K * wordDist N x y := by exact_mod_cast h1 x y
    have h0 : (0 : ℝ) ≤ wordDist N x y := Nat.cast_nonneg _
    linarith

theorem BiLipschitzEquivalent.symm (h : BiLipschitzEquivalent N M) :
    BiLipschitzEquivalent M N := by
  obtain ⟨φ, A, hA, h⟩ := h
  have hA0 : 0 < A := by linarith
  refine ⟨φ.symm, A, hA, fun x y => ?_⟩
  have := h (φ.symm x) (φ.symm y)
  rw [φ.apply_symm_apply, φ.apply_symm_apply] at this
  exact ⟨(inv_mul_le_iff₀ hA0).2 this.2, (inv_mul_le_iff₀ hA0).1 this.1⟩

theorem BiLipschitzEquivalent.trans (h : BiLipschitzEquivalent N M)
    (h' : BiLipschitzEquivalent M P) : BiLipschitzEquivalent N P := by
  obtain ⟨φ, A, hA, h⟩ := h
  obtain ⟨ψ, B, hB, h'⟩ := h'
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  refine ⟨φ.trans ψ, B * A, one_le_mul_of_one_le_of_one_le hB hA, fun x y => ⟨?_, ?_⟩⟩
  · rw [mul_inv, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (h x y).1 (inv_pos.2 hB0).le).trans (h' _ _).1
  · rw [mul_assoc]
    exact (h' _ _).2.trans (mul_le_mul_of_nonneg_left (h x y).2 hB0.le)

theorem BiLipschitzEquivalent.quasiIsometric (h : BiLipschitzEquivalent N M) :
    QuasiIsometric N M := by
  obtain ⟨φ, A, hA, h⟩ := h
  refine ⟨φ, A, 0, hA, le_rfl, fun x y => ?_, fun y => ⟨φ.symm y, ?_⟩⟩
  · rw [sub_zero, add_zero]
    exact h x y
  · rw [φ.apply_symm_apply, wordDist_self, Nat.cast_zero]

end QuasiIsometric

end P0017
