/-
Copyright (c) 2026 clareLab. Released under the MIT licence as described in the file LICENSE of
the folder Formalized/Vendor/ClareLabMath.

Copied from math (https://github.com/clareLab/math), commit 5b9b74b10407,
file batches/B0177/B0177/Statements/Main.lean.
Changed: the names of the imports; only the basic definitions are kept.
-/
module

public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

namespace B0177

universe u v

abbrev RM (R : Type u) (m n : ℕ) := Matrix (Fin m) (Fin n) R

section Blocks

variable {R : Type u} [Zero R]

def directSum {m n s t : ℕ} (A : RM R m n) (B : RM R s t) : RM R (m + s) (n + t) :=
  (Matrix.fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

def upperTriangular {m n s t : ℕ} (A : RM R m n) (C : RM R m t) (B : RM R s t) :
    RM R (m + s) (n + t) :=
  (Matrix.fromBlocks A C 0 B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

end Blocks

structure SylvesterRank (R : Type u) [Ring R] where
  rank : ∀ {m n : ℕ}, RM R m n → ℝ
  rank_nonneg : ∀ {m n : ℕ} (A : RM R m n), 0 ≤ rank A
  rank_zero : ∀ m n : ℕ, rank (0 : RM R m n) = 0
  rank_one : rank (1 : RM R 1 1) = 1
  rank_mul_le_left : ∀ {l m n : ℕ} (A : RM R l m) (B : RM R m n), rank (A * B) ≤ rank A
  rank_mul_le_right : ∀ {l m n : ℕ} (A : RM R l m) (B : RM R m n), rank (A * B) ≤ rank B
  rank_directSum : ∀ {m n s t : ℕ} (A : RM R m n) (B : RM R s t),
    rank (directSum A B) = rank A + rank B
  le_rank_upperTriangular : ∀ {m n s t : ℕ} (A : RM R m n) (C : RM R m t) (B : RM R s t),
    rank A + rank B ≤ rank (upperTriangular A C B)

def IsVonNeumannRegular (R : Type u) [Ring R] : Prop :=
  ∀ a : R, ∃ b : R, a * b * a = a

namespace SylvesterRank

variable {R : Type u} [Ring R]

instance : Preorder (SylvesterRank R) where
  le s t := ∀ (m n : ℕ) (A : RM R m n), s.rank A ≤ t.rank A
  le_refl s _ _ _ := le_rfl
  le_trans _ _ _ hst htw m n A := (hst m n A).trans (htw m n A)

def rankOf (r : SylvesterRank R) (a : R) : ℝ :=
  r.rank (Matrix.of fun _ _ => a : RM R 1 1)

def IsFaithful (r : SylvesterRank R) : Prop :=
  ∀ {m n : ℕ} (A : RM R m n), r.rank A = 0 → A = 0

def InducedBy {U : Type v} [Ring U] (r : SylvesterRank R) (f : R →+* U)
    (s : SylvesterRank U) : Prop :=
  ∀ {m n : ℕ} (A : RM R m n), s.rank (A.map f) = r.rank A

end SylvesterRank

end B0177
