module

public import Formalized.Common.SameFormula
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Matrix.Mul
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.ModelTheory.Algebra.Ring.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Statements on groups and on real closed fields that are given by the same formula

This file adds rules to the calculus of `Formalized.Common.SameFormula`. They concern

* groups whose multiplication is given by the same formula in both structures
  (`FirstOrder.Language.SameMul`): products, inverses, powers, finite products;
* two real closed fields, in the language of rings: the field operations, finite sums, rational
  constants, the order, matrices, and the invertible matrices.

The order of a real closed field is definable in the language of rings, since the squares are the
elements `x ≥ 0`.
-/

@[expose] public section

open Set

namespace FirstOrder.Language

/-! ### Groups -/

section Group

/-- The multiplications of the groups `G₁` and `G₂` are given by the same formula. -/
class SameMul (L : Language) (M₁ M₂ : Type*) [L.Structure M₁] [L.Structure M₂] (G₁ G₂ : Type*)
    [Mul G₁] [Mul G₂] [PairSort L M₁ M₂ G₁ G₂] : Prop where
  mul : SameMap L M₁ M₂ (fun p : G₁ × G₁ => p.1 * p.2) fun p : G₂ × G₂ => p.1 * p.2

variable {L : Language} {M₁ M₂ : Type*} [L.Structure M₁] [L.Structure M₂]
  {X₁ X₂ G₁ G₂ : Type*} [PairSort L M₁ M₂ X₁ X₂] [PairSort L M₁ M₂ G₁ G₂]
  [Group G₁] [Group G₂] [SameMul L M₁ M₂ G₁ G₂]

namespace SameMap

variable {f₁ g₁ : X₁ → G₁} {f₂ g₂ : X₂ → G₂}

theorem group_mul (hf : SameMap L M₁ M₂ f₁ f₂) (hg : SameMap L M₁ M₂ g₁ g₂) :
    SameMap L M₁ M₂ (fun x => f₁ x * g₁ x) fun x => f₂ x * g₂ x :=
  SameMul.mul.comp (hf.prodMk hg)

theorem group_one : SameMap L M₁ M₂ (fun _ : X₁ => (1 : G₁)) fun _ : X₂ => (1 : G₂) := by
  refine of_graph (SameFormula.congr (.eq (f₁ := fun p : X₁ × G₁ => p.2 * p.2)
    (g₁ := fun p : X₁ × G₁ => p.2) (f₂ := fun p : X₂ × G₂ => p.2 * p.2)
    (g₂ := fun p : X₂ × G₂ => p.2) (group_mul id.snd id.snd) id.snd) (fun p => ?_) fun p => ?_)
  all_goals rw [mul_eq_left, eq_comm]

theorem group_inv (hf : SameMap L M₁ M₂ f₁ f₂) :
    SameMap L M₁ M₂ (fun x => (f₁ x)⁻¹) fun x => (f₂ x)⁻¹ := by
  refine of_graph (SameFormula.congr (.eq (f₁ := fun p : X₁ × G₁ => f₁ p.1 * p.2)
    (g₁ := fun p : X₁ × G₁ => 1) (f₂ := fun p : X₂ × G₂ => f₂ p.1 * p.2)
    (g₂ := fun p : X₂ × G₂ => 1) (group_mul (hf.comp id.fst) id.snd) group_one)
    (fun p => ?_) fun p => ?_)
  all_goals exact mul_eq_one_iff_inv_eq

theorem group_pow (hf : SameMap L M₁ M₂ f₁ f₂) (m : ℕ) :
    SameMap L M₁ M₂ (fun x => f₁ x ^ m) fun x => f₂ x ^ m := by
  induction m with
  | zero =>
    simp only [pow_zero]
    exact group_one
  | succ m ih => simpa only [pow_succ] using group_mul ih hf

/-- Finite products. -/
theorem list_prod {N : ℕ} {f₁ : X₁ → Fin N → G₁} {f₂ : X₂ → Fin N → G₂}
    (hf : ∀ k, SameMap L M₁ M₂ (fun x => f₁ x k) fun x => f₂ x k) :
    SameMap L M₁ M₂ (fun x => (List.ofFn (f₁ x)).prod) fun x => (List.ofFn (f₂ x)).prod := by
  induction N with
  | zero => simpa only [List.ofFn_zero, List.prod_nil] using group_one
  | succ N ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    exact group_mul (hf 0) (ih fun k => hf k.succ)

end SameMap

theorem SameFormula.commute {f₁ g₁ : X₁ → G₁} {f₂ g₂ : X₂ → G₂} (hf : SameMap L M₁ M₂ f₁ f₂)
    (hg : SameMap L M₁ M₂ g₁ g₂) :
    SameFormula L M₁ M₂ (fun x => Commute (f₁ x) (g₁ x)) fun x => Commute (f₂ x) (g₂ x) :=
  .eq (hf.group_mul hg) (hg.group_mul hf)

end Group

/-! ### Real closed fields -/

section Field

/-- The equation of a rational number, with natural numbers as coefficients. -/
theorem den_mul_add_eq_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (r : ℚ)
    (y : K) : (r.den : K) * y + ((-r.num).toNat : K) = (r.num.toNat : K) ↔ (r : K) = y := by
  have h₁ : ((r.num.toNat : ℤ) : K) - (((-r.num).toNat : ℤ) : K) = (r.num : K) := by
    rw [← Int.cast_sub, Int.toNat_sub_toNat_neg]
  have h₂ : (r.den : K) ≠ 0 := Nat.cast_ne_zero.2 r.den_nz
  push_cast at h₁
  rw [Rat.cast_def, div_eq_iff h₂, ← h₁, ← eq_sub_iff_add_eq, eq_comm, mul_comm]

variable {K₁ K₂ : Type*} [Field K₁] [LinearOrder K₁] [IsStrictOrderedRing K₁] [Field K₂]
  [LinearOrder K₂] [IsStrictOrderedRing K₂] [Ring.CompatibleRing K₁] [Ring.CompatibleRing K₂]
  {X₁ X₂ : Type*} [PairSort Language.ring K₁ K₂ X₁ X₂]

namespace SameMap

variable {f₁ g₁ : X₁ → K₁} {f₂ g₂ : X₂ → K₂}

omit [LinearOrder K₁] [IsStrictOrderedRing K₁] [LinearOrder K₂] [IsStrictOrderedRing K₂] in
theorem add (hf : SameMap Language.ring K₁ K₂ f₁ f₂) (hg : SameMap Language.ring K₁ K₂ g₁ g₂) :
    SameMap Language.ring K₁ K₂ (fun x => f₁ x + g₁ x) fun x => f₂ x + g₂ x := by
  let t (i : (Unit ⊕ Unit) ⊕ Unit) : Language.ring.Term ((Unit ⊕ Unit) ⊕ Unit) := Term.var i
  have h : SameMap Language.ring K₁ K₂ (fun p : K₁ × K₁ => p.1 + p.2)
      fun p : K₂ × K₂ => p.1 + p.2 := by
    refine ⟨(t (.inl (.inl ())) + t (.inl (.inr ()))).equal (t (.inr ())), fun x y => ?_,
      fun x y => ?_⟩
    all_goals
      rw [Formula.realize_equal, Ring.realize_add]
      rfl
  exact h.comp (hf.prodMk hg)

omit [LinearOrder K₁] [IsStrictOrderedRing K₁] [LinearOrder K₂] [IsStrictOrderedRing K₂] in
theorem mul (hf : SameMap Language.ring K₁ K₂ f₁ f₂) (hg : SameMap Language.ring K₁ K₂ g₁ g₂) :
    SameMap Language.ring K₁ K₂ (fun x => f₁ x * g₁ x) fun x => f₂ x * g₂ x := by
  let t (i : (Unit ⊕ Unit) ⊕ Unit) : Language.ring.Term ((Unit ⊕ Unit) ⊕ Unit) := Term.var i
  have h : SameMap Language.ring K₁ K₂ (fun p : K₁ × K₁ => p.1 * p.2)
      fun p : K₂ × K₂ => p.1 * p.2 := by
    refine ⟨(t (.inl (.inl ())) * t (.inl (.inr ()))).equal (t (.inr ())), fun x y => ?_,
      fun x y => ?_⟩
    all_goals
      rw [Formula.realize_equal, Ring.realize_mul]
      rfl
  exact h.comp (hf.prodMk hg)

omit [LinearOrder K₁] [IsStrictOrderedRing K₁] [LinearOrder K₂] [IsStrictOrderedRing K₂] in
theorem zero : SameMap Language.ring K₁ K₂ (fun _ : X₁ => (0 : K₁)) fun _ : X₂ => (0 : K₂) :=
  ⟨(0 : Language.ring.Term _).equal (Term.var (.inr ())),
    fun x y => by
      rw [Formula.realize_equal, Ring.realize_zero]
      rfl,
    fun x y => by
      rw [Formula.realize_equal, Ring.realize_zero]
      rfl⟩

omit [LinearOrder K₁] [IsStrictOrderedRing K₁] [LinearOrder K₂] [IsStrictOrderedRing K₂] in
theorem one : SameMap Language.ring K₁ K₂ (fun _ : X₁ => (1 : K₁)) fun _ : X₂ => (1 : K₂) :=
  ⟨(1 : Language.ring.Term _).equal (Term.var (.inr ())),
    fun x y => by
      rw [Formula.realize_equal, Ring.realize_one]
      rfl,
    fun x y => by
      rw [Formula.realize_equal, Ring.realize_one]
      rfl⟩

omit [LinearOrder K₁] [IsStrictOrderedRing K₁] [LinearOrder K₂] [IsStrictOrderedRing K₂] in
theorem neg (hf : SameMap Language.ring K₁ K₂ f₁ f₂) :
    SameMap Language.ring K₁ K₂ (fun x => -f₁ x) fun x => -f₂ x := by
  refine of_graph (SameFormula.congr (.eq (f₁ := fun p : X₁ × K₁ => f₁ p.1 + p.2)
    (g₁ := fun p : X₁ × K₁ => 0) (f₂ := fun p : X₂ × K₂ => f₂ p.1 + p.2)
    (g₂ := fun p : X₂ × K₂ => 0) (add (hf.comp id.fst) id.snd) zero) (fun p => ?_) fun p => ?_)
  all_goals exact add_eq_zero_iff_neg_eq

omit [LinearOrder K₁] [IsStrictOrderedRing K₁] [LinearOrder K₂] [IsStrictOrderedRing K₂] in
theorem sub (hf : SameMap Language.ring K₁ K₂ f₁ f₂) (hg : SameMap Language.ring K₁ K₂ g₁ g₂) :
    SameMap Language.ring K₁ K₂ (fun x => f₁ x - g₁ x) fun x => f₂ x - g₂ x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

omit [LinearOrder K₁] [IsStrictOrderedRing K₁] [LinearOrder K₂] [IsStrictOrderedRing K₂] in
theorem sum {n : ℕ} {f₁ : Fin n → X₁ → K₁} {f₂ : Fin n → X₂ → K₂}
    (hf : ∀ i, SameMap Language.ring K₁ K₂ (f₁ i) (f₂ i)) :
    SameMap Language.ring K₁ K₂ (fun x => ∑ i, f₁ i x) fun x => ∑ i, f₂ i x := by
  induction n with
  | zero => simpa only [Fin.sum_univ_zero] using zero
  | succ n ih =>
    simp only [Fin.sum_univ_succ]
    exact (hf 0).add (ih fun i => hf i.succ)

omit [LinearOrder K₁] [IsStrictOrderedRing K₁] [LinearOrder K₂] [IsStrictOrderedRing K₂] in
theorem natCast (m : ℕ) :
    SameMap Language.ring K₁ K₂ (fun _ : X₁ => (m : K₁)) fun _ : X₂ => (m : K₂) := by
  induction m with
  | zero => simpa only [Nat.cast_zero] using zero
  | succ m ih => simpa only [Nat.cast_succ] using ih.add one

omit [LinearOrder K₁] [IsStrictOrderedRing K₁] [LinearOrder K₂] [IsStrictOrderedRing K₂] in
theorem pow (hf : SameMap Language.ring K₁ K₂ f₁ f₂) (m : ℕ) :
    SameMap Language.ring K₁ K₂ (fun x => f₁ x ^ m) fun x => f₂ x ^ m := by
  induction m with
  | zero => simpa only [pow_zero] using one
  | succ m ih => simpa only [pow_succ] using ih.mul hf

/-- Rational constants. -/
theorem ratCast (r : ℚ) :
    SameMap Language.ring K₁ K₂ (fun _ : X₁ => (r : K₁)) fun _ : X₂ => (r : K₂) :=
  of_graph (SameFormula.congr (.eq
    (f₁ := fun p : X₁ × K₁ => (r.den : K₁) * p.2 + ((-r.num).toNat : K₁))
    (g₁ := fun _ : X₁ × K₁ => (r.num.toNat : K₁))
    (f₂ := fun p : X₂ × K₂ => (r.den : K₂) * p.2 + ((-r.num).toNat : K₂))
    (g₂ := fun _ : X₂ × K₂ => (r.num.toNat : K₂)) (((natCast _).mul id.snd).add (natCast _))
    (natCast _)) (fun _ => den_mul_add_eq_iff r _) fun _ => den_mul_add_eq_iff r _)

end SameMap

namespace SameFormula

variable [IsRealClosed K₁] [IsRealClosed K₂] {f₁ g₁ : X₁ → K₁} {f₂ g₂ : X₂ → K₂}

/-- The order of a real closed field is defined by squares. -/
theorem le (hf : SameMap Language.ring K₁ K₂ f₁ f₂) (hg : SameMap Language.ring K₁ K₂ g₁ g₂) :
    SameFormula Language.ring K₁ K₂ (fun x => f₁ x ≤ g₁ x) fun x => f₂ x ≤ g₂ x := by
  refine (SameFormula.exists (P₁ := fun x (z : K₁) => g₁ x - f₁ x = z * z)
    (P₂ := fun x (z : K₂) => g₂ x - f₂ x = z * z) (.eq
      ((hg.comp SameMap.id.fst).sub (hf.comp SameMap.id.fst))
      (SameMap.id.snd.mul SameMap.id.snd))).congr (fun x => ?_) fun x => ?_
  all_goals
    rw [← sub_nonneg, IsRealClosed.nonneg_iff_isSquare]
    rfl

theorem lt (hf : SameMap Language.ring K₁ K₂ f₁ f₂) (hg : SameMap Language.ring K₁ K₂ g₁ g₂) :
    SameFormula Language.ring K₁ K₂ (fun x => f₁ x < g₁ x) fun x => f₂ x < g₂ x :=
  (le hg hf).not.congr (fun _ => not_le) fun _ => not_le

end SameFormula

/-! ### Matrices -/

open scoped Matrix

instance PairSort.matrix {n m : ℕ} : PairSort Language.ring K₁ K₂ (Matrix (Fin n) (Fin m) K₁)
    (Matrix (Fin n) (Fin m) K₂) :=
  inferInstanceAs (PairSort Language.ring K₁ K₂ (Fin n → Fin m → K₁) (Fin n → Fin m → K₂))

namespace SameMap

variable {n m k : ℕ}

omit [LinearOrder K₁] [IsStrictOrderedRing K₁] [LinearOrder K₂] [IsStrictOrderedRing K₂] in
theorem entry {A₁ : X₁ → Matrix (Fin n) (Fin m) K₁} {A₂ : X₂ → Matrix (Fin n) (Fin m) K₂}
    (h : SameMap Language.ring K₁ K₂ A₁ A₂) (i : Fin n) (j : Fin m) :
    SameMap Language.ring K₁ K₂ (fun x => A₁ x i j) fun x => A₂ x i j :=
  apply (I := Fin m) (apply (I := Fin n) (Y₁ := Fin m → K₁) (Y₂ := Fin m → K₂) h i) j

omit [LinearOrder K₁] [IsStrictOrderedRing K₁] [LinearOrder K₂] [IsStrictOrderedRing K₂] in
theorem matrix {A₁ : X₁ → Matrix (Fin n) (Fin m) K₁} {A₂ : X₂ → Matrix (Fin n) (Fin m) K₂}
    (h : ∀ i j, SameMap Language.ring K₁ K₂ (fun x => A₁ x i j) fun x => A₂ x i j) :
    SameMap Language.ring K₁ K₂ A₁ A₂ :=
  pi (I := Fin n) (Y₁ := Fin m → K₁) (Y₂ := Fin m → K₂) fun i => pi (I := Fin m) fun j => h i j

omit [LinearOrder K₁] [IsStrictOrderedRing K₁] [LinearOrder K₂] [IsStrictOrderedRing K₂] in
theorem matrix_mul {A₁ : X₁ → Matrix (Fin n) (Fin m) K₁} {A₂ : X₂ → Matrix (Fin n) (Fin m) K₂}
    {B₁ : X₁ → Matrix (Fin m) (Fin k) K₁} {B₂ : X₂ → Matrix (Fin m) (Fin k) K₂}
    (hA : SameMap Language.ring K₁ K₂ A₁ A₂) (hB : SameMap Language.ring K₁ K₂ B₁ B₂) :
    SameMap Language.ring K₁ K₂ (fun x => A₁ x * B₁ x) fun x => A₂ x * B₂ x := by
  refine matrix fun i j => ?_
  simp only [Matrix.mul_apply]
  exact sum fun l => (hA.entry i l).mul (hB.entry l j)

omit [LinearOrder K₁] [IsStrictOrderedRing K₁] [LinearOrder K₂] [IsStrictOrderedRing K₂] in
theorem matrix_sub {A₁ B₁ : X₁ → Matrix (Fin n) (Fin m) K₁} {A₂ B₂ : X₂ → Matrix (Fin n) (Fin m) K₂}
    (hA : SameMap Language.ring K₁ K₂ A₁ A₂) (hB : SameMap Language.ring K₁ K₂ B₁ B₂) :
    SameMap Language.ring K₁ K₂ (fun x => A₁ x - B₁ x) fun x => A₂ x - B₂ x :=
  matrix fun i j => (hA.entry i j).sub (hB.entry i j)

omit [LinearOrder K₁] [IsStrictOrderedRing K₁] [LinearOrder K₂] [IsStrictOrderedRing K₂] in
theorem matrix_one :
    SameMap Language.ring K₁ K₂ (fun _ : X₁ => (1 : Matrix (Fin n) (Fin n) K₁))
      fun _ : X₂ => (1 : Matrix (Fin n) (Fin n) K₂) := by
  refine matrix fun i j => ?_
  by_cases h : i = j
  · subst h
    simp only [Matrix.one_apply_eq]
    exact one
  · simp only [Matrix.one_apply_ne h]
    exact zero

omit [LinearOrder K₁] [IsStrictOrderedRing K₁] [LinearOrder K₂] [IsStrictOrderedRing K₂] in
theorem dotProduct {v₁ w₁ : X₁ → Fin n → K₁} {v₂ w₂ : X₂ → Fin n → K₂}
    (hv : SameMap Language.ring K₁ K₂ v₁ v₂) (hw : SameMap Language.ring K₁ K₂ w₁ w₂) :
    SameMap Language.ring K₁ K₂ (fun x => v₁ x ⬝ᵥ w₁ x) fun x => v₂ x ⬝ᵥ w₂ x := by
  simp only [_root_.dotProduct]
  exact sum fun i => (hv.apply i).mul (hw.apply i)

omit [LinearOrder K₁] [IsStrictOrderedRing K₁] [LinearOrder K₂] [IsStrictOrderedRing K₂] in
theorem mulVec {A₁ : X₁ → Matrix (Fin n) (Fin m) K₁} {A₂ : X₂ → Matrix (Fin n) (Fin m) K₂}
    {v₁ : X₁ → Fin m → K₁} {v₂ : X₂ → Fin m → K₂}
    (hA : SameMap Language.ring K₁ K₂ A₁ A₂) (hv : SameMap Language.ring K₁ K₂ v₁ v₂) :
    SameMap Language.ring K₁ K₂ (fun x => A₁ x *ᵥ v₁ x) fun x => A₂ x *ᵥ v₂ x := by
  refine pi fun i => ?_
  simp only [Matrix.mulVec, _root_.dotProduct]
  exact sum fun j => (hA.entry i j).mul (hv.apply j)

omit [LinearOrder K₁] [IsStrictOrderedRing K₁] [LinearOrder K₂] [IsStrictOrderedRing K₂] in
theorem vec_sub {v₁ w₁ : X₁ → Fin n → K₁} {v₂ w₂ : X₂ → Fin n → K₂}
    (hv : SameMap Language.ring K₁ K₂ v₁ v₂) (hw : SameMap Language.ring K₁ K₂ w₁ w₂) :
    SameMap Language.ring K₁ K₂ (fun x => v₁ x - w₁ x) fun x => v₂ x - w₂ x :=
  pi fun i => (hv.apply i).sub (hw.apply i)

omit [LinearOrder K₁] [IsStrictOrderedRing K₁] [LinearOrder K₂] [IsStrictOrderedRing K₂] in
theorem vec_neg {v₁ : X₁ → Fin n → K₁} {v₂ : X₂ → Fin n → K₂}
    (hv : SameMap Language.ring K₁ K₂ v₁ v₂) :
    SameMap Language.ring K₁ K₂ (fun x => -v₁ x) fun x => -v₂ x :=
  pi fun i => (hv.apply i).neg

omit [LinearOrder K₁] [IsStrictOrderedRing K₁] [LinearOrder K₂] [IsStrictOrderedRing K₂] in
theorem trace {A₁ : X₁ → Matrix (Fin n) (Fin n) K₁} {A₂ : X₂ → Matrix (Fin n) (Fin n) K₂}
    (hA : SameMap Language.ring K₁ K₂ A₁ A₂) :
    SameMap Language.ring K₁ K₂ (fun x => (A₁ x).trace) fun x => (A₂ x).trace := by
  simp only [Matrix.trace, Matrix.diag_apply]
  exact sum fun i => hA.entry i i

end SameMap

/-- The invertible matrices, with the entries of the matrix and of its inverse as coordinates. -/
instance PairSort.units {n : ℕ} : PairSort Language.ring K₁ K₂ (Matrix (Fin n) (Fin n) K₁)ˣ
    (Matrix (Fin n) (Fin n) K₂)ˣ where
  ι := ι Language.ring K₁ K₂ (Matrix (Fin n) (Fin n) K₁ × Matrix (Fin n) (Fin n) K₁)
    (Matrix (Fin n) (Fin n) K₂ × Matrix (Fin n) (Fin n) K₂)
  coord₁ g := coord₁ (L := Language.ring) (M₂ := K₂)
    (X₂ := Matrix (Fin n) (Fin n) K₂ × Matrix (Fin n) (Fin n) K₂) (g.1, g.2)
  coord₂ g := coord₂ (L := Language.ring) (M₁ := K₁)
    (X₁ := Matrix (Fin n) (Fin n) K₁ × Matrix (Fin n) (Fin n) K₁) (g.1, g.2)
  injective₁ g h hgh := Units.ext (congrArg Prod.fst (injective₁ hgh))
  injective₂ g h hgh := Units.ext (congrArg Prod.fst (injective₂ hgh))
  exists_range := by
    have h : SameFormula Language.ring K₁ K₂
        (fun p : Matrix (Fin n) (Fin n) K₁ × Matrix (Fin n) (Fin n) K₁ =>
          p.1 * p.2 = 1 ∧ p.2 * p.1 = 1)
        (fun p : Matrix (Fin n) (Fin n) K₂ × Matrix (Fin n) (Fin n) K₂ =>
          p.1 * p.2 = 1 ∧ p.2 * p.1 = 1) :=
      .and (.eq (.matrix_mul SameMap.id.fst SameMap.id.snd) .matrix_one)
        (.eq (.matrix_mul SameMap.id.snd SameMap.id.fst) .matrix_one)
    obtain ⟨φ, hφ₁, hφ₂⟩ := h
    obtain ⟨ρ, hρ₁, hρ₂⟩ := exists_range (L := Language.ring) (M₁ := K₁) (M₂ := K₂)
      (X₁ := Matrix (Fin n) (Fin n) K₁ × Matrix (Fin n) (Fin n) K₁)
      (X₂ := Matrix (Fin n) (Fin n) K₂ × Matrix (Fin n) (Fin n) K₂)
    refine ⟨ρ ⊓ φ, fun v => ?_, fun v => ?_⟩
    · rw [Formula.realize_inf, hρ₁]
      constructor
      · rintro ⟨⟨p, rfl⟩, hp⟩
        obtain ⟨h₁, h₂⟩ := (hφ₁ p).1 hp
        exact ⟨⟨p.1, p.2, h₁, h₂⟩, rfl⟩
      · rintro ⟨g, rfl⟩
        exact ⟨⟨_, rfl⟩, (hφ₁ _).2 ⟨g.3, g.4⟩⟩
    · rw [Formula.realize_inf, hρ₂]
      constructor
      · rintro ⟨⟨p, rfl⟩, hp⟩
        obtain ⟨h₁, h₂⟩ := (hφ₂ p).1 hp
        exact ⟨⟨p.1, p.2, h₁, h₂⟩, rfl⟩
      · rintro ⟨g, rfl⟩
        exact ⟨⟨_, rfl⟩, (hφ₂ _).2 ⟨g.3, g.4⟩⟩

omit [LinearOrder K₁] [IsStrictOrderedRing K₁] [LinearOrder K₂] [IsStrictOrderedRing K₂] in
theorem SameMap.units_val {n : ℕ} {g₁ : X₁ → (Matrix (Fin n) (Fin n) K₁)ˣ}
    {g₂ : X₂ → (Matrix (Fin n) (Fin n) K₂)ˣ} (h : SameMap Language.ring K₁ K₂ g₁ g₂) :
    SameMap Language.ring K₁ K₂ (fun x => (g₁ x : Matrix (Fin n) (Fin n) K₁))
      fun x => (g₂ x : Matrix (Fin n) (Fin n) K₂) :=
  (of_coord (f₁ := fun g : (Matrix (Fin n) (Fin n) K₁)ˣ => (g : Matrix (Fin n) (Fin n) K₁))
    (f₂ := fun g : (Matrix (Fin n) (Fin n) K₂)ˣ => (g : Matrix (Fin n) (Fin n) K₂)) Sum.inl
      (fun _ _ => rfl) fun _ _ => rfl).comp h

omit [LinearOrder K₁] [IsStrictOrderedRing K₁] [LinearOrder K₂] [IsStrictOrderedRing K₂] in
instance {n : ℕ} : SameMul Language.ring K₁ K₂ (Matrix (Fin n) (Fin n) K₁)ˣ
    (Matrix (Fin n) (Fin n) K₂)ˣ where
  mul := .of_graph (SameFormula.congr (.eq (.matrix_mul SameMap.id.fst.fst.units_val
    SameMap.id.fst.snd.units_val) SameMap.id.snd.units_val) (fun _ => by
      rw [Units.ext_iff, Units.val_mul]) fun _ => by rw [Units.ext_iff, Units.val_mul])

end Field

macro_rules
  | `(tactic| same_formula_step) => `(tactic| first
    | exact SameMap.group_one
    | apply SameMap.group_mul
    | apply SameMap.group_inv
    | apply SameMap.group_pow
    | (apply SameMap.list_prod; intro)
    | apply SameFormula.commute
    | exact SameMap.zero
    | exact SameMap.one
    | exact SameMap.ratCast _
    | exact SameMap.natCast _
    | apply SameMap.add
    | apply SameMap.mul
    | apply SameMap.neg
    | apply SameMap.sub
    | apply SameMap.pow
    | (apply SameMap.sum; intro)
    | apply SameFormula.le
    | apply SameFormula.lt
    | exact SameMap.matrix_one
    | apply SameMap.matrix_mul
    | apply SameMap.matrix_sub
    | apply SameMap.dotProduct
    | apply SameMap.mulVec
    | apply SameMap.vec_sub
    | apply SameMap.vec_neg
    | apply SameMap.trace
    | apply SameMap.units_val)

end FirstOrder.Language
