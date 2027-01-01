module

public import Mathlib.Algebra.Order.Group.Unbundled.Int
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Topology.Constructions
import Mathlib.Topology.Instances.Nat

/-!
# Sequences for the relation of bounded difference

On the product of the sets `{0, …, i}`, `i = 0, 1, 2, …`, two points `x` and `y` are related if the
numbers `|x i - y i|` are bounded. We attach to every point `x` a sequence `coordSeq x` of natural
numbers that depends continuously on `x`. Points with a bounded difference get sequences with a
bounded difference. If the difference of `x` and `y` is not bounded, then on some infinite set of
indices `coordSeq x` is bounded and `coordSeq y` is not. So here the sequences of
`Formalized.P0017.Reduction` have a simple explicit form: if the number `j` codes the pair `(i, c)`,
then `coordSeq x j = 1 + |x i - c|`.

## Main definition

* `P0017.coordSeq`.

## Main results

* `P0017.coordSeq_le`, `P0017.coordSeq_le_add`, `P0017.exists_coordSeq`,
  `P0017.continuous_coordSeq`.
-/

@[expose] public section

namespace P0017

/-- If `j` codes the pair `(i, c)`, then `coordSeq x j = 1 + |x i - c|`. -/
def coordSeq (x : (i : ℕ) → Fin (i + 1)) (j : ℕ) : ℕ :=
  1 + (((x j.unpair.1 : ℕ) : ℤ) - j.unpair.2).natAbs

theorem coordSeq_pair (x : (i : ℕ) → Fin (i + 1)) (i c : ℕ) :
    coordSeq x (Nat.pair i c) = 1 + (((x i : ℕ) : ℤ) - c).natAbs := by
  have h : ∀ k, k = i → (x k : ℕ) = x i := by rintro _ rfl; rfl
  rw [coordSeq, h _ (by rw [Nat.unpair_pair]), Nat.unpair_pair]

theorem coordSeq_le (x : (i : ℕ) → Fin (i + 1)) (j : ℕ) : coordSeq x j ≤ j + 1 := by
  have h1 := (x j.unpair.1).is_lt
  have h2 := j.unpair_left_le
  have h3 := j.unpair_right_le
  unfold coordSeq
  omega

theorem coordSeq_le_add {x y : (i : ℕ) → Fin (i + 1)} {D : ℕ}
    (h : ∀ i, |((x i : ℕ) : ℤ) - (y i : ℕ)| ≤ D) (j : ℕ) : coordSeq x j ≤ coordSeq y j + D := by
  have h1 := abs_le.1 (h j.unpair.1)
  unfold coordSeq
  omega

/-- If the difference of `x` and `y` is not bounded, then `coordSeq x` is bounded and `coordSeq y`
is not bounded on some infinite set of indices. -/
theorem exists_coordSeq {x y : (i : ℕ) → Fin (i + 1)}
    (h : ¬ ∃ D : ℕ, ∀ i, |((x i : ℕ) : ℤ) - (y i : ℕ)| ≤ D) (M : ℕ) :
    ∃ j ≥ M, coordSeq x j ≤ 1 ∧ M ≤ coordSeq y j := by
  have h1 : ∃ i, ¬ |((x i : ℕ) : ℤ) - (y i : ℕ)| ≤ M := by
    by_contra h2
    exact h ⟨M, fun i => not_not.1 fun h3 => h2 ⟨i, h3⟩⟩
  obtain ⟨i, hi⟩ := h1
  have h2 := (x i).is_lt
  have h3 := (y i).is_lt
  have h4 := Nat.left_le_pair i (x i)
  rw [abs_le] at hi
  refine ⟨Nat.pair i (x i), by omega, ?_, ?_⟩
  · rw [coordSeq_pair]
    omega
  · rw [coordSeq_pair]
    omega

theorem continuous_coordSeq (j : ℕ) : Continuous fun x => coordSeq x j :=
  (continuous_of_discreteTopology
    (f := fun c : Fin (j.unpair.1 + 1) => 1 + (((c : ℕ) : ℤ) - j.unpair.2).natAbs)).comp
    (continuous_apply j.unpair.1)

end P0017
