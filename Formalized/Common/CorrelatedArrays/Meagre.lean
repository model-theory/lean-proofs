module

public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Nat.Pairing
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Baire.BaireMeasurable
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.ClopenBox
public import Mathlib.Topology.Metrizable.CompletelyMetrizable

/-!
# Arrays that are correlated along their common rows, and a meagre relation

This file contains the main lemma for the construction of a family of sets of natural numbers. The
family itself is constructed in `Formalized.Common.CorrelatedArrays.Family`.

## The arrays

A *mask* is a sequence of zeros and ones that is constant from some place on. Its *limit* is this
constant value. A *point* is a pair `y = (i, a)` of a sequence `i` of zeros and ones and of a
sequence `a 0, a 1, …` of masks. Let `C 0, C 1, …` be clopen sets of sequences of zeros and ones,
such that every clopen set occurs infinitely often, and let `t 0, t 1, …` be any sequences of zeros
and ones. The *array* of the point `y` has the following rows. If `i ∈ C s`, then the row `s` is the
sum `t s + a s`, modulo two, and we say that the row `s` belongs to the array. Otherwise the row `s`
is `0`.

* Suppose that the row `s` belongs to the arrays of the points `(i, a)` and `(i', a')`. Then the sum
  of these two rows is `a s + a' s`. It does not depend on `t s`, and it is constant from some place
  on.
* If the sequences `i₀, …, iₙ` are different, then infinitely many rows belong to the arrays of `i₀`
  and `i₁` and to none of the others, because there is a clopen set that contains `i₀` and `i₁` and
  none of the others.

## The main lemma

Let `f` and `h` be Borel functions of the arrays of the points `y₀, …, yₙ₊₁`, with sets of natural
numbers as values, such that `f` does not depend on `y₁`, and `h` does not depend on `y₀`. Consider
the following relation between `t` and the points: for every row `s` that belongs to the arrays of
`y₀` and of `y₁`, the sum of the two values, at the place `s` and modulo two, is the limit of
`a₀ s + a₁ s`. The main lemma says that this relation is meagre
(`CorrelatedArrays.isMeagre_setOf_forall`).

**The proof.** Suppose that it is not meagre. Then the relation is true almost everywhere on a
nonempty open set. We can take an open set that mentions only finitely many rows. So there is a row
`s₀` that is not mentioned and that belongs to the arrays of `y₀` and `y₁` and to none of the
others. Let `δ` be the sequence that is `0` at the places `k < m` and `1` from `m` on. We add `δ` to
`t s₀` and to the mask `a₁ s₀`. The arrays of `y₁, …, yₙ₊₁` remain the same, and so does the value
of `h`. But the limit of `a₁ s₀` changes. So the value of `f` at the place `s₀` changes as well.
Since `f` does not depend on `y₁`, this means that the value of `f` at the place `s₀` changes if we
add `δ` to the row `t s₀` only. This is true almost everywhere on the open set, and for every `m`.
On the other hand, the value of `f` at the place `s₀` has the property of Baire, so it is constant
almost everywhere on a smaller open set. If `m` is large enough, then there is a point of this set
at which we stay in the set when we add `δ`. This is a contradiction.

For this argument the rows are collected: the coordinates of `t` and of the masks that belong to the
same row are put together (`CorrelatedArrays.Rows`).

The arrays and the comparison of two changes, with the sequence `δ`, come from E. Glazer, *Two
counterexamples to Scott's problem*, version 3 (2026), Section 3. There the points are generic in
the sense of forcing. The idea to use Baire category here is in E. Glazer, *A Scott set consisting
of all the reals of L(X)*, research note, version 1 (2026), Lemma 4. In this note the theorem of
Kuratowski and Ulam fixes everything outside of the row `s₀` first.
-/

@[expose] public section

open Set Filter Topology

namespace CorrelatedArrays

/-! ### Masks -/

/-- A **mask** is a pair `(u, b)` of a finite set of natural numbers and a bit. It stands for the
sequence of zeros and ones that we get from the characteristic function of `u` by adding the
constant `b`, modulo two. These are the sequences that are constant from some place on, and `b` is
the constant value. The set of all masks has the discrete topology. -/
def Mask : Type := Finset ℕ × Bool

namespace Mask

instance : Countable Mask := inferInstanceAs (Countable (Finset ℕ × Bool))

instance : Nonempty Mask := ⟨(∅, false)⟩

instance : TopologicalSpace Mask := ⊥

instance : DiscreteTopology Mask := ⟨rfl⟩

/-- The sequence of a mask. -/
def val (a : Mask) (k : ℕ) : Bool := xor (decide (k ∈ a.1)) a.2

/-- The value that the sequence of a mask has from some place on. -/
def lim (a : Mask) : Bool := a.2

theorem eventually_val_eq (a : Mask) : ∀ᶠ k in atTop, a.val k = a.lim := by
  filter_upwards [eventually_gt_atTop (a.1.sup id)] with k hk
  have h : k ∉ a.1 := fun h => absurd (Finset.le_sup (f := id) h) (not_le.2 hk)
  simp [val, lim, h]

/-- The mask whose sequence is `a + δ`, modulo two, where `δ` is `0` at the places `k < m` and `1`
at all others. -/
def shift (m : ℕ) (a : Mask) : Mask := (symmDiff a.1 (Finset.range m), !a.2)

theorem val_shift (m : ℕ) (a : Mask) (k : ℕ) :
    (a.shift m).val k = xor (a.val k) (decide (m ≤ k)) := by
  by_cases h : k ∈ a.1 <;> by_cases h' : m ≤ k <;> rcases a.2.eq_false_or_eq_true with hb | hb <;>
    simp [val, shift, Finset.mem_symmDiff, h, h', hb, not_lt.2, not_le.1]

@[simp]
theorem lim_shift (m : ℕ) (a : Mask) : (a.shift m).lim = !a.lim := rfl

theorem shift_shift (m : ℕ) (a : Mask) : (a.shift m).shift m = a :=
  Prod.ext (symmDiff_symmDiff_cancel_right _ _) (Bool.not_not _)

end Mask

/-- The sequence `x + δ`, modulo two, where `δ` is `0` at the places `k < m` and `1` at all
others. -/
def shift (m : ℕ) (x : ℕ → Bool) : ℕ → Bool := fun k => xor (x k) (decide (m ≤ k))

theorem shift_shift (m : ℕ) (x : ℕ → Bool) : shift m (shift m x) = x := by
  funext k
  simp [shift]

theorem continuous_shift (m : ℕ) : Continuous (shift m) := by
  refine continuous_pi fun k => ?_
  exact (continuous_of_discreteTopology (f := fun b : Bool => xor b (decide (m ≤ k)))).comp
    (continuous_apply k)

/-- If `m` is large, then `x + δ` is near to `x`. -/
theorem tendsto_shift (x : ℕ → Bool) : Tendsto (fun m => shift m x) atTop (𝓝 x) := by
  refine tendsto_pi_nhds.2 fun k => ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop k] with m hm
  simp [shift, not_le.2 hm]

/-! ### Arrays -/

/-- A sequence `C` of sets of sequences of zeros and ones is **rich** if it consists of clopen sets,
and every clopen set occurs infinitely often. -/
structure IsRich (C : ℕ → Set (ℕ → Bool)) : Prop where
  isClopen : ∀ s, IsClopen (C s)
  infinite : ∀ K, IsClopen K → {s | C s = K}.Infinite

/-- There are only countably many clopen sets of sequences, and so there is a rich sequence. -/
theorem exists_isRich : ∃ C : ℕ → Set (ℕ → Bool), IsRich C := by
  have : Countable (TopologicalSpace.Clopens (ℕ → Bool)) :=
    TopologicalSpace.Clopens.countable_iff_secondCountable.2 inferInstance
  obtain ⟨f, hf⟩ := exists_surjective_nat (TopologicalSpace.Clopens (ℕ → Bool) × ℕ)
  refine ⟨fun s => (f s).1, fun s => (f s).1.isClopen, fun K hK => ?_⟩
  choose g hg using hf
  refine (Set.infinite_range_of_injective (f := fun m => g (⟨K, hK⟩, m)) fun m m' h => ?_).mono ?_
  · have := congrArg f h
    rw [hg, hg] at this
    exact congrArg Prod.snd this
  · rintro _ ⟨m, rfl⟩
    exact congrArg (fun p => (p.1 : Set (ℕ → Bool))) (hg _)

variable {C : ℕ → Set (ℕ → Bool)}

/-- A **point** `(i, a)` consists of a sequence `i` of zeros and ones and of a sequence of masks. -/
abbrev Point : Type := (ℕ → Bool) × (ℕ → Mask)

/-- The row `s` of the array that belongs to the sequence `t` of rows and to the point `y = (i, a)`:
if `i ∈ C s`, then it is the sum, modulo two, of the row `s` of `t` and of the sequence of the mask
`a s`. Otherwise it is `0`. The array is given by the relation that the value is `1`. -/
def row (C : ℕ → Set (ℕ → Bool)) (t : ℕ → ℕ → Bool) (y : Point) (s k : ℕ) : Prop :=
  y.1 ∈ C s ∧ xor (t s k) ((y.2 s).val k) = true

/-- A set of natural numbers that codes the array of the point `y = (i, a)` and the set of all `s`
with `i ∈ C s`. -/
def code (C : ℕ → Set (ℕ → Bool)) (t : ℕ → ℕ → Bool) (y : Point) : Set ℕ :=
  {n | (∃ s, n = 2 * s ∧ y.1 ∈ C s) ∨ ∃ s k, n = 2 * Nat.pair s k + 1 ∧ row C t y s k}

theorem two_mul_mem_code {t : ℕ → ℕ → Bool} {y : Point} {s : ℕ} :
    2 * s ∈ code C t y ↔ y.1 ∈ C s := by
  refine ⟨?_, fun h => .inl ⟨s, rfl, h⟩⟩
  rintro (⟨s', h, h'⟩ | ⟨s', k, h, -⟩)
  · obtain rfl : s = s' := by omega
    exact h'
  · omega

theorem two_mul_pair_add_one_mem_code {t : ℕ → ℕ → Bool} {y : Point} {s k : ℕ} :
    2 * Nat.pair s k + 1 ∈ code C t y ↔ row C t y s k := by
  refine ⟨?_, fun h => .inr ⟨s, k, rfl, h⟩⟩
  rintro (⟨s', h, -⟩ | ⟨s', k', h, h'⟩)
  · omega
  · obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.1 (show Nat.pair s k = Nat.pair s' k' by omega)
    exact h'

theorem code_congr {t t' : ℕ → ℕ → Bool} {y y' : Point} (h : y.1 = y'.1)
    (h' : ∀ s k, row C t y s k ↔ row C t' y' s k) : code C t y = code C t' y' := by
  simp only [code, h, h']

/-- Whether a number belongs to the code of the array depends continuously on `t` and on the
point. -/
theorem isClopen_setOf_mem_code (hC : IsRich C) {X : Type*} [TopologicalSpace X]
    {t : X → ℕ → ℕ → Bool} {y : X → Point} (ht : Continuous t) (hy : Continuous y) (n : ℕ) :
    IsClopen {x | n ∈ code C (t x) (y x)} := by
  have h (s : ℕ) : IsClopen {x | (y x).1 ∈ C s} :=
    (hC.isClopen s).preimage (continuous_fst.comp hy)
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · simpa only [two_mul_mem_code] using h m
  · obtain ⟨⟨s, k⟩, rfl⟩ := Nat.pairEquiv.surjective m
    simp only [Nat.pairEquiv_apply, Function.uncurry_apply_pair, two_mul_pair_add_one_mem_code, row]
    have h1 : Continuous fun x => t x s k :=
      (continuous_apply k).comp ((continuous_apply s).comp ht)
    have h2 : Continuous fun x => ((y x).2 s).val k :=
      (continuous_of_discreteTopology (f := fun a : Mask => a.val k)).comp
        ((continuous_apply s).comp (continuous_snd.comp hy))
    have h3 : Continuous fun x => xor (t x s k) (((y x).2 s).val k) :=
      (continuous_of_discreteTopology (f := fun p : Bool × Bool => xor p.1 p.2)).comp
        (h1.prodMk h2)
    exact (h s).inter ((isClopen_discrete {true}).preimage h3)

/-- The code of the array is a Borel function. -/
theorem measurable_code (hC : IsRich C) {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {t : X → ℕ → ℕ → Bool} {y : X → Point} (ht : Continuous t)
    (hy : Continuous y) : Measurable fun x => code C (t x) (y x) :=
  measurable_set_iff.2 fun n => measurableSet_setOfPred.1
    (isClopen_setOf_mem_code hC ht hy n).isOpen.measurableSet

/-! ### Points whose rows are collected -/

/-- A sequence of rows and `n` points, where the coordinates are arranged in another way: first the
`n` sequences of the points, and then for every number `s` the row `s` and the masks of all `n`
points at the place `s`. -/
abbrev Rows (n : ℕ) : Type := (Fin n → ℕ → Bool) × (ℕ → (ℕ → Bool) × (Fin n → Mask))

namespace Rows

variable {n : ℕ}

/-- The sequence of rows. -/
def col (q : Rows n) (s : ℕ) : ℕ → Bool := (q.2 s).1

/-- The points. -/
def point (q : Rows n) (k : Fin n) : Point := (q.1 k, fun s => (q.2 s).2 k)

theorem continuous_col : Continuous (col : Rows n → _) := by
  unfold col
  fun_prop

theorem continuous_point (k : Fin n) : Continuous fun q : Rows n => q.point k := by
  unfold point
  fun_prop

/-- Collecting the rows is a homeomorphism. -/
def homeomorph (n : ℕ) : (ℕ → ℕ → Bool) × (Fin n → Point) ≃ₜ Rows n where
  toFun p := (fun k => (p.2 k).1, fun s => (p.1 s, fun k => (p.2 k).2 s))
  invFun q := (q.col, q.point)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := continuous_col.prodMk (continuous_pi continuous_point)

/-- The function `g` is applied to the row `s₀`. -/
def change (s₀ : ℕ) (g : (ℕ → Bool) × (Fin n → Mask) → (ℕ → Bool) × (Fin n → Mask)) (q : Rows n) :
    Rows n := (q.1, Function.update q.2 s₀ (g (q.2 s₀)))

section Change

variable {s₀ : ℕ} {g : (ℕ → Bool) × (Fin n → Mask) → (ℕ → Bool) × (Fin n → Mask)}

theorem continuous_change (hg : Continuous g) : Continuous (change s₀ g) :=
  continuous_fst.prodMk (continuous_snd.update s₀
    (hg.comp ((continuous_apply s₀).comp continuous_snd)))

theorem change_change (hg : Function.Involutive g) : Function.Involutive (change s₀ g) := by
  intro q
  simp [change, hg (q.2 s₀)]

/-- If `g` is a continuous involution, then a property of almost all points `q` is also true for the
changed point, for almost all `q`. -/
theorem eventually_change (hg : Continuous g) (hg' : Function.Involutive g) {P : Rows n → Prop}
    (h : ∀ᶠ q in residual (Rows n), P q) : ∀ᶠ q in residual (Rows n), P (change s₀ g q) := by
  have hc := continuous_change (s₀ := s₀) hg
  have hi := change_change (s₀ := s₀) hg'
  refine (tendsto_residual_of_isOpenMap hc fun U hU => ?_).eventually h
  rw [Set.image_eq_preimage_of_inverse hi.leftInverse hi.rightInverse]
  exact hU.preimage hc

end Change

/-- The row `s₀` is replaced by its sum with `δ`, and so is the mask of the point with the
number `1`. -/
def shiftBoth (m : ℕ) (r : (ℕ → Bool) × (Fin (n + 2) → Mask)) : (ℕ → Bool) × (Fin (n + 2) → Mask) :=
  (shift m r.1, Function.update r.2 1 ((r.2 1).shift m))

/-- The row `s₀` is replaced by its sum with `δ`. -/
def shiftRow (m : ℕ) (r : (ℕ → Bool) × (Fin (n + 2) → Mask)) : (ℕ → Bool) × (Fin (n + 2) → Mask) :=
  (shift m r.1, r.2)

theorem continuous_shiftBoth (m : ℕ) : Continuous (shiftBoth (n := n) m) :=
  ((continuous_shift m).comp continuous_fst).prodMk (continuous_snd.update 1
    ((continuous_of_discreteTopology (f := Mask.shift m)).comp
      ((continuous_apply 1).comp continuous_snd)))

theorem continuous_shiftRow (m : ℕ) : Continuous (shiftRow (n := n) m) :=
  ((continuous_shift m).comp continuous_fst).prodMk continuous_snd

theorem shiftBoth_shiftBoth (m : ℕ) : Function.Involutive (shiftBoth (n := n) m) := by
  intro r
  simp [shiftBoth, shift_shift, Mask.shift_shift]

theorem shiftRow_shiftRow (m : ℕ) : Function.Involutive (shiftRow (n := n) m) := by
  intro r
  simp [shiftRow, shift_shift]

end Rows

/-! ### The main lemma -/

theorem iff_not_of_iff_iff {P Q R : Prop} {a b : Bool} (h : (P ↔ Q) ↔ a = b)
    (h' : (R ↔ Q) ↔ a = !b) : R ↔ ¬ P := by
  cases a <;> cases b <;> simp at h h' <;> tauto

open Rows in
/-- The main lemma for the rearranged space. -/
theorem isMeagre_rows (hC : IsRich C) {n : ℕ} {f h : (Fin (n + 2) → Set ℕ) → Set ℕ}
    (hf : Measurable f) (hh : Measurable h)
    (hf1 : ∀ W W' : Fin (n + 2) → Set ℕ, (∀ k, k ≠ 1 → W k = W' k) → f W = f W')
    (hh0 : ∀ W W' : Fin (n + 2) → Set ℕ, (∀ k, k ≠ 0 → W k = W' k) → h W = h W') :
    IsMeagre {q : Rows (n + 2) | Function.Injective q.1 ∧ ∀ s, q.1 0 ∈ C s → q.1 1 ∈ C s →
      (((s ∈ f fun k => code C q.col (q.point k)) ↔ s ∈ h fun k => code C q.col (q.point k)) ↔
        ((q.2 s).2 0).lim = ((q.2 s).2 1).lim)} := by
  borelize (Rows (n + 2))
  set S := {q : Rows (n + 2) | Function.Injective q.1 ∧ ∀ s, q.1 0 ∈ C s → q.1 1 ∈ C s →
      (((s ∈ f fun k => code C q.col (q.point k)) ↔ s ∈ h fun k => code C q.col (q.point k)) ↔
        ((q.2 s).2 0).lim = ((q.2 s).2 1).lim)} with hS
  have hz : Measurable fun (q : Rows (n + 2)) (k : Fin (n + 2)) => code C q.col (q.point k) :=
    measurable_pi_iff.2 fun k => measurable_code hC continuous_col (continuous_point k)
  have hF (s : ℕ) : Measurable fun q : Rows (n + 2) =>
      s ∈ f fun k => code C q.col (q.point k) := measurable_set_iff.1 (hf.comp hz) s
  have hH (s : ℕ) : Measurable fun q : Rows (n + 2) =>
      s ∈ h fun k => code C q.col (q.point k) := measurable_set_iff.1 (hh.comp hz) s
  have hl (s : ℕ) : Measurable fun q : Rows (n + 2) =>
      ((q.2 s).2 0).lim = ((q.2 s).2 1).lim := by
    have h1 : Continuous fun q : Rows (n + 2) => ((q.2 s).2 0, (q.2 s).2 1) := by fun_prop
    exact measurableSet_setOfPred.1
      ((isOpen_discrete {p : Mask × Mask | p.1.lim = p.2.lim}).preimage h1).measurableSet
  have hm (s : ℕ) (k : Fin (n + 2)) : Measurable fun q : Rows (n + 2) => q.1 k ∈ C s :=
    measurableSet_setOfPred.1
      ((hC.isClopen s).preimage ((continuous_apply k).comp continuous_fst)).isOpen.measurableSet
  have hinj : Measurable fun q : Rows (n + 2) => Function.Injective q.1 :=
    Measurable.forall fun i => Measurable.forall fun j => Measurable.imp
      (measurableSet_setOfPred.1 (isClosed_eq ((continuous_apply i).comp continuous_fst)
        ((continuous_apply j).comp continuous_fst)).measurableSet) measurable_const
  have hSm : MeasurableSet S := measurableSet_setOfPred.2 (hinj.and (Measurable.forall fun s =>
    (hm s 0).imp ((hm s 1).imp (((hF s).iff (hH s)).iff (hl s)))))
  by_contra hne
  obtain ⟨U, hU, hSU⟩ := hSm.baireMeasurableSet.residualEq_isOpen
  obtain ⟨q₀, hq₀S, hq₀U⟩ : ∃ q₀, q₀ ∈ S ∧ q₀ ∈ U := by
    by_contra! hempty
    refine hne ?_
    filter_upwards [hSU.mem_iff] with q hq hqS
    exact hempty q hqS (hq.1 hqS)
  -- a box in `U` around the point `q₀`, in which only the rows `s ∈ J` are mentioned
  obtain ⟨u, v, hu, hv, hq₀u, hq₀v, huv⟩ := isOpen_prod_iff.1 hU q₀.1 q₀.2 hq₀U
  obtain ⟨J, w, hw, hwv⟩ := isOpen_pi_iff.1 hv q₀.2 hq₀v
  -- a row `s₀` that is shared by the first two points, and by no others
  obtain ⟨K, hK, hK0, hK1, hKk⟩ : ∃ K : Set (ℕ → Bool), IsClopen K ∧ q₀.1 0 ∈ K ∧ q₀.1 1 ∈ K ∧
      ∀ k, k ≠ 0 → k ≠ 1 → q₀.1 k ∉ K := by
    have hopen : IsOpen (q₀.1 '' {k | k ≠ 0 ∧ k ≠ 1})ᶜ :=
      ((Set.toFinite {k : Fin (n + 2) | k ≠ 0 ∧ k ≠ 1}).image _).isClosed.isOpen_compl
    have hmem (i : Fin (n + 2)) (hi : i = 0 ∨ i = 1) : q₀.1 i ∈ (q₀.1 '' {k | k ≠ 0 ∧ k ≠ 1})ᶜ := by
      rintro ⟨k, ⟨hk0, hk1⟩, hk⟩
      rcases hi with rfl | rfl
      exacts [hk0 (hq₀S.1 hk), hk1 (hq₀S.1 hk)]
    obtain ⟨K₀, hK₀, h0, hK₀'⟩ := exists_isClopen_mem_of_isOpen hopen (hmem 0 (.inl rfl))
    obtain ⟨K₁, hK₁, h1, hK₁'⟩ := exists_isClopen_mem_of_isOpen hopen (hmem 1 (.inr rfl))
    refine ⟨K₀ ∪ K₁, hK₀.union hK₁, .inl h0, .inr h1, fun k hk0 hk1 hk => ?_⟩
    exact (union_subset hK₀' hK₁') hk ⟨k, ⟨hk0, hk1⟩, rfl⟩
  obtain ⟨s₀, hs₀, hs₀J⟩ := (hC.infinite K hK).exists_notMem_finset J
  have hs₀ : C s₀ = K := hs₀
  let V : Set (Rows (n + 2)) := {q | q.1 ∈ u ∧ (q.1 0 ∈ K ∧ q.1 1 ∈ K ∧
    ∀ k, k ≠ 0 → k ≠ 1 → q.1 k ∉ K) ∧ ∀ s ∈ J, q.2 s ∈ w s}
  have hV : IsOpen V := by
    have h1 (k : Fin (n + 2)) : Continuous fun q : Rows (n + 2) => q.1 k :=
      (continuous_apply k).comp continuous_fst
    refine (hu.preimage continuous_fst).and (((hK.isOpen.preimage (h1 0)).and
      ((hK.isOpen.preimage (h1 1)).and ?_)).and ?_)
    · have h2 : IsOpen (⋂ k ∈ ({0, 1}ᶜ : Finset (Fin (n + 2))), {q : Rows (n + 2) | q.1 k ∉ K}) :=
        isOpen_biInter_finset fun k _ => hK.compl.isOpen.preimage (h1 k)
      refine (congrArg IsOpen (Set.ext fun q => ?_)).mp h2
      simp
    · have h2 : IsOpen (⋂ s ∈ J, {q : Rows (n + 2) | q.2 s ∈ w s}) :=
        isOpen_biInter_finset fun s hs =>
          (hw s hs).1.preimage ((continuous_apply s).comp continuous_snd)
      refine (congrArg IsOpen (Set.ext fun q => ?_)).mp h2
      simp
  have hVU : V ⊆ U := fun q hq => huv ⟨hq.1, hwv fun s hs => hq.2.2 s hs⟩
  have hq₀V : q₀ ∈ V := ⟨hq₀u, ⟨hK0, hK1, hKk⟩, fun s hs => (hw s hs).2⟩
  have hVc (g : (ℕ → Bool) × (Fin (n + 2) → Mask) → (ℕ → Bool) × (Fin (n + 2) → Mask))
      {q : Rows (n + 2)} (hq : q ∈ V) : change s₀ g q ∈ V := by
    refine ⟨hq.1, hq.2.1, fun s hs => ?_⟩
    have hne : s ≠ s₀ := fun h => hs₀J (h ▸ hs)
    simpa [change, hne] using hq.2.2 s hs
  -- the value of `f` in the row `s₀` changes if we add `δ` to this row
  have key (m : ℕ) : ∀ᶠ q in residual (Rows (n + 2)), q ∈ V →
      ((s₀ ∈ f fun k => code C (change s₀ (shiftRow m) q).col
        ((change s₀ (shiftRow m) q).point k)) ↔ ¬ s₀ ∈ f fun k => code C q.col (q.point k)) := by
    have h1 : ∀ᶠ q in residual (Rows (n + 2)), q ∈ V →
        (((s₀ ∈ f fun k => code C q.col (q.point k)) ↔ s₀ ∈ h fun k => code C q.col (q.point k)) ↔
          ((q.2 s₀).2 0).lim = ((q.2 s₀).2 1).lim) := by
      filter_upwards [hSU.mem_iff] with q hq hqV
      exact (hq.2 (hVU hqV)).2 s₀ (hs₀ ▸ hqV.2.1.1) (hs₀ ▸ hqV.2.1.2.1)
    filter_upwards [h1, eventually_change (s₀ := s₀) (continuous_shiftBoth m)
      (shiftBoth_shiftBoth m) h1] with q h2 h3 hqV
    have h2 := h2 hqV
    have h3 := h3 (hVc _ hqV)
    have h4 : (f fun k => code C (change s₀ (shiftBoth m) q).col
        ((change s₀ (shiftBoth m) q).point k)) = f fun k => code C (change s₀ (shiftRow m) q).col
          ((change s₀ (shiftRow m) q).point k) := by
      refine hf1 _ _ fun k hk => congrArg₂ (code C) (funext fun s => ?_)
        (Prod.ext rfl (funext fun s => ?_))
      all_goals
        by_cases hs : s = s₀
        · subst hs
          simp [col, point, change, shiftBoth, shiftRow, hk]
        · simp [col, point, change, hs]
    have h5 : (h fun k => code C (change s₀ (shiftBoth m) q).col
        ((change s₀ (shiftBoth m) q).point k)) = h fun k => code C q.col (q.point k) := by
      refine hh0 _ _ fun k hk => code_congr rfl fun s j => and_congr_right fun hsk => ?_
      by_cases hs : s = s₀
      · subst hs
        obtain rfl : k = 1 := by
          by_contra hk1
          exact hqV.2.1.2.2 k hk hk1 (hs₀ ▸ hsk)
        simp only [col, point, change, shiftBoth, shift, Mask.val_shift, Function.update_self]
        generalize decide (m ≤ j) = a
        generalize (q.2 s).1 j = b
        generalize ((q.2 s).2 1).val j = d
        cases a <;> cases b <;> cases d <;> rfl
      · simp [col, point, change, hs]
    have h6 : (((change s₀ (shiftBoth m) q).2 s₀).2 0).lim = ((q.2 s₀).2 0).lim := by
      simp [change, shiftBoth]
    have h7 : (((change s₀ (shiftBoth m) q).2 s₀).2 1).lim = !((q.2 s₀).2 1).lim := by
      simp [change, shiftBoth]
    rw [h4, h5, h6, h7] at h3
    exact iff_not_of_iff_iff h2 h3
  -- but this value has the property of Baire
  obtain ⟨O, hO, hFO⟩ := (measurableSet_setOfPred.2 (hF s₀)).baireMeasurableSet.residualEq_isOpen
  have hFO := hFO.mem_iff
  have hcon {V₂ : Set (Rows (n + 2))} (h₂ : IsOpen V₂) {q₁ : Rows (n + 2)} (hq₁ : q₁ ∈ V₂)
      (h : ∀ᶠ q in residual (Rows (n + 2)), q ∉ V₂) : False := by
    obtain ⟨q, hq, hq'⟩ := (dense_of_mem_residual h).inter_open_nonempty V₂ h₂ ⟨q₁, hq₁⟩
    exact hq' hq
  by_cases hVO : ∃ q₁ ∈ V, q₁ ∈ O
  · obtain ⟨q₁, hq₁V, hq₁O⟩ := hVO
    have hlim : Tendsto (fun m => change s₀ (shiftRow m) q₁) atTop (𝓝 q₁) := by
      have h1 : Continuous fun x : ℕ → Bool =>
          ((q₁.1, Function.update q₁.2 s₀ (x, (q₁.2 s₀).2)) : Rows (n + 2)) :=
        continuous_const.prodMk (continuous_const.update s₀
          (continuous_id.prodMk continuous_const))
      have h2 : Tendsto (fun m => change s₀ (shiftRow m) q₁) atTop
          (𝓝 ((q₁.1, Function.update q₁.2 s₀ ((q₁.2 s₀).1, (q₁.2 s₀).2)) : Rows (n + 2))) :=
        (h1.tendsto (q₁.2 s₀).1).comp (tendsto_shift (q₁.2 s₀).1)
      rwa [Prod.mk.eta, Function.update_eq_self] at h2
    obtain ⟨m, hm⟩ := (hlim.eventually (hO.mem_nhds hq₁O)).exists
    refine hcon ((hV.inter hO).inter (hO.preimage (continuous_change (continuous_shiftRow m))))
      (q₁ := q₁) ⟨⟨hq₁V, hq₁O⟩, hm⟩ ?_
    filter_upwards [key m, hFO, eventually_change (s₀ := s₀) (continuous_shiftRow m)
      (shiftRow_shiftRow m) hFO] with q h1 h2 h3 hq
    exact (h1 hq.1.1).1 (h3.2 hq.2) (h2.2 hq.1.2)
  · refine hcon hV hq₀V ?_
    filter_upwards [key 0, hFO, eventually_change (s₀ := s₀) (continuous_shiftRow 0)
      (shiftRow_shiftRow 0) hFO] with q h1 h2 h3 hq
    exact hVO ⟨_, hVc _ hq, h3.1 ((h1 hq).2 fun h => hVO ⟨q, hq, h2.1 h⟩)⟩

open Rows in
/-- **The main lemma.** Let `f` and `h` be Borel functions of `n + 2` sets of natural numbers, such
that `f` does not depend on the set with the number `1`, and `h` does not depend on the set with the
number `0`. For almost all sequences `t` of rows and all points `y 0, …, y (n + 1)`, in the sense of
Baire category, the following is false: the first coordinates of the points are all different, and
for all rows `s` that the arrays of `y 0` and `y 1` have in common, the values of `f` and `h` at the
codes of all arrays agree at the place `s` if and only if the masks of `y 0` and `y 1` have the same
limit in the row `s`. -/
theorem isMeagre_setOf_forall (hC : IsRich C) {n : ℕ} {f h : (Fin (n + 2) → Set ℕ) → Set ℕ}
    (hf : Measurable f) (hh : Measurable h)
    (hf1 : ∀ W W' : Fin (n + 2) → Set ℕ, (∀ k, k ≠ 1 → W k = W' k) → f W = f W')
    (hh0 : ∀ W W' : Fin (n + 2) → Set ℕ, (∀ k, k ≠ 0 → W k = W' k) → h W = h W') :
    IsMeagre {p : (ℕ → ℕ → Bool) × (Fin (n + 2) → Point) |
      Function.Injective (fun k => (p.2 k).1) ∧ ∀ s, (p.2 0).1 ∈ C s → (p.2 1).1 ∈ C s →
        (((s ∈ f fun k => code C p.1 (p.2 k)) ↔ s ∈ h fun k => code C p.1 (p.2 k)) ↔
          ((p.2 0).2 s).lim = ((p.2 1).2 s).lim)} :=
  (isMeagre_rows hC hf hh hf1 hh0).preimage_of_isOpenMap (homeomorph _).continuous
    (homeomorph _).isOpenMap

end CorrelatedArrays
