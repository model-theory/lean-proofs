module

public import Formalized.P0031.Basic

/-!
# P0031: the number of elements of a coded set

Every element `X` of a model `M` of Peano arithmetic codes a set, the set of all `x ∈ X`. In the
sense of `M` this set is finite, and it has a number of elements, which is an element of `M`. This
file contains the elementary facts about these numbers that the paper uses in Sections 7 to 9, and
the pigeonhole principle, which it uses in Section 3.

* `P0031.IsInc s`: the sequence `s` is strictly increasing.
* `P0031.exists_isInc_enum`: every coded set has an increasing enumeration.
* `P0031.exists_znth_eq_znth`: the pigeonhole principle.
* `P0031.HasSize X k`: the set `X` has exactly `k` elements.
* `P0031.HasSize.unique`, `P0031.HasSize.image`, `P0031.HasSize.union`, `P0031.HasSize.prod`: the
  number is unique, and it behaves as expected for bijections, disjoint unions and products.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0031

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {n : ℕ}

/-! ### Sequences -/

/-- For every `i < k` we choose an element with a definable property, all at once. -/
theorem exists_seq_forall {R : (Fin (n + 2) → M) → Prop} (hR : DefPred R) (p : Fin n → M) (k : M)
    (h : ∀ i < k, ∃ y, R (y :> i :> p)) :
    ∃ s, Seq s ∧ lh s = k ∧ ∀ i < k, R (znth s i :> i :> p) := by
  obtain ⟨f, hf, hf'⟩ := exists_least hR
  obtain ⟨s, hs, hl, hs'⟩ := hf.exists_code p k
  exact ⟨s, hs, hl, fun i hi ↦ by rw [hs' i hi]; exact (hf' _ (h i hi)).1⟩

/-- The sequence `s` is strictly increasing. -/
def IsInc (s : M) : Prop := Seq s ∧ ∀ i < lh s, ∀ j < i, znth s j < znth s i

theorem isInc_empty : IsInc (∅ : M) := ⟨seq_empty, by simp⟩

theorem IsInc.seqCons {s a : M} (hs : IsInc s) (ha : ∀ i < lh s, znth s i < a) :
    IsInc (s ⁀' a) := by
  refine ⟨hs.1.seqCons a, fun i hi j hj ↦ ?_⟩
  rw [Seq.lh_seqCons a hs.1, lt_succ_iff_le] at hi
  have hj' : j < lh s := hj.trans_le hi
  rw [znth_seqCons_of_lt hs.1 hj']
  rcases hi.lt_or_eq with hi | rfl
  · rw [znth_seqCons_of_lt hs.1 hi]
    exact hs.2 i hi j hj
  · rw [znth_seqCons_lh hs.1]
    exact ha j hj'

theorem IsInc.lt_iff {s i j : M} (hs : IsInc s) (hi : i < lh s) (hj : j < lh s) :
    znth s i < znth s j ↔ i < j := by
  refine ⟨fun h ↦ ?_, hs.2 j hj i⟩
  rcases lt_trichotomy i j with h' | rfl | h'
  exacts [h', absurd h (_root_.lt_irrefl _), absurd h (hs.2 i hi j h').not_gt]

theorem IsInc.eq_iff {s i j : M} (hs : IsInc s) (hi : i < lh s) (hj : j < lh s) :
    znth s i = znth s j ↔ i = j := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  rcases lt_trichotomy i j with h' | h' | h'
  exacts [absurd h (hs.2 j hj i h').ne, h', absurd h (hs.2 i hi j h').ne']

/-- Every coded set has an increasing enumeration. -/
theorem exists_isInc_enum (X : M) :
    ∃ s, IsInc s ∧ ∀ x, x ∈ X ↔ ∃ i < lh s, znth s i = x := by
  suffices h : ∀ b, ∃ s, IsInc s ∧ ∀ x, x ∈ X ∧ x < b ↔ ∃ i < lh s, znth s i = x by
    obtain ⟨s, hs, h⟩ := h X
    exact ⟨s, hs, fun x ↦ (and_iff_left_of_imp lt_of_mem).symm.trans (h x)⟩
  refine DefPred.ind (P := fun v : Fin 2 → M ↦ ∃ s, IsInc s ∧ ∀ x, x ∈ v 1 ∧ x < v 0 ↔
    ∃ i < lh s, znth s i = x) (by show_definable [IsInc]) ![X]
      ⟨∅, isInc_empty, fun x ↦ by simp⟩ ?_
  rintro b ⟨s, hs, h⟩
  replace h : ∀ x, x ∈ X ∧ x < b ↔ ∃ i < lh s, znth s i = x := h
  change ∃ s, IsInc s ∧ ∀ x, x ∈ X ∧ x < b + 1 ↔ ∃ i < lh s, znth s i = x
  by_cases hb : b ∈ X
  · have hsb : ∀ i < lh s, znth s i < b := fun i hi ↦ ((h _).mpr ⟨i, hi, rfl⟩).2
    refine ⟨s ⁀' b, hs.seqCons hsb, fun x ↦ ?_⟩
    rw [Seq.lh_seqCons b hs.1]
    constructor
    · rintro ⟨hx, hxb⟩
      rcases (lt_succ_iff_le.mp hxb).lt_or_eq with hxb | rfl
      · obtain ⟨i, hi, rfl⟩ := (h x).mp ⟨hx, hxb⟩
        exact ⟨i, hi.trans (lt_add_one _), znth_seqCons_of_lt hs.1 hi⟩
      · exact ⟨lh s, lt_add_one _, znth_seqCons_lh hs.1⟩
    · rintro ⟨i, hi, rfl⟩
      rcases (lt_succ_iff_le.mp hi).lt_or_eq with hi | rfl
      · rw [znth_seqCons_of_lt hs.1 hi]
        have := (h _).mpr ⟨i, hi, rfl⟩
        exact ⟨this.1, this.2.trans (lt_add_one b)⟩
      · rw [znth_seqCons_lh hs.1]
        exact ⟨hb, lt_add_one b⟩
  · refine ⟨s, hs, fun x ↦ (and_congr_right fun hx ↦ ?_).trans (h x)⟩
    rw [lt_succ_iff_le]
    exact ⟨fun hxb ↦ hxb.lt_of_ne fun h ↦ hb (h ▸ hx), le_of_lt⟩

/-! ### The pigeonhole principle -/

/-- **The pigeonhole principle** in `M`: a sequence of length `k + 1` with entries below `k` has two
equal entries. -/
theorem exists_znth_eq_znth (k : M) : ∀ s : M, Seq s → lh s = k + 1 →
    (∀ i < k + 1, znth s i < k) → ∃ i < k + 1, ∃ j < i, znth s j = znth s i := by
  refine DefPred.ind (P := fun v : Fin 1 → M ↦ ∀ s : M, Seq s → lh s = v 0 + 1 →
    (∀ i < v 0 + 1, znth s i < v 0) → ∃ i < v 0 + 1, ∃ j < i, znth s j = znth s i)
      (by show_definable) ![] (fun s _ _ h ↦ ?_) (fun k ih s hs hl h ↦ ?_) k
  · exact absurd (h 0 (by simp)) (by simp)
  · replace ih : ∀ s : M, Seq s → lh s = k + 1 → (∀ i < k + 1, znth s i < k) →
      ∃ i < k + 1, ∃ j < i, znth s j = znth s i := ih
    replace hl : lh s = k + 1 + 1 := hl
    replace h : ∀ i < k + 1 + 1, znth s i < k + 1 := h
    change ∃ i < k + 1 + 1, ∃ j < i, znth s j = znth s i
    by_contra! hne
    -- in the first `k + 1` places, replace the value `k` by the last value
    obtain ⟨t, ht, hlt, ht'⟩ := exists_seq_forall (R := fun v : Fin 4 → M ↦
        (znth (v 2) (v 1) = v 3 ∧ v 0 = znth (v 2) (v 3 + 1)) ∨
          (znth (v 2) (v 1) ≠ v 3 ∧ v 0 = znth (v 2) (v 1))) (by show_definable) ![s, k] (k + 1)
      fun i _ ↦ (em (znth s i = k)).elim (fun h ↦ ⟨znth s (k + 1), .inl ⟨h, rfl⟩⟩)
        fun h ↦ ⟨znth s i, .inr ⟨h, rfl⟩⟩
    replace ht' (i : M) (hi : i < k + 1) : (znth s i = k ∧ znth t i = znth s (k + 1)) ∨
        (znth s i ≠ k ∧ znth t i = znth s i) := ht' i hi
    have hk : k + 1 < k + 1 + 1 := lt_add_one _
    obtain ⟨i, hi, j, hj, hij⟩ := ih t ht hlt fun i hi ↦ by
      rcases ht' i hi with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · rw [h₂]
        refine (lt_succ_iff_le.mp (h _ hk)).lt_of_ne fun h₃ ↦ ?_
        exact hne (k + 1) hk i hi (h₁.trans h₃.symm)
      · rw [h₂]
        exact (lt_succ_iff_le.mp (h i (hi.trans hk))).lt_of_ne h₁
    have hi' := hi.trans hk
    have hj' := hj.trans hi
    rcases ht' i hi with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases ht' j hj' with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
    · exact hne i hi' j hj (h₃.trans h₁.symm)
    · exact hne (k + 1) hk j hj' (h₄.symm.trans (hij.trans h₂))
    · exact hne (k + 1) hk i hi (h₂.symm.trans (hij.symm.trans h₄))
    · exact hne i hi' j hj (h₄.symm.trans (hij.trans h₂))

/-- The pigeonhole principle for definable functions. -/
theorem exists_apply_eq_apply {f : (Fin (n + 1) → M) → M} (hf : DefFun f) (p : Fin n → M) {k : M}
    (h : ∀ x ≤ k, f (x :> p) < k) : ∃ x ≤ k, ∃ y < x, f (y :> p) = f (x :> p) := by
  obtain ⟨s, hs, hl, hs'⟩ := hf.exists_code p (k + 1)
  obtain ⟨i, hi, j, hj, hij⟩ := exists_znth_eq_znth k s hs hl fun i hi ↦ by
    rw [hs' i hi]
    exact h i (lt_succ_iff_le.mp hi)
  rw [hs' i hi, hs' j (hj.trans hi)] at hij
  exact ⟨i, lt_succ_iff_le.mp hi, j, hj, hij⟩

/-! ### The number of elements -/

/-- The coded set `X` has exactly `k` elements in the sense of `M`: some sequence of length `k`
enumerates the elements of `X` without repetitions. -/
def HasSize (X k : M) : Prop :=
  ∃ s, Seq s ∧ lh s = k ∧ (∀ i < k, ∀ j < i, znth s j ≠ znth s i) ∧
    ∀ x, x ∈ X ↔ ∃ i < k, znth s i = x

/-- An increasing enumeration gives the number of elements. -/
theorem hasSize_lh {X s : M} (hs : IsInc s) (h : ∀ x, x ∈ X ↔ ∃ i < lh s, znth s i = x) :
    HasSize X (lh s) :=
  ⟨s, hs.1, rfl, fun i hi j hj ↦ (hs.2 i hi j hj).ne, h⟩

/-- Every coded set has a number of elements. -/
theorem exists_hasSize (X : M) : ∃ k, HasSize X k := by
  obtain ⟨s, hs, h⟩ := exists_isInc_enum X
  exact ⟨_, hasSize_lh hs h⟩

/-- The number of elements is unique. -/
theorem HasSize.unique {X k l : M} (h : HasSize X k) (h' : HasSize X l) : k = l := by
  have key {k l : M} (h : HasSize X k) (h' : HasSize X l) : k ≤ l := by
    obtain ⟨s, hs, -, hinj, hX⟩ := h
    obtain ⟨t, ht, -, -, hX'⟩ := h'
    by_contra! hlt
    obtain ⟨f, hf, hf'⟩ := exists_least (P := fun v : Fin 5 → M ↦ v 0 < v 4 ∧
      znth (v 3) (v 0) = znth (v 2) (v 1)) (by show_definable)
    have hf'' (i : M) (hi : i ≤ l) :
        f ![i, s, t, l] < l ∧ znth t (f ![i, s, t, l]) = znth s i := by
      obtain ⟨j, hj, h⟩ := (hX' _).mp ((hX (znth s i)).mpr ⟨i, hi.trans_lt hlt, rfl⟩)
      exact (hf' ![i, s, t, l] ⟨j, hj, h⟩).1
    obtain ⟨i, hi, j, hj, hij⟩ := exists_apply_eq_apply hf ![s, t, l] fun i hi ↦ (hf'' i hi).1
    refine hinj i (hi.trans_lt hlt) j hj ?_
    rw [← (hf'' i hi).2, ← (hf'' j (hj.le.trans hi)).2]
    exact congrArg (znth t) hij
  exact (key h h').antisymm (key h' h)

/-- The values of an injective definable function on the numbers below `k` form a set with `k`
elements. -/
theorem exists_hasSize_range {f : (Fin (n + 1) → M) → M} (hf : DefFun f) (p : Fin n → M) (k : M)
    (hinj : ∀ i < k, ∀ j < i, f (j :> p) ≠ f (i :> p)) :
    ∃ X, HasSize X k ∧ ∀ x, x ∈ X ↔ ∃ i < k, f (i :> p) = x := by
  obtain ⟨s, hs, hl, hs'⟩ := hf.exists_code p k
  obtain ⟨X, hX⟩ := DefPred.exists_code (P := fun v : Fin 2 → M ↦
    ∃ i < lh (v 1), znth (v 1) i = v 0) (by show_definable) ![s] s
  replace hX (x : M) : x ∈ X ↔ x < s ∧ ∃ i < k, znth s i = x := by
    rw [← hl]
    exact hX x
  have hX' (x : M) : x ∈ X ↔ ∃ i < k, znth s i = x := by
    refine (hX x).trans (and_iff_right_of_imp ?_)
    rintro ⟨i, hi, rfl⟩
    exact lt_of_mem_rng (hs.znth (hl.symm ▸ hi))
  refine ⟨X, ⟨s, hs, hl, fun i hi j hj ↦ ?_, hX'⟩, fun x ↦ (hX' x).trans ?_⟩
  · rw [hs' i hi, hs' j (hj.trans hi)]
    exact hinj i hi j hj
  · exact exists_congr fun i ↦ and_congr_right fun hi ↦ by rw [hs' i hi]

/-- A definable injective function preserves the number of elements. -/
theorem HasSize.image {f : (Fin (n + 1) → M) → M} (hf : DefFun f) (p : Fin n → M) {X Y k : M}
    (h : HasSize X k) (hinj : ∀ x ∈ X, ∀ y ∈ X, f (x :> p) = f (y :> p) → x = y)
    (hY : ∀ y, y ∈ Y ↔ ∃ x ∈ X, f (x :> p) = y) : HasSize Y k := by
  obtain ⟨s, hs, hl, hs', hX⟩ := h
  have hmem (i : M) (hi : i < k) : znth s i ∈ X := (hX _).mpr ⟨i, hi, rfl⟩
  obtain ⟨Z, ⟨t, ht, hl', ht', hZ⟩, hZ'⟩ := exists_hasSize_range
    (f := fun v : Fin (n + 2) → M ↦ f (znth (v 1) (v 0) :> fun i ↦ v i.succ.succ))
    (by show_definable [hf.comp]) (s :> p) k fun i hi j hj h ↦
      hs' i hi j hj (hinj _ (hmem j (hj.trans hi)) _ (hmem i hi) h)
  replace hZ' (x : M) : x ∈ Z ↔ ∃ i < k, f (znth s i :> p) = x := hZ' x
  refine ⟨t, ht, hl', ht', fun y ↦ (hY y).trans (Iff.trans ?_ (hZ y))⟩
  rw [hZ']
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, hi, rfl⟩ := (hX x).mp hx
    exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨_, hmem i hi, rfl⟩

/-- The number of elements of a disjoint union. -/
theorem HasSize.union {X Y Z k l : M} (hX : HasSize X k) (hY : HasSize Y l)
    (hd : ∀ x ∈ X, x ∉ Y) (hZ : ∀ z, z ∈ Z ↔ z ∈ X ∨ z ∈ Y) : HasSize Z (k + l) := by
  obtain ⟨s, -, -, hs, hX⟩ := hX
  obtain ⟨t, -, -, ht, hY⟩ := hY
  obtain ⟨r, hr, hl, hr'⟩ := exists_seq_forall (R := fun v : Fin 6 → M ↦
      (v 1 < v 4 ∧ v 0 = znth (v 2) (v 1)) ∨ ∃ j < v 5, v 1 = v 4 + j ∧ v 0 = znth (v 3) j)
    (by show_definable) ![s, t, k, l] (k + l) fun i hi ↦ by
      rcases lt_or_ge i k with h | h
      · exact ⟨znth s i, .inl ⟨h, rfl⟩⟩
      · obtain ⟨j, rfl⟩ := exists_add_of_le h
        exact ⟨znth t j, .inr ⟨j, lt_of_add_lt_add_left hi, rfl, rfl⟩⟩
  replace hr' (i : M) (hi : i < k + l) : (i < k ∧ znth r i = znth s i) ∨
      ∃ j < l, i = k + j ∧ znth r i = znth t j := hr' i hi
  refine ⟨r, hr, hl, fun i hi j hj h ↦ ?_, fun z ↦ ?_⟩
  · rcases hr' i hi with ⟨h₁, h₂⟩ | ⟨i, h₁, rfl, h₂⟩ <;>
      rcases hr' j (hj.trans hi) with ⟨h₃, h₄⟩ | ⟨j, h₃, rfl, h₄⟩
    · exact hs i h₁ j hj (h₄.symm.trans (h.trans h₂))
    · exact (hj.trans h₁).not_ge le_self_add
    · refine hd _ ((hX _).mpr ⟨j, h₃, rfl⟩) ((hY _).mpr ⟨i, h₁, ?_⟩)
      exact h₂.symm.trans (h.symm.trans h₄)
    · exact ht i h₁ j (lt_of_add_lt_add_left hj) (h₄.symm.trans (h.trans h₂))
  · rw [hZ, hX, hY]
    constructor
    · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
      · refine ⟨i, hi.trans_le le_self_add, ?_⟩
        rcases hr' i (hi.trans_le le_self_add) with ⟨-, h⟩ | ⟨j, -, rfl, -⟩
        exacts [h, absurd hi le_self_add.not_gt]
      · have hj' : k + j < k + l := add_lt_add_right hj k
        refine ⟨k + j, hj', ?_⟩
        rcases hr' _ hj' with ⟨h, -⟩ | ⟨j', -, h, h'⟩
        exacts [absurd h le_self_add.not_gt, add_left_cancel h ▸ h']
    · rintro ⟨i, hi, rfl⟩
      rcases hr' i hi with ⟨h₁, h₂⟩ | ⟨j, h₁, -, h₂⟩
      exacts [.inl ⟨i, h₁, h₂.symm⟩, .inr ⟨j, h₁, h₂.symm⟩]

/-- The number of elements of a product. -/
theorem HasSize.prod {X Y Z k l : M} (hX : HasSize X k) (hY : HasSize Y l)
    (hZ : ∀ z, z ∈ Z ↔ π₁ z ∈ X ∧ π₂ z ∈ Y) : HasSize Z (k * l) := by
  obtain ⟨s, -, -, hs, hX⟩ := hX
  obtain ⟨t, -, -, ht, hY⟩ := hY
  have hs' {i j : M} (hi : i < k) (hj : j < k) (h : znth s i = znth s j) : i = j := by
    rcases lt_trichotomy i j with h' | h' | h'
    exacts [absurd h (hs j hj i h'), h', absurd h.symm (hs i hi j h')]
  have ht' {i j : M} (hi : i < l) (hj : j < l) (h : znth t i = znth t j) : i = j := by
    rcases lt_trichotomy i j with h' | h' | h'
    exacts [absurd h (ht j hj i h'), h', absurd h.symm (ht i hi j h')]
  obtain ⟨r, hr, hl, hr'⟩ := exists_seq_forall (R := fun v : Fin 6 → M ↦
      ∃ a < v 4, ∃ b < v 5, v 1 = v 5 * a + b ∧ v 0 = ⟪znth (v 2) a, znth (v 3) b⟫)
    (by show_definable) ![s, t, k, l] (k * l) fun i hi ↦ by
      have hl : 0 < l := pos_iff_ne_zero.mpr fun h ↦ by simp [h] at hi
      refine ⟨⟪znth s (i / l), znth t (i % l)⟫, i / l, ?_, i % l, mod_lt i hl,
        (div_add_mod i l).symm, rfl⟩
      refine lt_of_mul_lt_mul_left (a := l) (lt_of_le_of_lt ?_ (hi.trans_eq (mul_comm k l))) hl.le
      conv_rhs => rw [← div_add_mod i l]
      exact le_self_add
  replace hr' (i : M) (hi : i < k * l) :
      ∃ a < k, ∃ b < l, i = l * a + b ∧ znth r i = ⟪znth s a, znth t b⟫ := hr' i hi
  refine ⟨r, hr, hl, fun i hi j hj h ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨a, ha, b, hb, hi', h₁⟩ := hr' i hi
    obtain ⟨a', ha', b', hb', hj', h₂⟩ := hr' j (hj.trans hi)
    rw [h₁, h₂] at h
    obtain ⟨h₃, h₄⟩ := pair_ext_iff.mp h
    rw [hs' ha' ha h₃, ht' hb' hb h₄, ← hi'] at hj'
    exact hj.ne hj'
  · rw [hZ, hX, hY]
    constructor
    · rintro ⟨⟨a, ha, h₁⟩, b, hb, h₂⟩
      have hi : l * a + b < k * l := by
        calc l * a + b < l * a + l := add_lt_add_right hb _
          _ = l * (a + 1) := by rw [mul_add, mul_one]
          _ ≤ l * k := mul_le_mul' le_rfl (succ_le_iff_lt.mpr ha)
          _ = k * l := mul_comm l k
      obtain ⟨a', ha', b', hb', h₃, h₄⟩ := hr' _ hi
      have hl : 0 < l := lt_of_le_of_lt zero_le hb
      -- quotient and remainder are unique
      have h₅ : a = a' ∧ b = b' := by
        have key {a a' b b' : M} (hb : b < l) (h : l * a + b = l * a' + b') : a' ≤ a := by
          refine lt_succ_iff_le.mp (lt_of_mul_lt_mul_left (a := l) ?_ hl.le)
          calc l * a' ≤ l * a' + b' := le_self_add
            _ = l * a + b := h.symm
            _ < l * a + l := add_lt_add_right hb _
            _ = l * (a + 1) := by rw [mul_add, mul_one]
        have h₆ := (key hb' h₃.symm).antisymm (key hb h₃)
        subst h₆
        exact ⟨rfl, add_left_cancel h₃⟩
      refine ⟨_, hi, h₄.trans ?_⟩
      rw [← h₅.1, ← h₅.2, h₁, h₂, pair_unpair]
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨a, ha, b, hb, -, h⟩ := hr' i hi
      rw [h, pi₁_pair, pi₂_pair]
      exact ⟨⟨a, ha, rfl⟩, b, hb, rfl⟩

/-- A set with `k + l` elements is the disjoint union of a set with `k` and a set with `l`
elements. -/
theorem HasSize.exists_split {X k l : M} (h : HasSize X (k + l)) : ∃ Y Z, HasSize Y k ∧
    HasSize Z l ∧ (∀ x ∈ Y, x ∉ Z) ∧ ∀ x, x ∈ X ↔ x ∈ Y ∨ x ∈ Z := by
  obtain ⟨s, -, -, hs, hX⟩ := h
  obtain ⟨Y, hY, hY'⟩ := exists_hasSize_range (f := fun v : Fin 2 → M ↦ znth (v 1) (v 0))
    (by show_definable) ![s] k fun i hi j hj ↦ hs i (hi.trans_le le_self_add) j hj
  obtain ⟨Z, hZ, hZ'⟩ := exists_hasSize_range (f := fun v : Fin 3 → M ↦ znth (v 1) (v 2 + v 0))
    (by show_definable) ![s, k] l fun i hi j hj ↦
      hs (k + i) (add_lt_add_right hi k) (k + j) (add_lt_add_right hj k)
  replace hY' (x : M) : x ∈ Y ↔ ∃ i < k, znth s i = x := hY' x
  replace hZ' (x : M) : x ∈ Z ↔ ∃ i < l, znth s (k + i) = x := hZ' x
  refine ⟨Y, Z, hY, hZ, fun x hx hx' ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨i, hi, rfl⟩ := (hY' x).mp hx
    obtain ⟨j, hj, h⟩ := (hZ' _).mp hx'
    exact hs (k + j) (add_lt_add_right hj k) i (hi.trans_le le_self_add) h.symm
  · rw [hX, hY', hZ']
    constructor
    · rintro ⟨i, hi, rfl⟩
      rcases lt_or_ge i k with h | h
      · exact .inl ⟨i, h, rfl⟩
      · obtain ⟨j, rfl⟩ := exists_add_of_le h
        exact .inr ⟨j, lt_of_add_lt_add_left hi, rfl⟩
    · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
      exacts [⟨i, hi.trans_le le_self_add, rfl⟩, ⟨k + j, add_lt_add_right hj k, rfl⟩]

/-- An automorphism `g` maps a set with `k` elements to a set with `g k` elements. -/
theorem HasSize.aut {X k : M} (h : HasSize X k) {g : Equiv.Perm M} (hg : g ∈ aut M) :
    HasSize (g X) (g k) :=
  (DefPred.aut (P := fun v : Fin 2 → M ↦ HasSize (v 0) (v 1)) (by show_definable [HasSize]) hg
    ![X, k]).mpr h

theorem hasSize_zero : HasSize (0 : M) 0 := ⟨∅, seq_empty, lh_empty, by simp, by simp⟩

theorem hasSize_one {X x : M} (h : ∀ y, y ∈ X ↔ y = x) : HasSize X 1 := by
  obtain ⟨Y, ⟨s, hs, hl, hs', hY⟩, hY'⟩ := exists_hasSize_range (f := fun v : Fin 2 → M ↦ v 1)
    (.proj 1) ![x] 1 fun i hi j hj ↦ by
      rw [lt_one_iff_eq_zero.mp hi] at hj
      simp at hj
  refine ⟨s, hs, hl, hs', fun y ↦ (h y).trans (Iff.trans ?_ (hY y))⟩
  rw [hY']
  exact ⟨fun h ↦ ⟨0, by simp, h.symm⟩, fun ⟨_, _, h⟩ ↦ h.symm⟩

end P0031
