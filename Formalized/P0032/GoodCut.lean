module

public import Formalized.Common.PeanoAut
public import Formalized.P0028.SimpleTruth

/-!
# P0032: good cuts

This file corresponds to Section 7.1 of the paper. We need the small index property for the
pointwise stabilizer of one suitable cut below every nonstandard element. A **good cut**
(`P0032.IsGoodCut`) is a strong cut `I` together with an element `e` above `I` and tables `c s u`
for `s ≤ e`. The table `c s u` is an element that contains the truth values of the first `s`
formulas at `u`, with all parameters below `s`. So two elements that have the same tables for all
numbers `s ∈ I` satisfy the same formulas with parameters from `I`. The converse is true if `I` is
the set of the standard numbers. In general one cannot expect it, because automorphisms need not
preserve the tables with nonstandard numbers.

The structure `IsGoodCut` lists the properties of the tables that the proof uses. In Definition 7.1
of the paper the tables come from a truth predicate that satisfies induction. The last two fields,
`exists_decides` and `exists_closed`, take the place of the property (C4) of the paper.

Tuples are coded by one element, `tup x y`; its components are `nth z 0, nth z 1, …`. Sequences are
coded in a different way; `entry s i` is the entry of the sequence `s` with the number `i`, and
`init s j` is the sequence of the first `j` entries of `s`.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0032

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-! ### Sequences and tuples -/

/-- The entry with the number `i` of the sequence `s`; it is `0` if there is no such entry. In the
paper it is `(s)_i`. -/
noncomputable abbrev entry (s i : M) : M := znth s i

/-- The sequence of the first `j` entries of `s`. -/
noncomputable def init (s j : M) : M :=
  open Classical in
  if h : ∃ t, Seq t ∧ lh t = j ∧ ∀ i < j, entry t i = entry s i then h.choose else 0

/-- The code of the tuple `(x, y₁, …, yₙ)`. Its components are `nth z 0`, …, `nth z n`; tuples are
vectors in the sense of Foundation, and not sequences. -/
noncomputable abbrev tup {n : ℕ} (x : M) (y : Fin n → M) : M := matrixToVec (x :> y)

theorem init_spec (s j : M) : (Seq (init s j) ∧ lh (init s j) = j) ∧
    ∀ i < j, entry (init s j) i = entry s i := by
  have h : ∃ t, Seq t ∧ lh t = j ∧ ∀ i < j, entry t i = entry s i := by
    simpa using DefFun.exists_code (f := fun v : Fin 2 → M ↦ entry (v 1) (v 0))
      (by show_definable) ![s] j
  classical
  have : init s j = h.choose := dite_eq_left h
  rw [this]
  exact ⟨⟨h.choose_spec.1, h.choose_spec.2.1⟩, h.choose_spec.2.2⟩

/-- The initial segments of a sequence are characterized by their length and their entries. -/
theorem eq_init_iff {s j t : M} :
    t = init s j ↔ Seq t ∧ lh t = j ∧ ∀ i < j, entry t i = entry s i := by
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := init_spec s j
  constructor
  · rintro rfl
    exact ⟨h₁, h₂, h₃⟩
  · rintro ⟨h₄, rfl, h₅⟩
    exact h₄.ext_znth h₁ h₂.symm fun i hi ↦ (h₅ i hi).trans (h₃ i hi).symm

theorem init_le {s t j : M} (ht : Seq t) (hj : j ≤ lh t) (h : ∀ i < j, entry s i = entry t i) :
    init s j ≤ t := by
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := init_spec s j
  refine le_of_subset fun p hp ↦ ?_
  rw [← pair_unpair p] at hp ⊢
  have hi : π₁ p < j := h₂ ▸ h₁.lt_lh_of_mem hp
  have h₄ : π₂ p = entry t (π₁ p) :=
    (h₁.znth_eq_of_mem hp).symm.trans ((h₃ _ hi).trans (h _ hi))
  rw [h₄]
  exact ht.znth (hi.trans_le hj)

@[definable_rule]
protected theorem DefFun.init {n : ℕ} {f g : (Fin n → M) → M} (hf : DefFun f) (hg : DefFun g) :
    DefFun fun v ↦ init (f v) (g v) := by
  refine .app₂ (f := fun s j ↦ P0032.init s j) (.graph (.congr
    (P := fun w : Fin 3 → M ↦ Seq (w 0) ∧ lh (w 0) = w 2 ∧ ∀ i < w 2,
      entry (w 0) i = entry (w 1) i) (by show_definable) fun w ↦ eq_init_iff.symm)) hf hg

theorem nth_tup_zero {n : ℕ} (x : M) (y : Fin n → M) : nth (tup x y) 0 = x := by
  simp

theorem nth_tup_succ {n : ℕ} (x : M) (y : Fin n → M) (k : Fin n) :
    nth (tup x y) ((k : ℕ) + 1) = y k := by
  have := matrixToVec_nth (x :> y) k.succ
  simpa only [Fin.val_succ, Nat.cast_succ, Matrix.cons_val_succ] using this

theorem le_tup {n : ℕ} (x : M) (y : Fin n → M) : x ≤ tup x y ∧ ∀ k, y k ≤ tup x y := by
  constructor
  · have := nth_le (tup x y) 0
    rwa [nth_tup_zero] at this
  · intro k
    have := nth_le (tup x y) ((k : ℕ) + 1)
    rwa [nth_tup_succ] at this

theorem tup_injective {n : ℕ} {x x' : M} {y y' : Fin n → M} (h : tup x y = tup x' y') :
    x = x' ∧ y = y' := by
  refine ⟨?_, funext fun k ↦ ?_⟩
  · rw [← nth_tup_zero x y, h, nth_tup_zero]
  · rw [← nth_tup_succ x y, h, nth_tup_succ]

/-! ### The definition -/

/-- Let `z` code the sequences `t₀, …, tₙ`, and let `a, b₁, …, bₙ` be their first entries. There are
`x, y₁, …, yₙ` such that `(t₀, x)` and `(tₖ, yₖ)` have the same table `c s`, and such that the table
`c m` of `(x, y, a, b, i)` belongs to `D`. In the paper this is a solution of `(m, i, D)` at the
level `s`. -/
def HasSolution (n : ℕ) (c : M → M → M) (m i D s z : M) : Prop :=
  ∃ (x : M) (y : Fin n → M), (∀ k : Fin n, c s ⟪nth z 0, x⟫ = c s ⟪nth z ((k : ℕ) + 1), y k⟫) ∧
    c m ⟪⟪tup x y, tup (entry (nth z 0) 0) fun k : Fin n ↦ entry (nth z ((k : ℕ) + 1)) 0⟫, i⟫ ∈ D

/-- Let `m ≤ e`, and consider the levels `s ≤ e` at which there are elements `x, y₁, …, yₙ` with the
same table `c s` whose tuple has the same table `c m` as `(a, b)`, for all parameters `i < s`. The
function that maps `m` to the largest such level is coded. -/
def RankCoded (e : M) (c : M → M → M) (n : ℕ) : Prop :=
  ∀ (a : M) (b : Fin n → M), ∃ f, ∀ m ≤ e, entry f m ≤ e ∧ ∀ s ≤ e,
    (s ≤ entry f m ↔ ∃ (x : M) (y : Fin n → M), (∀ k, c s x = c s (y k)) ∧
      ∀ i < s, c m ⟪tup x y, i⟫ = c m ⟪tup a b, i⟫)

/-- The tables decide whether there are solutions. -/
def TablesDecide (I : Set M) (c : M → M → M) (n : ℕ) : Prop :=
  ∀ m ∈ I, ∀ i ∈ I, ∀ D ∈ I, ∀ s ∈ I, ∃ q ∈ I, ∀ z z', c q z = c q z' →
    (HasSolution n c m i D s z ↔ HasSolution n c m i D s z')

/-- **Closure.** Elements `a, b₁, …, bₙ` with equal tables are the first entries of sequences
`a', b'₁, …, b'ₙ` with equal tables, such that the following holds. Every solution that cannot be
excluded by an initial segment of the sequences and by a table occurs among the entries, and each of
the tables `c m` is a common entry of the sequences, on an interval that contains the initial
segments of the sequences up to a given length. In the property (C4) of the paper the common entry
is a set of tuples without solutions in place of a table. -/
def HasClosure (I : Set M) (c : M → M → M) (n : ℕ) : Prop :=
  ∀ (a : M) (b : Fin n → M), (∀ s ∈ I, ∀ k, c s a = c s (b k)) →
    ∃ (a' : M) (b' : Fin n → M), entry a' 0 = a ∧ (∀ k, entry (b' k) 0 = b k) ∧
      (∀ s ∈ I, ∀ k, c s a' = c s (b' k)) ∧
      (∀ m ∈ I, ∀ i ∈ I, ∀ D ∈ I,
        (∃ j ∈ I, c m ⟪⟪tup (entry a' j) fun k ↦ entry (b' k) j, tup a b⟫, i⟫ ∈ D) ∨
        ∃ j ∈ I, 0 < j ∧ ∃ s ∈ I,
          ¬HasSolution n c m i D s (tup (init a' j) fun k ↦ init (b' k) j)) ∧
      ∀ m ∈ I, ∀ j ∈ I, ∃ i ∈ I, (∀ k, entry (b' k) i = entry a' i) ∧
        (tup (init a' j) fun k ↦ init (b' k) j) < lh (entry a' i) ∧
          ∀ u < lh (entry a' i), entry (entry a' i) u = c m u

/-- A **good cut**: what the proof needs to know about a cut `I`, a number `e ∉ I` and the tables
`c s u`. -/
structure IsGoodCut (I : Set M) (e : M) (c : M → M → M) : Prop where
  lt_mem {x y : M} : y ∈ I → x < y → x ∈ I
  exp_mem {x : M} : x ∈ I → Exp.exp x ∈ I
  pair_mem {x y : M} : x ∈ I → y ∈ I → ⟪x, y⟫ ∈ I
  natCast_mem (n : ℕ) : (n : M) ∈ I
  notMem : e ∉ I
  /-- `I` is strong. -/
  exists_bound (f : M) : ∃ b ∉ I, ∀ i ∈ I, entry f i ∈ I ∨ b < entry f i
  /-- The tables decide all formulas with parameters from `I`. -/
  eval_iff (φ : ArithmeticSemisentence 2) {i : M} (hi : i ∈ I) :
    ∃ s ∈ I, ∀ u u', c s u = c s u' → (M ⊧/![u, i] φ ↔ M ⊧/![u', i] φ)
  /-- The tables with standard numbers decide all formulas without parameters. -/
  eval_iff_nat (φ : ArithmeticSemisentence 1) :
    ∃ n : ℕ, ∀ u u', c n u = c n u' → (M ⊧/![u] φ ↔ M ⊧/![u'] φ)
  /-- For standard `n` the table `c n` is definable without parameters. -/
  invariant (n : ℕ) : DefFun fun v : Fin 1 → M ↦ c n (v 0)
  /-- There are few tables. -/
  exists_lt {s : M} (hs : s ∈ I) : ∃ N ∈ I, ∀ u, c s u < N
  mono {s s' : M} (hs : s ≤ s') (hs' : s' ≤ e) {u u' : M} : c s' u = c s' u' → c s u = c s u'
  exists_code {s : M} (hs : s ∈ I) (b : M) : ∃ f, ∀ u < b, entry f u = c s u
  /-- The largest levels in the definition of `RankCoded` are coded. -/
  exists_rank (n : ℕ) : RankCoded e c n
  exists_decides (n : ℕ) : TablesDecide I c n
  exists_closed (n : ℕ) : HasClosure I c n

end P0032
