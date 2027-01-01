module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Infix
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic.Linarith

/-!
# Trees and ladders in real-valued functions, and colourings of the binary tree

The first part has the definitions that are used in Question 3.3 of Conant and Terry (*Encoding
orders and trees in real-valued functions*, arXiv:2607.21761v1): ladders (`P0144.HasLadder`), trees
(`P0144.HasTree`), and the least sufficient height `T(k)` (`P0144.T`). Three small facts show that
the definitions work as they should. A tree contains trees of all smaller heights
(`P0144.HasTree.of_le`). The universes of `X` and `Y` do not matter (`P0144.T_eq_T_zero`). Finally,
a tree of height `t` does not always give a ladder of length `t + 1`
(`P0144.not_treeGivesLadder_succ`).

The second part has the reduction to colourings of the binary tree. A *colouring of height `H`*
(`P0144.IsColouring`) gives a colour to every pair of an inner node `s` and a leaf `u` of the binary
tree of height `H`. If `s` lies on the path to `u`, then the colour is the direction in which this
path continues after `s`. A *mixed ladder* (`P0144.IsMixedLadder`) has rows of two types. If a
function has a tree of height `H + 1` and scale `2δ` but no ladder of length `K + 2` and scale `δ`,
then there is a colouring of height `H` in which all mixed ladders have length at most `K`
(`P0144.HasTree.exists_colouring`).
-/

@[expose] public section

universe u v

namespace P0144

/-! ### Ladders and trees -/

section Definitions

variable {X : Type u} {Y : Type v}

/-- A `(k, δ)`-ladder for `f : X × Y → ℝ` consists of `x_1, …, x_k ∈ X`, `y_1, …, y_k ∈ Y` and
`r_1, …, r_k ∈ [0, 1]` such that `f (x_i, y_j) ≥ r_i + δ` for `i ≤ j`, and `f (x_i, y_j) ≤ r_i` for
`i > j`. -/
def HasLadder (f : X → Y → ℝ) (k : ℕ) (δ : ℝ) : Prop :=
  ∃ (x : Fin k → X) (y : Fin k → Y) (r : Fin k → ℝ), (∀ i, r i ∈ Set.Icc 0 1) ∧
    (∀ i j, i ≤ j → r i + δ ≤ f (x i) (y j)) ∧ ∀ i j, j < i → f (x i) (y j) ≤ r i

/-- A `(t, δ)`-tree for `f : X × Y → ℝ` consists of `x_σ ∈ X` and `r_σ ∈ [0, 1]` for each binary
sequence `σ` of length less than `t`, and `y_η ∈ Y` for each binary sequence `η` of length `t`, such
that `f (x_σ, y_η) ≤ r_σ` if `η` extends `σ` by `0`, and `f (x_σ, y_η) ≥ r_σ + δ` if `η` extends `σ`
by `1`. Here a binary sequence is a list of bits, `0` is `false`, `1` is `true`, and
`σ ++ [b] <+: η` says that `σ` followed by the bit `b` is an initial segment of `η`. -/
def HasTree (f : X → Y → ℝ) (t : ℕ) (δ : ℝ) : Prop :=
  ∃ (x : {σ : List Bool // σ.length < t} → X) (r : {σ : List Bool // σ.length < t} → ℝ)
    (y : {η : List Bool // η.length = t} → Y), (∀ σ, r σ ∈ Set.Icc 0 1) ∧
    ∀ σ η, (σ.1 ++ [false] <+: η.1 → f (x σ) (y η) ≤ r σ) ∧
      (σ.1 ++ [true] <+: η.1 → r σ + δ ≤ f (x σ) (y η))

end Definitions

/-- For all sets `X` and `Y`, all functions `f : X × Y → [0, 1]` and all `δ > 0`: if `f` has a
`(t, 2δ)`-tree, then `f` has a `(k, δ)`-ladder. -/
def TreeGivesLadder (t k : ℕ) : Prop :=
  ∀ (X : Type u) (Y : Type v) (f : X → Y → ℝ), (∀ x y, f x y ∈ Set.Icc 0 1) →
    ∀ δ : ℝ, 0 < δ → HasTree f t (2 * δ) → HasLadder f k δ

/-- The least sufficient height `T(k)`: the least `t` such that every function with a `(t, 2δ)`-tree
has a `(k, δ)`-ladder. By `P0144.isLeast_T`, there is such a number for every `k`. -/
noncomputable def T (k : ℕ) : ℕ := sInf {t | TreeGivesLadder.{u, v} t k}

section Basic

variable {X : Type u} {Y : Type v} {f : X → Y → ℝ} {k t t' : ℕ} {δ : ℝ}

/-- The empty ladder. -/
theorem hasLadder_zero (f : X → Y → ℝ) (δ : ℝ) : HasLadder f 0 δ :=
  ⟨Fin.elim0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

/-- A tree contains trees of all smaller heights. -/
theorem HasTree.of_le (h : HasTree f t' δ) (ht : t ≤ t') : HasTree f t δ := by
  obtain ⟨x, r, y, hr, hxy⟩ := h
  exact ⟨fun σ => x ⟨σ.1, σ.2.trans_le ht⟩, fun σ => r ⟨σ.1, σ.2.trans_le ht⟩,
    fun η => y ⟨η.1 ++ List.replicate (t' - t) false, by simp [η.2]; omega⟩, fun σ => hr _,
    fun σ η => ⟨fun h => (hxy _ _).1 (h.trans (List.prefix_append _ _)),
      fun h => (hxy _ _).2 (h.trans (List.prefix_append _ _))⟩⟩

theorem TreeGivesLadder.of_le (h : TreeGivesLadder.{u, v} t k) (ht : t ≤ t') :
    TreeGivesLadder.{u, v} t' k := fun X Y f hf δ hδ hT => h X Y f hf δ hδ (hT.of_le ht)

/-- The question does not depend on the universes of `X` and `Y`: a tree uses only finitely many
elements. -/
theorem treeGivesLadder_iff_zero : TreeGivesLadder.{u, v} t k ↔ TreeGivesLadder.{0, 0} t k := by
  constructor
  · intro h X Y f hf δ hδ hT
    obtain ⟨x, r, y, hr, hxy⟩ := hT
    obtain ⟨x', y', r', h1⟩ := h (ULift.{u} X) (ULift.{v} Y) (fun x y => f x.down y.down)
      (fun x y => hf _ _) δ hδ ⟨fun σ => ⟨x σ⟩, r, fun η => ⟨y η⟩, hr, hxy⟩
    exact ⟨fun i => (x' i).down, fun j => (y' j).down, r', h1⟩
  · intro h X Y f hf δ hδ hT
    obtain ⟨x, r, y, hr, hxy⟩ := hT
    obtain ⟨x', y', r', h1⟩ := h _ _ (fun σ η => f (x σ) (y η)) (fun _ _ => hf _ _) δ hδ
      ⟨fun σ => σ, r, fun η => η, hr, hxy⟩
    exact ⟨fun i => x (x' i), fun j => y (y' j), r', h1⟩

/-- The number `T(k)` does not depend on the universes of `X` and `Y`. -/
theorem T_eq_T_zero (k : ℕ) : T.{u, v} k = T.{0, 0} k := by
  simp only [T, treeGivesLadder_iff_zero.{u, v}]

/-- A tree of height `t` does not always give a ladder of length `t + 1`. For example, let
`f (σ, η) = 1` if `η` extends `σ` by `1`, and `f (σ, η) = 0` otherwise. This function has a
`(t, 1)`-tree but no `(t + 1, 1 / 2)`-ladder. -/
theorem not_treeGivesLadder_succ (t : ℕ) : ¬ TreeGivesLadder.{u, v} t (t + 1) := by
  classical
  rw [treeGivesLadder_iff_zero]
  intro h
  let f : {σ : List Bool // σ.length < t} → {η : List Bool // η.length = t} → ℝ :=
    fun σ η => if σ.1 ++ [true] <+: η.1 then 1 else 0
  have hf1 : ∀ {σ η}, σ.1 ++ [true] <+: η.1 → f σ η = 1 := fun h => by simp only [f, h, ite_true]
  have hf0 : ∀ {σ η}, ¬ σ.1 ++ [true] <+: η.1 → f σ η = 0 := fun h => by
    simp only [f, h, ite_false]
  have hf : ∀ σ η, f σ η ∈ Set.Icc 0 1 := fun σ η => by
    by_cases h : σ.1 ++ [true] <+: η.1
    · simp [hf1 h]
    · simp [hf0 h]
  have hT : HasTree f t (2 * (1 / 2)) := by
    refine ⟨id, fun _ => 0, id, fun _ => by simp, fun σ η => ⟨fun h0 => ?_, fun h1 => ?_⟩⟩
    · refine (hf0 fun h1 => ?_).le
      have h2 := (List.prefix_of_prefix_length_le h0 h1 (by simp)).eq_of_length (by simp)
      simp at h2
    · rw [id, id, hf1 h1]
      norm_num
  obtain ⟨x, y, r, hr, h1, h2⟩ := h _ _ f hf (1 / 2) (by norm_num) hT
  -- the rows of the ladder are different nodes on the path to the last column
  have h3 : ∀ i j, i ≤ j → (x i).1 ++ [true] <+: (y j).1 := fun i j hij => by
    by_contra h4
    have h5 := h1 i j hij
    rw [hf0 h4] at h5
    linarith [(hr i).1]
  have h4 : ∀ i j, j < i → ¬ (x i).1 ++ [true] <+: (y j).1 := fun i j hij h5 => by
    have h6 := h2 i j hij
    have h7 := h1 i i le_rfl
    rw [hf1 h5] at h6
    rw [hf1 (h3 i i le_rfl)] at h7
    linarith
  have h5 : Function.Injective fun i => (⟨(x i).1.length, (x i).2⟩ : Fin t) := fun i j hij => by
    have h6 : ∀ i, (x i).1 <+: (y (Fin.last t)).1 := fun i =>
      (List.prefix_append _ _).trans (h3 i _ (Fin.le_last i))
    have h7 : (x i).1.length = (x j).1.length := congrArg Fin.val hij
    have h8 : (x i).1 = (x j).1 :=
      (List.prefix_of_prefix_length_le (h6 i) (h6 j) h7.le).eq_of_length h7
    by_contra hne
    rcases lt_or_gt_of_ne hne with h9 | h9
    · exact h4 j i h9 (h8 ▸ h3 i i le_rfl)
    · exact h4 i j h9 (h8 ▸ h3 j j le_rfl)
  have h6 := Fintype.card_le_of_injective _ h5
  simp at h6

end Basic

/-! ### Colourings of the binary tree -/

/-- A node of the infinite binary tree, stored as the list of its bits with the *last* bit first.
So the two children of `s` are `false :: s` and `true :: s`, and `s <:+ u` (`s` is a suffix of `u`)
says that `s` lies on the path from the root to `u`, with `s = u` allowed. The leaves of the binary
tree of height `H` are the nodes of length `H`. -/
abbrev Node := List Bool

/-- A *colouring* of the pairs of an inner node `s` and a leaf `u` of the binary tree of height `H`:
the colour of `(s, u)` is the bit `b` if `u` lies above the child `b :: s` of `s`. Nothing is
assumed about the colours of the other pairs. -/
def IsColouring (c : Node → Node → Bool) (H : ℕ) : Prop :=
  ∀ (s u : Node) (b : Bool), u.length = H → b :: s <:+ u → c s u = b

/-- A *mixed ladder* of length `m`, with the rows `s 0, …, s (m - 1)` and the columns `v 0, …, v m`.
Each row `s i` is of one of two types.

* Type A: the columns `v j` with `j ≤ i` lie above the child `false :: s i`, and the columns `v j`
  with `i < j` have the colour `true` with `s i`.
* Type B: the columns `v j` with `j ≤ i` have the colour `false` with `s i`, and the columns `v j`
  with `i < j` lie above the child `true :: s i`.

If `c` is a colouring of height `H` and all columns are leaves, that is, they have length `H`, then
in both cases the colour of `(s i, v j)` is `true` if and only if `i < j`. -/
def IsMixedLadder (c : Node → Node → Bool) (m : ℕ) (s v : ℕ → Node) : Prop :=
  ∀ i < m, ((∀ j ≤ i, false :: s i <:+ v j) ∧ ∀ j ≤ m, i < j → c (s i) (v j) = true) ∨
    ((∀ j ≤ i, c (s i) (v j) = false) ∧ ∀ j ≤ m, i < j → true :: s i <:+ v j)

/-- All mixed ladders in the binary tree of height `H` have length at most `K`. -/
def MixedLadderBound (c : Node → Node → Bool) (H K : ℕ) : Prop :=
  ∀ (m : ℕ) (s v : ℕ → Node), (∀ j ≤ m, (v j).length = H) → IsMixedLadder c m s v → m ≤ K

section Reduction

variable {X : Type u} {Y : Type v} {f : X → Y → ℝ} {δ : ℝ}

/-- **From functions to colourings.** Let `f` be a function that has an `(H + 1, 2δ)`-tree but no
`(K + 2, δ)`-ladder. We consider the part of the tree above the node `1`, and we give the colour `1`
to a node `s` and a leaf `u` if `f (x_s, y_u) ≥ r_s + δ`. Then all mixed ladders have length at most
`K`, because a mixed ladder of length `K + 1`, together with the root as the first row, gives a
`(K + 2, δ)`-ladder for `f`. -/
theorem HasTree.exists_colouring (hf : ∀ x y, f x y ∈ Set.Icc 0 1) (hδ : 0 < δ) {H K : ℕ}
    (hT : HasTree f (H + 1) (2 * δ)) (hL : ¬ HasLadder f (K + 2) δ) :
    ∃ c : Node → Node → Bool, IsColouring c H ∧ MixedLadderBound c H K := by
  classical
  obtain ⟨x, r, y, hr, hxy⟩ := hT
  -- the inner nodes and the leaves above the node `1`
  let i₀ : {σ : List Bool // σ.length < H + 1} := ⟨[], Nat.succ_pos H⟩
  let nd : Node → {σ : List Bool // σ.length < H + 1} := fun s =>
    if h : (true :: s.reverse).length < H + 1 then ⟨true :: s.reverse, h⟩ else i₀
  let lf : Node → {η : List Bool // η.length = H + 1} := fun u =>
    if h : (true :: u.reverse).length = H + 1 then ⟨true :: u.reverse, h⟩
    else ⟨List.replicate (H + 1) true, List.length_replicate⟩
  have hlf : ∀ u : Node, u.length = H → (lf u).1 = true :: u.reverse := fun u hu => by
    simp [lf, hu]
  have hnd : ∀ s u : Node, ∀ b, u.length = H → b :: s <:+ u → (nd s).1 ++ [b] <+: (lf u).1 := by
    intro s u b hu hsu
    have h1 : s.length < H := hu ▸ hsu.length_le
    have h2 : (nd s).1 = true :: s.reverse := by simp [nd, h1]
    rw [h2, hlf u hu, List.cons_append, List.cons_prefix_cons]
    exact ⟨rfl, by simpa using hsu.reverse⟩
  have hlow : ∀ s u : Node, u.length = H → false :: s <:+ u → f (x (nd s)) (y (lf u)) ≤ r (nd s) :=
    fun s u hu hsu => (hxy (nd s) (lf u)).1 (hnd s u false hu hsu)
  have hhigh : ∀ s u : Node, u.length = H → true :: s <:+ u →
      r (nd s) + 2 * δ ≤ f (x (nd s)) (y (lf u)) :=
    fun s u hu hsu => (hxy (nd s) (lf u)).2 (hnd s u true hu hsu)
  have hroot : ∀ u : Node, u.length = H → r i₀ + 2 * δ ≤ f (x i₀) (y (lf u)) := fun u hu =>
    (hxy i₀ (lf u)).2 (by simp [i₀, hlf u hu])
  refine ⟨fun s u => decide (r (nd s) + δ ≤ f (x (nd s)) (y (lf u))), fun s u b hu hsu => ?_,
    fun m s v hv hlad => ?_⟩
  · cases b
    · have := hlow s u hu hsu
      exact decide_eq_false (by linarith)
    · have := hhigh s u hu hsu
      exact decide_eq_true (by linarith)
  · by_contra hm
    push Not at hm
    refine hL ?_
    -- the rows of the mixed ladder, with their thresholds
    have hrow : ∀ i < m, ∃ ρ ∈ Set.Icc (0 : ℝ) 1, (∀ j ≤ i, f (x (nd (s i))) (y (lf (v j))) ≤ ρ) ∧
        ∀ j ≤ m, i < j → ρ + δ ≤ f (x (nd (s i))) (y (lf (v j))) := by
      intro i hi
      rcases hlad i hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨r (nd (s i)), hr _, fun j hj => hlow _ _ (hv j (by omega)) (h1 j hj),
          fun j hj hij => of_decide_eq_true (h2 j hj hij)⟩
      · have h3 : ∀ j ≤ m, i < j → r (nd (s i)) + 2 * δ ≤ f (x (nd (s i))) (y (lf (v j))) :=
          fun j hj hij => hhigh _ _ (hv j hj) (h2 j hj hij)
        have h4 := h3 m le_rfl hi
        have h5 := (hf (x (nd (s i))) (y (lf (v m)))).2
        have h6 := (hr (nd (s i))).1
        refine ⟨r (nd (s i)) + δ, ⟨by linarith, by linarith⟩, fun j hj => ?_, fun j hj hij => ?_⟩
        · exact (not_le.1 (of_decide_eq_false (h1 j hj))).le
        · have := h3 j hj hij
          linarith
    choose! ρ hρ hρ1 hρ2 using hrow
    refine ⟨Fin.cons (x i₀) fun i : Fin (K + 1) => x (nd (s i)), fun j => y (lf (v j)),
      Fin.cons (r i₀) fun i : Fin (K + 1) => ρ i, fun i => ?_, fun i j => ?_, fun i j => ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hr i₀
      · simpa using hρ i (by omega)
    · refine Fin.cases (fun _ => ?_) (fun i hij => ?_) i
      · have := hroot (v j) (hv j (by omega))
        simp only [Fin.cons_zero]
        linarith
      · simp only [Fin.cons_succ]
        exact hρ2 i (by omega) j (by omega) (by simpa [Fin.le_def, Nat.succ_le_iff] using hij)
    · refine Fin.cases (fun h => absurd h (Fin.not_lt_zero j)) (fun i hij => ?_) i
      simp only [Fin.cons_succ]
      exact hρ1 i (by omega) j (by simpa [Fin.lt_def, Nat.lt_succ_iff] using hij)

end Reduction

end P0144
