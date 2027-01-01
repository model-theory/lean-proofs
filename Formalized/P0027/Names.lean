module

public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Order.Interval.Finset.Nat

/-!
# P0027: names and tree maps

This is the first part of the proof of Shelah's theorem in `Formalized.P0027.Family`. It is about
functions from the set of all branches of a tree to the sets of natural numbers.

## The tree

We regard `ℕ` as a tree with the root `0`. The predecessor of `m > 0` is `P0027.par m`, and `m` is a
*child* of `p` if `m > 0` and `par m = p`. The predecessor of `m` is smaller than `m`, and every
number has infinitely many children. Apart from this, we shall use only that the function `par` is
primitive recursive. We say that `m` lies *above* `p` if one gets from `m` to `p` by taking
predecessors (`P0027.Below p m`). In particular, every number lies above itself. A *branch*
(`P0027.IsBranch`) is an infinite set `x` that contains `0` and the predecessors of its elements,
and in which the larger one of two elements always lies above the smaller one. So
`x = {x₀ < x₁ < ⋯}` with `x₀ = 0`, and `xₖ` is the predecessor of `xₖ₊₁`.

## Names

A *name* (`P0027.IsName`) is a sequence `F` of sets of natural numbers such that `F m` and
`F (par m)` have the same elements below `m`, for all `m > 0`. It describes a function on the set of
all branches: for every branch `x` there is exactly one set that has the same elements below `m` as
`F m`, for all `m ∈ x` (`P0027.mem_val`). This set is the *value* `F(x)` of `F` at `x`, and we write
it as `P0027.val F x`. For example, the paths `{p | Below p m}` form a name whose value at `x` is
`x` (`P0027.val_pathName`).

## Tree maps

A *tree map* (`P0027.IsTreeMap`) is a function `φ : ℕ → ℕ` such that for every `m > 0` the number
`φ m` lies above a child `a` of `φ (par m)` with `a ≥ m`. With tree maps we pass to a part of the
tree and number its elements anew. An element may get several numbers, so a tree map need not be
one-to-one. We need the following facts, where `φ` and `ψ` are tree maps, `x` is a branch and `F` is
a name.

* If `q` lies above `p`, then `φ q` lies above `φ p` (`P0027.IsTreeMap.below`), and `φ ∘ ψ` is a
  tree map (`P0027.IsTreeMap.comp`).
* There is exactly one branch that contains the numbers `φ m` with `m ∈ x`. We write it as
  `P0027.hat φ x`; see `P0027.IsBranch.hat`, and `P0027.IsBranch.eq_of_subset` for the uniqueness.
  If `a` is an element of `x` different from `0`, then the next element of `hat φ x` after
  `φ (par a)` is at least `a` (`P0027.hat_next`).
* The sequence of the sets `F (φ m)` is a name (`P0027.IsName.comp`), and its value at `x` is the
  value of `F` at `hat φ x` (`P0027.val_comp`).
-/

@[expose] public section

open Set

namespace P0027

/-! ### The tree -/

/-- The predecessor of `m > 0` in the tree. (The value at `0` is `0`, and it plays no role.) -/
def par (m : ℕ) : ℕ := (Nat.unpair (m - 1)).1

theorem par_lt {m : ℕ} (hm : 0 < m) : par m < m := by
  have := Nat.unpair_left_le (m - 1)
  unfold par; omega

theorem par_zero : par 0 = 0 := by simp [par]

/-- Every number has arbitrarily large children. -/
theorem exists_child (p n : ℕ) : ∃ a, n < a ∧ 0 < a ∧ par a = p :=
  ⟨Nat.pair p n + 1, Nat.lt_succ_of_le (Nat.right_le_pair p n), Nat.succ_pos _, by simp [par]⟩

/-- `Below p m` says that the number `m` lies above `p` in the tree: `p` is `m` or its predecessor,
or the predecessor of its predecessor, and so on. -/
inductive Below : ℕ → ℕ → Prop
  | refl (p : ℕ) : Below p p
  | step {p m : ℕ} (hm : 0 < m) (h : Below p (par m)) : Below p m

theorem Below.le {p m : ℕ} (h : Below p m) : p ≤ m := by
  induction h with
  | refl => exact le_rfl
  | step hm _ ih => exact ih.trans (par_lt hm).le

theorem Below.trans {p q m : ℕ} (h : Below p q) (h' : Below q m) : Below p m := by
  induction h' with
  | refl => exact h
  | step hm _ ih => exact .step hm ih

theorem Below.zero (m : ℕ) : Below 0 m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | h
    · exact .refl 0
    · exact .step h (ih _ (par_lt h))

theorem Below.par {m : ℕ} (hm : 0 < m) : Below (P0027.par m) m := .step hm (.refl _)

/-- Of two numbers below `m`, the larger one lies above the smaller one. -/
theorem Below.comparable {p q m : ℕ} (hp : Below p m) (hq : Below q m) (hpq : p ≤ q) :
    Below p q := by
  induction hq with
  | refl => exact hp
  | @step m hm h ih =>
    cases hp with
    | refl => exact absurd ((h.le.trans_lt (par_lt hm))) (not_lt.2 hpq)
    | step _ h' => exact ih h'

/-! ### Names, branches and values -/

/-- A sequence `F` of sets of natural numbers is a *name* if the sets `F m` and `F (par m)` have the
same elements below `m`, for all `m > 0`. -/
def IsName (F : ℕ → Set ℕ) : Prop := ∀ m, 0 < m → ∀ v < m, (v ∈ F m ↔ v ∈ F (par m))

theorem IsName.of_below {F : ℕ → Set ℕ} (hF : IsName F) {a m : ℕ} (h : Below a m) :
    ∀ v < a, (v ∈ F m ↔ v ∈ F a) := by
  induction h with
  | refl => exact fun _ _ => Iff.rfl
  | step hm h ih =>
    exact fun v hv => (hF _ hm v (hv.trans_le (h.le.trans (par_lt hm).le))).trans (ih v hv)

/-- A *branch* of the tree: an infinite set `{x₀ < x₁ < ⋯}` such that `x₀ = 0`, and `xₖ` is the
predecessor of `xₖ₊₁` for all `k`. -/
structure IsBranch (x : Set ℕ) : Prop where
  zero : 0 ∈ x
  par_mem : ∀ m ∈ x, 0 < m → par m ∈ x
  inf : x.Infinite
  chain : ∀ p ∈ x, ∀ q ∈ x, p ≤ q → Below p q

theorem IsBranch.exists_gt {x : Set ℕ} (hx : IsBranch x) (n : ℕ) : ∃ m ∈ x, n < m :=
  hx.inf.exists_gt n

/-- If one branch contains another one, then they are equal. -/
theorem IsBranch.eq_of_subset {x y : Set ℕ} (hx : IsBranch x) (hy : IsBranch y) (h : x ⊆ y) :
    x = y := by
  refine h.antisymm fun p hp => ?_
  obtain ⟨m, hm, hpm⟩ := hx.exists_gt p
  have hpm' := hy.chain p hp m (h hm) hpm.le
  clear hpm hp
  induction hpm' with
  | refl => exact hm
  | step h0 _ ih => exact ih (hx.par_mem _ hm h0)

/-- Between an element `c` of a branch and its predecessor there is no other element of the
branch. -/
theorem IsBranch.consecutive {x : Set ℕ} (hx : IsBranch x) {c : ℕ} (hc : c ∈ x) :
    ∀ s ∈ x, ¬ (par c < s ∧ s < c) := fun s hs ⟨h1, h2⟩ => by
  cases hx.chain s hs c hc h2.le with
  | refl => exact lt_irrefl _ h2
  | step _ h => exact absurd h.le (not_le.2 h1)

/-- Two different branches have only finitely many common elements. -/
theorem IsBranch.inter_finite {x y : Set ℕ} (hx : IsBranch x) (hy : IsBranch y) (h : x ≠ y) :
    (x ∩ y).Finite := by
  by_contra hinf
  have hxy : IsBranch (x ∩ y) :=
    ⟨⟨hx.zero, hy.zero⟩, fun m hm h0 => ⟨hx.par_mem m hm.1 h0, hy.par_mem m hm.2 h0⟩, hinf,
      fun p hp q hq hpq => hx.chain p hp.1 q hq.1 hpq⟩
  exact h ((hxy.eq_of_subset hx inter_subset_left).symm.trans
    (hxy.eq_of_subset hy inter_subset_right))

/-- The *value* `F(x)` of a name `F` at a branch `x`. It is the set that has the same elements below
`m` as `F m`, for all `m ∈ x`; see `P0027.mem_val`. -/
def val (F : ℕ → Set ℕ) (x : Set ℕ) : Set ℕ := {v | ∃ m ∈ x, v < m ∧ v ∈ F m}

/-- The property that defines the value: if `m` belongs to the branch `x`, then the value of `F` at
`x` has the same elements below `m` as the set `F m`. -/
theorem mem_val {F : ℕ → Set ℕ} (hF : IsName F) {x : Set ℕ} (hx : IsBranch x) {m v : ℕ}
    (hm : m ∈ x) (hv : v < m) : v ∈ val F x ↔ v ∈ F m := by
  refine ⟨fun ⟨q, hq, hvq, h⟩ => ?_, fun h => ⟨m, hm, hv, h⟩⟩
  rcases le_total m q with h1 | h1
  · exact (hF.of_below (hx.chain m hm q hq h1) v hv).1 h
  · exact (hF.of_below (hx.chain q hq m hm h1) v hvq).2 h

/-- Below an element `a` of the branch, the value also agrees with the set `F (par a)`. -/
theorem mem_val_par {F : ℕ → Set ℕ} (hF : IsName F) {x : Set ℕ} (hx : IsBranch x) {a v : ℕ}
    (ha : a ∈ x) (hv : v < a) : v ∈ val F x ↔ v ∈ F (par a) :=
  (mem_val hF hx ha hv).trans (hF a (Nat.zero_lt_of_lt hv) v hv)

theorem val_const (A : Set ℕ) {x : Set ℕ} (hx : IsBranch x) : val (fun _ => A) x = A := by
  ext v
  exact ⟨fun ⟨_, _, _, h⟩ => h, fun h => by
    obtain ⟨m, hm, hvm⟩ := hx.exists_gt v
    exact ⟨m, hm, hvm, h⟩⟩

theorem IsName.compl {F : ℕ → Set ℕ} (hF : IsName F) : IsName fun m => (F m)ᶜ :=
  fun m hm v hv => not_congr (hF m hm v hv)

theorem IsName.inter {F F' : ℕ → Set ℕ} (hF : IsName F) (hF' : IsName F') :
    IsName fun m => F m ∩ F' m :=
  fun m hm v hv => and_congr (hF m hm v hv) (hF' m hm v hv)

theorem val_compl {F : ℕ → Set ℕ} (hF : IsName F) {x : Set ℕ} (hx : IsBranch x) :
    val (fun m => (F m)ᶜ) x = (val F x)ᶜ := by
  ext v
  obtain ⟨m, hm, hvm⟩ := hx.exists_gt v
  rw [mem_val hF.compl hx hm hvm, mem_compl_iff, mem_compl_iff, mem_val hF hx hm hvm]

theorem val_inter {F F' : ℕ → Set ℕ} (hF : IsName F) (hF' : IsName F') {x : Set ℕ}
    (hx : IsBranch x) : val (fun m => F m ∩ F' m) x = val F x ∩ val F' x := by
  ext v
  obtain ⟨m, hm, hvm⟩ := hx.exists_gt v
  rw [mem_val (hF.inter hF') hx hm hvm, mem_inter_iff, mem_inter_iff, mem_val hF hx hm hvm,
    mem_val hF' hx hm hvm]

/-- The name that consists of the paths `{p | Below p m}`. -/
def pathName (m : ℕ) : Set ℕ := {p | Below p m}

theorem pathName_isName : IsName pathName := by
  intro m hm v hv
  refine ⟨fun h => ?_, fun h => Below.step hm h⟩
  cases h with
  | refl => exact absurd hv (lt_irrefl _)
  | step _ h => exact h

theorem pathName_finite (m : ℕ) : (pathName m).Finite := (finite_Iic m).subset fun _ h => h.le

/-- The value of the name of all paths at the branch `x` is `x` itself. -/
theorem val_pathName {x : Set ℕ} (hx : IsBranch x) : val pathName x = x := by
  ext v
  constructor
  · rintro ⟨m, hm, -, h⟩
    change Below v m at h
    induction h with
    | refl => exact hm
    | step h0 _ ih => exact ih (hx.par_mem _ hm h0)
  · intro hv
    obtain ⟨m, hm, hvm⟩ := hx.exists_gt v
    exact ⟨m, hm, hvm, hx.chain v hv m hm hvm.le⟩

/-! ### Tree maps -/

/-- A function `φ : ℕ → ℕ` is a *tree map* if for every `m > 0` the number `φ m` lies above a child
`a` of `φ (par m)` with `a ≥ m`. It need not be one-to-one. -/
def IsTreeMap (φ : ℕ → ℕ) : Prop :=
  ∀ m, 0 < m → ∃ a, 0 < a ∧ par a = φ (par m) ∧ m ≤ a ∧ Below a (φ m)

theorem IsTreeMap.id : IsTreeMap id := fun m hm => ⟨m, hm, rfl, le_rfl, .refl m⟩

/-- Tree maps preserve the order of the tree. -/
theorem IsTreeMap.below {φ : ℕ → ℕ} (hφ : IsTreeMap φ) {p m : ℕ} (h : Below p m) :
    Below (φ p) (φ m) := by
  induction h with
  | refl => exact .refl _
  | step hm _ ih =>
    obtain ⟨a, ha, hpa, -, hab⟩ := hφ _ hm
    exact (ih.trans (.step ha (hpa ▸ .refl _))).trans hab

/-- The composition of two tree maps is a tree map. -/
theorem IsTreeMap.comp {φ ψ : ℕ → ℕ} (hφ : IsTreeMap φ) (hψ : IsTreeMap ψ) :
    IsTreeMap (φ ∘ ψ) := by
  intro m hm
  obtain ⟨a, ha, hpa, hma, hab⟩ := hψ m hm
  obtain ⟨a', ha', hpa', haa', hab'⟩ := hφ a ha
  exact ⟨a', ha', by simp [hpa', hpa], hma.trans haa', hab'.trans (hφ.below hab)⟩

theorem IsTreeMap.le {φ : ℕ → ℕ} (hφ : IsTreeMap φ) (m : ℕ) : m ≤ φ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Nat.zero_le _
  · obtain ⟨a, -, -, hma, hab⟩ := hφ m hm
    exact hma.trans hab.le

theorem IsTreeMap.zero_lt {φ : ℕ → ℕ} (hφ : IsTreeMap φ) {m : ℕ} (hm : 0 < m) : φ 0 < φ m := by
  obtain ⟨a, ha, hpa, -, hab⟩ := hφ m hm
  calc φ 0 ≤ φ (par m) := (hφ.below (.zero _)).le
    _ = par a := hpa.symm
    _ < a := par_lt ha
    _ ≤ φ m := hab.le

/-- The branch `φ̂(x)` that contains all numbers `φ m` with `m ∈ x`. -/
def hat (φ : ℕ → ℕ) (x : Set ℕ) : Set ℕ := {p | ∃ q ∈ x, Below p (φ q)}

/-- If `φ` is a tree map and `x` is a branch, then `hat φ x` is a branch. By
`P0027.IsBranch.eq_of_subset` it is the only one that contains all numbers `φ m` with `m ∈ x`. -/
theorem IsBranch.hat {x : Set ℕ} (hx : IsBranch x) {φ : ℕ → ℕ} (hφ : IsTreeMap φ) :
    IsBranch (hat φ x) where
  zero := ⟨0, hx.zero, .zero _⟩
  par_mem := fun m ⟨q, hq, h⟩ hm => ⟨q, hq, (Below.par hm).trans h⟩
  inf := infinite_of_forall_exists_gt fun n => by
    obtain ⟨m, hm, hnm⟩ := hx.exists_gt n
    exact ⟨φ m, ⟨m, hm, .refl _⟩, hnm.trans_le (hφ.le m)⟩
  chain := fun p ⟨q, hq, h⟩ p' ⟨q', hq', h'⟩ hpp' => by
    rcases le_total q q' with hqq | hqq
    · exact (h.trans (hφ.below (hx.chain _ hq _ hq' hqq))).comparable h' hpp'
    · exact h.comparable (h'.trans (hφ.below (hx.chain _ hq' _ hq hqq))) hpp'

/-- If `a` is an element of the branch `x` different from `0`, then the next element `c` of
`hat φ x` after `φ (par a)` is at least `a`. -/
theorem hat_next {φ : ℕ → ℕ} (hφ : IsTreeMap φ) {x : Set ℕ} {a : ℕ} (ha : a ∈ x) (h0 : 0 < a) :
    ∃ c ∈ hat φ x, 0 < c ∧ par c = φ (par a) ∧ a ≤ c := by
  obtain ⟨c, hc, hpc, hac, h⟩ := hφ a h0
  exact ⟨c, ⟨a, ha, h⟩, hc, hpc, hac⟩

/-- The composition of a name with a tree map is a name. -/
theorem IsName.comp {F : ℕ → Set ℕ} (hF : IsName F) {φ : ℕ → ℕ} (hφ : IsTreeMap φ) :
    IsName fun m => F (φ m) := by
  intro m hm v hv
  obtain ⟨a, ha, hpa, hma, hab⟩ := hφ m hm
  rw [hF.of_below hab v (hv.trans_le hma), hF a ha v (hv.trans_le hma), hpa]

/-- The value of `F ∘ φ` at the branch `x` is the value of `F` at the branch `hat φ x`. -/
theorem val_comp {F : ℕ → Set ℕ} (hF : IsName F) {φ : ℕ → ℕ} (hφ : IsTreeMap φ) {x : Set ℕ}
    (hx : IsBranch x) : val (fun m => F (φ m)) x = val F (hat φ x) := by
  ext v
  constructor
  · rintro ⟨m, hm, hvm, h⟩
    exact ⟨φ m, ⟨m, hm, .refl _⟩, hvm.trans_le (hφ.le m), h⟩
  · intro h
    obtain ⟨m, hm, hvm⟩ := hx.exists_gt v
    exact ⟨m, hm, hvm,
      (mem_val hF (hx.hat hφ) ⟨m, hm, .refl _⟩ (hvm.trans_le (hφ.le m))).1 h⟩

end P0027
