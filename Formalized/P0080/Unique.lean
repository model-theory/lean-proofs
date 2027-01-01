module

public import Formalized.P0080.Dimension

/-!
# The uniqueness of the dimension function

Let `M` be a tame structure (`P0080.Tame`) that expands an ordered group. We show that every
dimension function on `M` agrees with the topological dimension on the definable sets
(`P0080.Tame.eq_dimTop`). For d-minimal structures this is a theorem of Fujita (*Cardinality of the
sets of dimension functions in ordered structures*, arXiv:2512.10154v2, Theorem 3.10). It follows
that a function is a dimension function if and only if it agrees with the topological dimension on
the definable sets (`P0080.Tame.isDimensionFunction_iff`).

Let `dim` be a dimension function on `M`. The main tool is to compute the dimension of a definable
relation on `M` in two ways, starting from the first or from the second coordinate
(`P0080.IsDimensionFunction.dim_fst_add_eq_dim_snd_add`).

1. Intervals have dimension `1` (`P0080.IsDimensionFunction.dim_Ioo`). Suppose that this is false.
   The dimension is invariant under translations, so there is some `t₀ > 0` such that the interval
   `(0, t₀)` has dimension `0`. If `(0, t)` has dimension `0`, then so has `(0, t + t₀)`. By
   definable completeness, all intervals `(0, t)` have dimension `0`. Now consider the pairs
   `(x, y)` with `0 < y < x`. For fixed `x`, the elements `y` form an interval of dimension `0`. For
   fixed `y`, the elements `x` form a half-line, and half-lines have dimension `1`. So the set of
   these pairs has dimension `1 + 0` and also dimension `1 + 1`, a contradiction.
2. If a definable set `D ⊆ M` is discrete, then its dimension is at most `0`
   (`P0080.IsDimensionFunction.dim_le_zero_of_isolated`). Consider the pairs `(d, y)` such that
   `d ∈ D` and `y` lies between `d` and the next point of `D`. For fixed `d`, the elements `y` form
   a set that contains an interval. For fixed `y` there is at most one `d`. So `dim D + 1` is the
   dimension of a subset of `M`, and this is at most `1`.
3. In a tame structure, a definable subset of `M` with empty interior is the union of finitely many
   definable discrete sets. So its dimension is at most `0`. This determines the dimension of all
   definable subsets of `M` (`P0080.IsDimensionFunction.dim_eq_one`,
   `P0080.IsDimensionFunction.dim_eq_zero`).
4. By the axiom about fibres, a dimension function is determined by its values on the definable
   subsets of `M` (`P0080.IsDimensionFunction.eq_of_forall_one`).
-/

@[expose] public section

open Set

namespace P0080

open FirstOrder FirstOrder.Language

/-! ### Consequences of the axioms -/

section Axioms

variable {L : Language} {M : Type*} [L.Structure M]
  {dim dim' : ∀ {n : ℕ}, Set (Fin n → M) → WithBot ℕ} {n : ℕ}

/-- The fibres of a definable set are definable. -/
theorem definable_fiber {X : Set (Fin (n + 1) → M)} (hX : (univ : Set M).Definable L X)
    (a : Fin n → M) : (univ : Set M).Definable L (fiber X a) := by
  have hX := isDefinableSet_iff_definable.2 hX
  refine isDefinableSet_iff_definable.1 ?_
  unfold IsDefinableSet fiber
  simp only [mem_ofPred_eq]
  fun_prop (disch := assumption)

/-- The part of a definable set of `(n + 1)`-tuples that lies over a definable set of `n`-tuples is
definable. -/
theorem definable_inter_preimage_init {X : Set (Fin (n + 1) → M)} {A : Set (Fin n → M)}
    (hX : (univ : Set M).Definable L X) (hA : (univ : Set M).Definable L A) :
    (univ : Set M).Definable L (X ∩ (Fin.init : (Fin (n + 1) → M) → Fin n → M) ⁻¹' A) :=
  hX.inter (hA.preimage_comp Fin.castSucc)

/-- Points of `M ^ n` are definable. -/
theorem definable_singleton (a : Fin n → M) : (univ : Set M).Definable L {a} := by
  refine isDefinableSet_iff_definable.1 ?_
  simp only [IsDefinableSet, mem_singleton_iff, funext_iff]
  fun_prop

/-- The set `P0080.fiberDimEq dim X i` depends only on the dimensions of the fibres of `X`. -/
theorem fiberDimEq_congr {X : Set (Fin (n + 1) → M)}
    (h : ∀ a, dim (fiber X a) = dim' (fiber X a)) (i : ℕ) :
    fiberDimEq dim X i = fiberDimEq dim' X i := by
  simp only [fiberDimEq, h]

/-- The axioms depend only on the values of the function on the definable sets. -/
theorem IsDimensionFunction.congr (h : IsDimensionFunction L M dim)
    (hd : ∀ {n : ℕ} {X : Set (Fin n → M)}, (Set.univ : Set M).Definable L X → dim' X = dim X) :
    IsDimensionFunction L M dim' := by
  have hfib {n : ℕ} {X : Set (Fin (n + 1) → M)} (hX : (Set.univ : Set M).Definable L X) (i : ℕ) :
      fiberDimEq dim' X i = fiberDimEq dim X i :=
    fiberDimEq_congr (fun a => hd (definable_fiber hX a)) i
  exact {
    empty n := (hd definable_empty).trans (h.empty n)
    univ := (hd definable_univ).trans h.univ
    singleton a := (hd (definable_singleton a)).trans (h.singleton a)
    union hX hY := by rw [hd hX, hd hY, hd (hX.union hY), h.union hX hY]
    perm hX σ := by rw [hd hX, hd (hX.image_comp_equiv σ), h.perm hX σ]
    definable_fiberDimEq hX i hi := by rw [hfib hX]; exact h.definable_fiberDimEq hX hi
    fiber hX i hi := by
      rw [hfib hX, hd (h.definable_fiberDimEq hX hi),
        hd (definable_inter_preimage_init hX (h.definable_fiberDimEq hX hi)), h.fiber hX hi] }

/-- A dimension function is monotone. -/
theorem IsDimensionFunction.mono (h : IsDimensionFunction L M dim) {X Y : Set (Fin n → M)}
    (hX : (Set.univ : Set M).Definable L X) (hY : (Set.univ : Set M).Definable L Y) (hXY : X ⊆ Y) :
    dim X ≤ dim Y := by
  have := h.union hX hY
  rw [union_eq_right.2 hXY] at this
  exact (le_max_left _ _).trans this.ge

/-- A definable subset of `M ^ 1` has dimension at most `1`. -/
theorem IsDimensionFunction.le_one (h : IsDimensionFunction L M dim) {X : Set (Fin 1 → M)}
    (hX : (Set.univ : Set M).Definable L X) : dim X ≤ 1 :=
  h.univ ▸ h.mono hX definable_univ (subset_univ X)

/-- A definable subset of `M ^ 1` has dimension `1`, or it has dimension at most `0`. -/
theorem IsDimensionFunction.eq_one_or_le_zero (h : IsDimensionFunction L M dim)
    {X : Set (Fin 1 → M)} (hX : (Set.univ : Set M).Definable L X) : dim X = 1 ∨ dim X ≤ 0 :=
  (h.le_one hX).eq_or_lt.imp_right Nat.WithBot.lt_one_iff_le_zero.1

/-- A nonempty definable subset of `M ^ 1` has dimension at least `0`. -/
theorem IsDimensionFunction.zero_le (h : IsDimensionFunction L M dim) {X : Set (Fin 1 → M)}
    (hX : (Set.univ : Set M).Definable L X) (hne : X.Nonempty) : 0 ≤ dim X := by
  obtain ⟨a, ha⟩ := hne
  exact h.singleton a ▸ h.mono (definable_singleton a) hX (singleton_subset_iff.2 ha)

/-- The space `M ^ 0`, which has only one point, has dimension `0`. This follows from the axiom
about fibres. -/
theorem IsDimensionFunction.dim_univ_zero (h : IsDimensionFunction L M dim) :
    dim (Set.univ : Set (Fin 0 → M)) = 0 := by
  obtain ⟨a⟩ : Nonempty M := by
    by_contra hM
    have := h.univ
    rw [not_nonempty_iff] at hM
    rw [univ_eq_empty_iff.2 inferInstance, h.empty] at this
    exact WithBot.bot_ne_one this
  -- A point of `M ^ 1` is equal to its fibre over the point of `M ^ 0`.
  let Z : Set (Fin 1 → M) := {fun _ => a}
  have hZ : dim Z = 0 := h.singleton _
  have hf (b : Fin 0 → M) : P0080.fiber Z b = Z := by
    ext y
    rw [P0080.fiber, mem_ofPred_eq, Subsingleton.elim b (Fin.init y)]
    exact iff_of_eq (congrArg (· ∈ Z) (Fin.snoc_init_self y))
  have hA : fiberDimEq dim Z 0 = Set.univ := eq_univ_of_forall fun b =>
    ⟨⟨_, rfl, Subsingleton.elim _ _⟩, by rw [hf]; exact hZ.trans Nat.cast_zero.symm⟩
  have := h.fiber (n := 0) (X := Z) (definable_singleton _) zero_le_one
  rw [hA, preimage_univ, inter_univ, hZ, Nat.cast_zero, add_zero] at this
  exact this.symm

/-- The dimension of a definable set of `(n + 1)`-tuples is determined by the dimensions of its
fibres and by the dimensions of definable sets of `n`-tuples. -/
theorem IsDimensionFunction.eq_max (h : IsDimensionFunction L M dim) {X : Set (Fin (n + 1) → M)}
    (hX : (Set.univ : Set M).Definable L X) :
    dim X = max (dim (fiberDimEq dim X 0)) (dim (fiberDimEq dim X 1) + 1) := by
  have h₀ := h.definable_fiberDimEq hX zero_le_one
  have h₁ := h.definable_fiberDimEq hX le_rfl
  have hu : X = X ∩ Fin.init ⁻¹' fiberDimEq dim X 0 ∪ X ∩ Fin.init ⁻¹' fiberDimEq dim X 1 := by
    rw [← inter_union_distrib_left]
    refine (inter_eq_left.2 fun x hx => ?_).symm
    have hf := definable_fiber hX (Fin.init x)
    have hne : (P0080.fiber X (Fin.init x)).Nonempty :=
      ⟨fun _ => x (Fin.last n), by rwa [P0080.fiber, mem_ofPred_eq, Fin.snoc_init_self]⟩
    exact (h.eq_one_or_le_zero hf).symm.imp
      (fun h₂ => ⟨mem_image_of_mem _ hx, h₂.antisymm (h.zero_le hf hne)⟩)
      fun h₂ => ⟨mem_image_of_mem _ hx, h₂⟩
  conv_lhs => rw [hu, h.union (definable_inter_preimage_init hX h₀)
    (definable_inter_preimage_init hX h₁), h.fiber hX zero_le_one, h.fiber hX le_rfl]
  rw [Nat.cast_zero, add_zero, Nat.cast_one]

/-- Two dimension functions that agree on the definable subsets of `M ^ 1` agree on all definable
sets. -/
theorem IsDimensionFunction.eq_of_forall_one (h : IsDimensionFunction L M dim)
    (h' : IsDimensionFunction L M dim')
    (h₁ : ∀ {X : Set (Fin 1 → M)}, (Set.univ : Set M).Definable L X → dim X = dim' X)
    {X : Set (Fin n → M)} (hX : (Set.univ : Set M).Definable L X) : dim X = dim' X := by
  induction n with
  | zero =>
    obtain rfl | hne := X.eq_empty_or_nonempty
    · rw [h.empty, h'.empty]
    · rw [Subsingleton.eq_univ_of_nonempty hne, h.dim_univ_zero, h'.dim_univ_zero]
  | succ n ih =>
    have hf := fiberDimEq_congr fun a => h₁ (definable_fiber hX a)
    rw [h.eq_max hX, h'.eq_max hX, hf, hf, ih (h'.definable_fiberDimEq hX zero_le_one),
      ih (h'.definable_fiberDimEq hX le_rfl)]

/-! ### The dimension of a relation -/

/-- A subset of `M`, regarded as a subset of `M ^ 1`. -/
def toPowOne {M : Type*} (S : Set M) : Set (Fin 1 → M) := {v | v 0 ∈ S}

/-- A subset of `M` is definable if and only if it is definable as a subset of `M ^ 1`. -/
theorem definable_toPowOne_iff {S : Set M} :
    (univ : Set M).Definable L (toPowOne S) ↔ L.IsDefinableSet M S :=
  isDefinableSet_iff_definable₁.symm

/-- A definable relation on `M`, regarded as a set of pairs, is a definable set. -/
theorem definable_rel {R : M → M → Prop} (hR : L.DefinableMap M fun p : M × M => R p.1 p.2) :
    (univ : Set M).Definable L {v : Fin 2 → M | R (v 0) (v 1)} :=
  definableMap_iff_definable.1 (hR.comp (g := fun v : Fin 2 → M => (v 0, v 1)) (by fun_prop))

/-- The set `P0080.fiberDimEq dim X i`, if `X` is a relation on `M`. -/
theorem fiberDimEq_rel (R : M → M → Prop) (i : ℕ) :
    fiberDimEq dim {v : Fin 2 → M | R (v 0) (v 1)} i =
      toPowOne {x | (∃ y, R x y) ∧ dim (toPowOne {y | R x y}) = i} := by
  ext a
  refine and_congr_left fun _ => ⟨?_, ?_⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v 1, hv⟩
  · rintro ⟨y, hy⟩
    exact ⟨Fin.snoc a y, hy, Fin.init_snoc (α := fun _ => M) _ _⟩

/-- For a definable relation `R`, it is a definable condition on `x` that the set of all `y` with
`R x y` has dimension `1`. -/
theorem IsDimensionFunction.definableMap_dim_eq_one (h : IsDimensionFunction L M dim)
    {R : M → M → Prop} (hR : L.DefinableMap M fun p : M × M => R p.1 p.2) :
    L.DefinableMap M fun x => dim (toPowOne {y | R x y}) = 1 := by
  have h₁ := h.definable_fiberDimEq (definable_rel hR) le_rfl
  rw [fiberDimEq_rel, definable_toPowOne_iff] at h₁
  have h₂ : {x | (∃ y, R x y) ∧ dim (toPowOne {y | R x y}) = (1 : ℕ)} =
      {x | dim (toPowOne {y | R x y}) = 1} := by
    refine Set.ext fun x => and_iff_right_of_imp fun hx => ?_
    by_contra! hne
    have : toPowOne {y | R x y} = ∅ := eq_empty_of_forall_notMem fun v => hne (v 0)
    rw [this, h.empty] at hx
    exact WithBot.bot_ne_coe hx
  rwa [h₂] at h₁

/-- Let `R` be a definable relation on `M` such that all nonempty sets `{y | R x y}` have dimension
`i`. Then the dimension of the set of all pairs `(x, y)` with `R x y` is larger by `i` than the
dimension of its projection to the first coordinate. -/
theorem IsDimensionFunction.dim_rel (h : IsDimensionFunction L M dim) {R : M → M → Prop}
    (hR : L.DefinableMap M fun p : M × M => R p.1 p.2) {i : ℕ} (hi : i ≤ 1)
    (hi' : ∀ x y, R x y → dim (toPowOne {z | R x z}) = i) :
    dim {v : Fin 2 → M | R (v 0) (v 1)} = dim (toPowOne {x | ∃ y, R x y}) + i := by
  have h₁ := h.fiber (definable_rel hR) hi
  have h₂ : {x | (∃ y, R x y) ∧ dim (toPowOne {y | R x y}) = i} = {x | ∃ y, R x y} :=
    Set.ext fun x => and_iff_left_of_imp fun ⟨y, hy⟩ => hi' x y hy
  have h₃ : {v : Fin 2 → M | R (v 0) (v 1)} ⊆ Fin.init ⁻¹' toPowOne {x | ∃ y, R x y} :=
    fun v hv => ⟨v 1, hv⟩
  rwa [fiberDimEq_rel, h₂, inter_eq_left.2 h₃] at h₁

/-- **The dimension of a relation, computed in two ways.** Let `R` be a definable relation on `M`.
Suppose that all nonempty sets `{y | R x y}` have dimension `i`, and that all nonempty sets
`{x | R x y}` have dimension `j`. Then the dimension of `{x | ∃ y, R x y}` plus `i` is equal to the
dimension of `{y | ∃ x, R x y}` plus `j`. -/
theorem IsDimensionFunction.dim_fst_add_eq_dim_snd_add (h : IsDimensionFunction L M dim)
    {R : M → M → Prop} (hR : L.DefinableMap M fun p : M × M => R p.1 p.2) {i j : ℕ} (hi : i ≤ 1)
    (hj : j ≤ 1)
    (hi' : ∀ x y, R x y → dim (toPowOne {z | R x z}) = i)
    (hj' : ∀ x y, R x y → dim (toPowOne {z | R z y}) = j) :
    dim (toPowOne {x | ∃ y, R x y}) + i = dim (toPowOne {y | ∃ x, R x y}) + j := by
  have hR' : L.DefinableMap M fun p : M × M => R p.2 p.1 :=
    hR.comp (g := fun p : M × M => (p.2, p.1)) (by fun_prop)
  rw [← h.dim_rel hR hi hi', ← h.dim_rel (R := fun y x => R x y) hR' hj fun y x => hj' x y,
    ← h.perm (definable_rel hR) (Equiv.swap 0 1)]
  congr 1
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa using hw
  · intro hv
    exact ⟨v ∘ Equiv.swap 0 1, by simpa using hv, by ext; simp⟩

/-- A subset of `M` with exactly one element has dimension `0`. -/
theorem IsDimensionFunction.dim_point (h : IsDimensionFunction L M dim) {S : Set M} {b : M}
    (hb : ∀ x, x ∈ S ↔ x = b) : dim (toPowOne S) = 0 := by
  have : toPowOne S = {fun _ => b} := by
    ext v
    refine (hb (v 0)).trans ⟨fun hv => funext fun i => ?_, fun hv => congrFun hv 0⟩
    rw [Subsingleton.elim i 0, hv]
  rw [this, h.singleton]

/-- An injective definable map preserves the dimension of the definable subsets of `M`. -/
theorem IsDimensionFunction.dim_image (h : IsDimensionFunction L M dim) {f : M → M}
    (hf : L.DefinableMap M f) (hf' : Function.Injective f) {S : Set M} (hS : L.IsDefinableSet M S) :
    dim (toPowOne (f '' S)) = dim (toPowOne S) := by
  have hS' : L.DefinableMap M fun x => x ∈ S := hS
  have := h.dim_fst_add_eq_dim_snd_add (R := fun x y => x ∈ S ∧ f x = y) (by fun_prop)
    zero_le_one zero_le_one (fun x y hx => h.dim_point (b := y) fun z => ?_)
    fun x y hx => h.dim_point (b := x) fun z => ?_
  · have hS : {x | ∃ y, x ∈ S ∧ f x = y} = S := by ext; simp
    rw [hS, Nat.cast_zero, add_zero, add_zero] at this
    exact this.symm
  · rw [mem_ofPred_eq, hx.2, and_iff_right hx.1, eq_comm]
  · exact ⟨fun hz => hf' (hz.2.trans hx.2.symm), fun hz => hz ▸ hx⟩

/-- If a set is contained in the union of a point and of two sets of dimension at most `0`, then its
dimension is at most `0`. -/
theorem IsDimensionFunction.dim_le_zero_of_forall (h : IsDimensionFunction L M dim) {S A B : Set M}
    (hS : L.IsDefinableSet M S) (hA : L.IsDefinableSet M A) (hB : L.IsDefinableSet M B)
    (hA' : dim (toPowOne A) ≤ 0) (hB' : dim (toPowOne B) ≤ 0) {c : M}
    (hc : ∀ x ∈ S, x ∈ A ∨ x = c ∨ x ∈ B) : dim (toPowOne S) ≤ 0 := by
  have hA := definable_toPowOne_iff.2 hA
  have hB := definable_toPowOne_iff.2 hB
  have hc' := definable_singleton (L := L) fun _ : Fin 1 => c
  refine (h.mono (definable_toPowOne_iff.2 hS) (hA.union (hc'.union hB)) fun v hv => ?_).trans ?_
  · refine (hc _ hv).imp_right (Or.imp_left fun e => funext fun i => ?_)
    rw [Subsingleton.elim i 0, e]
  · rw [h.union hA (hc'.union hB), h.union hc' hB, h.singleton]
    exact max_le hA' (max_le le_rfl hB')

end Axioms

/-! ### Intervals -/

section Order

variable {L : Language} [L.IsOrdered] {M : Type*} [LinearOrder M] [L.Structure M]
  [L.OrderedStructure M] [AddGroup M] [AddLeftMono M] [AddRightMono M]
  {dim : ∀ {n : ℕ}, Set (Fin n → M) → WithBot ℕ}

omit [AddRightMono M] [L.IsOrdered] [L.OrderedStructure M] in
/-- Translations preserve the dimension of the definable subsets of `M`. -/
theorem IsDimensionFunction.dim_image_addLeft (h : IsDimensionFunction L M dim)
    (hadd : L.DefinableMap M fun x : M × M => x.1 + x.2) (a : M) {S : Set M}
    (hS : L.IsDefinableSet M S) :
    dim (toPowOne (OrderIso.addLeft a '' S)) = dim (toPowOne S) :=
  h.dim_image (f := fun x => a + x) (by fun_prop) (add_right_injective a) hS

omit [AddRightMono M] in
/-- Open half-lines have dimension `1`. -/
theorem IsDimensionFunction.dim_Ioi (h : IsDimensionFunction L M dim)
    (hadd : L.DefinableMap M fun x : M × M => x.1 + x.2) (a : M) : dim (toPowOne (Ioi a)) = 1 := by
  have hdef : L.IsDefinableSet M (Ioi (0 : M)) := by
    simp only [IsDefinableSet, mem_Ioi]
    fun_prop
  have hdef' : L.IsDefinableSet M (Iio (0 : M)) := by
    simp only [IsDefinableSet, mem_Iio]
    fun_prop
  -- It suffices to consider the half-line of the positive elements.
  have h₁ := h.dim_image_addLeft hadd a hdef
  rw [OrderIso.image_Ioi, OrderIso.addLeft_apply, add_zero] at h₁
  rw [h₁]
  refine (h.eq_one_or_le_zero (definable_toPowOne_iff.2 hdef)).resolve_right fun h₂ => ?_
  -- Otherwise the positive and the negative elements have dimension at most `0`, and so has `M`.
  have hneg : L.DefinableMap M fun x : M => -x := by
    refine .of_graph ?_
    simp only [neg_eq_iff_add_eq_zero]
    fun_prop
  have h₃ : dim (toPowOne (Iio (0 : M))) ≤ 0 := by
    have := h.dim_image hneg neg_injective hdef'
    rw [← this]
    refine (congrArg (fun S => dim (toPowOne S)) (Set.ext fun x => ?_)).trans_le h₂
    exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ neg_pos.2 hy, fun hx => ⟨-x, neg_neg_iff_pos.2 hx, neg_neg x⟩⟩
  have h₄ : dim (toPowOne (Set.univ : Set M)) ≤ 0 :=
    h.dim_le_zero_of_forall (definable_toPowOne_iff.1 definable_univ) hdef' hdef h₃ h₂
      fun x _ => lt_trichotomy x 0
  exact absurd (h.univ.symm.trans_le h₄) (by decide)

variable [DenselyOrdered M] [NoMaxOrder M] [TopologicalSpace M]

/-- In a tame structure that expands an ordered group, open intervals have dimension `1`. -/
theorem IsDimensionFunction.dim_Ioo (h : IsDimensionFunction L M dim) (hT : Tame L M)
    (hadd : L.DefinableMap M fun x : M × M => x.1 + x.2) {a b : M} (hab : a < b) :
    dim (toPowOne (Ioo a b)) = 1 := by
  have hdef (a b : M) : L.IsDefinableSet M (Ioo a b) := by
    simp only [IsDefinableSet, mem_Ioo]
    fun_prop
  -- It suffices to consider intervals of the form `(0, t)`.
  have htr (a t : M) : dim (toPowOne (Ioo a (a + t))) = dim (toPowOne (Ioo 0 t)) := by
    have := h.dim_image_addLeft hadd a (hdef 0 t)
    rwa [OrderIso.image_Ioo, OrderIso.addLeft_apply, OrderIso.addLeft_apply, add_zero] at this
  suffices H : ∀ t : M, 0 < t → dim (toPowOne (Ioo 0 t)) = 1 by
    have := htr a (-a + b)
    rw [add_neg_cancel_left] at this
    exact this.trans (H _ (lt_neg_add_iff_add_lt.2 (by rwa [add_zero])))
  by_contra! H
  obtain ⟨t₀, ht₀, ht₀'⟩ := H
  -- `T` is the set of all `t` for which `(0, t)` has dimension at most `0`
  let T : Set M := {t | 0 < t ∧ dim (toPowOne (Ioo 0 t)) ≠ 1}
  have hTdef : L.IsDefinableSet M T := by
    have := h.definableMap_dim_eq_one (R := fun t y : M => 0 < y ∧ y < t) (by fun_prop)
    simp only [IsDefinableSet, T, mem_ofPred_eq, ne_eq]
    exact .and (by fun_prop) (.not this)
  have hle {t : M} (ht : t ∈ T) : dim (toPowOne (Ioo 0 t)) ≤ 0 :=
    (h.eq_one_or_le_zero (definable_toPowOne_iff.2 (hdef 0 t))).resolve_left ht.2
  have hT₀ : t₀ ∈ T := ⟨ht₀, ht₀'⟩
  have hTadd {t : M} (ht : t ∈ T) : t + t₀ ∈ T := by
    refine ⟨add_pos ht.1 ht₀, fun h₁ => ?_⟩
    have h₂ : dim (toPowOne (Ioo 0 (t + t₀))) ≤ 0 :=
      h.dim_le_zero_of_forall (c := t) (hdef _ _) (hdef 0 t) (hdef t (t + t₀)) (hle ht)
        ((htr t t₀).trans_le (hle hT₀)) fun x hx =>
          (lt_trichotomy x t).imp (fun hxt => ⟨hx.1, hxt⟩) (Or.imp_right fun hxt => ⟨hxt, hx.2⟩)
    exact absurd (h₁.symm.trans_le h₂) (by decide)
  -- So `T` is not bounded, and it contains all positive elements.
  have hT₁ : ¬ BddAbove T := fun hb => by
    obtain ⟨c, hc⟩ := hT.exists_isLUB hTdef ⟨t₀, hT₀⟩ hb
    obtain ⟨t, ht, hct⟩ := (lt_isLUB_iff hc).1 (sub_lt_self c ht₀)
    exact (hc.1 (hTadd ht)).not_gt (sub_lt_iff_lt_add.1 hct)
  have hT₂ (t : M) (ht : 0 < t) : dim (toPowOne (Ioo 0 t)) = 0 := by
    obtain ⟨s, hs, hts⟩ := not_bddAbove_iff.1 hT₁ t
    have h₁ := h.mono (definable_toPowOne_iff.2 (hdef 0 t)) (definable_toPowOne_iff.2 (hdef 0 s))
      fun v hv => ⟨hv.1, hv.2.trans hts⟩
    obtain ⟨y, hy⟩ := exists_between ht
    exact (h₁.trans (hle hs)).antisymm
      (h.zero_le (definable_toPowOne_iff.2 (hdef 0 t)) ⟨fun _ => y, hy⟩)
  -- We compute the dimension of the set of all pairs `(x, y)` with `0 < y < x` in two ways.
  have h₁ := h.dim_fst_add_eq_dim_snd_add (R := fun x y : M => 0 < y ∧ y < x) (by fun_prop)
    zero_le_one le_rfl (fun x y hy => hT₂ x (hy.1.trans hy.2)) fun x y hy => by
      rw [show {z | 0 < y ∧ y < z} = Ioi y from Set.ext fun z => and_iff_right hy.1]
      exact h.dim_Ioi hadd y
  have h₂ : {x : M | ∃ y, 0 < y ∧ y < x} = Ioi 0 :=
    Set.ext fun x => ⟨fun ⟨y, hy⟩ => hy.1.trans hy.2, fun hx => exists_between hx⟩
  have h₃ : {y : M | ∃ x, 0 < y ∧ y < x} = Ioi 0 :=
    Set.ext fun y => ⟨fun ⟨x, hy⟩ => hy.1, fun hy => (exists_gt y).imp fun x hx => ⟨hy, hx⟩⟩
  rw [h₂, h₃, h.dim_Ioi hadd] at h₁
  exact absurd h₁ (by decide)

/-! ### Definable subsets of `M` -/

variable [NoMinOrder M] [OrderTopology M] {S : Set M}

/-- A definable subset of `M` with an interior point has dimension `1`. -/
theorem IsDimensionFunction.dim_eq_one (h : IsDimensionFunction L M dim) (hT : Tame L M)
    (hadd : L.DefinableMap M fun x : M × M => x.1 + x.2) (hS : L.IsDefinableSet M S)
    (hi : (interior S).Nonempty) : dim (toPowOne S) = 1 := by
  obtain ⟨a, b, hab, hsub⟩ := interior_nonempty_iff.1 hi
  have hS := definable_toPowOne_iff.2 hS
  refine (h.le_one hS).antisymm ((h.dim_Ioo hT hadd hab).symm.trans_le (h.mono ?_ hS fun v hv =>
    hsub _ hv.1 hv.2))
  simp only [definable_toPowOne_iff, IsDefinableSet, mem_Ioo]
  fun_prop

/-- Let `D` be a definable subset of `M` such that every point `d` of `D` is smaller than some `b`
for which there is no point of `D` between `d` and `b`. Then the dimension of `D` is at most `0`. -/
theorem IsDimensionFunction.dim_le_zero_of_isolated (h : IsDimensionFunction L M dim)
    (hT : Tame L M) (hadd : L.DefinableMap M fun x : M × M => x.1 + x.2) {D : Set M}
    (hD : L.IsDefinableSet M D) (hD' : ∀ d ∈ D, ∃ b, d < b ∧ ∀ e ∈ D, d < e → b ≤ e) :
    dim (toPowOne D) ≤ 0 := by
  have hD₁ : L.DefinableMap M fun x => x ∈ D := hD
  -- We consider the pairs `(d, y)` such that `y` lies between `d` and the next point of `D`.
  have hR : L.DefinableMap M fun p : M × M =>
      p.1 ∈ D ∧ p.1 < p.2 ∧ ∀ e, e ∈ D → p.1 < e → p.2 ≤ e := by fun_prop
  have h₁ := h.dim_fst_add_eq_dim_snd_add
    (R := fun d y => d ∈ D ∧ d < y ∧ ∀ e, e ∈ D → d < e → y ≤ e) hR le_rfl zero_le_one
    (fun d y hd => ?_) fun d y hd => h.dim_point (b := d) fun x => ?_
  · have h₂ : {d | ∃ y, d ∈ D ∧ d < y ∧ ∀ e, e ∈ D → d < e → y ≤ e} = D := Set.ext fun d =>
      ⟨fun ⟨_, hd, _⟩ => hd, fun hd => (hD' d hd).imp fun b hb => ⟨hd, hb⟩⟩
    rw [h₂, Nat.cast_zero, add_zero, Nat.cast_one] at h₁
    refine (WithBot.add_le_add_iff_right WithBot.one_ne_bot).1 (h₁.trans_le (h.le_one ?_))
    simp only [definable_toPowOne_iff, IsDefinableSet, mem_ofPred_eq]
    fun_prop
  · -- for fixed `d`, the points `y` form a set that contains an interval
    obtain ⟨b, hdb, hb⟩ := hD' d hd.1
    refine h.dim_eq_one hT hadd ?_ (interior_nonempty_iff.2 ⟨d, b, hdb, fun y hdy hyb =>
      ⟨hd.1, hdy, fun e he hde => hyb.le.trans (hb e he hde)⟩⟩)
    simp only [IsDefinableSet, mem_ofPred_eq]
    fun_prop
  · -- for fixed `y` there is at most one `d`
    refine ⟨fun hx => ?_, fun hx => hx ▸ hd⟩
    obtain hxd | hxd | hxd := lt_trichotomy x d
    · exact absurd (hx.2.2 d hd.1 hxd) hd.2.1.not_ge
    · exact hxd
    · exact absurd (hd.2.2 x hx.1 hxd) hx.2.1.not_ge

/-- If a definable subset of `M` becomes empty when we remove its isolated points `N` times, then
its dimension is at most `0`. -/
theorem IsDimensionFunction.dim_le_zero_of_iterate (h : IsDimensionFunction L M dim)
    (hT : Tame L M) (hadd : L.DefinableMap M fun x : M × M => x.1 + x.2) (N : ℕ)
    (hS : L.IsDefinableSet M S) (hN : relDerivedSet^[N] S = ∅) : dim (toPowOne S) ≤ 0 := by
  induction N generalizing S with
  | zero =>
    rw [show S = ∅ from hN]
    exact (h.empty 1).trans_le bot_le
  | succ N ih =>
    have hS' : L.IsDefinableSet M (relDerivedSet S) := by
      unfold IsDefinableSet
      fun_prop (disch := assumption)
    have hS'' : L.IsDefinableSet M (S \ relDerivedSet S) := hS.and hS'.not
    have h₁ := h.dim_le_zero_of_isolated hT hadd hS'' fun d hd => by
      have := mt (fun H => mem_relDerivedSet_iff.2 ⟨hd.1, H⟩) hd.2
      push Not at this
      obtain ⟨a, b, had, hdb, hb⟩ := this
      exact ⟨b, hdb, fun e he hde => hb e he.1 hde.ne' (had.trans hde)⟩
    have h₂ := h.union (definable_toPowOne_iff.2 hS'') (definable_toPowOne_iff.2 hS')
    have h₃ : toPowOne (S \ relDerivedSet S) ∪ toPowOne (relDerivedSet S) = toPowOne S :=
      congrArg toPowOne (sdiff_union_of_subset relDerivedSet_subset)
    rw [h₃] at h₂
    exact h₂.trans_le (max_le h₁ (ih hS' hN))

/-- A nonempty definable subset of `M` with empty interior has dimension `0`. -/
theorem IsDimensionFunction.dim_eq_zero (h : IsDimensionFunction L M dim) (hT : Tame L M)
    (hadd : L.DefinableMap M fun x : M × M => x.1 + x.2) (hS : L.IsDefinableSet M S)
    (hne : S.Nonempty) (hi : interior S = ∅) : dim (toPowOne S) = 0 := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨N, hN⟩ := hT.exists_iterate_eq_empty (E := fun _ => S) (.const_set hS)
  exact (h.dim_le_zero_of_iterate hT hadd N hS (hN x hi)).antisymm
    (h.zero_le (definable_toPowOne_iff.2 hS) ⟨fun _ => x, hx⟩)

/-! ### The result -/

/-- **Uniqueness of the dimension function.** Let `dim` be a dimension function on a tame structure
that expands an ordered group. Then `dim` agrees with the topological dimension on the definable
sets. -/
theorem Tame.eq_dimTop (hT : Tame L M) (hadd : L.DefinableMap M fun x : M × M => x.1 + x.2)
    (h : IsDimensionFunction L M dim) {n : ℕ} {X : Set (Fin n → M)}
    (hX : (univ : Set M).Definable L X) : dim X = dimTop X := by
  have h' := hT.isDimensionFunction hadd
  refine h.eq_of_forall_one h' (fun {X} hX => ?_) hX
  obtain ⟨S, rfl⟩ : ∃ S : Set M, X = toPowOne S :=
    ⟨{t | (fun _ => t) ∈ X}, Set.ext fun v => iff_of_eq (congrArg (· ∈ X) (funext fun i => by
      rw [Subsingleton.elim i 0]))⟩
  have hS := definable_toPowOne_iff.1 hX
  obtain rfl | hne := S.eq_empty_or_nonempty
  · exact (h.empty 1).trans (h'.empty 1).symm
  · obtain hi | hi := (interior S).eq_empty_or_nonempty
    · rw [h.dim_eq_zero hT hadd hS hne hi, h'.dim_eq_zero hT hadd hS hne hi]
    · rw [h.dim_eq_one hT hadd hS hi, h'.dim_eq_one hT hadd hS hi]

/-- A function is a dimension function on a tame structure that expands an ordered group if and only
if it agrees with the topological dimension on the definable sets. -/
theorem Tame.isDimensionFunction_iff (hT : Tame L M)
    (hadd : L.DefinableMap M fun x : M × M => x.1 + x.2) : IsDimensionFunction L M dim ↔
      ∀ {n : ℕ} {X : Set (Fin n → M)}, (univ : Set M).Definable L X → dim X = dimTop X :=
  ⟨fun h _ _ hX => hT.eq_dimTop hadd h hX, fun h => (hT.isDimensionFunction hadd).congr h⟩

end Order

end P0080
