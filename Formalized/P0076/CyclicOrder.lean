module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.ModelTheory.Satisfiability
public import Mathlib.Order.Circular
public import Mathlib.Tactic.FinCases
public import TauCeti.ModelTheory.Syntax

/-!
# The theory of dense cyclic orders

This file has the example that answers the questions of P0076, and the facts about its models that
the proof needs.

* `P0076.IsDenseCyclicOrder`: the axioms of a dense cyclic order for a ternary relation.
* `P0076.IsDenseCyclicOrder.exists_linearOrder`: cutting a dense cyclic order at a point gives a
  dense linear order, which determines the cyclic order.
* `P0076.denseCyclicOrder`: the theory of dense cyclic orders, in the language `P0076.cyclicLang`
  with one ternary relation symbol. `P0076.model_denseCyclicOrder_iff` says what its models are.
* `P0076.SameOrder.realize_iff`, the *transfer lemma*: finite tuples of two models satisfy the same
  formulas if they satisfy the same equalities and the same relations `C`. This is the way in which
  quantifier elimination is used here. The proof goes back and forth between the models, with the
  extension property `P0076.SameOrder.exists_extend`.
* `P0076.isComplete_denseCyclicOrder`: the theory is complete.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace P0076

/-! ### Cyclic orders and linear orders -/

/-- The axioms of a *dense cyclic order* for a ternary relation `C` on a set `X`. The relation
`C x y z` is read as follows: on the way around the circle that starts at `x`, one meets `y` before
`z`. For `x ≠ y`, the *arc* `(x, y)` is the set of all `z` with `C x z y`. -/
structure IsDenseCyclicOrder {X : Type*} (C : X → X → X → Prop) : Prop where
  /-- The relation does not change when the three points are rotated. -/
  rotate {x y z : X} : C x y z → C y z x
  /-- The relation does not hold in both directions. -/
  asymm {x y z : X} : C x y z → ¬ C z y x
  /-- For fixed `x`, the relation `C x y z` between `y` and `z` is transitive. -/
  trans {x y z w : X} : C x y z → C x z w → C x y w
  /-- Three distinct points are related in one of the two directions. -/
  total {x y z : X} : x ≠ y → y ≠ z → x ≠ z → C x y z ∨ C z y x
  /-- There are at least two points. -/
  exists_ne : ∃ x y : X, x ≠ y
  /-- No arc is empty. -/
  dense {x y : X} : x ≠ y → ∃ z, C x z y

/-- The cyclic order that a linear order gives when one joins its two ends. -/
def cyc {X : Type*} [LT X] (x y z : X) : Prop :=
  x < y ∧ y < z ∨ y < z ∧ z < x ∨ z < x ∧ x < y

/-- A dense linear order without greatest element gives a dense cyclic order. (It may have a least
element.) -/
theorem isDenseCyclicOrder_cyc {X : Type*} [LinearOrder X] [DenselyOrdered X] [NoMaxOrder X]
    [Nonempty X] : IsDenseCyclicOrder (cyc : X → X → X → Prop) where
  rotate := by grind [cyc]
  asymm := by grind [cyc]
  trans := by grind [cyc]
  total := by grind [cyc]
  exists_ne := by
    obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨y, hy⟩ := exists_gt x
    exact ⟨x, y, hy.ne⟩
  dense {x y} h := by
    obtain h | h := h.lt_or_gt
    · obtain ⟨z, hz⟩ := exists_between h
      exact ⟨z, .inl hz⟩
    · obtain ⟨z, hz⟩ := exists_gt x
      exact ⟨z, .inr (.inr ⟨h, hz⟩)⟩

/-- A circular order in the sense of Mathlib is a dense cyclic order with respect to its strict
relation `sbtw` if it has at least two points and no open arc is empty. -/
theorem isDenseCyclicOrder_sbtw {X : Type*} [CircularOrder X] [Nontrivial X]
    (h : ∀ x y : X, x ≠ y → (Set.cIoo x y).Nonempty) :
    IsDenseCyclicOrder (sbtw : X → X → X → Prop) where
  rotate := sbtw_cyclic_left
  asymm := sbtw_asymm
  trans := sbtw_trans_right
  total {x y z} hxy hyz hxz := by
    rw [sbtw_iff_not_btw, sbtw_iff_not_btw, ← not_and_or]
    rintro ⟨h₁, h₂⟩
    obtain h | h | h := btw_antisymm h₁ h₂
    exacts [hyz h.symm, hxy h.symm, hxz h]
  exists_ne := exists_pair_ne X
  dense {x y} hxy := h x y hxy

/-- **Cutting a dense cyclic order at a point `p`** gives a dense linear order without greatest
element, in which `p` is the least element. For `x ≠ p`, one has `x < y` if and only if `C p x y`.
The cyclic order is determined by this linear order. -/
theorem IsDenseCyclicOrder.exists_linearOrder {X : Type*} {C : X → X → X → Prop}
    (h : IsDenseCyclicOrder C) (p : X) :
    ∃ _ : LinearOrder X, DenselyOrdered X ∧ NoMaxOrder X ∧ (∀ x, p ≤ x) ∧
      ∀ x y z, C x y z ↔ cyc x y z := by
  classical
  have hr := @h.rotate
  have ha := @h.asymm
  have ht := @h.trans
  have hc := @h.total
  have : IsStrictTotalOrder X fun x y => x = p ∧ y ≠ p ∨ C p x y :=
    { irrefl := by grind
      trans := by grind
      trichotomous := by grind }
  let _ : LinearOrder X := linearOrderOfSTO fun x y => x = p ∧ y ≠ p ∨ C p x y
  have hlt : ∀ x y : X, x < y ↔ x = p ∧ y ≠ p ∨ C p x y := fun _ _ => Iff.rfl
  have hC : ∀ x y z, C x y z ↔ cyc x y z := by
    simp only [cyc, hlt]
    grind
  refine ⟨inferInstance, ⟨fun x y hxy => ?_⟩, ⟨fun x => ?_⟩, fun x => ?_, hC⟩
  · obtain ⟨z, hz⟩ := h.dense hxy.ne
    exact ⟨z, by grind [cyc]⟩
  · obtain rfl | hx := eq_or_ne x p
    · obtain ⟨y, z, hyz⟩ := h.exists_ne
      by_cases hy : y = x
      · exact ⟨z, .inl ⟨rfl, by grind⟩⟩
      · exact ⟨y, .inl ⟨rfl, hy⟩⟩
    · obtain ⟨y, hy⟩ := h.dense hx
      exact ⟨y, .inr (hr (hr hy))⟩
  · rw [← not_lt, hlt]
    grind

/-- In a dense linear order without greatest element, let `F` be a finite set and `x` a point. Then
no point of `F` lies in a certain interval to the right of `x`. -/
theorem exists_gt_forall_lt {X : Type*} [LinearOrder X] [DenselyOrdered X] [NoMaxOrder X] (x : X)
    {F : Set X} (hF : F.Finite) : ∃ y, x < y ∧ ∀ p ∈ F, x < p → y < p := by
  induction F, hF using Set.Finite.induction_on with
  | empty => simpa using exists_gt x
  | @insert q F _ _ ih =>
    obtain ⟨y, hxy, hy⟩ := ih
    obtain hq | hq := lt_or_ge x q
    · obtain ⟨z, hxz, hz⟩ := exists_between (lt_min hxy hq)
      exact ⟨z, hxz, by grind⟩
    · exact ⟨y, hxy, by grind⟩

/-! ### The theory and its models -/

/-- The relation symbols of the language of cyclic orders: one ternary symbol. -/
inductive CyclicRel : ℕ → Type
  | C : CyclicRel 3

/-- The language of cyclic orders. It has one ternary relation symbol and no other symbols. -/
def cyclicLang : Language.{0, 0} := ⟨fun _ => Empty, CyclicRel⟩
  deriving IsRelational

/-- The relation symbol of the language of cyclic orders. -/
def symbC : cyclicLang.Relations 3 := CyclicRel.C

/-- The relation `C` of a structure in the language of cyclic orders. -/
def C {M : Type*} [cyclicLang.Structure M] (x y z : M) : Prop :=
  Structure.RelMap symbC ![x, y, z]

theorem relMap_symbC {M : Type*} [cyclicLang.Structure M] {x : Fin 3 → M} :
    Structure.RelMap symbC x ↔ C (x 0) (x 1) (x 2) := by
  rw [C]
  refine iff_of_eq (congrArg _ (funext fun i => ?_))
  fin_cases i <;> rfl

/-- The atomic formula `C(t₁, t₂, t₃)`. -/
def relC {α : Type*} {n : ℕ} (t₁ t₂ t₃ : cyclicLang.Term (α ⊕ Fin n)) :
    cyclicLang.BoundedFormula α n :=
  symbC.boundedFormula ![t₁, t₂, t₃]

@[simp]
theorem realize_relC {M : Type*} [cyclicLang.Structure M] {α : Type*} {n : ℕ}
    {t₁ t₂ t₃ : cyclicLang.Term (α ⊕ Fin n)} {v : α → M} {xs : Fin n → M} :
    (relC t₁ t₂ t₃).Realize v xs ↔
      C (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs))
        (t₃.realize (Sum.elim v xs)) := by
  rw [relC, BoundedFormula.realize_rel, relMap_symbC]
  rfl

/-- **The theory of dense cyclic orders.** Its axioms are the sentences

* `∀ x y z, C(x, y, z) → C(y, z, x)`,
* `∀ x y z, C(x, y, z) → ¬ C(z, y, x)`,
* `∀ x y z w, C(x, y, z) → C(x, z, w) → C(x, y, w)`,
* `∀ x y z, x ≠ y → y ≠ z → x ≠ z → C(x, y, z) ∨ C(z, y, x)`,
* `∃ x y, x ≠ y`,
* `∀ x y, x ≠ y → ∃ z, C(x, z, y)`. -/
def denseCyclicOrder : cyclicLang.Theory :=
  {∀' ∀' ∀' (relC (&0) (&1) (&2) ⟹ relC (&1) (&2) (&0)),
    ∀' ∀' ∀' (relC (&0) (&1) (&2) ⟹ ∼(relC (&2) (&1) (&0))),
    ∀' ∀' ∀' ∀' (relC (&0) (&1) (&2) ⟹ relC (&0) (&2) (&3) ⟹ relC (&0) (&1) (&3)),
    ∀' ∀' ∀' (∼(&0 =' &1) ⟹ ∼(&1 =' &2) ⟹ ∼(&0 =' &2) ⟹
      relC (&0) (&1) (&2) ⊔ relC (&2) (&1) (&0)),
    ∃' ∃' ∼(&0 =' &1),
    ∀' ∀' (∼(&0 =' &1) ⟹ ∃' relC (&0) (&2) (&1))}

/-- The models of the theory are the sets with a dense cyclic order. -/
theorem model_denseCyclicOrder_iff {M : Type*} [cyclicLang.Structure M] :
    M ⊨ denseCyclicOrder ↔ IsDenseCyclicOrder (C : M → M → M → Prop) := by
  simp only [denseCyclicOrder, Theory.model_insert_iff, Theory.model_singleton_iff,
    Sentence.Realize, Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_ex, BoundedFormula.realize_not, BoundedFormula.realize_sup,
    BoundedFormula.realize_bdEqual, realize_relC, Term.realize_var, Function.comp_apply,
    Sum.elim_inr]
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
    exact ⟨@h₁, @h₂, @h₃, @h₄, h₅, @h₆⟩
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
    exact ⟨@h₁, @h₂, @h₃, @h₄, h₅, @h₆⟩

/-- The structure in the language of cyclic orders that comes from a linear order. -/
@[implicit_reducible]
def cycStructure (X : Type*) [LT X] : cyclicLang.Structure X where
  RelMap | CyclicRel.C, x => cyc (x 0) (x 1) (x 2)

/-- The rational numbers with the cyclic order that comes from `<` are a model of the theory. -/
theorem isSatisfiable_denseCyclicOrder : denseCyclicOrder.IsSatisfiable := by
  let _ := cycStructure ℚ
  have : ℚ ⊨ denseCyclicOrder := model_denseCyclicOrder_iff.2 isDenseCyclicOrder_cyc
  exact Theory.Model.isSatisfiable ℚ

/-! ### Tuples in the same cyclic order -/

/-- Two families of points, in two structures, *are in the same cyclic order* if they satisfy the
same equalities and the same relations `C`. -/
def SameOrder {ι M N : Type*} [cyclicLang.Structure M] [cyclicLang.Structure N]
    (u : ι → M) (v : ι → N) : Prop :=
  (∀ i j, u i = u j ↔ v i = v j) ∧ ∀ i j k, C (u i) (u j) (u k) ↔ C (v i) (v j) (v k)

namespace SameOrder

section Basic

variable {ι κ M N : Type*} [cyclicLang.Structure M] [cyclicLang.Structure N]
  {u : ι → M} {v : ι → N}

theorem symm (h : SameOrder u v) : SameOrder v u :=
  ⟨fun i j => (h.1 i j).symm, fun i j k => (h.2 i j k).symm⟩

/-- One may reindex the two families. -/
theorem comp (h : SameOrder u v) (f : κ → ι) : SameOrder (u ∘ f) (v ∘ f) :=
  ⟨fun i j => h.1 (f i) (f j), fun i j k => h.2 (f i) (f j) (f k)⟩

theorem sumElim_fin_zero (h : SameOrder u v) (xs : Fin 0 → M) (ys : Fin 0 → N) :
    SameOrder (Sum.elim u xs) (Sum.elim v ys) := by
  simpa [SameOrder] using h

/-- If the two cyclic orders come from linear orders, then it suffices to compare the points of the
families with respect to the linear orders. -/
theorem of_lt [LinearOrder M] [LinearOrder N] (hM : ∀ x y z : M, C x y z ↔ cyc x y z)
    (hN : ∀ x y z : N, C x y z ↔ cyc x y z) (h : ∀ i j, u i < u j ↔ v i < v j) :
    SameOrder u v := by
  refine ⟨fun i j => ?_, fun i j k => by simp only [hM, hN, cyc, h]⟩
  simp only [le_antisymm_iff, ← not_lt, h]

end Basic

section Transfer

variable {ι M N : Type*} [cyclicLang.Structure M] [cyclicLang.Structure N]
  [M ⊨ denseCyclicOrder] [N ⊨ denseCyclicOrder]

/-- **The extension property.** If two finite families of points of two dense cyclic orders are in
the same cyclic order, then for every further point `a` on the one side there is a point `b` on the
other side such that the extended families are in the same cyclic order.

If `a` is not in the family, we cut the first cyclic order at some point `u i₀` and the second one
at `v i₀`. If `u i₁` is the last point of the family before `a`, then we take a point `b` that lies
to the right of `v i₁`, but before the next point of the family. -/
theorem exists_extend [Finite ι] {u : ι → M} {v : ι → N} (h : SameOrder u v) (a : M) :
    ∃ b : N, SameOrder (fun i : Option ι => i.elim a u) (fun i : Option ι => i.elim b v) := by
  have hM := model_denseCyclicOrder_iff.1 ‹M ⊨ denseCyclicOrder›
  have hN := model_denseCyclicOrder_iff.1 ‹N ⊨ denseCyclicOrder›
  by_cases ha : ∃ i, u i = a
  · obtain ⟨i, rfl⟩ := ha
    refine ⟨v i, ?_⟩
    convert h.comp (fun j : Option ι => j.elim i id) using 2 with j j <;> cases j <;> rfl
  obtain hι | ⟨⟨i₀⟩⟩ := isEmpty_or_nonempty ι
  · obtain ⟨b, -, -⟩ := hN.exists_ne
    refine ⟨b, fun i j => ?_, fun i j k => ?_⟩
    · simp [Subsingleton.elim i j]
    · rw [Subsingleton.elim i j, Subsingleton.elim j k]
      exact iff_of_false (fun h => hM.asymm h h) (fun h => hN.asymm h h)
  obtain ⟨_, _, _, hMp, hMC⟩ := hM.exists_linearOrder (u i₀)
  obtain ⟨_, _, _, hNp, hNC⟩ := hN.exists_linearOrder (v i₀)
  have huv : ∀ i j, u i < u j ↔ v i < v j := fun i j => by
    have h₁ : u i < u j ↔ u i = u i₀ ∧ u j ≠ u i₀ ∨ C (u i₀) (u i) (u j) := by
      have := hMp (u i); have := hMp (u j)
      rw [hMC, cyc]
      grind
    have h₂ : v i < v j ↔ v i = v i₀ ∧ v j ≠ v i₀ ∨ C (v i₀) (v i) (v j) := by
      have := hNp (v i); have := hNp (v j)
      rw [hNC, cyc]
      grind
    rw [h₁, h₂, Ne, Ne, h.1, h.1, h.2]
  obtain ⟨i₁, hi₁, hmax⟩ := Set.exists_max_image {i | u i < a} u (Set.toFinite _)
    ⟨i₀, lt_of_le_of_ne (hMp a) fun h => ha ⟨i₀, h⟩⟩
  obtain ⟨b, hb, hb'⟩ := exists_gt_forall_lt (v i₁) (Set.finite_range v)
  have hlt : ∀ i, u i < a → v i < b := fun i hi =>
    lt_of_le_of_lt (not_lt.1 fun h' => (hmax i hi).not_gt ((huv _ _).2 h')) hb
  have hgt : ∀ i, a < u i → b < v i := fun i hi =>
    hb' _ ⟨i, rfl⟩ ((huv _ _).1 (lt_trans hi₁ hi))
  have hne : ∀ i, u i < a ∨ a < u i := fun i => lt_or_gt_of_ne fun h => ha ⟨i, h⟩
  refine ⟨b, of_lt hMC hNC ?_⟩
  rintro (_ | i) (_ | j)
  · simp
  · have := hlt j; have := hgt j; have := hne j
    simp only [Option.elim]
    grind
  · have := hlt i; have := hgt i; have := hne i
    simp only [Option.elim]
    grind
  · exact huv i j

/-- The extension property for the valuations of a formula with free variables in `α` and `n`
further variables. -/
theorem exists_snoc {α : Type*} [Finite α] {n : ℕ} {u : α → M} {v : α → N} {xs : Fin n → M}
    {ys : Fin n → N} (h : SameOrder (Sum.elim u xs) (Sum.elim v ys)) (a : M) :
    ∃ b : N, SameOrder (Sum.elim u (Fin.snoc xs a : Fin (n + 1) → M))
      (Sum.elim v (Fin.snoc ys b : Fin (n + 1) → N)) := by
  obtain ⟨b, hb⟩ := h.exists_extend a
  refine ⟨b, ?_⟩
  convert hb.comp (Sum.elim (some ∘ .inl) (Fin.lastCases none (some ∘ .inr))) using 1
  all_goals
    funext i
    rcases i with i | i
    · rfl
    · cases i using Fin.lastCases <;> simp

/-- **Moving a tuple.** If `u` and `v` are in the same cyclic order, then for every finite tuple `c`
there is a tuple `d` such that `(u, c)` and `(v, d)` are in the same cyclic order. This takes the
place of an automorphism that maps `u` to `v`. -/
theorem exists_sumElim {α : Type*} [Finite α] {u : α → M} {v : α → N} (h : SameOrder u v)
    {n : ℕ} (c : Fin n → M) : ∃ d : Fin n → N, SameOrder (Sum.elim u c) (Sum.elim v d) := by
  induction n with
  | zero => exact ⟨finZeroElim, h.sumElim_fin_zero _ _⟩
  | succ n ih =>
    obtain ⟨d, hd⟩ := ih (Fin.init c)
    obtain ⟨b, hb⟩ := hd.exists_snoc (c (Fin.last n))
    rw [Fin.snoc_init_self] at hb
    exact ⟨_, hb⟩

end Transfer

/-- The transfer lemma for formulas with free variables in `α` and `n` further variables. The proof
is by induction on the formula, and the extension property is the step for the quantifier. -/
theorem realize_boundedFormula {α : Type*} [Finite α] {n : ℕ}
    (φ : cyclicLang.BoundedFormula α n) {M N : Type*} [cyclicLang.Structure M]
    [cyclicLang.Structure N] [M ⊨ denseCyclicOrder] [N ⊨ denseCyclicOrder] {u : α → M} {v : α → N}
    {xs : Fin n → M} {ys : Fin n → N} (h : SameOrder (Sum.elim u xs) (Sum.elim v ys)) :
    φ.Realize u xs ↔ φ.Realize v ys := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
    obtain ⟨i, rfl⟩ := t₁.exists_eq_var_of_isRelational
    obtain ⟨j, rfl⟩ := t₂.exists_eq_var_of_isRelational
    exact h.1 i j
  | rel R ts =>
    obtain ⟨⟩ := R
    choose i hi using fun k => (ts k).exists_eq_var_of_isRelational
    obtain rfl : ts = fun k => .var (i k) := funext hi
    change Structure.RelMap symbC (fun k => Sum.elim u xs (i k)) ↔
      Structure.RelMap symbC (fun k => Sum.elim v ys (i k))
    rw [relMap_symbC, relMap_symbC]
    exact h.2 _ _ _
  | imp _ _ ih₁ ih₂ => exact imp_congr (ih₁ h) (ih₂ h)
  | all _ ih =>
    simp only [BoundedFormula.realize_all]
    refine ⟨fun H b => ?_, fun H a => ?_⟩
    · obtain ⟨a, ha⟩ := h.symm.exists_snoc b
      exact (ih ha.symm).1 (H a)
    · obtain ⟨b, hb⟩ := h.exists_snoc a
      exact (ih hb).2 (H b)

/-- **The transfer lemma.** Two finite tuples in two models of the theory of dense cyclic orders
satisfy the same formulas if they satisfy the same equalities and the same relations `C`. -/
theorem realize_iff {α : Type*} [Finite α] (φ : cyclicLang.Formula α) {M N : Type*}
    [cyclicLang.Structure M] [cyclicLang.Structure N] [M ⊨ denseCyclicOrder]
    [N ⊨ denseCyclicOrder] {u : α → M} {v : α → N} (h : SameOrder u v) :
    φ.Realize u ↔ φ.Realize v :=
  realize_boundedFormula φ (h.sumElim_fin_zero _ _)

end SameOrder

/-- **The theory of dense cyclic orders is complete.** This is the transfer lemma for the empty
tuple. -/
theorem isComplete_denseCyclicOrder : denseCyclicOrder.IsComplete :=
  Theory.IsComplete.isComplete_iff_models_elementarily_equivalent.2
    ⟨isSatisfiable_denseCyclicOrder, fun _ _ => elementarilyEquivalent_iff.2 fun φ =>
      SameOrder.realize_iff φ ⟨fun i => i.elim, fun i => i.elim⟩⟩

end P0076
