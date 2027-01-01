module

public import Formalized.Common.DefinableSort
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Order.Filter.Map
import Formalized.Common.EncardUnion
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Strongly minimal sorts

Let `M` be a structure. A sort `Y` of `M` is *strongly minimal* if it is infinite and in every
family of subsets of `Y` that is definable in `M` the members have a bounded finite number of
elements, or their complements have (`FirstOrder.Language.IsMinimalSort`). In this file
*definable* means definable with parameters.

* `IsMinimalSort.eventually_or`, `definableOver_eventually`, `IsMinimalSort.eventually_swap`: the
  quantifier "for all but finitely many elements of `Y`", in symbols `∀ᶠ y in cofinite`.
* `almostAll Y m`: the filter of the sets that contain almost all `m`-tuples of elements of `Y`.
  Almost all tuples `(y₀, …, y_{m-1})` have a property if for almost all `(y₁, …, y_{m-1})` it is
  true for all but finitely many `y₀`. Every definable property, or its negation, is true for almost
  all tuples (`almostAll_or`), and the quantifier can be exchanged with `∀ᶠ a in cofinite`
  (`almostAll_swap`).
* `exists_finite_choice_sort`: from the nonempty members of a definable family of sets of tuples
  one can choose nonempty finite subsets in a definable way.
* `DefinableFieldSort L M K`: the field `K` is a sort of `M`, and its operations are definable. The
  tactic `fun_prop` knows the field operations, finite sums and finite products.
-/

@[expose] public section

open Set Filter

namespace FirstOrder.Language

open PlotSpace

variable {L : Language} {M : Type*} [L.Structure M]

variable (L M) in
/-- The sort `Y` of `M` is strongly minimal: it is infinite, and for every family of subsets of `Y`
that is definable with parameters there is a number `k` such that every member of the family has at
most `k` elements, or its complement has at most `k` elements. -/
class IsMinimalSort (Y : Type*) [PlotSpace L M Y] : Prop extends IsSort L M Y where
  infinite : Infinite Y
  exists_encard_le_or_pi : ∀ {m : ℕ} {S : (Fin m → M) → Set Y},
    L.DefinableOver (univ : Set M) S → ∃ k : ℕ, ∀ c, (S c).encard ≤ k ∨ (S c)ᶜ.encard ≤ k

/-- A strongly minimal sort in the sense of `Formalized.Common.SortOver` is strongly minimal. -/
theorem SortOver.IsStronglyMinimal.isMinimalSort {Y : Type*} {σ : SortOver L (univ : Set M) Y}
    (hσ : σ.IsStronglyMinimal) : letI := σ.plotSpace; IsMinimalSort L M Y :=
  letI := σ.plotSpace
  { toIsSort := σ.isSort
    infinite := hσ.1
    exists_encard_le_or_pi := fun hS => hσ.2 _ _ hS }

/-- A strongly minimal structure is a strongly minimal sort of itself. -/
theorem IsStronglyMinimal.isMinimalSort (hM : L.IsStronglyMinimal M) : IsMinimalSort L M M where
  infinite := hM.1
  exists_encard_le_or_pi := fun hS => hM.exists_encard_le_or hS

namespace IsMinimalSort

variable {X Y Z : Type*} [PlotSpace L M X] [PlotSpace L M Y] [PlotSpace L M Z] [IsSort L M X]
  [IsMinimalSort L M Y] [IsMinimalSort L M Z]

/-- The bound for families that are indexed by an arbitrary sort. -/
theorem exists_encard_le_or {S : X → Set Y} (hS : L.DefinableOver (univ : Set M) S) :
    ∃ k : ℕ, ∀ x, (S x).encard ≤ k ∨ (S x)ᶜ.encard ≤ k := by
  obtain ⟨n, π, hπ, hπ'⟩ := IsSort.exists_param L M X
  obtain ⟨k, hk⟩ := exists_encard_le_or_pi (hS.comp hπ')
  exact ⟨k, hπ.forall.2 hk⟩

/-- The number of elements of the finite members of a definable family is bounded. -/
theorem exists_infinite_or_encard_le {S : X → Set Y} (hS : L.DefinableOver (univ : Set M) S) :
    ∃ k : ℕ, ∀ x, (S x).Infinite ∨ (S x).encard ≤ k := by
  have _ : Infinite Y := IsMinimalSort.infinite L M
  obtain ⟨k, hk⟩ := exists_encard_le_or hS
  refine ⟨k, fun x => (hk x).symm.imp_left fun h => ?_⟩
  simpa using (finite_of_encard_le_coe h).infinite_compl

/-- A definable condition holds for all but finitely many elements, or its negation does. -/
theorem eventually_or {P : Y → Prop} (hP : L.DefinableOver (univ : Set M) P) :
    (∀ᶠ y in cofinite, P y) ∨ ∀ᶠ y in cofinite, ¬ P y := by
  obtain ⟨k, hk⟩ := exists_encard_le_or_pi (L := L) (M := M) (m := 0) (S := fun _ => {y | P y})
    (DefinableOver.ofPred (hP.comp DefinableOver.snd))
  rcases hk default with h | h
  · refine .inr ?_
    change {y | ¬ ¬ P y}.Finite
    simpa using finite_of_encard_le_coe h
  · exact .inl (finite_of_encard_le_coe h)

/-- A definable condition that is true for infinitely many elements is true for all but finitely
many. -/
theorem eventually_of_infinite {P : Y → Prop} (hP : L.DefinableOver (univ : Set M) P)
    (h : {y | P y}.Infinite) : ∀ᶠ y in cofinite, P y :=
  (eventually_or hP).resolve_right fun h' => h (by simpa using h')

/-- The quantifier "for all but finitely many `y`" is definable. -/
@[fun_prop]
theorem _root_.FirstOrder.Language.DefinableOver.eventually_sort {P : X → Y → Prop}
    (hP : L.DefinableOver (univ : Set M) fun x : X × Y => P x.1 x.2) :
    L.DefinableOver (univ : Set M) fun x => ∀ᶠ y in cofinite, P x y := by
  have hS : L.DefinableOver (univ : Set M) fun x => {y | ¬ P x y} := .ofPred hP.not
  obtain ⟨k, hk⟩ := exists_infinite_or_encard_le hS
  refine (congrArg _ (funext fun x => propext ?_)).mp (DefinableOver.encard_le (n := k) hS)
  exact ⟨fun h => finite_of_encard_le_coe h, fun h => (hk x).resolve_left (not_infinite.2 h)⟩

/-- Two quantifiers "for all but finitely many" can be exchanged. -/
theorem eventually_swap {P : Y → Z → Prop}
    (hP : L.DefinableOver (univ : Set M) fun p : Y × Z => P p.1 p.2)
    (h : ∀ᶠ y in cofinite, ∀ᶠ z in cofinite, P y z) :
    ∀ᶠ z in cofinite, ∀ᶠ y in cofinite, P y z := by
  have _ : Infinite Y := IsMinimalSort.infinite L M
  obtain ⟨k, hk⟩ := exists_encard_le_or (S := fun z => {y | P y z})
    (.ofPred (hP.comp (DefinableOver.snd.prodMk DefinableOver.fst)))
  have h₁ : {y | ∀ᶠ z in cofinite, P y z}.Infinite :=
    frequently_cofinite_iff_infinite.1 h.frequently
  obtain ⟨S, hS, hcard⟩ := h₁.exists_subset_card_eq (k + 1)
  filter_upwards [(eventually_all_finset S).2 fun y hy => hS hy] with z hz
  rcases hk z with h₂ | h₂
  · have h₃ : ((S : Set Y).encard : ℕ∞) ≤ k := (encard_le_encard fun y hy => hz y hy).trans h₂
    rw [encard_coe_eq_coe_finsetCard, hcard] at h₃
    exact absurd h₃ (by exact_mod_cast Nat.not_succ_le_self k)
  · exact finite_of_encard_le_coe h₂

end IsMinimalSort

/-! ### Almost all tuples -/

/-- The filter of the sets that contain *almost all* `m`-tuples of elements of `Y`: for almost all
tuples `(y₁, …, y_{m-1})` they contain `(y₀, y₁, …, y_{m-1})` for all but finitely many `y₀`. -/
def almostAll (Y : Type*) : ∀ m : ℕ, Filter (Fin m → Y)
  | 0 => pure default
  | m + 1 => (almostAll Y m).bind fun y => cofinite.map fun a => (Fin.cons a y : Fin (m + 1) → Y)

section AlmostAll

variable {X Y : Type*} {m : ℕ}

theorem eventually_almostAll_succ {P : (Fin (m + 1) → Y) → Prop} :
    (∀ᶠ y in almostAll Y (m + 1), P y) ↔
      ∀ᶠ y in almostAll Y m, ∀ᶠ a in cofinite, P (Fin.cons a y) := Iff.rfl

instance almostAll_neBot [Infinite Y] : ∀ m, NeBot (almostAll Y m)
  | 0 => pure_neBot
  | m + 1 => by
    have := almostAll_neBot m
    refine ⟨fun h => ?_⟩
    have h₁ : ∀ᶠ y in almostAll Y (m + 1), False := by rw [h]; exact eventually_bot
    obtain ⟨y, hy⟩ := (eventually_almostAll_succ.1 h₁).exists
    exact hy.exists.elim fun _ => id

/-- Almost all tuples of positive length are different from a given tuple. -/
theorem eventually_almostAll_ne [Infinite Y] (b : Fin (m + 1) → Y) :
    ∀ᶠ y in almostAll Y (m + 1), y ≠ b := by
  refine eventually_almostAll_succ.2 (.of_forall fun y => ?_)
  filter_upwards [(finite_singleton (b 0)).eventually_cofinite_notMem] with a ha h
  exact ha (by simpa using congrFun h 0)

variable [PlotSpace L M X] [PlotSpace L M Y] [IsSort L M X] [IsMinimalSort L M Y]

/-- A definable condition is true for almost all tuples, or its negation is. -/
theorem almostAll_or {P : (Fin m → Y) → Prop} (hP : L.DefinableOver (univ : Set M) P) :
    (∀ᶠ y in almostAll Y m, P y) ∨ ∀ᶠ y in almostAll Y m, ¬ P y := by
  induction m with
  | zero => exact em _
  | succ m ih =>
    have h : L.DefinableOver (univ : Set M) fun p : (Fin m → Y) × Y => P (Fin.cons p.2 p.1) :=
      hP.comp (by fun_prop)
    refine (ih (.eventually_sort h)).imp id fun h' => ?_
    refine eventually_almostAll_succ.2 (h'.mono fun y hy => ?_)
    exact (IsMinimalSort.eventually_or (h.comp (g := fun a => (y, a)) (by fun_prop))).resolve_left
      hy

/-- The quantifiers "for almost all tuples" and "for all but finitely many" can be exchanged. -/
theorem almostAll_swap {P : Y → (Fin m → Y) → Prop}
    (hP : L.DefinableOver (univ : Set M) fun p : Y × (Fin m → Y) => P p.1 p.2)
    (h : ∀ᶠ y in almostAll Y m, ∀ᶠ a in cofinite, P a y) :
    ∀ᶠ a in cofinite, ∀ᶠ y in almostAll Y m, P a y := by
  induction m with
  | zero => exact h
  | succ m ih =>
    simp only [eventually_almostAll_succ] at h ⊢
    have h₁ : L.DefinableOver (univ : Set M) fun p : (Y × (Fin m → Y)) × Y =>
        P p.1.1 (Fin.cons p.2 p.1.2) :=
      hP.comp (g := fun p : (Y × (Fin m → Y)) × Y => (p.1.1, Fin.cons p.2 p.1.2)) (by fun_prop)
    refine ih (P := fun a y => ∀ᶠ b in cofinite, P a (Fin.cons b y)) (.eventually_sort h₁) ?_
    filter_upwards [h] with y hy
    refine IsMinimalSort.eventually_swap (L := L) (M := M) (P := fun b a => P a (Fin.cons b y))
      ?_ hy
    exact h₁.comp (g := fun p : Y × Y => ((p.2, y), p.1)) (by fun_prop)

end AlmostAll

/-! ### Finite choice -/

section Choice

variable {X Y : Type*} [PlotSpace L M X] [PlotSpace L M Y] [IsSort L M X] [IsMinimalSort L M Y]

/-- Finite choice from definable subsets of a strongly minimal sort: a finite set is not changed,
and from a cofinite set we take the elements that belong to a fixed finite set. -/
theorem exists_finite_choice_sort₁ {S : X → Set Y} (hS : L.DefinableOver (univ : Set M) S) :
    ∃ (A : X → Set Y) (N : ℕ), L.DefinableOver (univ : Set M) A ∧
      ∀ x, A x ⊆ S x ∧ (A x).encard ≤ N ∧ ((S x).Nonempty → (A x).Nonempty) := by
  have _ : Infinite Y := IsMinimalSort.infinite L M
  obtain ⟨k, hk⟩ := IsMinimalSort.exists_encard_le_or hS
  obtain ⟨E, hE⟩ := Infinite.exists_subset_card_eq Y (k + 1)
  refine ⟨fun x => {y | y ∈ S x ∧ ((S x).encard ≤ k ∨ ∃ e : E, y = e)}, k + 1, ?_, fun x => ?_⟩
  · refine .ofPred (.and (by fun_prop) (.or ?_ (.exists_finite fun e => by fun_prop)))
    exact (DefinableOver.encard_le hS).comp .fst
  · refine ⟨fun y hy => hy.1, ?_, fun ⟨y, hy⟩ => ?_⟩
    · by_cases h : (S x).encard ≤ k
      · refine (encard_le_encard (sep_subset _ _)).trans (h.trans ?_)
        exact_mod_cast Nat.le_succ k
      · refine (encard_le_encard (t := (E : Set Y)) ?_).trans ?_
        · rintro y ⟨-, hy⟩
          obtain ⟨e, rfl⟩ := hy.resolve_left h
          exact e.2
        · rw [encard_coe_eq_coe_finsetCard, hE]
    · by_cases h : (S x).encard ≤ k
      · exact ⟨y, hy, .inl h⟩
      · by_contra! h'
        have h₁ : (E : Set Y) ⊆ (S x)ᶜ := fun e he he' =>
          (h'.le (show e ∈ {y | y ∈ S x ∧ ((S x).encard ≤ k ∨ ∃ e : E, y = e)} from
            ⟨he', .inr ⟨⟨e, he⟩, rfl⟩⟩) : False)
        have h₂ := (encard_le_encard h₁).trans ((hk x).resolve_left h)
        rw [encard_coe_eq_coe_finsetCard, hE] at h₂
        exact absurd h₂ (by exact_mod_cast Nat.not_succ_le_self k)

/-- **Finite choice** in a strongly minimal sort: for a definable family of sets of tuples there is
a definable family of finite subsets, with a bounded number of elements, that are not empty if the
given sets are not empty. -/
theorem exists_finite_choice_sort {m : ℕ} {S : X → Set (Fin m → Y)}
    (hS : L.DefinableOver (univ : Set M) S) :
    ∃ (A : X → Set (Fin m → Y)) (N : ℕ), L.DefinableOver (univ : Set M) A ∧
      ∀ x, A x ⊆ S x ∧ (A x).encard ≤ N ∧ ((S x).Nonempty → (A x).Nonempty) := by
  induction m with
  | zero =>
    refine ⟨S, 1, hS, fun x => ⟨subset_rfl, ?_, id⟩⟩
    rw [Nat.cast_one, encard_le_one_iff]
    exact fun _ _ _ _ => Subsingleton.elim _ _
  | succ m ih =>
    -- first the tuples without their first entry, then the first entry
    obtain ⟨A, N, hA, hA'⟩ := ih (S := fun x => {v | ∃ a, Fin.cons a v ∈ S x})
      (.ofPred (by fun_prop))
    obtain ⟨B, N', hB, hB'⟩ := exists_finite_choice_sort₁ (L := L) (M := M)
      (S := fun p : X × (Fin m → Y) => {a | Fin.cons a p.2 ∈ S p.1}) (.ofPred (by fun_prop))
    refine ⟨fun x => {w | Fin.tail w ∈ A x ∧ w 0 ∈ B (x, Fin.tail w)}, N * N', .ofPred (.and ?_ ?_),
      fun x => ⟨fun w hw => ?_, ?_, fun ⟨w, hw⟩ => ?_⟩⟩
    · exact .mem (by fun_prop) (.pi fun i => by unfold Fin.tail; fun_prop)
    · refine .mem (hB.comp (g := fun p : X × (Fin (m + 1) → Y) => (p.1, Fin.tail p.2)) ?_)
        (by fun_prop)
      exact .prodMk (by fun_prop) (.pi fun i => by unfold Fin.tail; fun_prop)
    · simpa using (hB' (x, Fin.tail w)).1 hw.2
    · refine (encard_le_encard (t := ⋃ v ∈ A x, (fun a => (Fin.cons a v : Fin (m + 1) → Y)) ''
        B (x, v)) fun w hw => ?_).trans ?_
      · exact mem_biUnion hw.1 ⟨w 0, hw.2, Fin.cons_self_tail w⟩
      · rw [Nat.cast_mul]
        exact encard_biUnion_le_mul (hA' x).2.1 fun v _ =>
          (encard_image_le _ _).trans (hB' (x, v)).2.1
    · obtain ⟨v, hv⟩ := (hA' x).2.2 ⟨Fin.tail w, w 0, by simpa using hw⟩
      obtain ⟨a, ha⟩ := (hB' (x, v)).2.2 ((hA' x).1 hv)
      exact ⟨Fin.cons a v, by simpa using hv, by simpa using ha⟩

end Choice

/-- In a definable family of sets of tuples from a strongly minimal sort, the number of elements of
the finite members is bounded. -/
theorem IsMinimalSort.exists_infinite_or_encard_le_pi {X Y : Type*} [PlotSpace L M X]
    [PlotSpace L M Y] [IsSort L M X] [IsMinimalSort L M Y] {ι : Type*} [Finite ι]
    {S : X → Set (ι → Y)} (hS : L.DefinableOver (univ : Set M) S) :
    ∃ N : ℕ, ∀ x, (S x).Infinite ∨ (S x).encard ≤ N := by
  have := Fintype.ofFinite ι
  choose N hN using fun i => exists_infinite_or_encard_le (L := L) (M := M)
    (S := fun x => (fun y : ι → Y => y i) '' S x) (by
      change L.DefinableOver (univ : Set M) fun x => {y | ∃ w, w ∈ S x ∧ w i = y}
      fun_prop)
  refine ⟨∏ i, N i, fun x => ?_⟩
  by_cases h : ∃ i, ((fun y : ι → Y => y i) '' S x).Infinite
  · obtain ⟨i, hi⟩ := h
    exact .inl hi.of_image
  · push Not at h
    right
    calc (S x).encard ≤ (Set.pi univ fun i => (fun y : ι → Y => y i) '' S x).encard :=
          encard_le_encard fun y hy i _ => ⟨y, hy, rfl⟩
      _ = ∏ i, ((fun y : ι → Y => y i) '' S x).encard := encard_pi_eq_prod_encard
      _ ≤ ∏ i, (N i : ℕ∞) := Finset.prod_le_prod fun i _ =>
        (hN i x).resolve_left (not_infinite.2 (h i))
      _ = _ := by push_cast; rfl

/-! ### Fields that are sorts -/

variable (L M) in
/-- The field `K` is a sort of `M`, and its addition and its multiplication are definable with
parameters. -/
class DefinableFieldSort (K : Type*) [Field K] [PlotSpace L M K] : Prop extends IsSort L M K where
  definable_add : L.DefinableOver (univ : Set M) fun p : K × K => p.1 + p.2
  definable_mul : L.DefinableOver (univ : Set M) fun p : K × K => p.1 * p.2

namespace DefinableOver

variable {K : Type*} [Field K] [PlotSpace L M K] [DefinableFieldSort L M K] {X : Type*}
  [PlotSpace L M X] {f g : X → K}

@[fun_prop]
theorem field_add (hf : L.DefinableOver (univ : Set M) f) (hg : L.DefinableOver (univ : Set M) g) :
    L.DefinableOver (univ : Set M) fun x => f x + g x :=
  DefinableFieldSort.definable_add.comp (hf.prodMk hg)

@[fun_prop]
theorem field_mul (hf : L.DefinableOver (univ : Set M) f) (hg : L.DefinableOver (univ : Set M) g) :
    L.DefinableOver (univ : Set M) fun x => f x * g x :=
  DefinableFieldSort.definable_mul.comp (hf.prodMk hg)

@[fun_prop]
theorem field_neg (hf : L.DefinableOver (univ : Set M) f) :
    L.DefinableOver (univ : Set M) fun x => -f x := by
  have h : L.DefinableOver (univ : Set M) fun x => (-1) * f x := by fun_prop
  simpa using h

@[fun_prop]
theorem field_sub (hf : L.DefinableOver (univ : Set M) f) (hg : L.DefinableOver (univ : Set M) g) :
    L.DefinableOver (univ : Set M) fun x => f x - g x := by
  simpa only [sub_eq_add_neg] using hf.field_add hg.field_neg

@[fun_prop]
theorem field_inv (hf : L.DefinableOver (univ : Set M) f) :
    L.DefinableOver (univ : Set M) fun x => (f x)⁻¹ := by
  refine .of_graph_sort ?_
  have h : L.DefinableOver (univ : Set M) fun p : X × K =>
      (f p.1 = 0 ∧ p.2 = 0) ∨ f p.1 * p.2 = 1 := by fun_prop
  refine (congrArg _ (funext fun p => propext ?_)).mp h
  constructor
  · rintro (⟨h₁, h₂⟩ | h)
    · rw [h₁, h₂, inv_zero]
    · exact (eq_inv_of_mul_eq_one_right h).symm
  · rintro h
    by_cases h₀ : f p.1 = 0
    · exact .inl ⟨h₀, by rw [← h, h₀, inv_zero]⟩
    · exact .inr (by rw [← h, mul_inv_cancel₀ h₀])

@[fun_prop]
theorem field_div (hf : L.DefinableOver (univ : Set M) f) (hg : L.DefinableOver (univ : Set M) g) :
    L.DefinableOver (univ : Set M) fun x => f x / g x := by
  simpa only [div_eq_mul_inv] using hf.field_mul hg.field_inv

@[fun_prop]
theorem field_pow (hf : L.DefinableOver (univ : Set M) f) (n : ℕ) :
    L.DefinableOver (univ : Set M) fun x => f x ^ n := by
  induction n with
  | zero => simpa using const_sort (L := L) (X := X) (1 : K)
  | succ n ih => simpa only [pow_succ] using ih.field_mul hf

@[fun_prop]
theorem field_sum {I : Type*} {s : Finset I} {f : I → X → K}
    (hf : ∀ i, L.DefinableOver (univ : Set M) (f i)) :
    L.DefinableOver (univ : Set M) fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const_sort (L := L) (X := X) (0 : K)
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (hf i).field_add ih

@[fun_prop]
theorem field_prod {I : Type*} {s : Finset I} {f : I → X → K}
    (hf : ∀ i, L.DefinableOver (univ : Set M) (f i)) :
    L.DefinableOver (univ : Set M) fun x => ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const_sort (L := L) (X := X) (1 : K)
  | insert i s hi ih => simpa only [Finset.prod_insert hi] using (hf i).field_mul ih

end DefinableOver

end FirstOrder.Language
