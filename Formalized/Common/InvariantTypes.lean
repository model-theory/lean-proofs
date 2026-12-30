module

public import Formalized.Common.Forking
public import Formalized.Common.Monster.Saturated
public import Mathlib.ModelTheory.ElementarySubstructures
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Finite
public import Mathlib.Order.Filter.Ultrafilter.Defs

/-!
# Global types, invariant types and Morley sequences

Let `U` be a structure, for example a monster model. A *global type* is a complete type over `U`.

* `FirstOrder.Language.GlobalType`: global types in a tuple of variables `α`.
* `FirstOrder.Language.GlobalType.Contains`: the formula `φ(x; b)`, where `b` is a tuple from `U`,
  belongs to the type.
* `FirstOrder.Language.GlobalType.Realizes`: a tuple realizes the restriction `p|_A` of the global
  type `p` to a set `A`.
* `FirstOrder.Language.GlobalType.IsInvariant`: the type is invariant over the set `A`, that is,
  whether `φ(x; b)` belongs to it depends only on `φ` and on the type of `b` over `A`. If `U` is
  strongly `κ`-homogeneous for an infinite cardinal `κ` and `A` has fewer than `κ` elements, this
  means that the automorphisms of `U` over `A` fix the type.
* `FirstOrder.Language.GlobalType.IsMorleySequence`: `a₀, a₁, …` is a Morley sequence of `p` over
  `A`, that is, `aᵢ` realizes the restriction of `p` to `A` and the entries of the `aⱼ` for `j < i`.
* `FirstOrder.Language.GlobalType.Compatible`: compatible types. In an NTP₂ theory, and for global
  types that are invariant over an extension base `A`, for example over a model, this is the notion
  of P. Simon, *On amalgamation in NTP₂ theories and generically simple generics*, Notre Dame J.
  Formal Logic 61 (2020), Definition 2.5. There it is defined for a type over `B` and a type over
  `C` that do not fork over `A`.
* `FirstOrder.Language.GlobalType.exists_isMorleySequence`: in a saturated structure, types in
  finitely many variables have Morley sequences over small sets.
* `FirstOrder.Language.GlobalType.limit`: the limit of a family of tuples along an ultrafilter. If
  the tuples lie in the set `A`, then the limit is invariant over `A`. The type of every finite
  tuple over an elementary substructure `M` extends to a limit of tuples from `M`
  (`FirstOrder.Language.GlobalType.exists_limit_realizes`).
* `FirstOrder.Language.not_typeForks_of_forall_exists`: if every formula in the type of `a` over `B`
  is satisfied by a tuple from `C`, then this type does not fork over `C`.
-/

@[expose] public section

universe u v w u₁ u₂

open Cardinal

namespace FirstOrder.Language

/-- A **global type** over the structure `U` in the variables `α`: a complete type with parameters
from `U`. A formula with parameters from `U` is given as a formula without parameters whose
variables are those in `α` and one more variable for each element of `U`. The conditions say that
the type is finitely satisfiable in `U` and that it contains every formula or its negation. -/
structure GlobalType (L : Language.{u, v}) (U : Type w) [L.Structure U] (α : Type u₁) where
  /-- The formulas that belong to the type. -/
  formulas : Set (L.Formula (α ⊕ U))
  /-- Finitely many formulas of the type are satisfied by some tuple. -/
  exists_realize : ∀ s : Finset (L.Formula (α ⊕ U)), (s : Set (L.Formula (α ⊕ U))) ⊆ formulas →
    ∃ a : α → U, ∀ φ ∈ s, φ.Realize (Sum.elim a id)
  /-- The type is complete. -/
  mem_or_not_mem : ∀ φ, φ ∈ formulas ∨ φ.not ∈ formulas

namespace GlobalType

variable {L : Language.{u, v}} {U : Type w} [L.Structure U] {α : Type u₁} {β : Type u₂}

section Definitions

variable (p q : L.GlobalType U α)

/-- The formula `φ(x; b)` belongs to the type `p`. -/
def Contains (φ : L.Formula (α ⊕ β)) (b : β → U) : Prop :=
  φ.relabel (Sum.map id b) ∈ p.formulas

/-- The tuple `a` **realizes** the restriction `p|_A` of the global type `p` to the set `A`: it
satisfies all formulas in `p` whose parameters belong to `A`. -/
def Realizes (A : Set U) (a : α → U) : Prop :=
  ∀ φ : L.Formula (α ⊕ A), p.Contains φ (fun c => (c : U)) →
    φ.Realize (Sum.elim a fun c => (c : U))

/-- The global type `p` is **invariant** over the set `A`: if the tuples `b` and `c` have the same
type over `A`, then `p` contains `φ(x; b)` if and only if it contains `φ(x; c)`. -/
def IsInvariant (A : Set U) : Prop :=
  ∀ (n : ℕ) (φ : L.Formula (α ⊕ Fin n)) (b c : Fin n → U),
    L.SameTypeOver A b c → (p.Contains φ b ↔ p.Contains φ c)

/-- The sequence `a₀, a₁, …` is a **Morley sequence** of the global type `p` over the set `A`:
every `aᵢ` realizes the restriction of `p` to `A` and the entries of the `aⱼ` with `j < i`. -/
def IsMorleySequence (A : Set U) (a : ℕ → α → U) : Prop :=
  ∀ i, p.Realizes (A ∪ {x | ∃ j < i, ∃ k, x = a j k}) (a i)

/-- The global types `p` and `q` are **compatible** over the set `A`. For all small sets `B` and `C`
that contain `A` the following holds. Whenever `B'` has the same type as `B` over `A` and does not
fork with `C` over `A`, there is a realization `a` of `p|_{B'} ∪ q|_C` that does not fork with
`B' ∪ C` over `A`. *Small* means that there are fewer than `κ` elements. The set `B'` is given by
its enumeration `f` along `B`. That `B'` does not fork with `C` over `A` means that the type of `f`
over `C` does not fork over `A`. -/
def Compatible (κ : Cardinal.{w}) (A : Set U) (p q : L.GlobalType U α) : Prop :=
  ∀ B C : Set U, A ⊆ B → A ⊆ C → #B < κ → #C < κ →
    ∀ f : B → U, L.SameTypeOver A (fun b : B => (b : U)) f → ¬ L.TypeForks f C A →
      ∃ a : α → U, p.Realizes (Set.range f) a ∧ q.Realizes C a ∧
        ¬ L.TypeForks a (Set.range f ∪ C) A

/-- The **limit** of the family of tuples `a i` along the ultrafilter `𝒰`: it contains the formula
`φ(x; b)` if `φ(a i; b)` holds for almost all `i`. -/
def limit {ι : Type*} (𝒰 : Ultrafilter ι) (a : ι → α → U) : L.GlobalType U α where
  formulas := {φ | ∀ᶠ i in (𝒰 : Filter ι), φ.Realize (Sum.elim (a i) id)}
  exists_realize s hs :=
    ((Filter.eventually_all_finset s).2 fun _ hφ => hs hφ).exists.imp' a fun _ h => h
  mem_or_not_mem _ := (𝒰.em _).imp id fun h => h.mono fun _ => Formula.realize_not.2

end Definitions

/-! ### Basic properties -/

section Basic

theorem contains_iff_realize {φ : L.Formula (α ⊕ β)} {b : β → U} (a : α → U) :
    (φ.relabel (Sum.map id b)).Realize (Sum.elim a id) ↔ φ.Realize (Sum.elim a b) := by
  rw [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id, Function.id_comp]

variable {p : L.GlobalType U α} {A B : Set U} {a : α → U}

/-- Whether a formula belongs to a global type depends only on the set that it defines. -/
theorem mem_congr {φ ψ : L.Formula (α ⊕ U)}
    (h : ∀ a : α → U, φ.Realize (Sum.elim a id) ↔ ψ.Realize (Sum.elim a id)) :
    φ ∈ p.formulas ↔ ψ ∈ p.formulas := by
  classical
  suffices key : ∀ {φ ψ : L.Formula (α ⊕ U)},
      (∀ a : α → U, φ.Realize (Sum.elim a id) → ψ.Realize (Sum.elim a id)) →
        φ ∈ p.formulas → ψ ∈ p.formulas from
    ⟨key fun a => (h a).1, key fun a => (h a).2⟩
  intro φ ψ h hφ
  refine (p.mem_or_not_mem ψ).resolve_right fun hψ => ?_
  obtain ⟨a, ha⟩ := p.exists_realize {φ, ψ.not} (by simp [Set.insert_subset_iff, hφ, hψ])
  exact Formula.realize_not.1 (ha ψ.not (by simp)) (h a (ha φ (by simp)))

/-- A global type does not contain a formula and its negation. -/
theorem not_mem_iff {φ : L.Formula (α ⊕ U)} : φ.not ∈ p.formulas ↔ φ ∉ p.formulas := by
  classical
  refine ⟨fun h h' => ?_, (p.mem_or_not_mem φ).resolve_left⟩
  obtain ⟨a, ha⟩ := p.exists_realize {φ, φ.not} (by simp [Set.insert_subset_iff, h, h'])
  exact Formula.realize_not.1 (ha φ.not (by simp)) (ha φ (by simp))

theorem contains_not {φ : L.Formula (α ⊕ β)} {b : β → U} :
    p.Contains φ.not b ↔ ¬ p.Contains φ b := by
  rw [Contains, Contains, ← not_mem_iff]
  exact mem_congr fun a => by simp

/-- If `a` realizes `p|_A`, then `a` satisfies `φ(x; b)`, where `b` is a tuple from `A`, if and only
if this formula belongs to `p`. -/
theorem Realizes.realize_iff (h : p.Realizes A a) (φ : L.Formula (α ⊕ β)) (b : β → U)
    (hb : ∀ i, b i ∈ A) : p.Contains φ b ↔ φ.Realize (Sum.elim a b) := by
  suffices key : ∀ φ : L.Formula (α ⊕ β), p.Contains φ b → φ.Realize (Sum.elim a b) from
    ⟨key φ, fun hφ => by_contra fun hn =>
      Formula.realize_not.1 (key φ.not (contains_not.2 hn)) hφ⟩
  intro φ hφ
  have := h (φ.relabel (Sum.map id fun i => (⟨b i, hb i⟩ : A))) ((mem_congr fun c => by
    rw [contains_iff_realize, contains_iff_realize, Formula.realize_relabel, Sum.elim_comp_map]
    rfl).1 hφ)
  rwa [Formula.realize_relabel, Sum.elim_comp_map] at this

theorem Realizes.mono (h : p.Realizes A a) (hB : B ⊆ A) : p.Realizes B a := fun φ hφ =>
  (h.realize_iff φ _ fun c => hB c.2).1 hφ

/-- In a `κ`-saturated structure the restriction of a global type to a set with fewer than `κ`
elements is realized, if there are fewer than `κ` variables. -/
theorem exists_realizes {κ : Cardinal.{w}} (hU : L.IsSaturated κ U) (hκ : ℵ₀ ≤ κ)
    (hα : lift.{w} #α < lift.{u₁} κ) (hA : #A < κ) (p : L.GlobalType U α) :
    ∃ a, p.Realizes A a := by
  classical
  obtain ⟨a, ha⟩ := hU.exists_realize_of_small hκ (lift_lt.2 hA) hα (fun c : A => (c : U))
    {φ | p.Contains (φ.relabel Sum.swap) fun c : A => (c : U)} fun s hs => by
      obtain ⟨a, ha⟩ := p.exists_realize
        (s.image fun φ => (φ.relabel Sum.swap).relabel (Sum.map id fun c : A => (c : U))) (by
          intro ψ hψ
          obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hψ)
          exact hs hφ)
      refine ⟨a, fun φ hφ => ?_⟩
      have := (contains_iff_realize a).1 (ha _ (Finset.mem_image_of_mem _ hφ))
      rwa [Formula.realize_relabel, Sum.elim_swap] at this
  refine ⟨a, fun φ hφ => ?_⟩
  have := ha (φ.relabel Sum.swap) ((mem_congr fun c => by
    rw [contains_iff_realize, contains_iff_realize, Formula.realize_relabel, Sum.elim_swap,
      Formula.realize_relabel, Sum.elim_swap]).1 hφ)
  rwa [Formula.realize_relabel, Sum.elim_swap] at this

/-- **Existence of Morley sequences.** In a `κ`-saturated structure, where `κ` is uncountable, every
global type in finitely many variables has a Morley sequence over every set with fewer than `κ`
elements. -/
theorem exists_isMorleySequence {κ : Cardinal.{w}} (hU : L.IsSaturated κ U) (hκ : ℵ₀ < κ)
    [Finite α] (hA : #A < κ) (p : L.GlobalType U α) : ∃ a, p.IsMorleySequence A a := by
  classical
  have key (s : Finset (α → U)) : ∃ a, p.Realizes (A ∪ {x | ∃ b ∈ s, ∃ k, x = b k}) a := by
    refine exists_realizes hU hκ.le (lift_mk_lt_of_finite hκ.le) ?_ p
    have hfin : {x | ∃ b ∈ s, ∃ k, x = b k}.Finite := by
      refine ((s.finite_toSet.prod (Set.finite_univ (α := α))).image fun z => z.1 z.2).subset ?_
      rintro _ ⟨b, hb, k, rfl⟩
      exact ⟨(b, k), ⟨hb, trivial⟩, rfl⟩
    exact (mk_union_le _ _).trans_lt (add_lt_of_lt hκ.le hA (hfin.mk_lt_aleph0.trans hκ))
  choose g hg using key
  -- the finite set of the first `i` tuples of the sequence
  let s : ℕ → Finset (α → U) := fun i => Nat.rec ∅ (fun _ t => insert (g t) t) i
  have hs : ∀ i, ∀ j < i, g (s j) ∈ s i := fun i => by
    induction i with
    | zero => exact fun j hj => absurd hj (Nat.not_lt_zero j)
    | succ i ih =>
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
      · exact Finset.mem_insert_of_mem (ih j h)
      · exact Finset.mem_insert_self _ _
  refine ⟨fun i => g (s i), fun i => (hg (s i)).mono (Set.union_subset_union_right _ ?_)⟩
  rintro _ ⟨j, hj, k, rfl⟩
  exact ⟨_, hs i j hj, k, rfl⟩

end Basic

/-! ### Limits along ultrafilters -/

section Limit

variable {ι : Type*} {𝒰 : Ultrafilter ι} {a : ι → α → U}

theorem contains_limit {φ : L.Formula (α ⊕ β)} {b : β → U} :
    (limit 𝒰 a).Contains φ b ↔ ∀ᶠ i in (𝒰 : Filter ι), φ.Realize (Sum.elim (a i) b) :=
  Filter.eventually_congr (.of_forall fun i => contains_iff_realize (a i))

/-- A limit of tuples from the set `A` is invariant over `A`. -/
theorem isInvariant_limit {A : Set U} (h : ∀ i k, a i k ∈ A) :
    (limit (L := L) 𝒰 a).IsInvariant A := by
  intro n φ b c hbc
  rw [contains_limit, contains_limit]
  refine Filter.eventually_congr (.of_forall fun i => ?_)
  simpa only [Formula.realize_relabel, Sum.elim_swap] using
    hbc.realize_iff (φ.relabel Sum.swap) (a i) (h i)

end Limit

/-- **Every type over an elementary substructure has a coheir.** Let `M` be an elementary
substructure of `U`, and let `d` be a finite tuple. Then `d` realizes the restriction to `M` of a
global type that is a limit of tuples from `M`. -/
theorem exists_limit_realizes {L : Language.{u, v}} {U : Type w} [L.Structure U] {α : Type u₁}
    [Finite α] (M : L.ElementarySubstructure U) (d : α → U) :
    ∃ (ι : Type (max u v w u₁)) (𝒰 : Ultrafilter ι) (a : ι → α → U), (∀ i k, a i k ∈ M) ∧
      (limit (L := L) 𝒰 a).Realizes M d := by
  classical
  let S := {φ : L.Formula (α ⊕ M) // φ.Realize (Sum.elim d fun c : M => (c : U))}
  -- finitely many formulas over `M` that are true of `d` are true of a tuple from `M`
  have key (F : Finset S) : ∃ a : α → M, ∀ φ ∈ F,
      φ.1.Realize (Sum.elim (fun k => (a k : U)) fun c : M => (c : U)) := by
    obtain ⟨a, ha⟩ := (M.subtype.sameType id).symm.exists_forall_realize_sumElim
      (F.image fun φ => φ.1.relabel Sum.swap) (x := d) fun ψ hψ => by
        obtain ⟨φ, -, rfl⟩ := Finset.mem_image.1 hψ
        rw [Formula.realize_relabel, Sum.elim_swap]
        exact φ.2
    refine ⟨a, fun φ hφ => ?_⟩
    have h := ha _ (Finset.mem_image_of_mem _ hφ)
    rw [Formula.realize_relabel, Sum.elim_swap, ← M.subtype.map_formula, Sum.comp_elim] at h
    exact h
  choose a ha using key
  refine ⟨Finset S, .of Filter.atTop, fun F k => a F k, fun F k => (a F k).2, fun φ hφ => ?_⟩
  by_contra hn
  have h := ((Filter.eventually_ge_atTop {(⟨φ.not, Formula.realize_not.2 hn⟩ : S)}).filter_mono
    (Ultrafilter.of_le _)).and (contains_limit.1 hφ)
  obtain ⟨F, hF, hF'⟩ := h.exists
  exact Formula.realize_not.1 (ha F _ (hF (Finset.mem_singleton_self _))) hF'

end GlobalType

/-! ### Finitely satisfiable types do not fork -/

/-- **Coheirs do not fork.** If every formula with parameters from `B` that the tuple `a` satisfies
is also satisfied by a tuple from `C`, then the type of `a` over `B` does not fork over `C`. -/
theorem not_typeForks_of_forall_exists {L : Language.{u, v}} {U : Type w} [L.Structure U]
    {α : Type u₁} {a : α → U} {B C : Set U}
    (h : ∀ (n : ℕ) (φ : L.Formula (α ⊕ Fin n)) (b : Fin n → U), (∀ i, b i ∈ B) →
      φ.Realize (Sum.elim a b) → ∃ c : α → U, (∀ i, c i ∈ C) ∧ φ.Realize (Sum.elim c b)) :
    ¬ L.TypeForks a B C := by
  rintro ⟨n, φ, b, hb, hφ, N, _, e, r, m, ψ, d, hd, hφψ⟩
  obtain ⟨c, hc, hcb⟩ := h n φ b hb hφ
  -- the tuple `c` satisfies one of the formulas that divide over `C`
  obtain ⟨l, hl⟩ := hφψ (e ∘ c) (by rwa [← Sum.comp_elim, e.map_formula])
  obtain ⟨N', _, e', k, s, hs, hk⟩ := hd l
  -- and then it satisfies the same formula for all tuples of the sequence
  refine hk (Finset.range k) (Finset.card_range k) ⟨e' ∘ e ∘ c, fun i _ => ?_⟩
  have key := (hs i).realize_iff ((ψ l).relabel Sum.swap) (e' ∘ e ∘ c) fun j =>
    Set.mem_image_of_mem _ (Set.mem_image_of_mem _ (hc j))
  simp only [Formula.realize_relabel, Sum.elim_swap] at key
  rw [key, ← Sum.comp_elim, e'.map_formula]
  exact hl

namespace GlobalType

/-- Let the tuple `d` realize the restriction to a set `C` of a limit of tuples from a subset `M` of
`C`. Then the type of the set `M ∪ range d` over `C` does not fork over `M`. -/
theorem not_typeForks_of_realizes_limit {L : Language.{u, v}} {U : Type w} [L.Structure U]
    {α : Type u₁} {ι : Type u₂} {𝒰 : Ultrafilter ι} {a : ι → α → U} {M C : Set U}
    (ha : ∀ i k, a i k ∈ M) (hMC : M ⊆ C) {d : α → U} (hd : (limit (L := L) 𝒰 a).Realizes C d) :
    ¬ L.TypeForks (fun x : (M ∪ Set.range d : Set U) => (x : U)) C M := by
  classical
  refine not_typeForks_of_forall_exists fun n φ b hb hφ => ?_
  -- an element of `M ∪ range d` belongs to `M`, or it is an entry of `d`
  have hx (x : (M ∪ Set.range d : Set U)) :
      ∃ y : α ⊕ C, Sum.elim d (fun c : C => (c : U)) y = x ∧
        ∀ i, Sum.elim (a i) (fun c : C => (c : U)) y ∈ M := by
    obtain ⟨x, hx | ⟨k, rfl⟩⟩ := x
    · exact ⟨.inr ⟨x, hMC hx⟩, rfl, fun _ => hx⟩
    · exact ⟨.inl k, rfl, fun i => ha i k⟩
  choose ρ hρ hρM using hx
  let σ : (M ∪ Set.range d : Set U) ⊕ Fin n → α ⊕ C := Sum.elim ρ fun i => .inr ⟨b i, hb i⟩
  have key : (φ.relabel σ).Realize (Sum.elim d fun c : C => (c : U)) := by
    rw [Formula.realize_relabel]
    convert hφ using 1
    funext x
    rcases x with x | x
    · exact hρ x
    · rfl
  obtain ⟨i, hi⟩ := (contains_limit.1 ((hd.realize_iff _ _ fun c => c.2).2 key)).exists
  refine ⟨fun x => Sum.elim (a i) (fun c : C => (c : U)) (ρ x), fun x => hρM x i, ?_⟩
  rw [Formula.realize_relabel] at hi
  convert hi using 1
  funext x
  rcases x with x | x <;> rfl

end GlobalType

end FirstOrder.Language
