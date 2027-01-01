module

public import Formalized.P0095.Structures

/-!
# P0095: structures with several sorts, and their code with one sort

In the paper *Minimal fields are algebraically closed*, the field `K` may be one of several sorts of
a structure. The languages of Mathlib have only one sort. Therefore the theorems in
`Formalized.P0095.Sorts` are about structures with one sort, and a structure with several sorts is
coded by the disjoint union of its sorts, with a predicate for each sort. This file defines
structures with several sorts and their definable sets directly, and it shows that the coding does
not change the definable sets. In `Formalized.P0095.Sorts.Several` this is used to prove the theorem
on cofinal families and arithmetic for a field that is one of several sorts.

## Definitions

* `P0095.ManySorted I`: a structure whose sorts are indexed by the set `I`. It is given by relations
  between elements of given sorts. As usual, a function is given by its graph.
* `P0095.ManySorted.Definable`: the sets of tuples of elements of given sorts that are definable
  with parameters. The definition does not use formulas. It says that the definable sets are the
  sets that one gets from the relations, from the equality of two elements of a sort and from single
  elements by the operations that correspond to Boolean operations, to substitutions of variables
  and to existential quantifiers over variables of given sorts.
* `P0095.ManySorted.Total`, `P0095.ManySorted.language`: the structure with one sort that codes a
  structure with several sorts. Its universe is the disjoint union of all sorts. It has the given
  relations and a predicate for each sort.

## Results

* `P0095.ManySorted.definable_iff`: a set of tuples of elements of given sorts is definable in the
  structure with several sorts if and only if it is definable in the structure with one sort. There
  may be infinitely many sorts.
* `P0095.ManySorted.Definable.exists_restrict`: only finitely many sorts occur in the definition of
  a definable set. So the set is already definable in a part of the structure that has only finitely
  many sorts.

## The proof

* *From several sorts to one sort* (`P0095.ManySorted.Definable.image_code`). The operations that
  occur in the definition of definable sets preserve definability in the structure with one sort.
* *From one sort to several sorts* (`P0095.ManySorted.definable_of_definable`). Let `φ` be a formula
  of the language with one sort, and choose a sort for each of its free variables. By induction on
  `φ`, the tuples of elements of these sorts that satisfy `φ` form a definable set. A quantifier
  over the disjoint union is replaced by one quantifier for each of finitely many sorts: the sorts
  that occur in `φ`, the sorts of the free variables, and one more sort. This is enough, because one
  can exchange two elements whose sorts do not occur in `φ` without changing the truth of `φ`
  (`P0095.ManySorted.exists_finite_perm`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set

universe u v w

namespace P0095

/-! ### Structures with several sorts -/

/-- **Structures with several sorts.** The sorts are indexed by the set `I`, and `S i` is the set of
the elements of the sort `i`. The structure is given by its relations. The arguments of the relation
`rel r` are elements of the sorts `sort r 0`, `sort r 1`, …, and `arity r` is their number. As
usual, a function is given by its graph. -/
structure ManySorted (I : Type u) where
  /-- The elements of a sort. -/
  S : I → Type w
  /-- The names of the relations. -/
  Rel : Type v
  /-- The number of the arguments of a relation. -/
  arity : Rel → ℕ
  /-- The sorts of the arguments of a relation. -/
  sort : ∀ r, Fin (arity r) → I
  /-- The relations. -/
  rel : ∀ r, Set (∀ k, S (sort r k))

namespace ManySorted

variable {I : Type u} (M : ManySorted.{u, v, w} I)

/-- **Definable sets in a structure with several sorts.** Let `σ` assign a sort to every element of
a finite set `α`. We consider tuples `v` whose entries are indexed by `α`, where `v a` is an element
of the sort `σ a`. A set of such tuples is *definable* in `M` with parameters if one gets it in
finitely many steps from the set of all tuples, from the relations of `M`, from the equality of two
elements of one sort and from single elements by the following operations: complements,
intersections, preimages and images under the maps `v ↦ v ∘ f` that omit, permute or repeat entries.
The preimages correspond to substitutions of variables, and the images correspond to existential
quantifiers over variables of given sorts. So these are the sets that are defined by first-order
formulas in which every variable has a sort. A similar definition without formulas is Definition
B.1.2 in M. Aschenbrenner, L. van den Dries and J. van der Hoeven, *Asymptotic Differential Algebra
and Model Theory of Transseries*, arXiv:1509.02588. -/
inductive Definable : ∀ {α : Type} (σ : α → I), Set (∀ a, M.S (σ a)) → Prop
  /-- The set of all tuples is definable. -/
  | univ {α : Type} [Finite α] (σ : α → I) : Definable σ Set.univ
  /-- The relations of the structure are definable. -/
  | rel (r : M.Rel) : Definable (M.sort r) (M.rel r)
  /-- The equality of two elements of the sort `i` is definable. -/
  | eq (i : I) : Definable (fun _ : Fin 2 => i) {v | v 0 = v 1}
  /-- An element `c` of the sort `i` can be used as a parameter. -/
  | const (i : I) (c : M.S i) : Definable (fun _ : Fin 1 => i) {v | v 0 = c}
  /-- The complement of a definable set is definable. -/
  | compl {α : Type} [Finite α] {σ : α → I} {D : Set (∀ a, M.S (σ a))} :
      Definable σ D → Definable σ Dᶜ
  /-- The intersection of two definable sets is definable. -/
  | inter {α : Type} {σ : α → I} {D E : Set (∀ a, M.S (σ a))} :
      Definable σ D → Definable σ E → Definable σ (D ∩ E)
  /-- Preimages of definable sets are definable. -/
  | preimage {α β : Type} [Finite α] [Finite β] (σ : β → I) (f : α → β)
      {D : Set (∀ a, M.S (σ (f a)))} :
      Definable (fun a => σ (f a)) D → Definable σ {v | (fun a => v (f a)) ∈ D}
  /-- Images of definable sets are definable. -/
  | image {α β : Type} [Finite α] [Finite β] (σ : β → I) (f : α → β) {D : Set (∀ b, M.S (σ b))} :
      Definable σ D → Definable (fun a => σ (f a)) {v | ∃ u ∈ D, v = fun a => u (f a)}

/-! ### First properties of definable sets -/

section Basic

variable {M} {α : Type} [Finite α] {σ : α → I}

/-- The empty set is definable. -/
theorem Definable.empty (σ : α → I) : M.Definable σ ∅ := by
  simpa using (Definable.univ (M := M) σ).compl

/-- The intersection of finitely many definable sets is definable. -/
theorem Definable.iInter {ι : Type*} [Finite ι] {D : ι → Set (∀ a, M.S (σ a))}
    (h : ∀ i, M.Definable σ (D i)) : M.Definable σ (⋂ i, D i) := by
  classical
  cases nonempty_fintype ι
  have key (s : Finset ι) : M.Definable σ (⋂ i ∈ s, D i) := by
    induction s using Finset.induction_on with
    | empty => simpa using Definable.univ σ
    | insert i s _ ih => simpa using (h i).inter ih
  simpa using key Finset.univ

/-- A condition that does not depend on the tuple is definable. -/
theorem Definable.of_prop (σ : α → I) (p : Prop) : M.Definable σ {_v | p} := by
  by_cases hp : p
  · simpa [hp] using Definable.univ σ
  · simpa [hp] using Definable.empty σ

end Basic

/-! ### The structure with one sort -/

/-- The disjoint union of all sorts. It is the universe of the structure with one sort. -/
abbrev Total : Type (max u w) := Σ i, M.S i

/-- The relation symbols of the language with one sort. The number is the number of arguments. -/
inductive Symbol : ℕ → Type (max u v)
  /-- A symbol for each relation of the given structure. -/
  | rel (r : M.Rel) : Symbol (M.arity r)
  /-- A predicate for each sort. -/
  | sort (i : I) : Symbol 1

/-- The language with a symbol for each relation of the given structure and with a predicate for
each sort. It has no function symbols. -/
def language : Language.{0, max u v} := ⟨fun _ => Empty, M.Symbol⟩

/-- A tuple of elements of given sorts, regarded as a tuple of elements of the disjoint union. -/
def code {α : Type} (σ : α → I) (v : ∀ a, M.S (σ a)) : α → M.Total := fun a => ⟨σ a, v a⟩

/-- **The structure with one sort** that codes the given structure. -/
instance : M.language.Structure M.Total where
  funMap f := f.elim
  RelMap r x := match r with
    | .rel r => x ∈ M.code (M.sort r) '' M.rel r
    | .sort i => (x 0).1 = i

variable {M}

/-- Different tuples have different codes. -/
theorem code_injective {α : Type} (σ : α → I) : Function.Injective (M.code σ) := fun v v' h =>
  funext fun a => by simpa [code] using congrFun h a

/-! ### From one sort to several sorts -/

section OneToSeveral

variable {α : Type} [Finite α]

/-- It is a definable condition on a tuple that two entries are equal as elements of the disjoint
union. If their sorts are different, then the condition does not hold for any tuple. -/
theorem definable_code_eq (σ : α → I) (a b : α) :
    M.Definable σ {v | M.code σ v a = M.code σ v b} := by
  by_cases h : σ a = σ b
  · have key (σ' : Fin 2 → I) (h' : σ' 0 = σ' 1) :
        M.Definable σ' {v | (⟨σ' 0, v 0⟩ : M.Total) = ⟨σ' 1, v 1⟩} := by
      obtain ⟨i, rfl⟩ : ∃ i, σ' = fun _ => i :=
        ⟨σ' 0, funext fun k => by fin_cases k; exacts [rfl, h'.symm]⟩
      simpa using Definable.eq (M := M) i
    exact (key (fun k => σ (![a, b] k)) h).preimage σ ![a, b]
  · rw [show {v | M.code σ v a = M.code σ v b} = ∅ from eq_empty_of_forall_notMem
      fun v (hv : M.code σ v a = M.code σ v b) => h (congrArg Sigma.fst hv)]
    exact .empty σ

/-- It is a definable condition on a tuple that some of its entries satisfy a relation of the
structure with one sort. -/
theorem definable_relMap_code (σ : α → I) {n : ℕ} (r : M.language.Relations n) (g : Fin n → α) :
    M.Definable σ {v | Structure.RelMap r fun k => M.code σ v (g k)} := by
  rcases r with r | i
  · -- The entries must be equal to the entries of a tuple that satisfies the relation.
    let σ' : Fin (M.arity r) ⊕ α → I := Sum.elim (M.sort r) σ
    have h₁ : M.Definable σ' {w | (fun k => w (.inl k)) ∈ M.rel r} :=
      (Definable.rel r).preimage σ' Sum.inl
    have h₂ : M.Definable σ' (⋂ k, {w | M.code σ' w (.inr (g k)) = M.code σ' w (.inl k)}) :=
      .iInter fun k => definable_code_eq σ' _ _
    have h₃ : M.Definable σ {v | ∃ w ∈ {w : ∀ b, M.S (σ' b) | (fun k => w (.inl k)) ∈ M.rel r} ∩
        ⋂ k, {w | M.code σ' w (.inr (g k)) = M.code σ' w (.inl k)}, v = fun a => w (.inr a)} :=
      (h₁.inter h₂).image σ' Sum.inr
    convert h₃ using 1
    ext v
    constructor
    · rintro ⟨u, hu, h⟩
      refine ⟨fun b => Sum.rec (motive := fun b => M.S (σ' b)) u v b, ⟨hu, ?_⟩, rfl⟩
      exact mem_iInter.2 fun k => (congrFun h k).symm
    · rintro ⟨w, ⟨hw, hw'⟩, rfl⟩
      exact ⟨_, hw, funext fun k => (mem_iInter.1 hw' k).symm⟩
  · exact .of_prop σ (σ (g 0) = i)

/-- The terms of the language with one sort are variables. -/
theorem exists_eq_var {γ : Type} (t : M.language.Term γ) : ∃ z, t = .var z := by
  cases t with
  | var z => exact ⟨z, rfl⟩
  | func f => exact f.elim

/-- Only finitely many sorts occur in a formula of the language with one sort: the sorts of the
arguments of its relation symbols, and the sorts whose predicates occur in it. If a permutation of
the disjoint union fixes all elements of these sorts, then it does not change the truth of the
formula. -/
theorem exists_finite_perm {γ : Type} {n : ℕ} (φ : M.language.BoundedFormula γ n) :
    ∃ F : Set I, F.Finite ∧ ∀ π : Equiv.Perm M.Total, (∀ a : M.Total, a.1 ∈ F → π a = a) →
      ∀ (x : γ → M.Total) (y : Fin n → M.Total), φ.Realize (π ∘ x) (π ∘ y) ↔ φ.Realize x y := by
  have hsum {n : ℕ} (π : Equiv.Perm M.Total) (x : γ → M.Total) (y : Fin n → M.Total)
      (z : γ ⊕ Fin n) : Sum.elim (π ∘ x) (π ∘ y) z = π (Sum.elim x y z) := by
    rcases z with z | z <;> rfl
  induction φ with
  | falsum => exact ⟨∅, finite_empty, fun _ _ _ _ => Iff.rfl⟩
  | equal t₁ t₂ =>
    obtain ⟨z₁, rfl⟩ := exists_eq_var t₁
    obtain ⟨z₂, rfl⟩ := exists_eq_var t₂
    refine ⟨∅, finite_empty, fun π _ x y => ?_⟩
    change Sum.elim (π ∘ x) (π ∘ y) z₁ = Sum.elim (π ∘ x) (π ∘ y) z₂ ↔
      Sum.elim x y z₁ = Sum.elim x y z₂
    rw [hsum, hsum, π.injective.eq_iff]
  | rel r ts =>
    choose z hz using fun i => exists_eq_var (ts i)
    obtain rfl : ts = fun i => .var (z i) := funext hz
    suffices h : ∃ F : Set I, F.Finite ∧ ∀ π : Equiv.Perm M.Total,
        (∀ a : M.Total, a.1 ∈ F → π a = a) → ∀ w : Fin _ → M.Total,
          Structure.RelMap r (fun k => π (w k)) ↔ Structure.RelMap r w by
      obtain ⟨F, hF, h⟩ := h
      refine ⟨F, hF, fun π hπ x y => (iff_of_eq (congrArg (Structure.RelMap r)
        (funext fun k => ?_))).trans (h π hπ fun k => Sum.elim x y (z k))⟩
      exact hsum π x y (z k)
    rcases r with r | i
    · refine ⟨range (M.sort r), finite_range _, fun π hπ w => ?_⟩
      change (fun k => π (w k)) ∈ M.code (M.sort r) '' M.rel r ↔ w ∈ M.code (M.sort r) '' M.rel r
      have key {w : Fin (M.arity r) → M.Total} (hw : w ∈ M.code (M.sort r) '' M.rel r) (k) :
          π (w k) = w k := by
        obtain ⟨u, -, rfl⟩ := hw
        exact hπ _ ⟨k, rfl⟩
      refine ⟨fun hw => ?_, fun hw => ?_⟩
      · rwa [show (fun k => π (w k)) = w from funext fun k => π.injective (key hw k)] at hw
      · rwa [show (fun k => π (w k)) = w from funext (key hw)]
    · refine ⟨{i}, finite_singleton i, fun π hπ w => ?_⟩
      change (π (w 0)).1 = i ↔ (w 0).1 = i
      refine ⟨fun hw => ?_, fun hw => ?_⟩
      · rwa [π.injective (hπ _ hw)] at hw
      · rwa [hπ _ hw]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    obtain ⟨F₁, hF₁, h₁⟩ := ih₁
    obtain ⟨F₂, hF₂, h₂⟩ := ih₂
    exact ⟨F₁ ∪ F₂, hF₁.union hF₂, fun π hπ x y => imp_congr
      (h₁ π (fun a ha => hπ a (.inl ha)) x y) (h₂ π (fun a ha => hπ a (.inr ha)) x y)⟩
  | all φ ih =>
    obtain ⟨F, hF, h⟩ := ih
    refine ⟨F, hF, fun π hπ x y => ?_⟩
    simp only [BoundedFormula.realize_all]
    refine π.surjective.forall.trans (forall_congr' fun a => ?_)
    rw [← h π hπ x (Fin.snoc y a), Fin.comp_snoc]

/-- Let `φ` be a formula of the language with one sort, and choose sorts for its free variables.
Then the tuples of elements of these sorts that satisfy `φ` form a definable set in the structure
with several sorts. -/
theorem definable_realize {γ : Type} {n : ℕ} (φ : M.language.BoundedFormula γ n) {α : Type}
    [Finite α] (x : γ → α) (y : Fin n → α) (σ : α → I) :
    M.Definable σ {v | φ.Realize (fun c => M.code σ v (x c)) fun k => M.code σ v (y k)} := by
  induction φ generalizing α with
  | falsum => exact .of_prop σ False
  | equal t₁ t₂ =>
    obtain ⟨z₁, rfl⟩ := exists_eq_var t₁
    obtain ⟨z₂, rfl⟩ := exists_eq_var t₂
    convert definable_code_eq (M := M) σ (Sum.elim x y z₁) (Sum.elim x y z₂) using 1
    ext v
    rcases z₁ with z₁ | z₁ <;> rcases z₂ with z₂ | z₂ <;> rfl
  | rel r ts =>
    choose z hz using fun i => exists_eq_var (ts i)
    convert definable_relMap_code (M := M) σ r fun k => Sum.elim x y (z k) using 1
    ext v
    have h (b : γ ⊕ Fin _) : Sum.elim (fun c => M.code σ v (x c)) (fun k => M.code σ v (y k)) b =
        M.code σ v (Sum.elim x y b) := by rcases b with b | b <;> rfl
    refine BoundedFormula.realize_rel.trans
      (iff_of_eq (congrArg (Structure.RelMap r) (funext fun k => ?_)))
    rw [hz]
    exact h _
  | imp φ₁ φ₂ ih₁ ih₂ =>
    convert ((ih₁ x y σ).inter (ih₂ x y σ).compl).compl using 1
    ext v
    simpa [BoundedFormula.realize_imp] using imp_iff_not_or
  | @all n φ ih =>
    classical
    -- Let `F` consist of the sorts that occur in `φ`, the sorts of the entries and one more sort.
    obtain ⟨F₀, hF₀, hperm⟩ := exists_finite_perm φ
    obtain ⟨F, hF, hF'⟩ : ∃ F : Set I, F.Finite ∧ ∀ e : M.Total, e.1 ∉ F →
        e.1 ∉ F₀ ∪ range σ ∧ ∃ e' : M.Total, e'.1 ∈ F ∧ e'.1 ∉ F₀ ∪ range σ := by
      have hfin := hF₀.union (finite_range σ)
      by_cases h : ∃ e' : M.Total, e'.1 ∉ F₀ ∪ range σ
      · obtain ⟨e', he'⟩ := h
        exact ⟨insert e'.1 (F₀ ∪ range σ), hfin.insert _, fun e he =>
          ⟨fun h => he (.inr h), e', .inl rfl, he'⟩⟩
      · exact ⟨F₀ ∪ range σ, hfin, fun e he => (h ⟨e, he⟩).elim⟩
    have := hF.to_subtype
    -- The new variable has the index `none`, and `i` is its sort.
    let σ' (i : I) (o : Option α) : I := o.elim i σ
    have h (i : I) : M.Definable σ {v | ∃ w ∈ {w : ∀ o, M.S (σ' i o) | φ.Realize
        (fun c => M.code (σ' i) w (some (x c))) fun k => M.code (σ' i) w
          ((Fin.snoc (fun k => some (y k)) none : Fin (n + 1) → Option α) k)}ᶜ,
            v = fun a => w (some a)} :=
      ((ih (fun c => some (x c)) (Fin.snoc (fun k => some (y k)) none) (σ' i)).compl).image
        (σ' i) some
    convert Definable.iInter fun i : F => (h i).compl using 1
    ext v
    have key (i : I) (w : ∀ o, M.S (σ' i o)) : (fun k => M.code (σ' i) w
        ((Fin.snoc (fun k => some (y k)) none : Fin (n + 1) → Option α) k)) =
          Fin.snoc (fun k => M.code (σ' i) w (some (y k))) (M.code (σ' i) w none) :=
      Fin.comp_snoc (M.code (σ' i) w) (fun k => some (y k)) none
    simp only [mem_iInter, mem_compl_iff, Set.mem_ofPred_eq, BoundedFormula.realize_all, not_exists,
      not_and, key, not_imp_not]
    constructor
    · rintro hv i w rfl
      exact hv (M.code (σ' i) w none)
    · intro hv e
      have hv' (e : M.Total) (he : e.1 ∈ F) :
          φ.Realize (fun c => M.code σ v (x c)) (Fin.snoc (fun k => M.code σ v (y k)) e) :=
        hv ⟨e.1, he⟩ (fun o => Option.rec (motive := fun o => M.S (σ' e.1 o)) e.2 v o) rfl
      by_cases he : e.1 ∈ F
      · exact hv' e he
      -- We exchange `e` and an element `e'` whose sort lies in `F`.
      obtain ⟨he₀, e', he', he₀'⟩ := hF' e he
      have hfix (a : M.Total) (ha : a.1 ∈ F₀ ∪ range σ) : Equiv.swap e e' a = a :=
        Equiv.swap_apply_of_ne_of_ne (fun h => he₀ (h ▸ ha)) fun h => he₀' (h ▸ ha)
      have hcode (a : α) : Equiv.swap e e' (M.code σ v a) = M.code σ v a :=
        hfix _ (.inr ⟨a, rfl⟩)
      convert (hperm (Equiv.swap e e') (fun a ha => hfix a (.inl ha)) _ _).2 (hv' e' he') using 1
      · exact funext fun c => (hcode (x c)).symm
      · rw [Fin.comp_snoc, Equiv.swap_apply_right, show Equiv.swap e e' ∘
          (fun k => M.code σ v (y k)) = fun k => M.code σ v (y k) from funext fun k => hcode (y k)]

/-- **From one sort to several sorts.** Let `D` be a set of tuples of elements of the disjoint union
that is definable with parameters in the structure with one sort. Then the tuples of elements of
given sorts that belong to `D` form a definable set in the structure with several sorts. -/
theorem definable_of_definable (σ : α → I) {D : Set (α → M.Total)}
    (hD : (univ : Set M.Total).Definable M.language D) : M.Definable σ {v | M.code σ v ∈ D} := by
  obtain ⟨n, c, φ, hφ⟩ := exists_formula_of_definable (L := M.language) (J := Unit)
    (α := fun _ => α) (S := fun _ => D) fun _ => hD
  -- The parameters `c` are additional variables, whose values are fixed.
  let σ' : Fin n ⊕ α → I := Sum.elim (fun k => (c k).1) σ
  have h₁ := definable_realize (φ ()) id Fin.elim0 σ'
  have h₂ : M.Definable σ' (⋂ k : Fin n, {w | w (.inl k) = (c k).2}) := .iInter fun k =>
    (Definable.const (c k).1 (c k).2).preimage σ' fun _ : Fin 1 => Sum.inl k
  have h₃ : M.Definable σ {v | ∃ w ∈ {w : ∀ b, M.S (σ' b) | (φ ()).Realize (M.code σ' w)} ∩
      ⋂ k : Fin n, {w | w (.inl k) = (c k).2}, v = fun a => w (.inr a)} := by
    refine Definable.image σ' Sum.inr (Definable.inter ?_ h₂)
    convert h₁ using 1
    ext w
    exact iff_of_eq (congrArg (BoundedFormula.Realize (φ ()) (M.code σ' w)) (Subsingleton.elim _ _))
  convert h₃ using 1
  ext v
  have key (w : ∀ b, M.S (σ' b)) (hw : ∀ k, w (.inl k) = (c k).2) :
      M.code σ' w = Sum.elim c (M.code σ fun a => w (.inr a)) := by
    funext b
    rcases b with k | a
    · exact Sigma.ext rfl (heq_of_eq (hw k))
    · rfl
  constructor
  · intro hv
    let w : ∀ b, M.S (σ' b) := fun b =>
      Sum.rec (motive := fun b => M.S (σ' b)) (fun k => (c k).2) v b
    refine ⟨w, ⟨?_, mem_iInter.2 fun k => rfl⟩, rfl⟩
    change (φ ()).Realize (M.code σ' w)
    rw [key w fun k => rfl]
    exact (hφ () _).1 hv
  · rintro ⟨w, ⟨hw, hw'⟩, rfl⟩
    refine (hφ () _).2 ?_
    rw [← key w fun k => mem_iInter.1 hw' k]
    exact hw

end OneToSeveral

/-! ### From several sorts to one sort -/

section SeveralToOne

/-- The relations of the structure with one sort are definable. -/
theorem definable_relMap {n : ℕ} (r : M.language.Relations n) :
    (univ : Set M.Total).Definable M.language {x | Structure.RelMap r x} := by
  refine (empty_definable_iff.2 ⟨r.formula fun i => .var i, ?_⟩).mono (empty_subset _)
  ext x
  exact (Formula.realize_rel (M := M.Total) (R := r) (ts := fun i => .var i) (v := x)).symm

/-- It is a definable condition on an element of the disjoint union that it has a given sort. -/
theorem definableMap_sort (i : I) : M.language.DefinableMap M.Total fun x : M.Total => x.1 = i :=
  (definableMap_iff_definable.2 (definable_relMap (M := M) (.sort i))).comp
    (g := fun x _ => x) (by fun_prop)

/-- The codes of the tuples of elements of given sorts are the tuples whose entries have these
sorts. -/
theorem image_code_univ {α : Type} (σ : α → I) : M.code σ '' univ = {x | ∀ a, (x a).1 = σ a} := by
  ext x
  constructor
  · rintro ⟨v, -, rfl⟩ a
    rfl
  · intro hx
    refine ⟨fun a => hx a ▸ (x a).2, trivial, funext fun a => ?_⟩
    have h (i : I) (y : M.Total) (hy : y.1 = i) : (⟨i, hy ▸ y.2⟩ : M.Total) = y := by
      subst hy
      rfl
    exact h (σ a) (x a) (hx a)

/-- The set of the codes of all tuples of elements of given sorts is definable. -/
theorem definable_image_code_univ {α : Type} [Finite α] (σ : α → I) :
    (univ : Set M.Total).Definable M.language (M.code σ '' univ) := by
  rw [image_code_univ]
  exact definableMap_iff_definable.1 (.forall_finite fun a => (definableMap_sort (σ a)).comp
    (.apply a))

/-- **From several sorts to one sort.** If a set of tuples is definable in the structure with
several sorts, then the set of the codes of its elements is definable in the structure with one
sort. -/
theorem Definable.image_code {α : Type} {σ : α → I} {D : Set (∀ a, M.S (σ a))}
    (h : M.Definable σ D) : (Set.univ : Set M.Total).Definable M.language (M.code σ '' D) := by
  induction h with
  | univ σ => exact definable_image_code_univ σ
  | rel r => exact definable_relMap (.rel r)
  | eq i =>
    convert (definable_image_code_univ (M := M) fun _ : Fin 2 => i).inter
      (definableMap_iff_definable.1 (by fun_prop : M.language.DefinableMap M.Total
        fun x : Fin 2 → M.Total => x 0 = x 1)) using 1
    ext x
    constructor
    · rintro ⟨v, hv : v 0 = v 1, rfl⟩
      exact ⟨⟨v, trivial, rfl⟩, by simp [code, hv]⟩
    · rintro ⟨⟨v, -, rfl⟩, hv⟩
      exact ⟨v, by simpa [code] using hv, rfl⟩
  | const i c =>
    convert definableMap_iff_definable.1 (by fun_prop : M.language.DefinableMap M.Total
      fun x : Fin 1 → M.Total => x 0 = ⟨i, c⟩) using 1
    ext x
    constructor
    · rintro ⟨v, hv : v 0 = c, rfl⟩
      simp [code, hv]
    · intro hx
      refine ⟨fun _ => c, rfl, funext fun k => ?_⟩
      rw [Subsingleton.elim k 0]
      exact hx.symm
  | @compl α _ σ D _ ih =>
    have h : M.code σ '' Dᶜ = M.code σ '' Set.univ \ M.code σ '' D := by
      rw [← image_sdiff (code_injective σ), compl_eq_univ_sdiff]
    rw [h]
    exact (definable_image_code_univ σ).sdiff ih
  | inter _ _ ih₁ ih₂ =>
    rw [image_inter (code_injective _)]
    exact ih₁.inter ih₂
  | preimage σ f _ ih =>
    convert (definable_image_code_univ (M := M) σ).inter (ih.preimage_comp f) using 1
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨v, trivial, rfl⟩, ⟨_, hv, rfl⟩⟩
    · rintro ⟨⟨v, -, rfl⟩, ⟨u, hu, h⟩⟩
      refine ⟨v, ?_, rfl⟩
      obtain rfl : u = fun a => v (f a) := code_injective _ h
      exact hu
  | image σ f _ ih =>
    convert ih.image_comp f using 1
    ext x
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨_, ⟨u, hu, rfl⟩, rfl⟩

/-- **The coding does not change the definable sets.** A set of tuples of elements of given sorts is
definable in the structure with several sorts if and only if the set of the codes of these tuples is
definable in the structure with one sort. In both cases, definable means definable with parameters.
There may be infinitely many sorts. -/
theorem definable_iff {α : Type} [Finite α] {σ : α → I} {D : Set (∀ a, M.S (σ a))} :
    M.Definable σ D ↔ (univ : Set M.Total).Definable M.language (M.code σ '' D) := by
  refine ⟨Definable.image_code, fun h => ?_⟩
  simpa [(code_injective σ).mem_set_image] using definable_of_definable σ h

end SeveralToOne

/-! ### Parts of a structure -/

section Restrict

variable (M) in
/-- The part of a structure with several sorts that consists of the sorts in `F` and of the
relations between elements of these sorts. -/
def restrict (F : Set I) : ManySorted.{u, v, w} F where
  S i := M.S i
  Rel := {r : M.Rel // ∀ k, M.sort r k ∈ F}
  arity r := M.arity r
  sort r k := ⟨M.sort r k, r.2 k⟩
  rel r := M.rel r

/-- A set that is definable in a part of the structure is definable in the structure. -/
theorem Definable.of_restrict {F : Set I} {α : Type} {σ : α → F}
    {D : Set (∀ a, (M.restrict F).S (σ a))} (h : (M.restrict F).Definable σ D) :
    M.Definable (fun a => (σ a : I)) D := by
  induction h with
  | univ σ => exact .univ _
  | rel r => exact .rel r.1
  | eq i => exact .eq (M := M) i.1
  | const i c => exact .const (M := M) i.1 c
  | compl _ ih => exact ih.compl
  | inter _ _ ih₁ ih₂ => exact ih₁.inter ih₂
  | preimage σ f _ ih => exact ih.preimage (fun b => (σ b : I)) f
  | image σ f _ ih => exact ih.image (fun b => (σ b : I)) f

/-- Only finitely many sorts occur in the definition of a definable set: the set is definable in
every part of the structure that contains certain finitely many sorts and the sorts of the entries.
-/
theorem Definable.exists_restrict {α : Type} {σ : α → I} {D : Set (∀ a, M.S (σ a))}
    (h : M.Definable σ D) : ∃ F₀ : Set I, F₀.Finite ∧ ∀ F : Set I, F₀ ⊆ F → ∀ hσ : ∀ a, σ a ∈ F,
      (M.restrict F).Definable (fun a => (⟨σ a, hσ a⟩ : F)) D := by
  induction h with
  | univ σ => exact ⟨∅, finite_empty, fun F _ hσ => .univ _⟩
  | rel r => exact ⟨∅, finite_empty, fun F _ hσ => .rel (M := M.restrict F) ⟨r, hσ⟩⟩
  | eq i => exact ⟨∅, finite_empty, fun F _ hσ => .eq (M := M.restrict F) ⟨i, hσ 0⟩⟩
  | const i c => exact ⟨∅, finite_empty, fun F _ hσ => .const (M := M.restrict F) ⟨i, hσ 0⟩ c⟩
  | compl _ ih =>
    obtain ⟨F₀, hF₀, h⟩ := ih
    exact ⟨F₀, hF₀, fun F hF hσ => (h F hF hσ).compl⟩
  | inter _ _ ih₁ ih₂ =>
    obtain ⟨F₁, hF₁, h₁⟩ := ih₁
    obtain ⟨F₂, hF₂, h₂⟩ := ih₂
    exact ⟨F₁ ∪ F₂, hF₁.union hF₂, fun F hF hσ => (h₁ F (subset_union_left.trans hF) hσ).inter
      (h₂ F (subset_union_right.trans hF) hσ)⟩
  | preimage σ f _ ih =>
    obtain ⟨F₀, hF₀, h⟩ := ih
    exact ⟨F₀, hF₀, fun F hF hσ =>
      (h F hF fun a => hσ (f a)).preimage (fun b => (⟨σ b, hσ b⟩ : F)) f⟩
  | image σ f _ ih =>
    obtain ⟨F₀, hF₀, h⟩ := ih
    refine ⟨F₀ ∪ range σ, hF₀.union (finite_range σ), fun F hF hσ => ?_⟩
    have hσ' (b) : σ b ∈ F := hF (.inr ⟨b, rfl⟩)
    exact (h F (subset_union_left.trans hF) hσ').image (fun b => (⟨σ b, hσ' b⟩ : F)) f

/-- Suppose that two maps `σ` and `σ'` give the same sorts. If a set of tuples is definable for `σ`,
then the same set is definable for `σ'`. -/
theorem Definable.congr {α : Type} {σ σ' : α → I} (h : σ = σ') {D : Set (∀ a, M.S (σ a))}
    {D' : Set (∀ a, M.S (σ' a))} (hD : M.Definable σ D)
    (hDD' : ∀ v v', (∀ a, HEq (v a) (v' a)) → (v ∈ D ↔ v' ∈ D')) : M.Definable σ' D' := by
  subst h
  convert hD using 1
  exact Set.ext fun v => (hDD' v v fun _ => HEq.rfl).symm

end Restrict

end ManySorted

end P0095
