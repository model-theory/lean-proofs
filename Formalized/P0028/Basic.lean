module

public import Mathlib.Data.Set.Card
public import Mathlib.ModelTheory.Definability
public import Mathlib.ModelTheory.Order
public import Mathlib.ModelTheory.Satisfiability

/-!
# P0028: theories of arithmetic in a language with Skolem functions

Most of the proof does not use the operations `+` and `·`, but only a few properties of Peano
arithmetic. This file describes them.

Let `L` be a countable language with an order, and let `app` be a binary function symbol of `L`. We
think of an element `s` of a structure as the code of a finite sequence, and of `app s i` as the
entry of this sequence at the place `i`. A complete theory `T` is *arithmetic*
(`P0028.IsArithmetic`) if the following holds in all its models.

* The order is linear, it has no greatest element, and every element that is not the least one has
  an immediate predecessor.
* Every nonempty definable set has a least element, and this element is the value of a term. So `L`
  has a term for every Skolem function.
* Every definable function on a bounded interval is coded by an element. For the functions from
  `[0,e)` to `[0,b)` there is a bound for the codes, which is a term in `b` and `e`.

Every completion of Peano arithmetic gives such a theory, if we add symbols for all formulas and for
all Skolem functions (`Formalized.P0028.Arithmetic`).

An element is *standard* if there are only finitely many elements below it (`P0028.IsStandard`). The
standard elements correspond to the natural numbers. A structure *codes* a set `S` of natural
numbers if a set that is definable with parameters has the same standard elements as `S`
(`P0028.Codes`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace P0028

/-- An element is **standard** if there are only finitely many elements below it. -/
def IsStandard {M : Type} [Preorder M] (x : M) : Prop :=
  (Set.Iio x).Finite

/-- An automorphism maps nonstandard elements to nonstandard elements. -/
theorem IsStandard.of_map {L : Language.{0, 0}} [L.IsOrdered] {M : Type} [L.Structure M]
    [LinearOrder M] [L.OrderedStructure M] (h : M ≃[L] M) {x : M} (hx : IsStandard (h x)) :
    IsStandard x := by
  refine Set.Finite.of_finite_image (f := h) (hx.subset ?_) h.injective.injOn
  rintro _ ⟨y, hy, rfl⟩
  exact HomClass.strictMono h hy

/-- The structure `M` **codes** the set `S` of natural numbers if there is a set `D`, definable with
parameters, whose standard elements are the elements of `S`. Here a standard element is identified
with the number of the elements below it. -/
def Codes (L : Language.{0, 0}) (M : Type) [L.Structure M] [Preorder M] (S : Set ℕ) : Prop :=
  ∃ D : Set M, (Set.univ : Set M).Definable₁ L D ∧
    ∀ x : M, IsStandard x → (x ∈ D ↔ (Set.Iio x).ncard ∈ S)

/-- The set `S` of natural numbers is **definable** in `M` if there is a set `D`, definable without
parameters, whose standard elements are the elements of `S`. -/
def DefinesTrace (L : Language.{0, 0}) (M : Type) [L.Structure M] [Preorder M] (S : Set ℕ) :
    Prop :=
  ∃ D : Set M, (∅ : Set M).Definable₁ L D ∧
    ∀ x : M, IsStandard x → (x ∈ D ↔ (Set.Iio x).ncard ∈ S)

/-- The relation symbols of the language with one unary predicate. -/
inductive PredicateRel : ℕ → Type
  /-- The unary predicate. -/
  | mem : PredicateRel 1

/-- The language with one unary predicate and no other symbols. -/
def predicateLang : Language.{0, 0} where
  Functions _ := Empty
  Relations := PredicateRel

/-- The language `L` with a new unary predicate. -/
abbrev pairLang (L : Language.{0, 0}) : Language.{0, 0} :=
  L.sum predicateLang

/-- The structure for the language with one unary predicate that is given by a subset `B`. -/
@[instance_reducible]
def predicateStructure {A : Type} (B : Set A) : predicateLang.Structure A where
  funMap f _ := f.elim
  RelMap := fun r x => match r with
    | .mem => x 0 ∈ B

/-- The **pair** `(A,B)`: the structure `A` with a predicate for the subset `B`. -/
@[instance_reducible]
def pairStructure {L : Language.{0, 0}} {A : Type} [L.Structure A] (B : Set A) :
    (pairLang L).Structure A :=
  let _ := predicateStructure B
  L.sumStructure predicateLang A

variable {L : Language.{0, 0}}

/-- The value of the binary function symbol `app`. If `s` is the code of a sequence, then
`ap app s i` is the entry at the place `i`. -/
abbrev ap (app : L.Functions 2) {M : Type} [L.Structure M] (s i : M) : M :=
  Structure.funMap app ![s, i]

variable [L.IsOrdered]

instance : (pairLang L).IsOrdered := ⟨Sum.inl Language.IsOrdered.leSymb⟩

/-- The order of a pair is the order of the first structure. -/
theorem orderedStructure_pairStructure {A : Type} [L.Structure A] [LE A] [L.OrderedStructure A]
    (B : Set A) : @OrderedStructure (pairLang L) A _ _ (pairStructure B) :=
  let _ := pairStructure (L := L) B
  ⟨fun x => (Language.OrderedStructure.relMap_leSymb (L := L) x)⟩

omit [L.IsOrdered] in
/-- The new predicate of the pair `(A,B)` holds for the elements of `B`. -/
theorem relMap_mem_pairStructure {A : Type} [L.Structure A] (B : Set A) (x : Fin 1 → A) :
    @Structure.RelMap (pairLang L) A (pairStructure B) 1 (Sum.inr PredicateRel.mem) x ↔ x 0 ∈ B :=
  Iff.rfl

/-- A complete theory `T` is **arithmetic** if its models have the properties of models of Peano
arithmetic that we need: a discrete linear order without a greatest element, terms for the least
elements of definable sets, and codes for definable functions on bounded intervals. -/
structure IsArithmetic (T : L.Theory) (app : L.Functions 2) : Prop where
  /-- The theory is complete, and in particular satisfiable. -/
  isComplete : T.IsComplete
  /-- The order is linear. -/
  linearOrder : ∀ φ ∈ L.linearOrderTheory, T ⊨ᵇ φ
  /-- There is no greatest element. -/
  exists_gt (M : Type) [L.Structure M] [M ⊨ T] [LinearOrder M] [L.OrderedStructure M] (x : M) :
    ∃ y, x < y
  /-- An element that is not the least one has an immediate predecessor. -/
  exists_pred (M : Type) [L.Structure M] [M ⊨ T] [LinearOrder M] [L.OrderedStructure M] {x y : M}
    (h : y < x) : ∃ z < x, ∀ w < x, w ≤ z
  /-- The least element of a nonempty definable set is the value of a term. -/
  exists_least {α : Type} (φ : L.Formula (α ⊕ Unit)) : ∃ f : L.Term α, ∀ (M : Type) [L.Structure M]
    [M ⊨ T] [LinearOrder M] [L.OrderedStructure M] (v : α → M) (y : M),
    φ.Realize (Sum.elim v fun _ => y) →
      φ.Realize (Sum.elim v fun _ => f.realize v) ∧ f.realize v ≤ y
  /-- Definable functions on bounded intervals have codes. -/
  exists_code (M : Type) [L.Structure M] [M ⊨ T] [LinearOrder M] [L.OrderedStructure M] {α : Type}
    (φ : L.Formula (α ⊕ Fin 2)) (v : α → M) (b : M)
    (h : ∀ i < b, ∃ y, φ.Realize (Sum.elim v ![i, y])) :
    ∃ s : M, ∀ i < b, φ.Realize (Sum.elim v ![i, ap app s i])
  /-- The functions from `[0,e)` to `[0,b)` have codes below a bound that depends only on `b` and
  `e`. This bound is never the least element. -/
  exists_bound : ∃ β : L.Term (Fin 2), ∀ (M : Type) [L.Structure M] [M ⊨ T] [LinearOrder M]
    [L.OrderedStructure M] (b e : M), (∃ s, s < β.realize ![b, e]) ∧
      ∀ u, (∀ i < e, ap app u i < b) →
        ∃ s < β.realize ![b, e], ∀ i < e, ap app s i = ap app u i

namespace IsArithmetic

variable {T : L.Theory} {app : L.Functions 2} (hT : IsArithmetic T app)

/-- A term `β` such that the functions from `[0,e)` to `[0,b)` have codes below `β(b,e)`. -/
noncomputable def bound : L.Term (Fin 2) := hT.exists_bound.choose

/-- The functions from `[0,e)` to `[0,b)` have codes below `β(b,e)`. -/
theorem exists_lt_bound {M : Type} [L.Structure M] [M ⊨ T] [LinearOrder M] [L.OrderedStructure M]
    {b e u : M} (h : ∀ i < e, ap app u i < b) :
    ∃ s < hT.bound.realize ![b, e], ∀ i < e, ap app s i = ap app u i :=
  (hT.exists_bound.choose_spec M b e).2 u h

/-- The bound `β(b,e)` is not the least element. -/
theorem exists_lt_bound' {M : Type} [L.Structure M] [M ⊨ T] [LinearOrder M]
    [L.OrderedStructure M] (b e : M) : ∃ s, s < hT.bound.realize ![b, e] :=
  (hT.exists_bound.choose_spec M b e).1

end IsArithmetic

/-- The properties of a model `K` with many automorphisms and of its elementary submodel `K₀`. -/
structure IsHomogeneousPair (K : Type) [L.Structure K] [LinearOrder K] (K₀ : L.Substructure K) :
    Prop where
  /-- `K₀` is an initial segment of `K`. -/
  isLowerSet : IsLowerSet (K₀ : Set K)
  /-- `K₀` contains a nonstandard element. -/
  exists_nonstandard : ∃ x ∈ K₀, ¬ IsStandard x
  /-- `K₀` is a proper submodel. -/
  ne_top : K₀ ≠ ⊤
  /-- Every finite subset of `K` can be moved into `K₀` by an automorphism of `K` that fixes all
  elements up to a given element of `K₀`. -/
  exists_equiv : ∀ m ∈ K₀, ∀ C : Set K, C.Finite →
    ∃ h : K ≃[L] K, (∀ x ≤ m, h x = x) ∧ ∀ x ∈ C, h x ∈ K₀

/-- The properties of the countable pair `(A,B)` with which the construction of the model begins:
every bounded part of `B` is contained in a set of the form `{app s i : i < e}`, for every
nonstandard `e ∈ B`. -/
structure IsCoverPair (app : L.Functions 2) (A : Type) [L.Structure A] [LinearOrder A]
    (B : L.Substructure A) : Prop where
  /-- `B` is cofinal in `A`. -/
  exists_ge : ∀ a : A, ∃ b ∈ B, a ≤ b
  /-- `B` contains a nonstandard element. -/
  exists_nonstandard : ∃ x ∈ B, ¬ IsStandard x
  /-- The covering property. -/
  exists_cover : ∀ b ∈ B, ∀ e ∈ B, ¬ IsStandard e →
    ∃ s : A, ∀ k ∈ B, k < b → ∃ i < e, ap app s i = k
  /-- Below every nonstandard element of `A` there is a nonstandard element of `B`. -/
  exists_le : ∀ v : A, ¬ IsStandard v → ∃ e ∈ B, ¬ IsStandard e ∧ e ≤ v

end P0028
