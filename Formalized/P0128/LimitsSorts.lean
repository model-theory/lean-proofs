module

public import Formalized.P0128.LimitsGeneric
public import Mathlib.ModelTheory.Semantics
import Mathlib.Algebra.Group.MinimalAxioms

/-!
# P0128: alternating maps as structures with two sorts

Let `C : V^(r+1) → W` be an alternating map between vector spaces over a field `K`. If `W` is
infinite, then one cannot describe `C` by finitely many forms on `V`. Then `(V, W, C)` is regarded
as a structure with two sorts: the variables of a formula are divided into variables for elements of
`V` and variables for elements of `W`. The language has the symbols `0` and `+` and the
multiplication by each `c` in `K` for each of the two sorts, and a symbol for `C`.

In Mathlib a structure has only one sort. As usual, a structure with two sorts is coded in the
following way (`P0128.sortsStructure`).

* The elements of the structure are the elements of the disjoint union `V ⊕ W`, and there is a
  predicate for the elements of `V`. So a quantifier over a sort is a quantifier over all elements
  that satisfy the predicate, or its negation.
* A function symbol stands for a function that is defined for all elements. If an argument belongs
  to the wrong sort, then it is replaced by `0`. So the value is always in the right sort. These
  values contain no information about `C`, and they can be described in the language with two sorts.

This language is `P0128.sortsLang K r`. If `K` is finite, then it is finite.

The coding does not change what "finitely axiomatizable" and "pseudofinite" mean. (This remark is
not a part of the formal proof.) A sentence with two sorts becomes a sentence of this language if
the quantifiers are restricted by the predicate. Conversely, in a sentence of this language a
quantifier over all elements stands for one over `V` and one over `W`. When every variable has a
sort, then every term has a sort, a term in a place for the other sort can be replaced by `0`, and
an equation between terms of different sorts is false. So one obtains a sentence with two sorts.
Finally, finitely many sentences say that a structure comes in this way from a structure with two
sorts.

* `P0128.sortsAxiom K r`: one sentence that says that the structure consists of two vector spaces
  and an alternating map.
* `P0128.IsSortsModel.exists_equiv`: every structure in which this sentence is true is isomorphic to
  a structure `(V, W, C)`.

The multiplication by `1` for a sort is the identity on this sort, and it is `0` on the other sort.
With this function the axioms can be written as equations.
-/

@[expose] public noncomputable section

namespace P0128

open FirstOrder Language Structure Module

/-! ### The language -/

/-- The function symbols. For each of the two sorts there are the constant `0`, the sum, and the
multiplication by `c`, for every scalar `c`. The argument `b` is the sort: `true` stands for the
first sort `V`, and `false` for the second sort `W`. The symbol `map` stands for the alternating
map `C : V^(r+1) → W`. -/
inductive SortsFunc (K : Type) (r : ℕ) : ℕ → Type
  | zero (b : Bool) : SortsFunc K r 0
  | add (b : Bool) : SortsFunc K r 2
  | smul (b : Bool) (c : K) : SortsFunc K r 1
  | map : SortsFunc K r (r + 1)

/-- The only relation symbol is a predicate for the elements of the first sort. -/
inductive SortsRel : ℕ → Type
  | first : SortsRel 1

/-- The language of the structures `(V, W, C)` with two sorts `V` and `W` and an alternating map
`C : V^(r+1) → W`. -/
def sortsLang (K : Type) (r : ℕ) : Language.{0, 0} := ⟨SortsFunc K r, SortsRel⟩

variable {K : Type} {r : ℕ}

/-- If `K` is finite, then the language has only finitely many symbols. -/
instance [Finite K] : Finite (sortsLang K r).Symbols :=
  Finite.of_surjective (fun s : Bool ⊕ Bool ⊕ (Bool × K) ⊕ Bool => (match s with
    | .inl b => .inl ⟨0, .zero b⟩
    | .inr (.inl b) => .inl ⟨2, .add b⟩
    | .inr (.inr (.inl q)) => .inl ⟨1, .smul q.1 q.2⟩
    | .inr (.inr (.inr true)) => .inl ⟨r + 1, .map⟩
    | .inr (.inr (.inr false)) => .inr ⟨1, .first⟩ : (sortsLang K r).Symbols)) (by
      rintro (⟨_, b | b | ⟨b, c⟩ | _⟩ | ⟨_, ⟨⟩⟩)
      exacts [⟨.inl b, rfl⟩, ⟨.inr (.inl b), rfl⟩, ⟨.inr (.inr (.inl (b, c))), rfl⟩,
        ⟨.inr (.inr (.inr true)), rfl⟩, ⟨.inr (.inr (.inr false)), rfl⟩])

/-! ### The structure on the disjoint union -/

section Structure

variable {V W : Type}

/-- The elements of the first sort are not changed, and the elements of the second sort are replaced
by `0`. -/
def toFirst [Zero V] : V ⊕ W → V := Sum.elim id 0

/-- The elements of the second sort are not changed, and the elements of the first sort are replaced
by `0`. -/
def toSecond [Zero W] : V ⊕ W → W := Sum.elim 0 id

@[simp] theorem toFirst_inl [Zero V] (v : V) : toFirst (.inl v : V ⊕ W) = v := rfl
@[simp] theorem toFirst_inr [Zero V] (w : W) : toFirst (.inr w : V ⊕ W) = 0 := rfl
@[simp] theorem toSecond_inl [Zero W] (v : V) : toSecond (.inl v : V ⊕ W) = 0 := rfl
@[simp] theorem toSecond_inr [Zero W] (w : W) : toSecond (.inr w : V ⊕ W) = w := rfl

theorem inl_toFirst [Zero V] {x : V ⊕ W} (hx : x.isLeft) : .inl (toFirst x) = x := by
  rcases x with x | x
  · rfl
  · simp at hx

theorem inr_toSecond [Zero W] {x : V ⊕ W} (hx : ¬ x.isLeft) : .inr (toSecond x) = x := by
  rcases x with x | x
  · simp at hx
  · rfl

/-- **The structure with two sorts** `(V, W, C)`, for an alternating map `C : V^(r+1) → W`. Its
elements are those of the disjoint union of `V` and `W`, and there is a predicate for `V`. The
functions have to be defined for all elements: arguments of the wrong sort are replaced by `0`. -/
@[instance_reducible]
def sortsStructure [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (C : V [⋀^Fin (r + 1)]→ₗ[K] W) : (sortsLang K r).Structure (V ⊕ W) where
  funMap := fun f => match f with
    | .zero true => fun _ => .inl 0
    | .zero false => fun _ => .inr 0
    | .add true => fun x => .inl (toFirst (x 0) + toFirst (x 1))
    | .add false => fun x => .inr (toSecond (x 0) + toSecond (x 1))
    | .smul true c => fun x => .inl (c • toFirst (x 0))
    | .smul false c => fun x => .inr (c • toSecond (x 0))
    | .map => fun x => .inr (C fun i => toFirst (x i))
  RelMap := fun R => match R with
    | .first => fun x => (x 0).isLeft

end Structure

/-! ### The operations in an arbitrary structure -/

section Operations

variable {M : Type} (K r) [(sortsLang K r).Structure M]

/-- The constant `0` of the sort `b`. -/
def opZero (b : Bool) : M := funMap (L := sortsLang K r) (SortsFunc.zero b) ![]

/-- The sum in the sort `b`. -/
def opAdd (b : Bool) (x y : M) : M := funMap (L := sortsLang K r) (SortsFunc.add b) ![x, y]

/-- The multiplication by `c` in the sort `b`. -/
def opSmul (b : Bool) (c : K) (x : M) : M := funMap (L := sortsLang K r) (SortsFunc.smul b c) ![x]

/-- The alternating map. -/
def opMap (x : Fin (r + 1) → M) : M := funMap (L := sortsLang K r) SortsFunc.map x

/-- The element `x` belongs to the sort `b`. -/
def InSort (b : Bool) (x : M) : Prop := RelMap (L := sortsLang K r) SortsRel.first ![x] ↔ b = true

/-- What the axioms for the two spaces and for the alternating map say. The function `1 • ·` for the
sort `b` is the identity on this sort, and it maps the elements of the other sort to `0`. -/
structure IsSortsModel [Field K] (M : Type) [(sortsLang K r).Structure M] : Prop where
  zero_mem : ∀ b, InSort K r b (opZero K r b : M)
  add_mem : ∀ b (x y : M), InSort K r b (opAdd K r b x y)
  smul_mem : ∀ b c (x : M), InSort K r b (opSmul K r b c x)
  add_assoc : ∀ b (x y z : M),
    opAdd K r b (opAdd K r b x y) z = opAdd K r b x (opAdd K r b y z)
  add_comm : ∀ b (x y : M), opAdd K r b x y = opAdd K r b y x
  add_zero : ∀ b (x : M), InSort K r b x → opAdd K r b x (opZero K r b) = x
  zero_smul : ∀ b (x : M), opSmul K r b 0 x = opZero K r b
  one_smul : ∀ b (x : M), InSort K r b x → opSmul K r b 1 x = x
  one_smul_of_not : ∀ b (x : M), ¬ InSort K r b x → opSmul K r b 1 x = opZero K r b
  add_smul : ∀ b c d (x : M),
    opSmul K r b (c + d) x = opAdd K r b (opSmul K r b c x) (opSmul K r b d x)
  mul_smul : ∀ b c d (x : M), opSmul K r b (c * d) x = opSmul K r b c (opSmul K r b d x)
  smul_add : ∀ b c (x y : M),
    opSmul K r b c (opAdd K r b x y) = opAdd K r b (opSmul K r b c x) (opSmul K r b c y)
  map_mem : ∀ x : Fin (r + 1) → M, InSort K r false (opMap K r x)
  map_one_smul : ∀ x : Fin (r + 1) → M, opMap K r (fun l => opSmul K r true 1 (x l)) = opMap K r x
  map_add : ∀ (x : Fin (r + 1) → M) j y z, opMap K r (Function.update x j (opAdd K r true y z)) =
    opAdd K r false (opMap K r (Function.update x j y)) (opMap K r (Function.update x j z))
  map_smul : ∀ (x : Fin (r + 1) → M) j c y, opMap K r (Function.update x j (opSmul K r true c y)) =
    opSmul K r false c (opMap K r (Function.update x j y))
  map_eq_zero : ∀ (x : Fin (r + 1) → M) p q, p ≠ q → x p = x q → opMap K r x = opZero K r false

end Operations

/-! ### The axioms -/

section Axioms

variable {α : Type}

/-- The term `0` for the sort `b`. -/
def termZero (b : Bool) : (sortsLang K r).Term α :=
  .func (L := sortsLang K r) (SortsFunc.zero b) ![]

/-- The term `s + t` for the sort `b`. -/
def termAdd (b : Bool) (s t : (sortsLang K r).Term α) : (sortsLang K r).Term α :=
  .func (L := sortsLang K r) (SortsFunc.add b) ![s, t]

/-- The term `c • t` for the sort `b`. -/
def termSmul (b : Bool) (c : K) (t : (sortsLang K r).Term α) : (sortsLang K r).Term α :=
  .func (L := sortsLang K r) (SortsFunc.smul b c) ![t]

/-- The term `C(t₁, …, t_{r+1})`. -/
def termMap (t : Fin (r + 1) → (sortsLang K r).Term α) : (sortsLang K r).Term α :=
  .func (L := sortsLang K r) SortsFunc.map t

/-- The formula "`t` belongs to the sort `b`". -/
def sortEq (b : Bool) (t : (sortsLang K r).Term α) : (sortsLang K r).Formula α :=
  bif b then Relations.formula₁ (L := sortsLang K r) SortsRel.first t
  else ∼(Relations.formula₁ (L := sortsLang K r) SortsRel.first t)

variable {M : Type} [(sortsLang K r).Structure M] (v : α → M)

theorem realize_termZero (b : Bool) :
    (termZero (K := K) (r := r) (α := α) b).realize v = opZero K r b :=
  congrArg (funMap (L := sortsLang K r) (SortsFunc.zero b)) (Subsingleton.elim _ _)

theorem realize_termAdd (b : Bool) (s t : (sortsLang K r).Term α) :
    (termAdd b s t).realize v = opAdd K r b (s.realize v) (t.realize v) :=
  congrArg (funMap (L := sortsLang K r) (SortsFunc.add b))
    (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))

theorem realize_termSmul (b : Bool) (c : K) (t : (sortsLang K r).Term α) :
    (termSmul b c t).realize v = opSmul K r b c (t.realize v) :=
  congrArg (funMap (L := sortsLang K r) (SortsFunc.smul b c)) (funext (Fin.forall_fin_one.2 rfl))

theorem realize_termMap (t : Fin (r + 1) → (sortsLang K r).Term α) :
    (termMap t).realize v = opMap K r fun l => (t l).realize v :=
  rfl

theorem realize_sortEq (b : Bool) (t : (sortsLang K r).Term α) :
    (sortEq b t).Realize v ↔ InSort K r b (t.realize v) := by
  have : (Relations.formula₁ (L := sortsLang K r) SortsRel.first t).Realize v ↔
      RelMap (L := sortsLang K r) SortsRel.first ![t.realize v] := Formula.realize_rel₁
  cases b <;> simp [sortEq, InSort, this]

theorem realize_termUpdate (x : Fin (r + 1) → (sortsLang K r).Term α) (j : Fin (r + 1))
    (t : (sortsLang K r).Term α) :
    (fun l => (Function.update x j t l).realize v) =
      Function.update (fun l => (x l).realize v) j (t.realize v) :=
  funext fun l => Function.apply_update (fun _ s => Term.realize v s) x j t l

theorem realize_termCons (t : (sortsLang K r).Term α) (x : Fin r → (sortsLang K r).Term α) :
    (fun l => (Fin.cons (α := fun _ => (sortsLang K r).Term α) t x l).realize v) =
      Fin.cons (t.realize v) fun l => (x l).realize v :=
  funext (Fin.cases rfl fun _ => rfl)

variable (K r) [Field K] [Finite K]

/-- The axioms for the two spaces and for the alternating map. There is one block of quantifiers
over `x₁, …, x_{r+1}, y₀, y₁, y₂`. -/
def sortsAxiom : (sortsLang K r).Sentence :=
  let x (l : Fin (r + 1)) : (sortsLang K r).Term (Empty ⊕ (Fin (r + 1) ⊕ Fin 3)) :=
    .var (.inr (.inl l))
  let y (i : Fin 3) : (sortsLang K r).Term (Empty ⊕ (Fin (r + 1) ⊕ Fin 3)) := .var (.inr (.inr i))
  Formula.iAlls (Fin (r + 1) ⊕ Fin 3) (
    (Formula.iInf fun b : Bool =>
      sortEq b (termZero b) ⊓ sortEq b (termAdd b (y 0) (y 1)) ⊓
      (Formula.iInf fun c : K => sortEq b (termSmul b c (y 0))) ⊓
      (termAdd b (termAdd b (y 0) (y 1)) (y 2)).equal
        (termAdd b (y 0) (termAdd b (y 1) (y 2))) ⊓
      (termAdd b (y 0) (y 1)).equal (termAdd b (y 1) (y 0)) ⊓
      (sortEq b (y 0)).imp ((termAdd b (y 0) (termZero b)).equal (y 0)) ⊓
      (termSmul b 0 (y 0)).equal (termZero b) ⊓
      (sortEq b (y 0)).imp ((termSmul b 1 (y 0)).equal (y 0)) ⊓
      (∼(sortEq b (y 0))).imp ((termSmul b 1 (y 0)).equal (termZero b)) ⊓
      (Formula.iInf fun c : K × K => (termSmul b (c.1 + c.2) (y 0)).equal
        (termAdd b (termSmul b c.1 (y 0)) (termSmul b c.2 (y 0)))) ⊓
      (Formula.iInf fun c : K × K => (termSmul b (c.1 * c.2) (y 0)).equal
        (termSmul b c.1 (termSmul b c.2 (y 0)))) ⊓
      (Formula.iInf fun c : K => (termSmul b c (termAdd b (y 0) (y 1))).equal
        (termAdd b (termSmul b c (y 0)) (termSmul b c (y 1))))) ⊓
    sortEq false (termMap x) ⊓
    (termMap fun l => termSmul true 1 (x l)).equal (termMap x) ⊓
    (Formula.iInf fun j : Fin (r + 1) =>
      (termMap (Function.update x j (termAdd true (y 0) (y 1)))).equal
        (termAdd false (termMap (Function.update x j (y 0)))
          (termMap (Function.update x j (y 1))))) ⊓
    (Formula.iInf fun q : Fin (r + 1) × K =>
      (termMap (Function.update x q.1 (termSmul true q.2 (y 0)))).equal
        (termSmul false q.2 (termMap (Function.update x q.1 (y 0))))) ⊓
    (Formula.iInf fun q : {q : Fin (r + 1) × Fin (r + 1) // q.1 ≠ q.2} =>
      ((x q.1.1).equal (x q.1.2)).imp ((termMap x).equal (termZero false))))

/-- What the axioms say. -/
theorem realize_sortsAxiom : M ⊨ sortsAxiom K r ↔ IsSortsModel (K := K) (r := r) M := by
  refine Formula.realize_iAlls.trans ?_
  simp only [Formula.realize_inf, Formula.realize_iInf, Formula.realize_not, Formula.realize_imp,
    Formula.realize_equal, realize_sortEq, realize_termZero, realize_termAdd, realize_termSmul,
    realize_termMap, realize_termUpdate, Term.realize_var, Sum.elim_inr, Subtype.forall,
    Prod.forall, and_assoc]
  constructor
  · intro H
    have H' (x : Fin (r + 1) → M) (y : Fin 3 → M) := H (Sum.elim x y)
    simp only [Sum.elim_inl, Sum.elim_inr] at H'
    let o : M := opZero K r true
    have A (b : Bool) (x y z : M) := (H' (fun _ => o) ![x, y, z]).1 b
    have B (x : Fin (r + 1) → M) (y z : M) := (H' x ![y, z, o]).2
    exact
      { zero_mem := fun b => (A b o o o).1
        add_mem := fun b x y => (A b x y o).2.1
        smul_mem := fun b c x => (A b x o o).2.2.1 c
        add_assoc := fun b x y z => (A b x y z).2.2.2.1
        add_comm := fun b x y => (A b x y o).2.2.2.2.1
        add_zero := fun b x => (A b x o o).2.2.2.2.2.1
        zero_smul := fun b x => (A b x o o).2.2.2.2.2.2.1
        one_smul := fun b x => (A b x o o).2.2.2.2.2.2.2.1
        one_smul_of_not := fun b x => (A b x o o).2.2.2.2.2.2.2.2.1
        add_smul := fun b c d x => (A b x o o).2.2.2.2.2.2.2.2.2.1 c d
        mul_smul := fun b c d x => (A b x o o).2.2.2.2.2.2.2.2.2.2.1 c d
        smul_add := fun b c x y => (A b x y o).2.2.2.2.2.2.2.2.2.2.2 c
        map_mem := fun x => (B x o o).1
        map_one_smul := fun x => (B x o o).2.1
        map_add := fun x j y z => (B x y z).2.2.1 j
        map_smul := fun x j c y => (B x y o).2.2.2.1 j c
        map_eq_zero := fun x p q hpq => (B x o o).2.2.2.2 p q hpq }
  · intro h v
    refine ⟨fun b => ⟨h.zero_mem b, h.add_mem b _ _, fun c => h.smul_mem b c _, h.add_assoc b _ _ _,
      h.add_comm b _ _, h.add_zero b _, h.zero_smul b _, h.one_smul b _, h.one_smul_of_not b _,
      fun c d => h.add_smul b c d _, fun c d => h.mul_smul b c d _, fun c => h.smul_add b c _ _⟩,
      h.map_mem _, h.map_one_smul _, fun j => h.map_add _ j _ _, fun j c => h.map_smul _ j c _,
      h.map_eq_zero fun l => v (.inl l)⟩

end Axioms

/-! ### The models of the axioms are the structures `(V, W, C)` -/

section Decoding

variable [Field K]

/-- The structures with two sorts satisfy the axioms. -/
theorem isSortsModel_sum {V W : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (C : V [⋀^Fin (r + 1)]→ₗ[K] W) :
    letI := sortsStructure C
    IsSortsModel (K := K) (r := r) (V ⊕ W) := by
  let _ := sortsStructure C
  have hz₁ : opZero K r true = (.inl 0 : V ⊕ W) := rfl
  have hz₂ : opZero K r false = (.inr 0 : V ⊕ W) := rfl
  have ha₁ (x y : V ⊕ W) : opAdd K r true x y = .inl (toFirst x + toFirst y) := rfl
  have ha₂ (x y : V ⊕ W) : opAdd K r false x y = .inr (toSecond x + toSecond y) := rfl
  have hs₁ c (x : V ⊕ W) : opSmul K r true c x = .inl (c • toFirst x) := rfl
  have hs₂ c (x : V ⊕ W) : opSmul K r false c x = .inr (c • toSecond x) := rfl
  have hm (x : Fin (r + 1) → V ⊕ W) : opMap K r x = .inr (C fun i => toFirst (x i)) := rfl
  have hi b (x : V ⊕ W) : InSort K r b x ↔ (x.isLeft ↔ b = true) := Iff.rfl
  have hu (x : Fin (r + 1) → V ⊕ W) (j : Fin (r + 1)) (t : V ⊕ W) :
      (fun i => toFirst (Function.update x j t i)) =
        Function.update (fun i => toFirst (x i)) j (toFirst t) :=
    funext fun i => Function.apply_update (fun _ => toFirst) x j t i
  exact
    { zero_mem := by rintro (_ | _) <;> simp [hz₁, hz₂, hi]
      add_mem := by rintro (_ | _) <;> simp [ha₁, ha₂, hi]
      smul_mem := by rintro (_ | _) <;> simp [hs₁, hs₂, hi]
      add_assoc := by rintro (_ | _) <;> simp [ha₁, ha₂, add_assoc]
      add_comm := by rintro (_ | _) <;> simp [ha₁, ha₂, add_comm]
      add_zero := by rintro (_ | _) (_ | _) <;> simp [ha₁, ha₂, hz₁, hz₂, hi]
      zero_smul := by rintro (_ | _) <;> simp [hs₁, hs₂, hz₁, hz₂]
      one_smul := by rintro (_ | _) (_ | _) <;> simp [hs₁, hs₂, hi]
      one_smul_of_not := by rintro (_ | _) (_ | _) <;> simp [hs₁, hs₂, hz₁, hz₂, hi]
      add_smul := by rintro (_ | _) <;> simp [hs₁, hs₂, ha₁, ha₂, add_smul]
      mul_smul := by rintro (_ | _) <;> simp [hs₁, hs₂, mul_smul]
      smul_add := by rintro (_ | _) <;> simp [hs₁, hs₂, ha₁, ha₂]
      map_mem := by simp [hm, hi]
      map_one_smul := by simp [hm, hs₁]
      map_add := by simp [hm, ha₁, ha₂, hu]
      map_smul := by simp [hm, hs₁, hs₂, hu]
      map_eq_zero := fun x p q hpq hx => by
        rw [hm, hz₂, C.map_eq_zero_of_eq _ (congrArg toFirst hx) hpq] }

/-- A subset with operations that satisfy the rules for a vector space is a vector space. -/
private theorem exists_module_subtype {M : Type} (P : M → Prop) (o : M) (a : M → M → M)
    (s : K → M → M) (h₀ : P o) (h₁ : ∀ x y, P (a x y)) (h₂ : ∀ c x, P (s c x))
    (h₃ : ∀ x y z, a (a x y) z = a x (a y z)) (h₄ : ∀ x y, a x y = a y x)
    (h₅ : ∀ x, P x → a x o = x) (h₆ : ∀ x, s 0 x = o) (h₇ : ∀ x, P x → s 1 x = x)
    (h₈ : ∀ c d x, s (c + d) x = a (s c x) (s d x)) (h₉ : ∀ c d x, s (c * d) x = s c (s d x))
    (h₁₀ : ∀ c x y, s c (a x y) = a (s c x) (s c y)) :
    ∃ (_ : AddCommGroup {x // P x}) (_ : Module K {x // P x}), (0 : {x // P x}).1 = o ∧
      (∀ x y : {x // P x}, (x + y).1 = a x y) ∧ ∀ c (x : {x // P x}), (c • x).1 = s c x := by
  let _ : Zero {x // P x} := ⟨⟨o, h₀⟩⟩
  let _ : Add {x // P x} := ⟨fun x y => ⟨a x y, h₁ _ _⟩⟩
  let _ : SMul K {x // P x} := ⟨fun c x => ⟨s c x, h₂ _ _⟩⟩
  let _ : Neg {x // P x} := ⟨fun x => (-1 : K) • x⟩
  let _ : AddCommGroup {x // P x} :=
    { AddGroup.ofLeftAxioms (G := {x // P x}) (fun x y z => Subtype.ext (h₃ _ _ _))
        (fun x => Subtype.ext ((h₄ _ _).trans (h₅ _ x.2))) (fun x => Subtype.ext (by
          have := h₈ (-1) 1 x.1
          rw [neg_add_cancel, h₆, h₇ _ x.2] at this
          exact this.symm)) with
      add_comm := fun x y => Subtype.ext (h₄ _ _) }
  let _ : Module K {x // P x} :=
    { one_smul := fun x => Subtype.ext (h₇ _ x.2)
      mul_smul := fun c d x => Subtype.ext (h₉ _ _ _)
      smul_add := fun c x y => Subtype.ext (h₁₀ _ _ _)
      smul_zero := fun c => Subtype.ext (by
        have := h₉ c 0 o
        rwa [mul_zero, h₆, eq_comm] at this)
      add_smul := fun c d x => Subtype.ext (h₈ _ _ _)
      zero_smul := fun x => Subtype.ext (h₆ _) }
  exact ⟨inferInstance, inferInstance, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- **Every model of the axioms is isomorphic to a structure** `(V, W, C)`. -/
theorem IsSortsModel.exists_equiv {M : Type} [(sortsLang K r).Structure M]
    (h : IsSortsModel (K := K) (r := r) M) :
    ∃ (V W : Type) (_ : AddCommGroup V) (_ : Module K V) (_ : AddCommGroup W) (_ : Module K W)
      (C : V [⋀^Fin (r + 1)]→ₗ[K] W),
      letI := sortsStructure C
      Nonempty ((V ⊕ W) ≃[sortsLang K r] M) := by
  -- the two sorts are vector spaces
  obtain ⟨_, _, z₁, a₁, s₁⟩ := exists_module_subtype (K := K) (InSort K r true)
    (opZero K r true : M) (opAdd K r true) (opSmul K r true) (h.zero_mem _) (h.add_mem _)
    (h.smul_mem _) (h.add_assoc _) (h.add_comm _) (h.add_zero _) (h.zero_smul _) (h.one_smul _)
    (h.add_smul _) (h.mul_smul _) (h.smul_add _)
  obtain ⟨_, _, z₂, a₂, s₂⟩ := exists_module_subtype (K := K) (InSort K r false)
    (opZero K r false : M) (opAdd K r false) (opSmul K r false) (h.zero_mem _) (h.add_mem _)
    (h.smul_mem _) (h.add_assoc _) (h.add_comm _) (h.add_zero _) (h.zero_smul _) (h.one_smul _)
    (h.add_smul _) (h.mul_smul _) (h.smul_add _)
  have hu (x : Fin (r + 1) → {x : M // InSort K r true x}) (j : Fin (r + 1))
      (t : {x : M // InSort K r true x}) : (fun i => (Function.update x j t i).1) =
        Function.update (fun i => (x i).1) j t.1 :=
    funext fun i => Function.apply_update (fun _ => Subtype.val) x j t i
  -- the alternating map
  let C : {x : M // InSort K r true x} [⋀^Fin (r + 1)]→ₗ[K] {x : M // InSort K r false x} :=
    { toFun := fun x => ⟨opMap K r fun i => (x i).1, h.map_mem _⟩
      map_update_add' := by
        intro inst x j y z
        obtain rfl : inst = instDecidableEqFin _ := Subsingleton.elim _ _
        refine Subtype.ext ?_
        simp only [hu, a₁, a₂, h.map_add]
      map_update_smul' := by
        intro inst x j c y
        obtain rfl : inst = instDecidableEqFin _ := Subsingleton.elim _ _
        refine Subtype.ext ?_
        simp only [hu, s₁, s₂, h.map_smul, RingHom.id_apply]
      map_eq_zero_of_eq' := fun x p q hx hpq => Subtype.ext
        ((h.map_eq_zero _ p q hpq (congrArg Subtype.val hx)).trans z₂.symm) }
  -- the elements of the two sorts together are all elements
  let ε : {x : M // InSort K r true x} ⊕ {x : M // InSort K r false x} → M :=
    Sum.elim Subtype.val Subtype.val
  have hne (x : M) : InSort K r false x ↔ ¬ InSort K r true x := by simp [InSort]
  have hε : Function.Bijective ε := by
    constructor
    · rintro (x | x) (y | y) hxy
      · exact congrArg _ (Subtype.ext hxy)
      · exact ((hne _).1 y.2 ((show x.1 = y.1 from hxy) ▸ x.2)).elim
      · exact ((hne _).1 x.2 ((show x.1 = y.1 from hxy) ▸ y.2)).elim
      · exact congrArg _ (Subtype.ext hxy)
    · intro x
      by_cases hx : InSort K r true x
      · exact ⟨.inl ⟨x, hx⟩, rfl⟩
      · exact ⟨.inr ⟨x, (hne x).2 hx⟩, rfl⟩
  have h₁ (x) : (toFirst x : {x : M // InSort K r true x}).1 = opSmul K r true 1 (ε x) := by
    rcases x with x | x
    · exact (h.one_smul _ _ x.2).symm
    · exact z₁.trans (h.one_smul_of_not _ _ ((hne _).1 x.2)).symm
  have h₂ (x) : (toSecond x : {x : M // InSort K r false x}).1 = opSmul K r false 1 (ε x) := by
    rcases x with x | x
    · exact z₂.trans (h.one_smul_of_not _ _ fun hx => (hne _).1 hx x.2).symm
    · exact (h.one_smul _ _ x.2).symm
  have h₃ b (x y : M) : opAdd K r b (opSmul K r b 1 x) (opSmul K r b 1 y) = opAdd K r b x y := by
    rw [← h.smul_add, h.one_smul _ _ (h.add_mem _ _ _)]
  have h₄ b c (x : M) : opSmul K r b c (opSmul K r b 1 x) = opSmul K r b c x := by
    rw [← h.mul_smul, mul_one]
  let _ := sortsStructure C
  refine ⟨_, _, _, _, _, _, C, ⟨{ Equiv.ofBijective ε hε with
    map_fun' := fun {n} f x => ?_
    map_rel' := fun {n} R x => ?_ }⟩⟩
  · change SortsFunc K r n at f
    cases f with
    | zero b =>
      cases b
      · exact z₂.trans (congrArg (funMap (L := sortsLang K r) (SortsFunc.zero false))
          (Subsingleton.elim _ _))
      · exact z₁.trans (congrArg (funMap (L := sortsLang K r) (SortsFunc.zero true))
          (Subsingleton.elim _ _))
    | add b =>
      have hx : (fun i => ε (x i)) = ![ε (x 0), ε (x 1)] :=
        funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
      cases b
      · refine (a₂ _ _).trans ?_
        rw [h₂, h₂, h₃]
        exact congrArg (funMap (L := sortsLang K r) (SortsFunc.add false)) hx.symm
      · refine (a₁ _ _).trans ?_
        rw [h₁, h₁, h₃]
        exact congrArg (funMap (L := sortsLang K r) (SortsFunc.add true)) hx.symm
    | smul b c =>
      have hx : (fun i => ε (x i)) = ![ε (x 0)] := funext (Fin.forall_fin_one.2 rfl)
      cases b
      · refine (s₂ _ _).trans ?_
        rw [h₂, h₄]
        exact congrArg (funMap (L := sortsLang K r) (SortsFunc.smul false c)) hx.symm
      · refine (s₁ _ _).trans ?_
        rw [h₁, h₄]
        exact congrArg (funMap (L := sortsLang K r) (SortsFunc.smul true c)) hx.symm
    | map =>
      refine Eq.trans ?_ (h.map_one_smul fun i => ε (x i))
      exact congrArg (opMap K r) (funext fun i => h₁ (x i))
  · change SortsRel n at R
    cases R with
    | first =>
      have hx : (fun i => ε (x i)) = ![ε (x 0)] := funext (Fin.forall_fin_one.2 rfl)
      have h₅ : RelMap (L := sortsLang K r) SortsRel.first (fun i => ε (x i)) ↔
          InSort K r true (ε (x 0)) := by
        rw [hx]
        exact (iff_true_right rfl).symm
      refine h₅.trans ?_
      change _ ↔ (x 0).isLeft
      rcases x 0 with y | y
      · exact iff_of_true y.2 rfl
      · exact iff_of_false ((hne _).1 y.2) (by simp)

end Decoding

end P0128
