module

public import Mathlib.ModelTheory.Types

/-!
# A simple theory without stable Kim-forking over models

Kim-forking is the notion of forking that is adapted to NSOP₁ theories (I. Kaplan and N. Ramsey, *On
Kim-independence*, J. Eur. Math. Soc. 22 (2020), arXiv:1702.03894v2). In simple theories,
Kim-forking and forking over models are the same. The stable forking conjecture of B. Hart, B. Kim
and A. Pillay says that in a simple theory all forking comes from stable formulas. A. Miguel-Gómez,
*On stable Kim-forking and rosy theories*, J. Symb. Log. (2025), arXiv:2503.23936v1, Conjecture 3.2,
states the analogue for Kim-forking: "Every NSOP₁ theory has the stable Kim-forking property over
models." So the question is:

*Does every NSOP₁ theory have stable Kim-forking over models?*

That is: if a type over a set `B ⊇ M` Kim-forks over the model `M`, does it contain a formula
`φ(x; b)` that Kim-forks over `M` and for which `φ(x; y)`, a formula with parameters from `M`, is
stable? The property was introduced by Y. Bossut, who proved that every theory that has it is NSOP₁
(arXiv:2510.27347v1, Definition 3.2 and Proposition 3.6). S. Mutchnik called the question open in
2023 (arXiv:2305.09811v2, Remark 2.3), and it is a part of Question 7.3 of J. Baldwin, J. Freitag
and S. Mutchnik, arXiv:2405.08211v3. Three of the most studied NSOP₁ theories have the property
(Miguel-Gómez, Section 3). If all NSOP₁ theories had it, then every rosy NSOP₁ theory would be
simple (Miguel-Gómez, Corollary 4.7).

The answer is no, even for simple theories. J. Freitag and S. Mutchnik, *A counterexample to the
stable forking conjecture*, arXiv:2609.00436v2, found a simple theory without stable forking
(Theorem 1.3), and one can derive from their results that this theory is a counterexample here, too.
The theory in the proof here is another one. It is simple, but unlike theirs it is not supersimple.

* `P0058.not_forall_nsop1_hasStableKimForking`: the answer to the question.
* `P0058.exists_simple_not_hasStableKimForking`: there is a complete simple theory in a countable
  language such that no monster model of it has stable Kim-forking over models.
* `P0058.exists_simple_two_types_over_every_model`: there is a complete simple theory in a countable
  language for which this happens over every model `M` and for types of single elements: for some
  element `b` there are two types over `M ∪ {b}` that contain the same instances of stable formulas
  with parameters from `M`, but only one of the two types Kim-forks over `M`.

## Conventions

* `φ(x; y)` is a first-order formula whose free variables are divided into two tuples `x` and `y`.
  In Lean it is a formula with the variables `α ⊕ β`, where `α` is the index set of `x` and `β` is
  that of `y`. For tuples `a : α → M` and `b : β → M` of elements of a structure `M`, the condition
  `φ.Realize (Sum.elim a b)` says that `φ(a; b)` is true in `M`. A formula with parameters is a
  formula without parameters that has further variables for the parameters.
* `Fin m` is the set `{0, …, m - 1}`. So a formula with the variables `Fin m ⊕ Fin n` has a tuple
  `x` of length `m` and a tuple `y` of length `n`.
* *Monster models.* As in the papers, everything takes place in a monster model `𝕄`, that is, in a
  `κ`-saturated and strongly `κ`-homogeneous model of a complete theory `T`, for a large cardinal
  `κ`. The models `M` and the sets `B` have fewer than `κ` elements, and `M` is an elementary
  substructure of `𝕄`. The conventions about `κ` differ. The theorems hold for every uncountable `κ`
  and for every such `𝕄`, so they do not depend on the conventions.
* The tree property and SOP₁ are stated for tuples in some model of `T`, and the condition that
  infinitely many formulas are consistent is replaced by the condition that any finitely many of
  them have a common solution. By compactness, this gives the same classes of complete theories.
* In a finite structure all formulas are stable, and so it has stable Kim-forking over models. Hence
  all models of the theories in the second and the third theorem are infinite.
* From Mathlib: `T.IsComplete` says that `T` has a model and that every sentence or its negation
  follows from `T`; `M ⊨ T` says that `M` is a model of `T`; `L.card` is the number of the symbols
  of the language `L`, and `#X` is the number of the elements of the set `X`;
  `L.ElementarySubstructure 𝕄` consists of the elementary substructures of `𝕄`, and `𝕄 ≃[L] 𝕄` of
  the automorphisms of `𝕄`; `φ.not` is the negation of `φ`.
* `Set.range b` is the set of the entries of the tuple `b`. `Finset X` consists of the finite
  subsets of `X`, and `I.card` is the number of the elements of `I`. For finite sequences,
  `s ++ [i]` is `s` with one more entry `i`, and `t <+: s` says that `t` is an initial segment of
  `s`.
* `Type (max u v u₁ u₂)`, `Type w` and `Cardinal.{w}` have bounds of Lean for the size of sets. For
  simple theories and NSOP₁ theories they are no restriction, by the theorem of Löwenheim and
  Skolem. The numbers in `Language.{0, 0}` are bounds of the same kind for the size of a language.
-/

@[expose] public section

open Cardinal FirstOrder FirstOrder.Language

universe u v w u₁ u₂ u₃

namespace FirstOrder.Language

/-! ### Simple theories and NSOP₁ theories -/

section

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

namespace Formula

variable (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M]

/-- The formula `φ(x; y)` has the **tree property** in `M`: there are a number `k` and tuples `bₛ`
for all finite sequences `s` of natural numbers with the following two properties, where `si` is the
sequence `s` with one more entry `i`. For every `s`, no tuple `a` satisfies `k` of the formulas
`φ(x; bₛ₀)`, `φ(x; bₛ₁)`, `φ(x; bₛ₂)`, … For every `s`, some tuple `a` satisfies the formulas
`φ(x; bₜ)` for all nonempty initial segments `t` of `s`. (K. Tent and M. Ziegler, *A course in model
theory*, Definition 7.2.1.) -/
def HasTreePropertyIn : Prop :=
  ∃ (k : ℕ) (b : List ℕ → β → M),
    (∀ (s : List ℕ) (I : Finset ℕ), I.card = k →
      ¬ ∃ a : α → M, ∀ i ∈ I, φ.Realize (Sum.elim a (b (s ++ [i])))) ∧
    ∀ s : List ℕ, ∃ a : α → M, ∀ t, t <+: s → t ≠ [] → φ.Realize (Sum.elim a (b t))

/-- The formula `φ(x; y)` has the property **SOP₁** in `M`: there are tuples `bₛ` for all finite
sequences `s` of zeros and ones such that for every `s` some tuple satisfies the formulas `φ(x; bₜ)`
for all initial segments `t` of `s`, but no tuple satisfies both `φ(x; bₜ)` and `φ(x; bₛ₁)` if `t`
extends `s0`. Here `false` stands for zero and `true` for one. (M. Džamonja and S. Shelah, *On
◁\*-maximality*, Ann. Pure Appl. Logic 125 (2004), Definition 2.2; I. Kaplan and N. Ramsey,
Definition 2.1.) -/
def HasSOPOneIn : Prop :=
  ∃ b : List Bool → β → M,
    (∀ s : List Bool, ∃ a : α → M, ∀ t, t <+: s → φ.Realize (Sum.elim a (b t))) ∧
    ∀ s t : List Bool, s ++ [false] <+: t →
      ¬ ∃ a : α → M, φ.Realize (Sum.elim a (b t)) ∧ φ.Realize (Sum.elim a (b (s ++ [true])))

end Formula

namespace Theory

variable (T : L.Theory)

/-- The formula `φ(x; y)` has the tree property in some model of `T`. -/
def HasTreeProperty (φ : L.Formula (α ⊕ β)) : Prop :=
  ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
    φ.HasTreePropertyIn M

/-- The formula `φ(x; y)` has the property SOP₁ in some model of `T`. -/
def HasSOPOne (φ : L.Formula (α ⊕ β)) : Prop :=
  ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
    φ.HasSOPOneIn M

/-- The theory `T` is **simple**: no formula `φ(x; y)` in finitely many variables has the tree
property. -/
def IsSimple : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), ¬ T.HasTreeProperty φ

/-- The theory `T` is **NSOP₁**: no formula `φ(x; y)` in finitely many variables has the property
SOP₁. Simple theories are NSOP₁. -/
def IsNSOP1 : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), ¬ T.HasSOPOne φ

end Theory

end

/-! ### Monster models -/

/-- The structure `M` is **`κ`-saturated**: every complete type in one variable over fewer than `κ`
parameters is realized in `M`. (R. Mennuni, *(Yet) a(nother) course in model theory*, Definition
4.4.3 and Proposition 4.4.5.) Here `a` is the family of the parameters, and `p` is a complete type
of the theory of `M` in the language with a new constant for each of them. -/
structure IsSaturated (L : Language) (κ : Cardinal.{w}) (M : Type*) [L.Structure M] : Prop where
  /-- Every such type `p` is realized in `M`. -/
  realize {ι : Type w} (a : ι → M) (ha : Cardinal.mk ι < κ) :
    letI : (constantsOn ι).Structure M := constantsOn.structure a
    ∀ p : (L[[ι]].completeTheory M).CompleteType Unit, ∃ hM : Nonempty M,
      letI := hM
      p ∈ (L[[ι]].completeTheory M).realizedTypes M Unit

/-- The structure `𝕄` is a **`κ`-monster model**: it is `κ`-saturated and strongly `κ`-homogeneous.
(R. Mennuni, Section 4.6. By Corollary 4.6.10 there, every structure has such an elementary
extension.) -/
structure IsMonster (L : Language.{u, v}) (κ : Cardinal.{w}) (𝕄 : Type w) [L.Structure 𝕄] :
    Prop where
  /-- It is `κ`-saturated. -/
  isSaturated : L.IsSaturated κ 𝕄
  /-- If two families of fewer than `κ` elements satisfy the same formulas, then some automorphism
  maps the first one to the second one. -/
  exists_equiv {ι : Type w} (a b : ι → 𝕄) (hι : #ι < κ)
    (hab : ∀ φ : L.Formula ι, φ.Realize a ↔ φ.Realize b) : ∃ σ : 𝕄 ≃[L] 𝕄, ∀ i, σ (a i) = b i

/-! ### Global types, invariant types and Morley sequences -/

section

variable (L : Language.{u, v}) {ι ι' M N : Type*} [L.Structure M] [L.Structure N]

/-- Two families `a` and `b` of elements of structures, with the same set of indices, have the
**same type** if they satisfy the same formulas. -/
def SameType (a : ι → M) (b : ι → N) : Prop :=
  ∀ φ : L.Formula ι, φ.Realize a ↔ φ.Realize b

end

/-- The tuples `a` and `b` have the **same type over the set `C`**: they satisfy the same formulas
with parameters from `C`. -/
def SameTypeOver (L : Language.{u, v}) {α : Type u₁} {M : Type w} [L.Structure M] (C : Set M)
    (a b : α → M) : Prop :=
  L.SameType (Sum.elim a fun c : C => (c : M)) (Sum.elim b fun c : C => (c : M))

/-- A **global type** over the structure `U` in the variables `α`: a complete type with parameters
from `U`. Its formulas have the variables in `α` and one more variable for each element of `U`. -/
structure GlobalType (L : Language.{u, v}) (U : Type w) [L.Structure U] (α : Type u₁) where
  /-- The formulas that belong to the type. -/
  formulas : Set (L.Formula (α ⊕ U))
  /-- Any finitely many formulas of the type are satisfied by some tuple. -/
  exists_realize : ∀ s : Finset (L.Formula (α ⊕ U)), (s : Set (L.Formula (α ⊕ U))) ⊆ formulas →
    ∃ a : α → U, ∀ φ ∈ s, φ.Realize (Sum.elim a id)
  /-- The type contains every formula or its negation. -/
  mem_or_not_mem : ∀ φ, φ ∈ formulas ∨ φ.not ∈ formulas

namespace GlobalType

variable {L : Language.{u, v}} {U : Type w} [L.Structure U] {α : Type u₁} {β : Type u₂}
  (p : L.GlobalType U α)

/-- The formula `φ(x; b)` belongs to the type `p`. In Lean it is `φ.relabel (Sum.map id b)`: the
variables `y` of `φ(x; y)` are replaced by the variables for the elements `b` of `U`. -/
def Contains (φ : L.Formula (α ⊕ β)) (b : β → U) : Prop :=
  φ.relabel (Sum.map id b) ∈ p.formulas

/-- The tuple `a` **realizes** the restriction `p|_A` of the global type `p` to the set `A`: it
satisfies all formulas in `p` whose parameters belong to `A`. -/
def Realizes (A : Set U) (a : α → U) : Prop :=
  ∀ φ : L.Formula (α ⊕ A), p.Contains φ (fun c => (c : U)) →
    φ.Realize (Sum.elim a fun c => (c : U))

/-- The global type `p` is **invariant** over the set `A`: if the tuples `b` and `c` have the same
type over `A`, then `p` contains `φ(x; b)` if and only if it contains `φ(x; c)`. (I. Kaplan and
N. Ramsey, Definition 3.1.) -/
def IsInvariant (A : Set U) : Prop :=
  ∀ (n : ℕ) (φ : L.Formula (α ⊕ Fin n)) (b c : Fin n → U),
    L.SameTypeOver A b c → (p.Contains φ b ↔ p.Contains φ c)

/-- The sequence `a₀, a₁, a₂, …` is a **Morley sequence** of the global type `p` over the set `A`:
every `aᵢ` realizes the restriction of `p` to the set that consists of `A` and the entries of the
tuples `aⱼ` with `j < i`. (I. Kaplan and N. Ramsey, Definition 3.3.) -/
def IsMorleySequence (A : Set U) (a : ℕ → α → U) : Prop :=
  ∀ i, p.Realizes (A ∪ {x | ∃ j < i, ∃ k, x = a j k}) (a i)

end GlobalType

/-! ### Kim-forking -/

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂} {γ : Type u₃} {𝕄 : Type w}
  [L.Structure 𝕄]

/-- The formula `φ(x; b)` **Kim-divides** over `M`: there are a global type `q` that is invariant
over `M` and extends the type of `b` over `M`, and a Morley sequence `c₀, c₁, c₂, …` of `q` over `M`
such that no tuple satisfies all formulas `φ(x; cᵢ)`. (I. Kaplan and N. Ramsey, Definitions 3.11 and
3.13. A. Miguel-Gómez, Definition 2.4, asks in addition that `c₀` is `b`. This is the same, because
an automorphism of `𝕄` over `M` maps `c₀` to `b`.) -/
def Formula.KimDivides (φ : L.Formula (α ⊕ β)) (b : β → 𝕄) (M : Set 𝕄) : Prop :=
  ∃ q : L.GlobalType 𝕄 β, q.IsInvariant M ∧ q.Realizes M b ∧
    ∃ c : ℕ → β → 𝕄, q.IsMorleySequence M c ∧ ¬∃ a : α → 𝕄, ∀ i, φ.Realize (Sum.elim a (c i))

/-- The formula `φ(x; b)` **Kim-forks** over `M`: it implies a disjunction of finitely many formulas
`ψ₁(x; d₁), …, ψᵣ(x; dᵣ)` each of which Kim-divides over `M`. (I. Kaplan and N. Ramsey,
Definition 3.13.) -/
def Formula.KimForks (φ : L.Formula (α ⊕ β)) (b : β → 𝕄) (M : Set 𝕄) : Prop :=
  ∃ (r : ℕ) (n : Fin r → ℕ) (ψ : ∀ l, L.Formula (α ⊕ Fin (n l))) (d : ∀ l, Fin (n l) → 𝕄),
    (∀ l, (ψ l).KimDivides (d l) M) ∧
    ∀ a : α → 𝕄, φ.Realize (Sum.elim a b) → ∃ l, (ψ l).Realize (Sum.elim a (d l))

variable (L) in
/-- The type of the tuple `a` over the set `B` **Kim-forks** over `M`: it contains a formula
`φ(x; b)`, where `b` is a finite tuple from `B`, that Kim-forks over `M`. (A. Miguel-Gómez,
Definition 2.4.) -/
def TypeKimForks (a : α → 𝕄) (B M : Set 𝕄) : Prop :=
  ∃ (n : ℕ) (φ : L.Formula (α ⊕ Fin n)) (b : Fin n → 𝕄),
    (∀ i, b i ∈ B) ∧ φ.Realize (Sum.elim a b) ∧ φ.KimForks b M

/-! ### Stable Kim-forking -/

/-- The formula `φ(x; y, c)` with the parameters `c` is **stable**: there are no tuples `a₀, a₁, …`
and `b₀, b₁, …` such that `φ(aᵢ; bⱼ, c)` is true if and only if `i < j`. (A. Miguel-Gómez,
Section 1.) -/
def Formula.IsStableAt (φ : L.Formula (α ⊕ (β ⊕ γ))) (c : γ → 𝕄) : Prop :=
  ¬∃ (a : ℕ → α → 𝕄) (b : ℕ → β → 𝕄),
    ∀ i j, φ.Realize (Sum.elim (a i) (Sum.elim (b j) c)) ↔ i < j

variable (L 𝕄) in
/-- The `κ`-monster model `𝕄` has **stable Kim-forking over models**. Let `M` be an elementary
submodel of `𝕄`, let `B` be a set that contains `M` and has fewer than `κ` elements, and let `a` be
a finite tuple whose type over `B` Kim-forks over `M`. Then this type contains a formula
`φ(x; b, c)` that Kim-forks over `M`, with finite tuples `b` from `B` and `c` from `M`, such that
`φ(x; y, c)` is stable. Every type over `B` is the type of such a tuple `a`, because `𝕄` is
saturated. (A. Miguel-Gómez, Definition 3.1. Y. Bossut, Definition 3.2, calls this property *weak*
stable Kim-forking, because the stable formula may contain parameters from `M`.) -/
def HasStableKimForkingIn (κ : Cardinal.{w}) : Prop :=
  ∀ (M : L.ElementarySubstructure 𝕄) (B : Set 𝕄), (M : Set 𝕄) ⊆ B → #B < κ →
    ∀ (m : ℕ) (a : Fin m → 𝕄), L.TypeKimForks a B M →
      ∃ (n l : ℕ) (φ : L.Formula (Fin m ⊕ (Fin n ⊕ Fin l))) (b : Fin n → 𝕄) (c : Fin l → 𝕄),
        (∀ i, b i ∈ B) ∧ (∀ i, c i ∈ M) ∧ φ.IsStableAt c ∧
          φ.Realize (Sum.elim a (Sum.elim b c)) ∧ φ.KimForks (Sum.elim b c) M

end FirstOrder.Language

/-! ### The theorems -/

namespace P0058

/-- **The answer to the question is no.** For no uncountable cardinal `κ` it is true that in all
complete NSOP₁ theories `T`, in languages with fewer than `κ` symbols, all `κ`-monster models have
stable Kim-forking over models. -/
theorem not_forall_nsop1_hasStableKimForking (κ : Cardinal.{0}) (hκ : ℵ₀ < κ) :
    ¬ ∀ (L : Language.{0, 0}) (T : L.Theory), L.card < κ → T.IsComplete → T.IsNSOP1 →
      ∀ (𝕄 : Type) [L.Structure 𝕄] [Nonempty 𝕄] [𝕄 ⊨ T], L.IsMonster κ 𝕄 →
        L.HasStableKimForkingIn 𝕄 κ := by
  sorry

/-- **A simple theory without stable Kim-forking.** There is a complete theory `T` in a countable
language that is simple, and hence NSOP₁, with the following property. For every uncountable
cardinal `κ` there are `κ`-monster models of `T`, and none of them has stable Kim-forking over
models. (In Lean the theory is allowed to depend on the bound `w` for the size of `κ`. In the proof
it does not. The same holds for the next theorem.) -/
theorem exists_simple_not_hasStableKimForking :
    ∃ (L : Language.{0, 0}) (T : L.Theory), L.card ≤ ℵ₀ ∧ T.IsComplete ∧ T.IsSimple ∧ T.IsNSOP1 ∧
      ∀ κ : Cardinal.{w}, ℵ₀ < κ →
        (∃ (𝕄 : Type w) (_ : L.Structure 𝕄) (_ : Nonempty 𝕄) (_ : 𝕄 ⊨ T), L.IsMonster κ 𝕄) ∧
        ∀ (𝕄 : Type w) [L.Structure 𝕄] [Nonempty 𝕄] [𝕄 ⊨ T], L.IsMonster κ 𝕄 →
          ¬ L.HasStableKimForkingIn 𝕄 κ := by
  sorry

/-- **Failure over every model.** There is a complete simple theory `T` in a countable language with
the following property. Let `𝕄` be a `κ`-monster model of `T`, for an uncountable cardinal `κ`, and
let `M` be an elementary submodel of `𝕄` with fewer than `κ` elements. Then there are elements `a`,
`a'` and `b` of `𝕄`, written as tuples of length one, such that:

* the type of `a` over `M ∪ {b}` Kim-forks over `M`;
* the type of `a'` over `M ∪ {b}` does not Kim-fork over `M`;
* if `φ(x; y, c)` is a stable formula with parameters `c` from `M`, and `d` is a tuple from
  `M ∪ {b}`, then `φ(a; d, c)` is true if and only if `φ(a'; d, c)` is true.

So no instance of a stable formula with parameters from `M` in the type of `a` over `M ∪ {b}`
Kim-forks over `M`. Every model of `T` is isomorphic to such a submodel `M` of a monster model, for
a suitable `κ`, because it has an elementary extension that is a monster model. -/
theorem exists_simple_two_types_over_every_model :
    ∃ (L : Language.{0, 0}) (T : L.Theory), L.card ≤ ℵ₀ ∧ T.IsComplete ∧ T.IsSimple ∧
      ∀ (κ : Cardinal.{w}) (𝕄 : Type w) [L.Structure 𝕄] [Nonempty 𝕄] [𝕄 ⊨ T], ℵ₀ < κ →
        L.IsMonster κ 𝕄 → ∀ M : L.ElementarySubstructure 𝕄, #M < κ →
          ∃ a a' b : Fin 1 → 𝕄,
            L.TypeKimForks a (M ∪ Set.range b) M ∧ ¬ L.TypeKimForks a' (M ∪ Set.range b) M ∧
            ∀ (n l : ℕ) (φ : L.Formula (Fin 1 ⊕ (Fin n ⊕ Fin l))) (d : Fin n → 𝕄) (c : Fin l → 𝕄),
              (∀ i, d i ∈ (M ∪ Set.range b : Set 𝕄)) → (∀ i, c i ∈ M) → φ.IsStableAt c →
                (φ.Realize (Sum.elim a (Sum.elim d c)) ↔
                  φ.Realize (Sum.elim a' (Sum.elim d c))) := by
  sorry

end P0058
