module

public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.ModelTheory.Complexity
public import Mathlib.ModelTheory.Graph
public import Mathlib.ModelTheory.Satisfiability

/-!
# Finitely axiomatizable ω-categorical supersimple theories from alternating forms

A theory is *finitely axiomatizable* if some sentence has the same models, and *ω-categorical* if it
has an infinite model and any two countably infinite models are isomorphic. The theory of dense
linear orders without endpoints has both properties, and there the order excludes finite models.
D. Macpherson conjectured (*Finite axiomatizability and theories with trivial algebraic closure*,
Notre Dame J. Form. Log. 32 (1991), Conjecture 1.1):

*Every finitely axiomatizable ω-categorical theory has the strict order property.*

Simple theories do not have this property. D. Lippel wrote (*Finitely axiomatizable ω-categorical
theories and the Mazoyer hypothesis*, J. Symb. Log. 70 (2005), abstract): "Let F be the class of
complete, finitely axiomatizable ω-categorical theories. It is not known whether there are simple
theories in F." T. de Piro, B. Kim and J. Young conjectured that no theory in F is one-based
(B. Kim, abstract of a talk at the workshop Simpleton 2002, Luminy).

**There are simple theories in F, and both conjectures are false.** The theorems belong to the paper
[P] = *Finitely axiomatizable ω-categorical supersimple theories from alternating forms*,
anonymath:JMVPDMB1VR2Bv1.

* `P0128.theory_of_spaces`: the main theorem of [P], 1.4, on vector spaces over a finite field with
  `n` alternating bilinear forms and `m` linear functionals.
* `P0128.exists_finitely_axiomatizable_simple`: the answer to the question of Lippel.
* `P0128.not_forall_strictOrderProperty`: the conjecture of Macpherson is false.
* `P0128.independent_iff`: in the theories of 1.4, independence is linear independence.
* `P0128.theory_of_graph`: Theorem 1.2 of [P], on a graph.
* `P0128.theory_of_group`: Theorem 1.3 of [P], on a group. It answers a question of D. Macpherson
  and K. Tent (*Omega-categorical pseudofinite groups*, J. Symb. Log. (2025), Question 2.15).

## How to read the statements

* `T : L.Theory` is a set of sentences of the language `L`. `(M : Type) [L.Structure M]` stands for
  a structure `M` for this language, and `M ⊨ T` says that `M` is a model of `T`. `T.IsComplete`
  says that `T` has a model and that every sentence or its negation follows from `T`. The theory
  `L.completeTheory M` is the set of all sentences that are true in `M`.
* `Fin r` is the set `{0, …, r - 1}`. So `a : Fin r → M` is an `r`-tuple of elements of `M`, and
  `![x, y]` is the pair `(x, y)`. `φ : L.Formula (Fin r ⊕ Fin s)` is a formula `φ(x; y)`, where `x`
  has `r` entries and `y` has `s` entries, and `φ.Realize (Sum.elim a b)` says that `φ(a; b)` is
  true. `C.Definable L D` says that the set `D` of tuples is definable by a formula with parameters
  from the set `C`, and `C.Definable₁ L D` says this for a set `D` of elements.
* `e : M ↪ₑ[L] N` is an elementary embedding. So `N` is an elementary extension of `M`, and `e ∘ b`
  and `e '' C` are the images of the tuple `b` and of the set `C`. In [P] simple theories and
  independence are defined in a monster model. Here the definitions are about any model `M`, and
  new tuples may be taken from an elementary extension. By compactness the notions are the same.
* `Type` and `Language.{0, 0}` are bounds of Lean for the size of models and languages. By the
  theorem of Löwenheim and Skolem they are no restriction here.
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

namespace P0128
variable {L : Language.{0, 0}}

/-! ### Properties of theories -/

/-- The theory `T` is **finitely axiomatizable**: some sentence `φ` has the same models. -/
def FinitelyAxiomatizable (T : L.Theory) : Prop :=
  ∃ φ : L.Sentence, ∀ (M : Type) [L.Structure M] [Nonempty M], M ⊨ φ ↔ M ⊨ T

/-- The theory `T` is **ω-categorical**: it has an infinite model, and any two of its countably
infinite models are isomorphic. -/
def OmegaCategorical (T : L.Theory) : Prop :=
  (∃ (M : Type) (_ : L.Structure M), Infinite M ∧ M ⊨ T) ∧
    ∀ (M N : Type) [L.Structure M] [L.Structure N] [Countable M] [Countable N] [Infinite M]
      [Infinite N], M ⊨ T → N ⊨ T → Nonempty (M ≃[L] N)

/-- The theory `T` is **pseudofinite**: each of its sentences is true in a finite structure. -/
def Pseudofinite (T : L.Theory) : Prop :=
  ∀ φ ∈ T, ∃ (M : Type) (_ : L.Structure M), Finite M ∧ Nonempty M ∧ M ⊨ φ

/-- The theory `T` has the **strict order property**: for some model `M` of `T` and some `r` there
is a partial order `R` on the set of all `r`-tuples of elements of `M` that is definable with
parameters, as a set of pairs, and that has an infinite chain `C`. -/
def StrictOrderProperty (T : L.Theory) : Prop :=
  ∃ (M : Type) (_ : L.Structure M) (_ : M ⊨ T) (r : ℕ) (R : (Fin r → M) → (Fin r → M) → Prop),
    (∀ x, R x x) ∧ (∀ x y, R x y → R y x → x = y) ∧ (∀ x y z, R x y → R y z → R x z) ∧
    (Set.univ : Set M).Definable L {x : Fin r ⊕ Fin r → M | R (x ∘ Sum.inl) (x ∘ Sum.inr)} ∧
    ∃ C : Set (Fin r → M), IsChain R C ∧ C.Infinite

/-- The theory `T` is **simple**: no formula `φ(x; y)` has the tree property in a model `M` of `T`.
The *tree property* says that there are a number `k` and tuples `bₛ`, for all finite sequences `s`
of natural numbers, such that, first, for every `s` no tuple `a` satisfies `k` of the formulas
`φ(x; bₛ₀)`, `φ(x; bₛ₁)`, `φ(x; bₛ₂)`, …, and second, for every `s` some tuple `a` satisfies
`φ(x; bₜ)` for all nonempty initial segments `t` of `s`. In Lean `s ++ [i]` is the sequence `si`,
and `t <+: s` says that `t` is an initial segment of `s`. -/
def Simple (T : L.Theory) : Prop :=
  ∀ (M : Type) [L.Structure M] [Nonempty M], M ⊨ T → ∀ (q r : ℕ) (φ : L.Formula (Fin q ⊕ Fin r)),
    ¬ ∃ (k : ℕ) (b : List ℕ → Fin r → M),
      (∀ (s : List ℕ) (I : Finset ℕ), I.card = k →
        ¬ ∃ a : Fin q → M, ∀ i ∈ I, φ.Realize (Sum.elim a (b (s ++ [i])))) ∧
      ∀ s : List ℕ, ∃ a : Fin q → M, ∀ t, t <+: s → t ≠ [] → φ.Realize (Sum.elim a (b t))

/-! ### Independence ([P], Section 4.1) -/

section
variable (L) {M : Type} [L.Structure M] {q r : ℕ}

/-- The tuples `a` and `b` have the **same type** over the set `C`: they lie in the same sets that
are definable with parameters from `C`. -/
def SameTypeOver (C : Set M) (a b : Fin r → M) : Prop :=
  ∀ D : Set (Fin r → M), C.Definable L D → (a ∈ D ↔ b ∈ D)

variable {L}

/-- The formula `φ(x; b)` **divides** over the set `C`: for some number `k` there is, in an
elementary extension of `M`, an infinite sequence `c₀, c₁, …` of tuples with the same type over `C`
as `b` such that no tuple satisfies `k` of the formulas `φ(x; cᵢ)`. -/
def Divides (φ : L.Formula (Fin q ⊕ Fin r)) (b : Fin r → M) (C : Set M) : Prop :=
  ∃ (N : Type) (_ : L.Structure N) (e : M ↪ₑ[L] N) (k : ℕ) (c : ℕ → Fin r → N),
    (∀ i, SameTypeOver L (e '' C) (c i) (e ∘ b)) ∧
    ∀ I : Finset ℕ, I.card = k → ¬ ∃ a : Fin q → N, ∀ i ∈ I, φ.Realize (Sum.elim a (c i))

/-- The formula `φ(x; b)` **forks** over the set `C`: in an elementary extension of `M` it implies a
disjunction of finitely many formulas `ψ₁(x; d₁), …, ψₛ(x; dₛ)` each of which divides over `C`. -/
def Forks (φ : L.Formula (Fin q ⊕ Fin r)) (b : Fin r → M) (C : Set M) : Prop :=
  ∃ (N : Type) (_ : L.Structure N) (e : M ↪ₑ[L] N) (s : ℕ) (n : Fin s → ℕ)
    (ψ : ∀ l, L.Formula (Fin q ⊕ Fin (n l))) (d : ∀ l, Fin (n l) → N),
    (∀ l, Divides (ψ l) (d l) (e '' C)) ∧
    ∀ a : Fin q → N, φ.Realize (Sum.elim a (e ∘ b)) → ∃ l, (ψ l).Realize (Sum.elim a (d l))

variable (L)

/-- The sets `A` and `B` are **independent** over the set `C`, in symbols `A ⫝_C B`: no finite
tuple from `A` satisfies a formula with parameters from `B ∪ C` that forks over `C`. -/
def Independent (A C B : Set M) : Prop :=
  ∀ (q r : ℕ) (φ : L.Formula (Fin q ⊕ Fin r)) (a : Fin q → M) (b : Fin r → M),
    (∀ i, a i ∈ A) → (∀ i, b i ∈ B ∪ C) → φ.Realize (Sum.elim a b) → ¬ Forks φ b C

/-- The **algebraic closure** `acl(C)` is the union of all finite sets that are definable with
parameters from `C`. -/
def acl (C : Set M) : Set M := {x | ∃ D : Set M, C.Definable₁ L D ∧ D.Finite ∧ x ∈ D}

end

/-- The theory `T` is **supersimple**: it is simple, and for every finite set `A` and every set `B`
in a model there is a finite set `C ⊆ B` such that `A` and `B` are independent over `C`. -/
def Supersimple (T : L.Theory) : Prop :=
  Simple T ∧ ∀ (M : Type) [L.Structure M] [Nonempty M], M ⊨ T → ∀ A B : Set M, A.Finite →
    ∃ C ⊆ B, C.Finite ∧ Independent L A C B

/-- The theory `T` has **SU-rank one**: if a single element `a` is not independent from a set `B`
over a subset `C` of `B`, then `a ∈ acl(B)`. For a theory with infinite models this says that `1` is
the largest SU-rank of the type of an element. -/
def SURankOne (T : L.Theory) : Prop :=
  ∀ (M : Type) [L.Structure M] [Nonempty M], M ⊨ T → ∀ (a : M) (B C : Set M), C ⊆ B →
    ¬ Independent L {a} C B → a ∈ acl L B

/-- The theory `T` is **one-based**, in a strong form: any two sets `acl(A)` and `acl(B)` in a model
`M` are independent over their intersection. In the usual definition the sets and the algebraic
closures are taken in the extension `M^eq` of `M` by imaginary elements. For simple theories it
follows from the condition here, by the criterion in Section 4.1 of [P]. The converse fails for an
equivalence relation with infinitely many infinite classes. -/
def OneBased (T : L.Theory) : Prop :=
  ∀ (M : Type) [L.Structure M] [Nonempty M], M ⊨ T → ∀ A B : Set M,
    Independent L (acl L A) (acl L A ∩ acl L B) (acl L B)

/-! ### Spaces with alternating forms and linear functionals ([P], Sections 1.4 and 2.1) -/

/-- The function symbols `0`, `+` and, for every scalar `c`, a symbol for `x ↦ c x`. -/
inductive MixedFunc (K : Type) : ℕ → Type
  | zero : MixedFunc K 0 | add : MixedFunc K 2 | smul (c : K) : MixedFunc K 1

/-- The relation symbols: `form i c` for `Bᵢ(x, y) = c`, and `func j c` for `fⱼ(x) = c`. -/
inductive MixedRel (K : Type) (n m : ℕ) : ℕ → Type
  | form (i : Fin n) (c : K) : MixedRel K n m 2 | func (j : Fin m) (c : K) : MixedRel K n m 1

/-- The language of the spaces over `K` with `n` alternating forms and `m` linear functionals. -/
def mixedLang (K : Type) (n m : ℕ) : Language.{0, 0} := ⟨MixedFunc K, MixedRel K n m⟩

/-- The structure `V` is an **`(n, m)`-space that satisfies (S)**. An `(n, m)`-space is a vector
space over `F` with alternating bilinear forms `B₁, …, Bₙ`, that is, `Bᵢ(x, x) = 0` for all `x`, and
with linear functionals `f₁, …, fₘ`. The symbols of the language have their usual meaning.

(S) For all vectors `a₁, …, aₙ` and all scalars `l₁, …, lₘ`, not all `0`, there is a vector `x` with
`B₁(x, a₁) + ⋯ + Bₙ(x, aₙ) + l₁ f₁(x) + ⋯ + lₘ fₘ(x) ≠ 0`. -/
def IsSpace (F : Type) [Field F] (n m : ℕ) (V : Type) [(mixedLang F n m).Structure V] : Prop :=
  ∃ (_ : AddCommGroup V) (_ : Module F V) (B : Fin n → LinearMap.BilinForm F V)
    (f : Fin m → V →ₗ[F] F), (∀ i x, B i x x = 0) ∧
    (∀ (a : Fin n → V) (l : Fin m → F), a ≠ 0 ∨ l ≠ 0 →
      ∃ x, ∑ i, B i x (a i) + ∑ j, l j * f j x ≠ 0) ∧
    funMap (L := mixedLang F n m) MixedFunc.zero ![] = (0 : V) ∧
    (∀ x y : V, funMap (L := mixedLang F n m) MixedFunc.add ![x, y] = x + y) ∧
    (∀ (c : F) (x : V), funMap (L := mixedLang F n m) (MixedFunc.smul c) ![x] = c • x) ∧
    (∀ i c (x y : V), RelMap (L := mixedLang F n m) (MixedRel.form i c) ![x, y] ↔ B i x y = c) ∧
    ∀ j c (x : V), RelMap (L := mixedLang F n m) (MixedRel.func j c) ![x] ↔ f j x = c

/-- The theory `Tₙ,ₘ` of all infinite `(n, m)`-spaces that satisfy (S): the set of all sentences
that are true in all of them. -/
def spaceTheory (F : Type) [Field F] (n m : ℕ) : (mixedLang F n m).Theory :=
  {φ | ∀ (V : Type) [(mixedLang F n m).Structure V], IsSpace F n m V → Infinite V → V ⊨ φ}

/-- **The main theorem** (Theorem 1.4 of [P]). Let `F` be a finite field and let `n, m ≥ 0`. The
theory `T = Tₙ,ₘ` is complete, ω-categorical, supersimple of SU-rank one and one-based. It is
finitely axiomatizable if and only if `n ≥ 2`, or `n = 1` and `m ≥ 1`. In the other cases, `n = 0`,
or `n = 1` and `m = 0`, and only in these, it is pseudofinite. In the finitely axiomatizable cases
the models of `T` are all `(n, m)`-spaces `V ≠ 0` that satisfy (S). So the axioms need not say that
`V` is infinite. Moreover, `T` has quantifier elimination (Proposition 3.2 of [P]): every formula is
equivalent in all models of `T` to a formula `ψ` without quantifiers. -/
theorem theory_of_spaces (F : Type) [Field F] [Finite F] (n m : ℕ) :
    let T := spaceTheory F n m
    T.IsComplete ∧ OmegaCategorical T ∧ Supersimple T ∧ SURankOne T ∧ OneBased T ∧
    (FinitelyAxiomatizable T ↔ 2 ≤ n ∨ n = 1 ∧ 1 ≤ m) ∧
    (Pseudofinite T ↔ n = 0 ∨ n = 1 ∧ m = 0) ∧
    (2 ≤ n ∨ n = 1 ∧ 1 ≤ m → ∀ (V : Type) [(mixedLang F n m).Structure V],
      V ⊨ T ↔ IsSpace F n m V ∧ Nontrivial V) ∧
    ∀ (r : ℕ) (φ : (mixedLang F n m).Formula (Fin r)),
      ∃ ψ : (mixedLang F n m).Formula (Fin r), ψ.IsQF ∧ φ ⇔[T] ψ := by
  sorry

/-- **The answer to the question of Lippel is yes**: there is a complete, finitely axiomatizable,
ω-categorical and simple theory, even in a finite language. -/
theorem exists_finitely_axiomatizable_simple :
    ∃ (L : Language.{0, 0}) (T : L.Theory), Finite L.Symbols ∧ T.IsComplete ∧
      FinitelyAxiomatizable T ∧ OmegaCategorical T ∧ Simple T := by
  sorry

/-- **The conjecture of Macpherson is false**: not every complete, finitely axiomatizable and
ω-categorical theory in a countable language has the strict order property. -/
theorem not_forall_strictOrderProperty :
    ¬ ∀ (L : Language.{0, 0}) (T : L.Theory), Countable L.Symbols → T.IsComplete →
      FinitelyAxiomatizable T → OmegaCategorical T → StrictOrderProperty T := by
  sorry

/-- **Independence is linear independence** (Corollary 3.3 and Proposition 4.3 of [P]). Let `V` be a
model of `Tₙ,ₘ`, and let `⟨S⟩` be the subspace that is generated by the set `S`, in Lean the
substructure `Substructure.closure _ S`. Then `acl(C) = ⟨C⟩`, and `A` and `B` are independent over
`C` if and only if `⟨A ∪ C⟩ ∩ ⟨B ∪ C⟩ = ⟨C⟩`. -/
theorem independent_iff (F : Type) [Field F] [Finite F] (n m : ℕ) (V : Type)
    [(mixedLang F n m).Structure V] (hV : V ⊨ spaceTheory F n m) (A B C : Set V) :
    let span (S : Set V) : Set V := Substructure.closure (mixedLang F n m) S
    acl (mixedLang F n m) C = span C ∧
      (Independent (mixedLang F n m) A C B ↔ span (A ∪ C) ∩ span (B ∪ C) = span C) := by
  sorry

/-! ### A graph and a group ([P], Sections 1.1 and 1.2) -/

/-- The graph `Γ` on the finite sets of natural numbers as a structure in the language of graphs:
two different sets `X` and `Y` are joined by an edge if `X ∩ Y` has an odd number of elements. -/
instance graphStructure : Language.graph.Structure (Finset ℕ) :=
  (SimpleGraph.fromRel fun X Y : Finset ℕ => Odd (X ∩ Y).card).structure

/-- **A graph** (Theorem 1.2 of [P]). The theory of the graph `Γ` is finitely axiomatizable,
ω-categorical, supersimple of SU-rank one and one-based. -/
theorem theory_of_graph :
    let T := Language.graph.completeTheory (Finset ℕ)
    FinitelyAxiomatizable T ∧ OmegaCategorical T ∧ Supersimple T ∧ SURankOne T ∧ OneBased T := by
  sorry

end P0128

/-- The symbols of the language of groups: the element `1`, the inverse and the product. -/
inductive TauCeti.groupFunc : ℕ → Type
  | one : groupFunc 0 | inv : groupFunc 1 | mul : groupFunc 2

/-- The **language of groups**. (This and the last definition are those of the library TauCeti.) -/
def FirstOrder.Language.group : Language where
  Functions := TauCeti.groupFunc
  Relations := fun _ => Empty

namespace P0128

/-- Every group is a structure for the language of groups, with the usual meaning of the symbols. -/
instance groupStructure (G : Type) [Group G] : Language.group.Structure G where
  funMap | .one, _ => 1 | .inv, x => (x 0)⁻¹ | .mul, x => x 0 * x 1
  RelMap := nofun

/-- The group `G` is the **central product** `M(ω)` of countably infinitely many copies of the group
`M` over its centre: it is generated by copies `j₀(M), j₁(M), …` of `M` that commute with each other
and have only the centre of `M` in common. -/
def IsCentralProduct (M G : Type) [Group M] [Group G] : Prop :=
  ∃ j : ℕ → M →* G, (∀ i, Function.Injective (j i)) ∧ Subgroup.closure {g | ∃ i x, j i x = g} = ⊤ ∧
    ∀ i k, i ≠ k → ∀ x y : M, j i x * j k y = j k y * j i x ∧
      (j i x = j k y ↔ x = y ∧ x ∈ Subgroup.center M)

/-- **A group** (Theorem 1.3 of [P]). Let `p` be an odd prime, and let `M` be a nonabelian group of
order `p³` and exponent `p²`. There is a central product `G = M(ω)` as above. No such group `G` is
pseudofinite, and its theory is finitely axiomatizable, ω-categorical, supersimple of SU-rank one
and one-based. Macpherson and Tent asked whether all groups of this kind are pseudofinite. -/
theorem theory_of_group (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (M : Type) [Group M]
    (hM : Nat.card M = p ^ 3) (hexp : Monoid.exponent M = p ^ 2) (hne : ∃ x y : M, x * y ≠ y * x) :
    (∃ (G : Type) (_ : Group G), IsCentralProduct M G) ∧
    ∀ (G : Type) [Group G], IsCentralProduct M G →
      let T := Language.group.completeTheory G
      ¬ Pseudofinite T ∧ FinitelyAxiomatizable T ∧ OmegaCategorical T ∧ Supersimple T ∧
        SURankOne T ∧ OneBased T := by
  sorry

end P0128
