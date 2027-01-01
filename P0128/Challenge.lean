module

public import Mathlib.Algebra.Group.Commutator
public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.LinearAlgebra.Alternating.Basic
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
  `P0128.not_approximated_by_finite_central_products` answers the other two parts of this question
  (Proposition 6.4 of [P]).
* `P0128.theory_of_baudisch_group`: Corollary 1.5 of [P], on the groups `D(n)` of A. Baudisch.
* `P0128.independent_iff_of_group`: independence in these groups (Proposition 6.5 of [P]).
* `P0128.theory_of_generic_maps`: Theorem 7.1 of [P], on alternating forms in more than two
  variables and on infinitely many forms.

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

/-! ### The question of Macpherson and Tent ([P], Section 6.2) -/

/-- The group `G` is the **central product** `M(r)` of `r` copies of the group `M` over its centre.
This is the definition of `M(ω)` with `r` in place of `ω`. -/
def IsFiniteCentralProduct (r : ℕ) (M G : Type) [Group M] [Group G] : Prop :=
  ∃ j : Fin r → M →* G, (∀ i, Function.Injective (j i)) ∧
    Subgroup.closure {g | ∃ i x, j i x = g} = ⊤ ∧
    ∀ i k, i ≠ k → ∀ x y : M, j i x * j k y = j k y * j i x ∧
      (j i x = j k y ↔ x = y ∧ x ∈ Subgroup.center M)

/-- The **limit theory** of the groups `M(0), M(1), M(2), …`: the set of all sentences that are true
in `M(r)` for all but finitely many `r`. -/
def centralProductLimitTheory (M : Type) [Group M] : Language.group.Theory :=
  {φ | ∃ s : ℕ, ∀ r ≥ s, ∀ (G : Type) [Group G], IsFiniteCentralProduct r M G → G ⊨ φ}

/-- A subgroup `S` of a group `G` is *homogeneous* if any two finite tuples of elements of `S` that
are conjugate under the automorphism group of `G` are conjugate under an automorphism of `G` that
maps `S` onto itself. -/
def IsHomogeneous {G : Type*} [Group G] (S : Subgroup G) : Prop :=
  ∀ (n : ℕ) (a b : Fin n → S), (∃ g : G ≃* G, ∀ i, g (a i) = b i) →
    ∃ g : G ≃* G, S.map g.toMonoidHom = S ∧ ∀ i, g (a i) = b i

/-- A group is **smoothly approximated** if it is the union of an increasing sequence of finite
homogeneous subgroups. This notion is used for countable groups with an ω-categorical theory. -/
def IsSmoothlyApproximated (G : Type*) [Group G] : Prop :=
  ∃ S : ℕ → Subgroup G, Monotone S ∧ (∀ x, ∃ i, x ∈ S i) ∧ ∀ i, Finite (S i) ∧ IsHomogeneous (S i)

/-- **The question of Macpherson and Tent** (Proposition 6.4 of [P]). Let `p` and `M` be as in
`theory_of_group`. The groups `M(r)` exist and are finite. The group `M(ω)` does not satisfy their
limit theory, and it is not smoothly approximated, neither by groups that are isomorphic to some
`M(r)` nor by other finite subgroups. Macpherson and Tent asked whether every group of this kind
satisfies the limit theory and is smoothly approximated. By `theory_of_group` the group `M(ω)` is
not pseudofinite either. -/
theorem not_approximated_by_finite_central_products (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (M : Type)
    [Group M] (hM : Nat.card M = p ^ 3) (hexp : Monoid.exponent M = p ^ 2)
    (hne : ∃ x y : M, x * y ≠ y * x) :
    (∀ r : ℕ, ∃ (G : Type) (_ : Group G), Finite G ∧ IsFiniteCentralProduct r M G) ∧
    ∀ (G : Type) [Group G], IsCentralProduct M G →
      ¬ G ⊨ centralProductLimitTheory M ∧ ¬ IsSmoothlyApproximated G := by
  sorry

/-! ### Baudisch's groups, and independence in the groups ([P], Sections 6.3 and 6.4) -/

open scoped commutatorElement in
/-- **The class of groups of Baudisch.** Let `G` be a group with elements `c₁, …, cₙ`, the
*constants*. The property says that `x ^ p = 1` for all `x` in `G`, that the constants are central,
that the subgroup that they generate has `p ^ n` elements, and that this subgroup contains all
commutators `⁅x, y⁆ = x * y * x⁻¹ * y⁻¹`. -/
structure InBaudischClass (p : ℕ) {n : ℕ} {G : Type*} [Group G] (c : Fin n → G) : Prop where
  pow_eq_one : ∀ x : G, x ^ p = 1
  mem_center : ∀ i, c i ∈ Subgroup.center G
  card_closure : Nat.card (Subgroup.closure (Set.range c)) = p ^ n
  commutator_mem : ∀ x y : G, ⁅x, y⁆ ∈ Subgroup.closure (Set.range c)

/-- **Baudisch's group `D(n)`.** The property says that the group `D` with the constants
`c₁, …, cₙ` is the Fraïssé limit of the finite groups in the class `InBaudischClass p`. All maps
preserve the constants.

1. The group `D` is countable and belongs to the class.
2. Every finite group in the class can be embedded into `D`.
3. Every embedding of a finite subgroup of `D` that contains the constants into `D` can be extended
   to an automorphism of `D`. -/
structure IsBaudischGroup (p : ℕ) {n : ℕ} {D : Type} [Group D] (c : Fin n → D) : Prop where
  countable : Countable D
  mem_class : InBaudischClass p c
  exists_embedding : ∀ (A : Type) [Group A] [Finite A] (a : Fin n → A), InBaudischClass p a →
    ∃ f : A →* D, Function.Injective f ∧ ∀ i, f (a i) = c i
  homogeneous : ∀ (A : Subgroup D) [Finite A] (hA : ∀ i, c i ∈ A) (f : A →* D),
    Function.Injective f → (∀ i, f ⟨c i, hA i⟩ = c i) → ∃ σ : D ≃* D, ∀ x : A, σ x = f x

/-- **Baudisch's groups** (Corollary 1.5 and Proposition 6.5 of [P]). Let `p` be an odd prime and
let `n ≥ 2`. The group `D = D(n)` exists. The theory of this group, in the language of groups
without the constants, is finitely axiomatizable. It is ω-categorical, not pseudofinite, supersimple
of SU-rank one and one-based. Baudisch constructed `D(n)` and proved that its theory is
ω-categorical and supersimple of SU-rank one, and Macpherson and Tent proved that it is not
pseudofinite. -/
theorem theory_of_baudisch_group (p n : ℕ) [Fact p.Prime] (hp : p ≠ 2) (hn : 2 ≤ n) :
    (∃ (D : Type) (_ : Group D) (c : Fin n → D), IsBaudischGroup p c) ∧
    ∀ (D : Type) [Group D] (c : Fin n → D), IsBaudischGroup p c →
      let T := Language.group.completeTheory D
      FinitelyAxiomatizable T ∧ OmegaCategorical T ∧ ¬ Pseudofinite T ∧ Supersimple T ∧
        SURankOne T ∧ OneBased T := by
  sorry

/-- **Independence in the groups** (Proposition 6.5 of [P]). Let `p` be an odd prime, and let `G` be
one of the groups `M(ω)` of `theory_of_group` or one of Baudisch's groups `D(n)` with `n ≥ 1`. Let
`N` be a group that is a model of the theory of `G`, and for `S ⊆ N` let `⟨S⟩` be the subgroup that
is generated by `S` and by the centre of `N`. Then `acl(C) = ⟨C⟩`, and `A` and `B` are independent
over `C` if and only if `⟨A ∪ C⟩ ∩ ⟨B ∪ C⟩ = ⟨C⟩`. (In [P] the statement on `acl(C)` is not written
down, and there `n ≥ 2`.) For the groups `D(n)` Baudisch proved this description of independence. -/
theorem independent_iff_of_group (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (G : Type) [Group G]
    (hG : (∃ (M : Type) (_ : Group M), Nat.card M = p ^ 3 ∧ Monoid.exponent M = p ^ 2 ∧
        (∃ x y : M, x * y ≠ y * x) ∧ IsCentralProduct M G) ∨
      ∃ n ≥ 1, ∃ c : Fin n → G, IsBaudischGroup p c)
    (N : Type) [Group N] (hN : N ⊨ Language.group.completeTheory G) (A B C : Set N) :
    let gen (S : Set N) : Set N := Subgroup.closure (S ∪ Subgroup.center N)
    acl Language.group C = gen C ∧
      (Independent Language.group A C B ↔ gen (A ∪ C) ∩ gen (B ∪ C) = gen C) := by
  sorry

/-! ### Forms in more variables, and infinitely many forms ([P], Section 7) -/

/-- An alternating map `C : V^(r+1) → W` is **generic** if `V` is infinite and if for every finite
subspace `A` of `V` every alternating map `δ : A^r → W` has the form
`(a₁, …, a_r) ↦ C(x, a₁, …, a_r)` for some `x` in `V`. In Lean, `V [⋀^Fin k]→ₗ[K] W` is the type of
all alternating `k`-linear maps from `V^k` to `W`, and `Fin.cons x a` is the tuple
`(x, a₁, …, a_r)`. -/
structure IsGenericMap {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] {r : ℕ} (C : V [⋀^Fin (r + 1)]→ₗ[K] W) : Prop where
  infinite : Infinite V
  exists_eq : ∀ A : Submodule K V, Finite A → ∀ δ : A [⋀^Fin r]→ₗ[K] W,
    ∃ x : V, ∀ a : Fin r → A, C (Fin.cons x fun i => (a i : V)) = δ a

/-- The relation symbols: `form i c` stands for the condition `C(x₁, …, x_{r+1})ᵢ = c`. -/
inductive AltRel (K : Type) (r w : ℕ) : ℕ → Type
  | form (i : Fin w) (c : K) : AltRel K r w (r + 1)

/-- The language of the spaces `V` over `K` with an alternating map `C : V^(r+1) → K^w`. If `K` is
finite, then it has only finitely many symbols. -/
def altLang (K : Type) (r w : ℕ) : Language.{0, 0} := ⟨MixedFunc K, AltRel K r w⟩

/-- The structure on `V` that belongs to an alternating map `C : V^(r+1) → K^w`, that is, to `w`
alternating forms in `r + 1` variables. -/
@[instance_reducible]
def mapStructure {K : Type} {r w : ℕ} [Field K] {V : Type} [AddCommGroup V] [Module K V]
    (C : V [⋀^Fin (r + 1)]→ₗ[K] (Fin w → K)) : (altLang K r w).Structure V where
  funMap := fun f => match f with
    | .zero => fun _ => 0
    | .add => fun x => x 0 + x 1
    | .smul c => fun x => c • x 0
  RelMap := fun R => match R with
    | .form i c => fun x => C x i = c

/-- The theory of all generic alternating maps `V^(r+1) → K^w`: the set of all sentences that are
true in all of them. -/
def genericTheory (K : Type) [Field K] (r w : ℕ) : (altLang K r w).Theory :=
  {φ | ∀ (V : Type) [AddCommGroup V] [Module K V] (C : V [⋀^Fin (r + 1)]→ₗ[K] (Fin w → K)),
    IsGenericMap C → letI := mapStructure C; V ⊨ φ}

/-- The function symbols for two spaces `V` and `W` and a map `C : V^(r+1) → W`. The argument `b` is
the sort: `true` stands for `V`, and `false` for `W`. For each sort there are the constant `0`, the
sum, and the multiplication by every scalar `c`. The symbol `map` stands for `C`. -/
inductive SortsFunc (K : Type) (r : ℕ) : ℕ → Type
  | zero (b : Bool) : SortsFunc K r 0
  | add (b : Bool) : SortsFunc K r 2
  | smul (b : Bool) (c : K) : SortsFunc K r 1
  | map : SortsFunc K r (r + 1)

/-- The only relation symbol is a predicate for the elements of `V`. -/
inductive SortsRel : ℕ → Type
  | first : SortsRel 1

/-- The language of the structures `(V, W, C)` with two sorts `V` and `W` and an alternating map
`C : V^(r+1) → W`. -/
def sortsLang (K : Type) (r : ℕ) : Language.{0, 0} := ⟨SortsFunc K r, SortsRel⟩

/-- The elements of `V` are not changed, and the elements of `W` are replaced by `0`. -/
def toFirst {V W : Type} [Zero V] : V ⊕ W → V := Sum.elim id 0

/-- The elements of `W` are not changed, and the elements of `V` are replaced by `0`. -/
def toSecond {V W : Type} [Zero W] : V ⊕ W → W := Sum.elim 0 id

/-- **The structure `(V, W, C)` with two sorts**, for an alternating map `C : V^(r+1) → W`. In
Mathlib a structure has only one sort. As usual, the elements of the structure are those of the
disjoint union `V ⊕ W`, and there is a predicate for the elements of `V`. The functions have to be
defined for all elements, and so arguments of the wrong sort are replaced by `0`. -/
@[instance_reducible]
def twoSortedStructure {K : Type} {r : ℕ} {V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (C : V [⋀^Fin (r + 1)]→ₗ[K] W) :
    (sortsLang K r).Structure (V ⊕ W) where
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

/-- The theory of all generic alternating maps `C : V^(r+1) → W` for which `W` has infinite
dimension: the set of all sentences that are true in all structures `(V, W, C)` of this kind. The
field `K` will be finite, and then a space has infinite dimension if and only if it is infinite. -/
def infiniteGenericTheory (K : Type) [Field K] (r : ℕ) : (sortsLang K r).Theory :=
  {φ | ∀ (V W : Type) [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (C : V [⋀^Fin (r + 1)]→ₗ[K] W), IsGenericMap C → Infinite W →
      letI := twoSortedStructure C; (V ⊕ W) ⊨ φ}

/-- **Generic alternating maps** (Theorem 7.1 of [P]). Let `F` be a finite field and let `r ≥ 1`. We
consider the generic alternating maps `V^(r+1) → W`. In [P] the number of variables is `k = r + 1`.

1. Let `1 ≤ w < ∞`. The theory of all these maps with `W = F^w` is finitely axiomatizable if and
   only if `r = 1` and `w ≥ 2`, and it is pseudofinite if and only if `r = 1` and `w = 1`.
2. The theory of all these maps for which `W` has infinite dimension is neither finitely
   axiomatizable nor pseudofinite.

For `r = 1` the first part is about the theory of the infinite spaces with `w` alternating bilinear
forms that satisfy (S), that is, about the case `n = w` and `m = 0` of the main theorem.

No clause is true for the trivial reason that there are no such maps. Without them the theory would
contain all sentences. Then it would be finitely axiomatizable and not pseudofinite, and this is the
case only for `r = 1` and `2 ≤ w < ∞`, where such maps exist by the main theorem. -/
theorem theory_of_generic_maps (F : Type) [Field F] [Finite F] (r : ℕ) (hr : 1 ≤ r) :
    (∀ w : ℕ, 1 ≤ w → (FinitelyAxiomatizable (genericTheory F r w) ↔ r = 1 ∧ 2 ≤ w) ∧
      (Pseudofinite (genericTheory F r w) ↔ r = 1 ∧ w = 1)) ∧
    ¬ FinitelyAxiomatizable (infiniteGenericTheory F r) ∧
    ¬ Pseudofinite (infiniteGenericTheory F r) := by
  sorry

end P0128
