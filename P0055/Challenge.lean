module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.GroupTheory.Coset.Defs
public import Mathlib.ModelTheory.Types
public import Mathlib.Order.CompletePartialOrder

/-!
# A definably amenable NIP group that is not an extension of an fsg group by a dfg group

A group that is definable in a structure is *definably amenable* if there is a finitely additive
probability measure on its definable subsets that is invariant under left translation. In NIP
theories there are two extreme kinds of such groups. A *dfg group* has a global type all of whose
left translates are definable over one small model, and an *fsg group* has a global type all of
whose left translates are finitely satisfiable in one small model. For example, in the theory of the
ordered field of real numbers the additive group is a dfg group, and the circle is an fsg group.
A. Pillay and N. Yao, *On minimal flows, definably amenable groups, and o-minimality*, Adv. Math.
290 (2016), arXiv:1504.00875v1, asked for a structure theorem for definably amenable groups in
distal theories, which are special NIP theories, and as an example, whether every such group is an
extension of an fsg group by a dfg group (Question 1.19). N. Yao and Z. Zhang, *On definable
f-generic groups and minimal flows in p-adically closed fields*, arXiv:2310.20110v1, state this for
all NIP theories, as a conjecture of Pillay and Yao (Conjecture 1.9):

*Any definably amenable NIP group is an extension of an fsg group by a dfg group.*

This says: if a group `X` is definable in a monster model of an NIP theory and definably amenable,
then it has a definable normal subgroup `H` such that `H` is a dfg group and `X/H` is an fsg group.
This would reduce questions on definably amenable groups to the two extreme kinds. The conjecture is
true for all definably connected groups that are definable in o-minimal expansions of real closed
fields (A. Conversano and A. Pillay, arXiv:1101.5705v1), and for all groups that are definable in
p-adically closed fields (A. Pillay, N. Yao and Z. Zhang, arXiv:2601.20565v2, Theorem 8.8; for
abelian groups W. Johnson and N. Yao, arXiv:2206.14364v2, Theorem 1.1).

In general the answer is no: the conjecture is false, even for abelian groups and in distal
theories. The counterexample is the structure `(ℚ², +, <, C)` of the paper whose results are stated
here, https://model-theory.github.io/papers/P0055/. Its set consists of all pairs of rational
numbers, with the usual addition. There are two embeddings of this group, one into the real line and
one into the circle `ℝ/ℤ`, given by the two homomorphisms

`λ(r, s) = r + s √2` and `μ(r, s) = r √2 + s √3`

from `ℚ²` to `ℝ`. The linear order `<` comes from the order of the line, and the cyclic order `C`
comes from that of the circle.

* `P0055.isDistal_and_hasDpRank_two`: the theory of this structure is distal, in particular it is
  NIP, and it has dp-rank `2`.
* `P0055.expansion_group_without_dfg_fsg_subgroups`: consider the additive group of a monster model
  of the theory of this structure, or of the theory of any expansion of it. This group is definably
  amenable, but no definable subgroup except for the trivial one is a dfg group or an fsg group.
* `P0055.not_forall_exists_dfg_subgroup_fsg_quotient`: the conjecture is false.
* `P0055.not_forall_isDistal_exists_dfg_subgroup_fsg_quotient`: it is also false for distal
  theories.
* `P0055.exists_abelian_group_without_dfg_fsg_subgroups`: the counterexample in the form of an
  existence statement. It follows from the first two theorems and can be read without them.

## Conventions

* *Monster models.* As in the papers, the groups are definable in a monster model `U`, that is, in a
  `κ`-saturated and strongly `κ`-homogeneous model of a complete theory, for a cardinal `κ`. *Small*
  means: with fewer than `κ` elements. The conventions about `κ` differ. The theorems hold for every
  uncountable `κ` that is larger than the language, so they do not depend on the conventions. Yao
  and Zhang call a set small if it has fewer elements than `U`. For a saturated model `U` this is
  the case in which `κ` is the number of its elements, and the second theorem covers it.
* `Fin n` is the set `{0, …, n - 1}`, and `a : Fin n → U` is an `n`-tuple of elements of `U`.
* `φ(x; y)` is a first-order formula whose free variables are divided into two tuples `x` and `y`.
  In Lean it is a formula with the variables `α ⊕ β`, where `α` is the index set of `x` and `β` is
  that of `y`. For tuples `a` and `b` the condition `φ.Realize (Sum.elim a b)` says that `φ(a; b)`
  is true.
* `A.Definable L S` says that the set `S` of tuples is definable by a formula of the language `L`
  with parameters from the set `A`. So `(univ : Set U).Definable L S` says that `S` is definable
  with arbitrary parameters from `U`.
* A group in `U` is a set `X` of `n`-tuples together with a group structure. If `S` is a subset of
  `X`, then `Subtype.val '' S` is `S` as a set of `n`-tuples. `(g * ·) '' S` is the set `gS`.
  `H : Subgroup X` is a subgroup, and `H ≠ ⊥` says that it is not the trivial subgroup `{1}`.
* `X ⧸ H` is the set of the cosets `xH`, and `((x : X) : X ⧸ H)` is the coset `xH`. For a set `S` of
  cosets, `QuotientGroup.mk ⁻¹' S` is the set of all `x` such that `xH` belongs to `S`.
* The structures on a set `M` for a language `L` are the instances of `L.Structure M`. The value of
  a function symbol `f` of `L` at a tuple `x` is `Structure.funMap f x`. The pair of `a` and `b` is
  `![a, b]`. `L.completeTheory M` is the set of all sentences that are true in `M`.
* The left translate `gp` of a type `p` by an element `g` of the group consists of all formulas
  `φ(x)` such that `φ(gx)` belongs to `p`.
* If all left translates of a type are definable over `M₀`, or finitely satisfiable in `M₀`, then
  this is also true for every elementary substructure that contains `M₀`. So `M₀` need not contain
  the parameters with which the group is defined.
* `T.IsComplete` says that `T` has a model and that every sentence or its negation follows from `T`;
  `U ⊨ T` says that `U` is a model of `T`. `L.Symbols` is the set of the symbols of the language
  `L`, and `L.card` is their number. `#M₀` is the number of the elements of `M₀`, and `ℵ₀ < κ` says
  that `κ` is uncountable. `L.ElementarySubstructure U` consists of the elementary substructures of
  `U`, and `U ≃[L] U` of the automorphisms.
* The letters and numbers in `Language.{u, v}`, `Cardinal.{u}` and `Type u` are bounds of Lean for
  the size of the languages and of the models. The second theorem holds for all `u`. In the theorems
  on the conjecture the bounds are the smallest ones. A counterexample within these bounds is a
  counterexample to the conjecture without them.
-/

@[expose] public section

open Cardinal FirstOrder FirstOrder.Language Set

namespace FirstOrder.Language

/-! ### NIP theories -/

section

universe u v u₁ u₂ w

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

/-- There are `n` tuples `b₁, …, bₙ` in `M` such that for every set `I` of indices some tuple `a`
satisfies `φ(a; bᵢ)` for the indices `i ∈ I` and for no others. -/
def Formula.HasIndependencePropertyAt (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M]
    (n : ℕ) : Prop :=
  ∃ b : Fin n → β → M, ∀ I : Set (Fin n), ∃ a : α → M, ∀ i, φ.Realize (Sum.elim a (b i)) ↔ i ∈ I

/-- The formula `φ(x; y)` has the **independence property** in the theory `T`: for every `n` there
are tuples `b₁, …, bₙ` in some model of `T` such that every set of indices has the form
`{i | φ(a; bᵢ)}` for some tuple `a`. (P. Simon, *A guide to NIP theories*, author's version of 2015,
Definition 2.1 and Remark 2.3, with `x` and `y` exchanged. This makes no difference, by Lemma 2.5
there.) `Type (max u v u₁ u₂)` is a bound of Lean for the size of the models. By the theorem of
Löwenheim and Skolem it is no restriction. -/
def Theory.HasIndependenceProperty (T : L.Theory) (φ : L.Formula (α ⊕ β)) : Prop :=
  ∀ n : ℕ, ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
    φ.HasIndependencePropertyAt M n

/-- The theory `T` is **NIP**: no formula `φ(x; y)` in finitely many variables has the independence
property in `T`. (Simon, Definition 2.10.) -/
def Theory.IsNIP (T : L.Theory) : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), ¬ T.HasIndependenceProperty φ

end

/-! ### Distal theories and the dp-rank -/

section

universe u v w u₁ u₃

/-- The sequence of the tuples `a i`, for `i` in a linear order `I`, is **indiscernible** over the
set `A`: for all `i₁ < … < iₙ` and `j₁ < … < jₙ` the tuples `(a i₁, …, a iₙ)` and `(a j₁, …, a jₙ)`
satisfy the same formulas with parameters from `A`. (Here `L[[A]]` is the language `L` with a new
constant for each element of `A`.) -/
def IsIndiscernibleSeq (L : Language.{u, v}) {M : Type w} [L.Structure M] (A : Set M)
    {I : Type u₃} [LinearOrder I] {α : Type u₁} (a : I → α → M) : Prop :=
  ∀ (n : ℕ) (f g : Fin n → I), StrictMono f → StrictMono g →
    ∀ (ψ : L[[A]].Formula (Fin n × α)),
      ψ.Realize (fun p ↦ a (f p.1) p.2) ↔ ψ.Realize (fun p ↦ a (g p.1) p.2)

variable {L : Language.{u, v}}

/-- The theory `T` is **distal**: it is NIP, and it has the following property. Let `I₁` and `I₂` be
nonempty sequences of tuples without first and last elements, let `b` be a tuple, and let `B` be a
set. If `I₁ + I₂` is indiscernible over `B`, and if `I₁ + b + I₂` is indiscernible over the empty
set, then `I₁ + b + I₂` is indiscernible over `B`. Here `I₁ + b + I₂` is the sequence that consists
of `I₁`, the tuple `b` and `I₂`, in this order.

This is the characterization of distal theories in P. Simon, *Distal and non-distal NIP theories*,
Ann. Pure Appl. Logic 164 (2013), arXiv:1103.2239v2, Lemma 2.7. In Lean, `I₁ + b + I₂` is one
sequence `a` that is indexed by a linear order `J`. The tuple `b` has the index `j₀`, and `I₁` and
`I₂` consist of the tuples with the indices below and above `j₀`. The sequences are in an arbitrary
model `M` of `T`. That `M` is in `Type (max u v)` and `J` in `Type` is no restriction, because by
the theorem of Löwenheim and Skolem it is enough to consider countable orders `J` and models that
are not larger than the set of the formulas. -/
def Theory.IsDistal (T : L.Theory) : Prop :=
  T.IsNIP ∧ ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T] (J : Type) [LinearOrder J]
    (j₀ : J) [Nonempty (Iio j₀)] [NoMinOrder (Iio j₀)] [NoMaxOrder (Iio j₀)]
    [Nonempty (Ioi j₀)] [NoMinOrder (Ioi j₀)] [NoMaxOrder (Ioi j₀)]
    (n : ℕ) (a : J → Fin n → M) (B : Set M),
      L.IsIndiscernibleSeq B (fun j : {j // j ≠ j₀} => a j) → L.IsIndiscernibleSeq ∅ a →
        L.IsIndiscernibleSeq B a

variable (L) in
/-- The structure `M` contains an **ICT-pattern of depth `k`**: there are formulas
`φ₁(x; y₁), …, φₖ(x; yₖ)`, where `x` is a single variable, and tuples `b i j` in `M`, for `i ≤ k`
and `j < ω`, such that for every function `η` from `{1, …, k}` to `ω` there is an element `a` with
the following property: `φᵢ(a; b i j)` is true if and only if `j = η i`. -/
def HasIctPattern (M : Type w) [L.Structure M] (k : ℕ) : Prop :=
  ∃ (m : Fin k → ℕ) (φ : ∀ i, L.Formula (Fin 1 ⊕ Fin (m i))) (b : ∀ i, ℕ → Fin (m i) → M),
    ∀ η : Fin k → ℕ, ∃ a : Fin 1 → M, ∀ i j, (φ i).Realize (Sum.elim a (b i j)) ↔ j = η i

/-- The theory `T` has **dp-rank at least `k`**: some model of `T` contains an ICT-pattern of depth
`k`. (I. Kaplan, A. Onshuus and A. Usvyatsov, *Additivity of the dp-rank*, Trans. Amer. Math. Soc.
365 (2013), arXiv:1109.1601v2, Definition 2.4, Lemma 2.5 and the text before Proposition 2.6. There
the pattern is in a monster model. This is the same, because a monster model of a complete theory
contains all patterns that exist in other models.) -/
def Theory.DpRankGE (T : L.Theory) (k : ℕ) : Prop :=
  ∃ (M : Type (max u v)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T), L.HasIctPattern M k

/-- The theory `T` has **dp-rank `k`**: it has dp-rank at least `k`, but not at least `k + 1`. -/
def Theory.HasDpRank (T : L.Theory) (k : ℕ) : Prop := T.DpRankGE k ∧ ¬ T.DpRankGE (k + 1)

end

/-! ### Monster models -/

universe u v w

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

end FirstOrder.Language

namespace P0055

universe u v w

/-! ### Global types -/

/-- The **global types** in `n` variables: the complete types over the structure `U`. This is the
notion of a complete type in Mathlib, for the theory of `U` in the language `L[[univ]]`, which has a
new constant for each element of `U`. -/
abbrev GlobalCompleteType (L : Language.{u, v}) (U : Type w) [L.Structure U] (n : ℕ) :=
  (L[[(univ : Set U)]].completeTheory U).CompleteType (Fin n)

/-- The formula `x ∈ S` **belongs to the type** `p`. Here `S ⊆ Uⁿ` is a set that is definable with
parameters from `U`, and the condition says that one of the formulas `ψ` that define `S` is in `p`.
(Then all of them are in `p`, because `p` is a complete type. In Mathlib a type consists of
sentences in which the variables are replaced by new constants, and `Formula.equivSentence ψ` is the
formula `ψ` in this form.) -/
def GlobalCompleteType.Contains {L : Language.{u, v}} {U : Type w} [L.Structure U] {n : ℕ}
    (p : GlobalCompleteType L U n) (S : Set (Fin n → U)) : Prop :=
  ∃ ψ : L[[(univ : Set U)]].Formula (Fin n), S = {x | ψ.Realize x} ∧ Formula.equivSentence ψ ∈ p

/-! ### Definable groups

The definitions are those of Yao and Zhang, Section 1. -/

variable (L : Language.{u, v}) {U : Type w} [L.Structure U] {n : ℕ} {X : Set (Fin n → U)}

/-- The subset `S` of `X ⊆ Uⁿ` is definable with parameters from `U`. -/
def IsDefinableSubset (S : Set X) : Prop :=
  (univ : Set U).Definable L (Subtype.val '' S)

variable (X) [Group X]

/-- The set `X ⊆ Uⁿ` with the given multiplication is a **definable group**: `X` and the graph of
the multiplication, which is the set of all triples `(a, b, ab)`, are definable with parameters from
`U`. In Lean such a triple of `n`-tuples is one tuple `z` with the index set
`(Fin n ⊕ Fin n) ⊕ Fin n`, and its three parts are `z ∘ Sum.inl ∘ Sum.inl`, `z ∘ Sum.inl ∘ Sum.inr`
and `z ∘ Sum.inr`. -/
def IsDefinableGroup : Prop :=
  (univ : Set U).Definable L X ∧
    (univ : Set U).Definable L {z : (Fin n ⊕ Fin n) ⊕ Fin n → U | ∃ a b : X,
      z ∘ Sum.inl ∘ Sum.inl = a ∧ z ∘ Sum.inl ∘ Sum.inr = b ∧ z ∘ Sum.inr = (a * b : X)}

/-- The definable group `X` is **definably amenable**: there is a finitely additive probability
measure `μ` on the definable subsets of `X`, a *Keisler measure*, that is invariant under left
translation. In Lean `μ` also has values for the other subsets, but nothing is said about them. -/
def IsDefinablyAmenable : Prop :=
  ∃ μ : Set X → ℝ, μ univ = 1 ∧ (∀ S, IsDefinableSubset L S → 0 ≤ μ S) ∧
    (∀ S S', IsDefinableSubset L S → IsDefinableSubset L S' → Disjoint S S' →
      μ (S ∪ S') = μ S + μ S') ∧
    ∀ (g : X) (S : Set X), IsDefinableSubset L S → μ ((g * ·) '' S) = μ S

variable {X} (H : Subgroup X) (κ : Cardinal.{w})

/-- The definable subgroup `H` of `X` is a **dfg group** (it has *definable f-generics*): there are
a global type `p` that contains the formula `x ∈ H` and a small elementary substructure `M₀` of `U`
such that for all `g ∈ H` the left translate `gp` is definable over `M₀`. This means that for every
formula `φ(x; y)` without parameters, the set of all tuples `b` such that the formula `φ(gx; b)`
belongs to `p` is definable with parameters from `M₀`. -/
def SubgroupDfg : Prop :=
  ∃ p : GlobalCompleteType L U n, p.Contains (Subtype.val '' (H : Set X)) ∧
    ∃ M₀ : L.ElementarySubstructure U, #M₀ < κ ∧
      ∀ g ∈ H, ∀ (m : ℕ) (φ : L.Formula (Fin n ⊕ Fin m)), (M₀ : Set U).Definable L
        {b : Fin m → U | p.Contains (Subtype.val ''
          {x : X | x ∈ H ∧ φ.Realize (Sum.elim ((g * x : X) : Fin n → U) b)})}

/-- The definable subgroup `H` of `X` is an **fsg group** (it has *finitely satisfiable generics*):
there are a global type `p` that contains the formula `x ∈ H` and a small elementary substructure
`M₀` of `U` such that for all `g ∈ H` the left translate `gp` is finitely satisfiable in `M₀`. This
means that every definable set `S ⊆ X` for which the formula `gx ∈ S` belongs to `p` contains a
tuple of elements of `M₀`. (E. Hrushovski, Y. Peterzil and A. Pillay, *Groups, measures, and the
NIP*, arXiv:math/0607442v1, Definition 4.1.) -/
def SubgroupFsg : Prop :=
  ∃ p : GlobalCompleteType L U n, p.Contains (Subtype.val '' (H : Set X)) ∧
    ∃ M₀ : L.ElementarySubstructure U, #M₀ < κ ∧
      ∀ g ∈ H, ∀ S : Set X, IsDefinableSubset L S →
        p.Contains (Subtype.val '' {x : X | x ∈ H ∧ g * x ∈ S}) →
          ∃ a ∈ S, ∀ i, (a : Fin n → U) i ∈ M₀

/-- The quotient `X/H` by the definable normal subgroup `H` is an **fsg group**. It is a group in
`U^eq`. A global type on `X/H` is given by a global type `p` that contains the formula `x ∈ X`: it
is the type of the coset `xH`. The condition says that for some `p` and some small elementary
substructure `M₀` all left translates of this type are finitely satisfiable in `M₀`: for every
`g ∈ X`, every definable set `S` of cosets for which the formula `gxH ∈ S` belongs to `p` contains a
coset `aH` of a tuple `a` of elements of `M₀`. If `X`, its multiplication and `H` are defined with
parameters from `M₀`, then these cosets are the elements of `X/H` in `M₀^eq`. -/
def QuotientFsg : Prop :=
  ∃ p : GlobalCompleteType L U n, p.Contains X ∧
    ∃ M₀ : L.ElementarySubstructure U, #M₀ < κ ∧
      ∀ (g : X) (S : Set (X ⧸ H)), IsDefinableSubset L (QuotientGroup.mk ⁻¹' S : Set X) →
        p.Contains (Subtype.val '' {x : X | ((g * x : X) : X ⧸ H) ∈ S}) →
          ∃ a : X, (∀ i, (a : Fin n → U) i ∈ M₀) ∧ (a : X ⧸ H) ∈ S

/-! ### The structure -/

/-- The homomorphism `λ(r, s) = r + s √2` from `ℚ²` to the real line. -/
noncomputable def toLine (v : ℚ × ℚ) : ℝ := v.1 + v.2 * √2

/-- The homomorphism `μ(r, s) = r √2 + s √3` from `ℚ²` to the real line. The point of the circle
`ℝ/ℤ` that belongs to `v` is `μ(v) + ℤ`. -/
noncomputable def toCircle (v : ℚ × ℚ) : ℝ := v.1 * √2 + v.2 * √3

/-- The function symbol of the language `P0055.cycLang`. -/
inductive CycFunc : ℕ → Type
  /-- The symbol for the addition. -/
  | add : CycFunc 2

/-- The relation symbols of the language `P0055.cycLang`. -/
inductive CycRel : ℕ → Type
  /-- The symbol for the linear order. -/
  | lt : CycRel 2
  /-- The symbol for the cyclic order. -/
  | cyc : CycRel 3

/-- The language of the structure `(ℚ², +, <, C)`: it has symbols for the addition, for the linear
order `<` and for the cyclic order `C`. -/
def cycLang : Language.{0, 0} := ⟨CycFunc, CycRel⟩

/-- **The structure** `(ℚ², +, <, C)`: the set `ℚ²` with its addition, with the linear order
`λ(v) < λ(w)`, and with the cyclic order `C` that is pulled back from the circle `ℝ/ℤ` along the map
`v ↦ μ(v) + ℤ`. Here `sbtw p q r` says that the points `p`, `q` and `r` of the circle are distinct
and that one meets `q` before `r` on the way around the circle in the positive direction that starts
at `p`. -/
noncomputable instance cycStructure : cycLang.Structure (ℚ × ℚ) where
  funMap := fun {_} f => match f with
    | .add => fun v => v 0 + v 1
  RelMap := fun {_} R => match R with
    | .lt => fun v => toLine (v 0) < toLine (v 1)
    | .cyc => fun v =>
        haveI : Fact ((0 : ℝ) < 1) := ⟨Real.zero_lt_one⟩
        sbtw (toCircle (v 0) : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)) (toCircle (v 1)) (toCircle (v 2))

/-! ### The theorems -/

/-- **The theory of the structure `(ℚ², +, <, C)` is distal**, in particular it is NIP, **and it has
dp-rank `2`.** -/
theorem isDistal_and_hasDpRank_two :
    (cycLang.completeTheory (ℚ × ℚ)).IsDistal ∧ (cycLang.completeTheory (ℚ × ℚ)).HasDpRank 2 := by
  sorry

/-- **The counterexample, for all expansions of the structure.** Let `L` be a language, and let an
`L`-structure on `ℚ²` be given that is an expansion of `(ℚ², +, <, C)`. This means that there is a
map `φ` which assigns to each symbol of `cycLang` a symbol of `L` with the same meaning. Let `κ` be
an uncountable cardinal that is larger than `L`, and let `U` be a `κ`-saturated model of the theory
of this `L`-structure, for example a `κ`-monster model. Then `U` with the symbol for the addition is
an abelian group `X`. It is not trivial, it is definable and definably amenable, and no definable
subgroup `H ≠ {0}` of `X` is a dfg group or an fsg group.

*Definable* means definable in the language `L`, so there may be many definable subgroups. If `φ` is
the identity map of `cycLang`, then `U` is a model of the theory of `(ℚ², +, <, C)` itself. In Lean
the set `X` consists of all tuples of length one, `x.1 0` is the entry of the tuple `x`, and the
group operation of `X` is written as a multiplication. -/
theorem expansion_group_without_dfg_fsg_subgroups {L : Language.{u, u}} [L.Structure (ℚ × ℚ)]
    (φ : cycLang →ᴸ L) [φ.IsExpansionOn (ℚ × ℚ)] {κ : Cardinal.{u}} (hκ : ℵ₀ < κ)
    (hL : L.card < κ) {U : Type u} [L.Structure U] [Nonempty U] [U ⊨ L.completeTheory (ℚ × ℚ)]
    (hU : L.IsSaturated κ U) :
    ∃ (X : Set (Fin 1 → U)) (_ : CommGroup X), X = Set.univ ∧
      (∀ x y : X, (x * y : X).1 0 =
        Structure.funMap (φ.onFunction (CycFunc.add : cycLang.Functions 2)) ![x.1 0, y.1 0]) ∧
      Nontrivial X ∧ IsDefinableGroup L X ∧ IsDefinablyAmenable L X ∧
        ∀ H : Subgroup X, IsDefinableSubset L (H : Set X) → H ≠ ⊥ →
          ¬ SubgroupDfg L H κ ∧ ¬ SubgroupFsg L H κ := by
  sorry

/-- **The conjecture is false**, for every uncountable cardinal `κ`. It says: let `T` be a complete
NIP theory in a language with fewer than `κ` symbols, let `U` be a `κ`-monster model of `T`, and let
`X` be a definable group in `U` that is definably amenable. Then `X` has a definable normal subgroup
`H` such that `H` is a dfg group and the quotient `X/H` is an fsg group. -/
theorem not_forall_exists_dfg_subgroup_fsg_quotient {κ : Cardinal.{0}} (hκ : ℵ₀ < κ) :
    ¬ ∀ (L : Language.{0, 0}) (T : L.Theory), L.card < κ → T.IsComplete → T.IsNIP →
      ∀ (U : Type) [L.Structure U] [Nonempty U] [U ⊨ T], L.IsMonster κ U →
        ∀ (n : ℕ) (X : Set (Fin n → U)) [Group X],
          IsDefinableGroup L X → IsDefinablyAmenable L X →
            ∃ H : Subgroup X, H.Normal ∧ IsDefinableSubset L (H : Set X) ∧
              SubgroupDfg L H κ ∧ QuotientFsg L H κ := by
  sorry

/-- **The conjecture is false for distal theories.** This is the previous theorem with *distal* in
place of *NIP*. Every distal theory is NIP, so this theorem is stronger. It answers the question of
Pillay and Yao. They ask that `H` has a definable global f-generic type. In NIP theories this is the
same as that `H` is a dfg group; see Remark 1.3 of the paper. -/
theorem not_forall_isDistal_exists_dfg_subgroup_fsg_quotient {κ : Cardinal.{0}} (hκ : ℵ₀ < κ) :
    ¬ ∀ (L : Language.{0, 0}) (T : L.Theory), L.card < κ → T.IsComplete → T.IsDistal →
      ∀ (U : Type) [L.Structure U] [Nonempty U] [U ⊨ T], L.IsMonster κ U →
        ∀ (n : ℕ) (X : Set (Fin n → U)) [Group X],
          IsDefinableGroup L X → IsDefinablyAmenable L X →
            ∃ H : Subgroup X, H.Normal ∧ IsDefinableSubset L (H : Set X) ∧
              SubgroupDfg L H κ ∧ QuotientFsg L H κ := by
  sorry

/-- **The counterexample as an existence statement.** There is a complete NIP theory `T` in a
countable language with the following property. Let `κ` be an uncountable cardinal, and let `U` be a
`κ`-saturated model of `T`, for example a `κ`-monster model. Then some definable group `X` in `U` is
abelian, not trivial and definably amenable, and no definable subgroup `H ≠ {1}` of `X` is a dfg
group or an fsg group.

So `X` itself is neither a dfg group nor an fsg group, and it has no subgroup `H` as in the
conjecture: if `H ≠ {1}`, then `H` is not a dfg group, and if `H = {1}`, then `X/H` is `X`. -/
theorem exists_abelian_group_without_dfg_fsg_subgroups :
    ∃ (L : Language.{0, 0}) (T : L.Theory), Countable L.Symbols ∧ T.IsComplete ∧ T.IsNIP ∧
      ∀ κ : Cardinal.{0}, ℵ₀ < κ →
        ∀ (U : Type) [L.Structure U] [Nonempty U] [U ⊨ T], L.IsSaturated κ U →
          ∃ (X : Set (Fin 1 → U)) (_ : CommGroup X),
            Nontrivial X ∧ IsDefinableGroup L X ∧ IsDefinablyAmenable L X ∧
              ∀ H : Subgroup X, IsDefinableSubset L (H : Set X) → H ≠ ⊥ →
                ¬ SubgroupDfg L H κ ∧ ¬ SubgroupFsg L H κ := by
  sorry

end P0055
