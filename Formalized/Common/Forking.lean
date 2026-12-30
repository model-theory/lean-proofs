module

public import Formalized.Common.SameType
public import Mathlib.ModelTheory.Order

/-!
# Dividing, forking and simple theories

The usual definitions, for a formula `φ(x; y)` whose variables are divided into the tuples `x` and
`y`. See K. Tent and M. Ziegler, *A course in model theory*, Sections 7.1 and 7.2. Textbooks work in
a monster model. Here the parameters lie in an arbitrary structure `M`, and new tuples may be taken
from an elementary extension of `M`. This is the same, because a monster model realizes every
situation that occurs in an elementary extension.

* `FirstOrder.Language.SameTypeOver`: two tuples have the same type over a set `C`.
* `FirstOrder.Language.Formula.Divides`: the formula `φ(x; b)` divides over `C`: for some `k` there
  is an infinite sequence of tuples `cᵢ` with the type of `b` over `C` such that no tuple satisfies
  `k` of the formulas `φ(x; cᵢ)`.
* `FirstOrder.Language.Formula.Forks`: the formula `φ(x; b)` forks over `C`: it implies a
  disjunction of finitely many formulas each of which divides over `C`.
* `FirstOrder.Language.TypeDivides`, `FirstOrder.Language.TypeForks`: the type of a tuple `a` over a
  set `B` divides, or forks, over `C`: it contains a formula `φ(x; b)` that does. For forking this
  is the usual definition by compactness: if the whole type implies a finite disjunction, then one
  of its formulas does.
* `FirstOrder.Language.Theory.HasTreeProperty`, `FirstOrder.Language.Theory.IsSimple`: the tree
  property of a formula, and theories in which no formula has it.
* `FirstOrder.Language.Theory.HasTreePropertyTwo`, `FirstOrder.Language.Theory.IsNTP2`: the tree
  property of the second kind, and theories in which no formula has it. See A. Chernikov, *Theories
  without the tree property of the second kind*, Ann. Pure Appl. Logic 165 (2014).
* `FirstOrder.Language.Theory.HasSOPOne`, `FirstOrder.Language.Theory.IsNSOP1`: the property SOP₁,
  and theories in which no formula has it. See M. Džamonja and S. Shelah, *On ◁\*-maximality*, Ann.
  Pure Appl. Logic 125 (2004).

In the definitions of the tree properties and of SOP₁ a condition on infinitely many formulas, that
they are consistent, is replaced by the condition that for any finitely many of them there is a
tuple of the model that satisfies them. By compactness this is the same.
-/

@[expose] public section

universe u v w u₁ u₂

namespace FirstOrder.Language

/-! ### Types over a set -/

section SameTypeOver

variable (L : Language.{u, v}) {α : Type u₁} {β : Type u₂} {M : Type w} [L.Structure M]

/-- The tuples `a` and `b` have the **same type over the set `C`**: they satisfy the same formulas
with parameters from `C`. A formula with parameters from `C` is given as a formula without
parameters whose variables are those of the tuple and one more variable for each element of `C`. -/
def SameTypeOver (C : Set M) (a b : α → M) : Prop :=
  L.SameType (Sum.elim a fun c : C => (c : M)) (Sum.elim b fun c : C => (c : M))

variable {L} {C D : Set M} {a b c : α → M}

theorem SameTypeOver.refl (C : Set M) (a : α → M) : L.SameTypeOver C a a := fun _ => Iff.rfl

theorem SameTypeOver.symm (h : L.SameTypeOver C a b) : L.SameTypeOver C b a := fun φ => (h φ).symm

theorem SameTypeOver.trans (h : L.SameTypeOver C a b) (h' : L.SameTypeOver C b c) :
    L.SameTypeOver C a c := fun φ => (h φ).trans (h' φ)

/-- Tuples with the same type satisfy the same formulas whose parameters are given by a tuple `d` of
elements of `C`. -/
theorem SameTypeOver.realize_iff (h : L.SameTypeOver C a b) (φ : L.Formula (α ⊕ β)) (d : β → M)
    (hd : ∀ i, d i ∈ C) : φ.Realize (Sum.elim a d) ↔ φ.Realize (Sum.elim b d) := by
  have key := h (φ.relabel (Sum.map id fun i => (⟨d i, hd i⟩ : C)))
  rwa [Formula.realize_relabel, Formula.realize_relabel, Sum.elim_comp_map,
    Sum.elim_comp_map] at key

/-- Tuples with the same type over some set satisfy the same formulas without parameters. -/
theorem SameTypeOver.realize_formula_iff (h : L.SameTypeOver C a b) (φ : L.Formula α) :
    φ.Realize a ↔ φ.Realize b := by
  have key := h (φ.relabel Sum.inl)
  simpa [Formula.realize_relabel, Function.comp_def] using key

theorem SameTypeOver.mono (h : L.SameTypeOver C a b) (hD : D ⊆ C) : L.SameTypeOver D a b :=
  fun φ => h.realize_iff φ _ fun i => hD i.2

/-- Over the empty set, two tuples have the same type if and only if they satisfy the same formulas
without parameters. -/
theorem sameTypeOver_empty_iff : L.SameTypeOver (∅ : Set M) a b ↔ L.SameType a b := by
  refine ⟨fun h φ => h.realize_formula_iff φ, fun h φ => ?_⟩
  have key := h (φ.relabel (Sum.elim id fun x : (∅ : Set M) => (x.2 : False).elim))
  have e (f : α → M) : (f ∘ Sum.elim id fun x : (∅ : Set M) => (x.2 : False).elim) =
      Sum.elim f fun x : (∅ : Set M) => (x : M) := by
    funext x
    rcases x with x | x
    · rfl
    · exact (x.2 : False).elim
  rwa [Formula.realize_relabel, Formula.realize_relabel, e, e] at key

end SameTypeOver

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

/-! ### Dividing and forking -/

section Forking

variable {M : Type w} [L.Structure M]

/-- The formula `φ(x; b)` **divides** over the set `C`: for some number `k` there is, in an
elementary extension of `M`, an infinite sequence `c₀, c₁, …` of tuples with the same type as `b`
over `C` such that no tuple satisfies `k` of the formulas `φ(x; cᵢ)`. -/
def Formula.Divides (φ : L.Formula (α ⊕ β)) (b : β → M) (C : Set M) : Prop :=
  ∃ (N : Type (max u v w)) (_ : L.Structure N) (e : M ↪ₑ[L] N) (k : ℕ) (c : ℕ → β → N),
    (∀ i, L.SameTypeOver (e '' C) (c i) (e ∘ b)) ∧
    ∀ s : Finset ℕ, s.card = k → ¬ ∃ a : α → N, ∀ i ∈ s, φ.Realize (Sum.elim a (c i))

/-- The formula `φ(x; b)` **forks** over the set `C`: in an elementary extension of `M` it implies a
disjunction of finitely many formulas `ψ₁(x; d₁), …, ψᵣ(x; dᵣ)` each of which divides over `C`. -/
def Formula.Forks (φ : L.Formula (α ⊕ β)) (b : β → M) (C : Set M) : Prop :=
  ∃ (N : Type (max u v w)) (_ : L.Structure N) (e : M ↪ₑ[L] N) (r : ℕ) (n : Fin r → ℕ)
    (ψ : ∀ l, L.Formula (α ⊕ Fin (n l))) (d : ∀ l, Fin (n l) → N),
    (∀ l, (ψ l).Divides (d l) (e '' C)) ∧
    ∀ a : α → N, φ.Realize (Sum.elim a (e ∘ b)) → ∃ l, (ψ l).Realize (Sum.elim a (d l))

variable (L)

/-- The type of the tuple `a` over the set `B` **divides** over the set `C`: it contains a formula
`φ(x; b)`, where `b` is a finite tuple from `B`, that divides over `C`. -/
def TypeDivides (a : α → M) (B C : Set M) : Prop :=
  ∃ (n : ℕ) (φ : L.Formula (α ⊕ Fin n)) (b : Fin n → M),
    (∀ i, b i ∈ B) ∧ φ.Realize (Sum.elim a b) ∧ φ.Divides b C

/-- The type of the tuple `a` over the set `B` **forks** over the set `C`: it contains a formula
`φ(x; b)`, where `b` is a finite tuple from `B`, that forks over `C`. -/
def TypeForks (a : α → M) (B C : Set M) : Prop :=
  ∃ (n : ℕ) (φ : L.Formula (α ⊕ Fin n)) (b : Fin n → M),
    (∀ i, b i ∈ B) ∧ φ.Realize (Sum.elim a b) ∧ φ.Forks b C

end Forking

/-! ### Tree properties -/

namespace Formula

variable (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M]

/-- The formula `φ(x; y)` has the **tree property** in `M`: there are a number `k` and tuples `bₛ`
for all finite sequences `s` of natural numbers such that no tuple satisfies `k` of the formulas
`φ(x; bₛᵢ)` that belong to the successors `si` of one node `s`, but for every `s` some tuple
satisfies the formulas `φ(x; bₜ)` for all nonempty initial segments `t` of `s`. -/
def HasTreePropertyIn : Prop :=
  ∃ (k : ℕ) (b : List ℕ → β → M),
    (∀ (s : List ℕ) (I : Finset ℕ), I.card = k →
      ¬ ∃ a : α → M, ∀ i ∈ I, φ.Realize (Sum.elim a (b (s ++ [i])))) ∧
    ∀ s : List ℕ, ∃ a : α → M, ∀ t, t <+: s → t ≠ [] → φ.Realize (Sum.elim a (b t))

/-- The formula `φ(x; y)` has the **tree property of the second kind** (TP₂) in `M`: there are a
number `k` and an array of tuples `bᵢⱼ` such that no tuple satisfies `k` of the formulas `φ(x; bᵢⱼ)`
in one row `i`, but for every choice of one formula in each row and every `m` some tuple satisfies
the chosen formulas of the first `m` rows.

In Definition 3.1 of the paper of Chernikov that is cited above, any two formulas of a row are
inconsistent, that is, `k = 2`. This does not change which theories are NTP₂; see the proof of
Lemma 3.2 of that paper. -/
def HasTreePropertyTwoIn : Prop :=
  ∃ (k : ℕ) (b : ℕ → ℕ → β → M),
    (∀ (i : ℕ) (J : Finset ℕ), J.card = k →
      ¬ ∃ a : α → M, ∀ j ∈ J, φ.Realize (Sum.elim a (b i j))) ∧
    ∀ (f : ℕ → ℕ) (m : ℕ), ∃ a : α → M, ∀ i < m, φ.Realize (Sum.elim a (b i (f i)))

/-- The formula `φ(x; y)` has the property **SOP₁** in `M`: there are tuples `bₛ` for all finite
sequences `s` of zeros and ones such that for every `s` some tuple satisfies the formulas `φ(x; bₜ)`
for all initial segments `t` of `s`, but no tuple satisfies both `φ(x; bₜ)` and `φ(x; bₛ₁)` if `t`
extends `s0`. Here `false` stands for zero and `true` for one. -/
def HasSOPOneIn : Prop :=
  ∃ b : List Bool → β → M,
    (∀ s : List Bool, ∃ a : α → M, ∀ t, t <+: s → φ.Realize (Sum.elim a (b t))) ∧
    ∀ s t : List Bool, s ++ [false] <+: t →
      ¬ ∃ a : α → M, φ.Realize (Sum.elim a (b t)) ∧ φ.Realize (Sum.elim a (b (s ++ [true])))

variable {φ M}

/-- An array for TP₂ gives a tree: the node `s i` gets the tuple number `i` of the row number
`length s`. -/
theorem HasTreePropertyTwoIn.hasTreePropertyIn (h : φ.HasTreePropertyTwoIn M) :
    φ.HasTreePropertyIn M := by
  obtain ⟨k, b, hrow, hpath⟩ := h
  refine ⟨k, fun s => b (s.length - 1) (s.getLastD 0), fun s I hI => ?_, fun s => ?_⟩
  · simpa using hrow s.length I hI
  · obtain ⟨a, ha⟩ := hpath (fun i => (s.take (i + 1)).getLastD 0) s.length
    refine ⟨a, fun t hts ht => ?_⟩
    have hlen := hts.length_le
    have hpos := List.length_pos_iff.2 ht
    have key := ha (t.length - 1) (by omega)
    rwa [show t.length - 1 + 1 = t.length by omega, ← List.prefix_iff_eq_take.1 hts] at key

end Formula

namespace Theory

variable (T : L.Theory)

/-- The formula `φ(x; y)` has the tree property in some model of the theory `T`. -/
def HasTreeProperty (φ : L.Formula (α ⊕ β)) : Prop :=
  ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
    φ.HasTreePropertyIn M

/-- The formula `φ(x; y)` has the tree property of the second kind in some model of the theory `T`.
-/
def HasTreePropertyTwo (φ : L.Formula (α ⊕ β)) : Prop :=
  ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
    φ.HasTreePropertyTwoIn M

/-- The formula `φ(x; y)` has the property SOP₁ in some model of the theory `T`. -/
def HasSOPOne (φ : L.Formula (α ⊕ β)) : Prop :=
  ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
    φ.HasSOPOneIn M

/-- The theory `T` is **simple**: no formula `φ(x; y)` in finitely many variables has the tree
property. -/
def IsSimple : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), ¬ T.HasTreeProperty φ

/-- The theory `T` is **NTP₂**: no formula `φ(x; y)` in finitely many variables has the tree
property of the second kind. -/
def IsNTP2 : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), ¬ T.HasTreePropertyTwo φ

/-- The theory `T` is **NSOP₁**: no formula `φ(x; y)` in finitely many variables has the property
SOP₁. -/
def IsNSOP1 : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), ¬ T.HasSOPOne φ

variable {T} {φ : L.Formula (α ⊕ β)}

theorem HasTreePropertyTwo.hasTreeProperty (h : T.HasTreePropertyTwo φ) : T.HasTreeProperty φ :=
  let ⟨M, h₁, h₂, h₃, h₄⟩ := h
  ⟨M, h₁, h₂, h₃, h₄.hasTreePropertyIn⟩

/-- A simple theory is NTP₂. -/
theorem IsSimple.isNTP2 (h : T.IsSimple) : T.IsNTP2 := fun m n φ hφ => h m n φ hφ.hasTreeProperty

end Theory

/-! ### First properties of forking -/

section Lemmas

variable {M : Type w} [L.Structure M] {C : Set M}

/-- A formula that divides also divides when it is considered in the elementary extension that
contains the sequence. -/
theorem Formula.Divides.exists_elementaryEmbedding {φ : L.Formula (α ⊕ β)} {b : β → M}
    (h : φ.Divides b C) : ∃ (N : Type (max u v w)) (_ : L.Structure N) (e : M ↪ₑ[L] N),
      φ.Divides (e ∘ b) (e '' C) := by
  obtain ⟨N, _, e, k, c, hc, hk⟩ := h
  have hid : (ElementaryEmbedding.refl L N : N → N) = id := funext ElementaryEmbedding.refl_apply
  refine ⟨N, inferInstance, e, N, inferInstance, ElementaryEmbedding.refl L N, k, c, ?_, hk⟩
  rwa [hid, Set.image_id, Function.id_comp]

/-- A formula that divides forks. -/
theorem Formula.Divides.forks {n : ℕ} {φ : L.Formula (α ⊕ Fin n)} {b : Fin n → M}
    (h : φ.Divides b C) : φ.Forks b C := by
  obtain ⟨N, _, e, he⟩ := h.exists_elementaryEmbedding
  exact ⟨N, inferInstance, e, 1, fun _ => n, fun _ => φ, fun _ => e ∘ b, fun _ => he,
    fun a ha => ⟨0, ha⟩⟩

/-- An isomorphism preserves dividing. -/
theorem Formula.Divides.equiv {M' : Type w} [L.Structure M'] {φ : L.Formula (α ⊕ β)} {b : β → M}
    (h : φ.Divides b C) (g : M ≃[L] M') : φ.Divides (g ∘ b) (g '' C) := by
  obtain ⟨N, _, e, k, c, hc, hk⟩ := h
  refine ⟨N, inferInstance, e.comp g.symm.toElementaryEmbedding, k, c, ?_, hk⟩
  simpa [Function.comp_def, Set.image_image] using hc

/-- An isomorphism preserves forking. -/
theorem Formula.Forks.equiv {M' : Type w} [L.Structure M'] {φ : L.Formula (α ⊕ β)} {b : β → M}
    (h : φ.Forks b C) (g : M ≃[L] M') : φ.Forks (g ∘ b) (g '' C) := by
  obtain ⟨N, _, e, r, n, ψ, d, hd, hφ⟩ := h
  refine ⟨N, inferInstance, e.comp g.symm.toElementaryEmbedding, r, n, ψ, d, ?_, ?_⟩
  · simpa [Set.image_image] using hd
  · simpa [Function.comp_def] using hφ

end Lemmas

end FirstOrder.Language
