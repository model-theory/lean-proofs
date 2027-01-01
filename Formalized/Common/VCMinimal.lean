module

public import Mathlib.Data.Set.Card
public import Mathlib.ModelTheory.Definability
public import Mathlib.ModelTheory.Satisfiability
public import Mathlib.Order.BooleanSubalgebra
public import Mathlib.Order.Interval.Set.OrdConnected

/-!
# VC-minimal theories and related notions

The definitions of V. Guingona and M. C. Laskowski, *On VC-minimal theories and variants*, Arch.
Math. Logic 52 (2013). Formulas have no parameters, but their instances may use any.

The paper defines VC-minimality, weak VC-minimality and VC-density for a monster model of a complete
theory. Here these conditions are required in every model of the theory in the universe of the
language. For a complete theory this is the same, by the compactness theorem and the
Löwenheim–Skolem theorem. The proofs are in `Formalized.Common.VCMinimalMonster`: see
`FirstOrder.Language.Theory.IsComplete.isVCMinimal_iff`,
`FirstOrder.Language.Theory.IsComplete.isWeaklyVCMinimal_iff` and
`FirstOrder.Language.Theory.IsComplete.hasVCDensityLE_iff`, and also
`FirstOrder.Language.Theory.IsComplete.isDpMinimal_iff` for dp-minimality.

Convex orderability is a property of structures. In the paper, as here, a theory is convexly
orderable if all its models are. By Proposition 2.3 of the paper, one convexly orderable model of a
complete theory is enough. One linear order has to work for all formulas, so the proof applies the
compactness theorem in a language with a new symbol for the order. This proposition is not
formalized here.

* `FirstOrder.Language.Formula.unarySet`: the instance `φ(M; b)` of a formula `φ(x; y)` in which `x`
  is a single variable, as a subset of the structure `M`.
* `Set.Crosses`: two subsets `A` and `B` of a set are *independent* if none of the four sets
  `A ∩ B`, `A \ B`, `B \ A` and `(A ∪ B)ᶜ` is empty. They are not independent if and only if they
  are nested, are disjoint, or together cover the whole set (`Set.not_crosses_iff`).
* `FirstOrder.Language.Theory.IsVCMinimal`: there is a family of formulas `φ(x; y)`, where `x` is a
  single variable, such that no two instances of formulas of the family are independent, and every
  definable set in one variable is a Boolean combination of such instances.
* `FirstOrder.Language.Theory.IsWeaklyVCMinimal`: every definable set in one variable is a Boolean
  combination of instances of formulas `φ(x; y)` with independence dimension at most one, which
  means that no two instances *of the same formula* are independent.
* `FirstOrder.Language.Theory.HasVCDensityLE`: the formula `φ(x; y)` has VC-density at most `d`:
  there is a constant `K` such that there are at most `K * |B| ^ d` types over `B` in the formula
  `φ` for all finite nonempty sets `B` of tuples. This is stronger than the condition that the
  infimum of the possible exponents is at most `d`, which other authors use.
* `FirstOrder.Language.Theory.HasLowVCDensity`: the VC-density of every formula `φ(x; y)` is at most
  the length of the tuple `x`.
* `FirstOrder.Language.Theory.IsDpMinimal`: there is no pattern of two formulas in a single variable
  as in A. Dolich, J. Goodrick and D. Lippel, *Dp-minimality: basic facts and examples*, Notre Dame
  J. Formal Logic 52 (2011), Definitions 2.1 and 2.2. They, too, require this for all models.
* `FirstOrder.Language.IsConvexlyOrderable`: the structure has a linear order, not necessarily a
  definable one, such that for every formula `φ(x; y)` in which `x` is a single variable there is a
  number `K` for which every instance `φ(M; b)` is a union of at most `K` convex sets.
-/

@[expose] public section

universe u v w

namespace Set

variable {X : Type w}

/-- Two sets are *independent*, or cross each other, if none of the sets `A ∩ B`, `A \ B`, `B \ A`
and `(A ∪ B)ᶜ` is empty. -/
def Crosses (A B : Set X) : Prop :=
  (A ∩ B).Nonempty ∧ (A \ B).Nonempty ∧ (B \ A).Nonempty ∧ (A ∪ B)ᶜ.Nonempty

/-- Two sets do not cross each other if and only if they are disjoint, are nested, or together cover
everything. -/
theorem not_crosses_iff {A B : Set X} :
    ¬ A.Crosses B ↔ Disjoint A B ∨ A ⊆ B ∨ B ⊆ A ∨ A ∪ B = univ := by
  simp only [Crosses, not_and_or, not_nonempty_iff_eq_empty, disjoint_iff_inter_eq_empty,
    sdiff_eq_empty, compl_empty_iff]

theorem Crosses.symm {A B : Set X} (h : A.Crosses B) : B.Crosses A :=
  ⟨inter_comm A B ▸ h.1, h.2.2.1, h.2.1, union_comm A B ▸ h.2.2.2⟩

theorem not_crosses_self (A : Set X) : ¬ A.Crosses A := fun h => by simpa using h.2.1

end Set

namespace FirstOrder.Language

variable {L : Language.{u, v}}

namespace Formula

variable {α β : Type*} {M : Type w} [L.Structure M]

/-- The set `φ(M; b)` of all elements of the structure `M` that satisfy the formula `φ(x; b)`. Here
`x` is a single variable. -/
def unarySet (φ : L.Formula (Fin 1 ⊕ β)) (b : β → M) : Set M := {a | φ.Realize (Sum.elim ![a] b)}

@[simp]
theorem mem_unarySet {φ : L.Formula (Fin 1 ⊕ β)} {b : β → M} {a : M} :
    a ∈ φ.unarySet b ↔ φ.Realize (Sum.elim ![a] b) := Iff.rfl

/-- The type of the tuple `a` over the set `B` in the formula `φ(x; y)`, given by the set of all
tuples `b` in `B` for which `φ(a; b)` is true. -/
def typeOver (φ : L.Formula (α ⊕ β)) (B : Set (β → M)) (a : α → M) : Set (β → M) :=
  {b ∈ B | φ.Realize (Sum.elim a b)}

@[simp]
theorem mem_typeOver {φ : L.Formula (α ⊕ β)} {B : Set (β → M)} {a : α → M} {b : β → M} :
    b ∈ φ.typeOver B a ↔ b ∈ B ∧ φ.Realize (Sum.elim a b) := Iff.rfl

end Formula

namespace Theory

variable (T : L.Theory)

/-- The formula `φ(x; y)` has *independence dimension at most one* in the theory `T`: in every model
of `T`, no two instances of `φ` are independent. -/
def IndependenceDimensionLEOne {n : ℕ} (φ : L.Formula (Fin 1 ⊕ Fin n)) : Prop :=
  ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T] (b c : Fin n → M),
    ¬ (φ.unarySet b).Crosses (φ.unarySet c)

/-- The theory `T` is *VC-minimal*: there is a family `Φ` of formulas `φ(x; y)`, where `x` is a
single variable, such that in every model of `T` no two instances of formulas of `Φ` are
independent, and every definable set in one variable is a Boolean combination of instances of
formulas of `Φ`. -/
def IsVCMinimal : Prop :=
  ∃ Φ : Set (Σ n : ℕ, L.Formula (Fin 1 ⊕ Fin n)),
    ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T],
      (∀ φ ∈ Φ, ∀ ψ ∈ Φ, ∀ (b : Fin φ.1 → M) (c : Fin ψ.1 → M),
        ¬ (φ.2.unarySet b).Crosses (ψ.2.unarySet c)) ∧
      ∀ D : Set M, (Set.univ : Set M).Definable₁ L D →
        D ∈ BooleanSubalgebra.closure {A | ∃ φ ∈ Φ, ∃ b : Fin φ.1 → M, A = φ.2.unarySet b}

/-- The theory `T` is *weakly VC-minimal*: in every model of `T`, every definable set in one
variable is a Boolean combination of instances of formulas with independence dimension at most one.
-/
def IsWeaklyVCMinimal : Prop :=
  ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T] (D : Set M),
    (Set.univ : Set M).Definable₁ L D →
      D ∈ BooleanSubalgebra.closure {A | ∃ (n : ℕ) (φ : L.Formula (Fin 1 ⊕ Fin n)),
        T.IndependenceDimensionLEOne φ ∧ ∃ b : Fin n → M, A = φ.unarySet b}

/-- The formula `φ(x; y)` has *VC-density at most `d`* in the theory `T`: there is a constant `K`
such that in every model of `T` there are at most `K * |B| ^ d` types over `B` in the formula `φ`,
for every finite nonempty set `B` of tuples. All types over a finite set in one formula are realized
in the model. The empty set is left out because there is one type over it, but `|∅| ^ d = 0` for
`d ≥ 1`.

Here the constant `K` belongs to the exponent `d` itself. This is stronger than the condition that
the infimum of the possible exponents is at most `d`, which other authors use. -/
def HasVCDensityLE {α β : Type} (φ : L.Formula (α ⊕ β)) (d : ℕ) : Prop :=
  ∃ K : ℕ, ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T] (B : Finset (β → M)),
    B.Nonempty → (Set.range (φ.typeOver (M := M) B)).ncard ≤ K * B.card ^ d

/-- The theory `T` has *low VC-density*: the VC-density of every formula `φ(x; y)` is at most the
length of the tuple `x`. -/
def HasLowVCDensity : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), T.HasVCDensityLE φ m

/-- The theory `T` is *dp-minimal*: there are no formulas `φ(x; y)` and `ψ(x; z)`, where `x` is a
single variable, and no tuples `bᵢ` and `cⱼ` in a model of `T` such that for all `i` and `j` some
element satisfies `φ(x; bₖ)` exactly for `k = i` and `ψ(x; cₗ)` exactly for `l = j`. -/
def IsDpMinimal : Prop :=
  ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T] (m n : ℕ)
    (φ : L.Formula (Fin 1 ⊕ Fin m)) (ψ : L.Formula (Fin 1 ⊕ Fin n))
    (b : ℕ → Fin m → M) (c : ℕ → Fin n → M),
    ¬ ∀ i j, ∃ a : M, (∀ k, a ∈ φ.unarySet (b k) ↔ k = i) ∧ ∀ l, a ∈ ψ.unarySet (c l) ↔ l = j

/-- A VC-minimal theory is weakly VC-minimal. -/
theorem IsVCMinimal.isWeaklyVCMinimal {T : L.Theory} (h : T.IsVCMinimal) :
    T.IsWeaklyVCMinimal := by
  obtain ⟨Φ, hΦ⟩ := h
  intro M _ _ _ D hD
  refine BooleanSubalgebra.closure_mono ?_ ((hΦ M).2 D hD)
  rintro A ⟨φ, hφ, b, rfl⟩
  exact ⟨φ.1, φ.2, fun N _ _ _ => (hΦ N).1 φ hφ φ hφ, b, rfl⟩

end Theory

/-- The structure `M` is *convexly orderable*: it has a linear order, not necessarily a definable
one, such that for every formula `φ(x; y)` in which `x` is a single variable there is a number `K`
for which every instance `φ(M; b)` is a union of at most `K` convex sets. -/
def IsConvexlyOrderable (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  ∃ _ : LinearOrder M, ∀ (n : ℕ) (φ : L.Formula (Fin 1 ⊕ Fin n)), ∃ K : ℕ, ∀ b : Fin n → M,
    ∃ 𝒞 : Finset (Set M), 𝒞.card ≤ K ∧ (∀ C ∈ 𝒞, C.OrdConnected) ∧ φ.unarySet b = ⋃ C ∈ 𝒞, C

/-- The theory `T` is *convexly orderable* if all its models are. -/
def Theory.IsConvexlyOrderable (T : L.Theory) : Prop :=
  ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T], L.IsConvexlyOrderable M

end FirstOrder.Language
