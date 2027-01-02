module

public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Mathlib.ModelTheory.Types
public import Mathlib.SetTheory.Cardinal.HasCardinalLT

/-!
# Stable fields of finite generic weight

Conjecture 0.3 of K. Krupiński and A. Pillay, *On stable fields and weight* (arXiv:0909.5623).
An infinite stable field is separably closed if its generic type has finite weight. In
characteristic zero it is then algebraically closed. The language may have extra symbols.

The proof adapts Theorem 1 of *Generic weight and cohomological dimension of stable fields in
characteristic zero*, from the project of G. Conant, J. Freitag, C. Terry, J. Ye, C.-M. Tran
and E. Walsberg. It uses the finite-weight assumption in every characteristic. In positive
characteristic G. Conant, J. Freitag, C. Terry and J. Ye prove separable closedness without this
assumption in *Progress on the stable fields conjecture* (arXiv:2611.31356), Theorem 1.1.

We use the full language for stability, definability and forking. A map `φ : Language.ring →ᴸ L`
with `φ.IsExpansionOn K` and `FirstOrder.Ring.CompatibleRing K` interprets the ring symbols by the
field operations. The notation `k ↪ₑ[L] K` means an elementary embedding. The conclusions
`IsSepClosed` and `IsAlgClosed` mean that every separable polynomial, respectively every
polynomial, splits over the given field.
-/

@[expose] public section

open Cardinal FirstOrder FirstOrder.Language

namespace FirstOrder.Language

/-! ### Stability

See E. Casanovas, *Stable and simple theories*, Definition 2.7, Proposition 2.10 and
Definition 2.21. These four definitions are from PaperLib, ModelTheory/Classification/Stability.
A formula on `α ⊕ β` has two blocks of variables. The term `Sum.elim a b` joins two tuples.
-/

universe u v u₁ u₂ w

namespace Formula

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}
variable (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M]

/-- A partitioned formula `φ(x; y)` has the infinite order property in `M` if there exist infinite
sequences `(aᵢ)_{i ∈ ℕ}` and `(bⱼ)_{j ∈ ℕ}` in `M` such that `M ⊨ φ(aᵢ; bⱼ)` iff `i < j`. -/
def HasOrderPropertyIn : Prop :=
  ∃ (a : ℕ → α → M) (b : ℕ → β → M), ∀ i j : ℕ, φ.Realize (Sum.elim (a i) (b j)) ↔ i < j

end Formula

namespace Theory

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

/-- Some model of the theory has this order pattern. By Löwenheim–Skolem one can take the model
in the indicated universe. -/
def HasOrderProperty (T : L.Theory) (φ : L.Formula (α ⊕ β)) : Prop :=
  ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
    φ.HasOrderPropertyIn M

/-- A formula is stable over the theory if it has no such pattern. -/
def IsStableFormula (T : L.Theory) (φ : L.Formula (α ⊕ β)) : Prop := ¬ T.HasOrderProperty φ

/-- A theory is stable if every partitioned formula in finitely many variables is stable. -/
def IsStable (T : L.Theory) : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), T.IsStableFormula φ

end Theory

end FirstOrder.Language

/-! ### Monster models

See R. Mennuni, *(Yet) a(nother) course in model theory*, Definition 4.4.3, Proposition 4.4.5
and §4.6. The definition of saturation is from TauCeti, ModelTheory/Saturation/Basic.
-/

universe u v w w' u₁ u₂

namespace FirstOrder.Language

/-- Every complete one-type over fewer than `κ` parameters is realized in the structure.
The language `L[[ι]]` names each parameter in the family `a` by a constant. -/
structure IsSaturated (L : Language) (κ : Cardinal.{w}) (M : Type*) [L.Structure M] : Prop where
  /-- Realization of the type `p` over the parameters `a`. -/
  realize {ι : Type w} (a : ι → M) (ha : Cardinal.mk ι < κ) :
    letI : (constantsOn ι).Structure M := constantsOn.structure a
    ∀ p : (L[[ι]].completeTheory M).CompleteType Unit, ∃ hM : Nonempty M,
      letI := hM
      p ∈ (L[[ι]].completeTheory M).realizedTypes M Unit

/-- The `L`-structure `𝕄` is a **`κ`-monster model**: it is `κ`-saturated and strongly
`κ`-homogeneous. -/
structure IsMonster (L : Language.{u, v}) (κ : Cardinal.{w}) (𝕄 : Type w) [L.Structure 𝕄] :
    Prop where
  /-- Every complete type in one variable over fewer than `κ` parameters is realized. -/
  isSaturated : L.IsSaturated κ 𝕄
  /-- Two families that satisfy the same formulas and are indexed by a type with fewer than `κ`
  elements are conjugate under an automorphism. -/
  exists_equiv {ι : Type w} (a b : ι → 𝕄) (hι : #ι < κ)
    (hab : ∀ φ : L.Formula ι, φ.Realize a ↔ φ.Realize b) : ∃ σ : 𝕄 ≃[L] 𝕄, ∀ i, σ (a i) = b i

/-- The cardinal `κ` is regular and uncountable. -/
class RegularUncountable (κ : Cardinal.{w}) : Prop where
  isRegular : κ.IsRegular
  aleph0_lt : ℵ₀ < κ

/-- The type `γ` has **fewer than `κ` elements**. The two may live in different universes. -/
class SmallerThan (κ : Cardinal.{w}) (γ : Type u₁) : Prop where
  hasCardinalLT : HasCardinalLT γ κ

/-- A monster model for a cardinal `κ` larger than the cardinality of its language. -/
class BigMonster (L : Language.{u, v}) (κ : outParam Cardinal.{w}) (𝕄 : Type w) [L.Structure 𝕄] :
    Prop where
  isMonster : L.IsMonster κ 𝕄
  card_lt : lift.{w} L.card < lift.{max u v} κ

/-! ### Types and forking

See K. Tent and M. Ziegler, *A Course in Model Theory*, §§7.1–7.2. We allow elementary
extensions for the witnesses to dividing and forking.
-/

section

variable {L : Language.{u, v}} {ι ι' : Type*} {M N P : Type*} [L.Structure M] [L.Structure N]
  [L.Structure P]

variable (L) in
/-- Two tuples have the same type if they satisfy the same formulas. -/
def SameType (a : ι → M) (b : ι → N) : Prop :=
  ∀ φ : L.Formula ι, φ.Realize a ↔ φ.Realize b

end

variable (L : Language.{u, v}) {α : Type u₁} {β : Type u₂} {M : Type w} [L.Structure M]

/-- The tuples have the same type with a variable naming each member of `C`. -/
def SameTypeOver (C : Set M) (a b : α → M) : Prop :=
  L.SameType (Sum.elim a fun c : C => (c : M)) (Sum.elim b fun c : C => (c : M))

variable {L}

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

/-! ### Independent families

The weight witnesses of Krupiński and Pillay, Definition 0.1, form an independent family over
the extension base. A tuple is represented by the set of its entries.
-/

variable {𝕄 : Type w} [L.Structure 𝕄]

variable (L 𝕄) in
/-- A test on formulas with parameters over a given base. We will use forking. -/
abbrev SmallnessNotion : Type (max u v w) :=
  Set 𝕄 → ∀ ⦃n m : ℕ⦄, L.Formula (Fin n ⊕ Fin m) → (Fin m → 𝕄) → Prop

variable {J : SmallnessNotion L 𝕄}

variable (J) in
/-- No formula over `C ∪ B` true of a tuple from `A` passes the test `J` over `C`. -/
def IndepOf (C A B : Set 𝕄) : Prop :=
  ∀ ⦃n m : ℕ⦄ (φ : L.Formula (Fin n ⊕ Fin m)) (a : Fin n → 𝕄) (b : Fin m → 𝕄),
    (∀ i, a i ∈ A) → (∀ i, b i ∈ C ∪ B) → φ.Realize (Sum.elim a b) → ¬ J C φ b

variable (L 𝕄) in
/-- A formula with parameters is small in this sense over `C` if it forks over `C`. -/
def forkSmall : SmallnessNotion L 𝕄 := fun C _ _ φ b => φ.Forks b C

variable (L) in
/-- `A` and `B` are **independent over `C` in the sense of nonforking**: the type of `A` over
`C ∪ B` does not fork over `C`. -/
abbrev ForkIndep (C A B : Set 𝕄) : Prop := IndepOf (forkSmall L 𝕄) C A B

variable {ι : Type u₁}

variable (L) in
/-- The family `uᵢ` is **independent over `C`**: for disjoint sets `s` and `t` of indices the union
of the `uᵢ` with `i ∈ s` is independent over `C` from the union of the `uᵢ` with `i ∈ t`. -/
def IndepFam (C : Set 𝕄) (u : ι → Set 𝕄) : Prop :=
  -- Spell out the two projections to keep the same set order across imports.
  ∀ s t : Set ι, @Disjoint (Set ι) ConditionallyCompletePartialOrderSup.toPartialOrder
    HeytingAlgebra.toOrderBot s t → L.ForkIndep C (⋃ i ∈ s, u i) (⋃ i ∈ t, u i)

end FirstOrder.Language

namespace P0037

/-! ### The generic type and its weight

Krupiński and Pillay, Definitions 0.1–0.2. For a generic of the additive group we use the
finite-cover criterion. In the weight test we take the final forking over the larger base
`B`, as on page 1 of the characteristic-zero manuscript. Adjoining finitely many parameters
from `B` to each tuple gives the same supremum with the original base of Definition 0.1.
-/

/-- Finitely many translates cover the group. -/
def Syndetic {K : Type w} [Add K] (D : Set K) : Prop :=
  ∃ s : Finset K, ∀ x : K, ∃ t ∈ s, x + t ∈ D

/-- Every formula in the type over the given parameters defines a generic set. -/
def FormulaGeneric (L : Language.{u, v}) {K : Type w} [Add K] [L.Structure K]
    (C : Set K) (x : K) : Prop :=
  ∀ D : Set K, C.Definable₁ L D → x ∈ D → Syndetic D

variable {L : Language.{u, v}}

section

variable {K : Type w} [L.Structure K] {κ : Cardinal.{w}}

variable (L κ) in
/-- The cardinalities of small independent families of finite tuples over a nonforking
extension base, each tuple forking with a fixed realization. -/
def weightSpectrum (C A : Set K) : Set Cardinal.{w} :=
  {μ | ∃ B : Set K, SmallerThan κ B ∧ C ⊆ B ∧ L.ForkIndep C A B ∧
    ∃ (ι : Type w) (b : ι → Set K), SmallerThan κ ι ∧ #ι = μ ∧ (∀ i, (b i).Finite) ∧
      L.IndepFam B b ∧ ∀ i, ¬ L.ForkIndep B A (b i)}

variable (L κ) in
/-- The weight of the type of a tuple with entries `A` over `C`. Conjugating the family
and base allows the chosen realization to stay fixed. -/
noncomputable def typeWeight (C A : Set K) : Cardinal.{w} :=
  sSup (weightSpectrum L κ C A)

variable (L κ) in
/-- A uniform finite bound for preweight over all small nonforking extensions of a type. -/
def FiniteWeight (C A : Set K) : Prop :=
  ∃ d : ℕ, ∀ B : Set K, SmallerThan κ B → C ⊆ B → L.ForkIndep C A B →
    ∀ n : ℕ, ∀ b : Fin n → Set K, (∀ i, (b i).Finite) → L.IndepFam B b →
      (∀ i, ¬ L.ForkIndep B A (b i)) → n ≤ d

end

/-- The weight of the generic type of a field. In a monster model of an infinite stable
field this supremum is over a singleton. -/
noncomputable def fieldWeight (L : Language.{u, v}) (κ : Cardinal.{w}) (K : Type w)
    [Field K] [L.Structure K] : Cardinal.{w} :=
  sSup {μ | ∃ x : K, FormulaGeneric L ∅ x ∧ typeWeight L κ ∅ {x} = μ}

/-- Finite weight of the additive generic for a field not assumed to be saturated.
The type and the forking witnesses are taken in an elementary monster extension. -/
def HasFiniteWeightGeneric (φ : Language.ring →ᴸ L) (k : Type w') [L.Structure k] : Prop :=
  ∃ (K : Type w) (_ : Field K) (_ : FirstOrder.Ring.CompatibleRing K) (_ : L.Structure K)
    (_ : φ.IsExpansionOn K) (_ : k ↪ₑ[L] K) (κ : Cardinal.{w})
    (_ : BigMonster L κ K) (_ : RegularUncountable κ)
    (C : Set K) (_ : SmallerThan κ C) (a : K), FormulaGeneric L C a ∧ FiniteWeight L κ C {a}

namespace Statement

variable {K : Type w} [Field K] [L.Structure K] {κ : Cardinal.{w}}
  [BigMonster L κ K] [RegularUncountable κ] [Infinite K]

/-- Conjecture 0.3 in a monster model, with the cardinal weight of the generic type. -/
theorem answer_weight [FirstOrder.Ring.CompatibleRing K] (φ : Language.ring →ᴸ L)
    [φ.IsExpansionOn K] (ht : (L.completeTheory K).IsStable)
    (hw : fieldWeight L κ K < ℵ₀) : IsSepClosed K := by
  sorry

variable {k : Type w'} [Field k] [L.Structure k] [FirstOrder.Ring.CompatibleRing k] [Infinite k]

/-- Conjecture 0.3 for any infinite stable field in an expansion of the language of rings. -/
theorem answer_small (φ : Language.ring →ᴸ L) [φ.IsExpansionOn k]
    (ht : (L.completeTheory k).IsStable) (hw : HasFiniteWeightGeneric φ k) :
    IsSepClosed k := by
  sorry

/-- Theorem 1 for one-sorted expansions of fields of characteristic zero. -/
theorem answer_small_charZero [CharZero k] (φ : Language.ring →ᴸ L) [φ.IsExpansionOn k]
    (ht : (L.completeTheory k).IsStable) (hw : HasFiniteWeightGeneric φ k) :
    IsAlgClosed k := by
  sorry

end Statement

end P0037
