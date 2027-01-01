module

public import Formalized.Common.Imaginary
public import Formalized.Common.Monster
public import Mathlib.Logic.Small.Set

/-!
# The canonical base property: definitions

Let `𝕄` be a monster model of a theory `T`. We work in `𝕄^eq`. Its elements are the *imaginaries*,
the classes of finite tuples of elements of `𝕄` modulo equivalence relations that are definable
without parameters (`FirstOrder.Language.Imaginary`). In this file all tuples and all sets consist
of imaginaries. A finite tuple is given as the finite set of its entries.

The automorphisms of `𝕄` act on the imaginaries, and all notions of this file are defined by means
of this action. Two small families of imaginaries have the same type over a small set `A` if and
only if some automorphism over `A` maps one to the other.

* `P0036.Independent`: independence, that is, nonforking.
* `P0036.dcl`, `P0036.acl`: the definable closure and the algebraic closure.
* `P0036.IsStationary`: stationary types.
* `P0036.IsStationaryWithBase`: the type of `a` over `b` is stationary, and `b` is its canonical
  base.
* `P0036.URankGE`: the U-rank.
* `P0036.IsAlmostInternal`: almost internality to the family of all types of U-rank `1`.
* `P0036.HasCanonicalBaseProperty`: the canonical base property of a theory.

The definitions are those of E. Hrushovski, D. Palacín and A. Pillay, *On the canonical base
property*, Selecta Math. 19 (2013), 865–877, Section 1. In `Formalized.Common.Hyperimaginary`
independence is defined in the same way for hyperimaginaries. It is shown in
`Formalized.P0036.Imaginaries` that the two definitions agree for imaginaries.

**Small sets.** A set is small (`Small.{0}`) if it is in bijection with a set in `Type`. The
monster models lie in `Type 1`; they are saturated and strongly homogeneous for the cardinal
`Cardinal.univ.{0, 1}`, which is the number of all cardinals of sets in `Type`.
-/

@[expose] public section

open Cardinal FirstOrder FirstOrder.Language

namespace P0036

/-! ### Independence -/

section Imaginaries

variable {L : Language.{0, 0}} {M : Type 1} [L.Structure M]

/-- The image of the imaginary `e` under the automorphism `σ`: if `e` is the class of the tuple `x`,
then the image is the class of `σ ∘ x`. (`Quotient.out` chooses a representative `x` of the class.
The image does not depend on the choice, because automorphisms preserve definable relations.) -/
noncomputable def image (σ : M ≃[L] M) (e : Imaginary L M) : Imaginary L M :=
  ⟨e.sort, Quotient.mk _ (σ ∘ e.cls.out)⟩

/-- The automorphism `σ` fixes each member of the set `A`. -/
def FixesAll (σ : M ≃[L] M) (A : Set (Imaginary L M)) : Prop := ∀ e ∈ A, image σ e = e

/-- The sequence `b₀, b₁, …` of families of imaginaries is **indiscernible** over `S`: any two
finite subsequences `b_{i₁}, …, b_{iₙ}` and `b_{j₁}, …, b_{jₙ}`, with increasing indices, are
conjugate by an automorphism over `S`. -/
def IndiscernibleOver (S : Set (Imaginary L M)) {B : Set (Imaginary L M)}
    (b : ℕ → B → Imaginary L M) : Prop :=
  ∀ (n : ℕ) (i j : Fin n ↪o ℕ),
    ∃ σ : M ≃[L] M, FixesAll σ S ∧ ∀ m x, image σ (b (i m) x) = b (j m) x

/-- The type of `A` over `S ∪ B` **does not divide** over `S`: for each sequence `b` that is
indiscernible over `S` and starts with `B` there is a set `A'` such that `A'` together with any
member of the sequence has the same type over `S` as `A` together with `B`. Here the automorphism
`τ n` over `S` maps `A` to `A'` and `B` to `bₙ`. -/
def NotDivides (A S B : Set (Imaginary L M)) : Prop :=
  ∀ b : ℕ → B → Imaginary L M, (∀ e, b 0 e = e) → IndiscernibleOver S b →
    ∃ τ : ℕ → M ≃[L] M, ∀ n, FixesAll (τ n) S ∧ (∀ e : B, image (τ n) e = b n e) ∧
      ∀ e ∈ A, image (τ n) e = image (τ 0) e

/-- `A` and `B` are **independent** over `S`: the type of `A` over `S ∪ B` does not fork over `S`.
That is, for each small set `B' ⊇ B` there is a set with the same type over `S ∪ B` as `A` whose
type over `S ∪ B'` does not divide over `S`. -/
def Independent (A S B : Set (Imaginary L M)) : Prop :=
  ∀ B' : Set (Imaginary L M), Small.{0} B' → B ⊆ B' →
    ∃ σ : M ≃[L] M, FixesAll σ (S ∪ B) ∧ NotDivides (image σ '' A) S B'

/-! ### The canonical base property -/

/-- The **definable closure** of the set `A` in `𝕄^eq`: all imaginaries that are fixed by the
automorphisms over `A`. -/
def dcl (A : Set (Imaginary L M)) : Set (Imaginary L M) :=
  {e | ∀ σ : M ≃[L] M, FixesAll σ A → image σ e = e}

/-- The **algebraic closure** of the set `A` in `𝕄^eq`: all imaginaries that have only finitely many
conjugates over `A`. -/
def acl (A : Set (Imaginary L M)) : Set (Imaginary L M) :=
  {e | {e' | ∃ σ : M ≃[L] M, FixesAll σ A ∧ image σ e = e'}.Finite}

/-- The type of the tuple `a` over the set `B` is **stationary**: it has only one nonforking
extension to every larger set of parameters. Two realizations of the type are the images `σ(a)` and
`τ(a)` under automorphisms over `B`. If both are independent over `B` from the small set `D`, then
they have the same type over `B ∪ D`, that is, some automorphism `ρ` over `B ∪ D` maps one to the
other. -/
def IsStationary (a B : Set (Imaginary L M)) : Prop :=
  ∀ D : Set (Imaginary L M), Small.{0} D → ∀ σ τ : M ≃[L] M, FixesAll σ B → FixesAll τ B →
    Independent (image σ '' a) B D → Independent (image τ '' a) B D →
      ∃ ρ : M ≃[L] M, FixesAll ρ (B ∪ D) ∧ ∀ e ∈ a, image ρ (image σ e) = image τ e

/-- We work over the set `A` of parameters. The type of the tuple `a` over the tuple `b` **is
stationary, and `b` is its canonical base**. The canonical base of a stationary type over a set `B`
is the smallest definably closed subset `C` of `dcl(B)` such that the type does not fork over `C`
and its restriction to `C` is stationary (Hrushovski, Palacín and Pillay, Section 1). So the members
of `b` belong to the definable closure of every set `C ⊆ dcl(A ∪ b)` with these two properties. All
these sets contain `A`, because we work over `A`. -/
structure IsStationaryWithBase (A a b : Set (Imaginary L M)) : Prop where
  /-- The type of `a` over `b` is stationary. -/
  isStationary : IsStationary a (A ∪ b)
  /-- The tuple `b` belongs to the definable closure of every set over which the type is based. -/
  subset_dcl : ∀ C : Set (Imaginary L M), A ⊆ C → C ⊆ dcl (A ∪ b) → Independent a C (A ∪ b) →
    IsStationary a C → b ⊆ dcl C

/-- The type of the tuple `E` of imaginaries over the set `A` has **U-rank at least `n`**. Every
type has rank at least `0`. A type has rank at least `n + 1` if it has a forking extension of rank
at least `n`, that is, if there is a small set `B ⊇ A` such that `E` and `B` are not independent
over `A` and the type of `E` over `B` has rank at least `n`. -/
def URankGE : ℕ → Set (Imaginary L M) → Set (Imaginary L M) → Prop
  | 0, _, _ => True
  | n + 1, E, A => ∃ B : Set (Imaginary L M), Small.{0} B ∧ A ⊆ B ∧ ¬ Independent E A B ∧
      URankGE n E B

/-- The type of the tuple `b` over the set `A` is **almost internal** to the family of all types of
U-rank `1`: there are a small set `S ⊇ A` of parameters, independent from `b` over `A`, and a finite
tuple `C` of imaginaries whose types over `S` have U-rank at most `1`, such that the members of `b`
are algebraic over `S` and `C` (Hrushovski, Palacín and Pillay, Remark 1.5). Imaginaries whose types
over `S` have rank `0` are algebraic over `S`, so it makes no difference that they are allowed. -/
def IsAlmostInternal (b A : Set (Imaginary L M)) : Prop :=
  ∃ S : Set (Imaginary L M), Small.{0} S ∧ A ⊆ S ∧ Independent b A S ∧
    ∃ C : Set (Imaginary L M), C.Finite ∧ (∀ c ∈ C, ¬ URankGE 2 {c} S) ∧ b ⊆ acl (S ∪ C)

end Imaginaries

/-- The theory `T` has the **canonical base property**. Let `𝕄` be a monster model of `T`, let `A`
be a small set of imaginaries, and let `a` and `b` be finite tuples of imaginaries. If the type of
`a` over `A ∪ b` is stationary and `b` is its canonical base over the parameters `A`, then the type
of `b` over `A ∪ a` is almost internal to the family of all types of U-rank `1`. (Hrushovski,
Palacín and Pillay, Definition 1.1.) The notion is used for stable theories of finite U-rank. -/
def HasCanonicalBaseProperty {L : Language.{0, 0}} (T : L.Theory) : Prop :=
  ∀ 𝕄 : Theory.ModelType.{0, 0, 1} T, L.IsMonster univ.{0, 1} 𝕄 →
    ∀ A a b : Set (Imaginary L 𝕄), Small.{0} A → a.Finite → b.Finite →
      IsStationaryWithBase A a b → IsAlmostInternal b (A ∪ a)

end P0036
