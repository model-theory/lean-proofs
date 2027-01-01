module

public import Formalized.Common.DCF.Defs
public import Formalized.Common.Forking
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.ModelTheory.Definability
public import Mathlib.RingTheory.Derivation.Basic

/-!
# P0117: vector fields with a minimal generic type

Let `X` be an irreducible variety over the field `k`, and let `F` be its field of rational
functions. A rational vector field on `X` is a derivation `D` of `F` over `k`. Let `𝕌` be a
differentially closed field whose field of constants contains `k`, that is, a differentially closed
field with an algebra structure over `k` such that the derivation `δ` of `𝕌` is `k`-linear.

* A point of `X` in `𝕌` that does not lie on any proper closed subvariety over `k` is the same as a
  homomorphism of `k`-algebras `a : F → 𝕌`: the function `f` has the value `a f` at the point. The
  point is a solution of the differential equation `x' = D(x)` if `δ (a f) = a (D f)` for all `f`.
  Such a point is called a *generic solution*.
* If the functions `g₁, …, gₙ` generate the field `F` over `k`, then they are coordinates on a
  nonempty open subset of `X`. So the tuple `a g₁, …, a gₙ` describes the generic solution. All
  generic solutions have the same type over `k`, the *generic type* of `D`.
* `P0117.IsAlgebraicOver L B x`: the type of the tuple `x` over the set `B` is algebraic.
* `P0117.HasMinimalGenericType D`: the generic type of `D` is *minimal*, that is, it is not
  algebraic, but all its forking extensions are algebraic.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace P0117

/-- The type of the tuple `x` over the set `B` is **algebraic**: the tuple is in a finite set that
is definable with parameters from `B`. -/
def IsAlgebraicOver (L : Language) {M : Type*} [L.Structure M] (B : Set M) {n : ℕ}
    (x : Fin n → M) : Prop :=
  ∃ S : Set (Fin n → M), B.Definable L S ∧ S.Finite ∧ x ∈ S

/-- The rational vector field `D`, a derivation of the field `F` of rational functions, has a
**minimal generic type**. This means the following for every generic solution `a` in a
differentially closed field `𝕌` whose constants contain `k`, described by the values of functions
`g₁, …, gₙ` that generate `F`:

* the type of `a` over `k` is not algebraic;
* if `B` is a subset of `𝕌` that contains `k`, and if the type of `a` over `B` forks over `k`, then
  it is algebraic.

The field `F` is meant to be finitely generated over `k`, as the field of rational functions on a
variety is. Otherwise there are no coordinates `g`, and the condition is empty. The field `k` is
meant to have characteristic zero, and the universe of the fields `𝕌` has to be large enough for
`F`. Then there are generic solutions (see `P0117.exists_isSolution`). -/
def HasMinimalGenericType.{u, v, w} {k : Type v} {F : Type w} [Field k] [Field F] [Algebra k F]
    (D : Derivation k F F) : Prop :=
  ∀ (𝕌 : Type u) [Field 𝕌] [Algebra k 𝕌] (δ : Derivation k 𝕌 𝕌),
    IsDifferentiallyClosed (δ.restrictScalars ℤ) →
      ∀ (n : ℕ) (g : Fin n → F), IntermediateField.adjoin k (Set.range g) = ⊤ →
        ∀ a : F →ₐ[k] 𝕌, (∀ f, δ (a f) = a (D f)) →
          letI := diffStructure (δ.restrictScalars ℤ)
          ¬ IsAlgebraicOver diffLang (Set.range (algebraMap k 𝕌)) (a ∘ g) ∧
            ∀ B : Set 𝕌, Set.range (algebraMap k 𝕌) ⊆ B →
              diffLang.TypeForks (a ∘ g) B (Set.range (algebraMap k 𝕌)) →
                IsAlgebraicOver diffLang B (a ∘ g)

end P0117
