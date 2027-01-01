module

public import Formalized.P0077.Directed
public import Mathlib.Order.Filter.Ultrafilter.Defs

/-!
# P0052: definitions for the combinatorial part of the proof

The proof that VC-minimal theories have low VC-density is divided into a combinatorial part and a
model-theoretic part. This file contains the definitions for the combinatorial part. They are about
a family of subsets of a set `X` and do not mention formulas.

* `P0052.IsBallFamily`: a directed family of nonempty sets that contains the whole set. Its members
  are called *balls*.
* `P0052.IsSplitting`: a finite partition of a set into balls that are properly contained in it.
* `P0052.IsChild`: a maximal one among the balls that are properly contained in a set.
* `P0052.component`: the component of a ball. Two balls are in the same component if they are
  contained in a common ball `D` such that there are only finitely many balls between them and `D`,
  and all these balls, except possibly the two given ones, have splittings.
* `P0052.IsOuter`, `P0052.IsInner`: ultrafilters that stand for a point just outside of a component
  and for a generic point near a given point of a component.
* `P0052.oddSet`: the set of the points that lie in an odd number of members of a finite family.
* `P0052.IsReduced`: a finite family without a nonempty subfamily whose sum modulo two is zero.
* `P0052.region`: the set of all elements below `A`, but not below any element of `H`.
* `P0052.traceCount`, `P0052.level`, `P0052.boundary`: for every point `u` there is a list `f u` of
  `q` subsets of a set `I`. These definitions are about the number of entries of the list that have
  a given trace on a finite set `S`, and about the balls at which this number changes.
-/

@[expose] public section

namespace P0052

variable {X : Type*}

/-! ### Balls -/

/-- A *family of balls* on `X` is a directed family of nonempty sets that contains the whole set. -/
structure IsBallFamily (𝓑 : Set (Set X)) : Prop where
  isDirected : P0077.IsDirected 𝓑
  nonempty : ∀ B ∈ 𝓑, B.Nonempty
  univ_mem : Set.univ ∈ 𝓑

/-- The finite set `𝒞` is a partition of `A` into balls that are properly contained in `A`. -/
structure IsSplitting (𝓑 : Set (Set X)) (A : Set X) (𝒞 : Finset (Set X)) : Prop where
  mem : ∀ C ∈ 𝒞, C ∈ 𝓑
  ssubset : ∀ C ∈ 𝒞, C ⊂ A
  pairwiseDisjoint : (𝒞 : Set (Set X)).PairwiseDisjoint id
  sUnion_eq : ⋃₀ (𝒞 : Set (Set X)) = A

/-- The ball `C` is a *child* of `A`: it is a maximal one among the balls that are properly
contained in `A`. -/
def IsChild (𝓑 : Set (Set X)) (C A : Set X) : Prop :=
  C ∈ 𝓑 ∧ C ⊂ A ∧ ∀ D ∈ 𝓑, C ⊆ D → D ⊂ A → D = C

/-- The ball `C` is contained in the ball `A`, there are only finitely many balls between them, and
all of them except possibly `C` have splittings. -/
structure FinBelow (𝓑 : Set (Set X)) (C A : Set X) : Prop where
  left_mem : C ∈ 𝓑
  right_mem : A ∈ 𝓑
  subset : C ⊆ A
  finite : {D ∈ 𝓑 | C ⊆ D ∧ D ⊆ A}.Finite
  exists_isSplitting : ∀ D ∈ 𝓑, C ⊂ D → D ⊆ A → ∃ 𝒞, IsSplitting 𝓑 D 𝒞

/-- The *component* of the ball `B`, as a set of balls. -/
def component (𝓑 : Set (Set X)) (B : Set X) : Set (Set X) :=
  {C | ∃ D, FinBelow 𝓑 B D ∧ FinBelow 𝓑 C D}

/-- The set `D` *surrounds* the set `l` of balls: it does not belong to `l`, and it contains all
members of `l`. -/
def Surrounds (D : Set X) (l : Set (Set X)) : Prop := D ∉ l ∧ ∀ C ∈ l, C ⊆ D

/-- The ultrafilter `𝒰` stands for a point just outside of the component `l`: a ball belongs to `𝒰`
if and only if it surrounds `l`. -/
def IsOuter (𝓑 l : Set (Set X)) (𝒰 : Ultrafilter X) : Prop := ∀ B ∈ 𝓑, B ∈ 𝒰 ↔ Surrounds B l

/-- The ultrafilter `𝒰` stands for a generic point of the component `l` near the point `x`: a ball
belongs to `𝒰` if and only if it surrounds `l`, or belongs to `l` and contains `x`. -/
def IsInner (𝓑 l : Set (Set X)) (x : X) (𝒰 : Ultrafilter X) : Prop :=
  ∀ B ∈ 𝓑, B ∈ 𝒰 ↔ Surrounds B l ∨ B ∈ l ∧ x ∈ B

/-! ### Sums modulo two -/

open scoped Classical in
/-- The set of all points that lie in an odd number of members of `R`. Its indicator function is the
sum of the indicator functions of the members of `R` modulo two. -/
def oddSet (R : Finset (Set X)) : Set X := {x | Odd (R.filter fun B => x ∈ B).card}

/-- The finite family `R` is *reduced*: it has no nonempty subfamily for which the sum of the
indicator functions is zero modulo two. -/
def IsReduced (R : Finset (Set X)) : Prop := ∀ R' ⊆ R, R'.Nonempty → (oddSet R').Nonempty

/-! ### Regions -/

/-- The *region* with the top `A` and the holes `H`: the set of all elements below `A` that are not
below any element of `H`. -/
def region {β : Type*} [PartialOrder β] (A : β) (H : Finset β) : Set β :=
  {x | x ≤ A ∧ ∀ h ∈ H, ¬ x ≤ h}

/-! ### Lists of subsets of a set `I` -/

variable {I : Type*} {q : ℕ}

open scoped Classical in
/-- The number of entries of the list `g` whose trace on the set `S` is `α`. -/
noncomputable def traceCount (g : Fin q → Set I) (S α : Finset I) : ℕ :=
  (Finset.univ.filter fun j => ∀ i ∈ S, i ∈ g j ↔ i ∈ α).card

/-- The set of all points `u` for which more than `k` entries of the list `f u` have the trace `α`
on the set `S`. -/
def level (f : X → Fin q → Set I) (S α : Finset I) (k : ℕ) : Set X :=
  {u | k < traceCount (f u) S α}

/-- The set of all balls that belong to a reduced representation with at most `n` members of one of
the sets `level f S α k`, where `α` is a nonempty subset of `S` and `k < q`. -/
def boundary (𝓑 : Set (Set X)) (f : X → Fin q → Set I) (n : ℕ) (S : Finset I) : Set (Set X) :=
  {B | ∃ α ⊆ S, α.Nonempty ∧ ∃ k < q, ∃ R : Finset (Set X), (R : Set (Set X)) ⊆ 𝓑 ∧
    oddSet R = level f S α k ∧ IsReduced R ∧ R.card ≤ n ∧ B ∈ R}

end P0052
