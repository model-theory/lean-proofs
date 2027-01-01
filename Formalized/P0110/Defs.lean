module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.DeriveFintype

/-!
# P0110: points, lines and the predimension

The combinatorial objects of the paper. A point-line structure (`PLS`) consists of points of two
kinds and of lines. A point can lie on a line, and two points of different kinds can be adjacent. A
*triangle* consists of two adjacent points and a line through both of them. The predimension

  `δ X = 101 * (points) + 200 * (lines) - 100 * (incidences) - (edges) + (triangles)`

of a finite set `X` counts triangles with a positive sign. It is submodular only on sets that are
*closed*: with two points that are not adjacent such a set contains all lines through both of them,
and with two lines all their common points.

All notions are defined for finite subsets `X` of a point-line structure on a type `Ω`, relative to
a set `V ⊆ Ω` that takes the place of the whole structure. So the same definitions apply to a finite
structure and to its subsets, and to the infinite structure that is constructed later.

* `PLS.ClosedIn V X`: the finite set `X` is closed in `V`.
* `PLS.Sparse c V`: the lines of the finite set `V` do not have too many common points.
* `PLS.InK V`: the finite set `V` belongs to the class `𝒦`: it is `3`-sparse, and `0 ≤ δ X` and
  `|X| < 3 ^ δ X` for all closed subsets `X`.
* `PLS.StrongIn V A`: the closed set `A` is strong in `V`: every larger closed set has a larger
  predimension.
* `PLS.cl V X`: the least strong subset of `V` that contains `X`, and `PLS.rk V X`, its
  predimension.
* `PLS.IsoOn S S' h U`: the map `h` is an isomorphism from `U` onto its image.
* `PLS.autFix D`: the group of the automorphisms that fix every element of `D`.
* `Rich S`: the structure `S` on the natural numbers realizes every extension of a finite strong
  subset to a structure in `𝒦` in which it is strong.

One axiom of the paper is omitted. The paper assumes that at most one line passes through two
distinct points that are not adjacent. This is not used in the proofs.
-/

@[expose] public section

namespace P0110

open Finset

/-- The three kinds of elements: points of the kind `p`, points of the kind `q`, and lines. -/
inductive Kind
  | p | q | line
  deriving DecidableEq, Fintype

/-- The weight of an element of each kind in the predimension. -/
def weight : Kind → ℤ
  | .p => 101
  | .q => 101
  | .line => 200

/-- A **point-line structure** on the type `Ω`. The relation `I u l` says that the point `u` lies on
the line `l`, and `R u v` says that the point `u` of the kind `p` and the point `v` of the kind `q`
are adjacent. -/
@[ext]
structure PLS (Ω : Type*) where
  /-- The kind of an element. -/
  kind : Ω → Kind
  /-- The point `u` lies on the line `l`. -/
  I : Ω → Ω → Prop
  /-- The point `u` of the kind `p` is adjacent to the point `v` of the kind `q`. -/
  R : Ω → Ω → Prop
  /-- Only points lie on lines. -/
  I_left : ∀ {u l}, I u l → kind u ≠ .line
  /-- Points lie only on lines. -/
  I_right : ∀ {u l}, I u l → kind l = .line
  /-- The first point of an edge has the kind `p`. -/
  R_left : ∀ {u v}, R u v → kind u = .p
  /-- The second point of an edge has the kind `q`. -/
  R_right : ∀ {u v}, R u v → kind v = .q

open scoped Classical in
/-- The pairs of elements of the finite set `X` that are in the relation `r`. -/
noncomputable def pairs {Ω : Type*} (r : Ω → Ω → Prop) (X : Finset Ω) : Finset (Ω × Ω) :=
  (X ×ˢ X).filter fun e => r e.1 e.2

@[simp]
theorem mem_pairs {Ω : Type*} {r : Ω → Ω → Prop} {X : Finset Ω} {e : Ω × Ω} :
    e ∈ pairs r X ↔ (e.1 ∈ X ∧ e.2 ∈ X) ∧ r e.1 e.2 := by
  simp [pairs]

namespace PLS

variable {Ω Ω' : Type*} (S : PLS Ω)

/-- Two points are adjacent. This is the symmetric form of the relation `R`. -/
def Adj (u v : Ω) : Prop := S.R u v ∨ S.R v u

/-- Two elements are related: one is a point on the other, or they are adjacent points. -/
def Rel (x y : Ω) : Prop := S.I x y ∨ S.I y x ∨ S.R x y ∨ S.R y x

open scoped Classical in
/-- The points of `X` that lie on the line `l`. -/
noncomputable def ptsOn (X : Finset Ω) (l : Ω) : Finset Ω := X.filter fun u => S.I u l

open scoped Classical in
/-- The lines of `X` that pass through the point `u`. -/
noncomputable def thru (X : Finset Ω) (u : Ω) : Finset Ω := X.filter fun l => S.I u l

open scoped Classical in
/-- The points of `X` that are adjacent to the point `u`. -/
noncomputable def nbrs (X : Finset Ω) (u : Ω) : Finset Ω := X.filter fun v => S.Adj u v

open scoped Classical in
/-- The lines of `X` that pass through both points `u` and `v`. -/
noncomputable def common (X : Finset Ω) (u v : Ω) : Finset Ω :=
  X.filter fun l => S.I u l ∧ S.I v l

open scoped Classical in
/-- The triangles of `X`: the triples of two adjacent points and a line through both of them. -/
noncomputable def tris (X : Finset Ω) : Finset (Ω × Ω × Ω) :=
  (X ×ˢ X ×ˢ X).filter fun t => S.R t.1 t.2.1 ∧ S.I t.1 t.2.2 ∧ S.I t.2.1 t.2.2

section Mem

variable {S} {X : Finset Ω} {u v l : Ω}

@[simp]
theorem mem_ptsOn : u ∈ S.ptsOn X l ↔ u ∈ X ∧ S.I u l := by simp [ptsOn]

@[simp]
theorem mem_thru : l ∈ S.thru X u ↔ l ∈ X ∧ S.I u l := by simp [thru]

@[simp]
theorem mem_nbrs : v ∈ S.nbrs X u ↔ v ∈ X ∧ S.Adj u v := by simp [nbrs]

@[simp]
theorem mem_common : l ∈ S.common X u v ↔ l ∈ X ∧ S.I u l ∧ S.I v l := by simp [common]

@[simp]
theorem mem_tris {t : Ω × Ω × Ω} : t ∈ S.tris X ↔
    (t.1 ∈ X ∧ t.2.1 ∈ X ∧ t.2.2 ∈ X) ∧ S.R t.1 t.2.1 ∧ S.I t.1 t.2.2 ∧ S.I t.2.1 t.2.2 := by
  simp [tris]

end Mem

/-- The **predimension** of a finite set: `101` for every point, `200` for every line, `-100` for
every incidence, `-1` for every edge, and `1` for every triangle. -/
noncomputable def δ (X : Finset Ω) : ℤ :=
  (∑ x ∈ X, weight (S.kind x)) - 100 * #(pairs S.I X) - #(pairs S.R X) + #(S.tris X)

/-- The finite set `X` is **closed** in `V`: every line of `V` through two distinct points of `X`
that are not adjacent belongs to `X`, and every point of `V` on two distinct lines of `X` belongs to
`X`. -/
structure ClosedIn (V : Set Ω) (X : Finset Ω) : Prop where
  /-- A closed subset of `V` is a subset of `V`. -/
  subset : (X : Set Ω) ⊆ V
  /-- A line through two points of `X` that are not adjacent belongs to `X`. -/
  line : ∀ l ∈ V, ∀ u ∈ X, ∀ v ∈ X, u ≠ v → ¬ S.Adj u v → S.I u l → S.I v l → l ∈ X
  /-- A common point of two lines of `X` belongs to `X`. -/
  point : ∀ u ∈ V, ∀ l ∈ X, ∀ l' ∈ X, l ≠ l' → S.I u l → S.I u l' → u ∈ X

/-- The finite set `V` is `c`-**sparse**: for every set `F` of lines of `V`, the numbers of lines in
`F` through a point, minus one, have a sum of at most `c * |F|` over all points that lie on a line
in `F`. The subtraction is that of the natural numbers, so other elements contribute `0`. -/
def Sparse (c : ℕ) (V : Finset Ω) : Prop :=
  ∀ F ⊆ V, (∀ l ∈ F, S.kind l = .line) → ∑ u ∈ V, (#(S.thru F u) - 1) ≤ c * #F

/-- The element `l` is a **neutral** line of `Z`: exactly two points of `Z` lie on `l`, and they are
not adjacent. -/
def Neutral (Z : Finset Ω) (l : Ω) : Prop :=
  #(S.ptsOn Z l) = 2 ∧ ∀ u ∈ S.ptsOn Z l, ∀ v ∈ S.ptsOn Z l, ¬ S.Adj u v

/-- The finite set `V` belongs to the **class `𝒦`**: it is `3`-sparse, and every closed subset `X`
of `V` satisfies `0 ≤ δ X` and `|X| < 3 ^ δ X`. -/
def InK (V : Finset Ω) : Prop :=
  S.Sparse 3 V ∧ ∀ X, S.ClosedIn ↑V X → 0 ≤ S.δ X ∧ #X < 3 ^ (S.δ X).toNat

/-- The finite set `A` is **strong** in `V`: it is closed in `V`, and every larger finite closed
subset of `V` has a larger predimension. -/
def StrongIn (V : Set Ω) (A : Finset Ω) : Prop :=
  S.ClosedIn V A ∧ ∀ X, S.ClosedIn V X → A ⊂ X → S.δ A < S.δ X

/-- The set `V`, which can be infinite, is **good**: all its finite closed subsets belong to `𝒦`,
and every finite subset is contained in a finite strong subset. -/
structure Good (V : Set Ω) : Prop where
  /-- The finite closed subsets belong to `𝒦`. -/
  inK : ∀ X, S.ClosedIn V X → S.InK X
  /-- Every finite subset is contained in a finite strong subset. -/
  exists_strong : ∀ X : Finset Ω, (X : Set Ω) ⊆ V → ∃ A, X ⊆ A ∧ S.StrongIn V A

open scoped Classical in
/-- The **closure** of the finite set `X` in `V`: the least strong subset of `V` that contains `X`.
It exists for every finite subset of a good set; if there is no such set, the value is `X`. -/
noncomputable def cl (V : Set Ω) (X : Finset Ω) : Finset Ω :=
  if h : ∃ A, X ⊆ A ∧ S.StrongIn V A ∧ ∀ B, X ⊆ B → S.StrongIn V B → A ⊆ B then h.choose else X

/-- The **rank** of the finite set `X` in `V` is the predimension of its closure. -/
noncomputable def rk (V : Set Ω) (X : Finset Ω) : ℤ := S.δ (S.cl V X)

/-- The map `h` is an isomorphism from the subset `U` of the point-line structure `S` onto the
subset `h '' U` of the point-line structure `S'`. -/
structure IsoOn (S : PLS Ω) (S' : PLS Ω') (h : Ω → Ω') (U : Set Ω) : Prop where
  /-- The map is injective on `U`. -/
  injOn : Set.InjOn h U
  /-- The map preserves the kinds. -/
  kind : ∀ x ∈ U, S'.kind (h x) = S.kind x
  /-- The map preserves the incidences. -/
  inc : ∀ x ∈ U, ∀ y ∈ U, (S'.I (h x) (h y) ↔ S.I x y)
  /-- The map preserves the edges. -/
  adj : ∀ x ∈ U, ∀ y ∈ U, (S'.R (h x) (h y) ↔ S.R x y)

/-- The group of the **automorphisms** of `S` that fix every element of the set `D`. -/
def autFix (D : Set Ω) : Subgroup (Equiv.Perm Ω) where
  carrier := {σ | (∀ x, S.kind (σ x) = S.kind x) ∧ (∀ x y, S.I (σ x) (σ y) ↔ S.I x y) ∧
    (∀ x y, S.R (σ x) (σ y) ↔ S.R x y) ∧ ∀ x ∈ D, σ x = x}
  mul_mem' := by
    rintro σ τ ⟨h₁, h₂, h₃, h₄⟩ ⟨k₁, k₂, k₃, k₄⟩
    exact ⟨fun x => (h₁ _).trans (k₁ x), fun x y => (h₂ _ _).trans (k₂ x y),
      fun x y => (h₃ _ _).trans (k₃ x y), fun x hx => (congrArg σ (k₄ x hx)).trans (h₄ x hx)⟩
  one_mem' := ⟨fun _ => rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => rfl⟩
  inv_mem' := by
    rintro σ ⟨h₁, h₂, h₃, h₄⟩
    refine ⟨fun x => ?_, fun x y => ?_, fun x y => ?_, fun x hx => ?_⟩
    · simpa using (h₁ (σ⁻¹ x)).symm
    · simpa using (h₂ (σ⁻¹ x) (σ⁻¹ y)).symm
    · simpa using (h₃ (σ⁻¹ x) (σ⁻¹ y)).symm
    · exact (Equiv.Perm.inv_eq_iff_eq).2 (h₄ x hx).symm

end PLS

open PLS in
/-- The structure `S` on the natural numbers is **rich**: it is good, and if `A` is a strong subset
of a finite structure `S'` in `𝒦`, then every isomorphism from `A` onto a strong subset of `S`
extends to an isomorphism from `S'` onto a strong subset of `S`. -/
structure Rich (S : PLS ℕ) : Prop where
  /-- The finite closed subsets belong to `𝒦`, and every finite set lies in a finite strong set. -/
  good : S.Good Set.univ
  /-- The extension property. -/
  extend : ∀ (n : ℕ) (S' : PLS (Fin n)), S'.InK univ → ∀ A : Finset (Fin n),
    S'.StrongIn Set.univ A → ∀ f : Fin n → ℕ, IsoOn S' S f A → S.StrongIn Set.univ (A.image f) →
      ∃ h : Fin n → ℕ, IsoOn S' S h Set.univ ∧ (∀ x ∈ A, h x = f x) ∧
        S.StrongIn Set.univ (univ.image h)

end P0110
