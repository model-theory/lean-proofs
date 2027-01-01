module

public import Formalized.P0111.Numbers
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Fintype.Card

/-!
# P0111: points, edges and lines

The combinatorial objects of the construction. The elements of a structure (`Str`) are points and
lines, and every line has a level `1, 2, …`. Two points can be adjacent, and a point can lie on a
line. The *predimension* `δ X` of a finite set `X` counts

* the weight `a` for every point and `b i` for every line of level `i`,
* the price `- c i` for every point on a line of level `i`,
* the price `- θ 1` for every edge, and the discount `ε i` for every line of level `i` through both
  endpoints of an edge.

All notions are defined relative to a set `V` that takes the place of the whole structure. So the
same definitions apply to finite structures, to the infinite generic structure and to its subsets.

* `Str.ClosedIn V X`: no line outside `X` passes through `N i` points of `X`, and no point outside
  `X` lies on lines of `X` whose prices add up to more than `a`.
* `Str.Good V`: the finite closed subsets of `V` satisfy the inequalities that define the class of
  the finite structures of the construction, and every finite subset lies in a finite closed one.
* `Str.StrongIn V A`: the closed set `A` is strong in `V`: every finite closed set `X` that is not
  contained in `A` satisfies `δ (X ∩ A) < δ X`. For finite sets `A` this is equivalent to the usual
  definition, `δ A < δ X` for all finite closed `X` that properly contain `A`; see
  `Str.Good.strongIn_of_forall_lt`.
* `Str.hull V X`: the least strong subset of `V` that contains the finite set `X`.
* `Str.IsoOn S S' h U`: the map `h` is an isomorphism from `U` onto its image.
* `Str.autFix D`: the group of the automorphisms that fix every element of `D`.
* `Rich S`: the structure `S` on the natural numbers realizes every extension of a finite strong
  subset to a finite good structure in which it is strong.
-/

@[expose] public section

namespace P0111

open Finset

/-- A structure of **points and lines** on the type `Ω`. The elements of level `0` are the points,
and the elements of level `i ≥ 1` are the lines of level `i`. The relation `I x l` says that the
point `x` lies on the line `l`, and `R x y` says that the points `x` and `y` are adjacent. -/
@[ext]
structure Str (Ω : Type*) where
  /-- The level of an element: `0` for points, and `1, 2, …` for lines. -/
  lev : Ω → ℕ
  /-- The point `x` lies on the line `l`. -/
  I : Ω → Ω → Prop
  /-- The points `x` and `y` are adjacent. -/
  R : Ω → Ω → Prop
  /-- Only points lie on lines. -/
  I_left : ∀ {x l}, I x l → lev x = 0
  /-- Points lie only on lines. -/
  I_right : ∀ {x l}, I x l → lev l ≠ 0
  /-- Only points are adjacent. -/
  R_left : ∀ {x y}, R x y → lev x = 0
  /-- Adjacency is symmetric. -/
  R_symm : ∀ {x y}, R x y → R y x
  /-- No point is adjacent to itself. -/
  R_irrefl : ∀ x, ¬ R x x

open scoped Classical in
/-- The elements of the finite set `X` that belong to the set `A`. -/
noncomputable def cut {Ω : Type*} (X : Finset Ω) (A : Set Ω) : Finset Ω := X.filter fun x => x ∈ A

@[simp]
theorem mem_cut {Ω : Type*} {X : Finset Ω} {A : Set Ω} {x : Ω} : x ∈ cut X A ↔ x ∈ X ∧ x ∈ A := by
  simp [cut]

theorem coe_cut {Ω : Type*} (X : Finset Ω) (A : Set Ω) : (cut X A : Set Ω) = ↑X ∩ A := by
  ext
  simp

namespace Str

variable {Ω Ω' : Type*} (S : Str Ω)

/-! ### The predimension -/

open scoped Classical in
/-- The points of `X`. -/
noncomputable def pts (X : Finset Ω) : Finset Ω := X.filter fun x => S.lev x = 0

open scoped Classical in
/-- The points of `X` that lie on the line `l`. -/
noncomputable def ptsOn (X : Finset Ω) (l : Ω) : Finset Ω := X.filter fun x => S.I x l

variable {S} in
@[simp]
theorem mem_pts {X : Finset Ω} {x : Ω} : x ∈ S.pts X ↔ x ∈ X ∧ S.lev x = 0 := by simp [pts]

variable {S} in
@[simp]
theorem mem_ptsOn {X : Finset Ω} {l x : Ω} : x ∈ S.ptsOn X l ↔ x ∈ X ∧ S.I x l := by simp [ptsOn]

/-- The weight of an element. -/
noncomputable def weight (x : Ω) : ℝ := if S.lev x = 0 then a else b (S.lev x)

open scoped Classical in
/-- The price that `x` pays for lying on `l`; it is `0` if `x` does not lie on `l`. -/
noncomputable def inc (x l : Ω) : ℝ := if S.I x l then c (S.lev l) else 0

open scoped Classical in
/-- The discount that the line `l` gives to an edge between `x` and `y`; it is `0` if `l` does not
pass through both points. -/
noncomputable def disc (x y l : Ω) : ℝ := if S.I x l ∧ S.I y l then ε (S.lev l) else 0

/-- The **load** of `x` in the finite set `F`: the sum of the prices for the lines in `F` through
`x`. -/
noncomputable def load (F : Finset Ω) (x : Ω) : ℝ := ∑ l ∈ F, S.inc x l

/-- The **support** of `x` and `y` in the finite set `F`: the sum of the discounts for the lines in
`F` through both points. -/
noncomputable def support (F : Finset Ω) (x y : Ω) : ℝ := ∑ l ∈ F, S.disc x y l

open scoped Classical in
/-- What an edge between `x` and `y` costs in the presence of the lines in `F`; it is `0` if the two
points are not adjacent. -/
noncomputable def price (F : Finset Ω) (x y : Ω) : ℝ :=
  if S.R x y then θ 1 - S.support F x y else 0

/-- The **predimension** of a finite set. The last sum counts every edge twice. -/
noncomputable def δ (X : Finset Ω) : ℝ :=
  ∑ x ∈ X, S.weight x - ∑ x ∈ X, S.load X x - (∑ x ∈ X, ∑ y ∈ X, S.price X x y) / 2

/-! ### Closed sets, sparse sets and good sets -/

/-- The subset `X` of `V` is **closed** in `V`: a line in `V \ X` of level `i` passes through fewer
than `N i` points of `X`, and a point in `V \ X` has a load of at most `a` in every finite subset
of `X`. -/
structure ClosedIn (V X : Set Ω) : Prop where
  /-- A closed subset of `V` is a subset of `V`. -/
  subset : X ⊆ V
  /-- Every line outside `X` passes through few points of `X`. -/
  line : ∀ l ∈ V, l ∉ X → ∀ T : Finset Ω, (T : Set Ω) ⊆ X → (∀ x ∈ T, S.I x l) → #T < N (S.lev l)
  /-- Every point outside `X` has a small load in `X`. -/
  point : ∀ x ∈ V, x ∉ X → ∀ F : Finset Ω, (F : Set Ω) ⊆ X → S.load F x ≤ a

/-- The capacity `N i * c i` of a line of level `i`, and `0` for points. -/
noncomputable def cap (l : Ω) : ℝ := if S.lev l = 0 then 0 else N (S.lev l) * c (S.lev l)

/-- The set `V` is `κ`-**sparse**: for every finite set `F` of lines, the loads in `F` exceed the
weight `a` by a total of at most `κ` times the sum of the capacities of the lines. -/
def Sparse (κ : ℝ) (V : Set Ω) : Prop :=
  ∀ F A : Finset Ω, (F : Set Ω) ⊆ V → (A : Set Ω) ⊆ V →
    ∑ x ∈ A, max (S.load F x - a) 0 ≤ κ * ∑ l ∈ F, S.cap l

/-- The set `V`, which can be infinite, is **good**: it is `2`-sparse, every finite closed subset
with `t` points has at least the predimension `f t`, and every finite subset is contained in a
finite closed subset. -/
structure Good (V : Set Ω) : Prop where
  /-- The set is `2`-sparse. -/
  sparse : S.Sparse 2 V
  /-- The lower bound for the predimension. -/
  low : ∀ X : Finset Ω, S.ClosedIn V X → f #(S.pts X) ≤ S.δ X
  /-- Every finite subset is contained in a finite closed subset. -/
  exists_closed : ∀ X : Finset Ω, (X : Set Ω) ⊆ V → ∃ Z : Finset Ω, X ⊆ Z ∧ S.ClosedIn V Z

/-! ### Strong sets and hulls -/

/-- The subset `A` of `V`, which can be infinite, is **strong** in `V`: it is closed in `V`, and
every finite closed set `X` that is not contained in `A` has a larger predimension than `X ∩ A`. -/
structure StrongIn (V A : Set Ω) : Prop where
  /-- A strong set is closed. -/
  closed : S.ClosedIn V A
  /-- Elements outside `A` increase the predimension. -/
  gain : ∀ X : Finset Ω, S.ClosedIn V X → ¬ (X : Set Ω) ⊆ A → S.δ (cut X A) < S.δ X

open scoped Classical in
/-- The **hull** of the finite set `X` in `V`: the least strong subset of `V` that contains `X`. It
is finite and exists for every finite subset of a good set; if there is no such set, the value is
`X`. -/
noncomputable def hull (V : Set Ω) (X : Finset Ω) : Finset Ω :=
  if h : ∃ A : Finset Ω, X ⊆ A ∧ S.StrongIn V A ∧ ∀ B : Set Ω, ↑X ⊆ B → S.StrongIn V B → ↑A ⊆ B
  then h.choose else X

/-- The **dimension** of the finite set `X` in `V` is the predimension of its hull. -/
noncomputable def dim (V : Set Ω) (X : Finset Ω) : ℝ := S.δ (S.hull V X)

/-! ### Isomorphisms -/

/-- The map `h` is an isomorphism from the subset `U` of the structure `S` onto the subset `h '' U`
of the structure `S'`. -/
structure IsoOn (S : Str Ω) (S' : Str Ω') (h : Ω → Ω') (U : Set Ω) : Prop where
  /-- The map is injective on `U`. -/
  injOn : Set.InjOn h U
  /-- The map preserves the levels. -/
  lev : ∀ x ∈ U, S'.lev (h x) = S.lev x
  /-- The map preserves the incidences. -/
  inc : ∀ x ∈ U, ∀ y ∈ U, (S'.I (h x) (h y) ↔ S.I x y)
  /-- The map preserves the edges. -/
  adj : ∀ x ∈ U, ∀ y ∈ U, (S'.R (h x) (h y) ↔ S.R x y)

/-- The group of the **automorphisms** of `S` that fix every element of the set `D`. -/
def autFix (D : Set Ω) : Subgroup (Equiv.Perm Ω) where
  carrier := {σ | (∀ x, S.lev (σ x) = S.lev x) ∧ (∀ x y, S.I (σ x) (σ y) ↔ S.I x y) ∧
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

/-! ### Edges that cost nothing -/

/-- The points `x` and `y` are **fully supported** by the set `C`: for every level `i ≥ 1` some line
of level `i` in `C` passes through both of them. If `C` is closed and does not contain `x`, then
there is exactly one such line for every `i`, and the discounts add up to the price of an edge. -/
def FullySupported (C : Set Ω) (x y : Ω) : Prop :=
  ∀ i, i ≠ 0 → ∃ l ∈ C, S.lev l = i ∧ S.I x l ∧ S.I y l

end Str

open Str in
/-- The structure `S` on the natural numbers is **rich**: it is good, and if `A` is a strong subset
of a finite good structure `S'`, then every isomorphism from `A` onto a strong subset of `S` extends
to an isomorphism from `S'` onto a strong subset of `S`. -/
structure Rich (S : Str ℕ) : Prop where
  /-- The whole structure is good. -/
  good : S.Good Set.univ
  /-- The extension property. -/
  extend : ∀ (n : ℕ) (S' : Str (Fin n)), S'.Good Set.univ → ∀ A : Set (Fin n),
    S'.StrongIn Set.univ A → ∀ g : Fin n → ℕ, IsoOn S' S g A → S.StrongIn Set.univ (g '' A) →
      ∃ h : Fin n → ℕ, IsoOn S' S h Set.univ ∧ (∀ x ∈ A, h x = g x) ∧
        S.StrongIn Set.univ (Set.range h)

end P0111
