module

public import Formalized.Common.TupleSpaceNIP
public import Formalized.Common.FinitelyAdditivePacking
public import Formalized.P0057.Defs

/-!
# P0057: the definable group in the calculus of definable maps

Let `X ⊆ Uⁿ` be a group that is definable over the elementary substructure `M` of `U`. This file
makes the calculus of `Formalized.Common.DefinableOver` and `Formalized.Common.TupleSpace`
available for the elements of `X`. In the following files *`M`-definable* refers to this calculus.

* The multiplication and the inverse of `X` are `M`-definable (`P0057.definableOver_mul`,
  `P0057.definableOver_inv`), and `X` is a space of tuples in the sense of
  `FirstOrder.Language.TupleSpace`.
* `P0057.mem_points_iff`: the elements of `X(M)` are the points that are definable over `M`. They
  form a subgroup `P0057.pointsSubgroup`.
* `P0057.exists_fiber`, `P0057.isDefinableSubset_fiber`: the subsets of `X` that are definable with
  parameters from `U` are the fibers of the `M`-definable relations.
* `P0057.IsInvariantMeasure`: an invariant Keisler measure on `X`.
-/

@[expose] public section

universe u v w

open Cardinal FirstOrder FirstOrder.Language Set

namespace P0057

variable {L : Language.{u, v}} {U : Type w} [L.Structure U] {n : ℕ} {X : Set (Fin n → U)} [Group X]
  {A B : Set U} {Z : Type*} [PlotSpace L U Z]

/-! ### The operations of the group -/

/-- The multiplication of a definable group is a definable map. -/
@[fun_prop]
theorem definableOver_mul [hX : Fact (IsDefinableGroup L X A)] {f g : Z → X}
    (hf : L.DefinableOver A f) (hg : L.DefinableOver A g) :
    L.DefinableOver A fun z => f z * g z := by
  have hG : L.DefinableOver A fun z : (Fin n ⊕ Fin n) ⊕ Fin n → U => ∃ a b : X,
      z ∘ Sum.inl ∘ Sum.inl = a ∧ z ∘ Sum.inl ∘ Sum.inr = b ∧ z ∘ Sum.inr = (a * b : X) :=
    definableOver_iff_definable.2 hX.out.2
  refine DefinableOver.subtype_iff.2 (.pi fun i => .of_graph ?_)
  have h₁ : L.DefinableOver A fun p : Z × U => ∃ v : Fin n → U,
      (∃ a b : X, (f p.1 : Fin n → U) = a ∧ (g p.1 : Fin n → U) = b ∧ v = (a * b : X)) ∧
        v i = p.2 := by
    refine .exists_tuple (.and ?_ (by fun_prop))
    exact hG.comp (g := fun q : (Z × U) × (Fin n → U) =>
      Sum.elim (Sum.elim (f q.1.1 : Fin n → U) (g q.1.1)) q.2) (by fun_prop)
  refine (congrArg (L.DefinableOver A) (funext fun p => propext ?_)).mp h₁
  constructor
  · rintro ⟨v, ⟨a, b, ha, hb, rfl⟩, hv⟩
    rwa [Subtype.ext ha, Subtype.ext hb]
  · exact fun h => ⟨_, ⟨_, _, rfl, rfl, rfl⟩, h⟩

variable (M : L.ElementarySubstructure U) [hX : Fact (IsDefinableGroup L X (M : Set U))]

include M hX in
theorem isDefinableSetOver_group : L.IsDefinableSetOver (M : Set U) X :=
  isDefinableSetOver_iff_definable.2 hX.out.1

instance : TupleSpace L (M : Set U) X :=
  tupleSpace_of_isDefinableSetOver M (isDefinableSetOver_group M) ⟨_, (1 : X).2⟩

variable {M}

/-- The inverse of a definable group is a definable map. -/
@[fun_prop]
theorem definableOver_inv {f : Z → X} (hf : L.DefinableOver (M : Set U) f) :
    L.DefinableOver (M : Set U) fun z => (f z)⁻¹ := by
  refine DefinableOver.subtype_iff.2 (.pi fun i => .of_graph ?_)
  have h₁ : L.DefinableOver (M : Set U) fun p : Z × U => ∃ y : X, f p.1 * y * f p.1 = f p.1 ∧
      (y : Fin n → U) i = p.2 := by
    have h₂ : L.DefinableOver (M : Set U) fun q : (Z × U) × X => (q.2 : Fin n → U) i :=
      (DefinableOver.apply i).comp (DefinableOver.subtype_val .snd)
    fun_prop
  refine (congrArg (L.DefinableOver (M : Set U)) (funext fun p => propext ?_)).mp h₁
  constructor
  · rintro ⟨y, hy, hy'⟩
    rwa [← eq_inv_of_mul_eq_one_right (mul_eq_right.1 hy)]
  · exact fun h => ⟨_, by simp, h⟩

theorem isPointOver_one : L.IsPointOver (M : Set U) (1 : X) := by
  obtain ⟨x, hx, hxM⟩ := exists_isPointOver_mem M (S := {x : X | x * x = x})
    (by unfold IsDefinableSetOver; fun_prop) ⟨1, mul_one 1⟩
  rwa [mul_eq_left.1 hx] at hxM

/-! ### The points over `M` -/

omit [Group X] hX in
theorem mem_points_iff {g : X} : g ∈ points X M ↔ L.IsPointOver (M : Set U) g :=
  (isPointOver_tuple_iff M).symm

variable (X M) in
/-- The elements of `X(M)` form a subgroup. -/
def pointsSubgroup : Subgroup X where
  carrier := {g | L.IsPointOver (M : Set U) g}
  mul_mem' hg hh := (hg.prodMk hh).map (f := fun p : X × X => p.1 * p.2) (by fun_prop)
  one_mem' := isPointOver_one
  inv_mem' hg := hg.map (f := fun x : X => x⁻¹) (by fun_prop)

theorem mem_pointsSubgroup {g : X} : g ∈ pointsSubgroup X M ↔ L.IsPointOver (M : Set U) g := Iff.rfl

/-! ### Definable subsets -/

/-- For a set of parameters that contains `M`, a subset of `X` is definable in the usual sense if
and only if it is definable in the sense of the calculus. -/
theorem isDefinableSubset_iff (h : (M : Set U) ⊆ B) {S : Set X} :
    IsDefinableSubset L B S ↔ L.IsDefinableSetOver B S := by
  constructor
  · intro hS
    have h₁ := (isDefinableSetOver_iff_definable.2 hS).preimage (f := fun x : X => (x : Fin n → U))
      (by fun_prop)
    simpa using h₁
  · intro hS
    obtain ⟨r, hr, hr'⟩ := exists_retraction M (isDefinableSetOver_group M) ⟨_, (1 : X).2⟩
    have h₁ := ((isDefinableSetOver_group (X := X) M).mono h).inter (hS.preimage (hr.mono h))
    refine isDefinableSetOver_iff_definable.1 ((congrArg (L.IsDefinableSetOver B) ?_).mp h₁)
    ext x
    constructor
    · rintro ⟨hx, hx'⟩
      exact ⟨⟨x, hx⟩, by rwa [mem_preimage, hr' ⟨x, hx⟩] at hx', rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.2, by rwa [mem_preimage, hr' x]⟩

theorem isDefinableSubset_iff_over {S : Set X} :
    IsDefinableSubset L (M : Set U) S ↔ L.IsDefinableSetOver (M : Set U) S :=
  isDefinableSubset_iff subset_rfl

variable (M) in
include hX in
theorem isDefinableSubset_univ_iff {S : Set X} :
    IsDefinableSubset L univ S ↔ L.IsDefinableSetOver (univ : Set U) S :=
  isDefinableSubset_iff (subset_univ (M : Set U))

variable (M) in
omit [Group X] hX in
/-- Every definable subset of `X` is a fiber of an `M`-definable relation. -/
theorem exists_fiber {S : Set X} (hS : IsDefinableSubset L univ S) :
    ∃ (m : ℕ) (c : Fin m → U) (R : Set ((Fin m → U) × X)),
      L.IsDefinableSetOver (M : Set U) R ∧ {x | (c, x) ∈ R} = S := by
  obtain ⟨m, c, F, -, hF, hFc⟩ := (isDefinableSetOver_iff_definable.2 hS).exists_family
  have hF' := hF.mono (empty_subset (M : Set U))
  refine ⟨m, c, {p | (p.2 : Fin n → U) ∈ F p.1}, ?_, ?_⟩
  · change L.DefinableOver (M : Set U) fun p : (Fin m → U) × X => (p.2 : Fin n → U) ∈ F p.1
    fun_prop
  · ext x
    simp [hFc]

/-- The fibers of an `M`-definable relation are definable. -/
theorem isDefinableSubset_fiber {Y : Type*} [PlotSpace L U Y] [TupleSpace L (M : Set U) Y]
    {R : Set (Y × X)} (hR : L.IsDefinableSetOver (M : Set U) R) (y : Y) :
    IsDefinableSubset L univ {x | (y, x) ∈ R} := by
  rw [isDefinableSubset_univ_iff M]
  exact (hR.mono (subset_univ _)).preimage
    ((IsPointOver.univ (A := (M : Set U)) y).const.prodMk .id)

/-! ### Invariant measures -/

variable (L X M) in
/-- The Boolean algebra of the definable subsets of `X`. -/
def definableSubsets : BooleanSubalgebra (Set X) where
  carrier := {S | IsDefinableSubset L univ S}
  supClosed' S hS S' hS' := by
    rw [mem_ofPred_eq, isDefinableSubset_univ_iff M] at *
    exact hS.union hS'
  infClosed' S hS S' hS' := by
    rw [mem_ofPred_eq, isDefinableSubset_univ_iff M] at *
    exact hS.inter hS'
  compl_mem' {S} hS := by
    change IsDefinableSubset L univ S at hS
    change IsDefinableSubset L univ Sᶜ
    rw [isDefinableSubset_univ_iff M] at *
    exact hS.compl
  bot_mem' := by
    change IsDefinableSubset L univ (∅ : Set X)
    rw [isDefinableSubset_univ_iff M]
    exact .const_prop False

theorem mem_definableSubsets {S : Set X} :
    S ∈ definableSubsets L X M ↔ IsDefinableSubset L univ S := Iff.rfl

variable (M) in
/-- An **invariant Keisler measure** on `X`: a finitely additive probability measure on the
definable subsets that is invariant under left translation. -/
structure IsInvariantMeasure (μ : Set X → ℝ) : Prop where
  isFinAddProb : IsFinAddProb (definableSubsets L X M) μ
  preimage_mul : ∀ (g : X) (S : Set X), IsDefinableSubset L univ S → μ ((g * ·) ⁻¹' S) = μ S

variable (M) in
include hX in
theorem IsDefinablyAmenable.exists_isInvariantMeasure (h : IsDefinablyAmenable L X) :
    ∃ μ : Set X → ℝ, IsInvariantMeasure M μ := by
  obtain ⟨μ, h₁, h₂, h₃, h₄⟩ := h
  refine ⟨μ, ⟨h₁, h₂, fun S hS S' hS' => h₃ S S' hS hS'⟩, fun g S hS => ?_⟩
  rw [← h₄ g⁻¹ S hS, image_mul_left, inv_inv]

end P0057
