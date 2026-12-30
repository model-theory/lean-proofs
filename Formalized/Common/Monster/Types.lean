module

public import Formalized.Common.Forking
public import Formalized.Common.Monster
public import Formalized.Common.Monster.Saturated

/-!
# Types, automorphisms and invariant sets in monster models

Let `𝕄` be a `κ`-monster model (`FirstOrder.Language.IsMonster`) for an infinite cardinal `κ`, and
let `A` be a set of fewer than `κ` elements of `𝕄`. An automorphism over `A` is an automorphism that
fixes every element of `A`.

* `FirstOrder.Language.IsMonster.sameTypeOver_iff`: two families of fewer than `κ` elements have the
  same type over `A` if and only if some automorphism over `A` maps the first to the second. For
  finite tuples see `FirstOrder.Language.IsMonster.sameTypeOver_iff_of_finite`.
* `Set.TypeDefinable`: a set of tuples is type-definable over `A` if it is an intersection of sets
  that are definable over `A`.
* `FirstOrder.Language.IsMonster.definable_of_invariant`: a definable set of finite tuples that is
  invariant under the automorphisms over `A` is definable over `A`.
* `FirstOrder.Language.IsMonster.typeDefinable_of_invariant`: a set that is type-definable over some
  set of fewer than `κ` elements and invariant under the automorphisms over `A` is type-definable
  over `A`.
* `FirstOrder.Language.IsMonster.typeDefinable_exists`: projections of type-definable sets are
  type-definable.
-/

@[expose] public section

universe u v w u₁ u₂

open Cardinal

/-! ### Types over a set in an arbitrary structure -/

namespace FirstOrder.Language

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {ι : Type u₁} {J : Type u₂}
  {A B : Set M} {a b : ι → M}

/-- The inverse of an automorphism over `A` is an automorphism over `A`. -/
theorem Equiv.symm_apply_eq_self (σ : M ≃[L] M) (hσ : ∀ c ∈ A, σ c = c) : ∀ c ∈ A, σ.symm c = c :=
  fun c hc => (congrArg σ.symm (hσ c hc)).symm.trans (σ.symm_apply_apply c)

/-- The tuples `a` and `b` have the same type over `A` if and only if `a` and `b`, each together
with the elements of `A`, have the same type. -/
theorem sameTypeOver_iff_sameType : L.SameTypeOver A a b ↔
    L.SameType (Sum.elim a ((↑) : A → M)) (Sum.elim b ((↑) : A → M)) :=
  Iff.rfl

/-- The type over the set of the members of a family `c` is the type over this family. -/
theorem sameTypeOver_range_iff {c : J → M} : L.SameTypeOver (Set.range c) a b ↔
    L.SameType (Sum.elim a c) (Sum.elim b c) := by
  refine ⟨fun h φ => h.realize_iff φ c fun i => ⟨i, rfl⟩, fun h => ?_⟩
  choose f hf using fun x : Set.range c => x.2
  have := h.comp (Sum.map id f)
  rwa [Sum.elim_comp_map, Sum.elim_comp_map, show c ∘ f = Subtype.val from funext hf] at this

/-- An automorphism over `A` preserves the types over `A`. -/
theorem Equiv.sameTypeOver (σ : M ≃[L] M) (hσ : ∀ c ∈ A, σ c = c) (a : ι → M) :
    L.SameTypeOver A a (σ ∘ a) := by
  have := σ.sameType (Sum.elim a ((↑) : A → M))
  rwa [Sum.comp_elim, show σ ∘ ((↑) : A → M) = (↑) from funext fun c => hσ c c.2] at this

/-- Tuples with the same type over `A` lie in the same sets that are definable over `A`. -/
theorem SameTypeOver.mem_iff (h : L.SameTypeOver A a b) {X : Set (ι → M)} (hX : A.Definable L X) :
    a ∈ X ↔ b ∈ X := by
  obtain ⟨φ, rfl⟩ := Set.definable_iff_exists_formula_sum.1 hX
  have := h (φ.relabel Sum.swap)
  rwa [Formula.realize_relabel, Formula.realize_relabel, Sum.elim_swap, Sum.elim_swap] at this

/-- Two tuples have the same type over `A` if and only if they lie in the same sets that are
definable over `A`. -/
theorem sameTypeOver_iff_forall_definable :
    L.SameTypeOver A a b ↔ ∀ X : Set (ι → M), A.Definable L X → (a ∈ X ↔ b ∈ X) := by
  refine ⟨fun h X hX => h.mem_iff hX, fun h φ => ?_⟩
  exact h {x | φ.Realize (Sum.elim x (↑))} (Set.definable_iff_exists_formula_sum.2
    ⟨φ.relabel Sum.swap, by simp only [Formula.realize_relabel, Sum.elim_swap]⟩)

/-- Two tuples have the same type over `A` if and only if they satisfy the same formulas of the
language with constants for the elements of `A`. -/
theorem sameTypeOver_iff_withConstants :
    L.SameTypeOver A a b ↔ ∀ φ : L[[A]].Formula ι, φ.Realize a ↔ φ.Realize b := by
  rw [sameTypeOver_iff_forall_definable]
  exact ⟨fun h φ => h _ ⟨φ, rfl⟩, by rintro h X ⟨φ, rfl⟩; exact h φ⟩

end FirstOrder.Language

/-! ### Type-definable sets -/

namespace Set

open FirstOrder FirstOrder.Language

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {ι : Type u₁} {J : Type u₂}
  {A B : Set M} {X Y : Set (ι → M)}

/-- An automorphism over `A` maps each set that is definable over `A` onto itself. -/
theorem Definable.equiv_comp_mem_iff (hX : A.Definable L X) (σ : M ≃[L] M)
    (hσ : ∀ c ∈ A, σ c = c) (x : ι → M) : σ ∘ x ∈ X ↔ x ∈ X :=
  ((σ.sameTypeOver hσ x).mem_iff hX).symm

theorem Definable.sInter_of_finite {𝓕 : Set (Set (ι → M))} (hfin : 𝓕.Finite)
    (h : ∀ X ∈ 𝓕, A.Definable L X) : A.Definable L (⋂₀ 𝓕) := by
  have := hfin.to_subtype
  rw [sInter_eq_iInter]
  exact definable_iInter_of_finite fun X : 𝓕 => h X X.2

variable (A L) in
/-- The set `X` of tuples is **type-definable** over `A`: it is the intersection of a family of sets
that are definable over `A`. In other words, `X` is defined by a set of formulas with parameters
from `A`, see `Set.typeDefinable_iff_exists_formula`. -/
def TypeDefinable (X : Set (ι → M)) : Prop :=
  ∃ 𝓕 : Set (Set (ι → M)), (∀ Y ∈ 𝓕, A.Definable L Y) ∧ X = ⋂₀ 𝓕

theorem Definable.typeDefinable (hX : A.Definable L X) : A.TypeDefinable L X :=
  ⟨{X}, by simpa using hX, by simp⟩

theorem typeDefinable_iff_exists_formula :
    A.TypeDefinable L X ↔
      ∃ Φ : Set (L.Formula (A ⊕ ι)), X = {x | ∀ φ ∈ Φ, φ.Realize (Sum.elim (↑) x)} := by
  constructor
  · rintro ⟨𝓕, h𝓕, rfl⟩
    refine ⟨{φ | {x : ι → M | φ.Realize (Sum.elim (↑) x)} ∈ 𝓕}, ext fun x => ?_⟩
    refine ⟨fun hx φ hφ => hx _ hφ, fun hx Y hY => ?_⟩
    obtain ⟨φ, rfl⟩ := definable_iff_exists_formula_sum.1 (h𝓕 Y hY)
    exact hx φ hY
  · rintro ⟨Φ, rfl⟩
    refine ⟨(fun φ : L.Formula (A ⊕ ι) => {x : ι → M | φ.Realize (Sum.elim (↑) x)}) '' Φ, ?_, ?_⟩
    · rintro _ ⟨φ, -, rfl⟩
      exact definable_iff_exists_formula_sum.2 ⟨φ, rfl⟩
    · ext x
      simp

/-- The set `X` is type-definable over `A` if and only if it contains each tuple that lies in all
supersets of `X` that are definable over `A`. -/
theorem typeDefinable_iff_forall_mem :
    A.TypeDefinable L X ↔ ∀ x, (∀ Y, A.Definable L Y → X ⊆ Y → x ∈ Y) → x ∈ X := by
  constructor
  · rintro ⟨𝓕, h𝓕, rfl⟩ x hx Y hY
    exact hx Y (h𝓕 Y hY) (sInter_subset_of_mem hY)
  · intro h
    refine ⟨{Y | A.Definable L Y ∧ X ⊆ Y}, fun Y hY => And.left hY, ?_⟩
    exact (subset_sInter fun Y hY => And.right hY).antisymm fun x hx =>
      h x fun Y hY hXY => hx Y ⟨hY, hXY⟩

theorem TypeDefinable.mono (hX : A.TypeDefinable L X) (hAB : A ⊆ B) : B.TypeDefinable L X :=
  let ⟨𝓕, h𝓕, h⟩ := hX
  ⟨𝓕, fun Y hY => (h𝓕 Y hY).mono hAB, h⟩

/-- Intersections of type-definable sets are type-definable. -/
theorem TypeDefinable.iInter {γ : Type*} {X : γ → Set (ι → M)} (hX : ∀ i, A.TypeDefinable L (X i)) :
    A.TypeDefinable L (⋂ i, X i) :=
  typeDefinable_iff_forall_mem.2 fun x hx => mem_iInter.2 fun i =>
    typeDefinable_iff_forall_mem.1 (hX i) x fun Y hY hXY => hx Y hY ((iInter_subset _ i).trans hXY)

theorem TypeDefinable.inter (hX : A.TypeDefinable L X) (hY : A.TypeDefinable L Y) :
    A.TypeDefinable L (X ∩ Y) := by
  rw [inter_eq_iInter]
  exact .iInter fun b => by cases b <;> assumption

theorem TypeDefinable.preimage_comp {X : Set (ι → M)} (hX : A.TypeDefinable L X) (f : ι → J) :
    A.TypeDefinable L ((fun x : J → M => x ∘ f) ⁻¹' X) := by
  obtain ⟨𝓕, h𝓕, rfl⟩ := hX
  refine ⟨preimage (fun x : J → M => x ∘ f) '' 𝓕, ?_, ?_⟩
  · rintro _ ⟨Y, hY, rfl⟩
    exact (h𝓕 Y hY).preimage_comp f
  · rw [sInter_image, preimage_sInter]

/-- An automorphism over `A` maps each set that is type-definable over `A` onto itself. -/
theorem TypeDefinable.equiv_comp_mem_iff (hX : A.TypeDefinable L X) (σ : M ≃[L] M)
    (hσ : ∀ c ∈ A, σ c = c) (x : ι → M) : σ ∘ x ∈ X ↔ x ∈ X := by
  obtain ⟨𝓕, h𝓕, rfl⟩ := hX
  exact forall₂_congr fun Y hY => (h𝓕 Y hY).equiv_comp_mem_iff σ hσ x

/-- The set of all tuples with the same type over `A` as `a` is type-definable over `A`. -/
theorem typeDefinable_setOf_sameTypeOver (a : ι → M) :
    A.TypeDefinable L {x | L.SameTypeOver A a x} := by
  refine typeDefinable_iff_forall_mem.2 fun x hx => sameTypeOver_iff_forall_definable.2 ?_
  intro Y hY
  by_cases haY : a ∈ Y
  · exact iff_of_true haY (hx Y hY fun y hy => (hy.mem_iff hY).1 haY)
  · exact iff_of_false haY (hx Yᶜ hY.compl fun y hy => mt (hy.mem_iff hY).2 haY)

end Set

namespace FirstOrder.Language

variable {L : Language.{u, v}}

/-- What occurs in an elementary extension `N` of a `κ`-saturated structure `M` occurs already in
`M`: for each family `c` of fewer than `κ` elements of `N` there is a family `d` in `M` that has the
same type over `A`, where `A` is a set of fewer than `κ` elements of `M`. -/
theorem IsSaturated.exists_sameTypeOver_image {κ : Cardinal.{w}} {M : Type w} [L.Structure M]
    (h : L.IsSaturated κ M) (hκ : ℵ₀ ≤ κ) {A : Set M} (hA : #A < κ) {N : Type*} [L.Structure N]
    (f : M ↪ₑ[L] N) {J : Type u₂} (hJ : lift.{w} #J < lift.{u₂} κ) (c : J → N) :
    ∃ d : J → M, L.SameTypeOver (f '' A) c (f ∘ d) := by
  obtain ⟨d, hd⟩ := h.exists_sameType_sumElim hκ (lift_lt.2 hA) hJ
    (f.sameType ((↑) : A → M)).symm c
  refine ⟨d, ?_⟩
  have := hd.trans (f.sameType _)
  rw [Sum.comp_elim] at this
  have hswap := this.comp Sum.swap
  rw [Sum.elim_swap, Sum.elim_swap] at hswap
  have hrange : f '' A = Set.range (f ∘ ((↑) : A → M)) := by
    rw [Set.range_comp, Subtype.range_coe]
  rw [hrange]
  exact sameTypeOver_range_iff.2 hswap

/-- In a `κ`-saturated structure, a set is definable over the set `A` of fewer than `κ` elements if
the set and its complement are type-definable over `A`. -/
theorem IsSaturated.definable_of_typeDefinable_compl {κ : Cardinal.{w}} {M : Type w} [L.Structure M]
    (h : L.IsSaturated κ M) (hκ : ℵ₀ ≤ κ) {A : Set M} (hA : #A < κ) {ι : Type u₁}
    (hι : lift.{w} #ι < lift.{u₁} κ) {X : Set (ι → M)} (hX : A.TypeDefinable L X)
    (hX' : A.TypeDefinable L Xᶜ) : A.Definable L X := by
  classical
  obtain ⟨𝓕, h𝓕, hX⟩ := hX
  obtain ⟨𝓖, h𝓖, hX'⟩ := hX'
  -- finitely many of the sets that define `X` and `Xᶜ` have no common element
  obtain ⟨s, hs, hempty⟩ : ∃ s : Finset (Set (ι → M)), ↑s ⊆ 𝓕 ∪ 𝓖 ∧
      ¬ (⋂₀ (s : Set (Set (ι → M)))).Nonempty := by
    by_contra! hfin
    obtain ⟨x, hx⟩ := h.sInter_nonempty hκ hA hι (𝓕 := 𝓕 ∪ 𝓖)
      (fun Y hY => hY.elim (h𝓕 Y) (h𝓖 Y)) hfin
    have h₁ : x ∈ X := hX ▸ fun Y hY => hx Y (.inl hY)
    have h₂ : x ∈ Xᶜ := hX' ▸ fun Y hY => hx Y (.inr hY)
    exact h₂ h₁
  have : X = ⋂₀ (↑s ∩ 𝓕) := by
    refine Set.Subset.antisymm (hX ▸ Set.sInter_subset_sInter Set.inter_subset_right) fun x hx => ?_
    by_contra hxX
    have h₂ : x ∈ ⋂₀ 𝓖 := hX' ▸ hxX
    exact hempty ⟨x, fun Y hY => (hs hY).elim (fun h => hx Y ⟨hY, h⟩) (h₂ Y)⟩
  rw [this]
  exact .sInter_of_finite (s.finite_toSet.subset Set.inter_subset_left) fun Y hY => h𝓕 Y hY.2

namespace IsMonster

variable {κ : Cardinal.{w}} {𝕄 : Type w} [L.Structure 𝕄] {A B : Set 𝕄} {ι : Type u₁} {J : Type u₂}

/-! ### Conjugate families -/

/-- In a monster model, two families with the same type are conjugate under an automorphism if they
have fewer than `κ` members. This version counts the elements that occur in the family. -/
theorem exists_equiv_of_mk_range_lt (h : L.IsMonster κ 𝕄) {a b : ι → 𝕄}
    (ha : #(Set.range a) < κ) (hab : L.SameType a b) : ∃ σ : 𝕄 ≃[L] 𝕄, ∀ i, σ (a i) = b i := by
  choose f hf using fun x : Set.range a => x.2
  obtain ⟨σ, hσ⟩ := h.exists_equiv (a ∘ f) (b ∘ f) ha (hab.comp f)
  refine ⟨σ, fun i => ?_⟩
  have := hσ ⟨a i, i, rfl⟩
  simp only [Function.comp_apply, hf] at this
  exact this.trans (hab.eq_iff.1 (hf _))

/-- In a monster model, two families with the same type, whose index type has fewer than `κ`
elements, are conjugate under an automorphism. The index type may lie in any universe. -/
theorem exists_equiv_of_sameType (h : L.IsMonster κ 𝕄) (hι : lift.{w} #ι < lift.{u₁} κ)
    {a b : ι → 𝕄} (hab : L.SameType a b) : ∃ σ : 𝕄 ≃[L] 𝕄, ∀ i, σ (a i) = b i :=
  h.exists_equiv_of_mk_range_lt (lift_lt.1 (mk_range_le_lift.trans_lt hι)) hab

/-- **Types are orbits.** Let `A` be a set of fewer than `κ` elements of a monster model, and let
`a` and `b` be two families of fewer than `κ` elements. They have the same type over `A` if and only
if some automorphism over `A` maps `a` to `b`. -/
theorem sameTypeOver_iff (h : L.IsMonster κ 𝕄) (hκ : ℵ₀ ≤ κ) (hA : #A < κ)
    (hι : lift.{w} #ι < lift.{u₁} κ) {a b : ι → 𝕄} :
    L.SameTypeOver A a b ↔ ∃ σ : 𝕄 ≃[L] 𝕄, (∀ c ∈ A, σ c = c) ∧ ∀ i, σ (a i) = b i := by
  constructor
  · intro hab
    obtain ⟨σ, hσ⟩ := h.exists_equiv_of_sameType (lift_mk_sum_lt hκ hι (lift_lt.2 hA))
      (sameTypeOver_iff_sameType.1 hab)
    exact ⟨σ, fun c hc => hσ (.inr ⟨c, hc⟩), fun i => hσ (.inl i)⟩
  · rintro ⟨σ, hσ, hab⟩
    obtain rfl : σ ∘ a = b := funext hab
    exact σ.sameTypeOver hσ a

/-- **Types are orbits**, for finite tuples. -/
theorem sameTypeOver_iff_of_finite [Finite ι] (h : L.IsMonster κ 𝕄) (hκ : ℵ₀ ≤ κ) (hA : #A < κ)
    {a b : ι → 𝕄} :
    L.SameTypeOver A a b ↔ ∃ σ : 𝕄 ≃[L] 𝕄, (∀ c ∈ A, σ c = c) ∧ ∀ i, σ (a i) = b i :=
  h.sameTypeOver_iff hκ hA (lift_mk_lt_of_finite hκ)

/-- **Types are orbits**, for a family `c` of parameters instead of a set. -/
theorem sameType_sumElim_iff (h : L.IsMonster κ 𝕄) (hκ : ℵ₀ ≤ κ)
    (hι : lift.{w} #ι < lift.{u₁} κ) (hJ : lift.{w} #J < lift.{u₂} κ) {a b : ι → 𝕄} {c : J → 𝕄} :
    L.SameType (Sum.elim a c) (Sum.elim b c) ↔
      ∃ σ : 𝕄 ≃[L] 𝕄, (∀ j, σ (c j) = c j) ∧ ∀ i, σ (a i) = b i := by
  rw [← sameTypeOver_range_iff,
    h.sameTypeOver_iff hκ (lift_lt.1 (mk_range_le_lift.trans_lt hJ)) hι]
  simp only [Set.forall_mem_range]

/-! ### Invariant sets -/

/-- A set of families of fewer than `κ` elements is invariant under the automorphisms over `A` if
and only if it contains with each family all families that have the same type over `A`. -/
theorem forall_equiv_iff_forall_sameTypeOver (h : L.IsMonster κ 𝕄) (hκ : ℵ₀ ≤ κ) (hA : #A < κ)
    (hι : lift.{w} #ι < lift.{u₁} κ) {X : Set (ι → 𝕄)} :
    (∀ σ : 𝕄 ≃[L] 𝕄, (∀ c ∈ A, σ c = c) → ∀ x ∈ X, σ ∘ x ∈ X) ↔
      ∀ x y : ι → 𝕄, L.SameTypeOver A x y → x ∈ X → y ∈ X := by
  refine ⟨fun hX x y hxy hx => ?_, fun hX σ hσ x hx => hX x _ (σ.sameTypeOver hσ x) hx⟩
  obtain ⟨σ, hσ, hσx⟩ := (h.sameTypeOver_iff hκ hA hι).1 hxy
  obtain rfl : σ ∘ x = y := funext hσx
  exact hX σ hσ x hx

/-- Let `X` be type-definable over some set `B` of fewer than `κ` elements. If the projection of `X`
to some of the variables is invariant under the automorphisms over `A`, then the projection is
type-definable over `A`. The two following theorems are special cases. -/
theorem typeDefinable_exists_of_invariant (h : L.IsMonster κ 𝕄) (hκ : ℵ₀ ≤ κ) (hA : #A < κ)
    (hB : #B < κ) (hι : lift.{w} #ι < lift.{u₁} κ) (hJ : lift.{w} #J < lift.{u₂} κ)
    {X : Set (ι ⊕ J → 𝕄)} (hX : B.TypeDefinable L X)
    (hinv : ∀ σ : 𝕄 ≃[L] 𝕄, (∀ c ∈ A, σ c = c) →
      ∀ x, (∃ y, Sum.elim x y ∈ X) → ∃ y, Sum.elim (σ ∘ x) y ∈ X) :
    A.TypeDefinable L {x : ι → 𝕄 | ∃ y : J → 𝕄, Sum.elim x y ∈ X} := by
  classical
  refine Set.typeDefinable_iff_forall_mem.2 fun a ha => ?_
  obtain ⟨𝓕, h𝓕, rfl⟩ := hX
  -- a point of `X` whose projection has the same type over `A` as `a`
  let 𝓩 : Set (Set (ι → 𝕄)) := {Z | A.Definable L Z ∧ a ∈ Z}
  let F : 𝓕 ⊕ 𝓩 → Set (ι ⊕ J → 𝕄) := Sum.elim (↑) fun Z => (fun x => x ∘ Sum.inl) ⁻¹' (Z : Set _)
  obtain ⟨x, hx⟩ : (⋂ i, F i).Nonempty := by
    refine h.isSaturated.iInter_nonempty hκ (A := ↑(A ∪ B))
      ((mk_union_le A B).trans_lt (add_lt_of_lt hκ hA hB)) (lift_mk_sum_lt hκ hι hJ) ?_ fun s => ?_
    · rintro (Y | Z)
      · exact (h𝓕 Y Y.2).mono Set.subset_union_right
      · exact (Z.2.1.preimage_comp Sum.inl).mono Set.subset_union_left
    · by_contra hempty
      let Z₀ : Set (ι → 𝕄) := ⋂ Z ∈ s.toRight, (Z : Set (ι → 𝕄))
      have hZ₀ : A.Definable L Z₀ := Set.definable_biInter_finset (fun Z : 𝓩 => Z.2.1) _
      refine ha Z₀ᶜ hZ₀.compl ?_ (Set.mem_iInter₂.2 fun Z _ => Z.2.2)
      rintro x ⟨y, hxy⟩ hxZ
      refine hempty ⟨Sum.elim x y, Set.mem_iInter₂.2 ?_⟩
      rintro (Y | Z) hi
      · exact hxy Y Y.2
      · exact Set.mem_iInter₂.1 hxZ Z (Finset.mem_toRight.2 hi)
  rw [Set.mem_iInter] at hx
  have hax : L.SameTypeOver A (x ∘ Sum.inl) a := sameTypeOver_iff_forall_definable.2 fun Z hZ => by
    by_cases haZ : a ∈ Z
    · exact iff_of_true (hx (.inr ⟨Z, hZ, haZ⟩)) haZ
    · exact iff_of_false (hx (.inr ⟨Zᶜ, hZ.compl, haZ⟩)) haZ
  obtain ⟨σ, hσ, hσa⟩ := (h.sameTypeOver_iff hκ hA hι).1 hax
  have := hinv σ hσ (x ∘ Sum.inl) ⟨x ∘ Sum.inr, by
    rw [Sum.elim_comp_inl_inr]
    exact fun Y hY => hx (.inl ⟨Y, hY⟩)⟩
  rwa [show σ ∘ x ∘ Sum.inl = a from funext hσa] at this

/-- **Invariant type-definable sets.** Let `X` be type-definable over some set `B` of fewer than `κ`
elements. If `X` is invariant under the automorphisms over `A`, then `X` is type-definable over `A`.
-/
theorem typeDefinable_of_invariant (h : L.IsMonster κ 𝕄) (hκ : ℵ₀ ≤ κ) (hA : #A < κ) (hB : #B < κ)
    (hι : lift.{w} #ι < lift.{u₁} κ) {X : Set (ι → 𝕄)} (hX : B.TypeDefinable L X)
    (hinv : ∀ σ : 𝕄 ≃[L] 𝕄, (∀ c ∈ A, σ c = c) → ∀ x ∈ X, σ ∘ x ∈ X) : A.TypeDefinable L X := by
  have := h.typeDefinable_exists_of_invariant (J := Empty) hκ hA hB hι (lift_mk_lt_of_finite hκ)
    (hX.preimage_comp Sum.inl) fun σ hσ x ⟨y, hy⟩ => ⟨y, by
      rw [Set.mem_preimage, Sum.elim_comp_inl] at hy ⊢
      exact hinv σ hσ x hy⟩
  simpa only [Set.mem_preimage, Sum.elim_comp_inl, exists_const, Set.ofPred_mem_eq] using this

/-- **Projections of type-definable sets** are type-definable, also if they eliminate infinitely
many (but fewer than `κ`) variables. -/
theorem typeDefinable_exists (h : L.IsMonster κ 𝕄) (hκ : ℵ₀ ≤ κ) (hA : #A < κ)
    (hι : lift.{w} #ι < lift.{u₁} κ) (hJ : lift.{w} #J < lift.{u₂} κ) {X : Set (ι ⊕ J → 𝕄)}
    (hX : A.TypeDefinable L X) :
    A.TypeDefinable L {x : ι → 𝕄 | ∃ y : J → 𝕄, Sum.elim x y ∈ X} :=
  h.typeDefinable_exists_of_invariant hκ hA hA hι hJ hX fun σ hσ x ⟨y, hy⟩ => ⟨σ ∘ y, by
    rw [← Sum.comp_elim]
    exact (hX.equiv_comp_mem_iff σ hσ _).2 hy⟩

/-- **Invariant definable sets**, for tuples of any length smaller than `κ`. -/
theorem definable_of_invariant_of_small (h : L.IsMonster κ 𝕄) (hκ : ℵ₀ ≤ κ) (hA : #A < κ)
    (hι : lift.{w} #ι < lift.{u₁} κ) {X : Set (ι → 𝕄)} (hX : (Set.univ : Set 𝕄).Definable L X)
    (hinv : ∀ σ : 𝕄 ≃[L] 𝕄, (∀ c ∈ A, σ c = c) → ∀ x ∈ X, σ ∘ x ∈ X) : A.Definable L X := by
  obtain ⟨B, -, hB⟩ := Set.definable_iff_finitely_definable.1 hX
  have hB' : #(B : Set 𝕄) < κ := (mk_lt_aleph0 _).trans_le hκ
  refine h.isSaturated.definable_of_typeDefinable_compl hκ hA hι
    (h.typeDefinable_of_invariant hκ hA hB' hι hB.typeDefinable hinv)
    (h.typeDefinable_of_invariant hκ hA hB' hι hB.compl.typeDefinable fun σ hσ x hx hσx => hx ?_)
  have := hinv σ.symm (σ.symm_apply_eq_self hσ) _ hσx
  rwa [show σ.symm ∘ σ ∘ x = x from funext fun i => σ.symm_apply_apply (x i)] at this

/-- **Invariant definable sets.** Let `X` be a set of finite tuples of elements of a monster model
that is definable with parameters. If `X` is invariant under the automorphisms over the set `A` of
fewer than `κ` elements, then `X` is definable over `A`. -/
theorem definable_of_invariant [Finite ι] (h : L.IsMonster κ 𝕄) (hκ : ℵ₀ ≤ κ) (hA : #A < κ)
    {X : Set (ι → 𝕄)} (hX : (Set.univ : Set 𝕄).Definable L X)
    (hinv : ∀ σ : 𝕄 ≃[L] 𝕄, (∀ c ∈ A, σ c = c) → ∀ x ∈ X, σ ∘ x ∈ X) : A.Definable L X :=
  h.definable_of_invariant_of_small hκ hA (lift_mk_lt_of_finite hκ) hX hinv

/-- A definable set of finite tuples is definable over the set `A` of fewer than `κ` elements if and
only if it is invariant under the automorphisms over `A`. -/
theorem definable_iff_invariant [Finite ι] (h : L.IsMonster κ 𝕄) (hκ : ℵ₀ ≤ κ) (hA : #A < κ)
    {X : Set (ι → 𝕄)} (hX : (Set.univ : Set 𝕄).Definable L X) :
    A.Definable L X ↔ ∀ σ : 𝕄 ≃[L] 𝕄, (∀ c ∈ A, σ c = c) → ∀ x ∈ X, σ ∘ x ∈ X :=
  ⟨fun hX σ hσ x hx => (hX.equiv_comp_mem_iff σ hσ x).2 hx, h.definable_of_invariant hκ hA hX⟩

/-- **Invariant definable sets**, for sets of elements instead of tuples. -/
theorem definable₁_of_invariant (h : L.IsMonster κ 𝕄) (hκ : ℵ₀ ≤ κ) (hA : #A < κ) {X : Set 𝕄}
    (hX : (Set.univ : Set 𝕄).Definable₁ L X)
    (hinv : ∀ σ : 𝕄 ≃[L] 𝕄, (∀ c ∈ A, σ c = c) → ∀ x ∈ X, σ x ∈ X) : A.Definable₁ L X :=
  h.definable_of_invariant hκ hA hX fun σ hσ x hx => hinv σ hσ (x 0) hx

end IsMonster

end FirstOrder.Language
