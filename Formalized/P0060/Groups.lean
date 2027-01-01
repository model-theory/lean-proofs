module

public import Formalized.Common.NSOP1.DefinableClosure
public import Formalized.P0060.Basic

/-!
# Type-definable groups in a monster model

* `P0060.TypeDefinableGroup L E Γ`: the group `Γ` is type-definable over the set `E`. Definable
  groups are a special case (`P0060.DefinableGroup.toTypeDefinableGroup`).
* `P0060.TypeDefinableGroup.exists_mulEquiv`: automorphisms of the monster model over `E` act on the
  group by group automorphisms. We write `P0060.TypeDefinableGroup.Induces G σ f` if the
  automorphism `σ` of the monster model induces the automorphism `f` of the group.
* `P0060.TypeDefinableGroup.coordSet_mul_subset`, `P0060.TypeDefinableGroup.coordSet_inv_subset`:
  the coordinates of a product and of an inverse are in the definable closure of `E` and the
  coordinates of the factors.
* `P0060.TypeDefinableGroup.typeDefinable_mul_set`,
  `P0060.TypeDefinableGroup.typeDefinable_inv_set`, `P0060.TypeDefinableGroup.definable_mul_set`:
  products and inverses of type-definable sets are type-definable, and products of definable sets
  are definable.
* `P0060.TypeDefinableGroup.Realizes 𝒱 B g`: the element `g` realizes over `B` the limit type of the
  ultrafilter `𝒱` on the group.
* `P0060.TypeDefinableGroup.Realizes.mul`: let `𝒰` be concentrated on elements with coordinates in
  `B`. If `b` realizes the limit type of `𝒱` over `B` and `a` realizes the limit type of `𝒰` over
  `B` and `b`, then `a * b` realizes over `B` the limit type of the ultrafilter that contains `S` if
  and only if `x * y ∈ S` for `𝒰`-almost all `x` and `𝒱`-almost all `y`. This is a special case of
  `P0060.TypeDefinableGroup.Realizes.realize_triple_iff`, which describes the type of a triple such
  as `a`, `b`, `a * b` or `a`, `b`, `a⁻¹ * b`.
-/

@[expose] public section

universe u v w w' u₁ u₂

open Cardinal FirstOrder FirstOrder.Language Set Filter

namespace P0060

/-! ### Type-definable sets -/

section TypeDefinable

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {E : Set 𝕄} {ι : Type u₁} {J : Type u₂}

/-- The union of two sets that are type-definable over `E` is type-definable over `E`. -/
theorem typeDefinable_union {X Y : Set (ι → 𝕄)} (hX : E.TypeDefinable L X)
    (hY : E.TypeDefinable L Y) : E.TypeDefinable L (X ∪ Y) := by
  rw [typeDefinable_iff_forall_mem] at hX hY ⊢
  intro x hx
  by_contra hxy
  obtain ⟨hxX, hxY⟩ := not_or.1 hxy
  have h₁ := mt (hX x) hxX
  have h₂ := mt (hY x) hxY
  push Not at h₁ h₂
  obtain ⟨X', hX', hXX', hxX'⟩ := h₁
  obtain ⟨Y', hY', hYY', hxY'⟩ := h₂
  exact (hx _ (hX'.union hY') (union_subset_union hXX' hYY')).elim hxX' hxY'

variable (L E) in
/-- The condition that two finite subtuples are equal is definable. -/
theorem definable_setOf_comp_eq [Finite ι] (f g : ι → J) :
    E.Definable L {x : J → 𝕄 | x ∘ f = x ∘ g} := by
  refine (empty_definable_iff.2 ⟨Formula.iInf fun i => (Term.var (f i)).equal (Term.var (g i)),
    ?_⟩).mono (empty_subset E)
  ext x
  simp [funext_iff]

/-- In a monster model the set of the subtuples of the elements of a type-definable set is
type-definable. -/
theorem typeDefinable_image_comp {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ]
    [SmallerThan κ E] [Finite ι] [SmallerThan κ J] {X : Set (J → 𝕄)} (hX : E.TypeDefinable L X)
    (f : ι → J) : E.TypeDefinable L ((fun x : J → 𝕄 => x ∘ f) '' X) := by
  convert (BigMonster.isMonster (L := L) (𝕄 := 𝕄)).typeDefinable_exists
    RegularUncountable.aleph0_lt.le (SmallerThan.mk_lt κ E) (SmallerThan.lift_mk_lt κ ι)
    (SmallerThan.lift_mk_lt κ J) ((hX.preimage_comp Sum.inr).inter
      (definable_setOf_comp_eq L E (Sum.inr ∘ f) Sum.inl).typeDefinable) using 1
  rfl

end TypeDefinable

/-! ### Type-definable groups -/

/-- The group `Γ` is **type-definable over the set `E`** in the `L`-structure `𝕄`: the elements of
`Γ` are represented by tuples of elements of `𝕄` of a fixed length `n`, different elements by
different tuples, and both the set of these tuples and the graph of the multiplication are
type-definable over `E`. -/
structure TypeDefinableGroup (L : Language.{u, v}) {𝕄 : Type w} [L.Structure 𝕄] (E : Set 𝕄)
    (Γ : Type w') [Group Γ] where
  /-- The length of the tuples that represent the elements of the group. -/
  n : ℕ
  /-- The tuple that represents an element of the group. -/
  coord : Γ → Fin n → 𝕄
  coord_injective : Function.Injective coord
  typeDefinable_range : E.TypeDefinable L (range coord)
  typeDefinable_mul : E.TypeDefinable L {x : (Fin n ⊕ Fin n) ⊕ Fin n → 𝕄 |
    ∃ g h : Γ, x = Sum.elim (Sum.elim (coord g) (coord h)) (coord (g * h))}

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {E A B M : Set 𝕄} {Γ : Type w'}
  [Group Γ]

/-- A group that is definable over `E` is type-definable over `E`. -/
def DefinableGroup.toTypeDefinableGroup (G : DefinableGroup L E Γ) : TypeDefinableGroup L E Γ where
  n := G.n
  coord := G.coord
  coord_injective := G.coord_injective
  typeDefinable_range := G.definable_range.typeDefinable
  typeDefinable_mul := G.definable_mul.typeDefinable

namespace TypeDefinableGroup

variable (G : TypeDefinableGroup L E Γ)

/-- The set of the coordinates of an element of the group. -/
abbrev coordSet (g : Γ) : Set 𝕄 := range (G.coord g)

/-! ### The action of the automorphisms -/

/-- Automorphisms of `𝕄` over `E` act on the group by group automorphisms. -/
theorem exists_mulEquiv {σ : 𝕄 ≃[L] 𝕄} (hσ : σ.Fixes E) :
    ∃ f : Γ ≃* Γ, ∀ g, G.coord (f g) = σ ∘ G.coord g := by
  -- an automorphism over `E` maps the set of the tuples that represent elements onto itself
  have key (τ : 𝕄 ≃[L] 𝕄) (hτ : τ.Fixes E) (g : Γ) : ∃ g', G.coord g' = τ ∘ G.coord g :=
    (G.typeDefinable_range.equiv_comp_mem_iff τ hτ _).2 (mem_range_self g)
  choose f hf using key σ hσ
  choose f' hf' using key σ.symm hσ.symm
  refine ⟨{ toFun := f, invFun := f', left_inv := fun g => ?_, right_inv := fun g => ?_,
            map_mul' := fun g h => ?_ }, hf⟩
  · exact G.coord_injective (by rw [hf', hf, Language.Equiv.symm_comp_comp])
  · exact G.coord_injective (by rw [hf, hf', Language.Equiv.comp_symm_comp])
  · -- it also maps the graph of the multiplication onto itself
    obtain ⟨g', h', hgh⟩ := (G.typeDefinable_mul.equiv_comp_mem_iff σ hσ _).2 ⟨g, h, rfl⟩
    rw [Sum.comp_elim, Sum.comp_elim, ← hf, ← hf, ← hf, Sum.elim_eq_iff, Sum.elim_eq_iff] at hgh
    rw [G.coord_injective hgh.1.1, G.coord_injective hgh.1.2, G.coord_injective hgh.2]

/-- The automorphism `σ` of `𝕄` **induces** the automorphism `f` of the group. -/
def Induces (σ : 𝕄 ≃[L] 𝕄) (f : Γ ≃* Γ) : Prop :=
  ∀ g, G.coord (f g) = σ ∘ G.coord g

/-- If `a` and `b` are conjugate over a set that contains `E`, then some automorphism over this set
acts on the group in such a way that `a` is mapped to `b`. -/
theorem exists_mulEquiv_of_conjOver (hE : E ⊆ B) {a b : Γ}
    (h : L.ConjOver B (G.coord a) (G.coord b)) : ∃ (σ : 𝕄 ≃[L] 𝕄) (f : Γ ≃* Γ), σ.Fixes B ∧
      G.Induces σ f ∧ f a = b := by
  obtain ⟨σ, hσ, hab⟩ := h
  obtain ⟨f, hf⟩ := G.exists_mulEquiv (hσ.mono hE)
  exact ⟨σ, f, hσ, hf, G.coord_injective ((hf a).trans hab)⟩

/-- A set `X` that is type-definable over `E` contains all conjugates of its elements. -/
theorem mem_of_conjOver {X : Set Γ} (hX : E.TypeDefinable L (G.coord '' X)) {a b : Γ}
    (h : L.ConjOver E (G.coord a) (G.coord b)) (ha : a ∈ X) : b ∈ X := by
  obtain ⟨σ, hσ, hab⟩ := h
  rw [← G.coord_injective.mem_set_image, ← hab, hX.equiv_comp_mem_iff σ hσ]
  exact mem_image_of_mem _ ha

section Action

variable {σ τ : 𝕄 ≃[L] 𝕄} {f f' : Γ ≃* Γ}

namespace Induces

variable {G}

theorem image_coordSet (h : G.Induces σ f) (g : Γ) : σ '' G.coordSet g = G.coordSet (f g) := by
  rw [coordSet, coordSet, h g, range_comp]

/-- If `σ` fixes the coordinates of `g`, then `f` fixes `g`. -/
theorem apply_eq (h : G.Induces σ f) (hσ : σ.Fixes B) {g : Γ} (hg : G.coordSet g ⊆ B) : f g = g :=
  G.coord_injective ((h g).trans (Equiv.fixes_range_iff.1 (hσ.mono hg)))

/-- If `f` fixes `g`, then `σ` fixes the coordinates of `g`. -/
theorem fixes (h : G.Induces σ f) {g : Γ} (hg : f g = g) : σ.Fixes (G.coordSet g) :=
  Equiv.fixes_range_iff.2 (by rw [← h g, hg])

theorem trans (h : G.Induces σ f) (h' : G.Induces τ f') : G.Induces (τ.comp σ) (f.trans f') :=
  fun g => by
    rw [MulEquiv.trans_apply, h', h]
    rfl

theorem symm (h : G.Induces σ f) : G.Induces σ.symm f.symm := fun g => by
  rw [← σ.symm_comp_comp (G.coord (f.symm g)), ← h, f.apply_symm_apply]

theorem conjOver (h : G.Induces σ f) (hσ : σ.Fixes B) (g : Γ) :
    L.ConjOver B (G.coord g) (G.coord (f g)) := ⟨σ, hσ, (h g).symm⟩

end Induces

/-- If `a` and `b` are conjugate over `B` and `x`, then an automorphism over `B` acts on the group
in such a way that `x` is fixed and `a` is mapped to `b`. -/
theorem exists_induces_of_conjOver (hE : E ⊆ B) {x a b : Γ}
    (h : L.ConjOver (B ∪ G.coordSet x) (G.coord a) (G.coord b)) :
    ∃ (σ : 𝕄 ≃[L] 𝕄) (f : Γ ≃* Γ), σ.Fixes B ∧ G.Induces σ f ∧ f x = x ∧ f a = b := by
  obtain ⟨σ, f, hσ, hf, hfa⟩ := G.exists_mulEquiv_of_conjOver (hE.trans subset_union_left) h
  exact ⟨σ, f, hσ.mono subset_union_left, hf, hf.apply_eq hσ subset_union_right, hfa⟩

end Action

/-! ### The coordinates of products and inverses -/

/-- If the tuple of `g` lies in `A`, then it lies in the definable closure of `A`. -/
theorem coordSet_subset_dcl {A : Set 𝕄} {g : Γ} (h : G.coordSet g ⊆ A) :
    G.coordSet g ⊆ L.dcl 𝕄 A :=
  h.trans (subset_dcl A)

section BigMonster

variable {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ]

include κ

/-- Let `A` be a small set that contains `E`. The coordinates of `g` are in the definable closure of
`A` if and only if `g` is fixed by all automorphisms of the group that come from automorphisms of
`𝕄` over `A`. -/
theorem coordSet_subset_dcl_iff [SmallerThan κ A] (hE : E ⊆ A) {g : Γ} :
    G.coordSet g ⊆ L.dcl 𝕄 A ↔ ∀ (σ : 𝕄 ≃[L] 𝕄) (f : Γ ≃* Γ), σ.Fixes A → G.Induces σ f →
      f g = g := by
  constructor
  · exact fun hg σ f hσ hf => hf.apply_eq hσ.dcl hg
  · rintro h _ ⟨i, rfl⟩
    refine mem_dcl_iff_forall_fixes.2 fun σ hσ => ?_
    obtain ⟨f, hf⟩ := G.exists_mulEquiv (hσ.mono hE)
    have hg := hf g
    rw [h σ f hσ hf] at hg
    exact (congrFun hg i).symm

/-- Let `A` be a small set that contains `E`. If the coordinates of `g` and `h` are in the definable
closure of `A`, then so are the coordinates of `g * h`. -/
theorem coordSet_mul_subset [SmallerThan κ A] (hE : E ⊆ A) {g h : Γ}
    (hg : G.coordSet g ⊆ L.dcl 𝕄 A) (hh : G.coordSet h ⊆ L.dcl 𝕄 A) :
    G.coordSet (g * h) ⊆ L.dcl 𝕄 A := by
  rw [G.coordSet_subset_dcl_iff hE] at hg hh ⊢
  intro σ f hσ hf
  rw [map_mul, hg σ f hσ hf, hh σ f hσ hf]

/-- Let `A` be a small set that contains `E`. If the coordinates of `g` are in the definable closure
of `A`, then so are the coordinates of `g⁻¹`. -/
theorem coordSet_inv_subset [SmallerThan κ A] (hE : E ⊆ A) {g : Γ}
    (hg : G.coordSet g ⊆ L.dcl 𝕄 A) : G.coordSet g⁻¹ ⊆ L.dcl 𝕄 A := by
  rw [G.coordSet_subset_dcl_iff hE] at hg ⊢
  intro σ f hσ hf
  rw [map_inv, hg σ f hσ hf]

/-- The coordinates of the identity element are in the definable closure of each small set that
contains `E`. -/
theorem coordSet_one_subset [SmallerThan κ A] (hE : E ⊆ A) : G.coordSet 1 ⊆ L.dcl 𝕄 A := by
  rw [G.coordSet_subset_dcl_iff hE]
  exact fun σ f _ _ => map_one f

/-- The elements whose coordinates belong to a given model are closed under multiplication. -/
theorem coordSet_mul_subset_model [IsModelSet L M] [SmallerThan κ M] (hE : E ⊆ M) {g h : Γ}
    (hg : G.coordSet g ⊆ M) (hh : G.coordSet h ⊆ M) : G.coordSet (g * h) ⊆ M := by
  have hM := IsModelSet.dcl_eq (L := L) M
  exact (G.coordSet_mul_subset hE (hg.trans hM.superset) (hh.trans hM.superset)).trans hM.subset

/-- The elements whose coordinates belong to a given model are closed under inverses. -/
theorem coordSet_inv_subset_model [IsModelSet L M] [SmallerThan κ M] (hE : E ⊆ M) {g : Γ}
    (hg : G.coordSet g ⊆ M) : G.coordSet g⁻¹ ⊆ M := by
  have hM := IsModelSet.dcl_eq (L := L) M
  exact (G.coordSet_inv_subset hE (hg.trans hM.superset)).trans hM.subset

/-- If the small set `A` contains `E` and the coordinates of `a` and `b`, then the coordinates of
`a⁻¹ * b` are in the definable closure of `A`. -/
theorem coordSet_inv_mul_subset [SmallerThan κ A] (hE : E ⊆ A) {a b : Γ}
    (ha : G.coordSet a ⊆ A) (hb : G.coordSet b ⊆ A) : G.coordSet (a⁻¹ * b) ⊆ L.dcl 𝕄 A :=
  G.coordSet_mul_subset hE (G.coordSet_inv_subset hE (G.coordSet_subset_dcl ha))
    (G.coordSet_subset_dcl hb)

/-- Let `E` be a good base. If `a` is Kim-independent from `B` over `E`, then `a⁻¹` is
Kim-independent from `B` over `E`. -/
theorem kimIndepSet_inv [IsNSOP1In L 𝕄] [IsGoodBase L E] [SmallerThan κ E] [SmallerThan κ B]
    {a : Γ} (h : L.KimIndepSet E (G.coordSet a) B) : L.KimIndepSet E (G.coordSet a⁻¹) B :=
  kimIndepSet_of_subset_dcl h (G.coordSet_inv_subset subset_union_left
    (G.coordSet_subset_dcl subset_union_right)) (subset_union_right.trans (subset_dcl _))

end BigMonster

/-! ### Products and inverses of type-definable sets -/

section Products

open scoped Pointwise

variable {X Y : Set Γ}

/-- The graph of the multiplication on `X × Y`. -/
def mulGraph (X Y : Set Γ) : Set ((Fin G.n ⊕ Fin G.n) ⊕ Fin G.n → 𝕄) :=
  {x | ∃ g ∈ X, ∃ h ∈ Y, x = Sum.elim (Sum.elim (G.coord g) (G.coord h)) (G.coord (g * h))}

/-- The graph of the multiplication on `X × Y` is type-definable if `X` and `Y` are. -/
theorem typeDefinable_mulGraph (hX : E.TypeDefinable L (G.coord '' X))
    (hY : E.TypeDefinable L (G.coord '' Y)) : E.TypeDefinable L (G.mulGraph X Y) := by
  convert G.typeDefinable_mul.inter ((hX.preimage_comp (Sum.inl ∘ Sum.inl)).inter
    (hY.preimage_comp (Sum.inl ∘ Sum.inr))) using 1
  ext x
  constructor
  · rintro ⟨g, hg, h, hh, rfl⟩
    exact ⟨⟨g, h, rfl⟩, ⟨g, hg, rfl⟩, ⟨h, hh, rfl⟩⟩
  · rintro ⟨⟨g, h, rfl⟩, ⟨g', hg', hgg'⟩, ⟨h', hh', hhh'⟩⟩
    obtain rfl := G.coord_injective hgg'
    obtain rfl := G.coord_injective hhh'
    exact ⟨_, hg', _, hh', rfl⟩

/-- The set of the tuples of all elements of the group is type-definable. -/
theorem typeDefinable_univ : E.TypeDefinable L (G.coord '' univ) := by
  rw [image_univ]
  exact G.typeDefinable_range

variable {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ] [SmallerThan κ E]

include κ

/-- The neutral element is definable. -/
theorem definable_one : E.Definable L (G.coord '' {1}) := by
  have h (i : Fin G.n) : E.Definable L {x : Fin G.n → 𝕄 | x i = G.coord 1 i} :=
    Definable.preimage_comp (fun _ : Fin 1 => i)
      (mem_dcl_iff.1 (G.coordSet_one_subset Subset.rfl ⟨i, rfl⟩))
  convert definable_iInter_of_finite h using 1
  ext x
  simp [funext_iff]

variable {G}

/-- The product of two type-definable sets is type-definable. -/
theorem typeDefinable_mul_set (hX : E.TypeDefinable L (G.coord '' X))
    (hY : E.TypeDefinable L (G.coord '' Y)) : E.TypeDefinable L (G.coord '' (X * Y)) := by
  convert typeDefinable_image_comp (G.typeDefinable_mulGraph hX hY) Sum.inr using 1
  ext z
  constructor
  · rintro ⟨_, ⟨g, hg, h, hh, rfl⟩, rfl⟩
    exact ⟨_, ⟨g, hg, h, hh, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨g, hg, h, hh, rfl⟩, rfl⟩
    exact ⟨g * h, ⟨g, hg, h, hh, rfl⟩, rfl⟩

/-- The set of the inverses of the elements of a type-definable set is type-definable. -/
theorem typeDefinable_inv_set (hX : E.TypeDefinable L (G.coord '' X)) :
    E.TypeDefinable L (G.coord '' X⁻¹) := by
  convert typeDefinable_image_comp ((G.typeDefinable_mulGraph hX G.typeDefinable_univ).inter
    (G.definable_one.typeDefinable.preimage_comp Sum.inr)) (Sum.inl ∘ Sum.inr) using 1
  ext z
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨_, ⟨⟨g⁻¹, hg, g, mem_univ g, rfl⟩, ⟨1, rfl, by simp⟩⟩, rfl⟩
  · rintro ⟨_, ⟨⟨g, hg, h, -, rfl⟩, ⟨_, rfl, h₁⟩⟩, rfl⟩
    have h₁ : 1 = g * h := G.coord_injective h₁
    refine ⟨h, ?_, rfl⟩
    rwa [Set.mem_inv, ← eq_inv_of_mul_eq_one_left h₁.symm]

/-- The graph of the multiplication on `X × Y` is definable if `X` and `Y` are. -/
theorem definable_mulGraph (hX : E.Definable L (G.coord '' X))
    (hY : E.Definable L (G.coord '' Y)) : E.Definable L (G.mulGraph X Y) := by
  refine (BigMonster.isSaturated (L := L) (𝕄 := 𝕄)).definable_of_typeDefinable_compl
    RegularUncountable.aleph0_lt.le (SmallerThan.mk_lt κ E) (SmallerThan.lift_mk_lt κ _)
    (G.typeDefinable_mulGraph hX.typeDefinable hY.typeDefinable) ?_
  -- a triple `(x, y, z)` is not in the graph if `x` or `y` is not in the given set, or if `z` is
  -- different from the product of `x` and `y`
  let S : Set (((Fin G.n ⊕ Fin G.n) ⊕ Fin G.n) ⊕ Fin G.n → 𝕄) :=
    (fun x => x ∘ Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) ⁻¹' G.mulGraph X Y ∩
      {x | x ∘ Sum.inr = x ∘ (Sum.inl ∘ Sum.inr)}ᶜ
  have hS : E.TypeDefinable L S :=
    ((G.typeDefinable_mulGraph hX.typeDefinable hY.typeDefinable).preimage_comp _).inter
      (definable_setOf_comp_eq L E _ _).compl.typeDefinable
  convert typeDefinable_union ((hX.preimage_comp (Sum.inl ∘ Sum.inl)).inter
    (hY.preimage_comp (Sum.inl ∘ Sum.inr))).compl.typeDefinable
      (typeDefinable_image_comp hS Sum.inl) using 1
  ext x
  constructor
  · refine fun hx => or_iff_not_imp_left.2 fun hxy => ?_
    obtain ⟨⟨g, hg, hgx⟩, h, hh, hhx⟩ := not_not.1 hxy
    have hx' : x = Sum.elim (Sum.elim (G.coord g) (G.coord h)) (x ∘ Sum.inr) := by
      rw [hgx, hhx]
      ext ((i | i) | i) <;> rfl
    refine ⟨Sum.elim x (G.coord (g * h)), ⟨⟨g, hg, h, hh, ?_⟩, fun hgh => hx ?_⟩, rfl⟩
    · rw [hx']
      ext ((i | i) | i) <;> rfl
    · refine ⟨g, hg, h, hh, hx'.trans ?_⟩
      rw [show G.coord (g * h) = x ∘ Sum.inr from hgh]
  · rintro (hx | ⟨y, ⟨⟨g, hg, h, hh, hy⟩, hne⟩, rfl⟩) ⟨g', hg', h', hh', hx'⟩
    · exact hx ⟨⟨g', hg', by rw [hx']; rfl⟩, h', hh', by rw [hx']; rfl⟩
    · obtain rfl : g' = g := G.coord_injective (funext fun i =>
        (congrFun hx' (.inl (.inl i))).symm.trans (congrFun hy (.inl (.inl i))))
      obtain rfl : h' = h := G.coord_injective (funext fun i =>
        (congrFun hx' (.inl (.inr i))).symm.trans (congrFun hy (.inl (.inr i))))
      exact hne (funext fun i => (congrFun hy (.inr i)).trans (congrFun hx' (.inr i)).symm)

/-- The product of two definable sets is definable. -/
theorem definable_mul_set (hX : E.Definable L (G.coord '' X))
    (hY : E.Definable L (G.coord '' Y)) : E.Definable L (G.coord '' (X * Y)) := by
  convert (definable_mulGraph hX hY).image_comp Sum.inr using 1
  ext z
  constructor
  · rintro ⟨_, ⟨g, hg, h, hh, rfl⟩, rfl⟩
    exact ⟨_, ⟨g, hg, h, hh, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨g, hg, h, hh, rfl⟩, rfl⟩
    exact ⟨g * h, ⟨g, hg, h, hh, rfl⟩, rfl⟩

end Products

/-! ### Limit types of ultrafilters on the group -/

/-- The element `g` **realizes over `B` the limit type of the ultrafilter `𝒱`** on the group: a
formula with parameters from `B` is true for `g` if and only if it is true for `𝒱`-almost all
elements. -/
def Realizes (𝒱 : Ultrafilter Γ) (B : Set 𝕄) (g : Γ) : Prop :=
  L.RealizesLimit (𝒱.map G.coord) B (G.coord g)

variable {G} {𝒰 𝒱 𝒲 : Ultrafilter Γ}

/-- A realization over `B` is a realization over each subset of `B`. -/
theorem Realizes.mono {a : Γ} (h : G.Realizes 𝒱 B a) (hA : A ⊆ B) : G.Realizes 𝒱 A a :=
  RealizesLimit.mono h hA

/-- If a set that is type-definable over a subset of `B` contains `𝒱`-almost all elements, then it
contains all realizations of the limit type of `𝒱` over `B`. -/
theorem Realizes.mem {X : Set Γ} (hX : E.TypeDefinable L (G.coord '' X)) (hE : E ⊆ B)
    (h : ∀ᶠ g in 𝒱, g ∈ X) {a : Γ} (ha : G.Realizes 𝒱 B a) : a ∈ X :=
  G.coord_injective.mem_set_image.1 (RealizesLimit.mem_of_typeDefinable ha (hX.mono hE)
    (h.mono fun _ hg => mem_image_of_mem G.coord hg))

/-- An automorphism over `M` maps realizations of a limit type to realizations of the same limit
type if the ultrafilter is concentrated on elements with coordinates in `M`. -/
theorem Induces.realizes {σ : 𝕄 ≃[L] 𝕄} {f : Γ ≃* Γ} (h : G.Induces σ f) (hσ : σ.Fixes M)
    (h𝒱 : ∀ᶠ g in 𝒱, G.coordSet g ⊆ M) {a : Γ} (ha : G.Realizes 𝒱 B a) :
    G.Realizes 𝒱 (σ '' B) (f a) := by
  rw [Realizes, h a]
  refine RealizesLimit.image_of_fixes ha ?_ hσ
  exact h𝒱.mono fun g hg i => hg (mem_range_self i)

section BigMonster

variable {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ]

include κ

variable (G 𝒱) in
/-- Over a small set each limit type is realized in the group. -/
theorem exists_realizes (B : Set 𝕄) [SmallerThan κ B] [SmallerThan κ E] :
    ∃ g, G.Realizes 𝒱 B g := by
  obtain ⟨a, ha⟩ := exists_realizesLimit L (𝒱.map G.coord) (B ∪ E)
  have h : ∀ᶠ g in 𝒱, G.coord g ∈ range G.coord := .of_forall mem_range_self
  obtain ⟨g, rfl⟩ := ha.mem_of_typeDefinable (G.typeDefinable_range.mono subset_union_right) h
  exact ⟨g, ha.mono subset_union_left⟩

/-- Two realizations of a limit type over the small set `B` are conjugate over `B`. -/
theorem Realizes.conjOver [SmallerThan κ B] {a b : Γ} (ha : G.Realizes 𝒱 B a)
    (hb : G.Realizes 𝒱 B b) : L.ConjOver B (G.coord a) (G.coord b) :=
  RealizesLimit.conjOver ha hb

omit κ [BigMonster L κ 𝕄] [RegularUncountable κ] in
/-- An element that is conjugate over `B` to a realization of a limit type over `B` is a realization
as well. -/
theorem Realizes.of_conjOver {a b : Γ} (ha : G.Realizes 𝒱 B a)
    (hb : L.ConjOver B (G.coord a) (G.coord b)) : G.Realizes 𝒱 B b := by
  obtain ⟨σ, hσ, h⟩ := hb
  have := RealizesLimit.image ha hσ
  rwa [h] at this

/-- Let `b` and `b'` realize the limit type of `𝒱` over `M`, let `a` realize it over `M` and `b`,
and let `a'` realize it over `M` and `b'`. Then the pairs `a, b` and `a', b'` are conjugate over
`M`. -/
theorem Realizes.exists_induces [SmallerThan κ M] (hE : E ⊆ M)
    (h𝒱 : ∀ᶠ g in 𝒱, G.coordSet g ⊆ M) {a b a' b' : Γ}
    (ha : G.Realizes 𝒱 (M ∪ G.coordSet b) a) (hb : G.Realizes 𝒱 M b)
    (ha' : G.Realizes 𝒱 (M ∪ G.coordSet b') a') (hb' : G.Realizes 𝒱 M b') :
    ∃ (σ : 𝕄 ≃[L] 𝕄) (f : Γ ≃* Γ), σ.Fixes M ∧ G.Induces σ f ∧ f a = a' ∧ f b = b' := by
  obtain ⟨σ, f, hσ, hf, rfl⟩ := G.exists_mulEquiv_of_conjOver hE (hb.conjOver hb')
  have ha₁ := hf.realizes hσ h𝒱 ha
  rw [image_union, hσ.image_eq, hf.image_coordSet] at ha₁
  obtain ⟨τ, f', hτ, hf', hf'b, rfl⟩ := G.exists_induces_of_conjOver hE (ha₁.conjOver ha')
  exact ⟨τ.comp σ, f.trans f', hτ.comp hσ, hf.trans hf', rfl, hf'b⟩

/-- Let `k` be a binary operation on the group whose graph is type-definable over `E`, for example
`k g h = g * h` or `k g h = g⁻¹ * h`. Let `𝒰` be concentrated on elements with coordinates in the
small set `B`, let `b` realize the limit type of `𝒱` over `B`, and let `a` realize the limit type of
`𝒰` over `B` and `b`. Then a formula with parameters from `B` is true for `a`, `b`, `k a b` if and
only if it is true for `g`, `h`, `k g h` for `𝒰`-almost all `g` and `𝒱`-almost all `h`. -/
theorem Realizes.realize_triple_iff [SmallerThan κ B] (hE : E ⊆ B)
    (h𝒰 : ∀ᶠ g in 𝒰, G.coordSet g ⊆ B) {k : Γ → Γ → Γ}
    (hk : E.TypeDefinable L {x : (Fin G.n ⊕ Fin G.n) ⊕ Fin G.n → 𝕄 |
      ∃ g h : Γ, x = Sum.elim (Sum.elim (G.coord g) (G.coord h)) (G.coord (k g h))}) {a b : Γ}
    (ha : G.Realizes 𝒰 (B ∪ G.coordSet b) a) (hb : G.Realizes 𝒱 B b) {m : ℕ}
    (φ : L.Formula (((Fin G.n ⊕ Fin G.n) ⊕ Fin G.n) ⊕ Fin m)) {d : Fin m → 𝕄} (hd : ∀ i, d i ∈ B) :
    φ.Realize (Sum.elim (Sum.elim (Sum.elim (G.coord a) (G.coord b)) (G.coord (k a b))) d) ↔
      ∀ᶠ g in 𝒰, ∀ᶠ h in 𝒱,
        φ.Realize (Sum.elim (Sum.elim (Sum.elim (G.coord g) (G.coord h)) (G.coord (k g h))) d) := by
  -- the image of the product of `𝒰` and `𝒱` under the map `(g, h) ↦ (g, h, k g h)`
  let F (g h : Γ) : (Fin G.n ⊕ Fin G.n) ⊕ Fin G.n → 𝕄 :=
    Sum.elim (Sum.elim (G.coord g) (G.coord h)) (G.coord (k g h))
  let 𝒯 : Ultrafilter ((Fin G.n ⊕ Fin G.n) ⊕ Fin G.n → 𝕄) := 𝒰.bind fun g => 𝒱.map (F g)
  have h𝒯 : ∀ᶠ g in 𝒰, ∀ᶠ h in 𝒱, ∃ g' h', F g h = F g' h' :=
    .of_forall fun g => .of_forall fun h => ⟨g, h, rfl⟩
  have hab : L.RealizesLimit (𝒯.map fun x => x ∘ Sum.inl) B
      (Sum.elim (G.coord a) (G.coord b)) :=
    RealizesLimit.sumElim ha hb (h𝒰.mono fun g hg i => hg (mem_range_self i))
  refine RealizesLimit.of_typeDefinable (𝒰 := 𝒯) (hk.mono hE) h𝒯 ?_ hab ⟨a, b, rfl⟩ φ d hd
  -- the pair `g, h` determines `k g h`
  rintro x y y' ⟨g, h, hy⟩ ⟨g', h', hy'⟩
  rw [Sum.elim_eq_iff] at hy hy'
  obtain ⟨rfl, rfl⟩ := hy
  obtain ⟨hgh, rfl⟩ := hy'
  rw [Sum.elim_eq_iff] at hgh
  rw [G.coord_injective hgh.1, G.coord_injective hgh.2]

/-- **The product of two limit types.** Let `𝒰` be concentrated on elements with coordinates in the
small set `B`. If `b` realizes the limit type of `𝒱` over `B`, and `a` realizes the limit type of
`𝒰` over `B` and `b`, then `a * b` realizes over `B` the limit type of `𝒲`, the product of `𝒰` and
`𝒱`: a property is true for `𝒲`-almost all elements if and only if it is true for `g * h` for
`𝒰`-almost all `g` and `𝒱`-almost all `h`. -/
theorem Realizes.mul [SmallerThan κ B] (hE : E ⊆ B) (h𝒰 : ∀ᶠ g in 𝒰, G.coordSet g ⊆ B)
    (h𝒲 : ∀ p : Γ → Prop, (∀ᶠ g in 𝒲, p g) ↔ ∀ᶠ g in 𝒰, ∀ᶠ h in 𝒱, p (g * h)) {a b : Γ}
    (ha : G.Realizes 𝒰 (B ∪ G.coordSet b) a) (hb : G.Realizes 𝒱 B b) :
    G.Realizes 𝒲 B (a * b) := by
  intro m φ d hd
  have h := ha.realize_triple_iff hE h𝒰 G.typeDefinable_mul hb (φ.relabel (Sum.map Sum.inr id)) hd
  simp only [Formula.realize_relabel, Sum.elim_comp_map, Sum.elim_comp_inr, Function.comp_id] at h
  exact h.trans (h𝒲 fun g => φ.Realize (Sum.elim (G.coord g) d)).symm

end BigMonster

end TypeDefinableGroup

end P0060
