module

public import Formalized.Common.Indiscernible
public import Formalized.Common.Monster.Types
public import Mathlib.SetTheory.Cardinal.HasCardinalLT
import Mathlib.ModelTheory.Skolem

/-!
# Small sets, conjugate tuples and small models in a monster model

The files in this folder develop the theory of Kim-independence in NSOP₁ theories in a monster
model `𝕄`. This file fixes the conventions.

* `FirstOrder.Language.BigMonster L κ 𝕄`: `𝕄` is a `κ`-monster model and `κ` is larger than the
  language. In addition we assume that `κ` is an uncountable regular cardinal
  (`FirstOrder.Language.RegularUncountable`). A monster model for a larger cardinal is also one for
  each smaller cardinal, so this is no restriction: see
  `FirstOrder.Language.IsMonster.exists_bigMonster`.
* `FirstOrder.Language.SmallerThan κ γ`: the type `γ` has fewer than `κ` elements. This is a class,
  so that the smallness of unions, images and so on is found automatically. A set of elements of `𝕄`
  is small if it has fewer than `κ` elements.
* `FirstOrder.Language.Equiv.Fixes`: an automorphism fixes a set pointwise.
* `FirstOrder.Language.ConjOver`: two tuples are conjugate over a set. For small tuples and sets
  this means that they have the same type (`FirstOrder.Language.conjOver_iff_sameTypeOver`).
* `FirstOrder.Language.IsModelSet`: a set of elements of `𝕄` is the universe of an elementary
  substructure.

Some general lemmas that are used in many places:

* `FirstOrder.Language.Formula.exists_fin_sum`, `FirstOrder.Language.Formula.exists_fin_left`: a
  formula in tuples of arbitrary length only depends on finite subtuples.
* `FirstOrder.Language.exists_forall_realize_of_finset`: compactness in the monster model.
* `FirstOrder.Language.exists_fixes_of_forall_lt`: homogeneity for sequences of small tuples.
* `FirstOrder.Language.exists_isModelSet_superset`,
  `FirstOrder.Language.exists_isModelSet_between`: small models that contain a small set.
-/

@[expose] public section

universe u v w u₁ u₂ u₃

open Cardinal Set

namespace FirstOrder.Language

/-! ### Small types -/

/-- The cardinal `κ` is regular and uncountable. -/
class RegularUncountable (κ : Cardinal.{w}) : Prop where
  isRegular : κ.IsRegular
  aleph0_lt : ℵ₀ < κ

/-- The type `γ` has **fewer than `κ` elements**. The two may live in different universes. -/
class SmallerThan (κ : Cardinal.{w}) (γ : Type u₁) : Prop where
  hasCardinalLT : HasCardinalLT γ κ

namespace SmallerThan

variable {κ : Cardinal.{w}} {γ : Type u₁} {δ : Type u₂}

theorem lift_mk_lt (κ : Cardinal.{w}) (γ : Type u₁) [h : SmallerThan κ γ] :
    lift.{w} #γ < lift.{u₁} κ := h.hasCardinalLT

theorem mk_lt (κ : Cardinal.{w}) (γ : Type w) [SmallerThan κ γ] : #γ < κ :=
  lift_lt.1 (lift_mk_lt κ γ)

theorem of_mk_lt {γ : Type w} (h : #γ < κ) : SmallerThan κ γ := ⟨lift_lt.2 h⟩

theorem of_injective [SmallerThan κ δ] (f : γ → δ) (hf : Function.Injective f) :
    SmallerThan κ γ := ⟨(hasCardinalLT (κ := κ) (γ := δ)).of_injective f hf⟩

theorem of_surjective [SmallerThan κ γ] (f : γ → δ) (hf : Function.Surjective f) :
    SmallerThan κ δ := ⟨(hasCardinalLT (κ := κ) (γ := γ)).of_surjective f hf⟩

theorem of_subset {A B : Set γ} [SmallerThan κ B] (h : A ⊆ B) : SmallerThan κ A :=
  of_injective _ (inclusion_injective h)

variable [hκ : RegularUncountable κ]

instance (priority := 50) of_countable [Countable γ] : SmallerThan κ γ :=
  ⟨lift_mk_lt_of_countable hκ.aleph0_lt⟩

instance sum [SmallerThan κ γ] [SmallerThan κ δ] : SmallerThan κ (γ ⊕ δ) :=
  ⟨(hasCardinalLT_sum_iff _ _ _ hκ.aleph0_lt.le).2 ⟨hasCardinalLT, hasCardinalLT⟩⟩

instance prod [SmallerThan κ γ] [SmallerThan κ δ] : SmallerThan κ (γ × δ) :=
  ⟨hasCardinalLT_prod hκ.aleph0_lt.le hasCardinalLT hasCardinalLT⟩

instance sigma {γ : δ → Type u₁} [SmallerThan κ δ] [∀ i, SmallerThan κ (γ i)] :
    SmallerThan κ (Σ i, γ i) :=
  have := Fact.mk hκ.isRegular
  ⟨hasCardinalLT_sigma _ κ hasCardinalLT fun _ => hasCardinalLT⟩

instance union {A B : Set γ} [SmallerThan κ A] [SmallerThan κ B] : SmallerThan κ ↥(A ∪ B) :=
  ⟨hasCardinalLT_union hκ.aleph0_lt.le hasCardinalLT hasCardinalLT⟩

instance iUnion {A : δ → Set γ} [SmallerThan κ δ] [∀ i, SmallerThan κ (A i)] :
    SmallerThan κ ↥(⋃ i, A i) :=
  have := Fact.mk hκ.isRegular
  ⟨hasCardinalLT_iUnion _ hasCardinalLT fun _ => hasCardinalLT⟩

omit hκ in
instance range (a : γ → δ) [SmallerThan κ γ] : SmallerThan κ ↥(range a) :=
  of_surjective _ rangeFactorization_surjective

omit hκ in
instance image (f : γ → δ) (A : Set γ) [SmallerThan κ A] : SmallerThan κ ↥(f '' A) :=
  of_surjective _ imageFactorization_surjective

instance insert (x : γ) (A : Set γ) [SmallerThan κ A] : SmallerThan κ ↥(insert x A) := by
  rw [insert_eq]
  infer_instance

omit hκ in
instance inter_left (A B : Set γ) [SmallerThan κ A] : SmallerThan κ ↥(A ∩ B) :=
  of_subset inter_subset_left

omit hκ in
instance diff (A B : Set γ) [SmallerThan κ A] : SmallerThan κ ↥(A \ B) :=
  of_subset sdiff_subset

end SmallerThan

/-! ### Formulas in finitely many variables -/

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

/-- A formula `φ(x; y)` in tuples `x`, `y` of arbitrary length only depends on finite subtuples of
`x` and `y`. -/
theorem Formula.exists_fin_sum (φ : L.Formula (α ⊕ β)) :
    ∃ (n m : ℕ) (f : Fin n → α) (g : Fin m → β) (φ' : L.Formula (Fin n ⊕ Fin m)),
      Function.Injective f ∧ Function.Injective g ∧
      ∀ (M : Type w) [L.Structure M] (a : α → M) (b : β → M),
        φ.Realize (Sum.elim a b) ↔ φ'.Realize (Sum.elim (a ∘ f) (b ∘ g)) := by
  classical
  let s := φ.freeVarFinset.toLeft
  let t := φ.freeVarFinset.toRight
  let e : φ.freeVarFinset → Fin s.card ⊕ Fin t.card := fun x => match x with
    | ⟨.inl i, hi⟩ => .inl (s.equivFin ⟨i, Finset.mem_toLeft.2 hi⟩)
    | ⟨.inr i, hi⟩ => .inr (t.equivFin ⟨i, Finset.mem_toRight.2 hi⟩)
  refine ⟨s.card, t.card, fun i => s.equivFin.symm i, fun i => t.equivFin.symm i,
    φ.restrictFreeVar e, Subtype.val_injective.comp s.equivFin.symm.injective,
    Subtype.val_injective.comp t.equivFin.symm.injective, fun M _ a b => ?_⟩
  refine (BoundedFormula.realize_restrictFreeVar (Sum.elim a b) ?_).symm
  rintro ⟨i | i, hi⟩ <;> simp [e]

/-- Finitely many formulas `χᵢ(x; yᵢ)`, where `x` is a tuple of arbitrary length, only depend on one
finite subtuple of `x`. -/
theorem Formula.exists_fin_left {I : Type*} [Finite I] {β : I → Type*}
    (χ : ∀ i, L.Formula (α ⊕ β i)) :
    ∃ (k : ℕ) (f : Fin k → α) (χ' : ∀ i, L.Formula (Fin k ⊕ β i)), Function.Injective f ∧
      ∀ (i : I) (M : Type w) [L.Structure M] (a : α → M) (b : β i → M),
        (χ i).Realize (Sum.elim a b) ↔ (χ' i).Realize (Sum.elim (a ∘ f) b) := by
  classical
  have := Fintype.ofFinite I
  let F : Finset α := Finset.univ.biUnion fun i => (χ i).freeVarFinset.toLeft
  have hF (i : I) (x : α) (hx : Sum.inl x ∈ (χ i).freeVarFinset) : x ∈ F :=
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_toLeft.2 hx⟩
  let e (i : I) : (χ i).freeVarFinset → Fin F.card ⊕ β i := fun x => match x with
    | ⟨.inl x, hx⟩ => .inl (F.equivFin ⟨x, hF i x hx⟩)
    | ⟨.inr y, _⟩ => .inr y
  refine ⟨F.card, fun j => F.equivFin.symm j, fun i => (χ i).restrictFreeVar (e i),
    Subtype.val_injective.comp F.equivFin.symm.injective, fun i M _ a b => ?_⟩
  refine (BoundedFormula.realize_restrictFreeVar (Sum.elim a b) ?_).symm
  rintro ⟨x | y, h⟩ <;> simp [e]

/-- An existential quantifier over a tuple of any length: if `φ(x; y)` is a formula in tuples `x`
and `y` of any length, then there is a formula `χ(y)` which says that `φ(x; y)` has a solution `x`.
We only have to exclude the case that `𝕄` is empty and `x` is not. -/
theorem Formula.exists_realize_iff_exists {𝕄 : Type w} [L.Structure 𝕄] [Nonempty (α → 𝕄)]
    (φ : L.Formula (α ⊕ β)) :
    ∃ χ : L.Formula β, ∀ b : β → 𝕄, χ.Realize b ↔ ∃ a : α → 𝕄, φ.Realize (Sum.elim a b) := by
  obtain ⟨n, m, f, g, φ', hf, -, h⟩ := φ.exists_fin_sum
  refine ⟨((φ'.relabel Sum.swap).iExs (Fin n)).relabel g, fun b => ?_⟩
  simp only [Formula.realize_relabel, Formula.realize_iExs, Sum.elim_swap]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨Function.extend f x (Classical.arbitrary (α → 𝕄)), ?_⟩
    rwa [h, Function.extend_comp hf]
  · rintro ⟨a, ha⟩
    exact ⟨a ∘ f, (h 𝕄 a b).1 ha⟩

/-! ### Monster models -/

/-- `𝕄` is a **`κ`-monster model** and `κ` is larger than the cardinality of the language. This is
a class; the cardinal `κ` is determined by `L` and `𝕄`. -/
class BigMonster (L : Language.{u, v}) (κ : outParam Cardinal.{w}) (𝕄 : Type w) [L.Structure 𝕄] :
    Prop where
  isMonster : L.IsMonster κ 𝕄
  card_lt : lift.{w} L.card < lift.{max u v} κ

/-- Let `𝕄` be a `κ`-monster model where `κ` is uncountable and larger than the language. If `A` is
a set of fewer than `κ` elements, then `𝕄` is a `κ'`-monster model for a regular uncountable
cardinal `κ' ≤ κ` such that `A` has fewer than `κ'` elements. -/
theorem IsMonster.exists_bigMonster {κ : Cardinal.{w}} {𝕄 : Type w} [L.Structure 𝕄]
    (h : L.IsMonster κ 𝕄) (hκ : ℵ₀ < κ) (hL : lift.{w} L.card < lift.{max u v} κ) {A : Set 𝕄}
    (hA : #A < κ) : ∃ κ' : Cardinal.{w}, κ' ≤ κ ∧ RegularUncountable κ' ∧ BigMonster L κ' 𝕄 ∧
      SmallerThan κ' A := by
  obtain ⟨c, hc⟩ := mem_range_lift_of_le hL.le
  have hcκ : c < κ := lift_lt.1 (hc.trans_lt hL)
  have hμ : max (max ℵ₀ c) #A < κ := max_lt (max_lt hκ hcκ) hA
  have h₁ : ℵ₀ ≤ max (max ℵ₀ c) #A := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨Order.succ (max (max ℵ₀ c) #A), Order.succ_le_of_lt hμ,
    ⟨isRegular_succ h₁, h₁.trans_lt (Order.lt_succ _)⟩, ⟨h.mono (Order.succ_le_of_lt hμ), ?_⟩,
    .of_mk_lt ((le_max_right _ _).trans_lt (Order.lt_succ _))⟩
  rw [← hc, lift_lt]
  exact ((le_max_right _ _).trans (le_max_left _ _)).trans_lt (Order.lt_succ _)

section Monster

variable {κ : Cardinal.{w}} {𝕄 : Type w} [L.Structure 𝕄]

theorem BigMonster.isSaturated [h : BigMonster L κ 𝕄] : L.IsSaturated κ 𝕄 := h.isMonster.isSaturated

/-! ### Compactness -/

section Compactness

/-- If two families have the same type, then this is true for the pairs of any two parts. -/
theorem SameType.sumElim_comp {M N : Type*} [L.Structure M] [L.Structure N] {ι : Type u₃}
    {a : ι → M} {a' : ι → N} (h : L.SameType a a') (f : α → ι) (g : β → ι) :
    L.SameType (Sum.elim (a ∘ f) (a ∘ g)) (Sum.elim (a' ∘ f) (a' ∘ g)) := by
  simpa only [Sum.comp_elim] using h.comp (Sum.elim f g)

variable [BigMonster L κ 𝕄] [RegularUncountable κ]

/-- **Compactness** in the monster model, for a family of formulas with a small family of
parameters. -/
theorem exists_forall_realize_of_finset {I : Type*} [SmallerThan κ α] [SmallerThan κ β] {d : β → 𝕄}
    {φ : I → L.Formula (α ⊕ β)}
    (h : ∀ s : Finset I, ∃ a : α → 𝕄, ∀ i ∈ s, (φ i).Realize (Sum.elim a d)) :
    ∃ a : α → 𝕄, ∀ i, (φ i).Realize (Sum.elim a d) := by
  classical
  have key (i : I) (a : α → 𝕄) : ((φ i).relabel Sum.swap).Realize (Sum.elim d a) ↔
      (φ i).Realize (Sum.elim a d) := by
    rw [Formula.realize_relabel, Sum.elim_swap]
  obtain ⟨a, ha⟩ := (BigMonster.isSaturated (L := L) (𝕄 := 𝕄)).exists_realize_of_small
    RegularUncountable.aleph0_lt.le (SmallerThan.lift_mk_lt κ β) (SmallerThan.lift_mk_lt κ α) d
    (range fun i => (φ i).relabel Sum.swap) fun s hs => by
      obtain ⟨t, -, rfl⟩ := Finset.subset_set_image_iff.1 (image_univ ▸ hs)
      obtain ⟨a, ha⟩ := h t
      refine ⟨a, fun χ hχ => ?_⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hχ
      exact (key i a).2 (ha i hi)
  exact ⟨a, fun i => (key i a).1 (ha _ ⟨i, rfl⟩)⟩

include κ in
/-- If each finite part of the family `φ(x; cᵢ)` has a solution, then the whole family has one. -/
theorem exists_forall_realize_of_forall_lt {n m : ℕ} {φ : L.Formula (Fin n ⊕ Fin m)}
    {c : ℕ → Fin m → 𝕄} (h : ∀ k, ∃ a, ∀ i < k, φ.Realize (Sum.elim a (c i))) :
    ∃ a, ∀ i, φ.Realize (Sum.elim a (c i)) := by
  have key (i : ℕ) (a : Fin n → 𝕄) : (φ.relabel (Sum.map id fun j => (i, j))).Realize
      (Sum.elim a fun p : ℕ × Fin m => c p.1 p.2) ↔ φ.Realize (Sum.elim a (c i)) := by
    rw [Formula.realize_relabel, Sum.elim_comp_map]
    rfl
  simp only [← key]
  refine exists_forall_realize_of_finset fun s => ?_
  obtain ⟨a, ha⟩ := h (s.sup id + 1)
  exact ⟨a, fun i hi => (key i a).2 (ha i (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)))⟩

/-- If a small family `a` in some structure and the family `a'` in the monster model have the same
type, then each further small family `b` has a counterpart in the monster model. -/
theorem SameType.exists_sumElim_of_bigMonster {N : Type*} [L.Structure N] [SmallerThan κ α]
    [SmallerThan κ β] {a : α → N} {a' : α → 𝕄} (h : L.SameType a a') (b : β → N) :
    ∃ b' : β → 𝕄, L.SameType (Sum.elim a b) (Sum.elim a' b') :=
  (BigMonster.isSaturated (L := L) (𝕄 := 𝕄)).exists_sameType_sumElim
    RegularUncountable.aleph0_lt.le (SmallerThan.lift_mk_lt κ α) (SmallerThan.lift_mk_lt κ β) h b

end Compactness

/-! ### Automorphisms over a set -/

/-- The automorphism `σ` **fixes** each element of the set `C`. This is a short name for
`FirstOrder.Language.Equiv.FixesPointwise`. -/
abbrev Equiv.Fixes (σ : 𝕄 ≃[L] 𝕄) (C : Set 𝕄) : Prop := σ.FixesPointwise C

namespace Equiv

variable {σ τ : 𝕄 ≃[L] 𝕄} {C D : Set 𝕄}

@[simp] theorem comp_comp (σ τ : 𝕄 ≃[L] 𝕄) (a : α → 𝕄) : (σ.comp τ) ∘ a = σ ∘ τ ∘ a := rfl

@[simp] theorem symm_comp_comp (σ : 𝕄 ≃[L] 𝕄) (a : α → 𝕄) : σ.symm ∘ σ ∘ a = a :=
  funext fun i => σ.symm_apply_apply (a i)

@[simp] theorem comp_symm_comp (σ : 𝕄 ≃[L] 𝕄) (a : α → 𝕄) : σ ∘ σ.symm ∘ a = a :=
  funext fun i => σ.apply_symm_apply (a i)

/-- Let `g` be an isomorphism. The tuple `g⁻¹(a)` satisfies the formula `φ(x; b)` if and only if the
tuple `a` satisfies the formula `φ(x; g(b))`. -/
theorem realize_sumElim_symm {M : Type w} [L.Structure M] {φ : L.Formula (α ⊕ β)} {N : Type*}
    [L.Structure N] (g : M ≃[L] N) (a : α → N) (b : β → M) :
    φ.Realize (Sum.elim (g.symm ∘ a) b) ↔ φ.Realize (Sum.elim a (g ∘ b)) := by
  rw [g.sameType _ φ, Sum.comp_elim, show g ∘ g.symm ∘ a = a from
    funext fun i => g.apply_symm_apply (a i)]

theorem image_comp (σ τ : 𝕄 ≃[L] 𝕄) (A : Set 𝕄) : (σ.comp τ) '' A = σ '' (τ '' A) :=
  Set.image_comp σ τ A

@[simp] theorem symm_image_image (σ : 𝕄 ≃[L] 𝕄) (A : Set 𝕄) : σ.symm '' (σ '' A) = A := by
  simp [image_image]

@[simp] theorem image_symm_image (σ : 𝕄 ≃[L] 𝕄) (A : Set 𝕄) : σ '' (σ.symm '' A) = A := by
  simp [image_image]

namespace Fixes

protected theorem refl (C : Set 𝕄) : (Equiv.refl L 𝕄).Fixes C := fun _ _ => rfl

theorem mono (h : σ.Fixes D) (hCD : C ⊆ D) : σ.Fixes C := fun x hx => h x (hCD hx)

theorem symm (h : σ.Fixes C) : σ.symm.Fixes C := σ.symm_apply_eq_self h

theorem comp (h : σ.Fixes C) (h' : τ.Fixes C) : (σ.comp τ).Fixes C := fun x hx => by
  rw [comp_apply, h' x hx, h x hx]

theorem union (h : σ.Fixes C) (h' : σ.Fixes D) : σ.Fixes (C ∪ D) := fun x hx =>
  hx.elim (h x) (h' x)

theorem image_eq (h : σ.Fixes C) : σ '' C = C := by
  rw [image_congr h, image_id']

theorem image_eq_of_subset {A : Set 𝕄} (h : σ.Fixes C) (hA : A ⊆ C) : σ '' A = A :=
  (h.mono hA).image_eq

theorem comp_eq {a : α → 𝕄} (h : σ.Fixes C) (ha : ∀ i, a i ∈ C) : σ ∘ a = a :=
  funext fun i => h _ (ha i)

/-- If `σ` fixes `C`, then `τ σ τ⁻¹` fixes `τ(C)`. -/
theorem conj (h : σ.Fixes C) (τ : 𝕄 ≃[L] 𝕄) : ((τ.comp σ).comp τ.symm).Fixes (τ '' C) := by
  rintro _ ⟨x, hx, rfl⟩
  simp [comp_apply, h x hx]

end Fixes

theorem fixes_range_iff {a : α → 𝕄} : σ.Fixes (range a) ↔ σ ∘ a = a := by
  simp [funext_iff]

theorem fixes_union_iff : σ.Fixes (C ∪ D) ↔ σ.Fixes C ∧ σ.Fixes D :=
  ⟨fun h => ⟨h.mono subset_union_left, h.mono subset_union_right⟩, fun h => h.1.union h.2⟩

end Equiv

/-! ### Conjugate tuples -/

variable (L) in
/-- The tuples `a` and `b` are **conjugate over the set `C`**: some automorphism of `𝕄` that fixes
every element of `C` maps `a` to `b`. For small `C`, `a` and `b` this means that `a` and `b` have
the same type over `C`. -/
def ConjOver (C : Set 𝕄) (a b : α → 𝕄) : Prop := ∃ σ : 𝕄 ≃[L] 𝕄, σ.Fixes C ∧ σ ∘ a = b

namespace ConjOver

variable {C D : Set 𝕄} {a b c : α → 𝕄}

protected theorem refl (C : Set 𝕄) (a : α → 𝕄) : L.ConjOver C a a := ⟨.refl L 𝕄, .refl C, rfl⟩

theorem symm (h : L.ConjOver C a b) : L.ConjOver C b a := by
  obtain ⟨σ, hσ, rfl⟩ := h
  exact ⟨σ.symm, hσ.symm, σ.symm_comp_comp a⟩

theorem trans (h : L.ConjOver C a b) (h' : L.ConjOver C b c) : L.ConjOver C a c := by
  obtain ⟨σ, hσ, rfl⟩ := h
  obtain ⟨τ, hτ, rfl⟩ := h'
  exact ⟨τ.comp σ, hτ.comp hσ, rfl⟩

theorem mono (h : L.ConjOver D a b) (hCD : C ⊆ D) : L.ConjOver C a b :=
  h.imp fun _ hσ => ⟨hσ.1.mono hCD, hσ.2⟩

/-- A subtuple. -/
theorem comp (h : L.ConjOver C a b) (f : β → α) : L.ConjOver C (a ∘ f) (b ∘ f) := by
  obtain ⟨σ, hσ, rfl⟩ := h
  exact ⟨σ, hσ, rfl⟩

theorem sameTypeOver (h : L.ConjOver C a b) : L.SameTypeOver C a b := by
  obtain ⟨σ, hσ, rfl⟩ := h
  exact σ.sameTypeOver hσ a

theorem realize_iff (h : L.ConjOver C a b) (φ : L.Formula (α ⊕ β)) {d : β → 𝕄}
    (hd : ∀ i, d i ∈ C) : φ.Realize (Sum.elim a d) ↔ φ.Realize (Sum.elim b d) :=
  h.sameTypeOver.realize_iff φ d hd

theorem realize_formula_iff (h : L.ConjOver C a b) (φ : L.Formula α) :
    φ.Realize a ↔ φ.Realize b := h.sameTypeOver.realize_formula_iff φ

/-- If `a` and `b` are conjugate, then every tuple `c` has a counterpart on the other side. -/
theorem exists_sumElim (h : L.ConjOver C a b) (c : β → 𝕄) :
    ∃ d : β → 𝕄, L.ConjOver C (Sum.elim a c) (Sum.elim b d) := by
  obtain ⟨σ, hσ, rfl⟩ := h
  exact ⟨σ ∘ c, σ, hσ, Sum.comp_elim _ _ _⟩

/-- An automorphism maps conjugate tuples to conjugate tuples. -/
theorem image (h : L.ConjOver C a b) (σ : 𝕄 ≃[L] 𝕄) : L.ConjOver (σ '' C) (σ ∘ a) (σ ∘ b) := by
  obtain ⟨τ, hτ, rfl⟩ := h
  exact ⟨(σ.comp τ).comp σ.symm, hτ.conj σ, by simp⟩

end ConjOver

/-- Tuples `a, c` and `b, c` are conjugate over `C` if and only if `a` and `b` are conjugate over
`C` and `c`. -/
theorem conjOver_sumElim_iff {C : Set 𝕄} {a b : α → 𝕄} {c : β → 𝕄} :
    L.ConjOver C (Sum.elim a c) (Sum.elim b c) ↔ L.ConjOver (C ∪ range c) a b := by
  constructor
  · rintro ⟨σ, hσ, h⟩
    rw [Sum.comp_elim, Sum.elim_eq_iff] at h
    exact ⟨σ, hσ.union (Equiv.fixes_range_iff.2 h.2), h.1⟩
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨σ, hσ.mono subset_union_left,
      by rw [Sum.comp_elim, Equiv.fixes_range_iff.1 (hσ.mono subset_union_right)]⟩

/-- The statement `conjOver_sumElim_iff` with the common part `c` on the left side. -/
theorem conjOver_sumElim_left_iff {C : Set 𝕄} {a b : α → 𝕄} {c : β → 𝕄} :
    L.ConjOver C (Sum.elim c a) (Sum.elim c b) ↔ L.ConjOver (C ∪ range c) a b := by
  rw [← conjOver_sumElim_iff]
  exact ⟨fun h => by simpa only [Sum.elim_swap] using h.comp Sum.swap,
    fun h => by simpa only [Sum.elim_swap] using h.comp Sum.swap⟩

/-- Two families of tuples, each regarded as one tuple, are conjugate if and only if one
automorphism maps the members of the first to the members of the second. -/
theorem conjOver_prod_iff {I : Type u₃} {C : Set 𝕄} {c c' : I → α → 𝕄} :
    L.ConjOver C (fun p : I × α => c p.1 p.2) (fun p => c' p.1 p.2) ↔
      ∃ σ : 𝕄 ≃[L] 𝕄, σ.Fixes C ∧ ∀ i, σ ∘ c i = c' i :=
  exists_congr fun _ => and_congr_right fun _ =>
    ⟨fun h i => funext fun k => congr_fun h (i, k), fun h => funext fun p => congr_fun (h p.1) p.2⟩

/-- An automorphism `σ` maps tuples with the same type over `C` to tuples with the same type over
the image of `C`. -/
theorem SameTypeOver.image_comp {C : Set 𝕄} {a b : α → 𝕄} (h : L.SameTypeOver C a b)
    (σ : 𝕄 ≃[L] 𝕄) : L.SameTypeOver (σ '' C) (σ ∘ a) (σ ∘ b) := by
  choose f hfC hf using fun x : ↥(σ '' C) => x.2
  have key (c : α → 𝕄) : L.SameType
      (Sum.elim c ((↑) : C → 𝕄) ∘ Sum.map id fun x => ⟨f x, hfC x⟩)
      (Sum.elim (σ ∘ c) ((↑) : ↥(σ '' C) → 𝕄)) := by
    convert σ.sameType (Sum.elim c ((↑) : C → 𝕄) ∘ Sum.map id fun x => ⟨f x, hfC x⟩) using 1
    funext i
    rcases i with i | i
    exacts [rfl, (hf i).symm]
  exact ((key a).symm.trans (h.comp _)).trans (key b)

section TypesAreOrbits

variable [BigMonster L κ 𝕄] [hκ : RegularUncountable κ]

/-- **Types are orbits.** Small tuples have the same type over a small set `C` if and only if they
are conjugate over `C`. -/
theorem conjOver_iff_sameTypeOver {C : Set 𝕄} [SmallerThan κ C] [SmallerThan κ α] {a b : α → 𝕄} :
    L.ConjOver C a b ↔ L.SameTypeOver C a b := by
  rw [(BigMonster.isMonster (L := L)).sameTypeOver_iff hκ.aleph0_lt.le (SmallerThan.mk_lt κ C)
    (SmallerThan.lift_mk_lt κ α)]
  simp [ConjOver, funext_iff]

/-- Two small tuples are conjugate over a small set `C` if they satisfy the same formulas with
finitely many variables and parameters from `C`. It suffices to consider one direction. -/
theorem conjOver_of_forall_realize {C : Set 𝕄} [SmallerThan κ C] [SmallerThan κ α] {a b : α → 𝕄}
    (h : ∀ (n m : ℕ) (φ : L.Formula (Fin n ⊕ Fin m)) (f : Fin n → α) (d : Fin m → 𝕄),
      (∀ i, d i ∈ C) → φ.Realize (Sum.elim (a ∘ f) d) → φ.Realize (Sum.elim (b ∘ f) d)) :
    L.ConjOver C a b := by
  refine conjOver_iff_sameTypeOver.2 (SameType.of_forall_imp fun φ hφ => ?_)
  obtain ⟨n, m, f, g, φ', -, -, h'⟩ := φ.exists_fin_sum
  rw [h'] at hφ ⊢
  exact h n m φ' f _ (fun i => (g i).2) hφ

/-- **Homogeneity for sequences.** If the finite parts of two sequences of small tuples are
conjugate over the small set `C`, then the sequences are conjugate over `C`. -/
theorem exists_fixes_of_forall_lt {C : Set 𝕄} [SmallerThan κ C] [SmallerThan κ α]
    {z z' : ℕ → α → 𝕄} (h : ∀ n, ∃ σ : 𝕄 ≃[L] 𝕄, σ.Fixes C ∧ ∀ i < n, σ ∘ z i = z' i) :
    ∃ σ : 𝕄 ≃[L] 𝕄, σ.Fixes C ∧ ∀ i, σ ∘ z i = z' i := by
  refine conjOver_prod_iff.1 (conjOver_of_forall_realize fun n m φ f d hd hφ => ?_)
  obtain ⟨σ, hσ, hσz⟩ := h (Finset.univ.sup fun i => (f i).1 + 1)
  refine (ConjOver.realize_iff ⟨σ, hσ, funext fun i => ?_⟩ φ hd).1 hφ
  exact congr_fun (hσz (f i).1 (Nat.lt_of_succ_le
    (Finset.le_sup (f := fun i => (f i).1 + 1) (Finset.mem_univ i)))) (f i).2

end TypesAreOrbits

/-! ### Elementary substructures as sets -/

variable (L) in
/-- The set `M` is the universe of an **elementary substructure** of `𝕄`. -/
class IsModelSet (M : Set 𝕄) : Prop where
  exists_eq : ∃ S : L.ElementarySubstructure 𝕄, (S : Set 𝕄) = M

/-- If a formula with parameters from a model `M` has a solution, then it has a solution in `M`. The
solution is a tuple with finitely many entries. -/
theorem IsModelSet.exists_realize [Finite α] {M : Set 𝕄} [h : IsModelSet L M]
    (φ : L.Formula (α ⊕ β)) {b : β → 𝕄} (hb : ∀ i, b i ∈ M) {a : α → 𝕄}
    (ha : φ.Realize (Sum.elim a b)) :
    ∃ a' : α → 𝕄, (∀ i, a' i ∈ M) ∧ φ.Realize (Sum.elim a' b) := by
  obtain ⟨S, rfl⟩ := h.exists_eq
  let b' : β → S := fun i => ⟨b i, hb i⟩
  let ψ : L.Formula β := (φ.relabel (Sum.swap : α ⊕ β → β ⊕ α)).iExs α
  have h₁ : ψ.Realize (S.subtype ∘ b') := by
    refine Formula.realize_iExs.2 ⟨a, Formula.realize_relabel.2 ?_⟩
    rwa [show Sum.elim (S.subtype ∘ b') a ∘ Sum.swap = Sum.elim a b from
      funext fun i => by rcases i with i | i <;> rfl]
  obtain ⟨a', ha'⟩ := Formula.realize_iExs.1 ((S.subtype.map_formula ψ b').1 h₁)
  rw [Formula.realize_relabel, show Sum.elim b' a' ∘ Sum.swap = Sum.elim a' b' from
    funext fun i => by rcases i with i | i <;> rfl] at ha'
  refine ⟨fun i => a' i, fun i => (a' i).2, ?_⟩
  have := (S.subtype.map_formula φ _).2 ha'
  rwa [Sum.comp_elim] at this

/-- The **Tarski–Vaught test**: a set `M` is the universe of an elementary substructure if every
formula in one variable with parameters from `M` that has a solution has a solution in `M`. -/
theorem isModelSet_of_forall_exists {M : Set 𝕄}
    (h : ∀ (m : ℕ) (φ : L.Formula (Unit ⊕ Fin m)) (b : Fin m → 𝕄) (x : 𝕄), (∀ i, b i ∈ M) →
      φ.Realize (Sum.elim (fun _ => x) b) → ∃ y ∈ M, φ.Realize (Sum.elim (fun _ => y) b)) :
    IsModelSet L M := by
  have hM : L.MeetsDefinable M := by
    rintro D ⟨x, hx⟩ hD
    obtain ⟨φ, hφ⟩ := definable_iff_exists_formula_sum.1 hD
    have key (y : 𝕄) : y ∈ D ↔ φ.Realize (Sum.elim (↑) fun _ => y) := Set.ext_iff.1 hφ fun _ => y
    obtain ⟨n, m, f, g, φ', -, -, h'⟩ :=
      (φ.relabel (Sum.elim Sum.inr fun _ => Sum.inl () : M ⊕ Fin 1 → Unit ⊕ M)).exists_fin_sum
    have key' (y : 𝕄) : y ∈ D ↔ (φ'.relabel (Sum.map (fun _ => ()) id)).Realize
        (Sum.elim (fun _ : Unit => y) fun i => (g i : 𝕄)) := by
      rw [key, Formula.realize_relabel, Sum.elim_comp_map]
      have := h' 𝕄 (fun _ => y) (↑)
      rw [Formula.realize_relabel, Sum.comp_elim] at this
      exact this
    obtain ⟨y, hyM, hy⟩ := h m _ _ x (fun i => (g i).2) ((key' x).1 hx)
    exact ⟨y, (key' y).2 hy, hyM⟩
  exact ⟨hM.toElementarySubstructure, hM.closure_eq_self⟩

theorem IsModelSet.nonempty [Nonempty 𝕄] {M : Set 𝕄} [h : IsModelSet L M] : M.Nonempty := by
  obtain ⟨S, rfl⟩ := h.exists_eq
  exact ⟨_, (Classical.arbitrary S).2⟩

/-- The range of an elementary embedding is a model. -/
theorem isModelSet_range_elementaryEmbedding {N : Type*} [L.Structure N] (f : N ↪ₑ[L] 𝕄) :
    IsModelSet L (range f) := by
  let e : N ≃[L] f.toEmbedding.toHom.range := f.toEmbedding.equivRange
  refine ⟨⟨f.toEmbedding.toHom.range, fun n φ x => ?_⟩, rfl⟩
  obtain ⟨y, rfl⟩ : ∃ y : Fin n → N, x = e ∘ y :=
    ⟨e.symm ∘ x, funext fun i => (e.apply_symm_apply (x i)).symm⟩
  exact (f.map_formula φ y).trans (StrongHomClass.realize_formula e φ).symm

/-- An automorphism maps models to models. -/
instance IsModelSet.image {M : Set 𝕄} [h : IsModelSet L M] (σ : 𝕄 ≃[L] 𝕄) :
    IsModelSet L (σ '' M) := by
  obtain ⟨S, rfl⟩ := h.exists_eq
  convert isModelSet_range_elementaryEmbedding (σ.toElementaryEmbedding.comp S.subtype)
  ext x
  simp

/-- Finitely many elements of the union of an increasing sequence of sets belong to one of these
sets. -/
theorem exists_forall_mem_of_monotone {X : Type*} {P : ℕ → Set X} (hP : Monotone P) {m : ℕ}
    {d : Fin m → X} (hd : ∀ i, d i ∈ ⋃ k, P k) : ∃ k, ∀ i, d i ∈ P k := by
  choose i hi using fun j => mem_iUnion.1 (hd j)
  exact ⟨Finset.univ.sup i, fun j => hP (Finset.le_sup (Finset.mem_univ j)) (hi j)⟩

/-- The union of an increasing sequence of models is a model. -/
theorem IsModelSet.iUnion_of_monotone {M : ℕ → Set 𝕄} [∀ i, IsModelSet L (M i)]
    (hM : Monotone M) : IsModelSet L (⋃ i, M i) := by
  refine isModelSet_of_forall_exists fun m φ b x hb hx => ?_
  obtain ⟨k, hk⟩ := exists_forall_mem_of_monotone hM hb
  obtain ⟨y, hyM, hy⟩ := IsModelSet.exists_realize (M := M k) φ hk hx
  exact ⟨y (), mem_iUnion.2 ⟨_, hyM ()⟩, hy⟩

/-- **Downward Löwenheim–Skolem** inside a model `M` that need not be small: each small subset `E`
of `M` is contained in a small model that is contained in `M`. -/
theorem exists_isModelSet_between [BigMonster L κ 𝕄] [RegularUncountable κ] {E M : Set 𝕄}
    [SmallerThan κ E] [hM : IsModelSet L M] (hEM : E ⊆ M) :
    ∃ N : Set 𝕄, IsModelSet L N ∧ SmallerThan κ N ∧ E ⊆ N ∧ N ⊆ M := by
  obtain ⟨S, rfl⟩ := hM.exists_eq
  have hκ : ℵ₀ < κ := RegularUncountable.aleph0_lt
  have hL := BigMonster.card_lt (L := L) (𝕄 := 𝕄)
  rcases lt_or_ge #S κ with hS | hS
  · exact ⟨S, ⟨S, rfl⟩, .of_mk_lt hS, hEM, Subset.rfl⟩
  have : Nonempty S := mk_ne_zero_iff.1 (((aleph0_pos.trans hκ).trans_le hS).ne')
  obtain ⟨c, hc⟩ := mem_range_lift_of_le hL.le
  have hcκ : c < κ := lift_lt.1 (hc.trans_lt hL)
  let E' : Set S := Subtype.val ⁻¹' E
  have : SmallerThan κ E' := .of_injective (fun x : E' => (⟨x.1.1, x.2⟩ : E)) fun x y hxy =>
    Subtype.ext (Subtype.ext (congrArg (fun z : E => (z : 𝕄)) hxy))
  have hμ : max (max ℵ₀ #E') c < κ := max_lt (max_lt hκ (SmallerThan.mk_lt κ E')) hcκ
  obtain ⟨N, hEN, hN⟩ := exists_elementarySubstructure_card_eq L E' (max (max ℵ₀ #E') c)
    ((le_max_left _ _).trans (le_max_left _ _))
    (lift_le.2 ((le_max_right _ _).trans (le_max_left _ _)))
    (hc ▸ lift_le.2 (le_max_right _ _)) (lift_le.2 (hμ.le.trans hS))
  have hNκ : SmallerThan κ N := .of_mk_lt ((lift_injective hN).trans_lt hμ)
  refine ⟨range (S.subtype.comp N.subtype), isModelSet_range_elementaryEmbedding _, inferInstance,
    fun x hx => ⟨⟨⟨x, hEM hx⟩, hEN hx⟩, rfl⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact x.1.2

/-- Each small set is contained in a small model. -/
theorem exists_isModelSet_superset [BigMonster L κ 𝕄] [RegularUncountable κ] (A : Set 𝕄)
    [SmallerThan κ A] : ∃ M : Set 𝕄, IsModelSet L M ∧ SmallerThan κ M ∧ A ⊆ M := by
  have : IsModelSet L (univ : Set 𝕄) := ⟨⊤, rfl⟩
  obtain ⟨M, hM, hMκ, hAM, -⟩ := exists_isModelSet_between (L := L) (κ := κ) (subset_univ A)
  exact ⟨M, hM, hMκ, hAM⟩

end Monster

end FirstOrder.Language
