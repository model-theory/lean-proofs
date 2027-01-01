module

public import Formalized.Common.InterpGroupOver
public import Formalized.Common.OMinimalCauchy
public import Formalized.P0109.General.Basic

/-!
# Interpretable groups as sorts

The groups in this folder are given by `FirstOrder.Language.InterpGroup`: their elements are
represented by tuples. In proofs it is easier to regard such a group as a sort, because then the
tactic `fun_prop` can show that sets and maps are definable, see `Formalized.Common.DefinableSort`.
This file translates the notions.

* `P0109.General.plots`: the group as a space with plots. It is a sort with a definable
  multiplication (`isSort_plots`, `definableMul_plots`), and it has coordinates if the group is a
  definable group (`hasCoordinates_plots`).
* `isDefinable_iff_plots`, `isDefinableRel_iff_plots`: definable sets and relations.
* `IsTameSort`: tame groups as sorts.
* `subgroupPlots`: a subgroup as a space with plots.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set

universe u v w w'

namespace P0109.General

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {Q : Type w} [Group Q]
  {Q' : Type w} [Group Q'] (D : L.InterpGroup M Q) (D' : L.InterpGroup M Q')

/-- An interpretable group as a space with plots. -/
@[reducible] noncomputable def plots : PlotSpace L M Q := (D.toSort D.isOver_univ).plotSpace

/-- An interpretable group is a sort. -/
theorem isSort_plots : letI := plots D; IsSort L M Q := (D.toSort D.isOver_univ).isSort

/-- The multiplication of an interpretable group is definable. -/
theorem definableMul_plots : letI := plots D; DefinableMul L M Q :=
  letI := plots D; ⟨D.isOver_univ.definableOver_mul⟩

variable {D D'}

/-- The definable subsets of the group are the definable subsets of the sort. -/
theorem isDefinable_iff_plots {S : Set Q} :
    D.IsDefinable S ↔ letI := plots D; L.IsDefinableSetOver (univ : Set M) S :=
  InterpGroup.isDefinable_iff D.isOver_univ

/-- A map to the group is definable if and only if its graph is definable in terms of the
representing tuples. -/
theorem definableOver_proj_iff {X : Type*} [PlotSpace L M X] {P : X → Q → Prop} :
    (letI := plots D; L.DefinableOver (univ : Set M) fun x : X × Q => P x.1 x.2) ↔
      L.DefinableOver (univ : Set M) fun x : X × (Fin D.n → M) =>
        x.2 ∈ D.carrier ∧ P x.1 (D.proj x.2) :=
  D.isOver_univ.definableOver_iff subset_rfl

/-- The definable relations between two groups are the definable relations between the sorts. -/
theorem isDefinableRel_iff_plots {R : Q → Q' → Prop} :
    IsDefinableRel D D' R ↔ letI := plots D; letI := plots D'
      L.DefinableOver (univ : Set M) fun p : Q × Q' => R p.1 p.2 := by
  let := plots D
  let := plots D'
  rw [definableOver_proj_iff (D := D') (P := fun x y => R x y)]
  have h : (L.DefinableOver (univ : Set M) fun x : Q × (Fin D'.n → M) =>
      x.2 ∈ D'.carrier ∧ R x.1 (D'.proj x.2)) ↔
      L.DefinableOver (univ : Set M) fun x : (Fin D'.n → M) × Q =>
        x.1 ∈ D'.carrier ∧ R x.2 (D'.proj x.1) :=
    ⟨fun h => h.comp (g := fun x : (Fin D'.n → M) × Q => (x.2, x.1)) (by fun_prop),
      fun h => h.comp (g := fun x : Q × (Fin D'.n → M) => (x.2, x.1)) (by fun_prop)⟩
  rw [h, definableOver_proj_iff (D := D)
    (P := fun (x : Fin D'.n → M) y => x ∈ D'.carrier ∧ R y (D'.proj x))]
  constructor
  · intro h
    refine (congrArg _ (funext fun x => propext ?_)).mp ((definableOver_iff_definable.2 h).comp
      (g := fun x : (Fin D'.n → M) × (Fin D.n → M) => Sum.elim x.2 x.1) (by fun_prop))
    exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩
  · intro h
    refine definableOver_iff_definable.1 ((congrArg _ (funext fun x => propext ?_)).mp (h.comp
      (g := fun z : Fin D.n ⊕ Fin D'.n → M => (z ∘ Sum.inr, z ∘ Sum.inl)) (by fun_prop)))
    exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩

/-- The definable homomorphisms are the homomorphisms that are definable maps of sorts. -/
theorem isDefinableHom_iff_plots {f : Q →* Q'} :
    IsDefinableHom D D' f ↔ letI := plots D; letI := plots D'
      L.DefinableOver (univ : Set M) f := by
  let := plots D
  let := plots D'
  have := isSort_plots D
  have := isSort_plots D'
  rw [IsDefinableHom, isDefinableRel_iff_plots]
  exact ⟨fun h => .of_graph_sort h, fun h => .eq_sort (h.comp .fst) .snd⟩

/-- A definable group, as a sort, has coordinates: an element is represented by only one tuple. -/
theorem hasCoordinates_plots (hD : D.IsDefinableGroup) :
    letI := plots D; HasCoordinates L M Q := by
  let := plots D
  have := isSort_plots D
  choose c hc hc' using fun q : Q => D.surjOn (mem_univ q)
  refine ⟨D.n, c, fun q q' h => by rw [← hc' q, h, hc' q'], ?_⟩
  refine .of_graph_sort ?_
  have h₁ : L.DefinableOver (univ : Set M) fun p : (Fin D.n → M) × Q => c p.2 = p.1 := by
    rw [definableOver_proj_iff (P := fun x q => c q = x)]
    have h₂ : L.DefinableOver (univ : Set M) fun p : (Fin D.n → M) × (Fin D.n → M) =>
        p.2 ∈ D.carrier ∧ p.2 = p.1 :=
      .and (D.isOver_univ.definableOver_mem.comp .snd) (by fun_prop)
    refine (congrArg _ (funext fun p => propext (and_congr_right fun hp => ?_))).mp h₂
    exact ⟨fun h => h ▸ hD (hc _) hp (hc' _), fun h => hD hp (h ▸ hc _) (by rw [← h, hc'])⟩
  exact h₁.comp (g := fun p : Q × (Fin D.n → M) => (p.2, p.1)) (by fun_prop)

/-! ### Tame groups -/

variable (L M) in
/-- A group that is a sort is *tame* if it is the image of a definable group under a definable
homomorphism whose kernel has no elements of finite order. -/
def IsTameSort (Q : Type w) [Group Q] [PlotSpace L M Q] : Prop :=
  ∃ (G : Type w) (_ : Group G) (_ : PlotSpace L M G) (f : G →* Q), IsSort L M G ∧
    HasCoordinates L M G ∧ DefinableMul L M G ∧ Function.Surjective f ∧
      L.DefinableOver (univ : Set M) f ∧ ∀ x ∈ f.ker, IsOfFinOrder x → x = 1

/-- A tame group is tame as a sort. -/
theorem IsTame.isTameSort (hD : IsTame D) : letI := plots D; IsTameSort L M Q := by
  let := plots D
  obtain ⟨G, _, DG, f, hG, hf, hfD, hker⟩ := hD
  exact ⟨G, inferInstance, plots DG, f, isSort_plots DG, hasCoordinates_plots hG,
    definableMul_plots DG, hf, isDefinableHom_iff_plots.1 hfD, hker⟩

/-! ### Subgroups as sorts -/

section Subtype

variable {X G W : Type*} [PlotSpace L M X] [PlotSpace L M G]

/-- Definable maps to a type with the plots of a larger space. -/
theorem definableOver_comap_iff {e : W → G} {f : X → W} :
    (letI := PlotSpace.comap (L := L) (M := M) e; L.DefinableOver (univ : Set M) f) ↔
      L.DefinableOver (univ : Set M) fun x => e (f x) := by
  let := PlotSpace.comap (L := L) (M := M) e
  rw [definableOver_univ_iff, definableOver_univ_iff]
  exact Iff.rfl

variable [Group G] {H : Subgroup G}

variable (L M H) in
/-- A subgroup with the plots of the whole group. -/
@[reducible] def subgroupPlots : PlotSpace L M H := PlotSpace.comap (Subtype.val : H → G)

/-- The inclusion of a subgroup is definable. -/
theorem definableOver_subtype_val :
    letI := subgroupPlots L M H; L.DefinableOver (univ : Set M) (Subtype.val : H → G) :=
  IsSort.definableOver_comap _

/-- A definable subgroup is a sort. -/
theorem isSort_subgroupPlots [IsSort L M G] (hH : L.IsDefinableSetOver (univ : Set M) (H : Set G)) :
    letI := subgroupPlots L M H; IsSort L M H :=
  IsSort.isSort_comap Subtype.val_injective (by rwa [Subtype.range_coe])

/-- A subgroup of a group with coordinates has coordinates. -/
theorem hasCoordinates_subgroupPlots [HasCoordinates L M G] :
    letI := subgroupPlots L M H; HasCoordinates L M H :=
  HasCoordinates.comap Subtype.val_injective

/-- The multiplication of a subgroup is definable. -/
theorem definableMul_subgroupPlots [DefinableMul L M G] :
    letI := subgroupPlots L M H; DefinableMul L M H := by
  let := subgroupPlots L M H
  refine ⟨definableOver_comap_iff.2 ?_⟩
  exact .mul_group (definableOver_subtype_val.comp .fst) (definableOver_subtype_val.comp .snd)

/-- Definable subsets of a definable subgroup. -/
theorem isDefinableSetOver_subgroupPlots_iff [IsSort L M G]
    (hH : L.IsDefinableSetOver (univ : Set M) (H : Set G)) {S : Set H} :
    (letI := subgroupPlots L M H; L.IsDefinableSetOver (univ : Set M) S) ↔
      L.IsDefinableSetOver (univ : Set M) (Subtype.val '' S) := by
  let := subgroupPlots L M H
  have := isSort_subgroupPlots hH
  constructor
  · intro h
    exact .exists_sort (.and (h.comp .snd) (.eq_sort (definableOver_subtype_val.comp .snd) .fst))
  · intro h
    refine (congrArg _ (funext fun x => propext ?_)).mp (h.comp definableOver_subtype_val)
    exact ⟨fun ⟨y, hy, hxy⟩ => Subtype.ext hxy ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

end Subtype

end P0109.General
