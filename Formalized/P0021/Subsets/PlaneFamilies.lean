module

public import Formalized.Common.DefinableRelations
public import Formalized.Common.Trichotomy.Defs
public import Formalized.Common.Trichotomy.Excellent
import Formalized.Common.ElementaryDefinable
import Formalized.Common.ElementaryTransfer
import Formalized.Common.SortOver
import Formalized.Common.Trichotomy.StronglyMinimal

/-!
# Local modularity and elementary extensions

Let `M` be a strongly minimal structure that is not locally modular, and let `M₁` be an elementary
extension of `M` for the language of all relations of `M` that are definable with parameters. The
family of plane curves that shows that `M` is not locally modular is given by two formulas of this
language without parameters, and the conditions on the family are expressed by formulas. So the same
formulas define such a family in `M₁` (`P0021.IsPlaneFamily.of_elementary`). Hence:

* `P0021.not_isLocallyModular_of_elementary`: the structure `M₁` is not locally modular.
* `P0021.exists_excellentFamily_of_elementary`: if the algebraic closure of a finite set in `M₁` is
  never all of `M₁`, then there is an excellent family of plane curves in `M₁`.

We also show that `M` is strongly minimal for the language of all its definable relations
(`P0021.isStronglyMinimal_definableRel`).
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language Trichotomy

universe u v w w'

namespace P0021

section Formulas

variable {Λ : Language.{u, v}} {M : Type w} {N : Type w'} [Λ.Structure M] [Λ.Structure N]

variable (M) in
/-- The formulas `φ` and `ψ` define in `M` a family of plane curves as in the definition of local
modularity: the set of the parameters has rank two, the curves have rank one, and every curve has an
infinite intersection with only finitely many others. -/
structure IsPlaneFamily {k : ℕ} (φ : Λ.Formula (Fin k)) (ψ : Λ.Formula (Fin k ⊕ Fin 2)) : Prop where
  hasRank_params : HasRank 2 {s : Fin k → M | φ.Realize s}
  hasRank_curve : ∀ s : Fin k → M, φ.Realize s →
    HasRank 1 {P : Fin 2 → M | ψ.Realize (Sum.elim s P)}
  finite_inter : ∀ s : Fin k → M, φ.Realize s → {s' : Fin k → M | φ.Realize s' ∧
    {P : Fin 2 → M | ψ.Realize (Sum.elim s P) ∧ ψ.Realize (Sum.elim s' P)}.Infinite}.Finite

namespace IsPlaneFamily

variable {k : ℕ} {φ : Λ.Formula (Fin k)} {ψ : Λ.Formula (Fin k ⊕ Fin 2)}

/-- The formulas that define a family of plane curves in a strongly minimal structure define such a
family in every elementary extension. -/
theorem of_elementary (h : IsPlaneFamily M φ ψ) (j : M ↪ₑ[Λ] N) (hM : Λ.IsStronglyMinimal M) :
    IsPlaneFamily N φ ψ := by
  have hMN := j.elementarilyEquivalent
  -- a condition that holds for all tuples from `M` holds for all tuples from `N`
  have key (θ : Λ.Formula (Fin k)) (h : ∀ v : Fin k → M, θ.Realize v) (v : Fin k → N) :
      θ.Realize v :=
    j.forall_of_forall_comp ((definableOver_iff_definable.2 (empty_definable_iff.2
      ⟨θ, rfl⟩)).mono (empty_subset _)) (fun v => (j.map_formula θ v).2 (h v)) v
  have h₁ (m : ℕ) : RankGE m {s : Fin k → N | φ.Realize s} ↔
      RankGE m {s : Fin k → M | φ.Realize s} := by
    obtain ⟨θ, h₄, h₄'⟩ := hM.exists_formula_rankGE hMN (α := Fin 0) (φ.relabel Sum.inr) m
    simp only [Formula.realize_relabel, Sum.elim_comp_inr] at h₄ h₄'
    rw [← h₄ ![], ← h₄' (j ∘ ![]), j.map_formula]
  refine ⟨⟨(h₁ 2).2 h.hasRank_params.1, fun h₂ => h.hasRank_params.2 ((h₁ 3).1 h₂)⟩,
    fun s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨θ₁, h₄, h₄'⟩ := hM.exists_formula_rankGE hMN ψ 1
    obtain ⟨θ₂, h₅, h₅'⟩ := hM.exists_formula_rankGE hMN ψ 2
    have h₂ := key (φ.imp (θ₁ ⊓ θ₂.not)) (fun v => by
      rw [Formula.realize_imp, Formula.realize_inf, Formula.realize_not, h₄, h₅]
      exact h.hasRank_curve v) s
    rw [Formula.realize_imp, Formula.realize_inf, Formula.realize_not, h₄', h₅'] at h₂
    exact h₂ hs
  · obtain ⟨χ, h₄, h₄'⟩ := hM.exists_formula_infinite hMN (α := Fin k ⊕ Fin k)
      (ψ.relabel (Sum.map Sum.inl id) ⊓ ψ.relabel (Sum.map Sum.inr id))
    obtain ⟨ω, h₅, h₅'⟩ := hM.exists_formula_infinite hMN (φ.relabel Sum.inr ⊓ χ)
    simp only [Formula.realize_inf, Formula.realize_relabel, Sum.elim_comp_map, Sum.elim_comp_inr,
      Function.comp_id] at h₄ h₄' h₅ h₅'
    have h₂ := key (φ.imp ω.not) (fun v => by
      rw [Formula.realize_imp, Formula.realize_not, h₅, not_infinite]
      simpa only [h₄, Sum.elim_comp_inl, Sum.elim_comp_inr] using h.finite_inter v) s
    rw [Formula.realize_imp, Formula.realize_not, h₅', not_infinite] at h₂
    simpa only [h₄', Sum.elim_comp_inl, Sum.elim_comp_inr] using h₂ hs

/-- A structure with such a family is not locally modular. -/
theorem not_isLocallyModular (h : IsPlaneFamily M φ ψ) : ¬ IsLocallyModular Λ M :=
  not_not.2 ⟨k, _, _, (empty_definable_iff.2 ⟨φ, rfl⟩).mono (empty_subset _),
    (empty_definable_iff.2 ⟨ψ, rfl⟩).mono (empty_subset _), h.hasRank_params, h.hasRank_curve,
    h.finite_inter⟩

/-- A set of rank one in the plane is infinite, and only finitely many vertical lines have an
infinite intersection with it. -/
theorem _root_.P0021.infinite_and_finite_of_hasRank_one {D : Set (Fin 2 → N)} (h : HasRank 1 D) :
    D.Infinite ∧ {x | {y | ![x, y] ∈ D}.Infinite}.Finite := by
  constructor
  · obtain ⟨σ, hσ⟩ := h.1
    refine fun hfin => hσ (((hfin.image fun P : Fin 2 → N => P ∘ σ).image fun v => v 0).subset ?_)
    rintro a ⟨v, hv⟩
    exact ⟨_, hv, rfl⟩
  · by_contra hinf
    refine h.2 ⟨id, Set.Infinite.mono (fun x hx => ?_) hinf⟩
    exact Set.Infinite.mono (fun y hy => ⟨![], _, hy, rfl⟩) hx

/-- If there is such a family in the strongly minimal structure `N` and the algebraic closure of a
finite set is never all of `N`, then there is an excellent family in `N`. -/
theorem exists_excellentFamily (h : IsPlaneFamily N φ ψ) (hN : Λ.IsStronglyMinimal N)
    (hsmall : ∀ A : Set N, A.Finite → Λ.acl N A ≠ Set.univ) : Nonempty (ExcellentFamily Λ N) := by
  have hS : Λ.IsDefinableSetOver (∅ : Set N) {s : Fin k → N | φ.Realize s} :=
    isDefinableSetOver_iff_definable.2 (empty_definable_iff.2 ⟨φ, rfl⟩)
  have hC : Λ.DefinableOver (∅ : Set N) fun s : Fin k → N =>
      {p : N × N | ψ.Realize (Sum.elim s ![p.1, p.2])} := by
    have h : Λ.DefinableOver (∅ : Set N) fun v : Fin k ⊕ Fin 2 → N => ψ.Realize v :=
      definableOver_iff_definable.2 (empty_definable_iff.2 ⟨ψ, rfl⟩)
    exact .ofPred (h.comp (g := fun p : (Fin k → N) × (N × N) => Sum.elim p.1 ![p.2.1, p.2.2])
      (by fun_prop))
  have hinj : Function.Injective fun p : N × N => ![p.1, p.2] := fun p q h =>
    Prod.ext (congrFun h 0) (congrFun h 1)
  refine Trichotomy.exists_excellentFamily hN hsmall hS hC (fun s hs => ?_) (fun s hs => ?_) ?_
  · obtain ⟨h₄, h₅⟩ := infinite_and_finite_of_hasRank_one (h.hasRank_curve s hs)
    refine ⟨fun hfin => h₄ ((hfin.image fun p => ![p.1, p.2]).subset fun P hP => ?_), h₅⟩
    have h : ![P 0, P 1] = P := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    refine ⟨(P 0, P 1), ?_, h⟩
    change ψ.Realize (Sum.elim s ![P 0, P 1])
    rwa [h]
  · refine (h.finite_inter s hs).subset fun s' hs' => ⟨hs'.1, ?_⟩
    refine (hs'.2.image (f := fun p : N × N => ![p.1, p.2]) hinj.injOn).mono ?_
    rintro _ ⟨p, hp, rfl⟩
    exact hp
  · have hr := fun m => hN.rankGE_iff (A := ∅) (fun F hF => by
      rw [empty_union]; exact hsmall F hF) hS m
    obtain ⟨s, hs, h₄⟩ := (hr 2).1 h.hasRank_params.1
    refine ⟨s, hs, le_antisymm ?_ h₄⟩
    by_contra h₅
    exact h.hasRank_params.2 ((hr 3).2 ⟨s, hs, not_le.1 h₅⟩)

end IsPlaneFamily

end Formulas

/-! ### The language of all definable relations -/

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- A strongly minimal structure is strongly minimal for the language of all its definable
relations. -/
theorem isStronglyMinimal_definableRel (hM : L.IsStronglyMinimal M) :
    (definableRel L M).IsStronglyMinimal M := by
  refine ⟨hM.1, fun n φ => ?_⟩
  have hφ : L.IsDefinableSetOver (univ : Set M) {v : Fin n ⊕ Fin 1 → M | φ.Realize v} :=
    isDefinableSetOver_definableRel_iff.1
      (isDefinableSetOver_iff_definable.2 (empty_definable_iff.2 ⟨φ, rfl⟩))
  refine hM.exists_encard_le_or (S := fun u : Fin n → M =>
    {y | φ.Realize (Sum.elim u fun _ => y)}) ?_
  change L.DefinableOver univ fun u : Fin n → M =>
    {y | (Sum.elim u fun _ : Fin 1 => y) ∈ {v | φ.Realize v}}
  fun_prop (disch := assumption)

/-- If `M` is not locally modular, then this is shown by a family of plane curves that is given by
formulas without parameters in the language of all definable relations. -/
theorem exists_isPlaneFamily (hlm : ¬ IsLocallyModular L M) :
    ∃ (k : ℕ) (φ : (definableRel L M).Formula (Fin k))
      (ψ : (definableRel L M).Formula (Fin k ⊕ Fin 2)), IsPlaneFamily M φ ψ := by
  obtain ⟨k, S, C, hS, hC, h₁, h₂, h₃⟩ := not_not.1 hlm
  obtain ⟨φ, rfl⟩ := empty_definable_iff.1 (isDefinableSetOver_iff_definable.1
    (isDefinableSetOver_definableRel_iff.2 (isDefinableSetOver_iff_definable.2 hS)))
  obtain ⟨ψ, rfl⟩ := empty_definable_iff.1 (isDefinableSetOver_iff_definable.1
    (isDefinableSetOver_definableRel_iff.2 (isDefinableSetOver_iff_definable.2 hC)))
  exact ⟨k, φ, ψ, h₁, h₂, h₃⟩

variable {M₁ : Type w'} [(definableRel L M).Structure M₁] (hM : L.IsStronglyMinimal M)
  (j : M ↪ₑ[definableRel L M] M₁) (hlm : ¬ IsLocallyModular L M)

include hM j hlm

/-- If `M` is not locally modular, then every elementary extension of `M` for the language of all
definable relations of `M` is not locally modular. -/
theorem not_isLocallyModular_of_elementary : ¬ IsLocallyModular (definableRel L M) M₁ :=
  let ⟨_, _, _, h⟩ := exists_isPlaneFamily hlm
  (h.of_elementary j (isStronglyMinimal_definableRel hM)).not_isLocallyModular

/-- If `M` is not locally modular, then there is an excellent family of plane curves in every
elementary extension of `M`, for the language of all definable relations of `M`, in which the
algebraic closure of a finite set is never everything. -/
theorem exists_excellentFamily_of_elementary
    (hsmall : ∀ A : Set M₁, A.Finite → (definableRel L M).acl M₁ A ≠ Set.univ) :
    Nonempty (ExcellentFamily (definableRel L M) M₁) := by
  obtain ⟨_, _, _, h⟩ := exists_isPlaneFamily hlm
  have hM' := isStronglyMinimal_definableRel hM
  exact (h.of_elementary j hM').exists_excellentFamily
    (j.elementarilyEquivalent.isStronglyMinimal_iff.1 hM') hsmall

end P0021
