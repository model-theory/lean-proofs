module

public import Formalized.Common.SaturatedDefinable
public import Formalized.Vendor.PaperLib.ModelTheory.DefinableClosure
import Mathlib.ModelTheory.Skolem

/-!
# The size of definable sets, algebraic closures and elementary submodels

* `FirstOrder.Language.IsSaturated.le_mk_of_definable₁`: infinite definable sets in a `κ`-saturated
  structure have at least `κ` elements.
* `FirstOrder.Language.mk_acl_lt`: `acl A` has fewer than `κ` elements if `A` has fewer than `κ`
  elements and `κ` is uncountable and larger than the language.
* `FirstOrder.Language.IsSaturated.exists_elementarySubstructure`: under the same condition, a
  subset `A` of a `κ`-saturated structure is contained in an elementary substructure with fewer than
  `κ` elements.
-/

public section

universe u v w

open Cardinal

namespace FirstOrder.Language

variable {L : Language.{u, v}} {κ : Cardinal.{w}}

variable {M : Type w} [L.Structure M]

/-- In a `κ`-saturated structure, an infinite definable set has at least `κ` elements. For sets of
tuples see `FirstOrder.Language.IsSaturated.le_mk_of_definable`. -/
theorem IsSaturated.le_mk_of_definable₁ (h : L.IsSaturated κ M) (hκ : ℵ₀ ≤ κ) {X : Set M}
    (hX : (Set.univ : Set M).Definable₁ L X) (hinf : X.Infinite) : κ ≤ #X := by
  let e : {x : Fin 1 → M | x 0 ∈ X} ≃ X :=
    (_root_.Equiv.funUnique (Fin 1) M).subtypeEquiv fun x => Iff.rfl
  rw [← mk_congr e]
  refine h.le_mk_of_definable hκ hX ?_
  rw [← Set.infinite_coe_iff] at hinf ⊢
  exact e.infinite_iff.2 hinf

/-- An infinite `κ`-saturated structure has at least `κ` elements. -/
theorem IsSaturated.le_mk [Infinite M] (h : L.IsSaturated κ M) (hκ : ℵ₀ ≤ κ) : κ ≤ #M := by
  have hX : (Set.univ : Set M).Definable₁ L (Set.univ : Set M) := by
    simp [Set.Definable₁]
  simpa using h.le_mk_of_definable₁ hκ hX Set.infinite_univ

/-- The algebraic closure of a set of fewer than `κ` elements has fewer than `κ` elements, if `κ` is
uncountable and larger than the language. -/
theorem mk_acl_lt (hκ : ℵ₀ < κ) (hL : lift.{w} L.card < lift.{max u v} κ) {A : Set M}
    (hA : #A < κ) : #(L.acl M A) < κ := by
  let S (X : {X : Set (Fin 1 → M) // A.Definable L X}) : Set M :=
    {b | X.1.Finite ∧ (fun _ => b) ∈ X.1}
  have hS (X) : #(S X) ≤ ℵ₀ := by
    refine (Set.Finite.mk_lt_aleph0 ?_).le
    by_cases hX : X.1.Finite
    · exact (hX.preimage (f := fun (b : M) (_ : Fin 1) => b)
        (fun x _ y _ hxy => congrFun hxy 0)).subset fun b hb => hb.2
    · exact (Set.finite_empty).subset fun b hb => hX hb.1
  have hsub : L.acl M A ⊆ ⋃ X, S X := by
    rintro b ⟨D, hD, hDfin, hb⟩
    refine Set.mem_iUnion.2 ⟨⟨_, hD⟩, ?_, hb⟩
    exact Set.Finite.of_injOn (f := fun x => x 0) (t := D) (fun x hx => hx)
      (fun x _ y _ hxy => funext fun i => by rwa [Subsingleton.elim i 0]) hDfin
  refine ((mk_le_mk_of_subset hsub).trans (mk_iUnion_le S)).trans_lt ?_
  exact (mul_le_mul' le_rfl (ciSup_le' hS)).trans_lt
    (mul_lt_of_lt hκ.le (mk_definable_lt hκ hL hA 1) hκ)

/-- Let `M` be `κ`-saturated, where `κ` is uncountable and larger than the language. Each set of
fewer than `κ` elements is contained in an elementary substructure with fewer than `κ` elements. -/
theorem IsSaturated.exists_elementarySubstructure (h : L.IsSaturated κ M) (hκ : ℵ₀ < κ)
    (hL : lift.{w} L.card < lift.{max u v} κ) {A : Set M} (hA : #A < κ) :
    ∃ S : L.ElementarySubstructure M, A ⊆ S ∧ #S < κ := by
  rcases finite_or_infinite M with hM | hM
  · exact ⟨⊤, fun x _ => ElementarySubstructure.mem_top x, (mk_lt_aleph0 _).trans hκ⟩
  obtain ⟨c, hc⟩ := mem_range_lift_of_le hL.le
  have hcκ : c < κ := lift_lt.1 (hc.trans_lt hL)
  obtain ⟨S, hAS, hS⟩ := exists_elementarySubstructure_card_eq L A (max (max ℵ₀ #A) c)
    ((le_max_left _ _).trans (le_max_left _ _))
    (lift_le.2 ((le_max_right _ _).trans (le_max_left _ _)))
    (hc ▸ lift_le.2 (le_max_right _ _))
    (lift_le.2 ((max_lt (max_lt hκ hA) hcκ).le.trans (h.le_mk hκ.le)))
  exact ⟨S, hAS, (lift_injective hS).trans_lt (max_lt (max_lt hκ hA) hcκ)⟩

end FirstOrder.Language
