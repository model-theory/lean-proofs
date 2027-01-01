module

public import Formalized.P0086.Tame.ElementarySubfield
public import Formalized.P0086.Tame.SortFormula
import Formalized.Common.SaturatedReduct
import Formalized.P0086.General.SaturatedEmbedding

/-!
# P0086: valued fields with Skolem functions

Let `(U, W)` be a valued field. We consider structures on `U` for a language `L` that expand the
structure of the valued field, such that every substructure is elementary as a valued field
(`P0086.Tame.IsSkolemExpansion`). The values and the residues of the elements of `U` are definable
quotients of `U` in the sense of `P0086.Tame.IsSortProjection`
(`P0086.Tame.IsSkolemExpansion.isSortProjection_valueUnit`,
`P0086.Tame.IsSkolemExpansion.isSortProjection_residueOr`).
-/

@[expose] public section

open Cardinal FirstOrder FirstOrder.Language IsLocalRing TauCeti ValuationSubring

universe w

namespace P0086.Tame

attribute [local instance] orderedGroupStructure Ring.compatibleRingOfRing

/-- A formula of the language of ordered groups about the values of finitely many elements is a
formula of the language of valued fields about these elements. -/
theorem exists_realize_iff_valueUnit {α : Type*} [Finite α] (χ : orderedGroup.Formula α) :
    ∃ ψ : valLang.Formula α, ∀ (K : Type w) [Field K] (V : ValuationSubring K) (x : α → K),
      V.Realize ψ x ↔ χ.Realize fun a => valueUnit V (x a) := by
  let χ' : valLang.Formula α := χ.toValueGroup
  -- we replace the element `0` by `1`
  have h1 : ValuedFieldType.Definable.{w} (α := α) fun F v => ∃ y : α → F.carrier,
      (∀ a, (¬ F.ring.valuation (v a) ≤ 0 ∧ F.ring.valuation (y a - v a) ≤ 0) ∨
        (F.ring.valuation (v a) ≤ 0 ∧ F.ring.valuation (y a - 1) ≤ 0)) ∧
          F.ring.Realize χ' y := by
    refine UniformlyDefinableOver.exists_tuple (P := fun (F : ValuedFieldType.{w})
      (v : α ⊕ α → F.carrier) => (∀ a, (¬ F.ring.valuation (v (.inl a)) ≤ 0 ∧
        F.ring.valuation (v (.inr a) - v (.inl a)) ≤ 0) ∨ (F.ring.valuation (v (.inl a)) ≤ 0 ∧
          F.ring.valuation (v (.inr a) - 1) ≤ 0)) ∧
            F.ring.Realize χ' (v ∘ Sum.inr)) ?_
    refine .and (.forall_finite fun a => .or (.and (.not ?_) ?_) (.and ?_ ?_)) ?_
    · exact (ValuedFieldType.definable_valuation_le (MvPolynomial.X (Sum.inl a)) 0).congr
        fun F v => by simp only [MvPolynomial.aeval_X, map_zero]
    · exact (ValuedFieldType.definable_valuation_le
        (MvPolynomial.X (Sum.inr a) - MvPolynomial.X (Sum.inl a)) 0).congr
          fun F v => by simp only [map_sub, MvPolynomial.aeval_X, map_zero]
    · exact (ValuedFieldType.definable_valuation_le (MvPolynomial.X (Sum.inl a)) 0).congr
        fun F v => by simp only [MvPolynomial.aeval_X, map_zero]
    · exact (ValuedFieldType.definable_valuation_le (MvPolynomial.X (Sum.inr a) - 1) 0).congr
        fun F v => by simp only [map_sub, map_one, MvPolynomial.aeval_X, map_zero]
    · exact (UniformlyDefinableOver.of_formula' (χ'.relabel Sum.inr)).congr fun F v => by
        rw [Formula.realize_relabel]
        rfl
  obtain ⟨ψ, hψ⟩ := h1
  refine ⟨ψ.relabel (Sum.elim id Empty.elim), fun K _ V x => ?_⟩
  classical
  let := V.valStructure
  have h2 : V.Realize (ψ.relabel (Sum.elim id Empty.elim)) x ↔ _ :=
    (Formula.realize_relabel (φ := ψ)).trans (Iff.trans (iff_of_eq (congrArg ψ.Realize
      (funext (by rintro (a | e); exacts [rfl, e.elim])))) (hψ ⟨K, V⟩ x))
  have h0 (z : K) : V.valuation z ≤ 0 ↔ z = 0 := by
    rw [nonpos_iff_eq_zero, V.valuation.zero_iff]
  simp only [h0, sub_eq_zero] at h2
  let y (a : α) : K := if x a = 0 then 1 else x a
  have hy (a : α) : y a ≠ 0 := by
    by_cases ha : x a = 0
    · simp only [y, ite_eq_left ha, ne_eq, one_ne_zero, not_false_eq_true]
    · simpa only [y, ite_eq_right ha] using ha
  have hxy : (fun a => valueUnit V (x a)) = fun a => valueUnit V (y a) := by
    funext a
    by_cases ha : x a = 0
    · simp only [y, ite_eq_left ha, ha, valueUnit_zero]
      exact (Units.ext (by rw [coe_valueUnit V one_ne_zero, map_one, Units.val_one])).symm
    · simp only [y, ite_eq_right ha]
  rw [h2, hxy, ← realize_toValueGroup_iff χ hy]
  constructor
  · rintro ⟨y', h3, h4⟩
    obtain rfl : y' = y := funext fun a => by
      rcases h3 a with ⟨ha, h⟩ | ⟨ha, h⟩
      · simp only [y, ite_eq_right ha, h]
      · simp only [y, ite_eq_left ha, h]
    exact h4
  · refine fun h3 => ⟨y, fun a => ?_, h3⟩
    by_cases ha : x a = 0
    · exact Or.inr ⟨ha, by simp only [y, ite_eq_left ha]⟩
    · exact Or.inl ⟨ha, by simp only [y, ite_eq_right ha]⟩

/-! ### Skolem functions -/

variable {L : Language.{0, 0}} {U : Type w} [Field U] [L.Structure U] {f : valLang →ᴸ L}
  {W : ValuationSubring U}

/-- The structure on `U` for the language `L` expands the structure of the valued field `(U, W)`,
and the substructures are elementary as valued fields. -/
structure IsSkolemExpansion (f : valLang →ᴸ L) (W : ValuationSubring U) : Prop where
  isExpansionOn : letI := W.valStructure; f.IsExpansionOn U
  isModelSet (S : L.Substructure U) : letI := W.valStructure; IsModelSet valLang (S : Set U)

namespace IsSkolemExpansion

variable (hW : IsSkolemExpansion f W)

include hW

theorem realize_onFormula {α : Type*} (φ : valLang.Formula α) (x : α → U) :
    (f.onFormula φ).Realize x ↔ W.Realize φ x := by
  let := W.valStructure
  have := hW.isExpansionOn
  exact f.realize_onFormula φ

/-- The substructures are elementary subfields. -/
theorem exists_subfield (S : L.Substructure U) :
    ∃ A₁ : Subfield U, (A₁ : Set U) = S ∧ IsElementarySubfield W A₁ :=
  exists_subfield_eq_of_isModelSet (hW.isModelSet S)

theorem isSaturated {κ : Cardinal.{w}} (h : L.IsSaturated κ U) (hκ : ℵ₀ ≤ κ) :
    letI := W.valStructure; valLang.IsSaturated κ U := by
  let := W.valStructure
  have := hW.isExpansionOn
  exact IsSaturated.of_isExpansionOn f h hκ

/-- The values of the elements of `U` form a definable quotient. -/
theorem isSortProjection_valueUnit : IsSortProjection L orderedGroup (valueUnit W) := by
  refine ⟨fun γ => ?_, fun n χ => ?_⟩
  · obtain ⟨x, -, hx⟩ := exists_valueUnit_eq γ
    exact ⟨x, hx⟩
  · obtain ⟨ψ, hψ⟩ := exists_realize_iff_valueUnit.{w} χ
    exact ⟨f.onFormula ψ, fun x => (hW.realize_onFormula ψ x).trans (hψ U W x)⟩

/-- The residues of the elements of `U` form a definable quotient. -/
theorem isSortProjection_residueOr : IsSortProjection L Language.ring (residueOr W) := by
  refine ⟨fun ρ => ?_, fun n θ => ?_⟩
  · obtain ⟨x, -, hx⟩ := exists_residueOr_eq W ρ
    exact ⟨x, hx⟩
  · obtain ⟨ψ, hψ⟩ := exists_realize_iff_residueOr.{w} θ
    exact ⟨f.onFormula ψ, fun x => (hW.realize_onFormula ψ x).trans (hψ U W x)⟩

/-- An automorphism of `U` for the language `L` is an automorphism of the valued field. -/
theorem exists_ringEquiv (σ : U ≃[L] U) :
    ∃ τ : U ≃+* U, (∀ x, τ x = σ x) ∧ W.comap (τ : U →+* U) = W := by
  let := W.valStructure
  have := hW.isExpansionOn
  let e : U ↪[valLang] U :=
    { toFun := σ
      inj' := σ.injective
      map_fun' := fun {n} g x => by
        have h := σ.map_fun (f.onFunction g) x
        rwa [LHom.map_onFunction, LHom.map_onFunction] at h
      map_rel' := fun {n} r x => by
        have h := σ.map_rel (f.onRelation r) x
        rwa [LHom.map_onRelation, LHom.map_onRelation] at h }
  obtain ⟨τ, hτ, hτW⟩ := ValuationSubring.exists_ringHom_eq W W e
  have hbij : Function.Bijective τ := by
    rw [show (τ : U → U) = σ from funext hτ]
    exact σ.bijective
  exact ⟨RingEquiv.ofBijective τ hbij, hτ, hτW⟩

end IsSkolemExpansion

end P0086.Tame
