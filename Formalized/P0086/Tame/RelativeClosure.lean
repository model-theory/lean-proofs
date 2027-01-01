module

public import Formalized.P0086.Tame.ElementarySubfield
public import Formalized.P0086.Tame.ImmediateGerm
import Formalized.Common.HahnField.Models
import Formalized.Common.ValuedExtension
import PaperLib.ModelTheory.Saturation.Frayne

/-!
# P0086: relative algebraic closures in an elementary extension

Let `(U, W)` be a tame field with an elementary subfield `A₁`, and let `a` be an element of `U`
that has no best approximation in `A₁`. We show that the relative algebraic closure of `A₁(a)` in
`U` is an immediate extension of `A₁` and is tame
(`P0086.Tame.IsElementarySubfield.isTame_of_forall_mem_iff`). For the proof we embed `U` over `A₁`
into an ultrapower of `A₁` (`P0086.Tame.IsElementarySubfield.exists_ringHom_germ`).
-/

@[expose] public section

open Filter FirstOrder FirstOrder.Language HahnField IntermediateField IsLocalRing TauCeti
  ValuationSubring

universe w

namespace P0086.Tame

variable {U : Type w} [Field U] {W : ValuationSubring U} {A₁ : Subfield U}

/-- **Embedding into an ultrapower.** A valued field `U` with an elementary subfield `A₁` has an
embedding over `A₁` into an ultrapower of `A₁`, and the image of `U` is relatively algebraically
closed in the ultrapower. -/
theorem IsElementarySubfield.exists_ringHom_germ (hA : IsElementarySubfield W A₁) :
    ∃ (I : Type w) (D : Ultrafilter I) (j : U →+* (D : Filter I).Germ A₁),
      (∀ c : A₁, j c = Germ.constRingHom A₁ (D : Filter I) c) ∧
        ((W.comap A₁.subtype).germ D).comap j = W ∧
          ∀ y, IsAlgebraic j.fieldRange y → y ∈ j.fieldRange := by
  let V := W.comap A₁.subtype
  let := W.valStructure
  let := V.valStructure
  let : (constantsOn A₁).Structure U := constantsOn.structure fun c : A₁ => (c : U)
  -- the equivalence in the language with constants for the elements of `A₁`
  have hUA : U ≅[valLang[[A₁]]] A₁ := elementarilyEquivalent_iff.2 fun σ => by
    obtain ⟨φ, rfl⟩ := Formula.equivSentence.surjective σ
    rw [Formula.realize_equivSentence, Formula.realize_equivSentence]
    exact (hA.realize_iff φ id).symm
  obtain ⟨I, D, ⟨f⟩⟩ := hUA.exists_ultrapower_elementaryEmbedding
  let : valLang[[A₁]].Structure (Ultrapower D A₁) := Ultraproduct.structure
  have hexp : (valLang.lhomWithConstants A₁).IsExpansionOn (Ultrapower D A₁) :=
    ⟨fun f x => rfl, fun R x => rfl⟩
  let f₀ : U ↪ₑ[valLang] Ultrapower D A₁ := ⟨f, fun n φ x => by
    have h1 := f.map_formula ((valLang.lhomWithConstants A₁).onFormula φ) x
    rwa [LHom.realize_onFormula, LHom.realize_onFormula] at h1⟩
  obtain ⟨f₁, hf₁⟩ : ∃ f₁ : @ElementaryEmbedding valLang U ((D : Filter I).Germ A₁) W.valStructure
      (V.germ D).valStructure, ∀ x, f₁ x = f x := by
    rw [valStructure_germ]
    exact ⟨f₀, fun _ => rfl⟩
  obtain ⟨e, he, hW, hroot⟩ := exists_ringHom_of_elementaryEmbedding f₁
  refine ⟨I, D, e, fun c => ?_, hW, fun y hy =>
    mem_fieldRange_of_forall_exists_root hy fun P hP h => hroot P hP ⟨y, h⟩⟩
  refine ((he c).trans (hf₁ c)).trans ((f.map_constants (valLang.con c)).trans ?_)
  exact (Ultraproduct.funMap_cast (M := fun _ : I => A₁) (u := D)
    (valLang.con c : valLang[[A₁]].Constants) (default : Fin 0 → I → A₁) :)

/-- Elementary subfields are relatively algebraically closed. -/
theorem IsElementarySubfield.exists_eq_of_isAlgebraic (hA : IsElementarySubfield W A₁) {y : U}
    (hy : IsAlgebraic A₁ y) : ∃ c : A₁, (c : U) = y := by
  let := W.valStructure
  let := (W.comap A₁.subtype).valStructure
  let f : A₁ ↪ₑ[valLang] U := ⟨A₁.subtype, fun {n} φ x => (hA n φ x).symm⟩
  obtain ⟨e, he, -, hroot⟩ := exists_ringHom_of_elementaryEmbedding f
  have h1 : IsAlgebraic e.fieldRange y := hy.ringHom_of_comp_eq e.rangeRestrictField (RingHom.id U)
    e.rangeRestrictField.injective (RingHom.ext fun c => he c)
  obtain ⟨c, hc⟩ := mem_fieldRange_of_forall_exists_root h1 fun P hP h => hroot P hP ⟨y, h⟩
  exact ⟨c, (he c).symm.trans hc⟩

/-- **Relative algebraic closures in an elementary extension.** Let `(U, W)` be a tame field, let
`A₁` be an elementary subfield whose residue field is Artin–Schreier finite, and let `a` be an
element of `U` that has no best approximation in `A₁`. Let `E` be the field of all elements of `U`
that are algebraic over `A₁(a)`. Then `E` is an immediate extension of `A₁`, and it is tame. -/
theorem IsElementarySubfield.isTame_of_forall_mem_iff (hW : W.IsTame)
    (hA : IsElementarySubfield W A₁)
    (hAF : IsArtinSchreierFinite (ResidueField (W.comap A₁.subtype))) {a : U}
    (ha : ∀ y : A₁, ∃ d : A₁, W.valuation (a - d) < W.valuation (a - y)) {E : Subfield U}
    (hE : ∀ y, y ∈ E ↔ IsAlgebraic A₁⟮a⟯ y) :
    (∀ y ∈ E, y ≠ 0 → ∃ c : A₁, W.valuation (y - c) < W.valuation y) ∧
      (W.comap E.subtype).IsTame := by
  obtain ⟨I, D, j, hj, hjW, hjalg⟩ := hA.exists_ringHom_germ
  let V := W.comap A₁.subtype
  have hV : V.IsTame := hA.isTame hW
  have hjv (x y : U) : (V.germ D).valuation (j x) < (V.germ D).valuation (j y) ↔
      W.valuation x < W.valuation y := by
    have h1 := (V.germ D).valuation_comap_lt_iff j (x := x) (y := y)
    rw [hjW] at h1
    exact h1.symm
  -- `j` is a homomorphism over `A₁`
  let j₁ : U →ₐ[A₁] (D : Filter I).Germ A₁ := { j with commutes' := hj }
  have hc (y : A₁) : ∃ d : A₁, (V.germ D).valuation (j a - algebraMap A₁ _ d) <
      (V.germ D).valuation (j a - algebraMap A₁ _ y) := by
    obtain ⟨d, hd⟩ := ha y
    refine ⟨d, ?_⟩
    have h1 (z : A₁) : j a - algebraMap A₁ ((D : Filter I).Germ A₁) z = j (a - z) := by
      rw [map_sub, hj]
      rfl
    rw [h1, h1, hjv]
    exact hd
  have hja : A₁⟮a⟯ ≤ A₁⟮j a⟯.comap j₁ := adjoin_simple_le_iff.2 (mem_adjoin_simple_self A₁ (j a))
  have hjE (y : U) (hy : y ∈ E) : IsAlgebraic A₁⟮j a⟯ (j y) :=
    ((hE y).1 hy).ringHom_of_comp_eq ((j.comp (algebraMap A₁⟮a⟯ U)).codRestrict A₁⟮j a⟯
      fun x => hja x.2) j (RingHom.injective _) rfl
  have himm (y : U) (hy : y ∈ E) (hy0 : y ≠ 0) :
      ∃ c : A₁, W.valuation (y - c) < W.valuation y := by
    obtain ⟨c, hc⟩ := exists_valuation_sub_lt_germ hV hc (hjE y hy) ((_root_.map_ne_zero j).2 hy0)
    refine ⟨c, (hjv _ _).1 ?_⟩
    rw [map_sub, hj]
    exact hc
  refine ⟨himm, ?_⟩
  let i : A₁ →+* E := Subfield.inclusion fun c hc => (hE c).2 (isAlgebraic_algebraMap
    (⟨c, IntermediateField.algebraMap_mem A₁⟮a⟯ ⟨c, hc⟩⟩ : A₁⟮a⟯))
  have h1 := hV.of_germ hAF (D := D) i (j.comp E.subtype) (fun c => hj c) ?_ fun y hy => ?_
  · rwa [← ValuationSubring.comap_comap, hjW] at h1
  · intro y hy
    obtain ⟨u, rfl⟩ := hjalg y (hy.ringHom_of_comp_eq (Subfield.inclusion (by
      rintro _ ⟨x, rfl⟩
      exact ⟨x, rfl⟩)) (RingHom.id _) (RingHom.injective _) rfl)
    have h2 : IsAlgebraic E u := hy.of_ringHom_of_comp_eq (j.comp E.subtype).rangeRestrictField j
      (by rintro ⟨_, x, rfl⟩; exact ⟨x, rfl⟩) j.injective rfl
    -- the field `E` is relatively algebraically closed
    let _ : Algebra A₁⟮a⟯ E := (Subfield.inclusion (S := A₁⟮a⟯.toSubfield) fun x hx =>
      (hE x).2 (isAlgebraic_algebraMap (⟨x, hx⟩ : A₁⟮a⟯))).toAlgebra
    have : IsScalarTower A₁⟮a⟯ E U := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : Algebra.IsAlgebraic A₁⟮a⟯ E := ⟨fun x =>
      (isAlgebraic_algebraMap_iff (algebraMap E U).injective).1 ((hE x).1 x.2)⟩
    exact ⟨⟨u, (hE u).2 (h2.restrictScalars A₁⟮a⟯)⟩, rfl⟩
  · obtain ⟨c, hc⟩ := himm y y.2 fun h => hy (Subtype.ext h)
    refine ⟨c, ?_⟩
    rw [← map_sub, RingHom.comp_apply, RingHom.comp_apply, hjv]
    exact hc

end P0086.Tame
