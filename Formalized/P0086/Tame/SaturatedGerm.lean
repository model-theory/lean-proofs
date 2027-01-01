module

public import Formalized.P0086.Tame.RelativeClosure
public import Formalized.P0086.Tame.Transfer
import Formalized.Common.HahnField.Models
import Formalized.Common.Monster
import Formalized.Common.ValuedFieldNIP
import Formalized.P0086.Tame.GermSubfield

/-!
# P0086: saturated extensions of ultrapowers

Let `(U, X)` be a valued field. We embed an ultrapower of `U` into a saturated valued field `S` that
is an elementary extension, and we embed `S` over `U` into another ultrapower of `U`
(`P0086.Tame.exists_saturated_germ`). The second embedding gives solutions in `U` of finitely many
conditions that have a solution in `S`.
-/

@[expose] public section

open Cardinal Filter FirstOrder FirstOrder.Language HahnField TauCeti ValuationSubring

universe u

namespace P0086.Tame

/-- **Łoś's theorem for constants.** Formulas have the same meaning in a valued field and in an
ultrapower. -/
theorem realize_germ_const_iff {U : Type u} [Field U] (X : ValuationSubring U) {I : Type u}
    (D : Ultrafilter I) {n : ℕ} (φ : valLang.Formula (Fin n)) (x : Fin n → U) :
    (X.germ D).Realize φ (Germ.constRingHom U (D : Filter I) ∘ x) ↔ X.Realize φ x := by
  let := X.valStructure
  rw [ValuationSubring.Realize, valStructure_germ]
  refine (Ultraproduct.realize_formula_cast (M := fun _ : I => U) (u := D) (φ := φ)
    (x := fun i _ => x i)).trans ?_
  exact eventually_const

/-- **Saturated extensions of ultrapowers.** Every ultrapower of a valued field `(U, X)` has an
embedding into a `κ`-saturated valued field `S`, for a given cardinal `κ`. If `U` is tame, then `S`
is tame. Moreover, `S` has an isometric embedding over `U` into an ultrapower of `U`. -/
theorem exists_saturated_germ {U : Type u} [Field U] (X : ValuationSubring U) {I : Type u}
    (D : Ultrafilter I) (κ : Cardinal.{u}) :
    ∃ (S : Type u) (_ : Field S) (XS : ValuationSubring S) (ε : (D : Filter I).Germ U →+* S),
      XS.comap ε = X.germ D ∧ (letI := XS.valStructure; valLang.IsSaturated κ S) ∧
        (X.IsTame → XS.IsTame) ∧
          ∃ (J : Type u) (D' : Ultrafilter J) (j : S →+* (D' : Filter J).Germ U),
            (X.germ D').comap j = XS ∧ ∀ x : U, j (ε (Germ.constRingHom U (D : Filter I) x)) =
              Germ.constRingHom U (D' : Filter J) x := by
  let G := (D : Filter I).Germ U
  let := (X.germ D).valStructure
  obtain ⟨S, _, ⟨f⟩, hS⟩ := exists_isMonster (L := valLang) G κ
  have hGS : G ≅[valLang] S := f.elementarilyEquivalent
  have : S ⊨ Theory.valuedField := hGS.theory_model_iff.1 inferInstance
  obtain ⟨_, XS, rfl⟩ := exists_valStructure_eq S
  let := XS.valStructure
  obtain ⟨ε, hε, hεX, -⟩ := exists_ringHom_of_elementaryEmbedding f
  let ε₀ : U →+* S := ε.comp (Germ.constRingHom U (D : Filter I))
  have hε₀X : XS.comap ε₀ = X := by
    have h1 : (XS.comap ε).comap (Germ.constRingHom U (D : Filter I)) = X := by
      rw [hεX, germ_comap_constRingHom]
    exact h1
  have hreal {n : ℕ} (φ : valLang.Formula (Fin n)) (x : Fin n → U) :
      XS.Realize φ (ε₀ ∘ x) ↔ X.Realize φ x := by
    rw [← realize_germ_const_iff X D φ x]
    have h1 := f.map_formula φ (Germ.constRingHom U (D : Filter I) ∘ x)
    rw [show ⇑f ∘ (Germ.constRingHom U (D : Filter I) ∘ x) = ε₀ ∘ x from
      funext fun i => (hε _).symm] at h1
    exact h1
  -- the image of `U` is an elementary subfield
  let τ : U ≃+* ε₀.fieldRange := RingEquiv.ofBijective ε₀.rangeRestrictField
    ⟨ε₀.rangeRestrictField.injective, by rintro ⟨_, z, rfl⟩; exact ⟨z, rfl⟩⟩
  have hτ : (XS.comap ε₀.fieldRange.subtype).comap (τ : U →+* ε₀.fieldRange) = X := hε₀X
  have helem : IsElementarySubfield XS ε₀.fieldRange := by
    intro n φ x
    obtain ⟨x, rfl⟩ : ∃ x' : Fin n → U, x = τ ∘ x' :=
      ⟨τ.symm ∘ x, funext fun i => (τ.apply_symm_apply _).symm⟩
    rw [realize_ringEquiv_comp_iff τ hτ]
    exact (hreal φ x).symm
  obtain ⟨J, D', j, hj, hjX, -⟩ := helem.exists_ringHom_germ
  refine ⟨S, inferInstance, XS, ε, hεX, hS.isSaturated, fun hX => ?_, J, D',
    ((τ.symm : ε₀.fieldRange →+* U).mapGerm (D' : Filter J)).comp j, ?_, fun x => ?_⟩
  · exact (hX.germ D).of_elementarilyEquivalent hGS
  · have h1 : X.comap (τ.symm : ε₀.fieldRange →+* U) = XS.comap ε₀.fieldRange.subtype := by
      ext z
      obtain ⟨y, rfl⟩ := τ.surjective z
      have h2 : y ∈ (XS.comap ε₀.fieldRange.subtype).comap (τ : U →+* ε₀.fieldRange) ↔ y ∈ X := by
        rw [hτ]
      have h3 : (τ.symm : ε₀.fieldRange →+* U) (τ y) = y := τ.symm_apply_apply y
      rw [ValuationSubring.mem_comap, h3]
      exact h2.symm
    rw [← ValuationSubring.comap_comap, germ_comap_mapGerm, h1, hjX]
  · have h1 : j (ε (Germ.constRingHom U (D : Filter I) x)) =
        Germ.constRingHom ε₀.fieldRange (D' : Filter J) (τ x) := hj (τ x)
    rw [RingHom.comp_apply, h1]
    refine (RingHom.mapGerm_coe _ _ fun _ => τ x).trans ?_
    exact congrArg (Germ.constRingHom U (D' : Filter J)) (τ.symm_apply_apply x)

end P0086.Tame
