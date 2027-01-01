module

public import Formalized.P0086.Tame.ElementarySubfield
import Mathlib.Algebra.Field.ULift

/-!
# P0086: isomorphic and elementarily equivalent valued fields in different universes

Tameness and the theory of the residue field do not change if a valued field is replaced by an
elementarily equivalent valued field in another universe
(`P0086.Tame.isTame_of_elementarilyEquivalent`, `P0086.Tame.completeTheory_residueField_eq`).
-/

@[expose] public section

open Cardinal FirstOrder FirstOrder.Language IsLocalRing Polynomial TauCeti ValuationSubring

universe u u'

namespace P0086.Tame

attribute [local instance] Ring.compatibleRingOfRing

section Equiv

variable {K : Type u} {K' : Type u'} [Field K] [Field K'] {V : ValuationSubring K}
  {V' : ValuationSubring K'}

/-- Isomorphisms of valued fields preserve the meaning of formulas. -/
theorem realize_ringEquiv_comp_iff (e : K ≃+* K') (h : V'.comap (e : K →+* K') = V) {α : Type*}
    (φ : valLang.Formula α) (x : α → K) : V'.Realize φ (e ∘ x) ↔ V.Realize φ x := by
  subst h
  let := V'.valStructure
  let := (V'.comap (e : K →+* K')).valStructure
  let g := V'.comapEmbedding (e : K →+* K')
  let g' : K ≃[valLang] K' :=
    { toEquiv := e.toEquiv
      map_fun' := g.map_fun'
      map_rel' := g.map_rel' }
  exact StrongHomClass.realize_formula g' φ

/-- Isomorphic valued fields are elementarily equivalent. -/
theorem elementarilyEquivalent_of_ringEquiv (e : K ≃+* K') (h : V'.comap (e : K →+* K') = V) :
    @ElementarilyEquivalent valLang K K' V.valStructure V'.valStructure := by
  subst h
  let := V'.valStructure
  let := (V'.comap (e : K →+* K')).valStructure
  let g := V'.comapEmbedding (e : K →+* K')
  let g' : K ≃[valLang] K' :=
    { toEquiv := e.toEquiv
      map_fun' := g.map_fun'
      map_rel' := g.map_rel' }
  exact g'.toElementaryEmbedding.elementarilyEquivalent

/-- Isomorphic valued fields are tame at the same time. -/
theorem isTame_of_ringEquiv (e : K ≃+* K') (h : V'.comap (e : K →+* K') = V) (hV : V.IsTame) :
    V'.IsTame := by
  subst h
  have hle (x y : K') : V'.valuation x ≤ V'.valuation y ↔
      (V'.comap (e : K →+* K')).valuation (e.symm x) ≤
        (V'.comap (e : K →+* K')).valuation (e.symm y) := by
    rw [V'.valuation_comap_le_iff (e : K →+* K')]
    simp
  have hmem (x : K') : e.symm x ∈ V'.comap (e : K →+* K') ↔ x ∈ V' := by
    rw [ValuationSubring.mem_comap]
    simp
  rw [isTame_iff_hasMinima] at hV ⊢
  refine ⟨fun f => ?_, ?_⟩
  · obtain ⟨a, ha, h⟩ := hV.1 (f.map (e.symm : K' →+* K))
    refine ⟨e a, ha, fun b hb => ?_⟩
    have h1 := h (e.symm b) ((hmem b).2 hb)
    have h2 (y : K') : (f.map (e.symm : K' →+* K)).eval (e.symm y) = e.symm (f.eval y) :=
      eval_map_apply (e.symm : K' →+* K) y
    rw [hle, ← h2, ← h2, RingEquiv.symm_apply_apply]
    exact h1
  · have h1 (x : K) : (V'.comap (e : K →+* K')).valuation x < 1 ↔ V'.valuation (e x) < 1 := by
      have h2 := V'.valuation_comap_lt_iff (e : K →+* K') (x := x) (y := 1)
      rwa [map_one, map_one, map_one] at h2
    refine isPerfectDivisible_iff.2 fun p hp hchar => ?_
    obtain ⟨h2, h3⟩ := isPerfectDivisible_iff.1 hV.2 p hp ((h1 p).2 (by rwa [map_natCast]))
    refine ⟨fun x => ?_, fun x hx => ?_⟩
    · obtain ⟨y, hy⟩ := h2 (e.symm x)
      refine ⟨e y, ?_⟩
      have h4 := (V'.valuation_comap_eq_iff (e : K →+* K')).1 hy
      simpa using h4
    · obtain ⟨y, hy, hxy⟩ := h3 (e.symm x) ((hmem x).2 hx)
      refine ⟨e y, hy, ?_⟩
      have h4 := (h1 _).1 hxy
      simpa using h4

/-- The residue fields of isomorphic valued fields have the same theory. -/
theorem completeTheory_residueField_eq_of_ringEquiv (e : K ≃+* K')
    (h : V'.comap (e : K →+* K') = V) :
    Language.ring.completeTheory (ResidueField V) =
      Language.ring.completeTheory (ResidueField V') := by
  let _ : Algebra K K' := (e : K →+* K').toAlgebra
  have h' : V'.comap (algebraMap K K') = V := h
  have hbij : Function.Bijective (residueFieldMap h') := by
    refine ⟨RingHom.injective _, fun ρ => ?_⟩
    obtain ⟨y, rfl⟩ := residue_surjective ρ
    have hy : e.symm (y : K') ∈ V := by
      rw [← h, ValuationSubring.mem_comap]
      simp
    refine ⟨residue V ⟨e.symm y, hy⟩, ?_⟩
    rw [residueFieldMap_residue]
    exact congrArg _ (Subtype.ext (e.apply_symm_apply (y : K')))
  let g := FirstOrder.Ring.languageEquivEquivRingEquiv.symm (RingEquiv.ofBijective _ hbij)
  exact g.toElementaryEmbedding.elementarilyEquivalent

end Equiv

section ElementarilyEquivalent

variable {K : Type u} {U : Type} [Field K] [Field U] {V : ValuationSubring K}
  {W : ValuationSubring U}

omit [Field K] in
/-- Every field is isomorphic to a field in a given higher universe. -/
theorem exists_field_ringEquiv (U : Type) [Field U] :
    ∃ (U₁ : Type u) (_ : Field U₁), Nonempty (U₁ ≃+* U) :=
  ⟨ULift.{u} U, inferInstance, ⟨ULift.ringEquiv⟩⟩

/-- Tameness passes to elementarily equivalent valued fields in other universes. -/
theorem isTame_of_elementarilyEquivalent (hV : V.IsTame)
    (h : @ElementarilyEquivalent valLang K U V.valStructure W.valStructure) : W.IsTame := by
  obtain ⟨U₁, _, ⟨e⟩⟩ := exists_field_ringEquiv.{u} U
  let W₁ := W.comap (e : U₁ →+* U)
  let := V.valStructure
  let := W.valStructure
  let := W₁.valStructure
  have h1 : U₁ ≅[valLang] U := elementarilyEquivalent_of_ringEquiv e rfl
  exact isTame_of_ringEquiv e rfl (hV.of_elementarilyEquivalent (W := W₁) (h.trans h1.symm))

/-- The residue fields of elementarily equivalent valued fields have the same theory. -/
theorem completeTheory_residueField_eq
    (h : @ElementarilyEquivalent valLang K U V.valStructure W.valStructure) :
    Language.ring.completeTheory (ResidueField V) =
      Language.ring.completeTheory (ResidueField W) := by
  obtain ⟨U₁, _, ⟨e⟩⟩ := exists_field_ringEquiv.{u} U
  let W₁ := W.comap (e : U₁ →+* U)
  let := V.valStructure
  let := W.valStructure
  let := W₁.valStructure
  have h1 : U₁ ≅[valLang] U := elementarilyEquivalent_of_ringEquiv e rfl
  have h2 := elementarilyEquivalent_residueField (V := V) (W := W₁) (h.trans h1.symm)
  exact h2.trans (completeTheory_residueField_eq_of_ringEquiv e rfl)

end ElementarilyEquivalent

end P0086.Tame
