module

public import Formalized.P0086.Tame.Bounded
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.RingTheory.Henselian
public import Mathlib.FieldTheory.Perfect
import Formalized.Common.ValuedExtension
import Formalized.P0086.Tame.AlgebraicallyClosed
import Formalized.P0086.Tame.Coarsening
import Formalized.P0086.Tame.FiniteQuotients
import Formalized.P0086.Tame.HenselApproximation
import Formalized.P0086.Tame.ResidueExtension
import Formalized.P0086.Tame.Subfield
import Mathlib.FieldTheory.Galois.Infinite

/-!
# P0086: relatively algebraically closed subfields

Let `U` be a perfect field with the algebraic closure `Ω`. We consider relatively algebraically
closed subfields `K` of `U` (`P0086.Tame.IsClosedIn`). We say that `K` is *full*
(`P0086.Tame.IsFullIn`) if the elements that are algebraic over `K` generate `Ω` over `U`, that is,
if an automorphism of `Ω` over `U` that fixes these elements is trivial.

* `P0086.Tame.IsBoundedOver.isFullIn`: if `U` is bounded over `K`, then `K` is full.
* `P0086.Tame.IsClosedIn.of_ringEquiv`: let `K` and `K'` be isomorphic subfields of `U`, and let
  `C ≤ K` and `C' ≤ K'` correspond to each other. If `K` and `C'` are relatively algebraically
  closed in `U` and `C` is full, then `K'` is relatively algebraically closed in `U`.
* `P0086.Tame.IsClosedIn.exists_valuation_sub_lt_one` and
  `P0086.Tame.IsClosedIn.exists_valuation_pow_eq`: if `U` is a henselian field with a finite residue
  field and a divisible value group, then `K` has the same residue field, and its value group is
  divisible.
-/

@[expose] public section

open IntermediateField IsLocalRing ValuationSubring

namespace P0086.Tame

/-- The subfield `K` is relatively algebraically closed in `U`. -/
def IsClosedIn {U : Type*} [Field U] (K : Subfield U) : Prop :=
  ∀ y : U, IsAlgebraic K y → y ∈ K

/-- The subfield `K` of `U` is *full*: an automorphism of the algebraic closure of `U` over `U` that
fixes all elements that are algebraic over `K` is trivial. -/
def IsFullIn {U : Type*} [Field U] (K : Subfield U) : Prop :=
  ∀ σ : AlgebraicClosure U ≃ₐ[U] AlgebraicClosure U,
    (∀ z : AlgebraicClosure U, IsAlgebraic K z → σ z = z) → σ = 1

section Field

variable {U : Type*} [Field U] {K K' C C' : Subfield U}

theorem IsClosedIn.exists_eq (hK : IsClosedIn K) (y : U) (hy : IsAlgebraic K y) :
    ∃ c : K, algebraMap K U c = y := ⟨⟨y, hK y hy⟩, rfl⟩

theorem IsClosedIn.perfectField [PerfectField U] (hK : IsClosedIn K) : PerfectField K :=
  perfectField_of_forall_isAlgebraic hK.exists_eq

/-- Larger subfields of full subfields are full. -/
theorem IsFullIn.mono (hC : IsFullIn C) (hCK : C ≤ K) : IsFullIn K := fun σ hσ =>
  hC σ fun z hz => hσ z (hz.ringHom_of_comp_eq (Subfield.inclusion hCK) (RingHom.id _)
    (RingHom.injective _) rfl)

/-- If `U` is bounded over `K`, then `K` is full. -/
theorem IsBoundedOver.isFullIn (h : IsBoundedOver K U) : IsFullIn K := by
  intro σ hσ
  refine AlgEquiv.ext fun z => ?_
  obtain ⟨T, -, hTK, hT⟩ := h.exists_finite (Ω := AlgebraicClosure U) (minpoly U z).natDegree
  have h1 : adjoin U T ≤ fixedField (Subgroup.zpowers σ) := adjoin_le_iff.2 fun t ht =>
    mem_fixedField_zpowers_iff.2 (hσ t (hTK t ht))
  exact mem_fixedField_zpowers_iff.1 (h1 (hT z le_rfl))

/-- Let `K` be relatively algebraically closed in `U`. Every embedding over `K` of the algebraic
closure of `K` is induced by an automorphism of the algebraic closure of `U` over `U`. -/
theorem IsClosedIn.exists_algEquiv [PerfectField U] (hK : IsClosedIn K) {Ω : Type*} [Field Ω]
    [Algebra U Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic U Ω] (τ : algebraicClosure K Ω →ₐ[K] Ω) :
    ∃ σ : Ω ≃ₐ[U] Ω, ∀ z : algebraicClosure K Ω, σ z = τ z := by
  have := hK.perfectField
  exact exists_algEquiv_forall_mem_eq hK.exists_eq
    (τ.codRestrict (algebraicClosure K Ω).toSubalgebra fun z =>
      mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic (R := K) z).algHom τ))

/-- An automorphism over `U` acts on the algebraic closure of a subfield. -/
theorem exists_ringHom_forall_eq (K : Subfield U) {Ω : Type*} [Field Ω] [Algebra U Ω]
    (σ : Ω ≃ₐ[U] Ω) : ∃ σ₀ : algebraicClosure K Ω →+* algebraicClosure K Ω,
      (∀ z, (σ₀ z : Ω) = σ z) ∧ ∀ c : K, σ₀ (algebraMap K _ c) = algebraMap K _ c := by
  let σ₁ : Ω →ₐ[K] Ω := { (σ : Ω →+* Ω) with commutes' := fun c => σ.commutes (c : U) }
  let σ₂ : algebraicClosure K Ω →ₐ[K] algebraicClosure K Ω :=
    (σ₁.comp (algebraicClosure K Ω).val).codRestrict (algebraicClosure K Ω).toSubalgebra
      fun z => mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic (R := K) z).algHom
        (σ₁.comp (algebraicClosure K Ω).val))
  exact ⟨σ₂, fun _ => rfl, σ₂.commutes⟩

/-- Isomorphic fields have isomorphic algebraic closures. -/
theorem exists_ringEquiv_algebraMap_eq {R S L M : Type*} [Field R] [Field S] [Field L] [Field M]
    [Algebra S L] [Algebra R M] [IsAlgClosure S L] [IsAlgClosure R M] (e₀ : S ≃+* R) :
    ∃ e : L ≃+* M, ∀ x, e (algebraMap S L x) = algebraMap R M (e₀ x) :=
  ⟨IsAlgClosure.equivOfEquiv L M e₀, IsAlgClosure.equivOfEquiv_algebraMap L M e₀⟩

/-- **Closed images.** Let `K` and `K'` be isomorphic subfields of the perfect field `U`, and let
`C ≤ K` and `C' ≤ K'` correspond to each other. If `K` and `C'` are relatively algebraically closed
in `U` and `C` is full, then `K'` is relatively algebraically closed in `U`. -/
theorem IsClosedIn.of_ringEquiv [PerfectField U] (e₀ : K ≃+* K') (hK : IsClosedIn K)
    (hCK : C ≤ K) (hCK' : C' ≤ K') (he₀ : ∀ x : K, (x : U) ∈ C ↔ (e₀ x : U) ∈ C') (hC : IsFullIn C)
    (hC' : IsClosedIn C') : IsClosedIn K' := by
  intro y hy
  let Ω := AlgebraicClosure U
  have : IsAlgClosure U Ω := ⟨inferInstance, inferInstance⟩
  have : Normal U Ω := IsAlgClosure.normal U Ω
  have : IsGalois U Ω := {}
  -- the algebraic closures of the two fields
  let Ω₀ := algebraicClosure K Ω
  let Ω₀' := algebraicClosure K' Ω
  obtain ⟨e, he⟩ : ∃ e : Ω₀ ≃+* Ω₀', ∀ x, e (algebraMap K Ω₀ x) = algebraMap K' Ω₀' (e₀ x) :=
    exists_ringEquiv_algebraMap_eq e₀
  have he' (x : K') : e.symm (algebraMap K' Ω₀' x) = algebraMap K Ω₀ (e₀.symm x) := by
    rw [RingEquiv.symm_apply_eq, he, e₀.apply_symm_apply]
  let y' : Ω₀' := ⟨algebraMap U Ω y, mem_algebraicClosure_iff.2
    (hy.ringHom_of_comp_eq (RingHom.id K') (algebraMap U Ω) (RingHom.injective _) rfl)⟩
  let z : Ω₀ := e.symm y'
  -- the element `z` is fixed by the automorphisms over `U`
  have hz (σ : Ω ≃ₐ[U] Ω) : σ z = z := by
    obtain ⟨σ₀, hσ₀, hσ₀K⟩ : ∃ σ₀ : Ω₀ →+* Ω₀, (∀ z, (σ₀ z : Ω) = σ z) ∧
      ∀ c : K, σ₀ (algebraMap K Ω₀ c) = algebraMap K Ω₀ c := exists_ringHom_forall_eq K σ
    have hinc (w : algebraicClosure C' Ω) : (w : Ω) ∈ Ω₀' := mem_algebraicClosure_iff.2
      ((mem_algebraicClosure_iff.1 w.2).ringHom_of_comp_eq (Subfield.inclusion hCK') (RingHom.id Ω)
        (RingHom.injective _) rfl)
    let ι : algebraicClosure C' Ω →+* Ω₀' :=
      (algebraMap (algebraicClosure C' Ω) Ω).codRestrict Ω₀' hinc
    let τ₁ : algebraicClosure C' Ω →ₐ[C'] Ω :=
      { (algebraMap Ω₀' Ω).comp ((e : Ω₀ →+* Ω₀').comp (σ₀.comp
          ((e.symm : Ω₀' →+* Ω₀).comp ι))) with
        commutes' := fun c => by
          have h1 : ι (algebraMap C' _ c) = algebraMap K' Ω₀' ⟨c, hCK' c.2⟩ := rfl
          change ((e (σ₀ (e.symm (ι (algebraMap C' _ c)))) : Ω₀') : Ω) = _
          rw [h1, he', hσ₀K, he, e₀.apply_symm_apply]
          rfl }
    obtain ⟨σ', hσ'⟩ := hC'.exists_algEquiv τ₁
    obtain ⟨σ₀', hσ₀', hσ₀K'⟩ : ∃ σ₀' : Ω₀' →+* Ω₀', (∀ z, (σ₀' z : Ω) = σ' z) ∧
      ∀ c : K', σ₀' (algebraMap K' Ω₀' c) = algebraMap K' Ω₀' c := exists_ringHom_forall_eq K' σ'
    let τ₂ : Ω₀ →ₐ[K] Ω :=
      { (algebraMap Ω₀ Ω).comp ((e.symm : Ω₀' →+* Ω₀).comp (σ₀'.comp
          (e : Ω₀ →+* Ω₀'))) with
        commutes' := fun c => by
          change ((e.symm (σ₀' (e (algebraMap K Ω₀ c))) : Ω₀) : Ω) = _
          rw [he, hσ₀K', he', e₀.symm_apply_apply]
          rfl }
    obtain ⟨σ'', hσ''⟩ := hK.exists_algEquiv τ₂
    have h1 : σ⁻¹ * σ'' = 1 := hC _ fun w hw => by
      have hwK : w ∈ Ω₀ := mem_algebraicClosure_iff.2 (hw.ringHom_of_comp_eq
        (Subfield.inclusion hCK) (RingHom.id _) (RingHom.injective _) rfl)
      have hwC : ((e ⟨w, hwK⟩ : Ω₀') : Ω) ∈ algebraicClosure C' Ω := by
        let f : C →+* C' := ((K'.subtype.comp (e₀ : K →+* K')).comp
          (Subfield.inclusion hCK)).codRestrict C' fun c => (he₀ _).1 c.2
        let _ : Algebra C Ω₀ := ((algebraMap K Ω₀).comp (Subfield.inclusion hCK)).toAlgebra
        have h2 : IsAlgebraic C (⟨w, hwK⟩ : Ω₀) := hw.of_ringHom_of_comp_eq (RingHom.id C)
          (algebraMap Ω₀ Ω) Function.surjective_id (RingHom.injective _) rfl
        exact mem_algebraicClosure_iff.2 (h2.ringHom_of_comp_eq f
          ((algebraMap Ω₀' Ω).comp (e : Ω₀ →+* Ω₀')) (RingHom.injective _)
            (RingHom.ext fun c => congrArg (fun x : Ω₀' => (x : Ω))
              (he (Subfield.inclusion hCK c)).symm))
      have h3 : σ'' w = σ w := by
        refine (hσ'' ⟨w, hwK⟩).trans ?_
        change ((e.symm (σ₀' (e ⟨w, hwK⟩)) : Ω₀) : Ω) = σ w
        have h4 : σ₀' (e ⟨w, hwK⟩) = e (σ₀ ⟨w, hwK⟩) := by
          refine Subtype.ext ((hσ₀' _).trans ((hσ' ⟨_, hwC⟩).trans ?_))
          change ((e (σ₀ (e.symm (e ⟨w, hwK⟩))) : Ω₀') : Ω) = _
          rw [e.symm_apply_apply]
        rw [h4, e.symm_apply_apply, hσ₀]
      change σ⁻¹ (σ'' w) = w
      rw [h3]
      exact σ.symm_apply_apply w
    have h2 : σ'' = σ := (inv_mul_eq_one.1 h1).symm
    rw [← h2, hσ'' z]
    change ((e.symm (σ₀' (e (e.symm y'))) : Ω₀) : Ω) = z
    rw [e.apply_symm_apply]
    have h3 : σ₀' y' = y' := Subtype.ext ((hσ₀' _).trans (σ'.commutes y))
    rw [h3]
  obtain ⟨u, hu⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (z : Ω)).2 hz
  have huK : u ∈ K := hK u (by
    have h1 := mem_algebraicClosure_iff.1 z.2
    rw [← hu] at h1
    exact (isAlgebraic_algebraMap_iff (algebraMap U Ω).injective).1 h1)
  have h1 : y' = algebraMap K' Ω₀' (e₀ ⟨u, huK⟩) := by
    rw [← he, ← RingEquiv.symm_apply_eq]
    exact Subtype.ext hu.symm
  have h2 : y = e₀ ⟨u, huK⟩ := (algebraMap U Ω).injective (congrArg Subtype.val h1)
  exact h2 ▸ (e₀ ⟨u, huK⟩).2

end Field

/-! ### Henselian fields with a finite residue field -/

section Valued

variable {U : Type*} [Field U] [PerfectField U] {W : ValuationSubring U} [HenselianLocalRing W]
  {K : Subfield U}

omit [PerfectField U] in
theorem IsClosedIn.henselianLocalRing (hK : IsClosedIn K) :
    HenselianLocalRing (W.comap K.subtype) :=
  henselianLocalRing_of_forall_isAlgebraic hK.exists_eq W

omit [PerfectField U] in
/-- A relatively algebraically closed subfield of a henselian field with a finite residue field has
the same residue field. -/
theorem IsClosedIn.exists_valuation_sub_lt_one [Finite (ResidueField W)] (hK : IsClosedIn K) {x : U}
    (hx : x ∈ W) : ∃ c : K, W.valuation (x - c) < 1 := by
  have : Finite (ResidueField (W.comap (algebraMap K U))) :=
    Finite.of_injective (residueFieldMap (rfl : W.comap (algebraMap K U) = _))
      (RingHom.injective _)
  let _ : Algebra (ResidueField (W.comap (algebraMap K U))) (ResidueField W) :=
    (residueFieldMap rfl).toAlgebra
  exact exists_valuation_sub_lt_one_of_isIntegralElem hK.exists_eq hx
    (Algebra.IsIntegral.isIntegral (R := ResidueField (W.comap (algebraMap K U)))
      (residue W ⟨x, hx⟩))

/-- The value group of a relatively algebraically closed subfield of a perfect henselian field with
a finite residue field and a divisible value group is divisible. -/
theorem IsClosedIn.exists_valuation_pow_eq [Finite (ResidueField W)] (p : ℕ) [hp : Fact p.Prime]
    [CharP U p] (hdiv : ∀ (x : U) (n : ℕ), n ≠ 0 → ∃ y : U, W.valuation (y ^ n) = W.valuation x)
    (hK : IsClosedIn K) (c : K) {n : ℕ} (hn : n ≠ 0) :
    ∃ c' : K, W.valuation ((c' : U) ^ n) = W.valuation (c : U) := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact ⟨0, by rw [show ((0 : K) : U) = 0 from rfl, zero_pow hn]⟩
  have hc' : (c : U) ≠ 0 := fun h => hc (Subtype.ext h)
  have hcv : W.valuation (c : U) ≠ 0 := W.valuation.ne_zero_iff.2 hc'
  obtain ⟨y, hy⟩ := hdiv c n hn
  -- an element of `K` with the residue of `y ^ n / c`
  have hw : W.valuation (y ^ n / c) = 1 := by rw [map_div₀, hy, div_self hcv]
  obtain ⟨ζ, hζ⟩ := hK.exists_valuation_sub_lt_one ((W.valuation_le_one_iff _).1 hw.le)
  have hζ1 : W.valuation (ζ : U) = 1 := by
    rw [← hw]
    exact Valuation.map_eq_of_sub_lt _ (by rw [Valuation.map_sub_swap, hw]; exact hζ)
  have hζ0 : (ζ : U) ≠ 0 := fun h => by
    rw [h, map_zero] at hζ1
    exact zero_ne_one hζ1
  have he1 : W.valuation (y ^ n / c / ζ) = 1 := by rw [map_div₀, hw, hζ1, div_one]
  have heW : y ^ n / c / ζ ∈ W := (W.valuation_le_one_iff _).1 he1.le
  have he : residue W ⟨y ^ n / c / ζ, heW⟩ = 1 := by
    rw [← map_one (residue W), residue_eq_residue_iff]
    change W.valuation (y ^ n / c / ζ - 1) < 1
    rw [show y ^ n / c / ζ - 1 = (y ^ n / c - ζ) / ζ by rw [sub_div, div_self hζ0], map_div₀, hζ1,
      div_one]
    exact hζ
  -- a root of a unit with the residue `1`
  have : CharP (ResidueField W) p := charP_residueField p W
  obtain ⟨k, m, hpm, hkm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.out.ne_one
  obtain ⟨b, hb, -⟩ := exists_pow_eq_of_residue_eq_one (V := W) (m := m)
    (fun h => hpm ((CharP.cast_eq_zero_iff (ResidueField W) p m).1 h)) he
  obtain ⟨a, ha⟩ := (bijective_iterateFrobenius U p k).surjective (b : U)
  rw [iterateFrobenius_def] at ha
  have han : a ^ n = y ^ n / c / ζ := by
    conv_lhs => rw [hkm, pow_mul, ha]
    exact congrArg Subtype.val hb
  have hz : (y / a) ^ n = (c * ζ : K) := by
    have hy0 : y ^ n ≠ 0 := by
      rw [← W.valuation.ne_zero_iff, hy]
      exact hcv
    rw [div_pow, han, Subfield.coe_mul]
    field_simp
  have hyK : y / a ∈ K := hK _ (.of_pow (Nat.pos_of_ne_zero hn) (by
    rw [hz]
    exact isAlgebraic_algebraMap (c * ζ)))
  refine ⟨⟨y / a, hyK⟩, ?_⟩
  change W.valuation ((y / a) ^ n) = _
  rw [hz, Subfield.coe_mul, map_mul, hζ1, mul_one]

end Valued

end P0086.Tame
