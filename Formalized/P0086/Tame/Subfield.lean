module

public import Formalized.P0086.Tame.Basic
public import Formalized.P0086.Tame.GaloisLift

/-!
# P0086: subfields of tame fields

Let `(U, W)` be a henselian and defectless field such that, in residue characteristic `p > 0`, the
value group is `p`-divisible and the residue field is perfect. Let `C` be a subfield of `U` that is
relatively algebraically closed in `U`, and assume that the residue field of `U` is algebraic over
the residue field of `C`. We show that `C` has the same properties
(`P0086.Tame.of_isAlgebraic_residueField`). This is a theorem of Kuhlmann.
-/

@[expose] public section

open IsLocalRing Module Polynomial IntermediateField ValuationSubring

universe u

namespace P0086.Tame

/-- A relatively algebraically closed subfield of a henselian field is henselian. -/
theorem henselianLocalRing_of_forall_isAlgebraic {C U : Type*} [Field C] [Field U] [Algebra C U]
    (hrel : ∀ y : U, IsAlgebraic C y → ∃ c : C, algebraMap C U c = y) (A : ValuationSubring U)
    [HenselianLocalRing A] : HenselianLocalRing (A.comap (algebraMap C U)) where
  is_henselian f hf a₀ h1 h2 := by
    let j := restrictAlgebraMap (rfl : A.comap (algebraMap C U) = A.comap (algebraMap C U))
    have h1' : (f.map j).eval (j a₀) ∈ maximalIdeal A := by
      rw [eval_map_apply]
      exact map_nonunit j _ h1
    have h2' : IsUnit ((f.map j).derivative.eval (j a₀)) := by
      rw [derivative_map, eval_map_apply]
      exact h2.map j
    obtain ⟨a, ha, haa⟩ := HenselianLocalRing.is_henselian (f.map j) (hf.map j) (j a₀) h1' h2'
    have halg : IsAlgebraic C (a : U) := by
      refine ⟨f.map (A.comap (algebraMap C U)).subtype, (hf.map _).ne_zero, ?_⟩
      have h3 := congrArg A.subtype ha
      rw [eval_map, hom_eval₂, map_zero] at h3
      rw [aeval_def, eval₂_map]
      exact h3
    obtain ⟨c, hc⟩ := hrel _ halg
    have hcA : c ∈ A.comap (algebraMap C U) := by
      rw [ValuationSubring.mem_comap, hc]
      exact a.2
    have hca : j ⟨c, hcA⟩ = a := Subtype.ext hc
    have hj : Function.Injective j := fun x y hxy =>
      Subtype.ext ((algebraMap C U).injective (congrArg Subtype.val hxy))
    refine ⟨⟨c, hcA⟩, hj ?_, ?_⟩
    · rw [map_zero, ← eval_map_apply, hca]
      exact ha
    · rw [mem_maximalIdeal, _root_.mem_nonunits_iff]
      intro hu
      have h3 := hu.map j
      rw [map_sub, hca] at h3
      exact (_root_.mem_nonunits_iff.1 ((mem_maximalIdeal _).1 haa)) h3

/-- The ramification groups of finite Galois extensions of a tame field are trivial. -/
theorem _root_.ValuationSubring.IsTame.ramificationGroup_eq_bot {K L : Type u} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] {V : ValuationSubring K} (hV : V.IsTame)
    {B : ValuationSubring L} (hB : B.comap (algebraMap K L) = V) : B.ramificationGroup K = ⊥ := by
  obtain ⟨_, hd, hp⟩ := isTame_iff.1 hV
  have h1 := henselianDefect_eq_card_ramificationGroup hB hp
  have h2 : B = V.algebraicExtension L := (eq_algebraicExtension_iff _).2 hB
  subst h2
  rw [(isDefectless_iff_henselianDefect_eq_one V).1 hd L] at h1
  exact Subgroup.card_eq_one.1 h1.symm

section Sub

variable {C U Ω : Type*} [Field C] [Field U] [Field Ω] [Algebra C U] [Algebra U Ω] [Algebra C Ω]
  [IsScalarTower C U Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic U Ω] [PerfectField C] [PerfectField U]

/-- Let `C` be relatively algebraically closed in `U`, and let the residue field of `U` be algebraic
over the residue field of `C`. If all ramification groups over `U` are trivial, then all
ramification groups over `C` are trivial. -/
theorem ramificationGroup_eq_bot_of_isIntegral
    (hrel : ∀ y : U, IsAlgebraic C y → ∃ c : C, algebraMap C U c = y) {O : ValuationSubring Ω}
    [HenselianLocalRing (O.comap (algebraMap C Ω))] [HenselianLocalRing (O.comap (algebraMap U Ω))]
    (hU : ∀ L : IntermediateField U Ω, FiniteDimensional U L → IsGalois U L →
      (O.comap (algebraMap L Ω)).ramificationGroup U = ⊥)
    (hCU : (O.comap (algebraMap U Ω)).comap (algebraMap C U) = O.comap (algebraMap C Ω))
    (hres : (residueFieldMap hCU).IsIntegral) (N : IntermediateField C Ω) [FiniteDimensional C N]
    [IsGalois C N] : (O.comap (algebraMap N Ω)).ramificationGroup C = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rw [Subgroup.mem_bot]
  have hNC : (O.comap (algebraMap N Ω)).comap (algebraMap C N) = O.comap (algebraMap C Ω) := by
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
  obtain ⟨k, hk⟩ := isPGroup_ramificationGroup hNC ⟨g, hg⟩
  have hk' : g ^ ringExpChar (ResidueField (O.comap (algebraMap C Ω))) ^ k = 1 :=
    congrArg Subtype.val hk
  rcases ringExpChar_cases (ResidueField (O.comap (algebraMap C Ω))) with ⟨h1, _⟩ | ⟨hp, hchar⟩
  · rwa [h1, one_pow, pow_one] at hk'
  set p := ringExpChar (ResidueField (O.comap (algebraMap C Ω))) with hpdef
  have hpU : ringExpChar (ResidueField (O.comap (algebraMap U Ω))) = p := by
    have : ExpChar (ResidueField (O.comap (algebraMap C Ω))) p := ringExpChar.of_eq rfl
    have := expChar_of_injective_ringHom (residueFieldMap hCU).injective p
    exact ringExpChar.eq _ p
  -- a finite Galois extension `L` of `U` that contains `N`
  let b := finBasis C N
  obtain ⟨L, hLfin, hLgal, hbL⟩ := exists_isGalois_forall_mem (C := U)
    (Set.finite_range fun i => (b i : Ω)) (by
      rintro _ ⟨i, rfl⟩
      exact Algebra.IsAlgebraic.isAlgebraic _)
  have hNL (x : N) : (x : Ω) ∈ L := by
    have h1 : N.val (∑ i, b.repr x i • b i) ∈ L := by
      rw [map_sum]
      refine sum_mem fun i _ => ?_
      rw [map_smul, ← algebraMap_smul U]
      exact L.smul_mem (hbL ⟨i, rfl⟩)
    rwa [b.sum_repr] at h1
  have hLU : (O.comap (algebraMap L Ω)).comap (algebraMap U L) = O.comap (algebraMap U Ω) := by
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
  -- representatives of a basis of the residue field of `L`
  let _ : Algebra (ResidueField (O.comap (algebraMap U Ω)))
    (ResidueField (O.comap (algebraMap L Ω))) := (residueFieldMap hLU).toAlgebra
  have : FiniteDimensional (ResidueField (O.comap (algebraMap U Ω)))
    (ResidueField (O.comap (algebraMap L Ω))) := finiteDimensional_residueField_of_comap_eq hLU
  let c := finBasis (ResidueField (O.comap (algebraMap U Ω)))
    (ResidueField (O.comap (algebraMap L Ω)))
  choose β hβ using fun i => residue_surjective (c i)
  let β' (i) : O := ⟨algebraMap L Ω (β i), (β i).2⟩
  have hint (i) : (residueFieldMap (rfl : O.comap (algebraMap C Ω) = _)).IsIntegralElem
      (residue O (β' i)) := by
    have hfin : (residueFieldMap hLU).IsIntegral :=
      algebraMap_isIntegral_iff.2 (Algebra.IsIntegral.of_finite _ _)
    obtain ⟨q, hq, hq0⟩ := RingHom.IsIntegral.trans _ _ hres hfin (c i)
    refine ⟨q, hq, ?_⟩
    have h1 := congrArg (residueFieldMap (rfl : O.comap (algebraMap L Ω) = _)) hq0
    rw [map_zero, hom_eval₂, ← hβ i, residueFieldMap_residue] at h1
    have h2 : (residueFieldMap (rfl : O.comap (algebraMap L Ω) = _)).comp
        ((residueFieldMap hLU).comp (residueFieldMap hCU)) =
          residueFieldMap (rfl : O.comap (algebraMap C Ω) = _) := by
      refine RingHom.ext fun x => ?_
      obtain ⟨x, rfl⟩ := residue_surjective x
      rw [RingHom.comp_apply, RingHom.comp_apply, residueFieldMap_residue, residueFieldMap_residue,
        residueFieldMap_residue, residueFieldMap_residue]
      exact congrArg (residue O) (Subtype.ext (IsScalarTower.algebraMap_apply C U Ω x).symm)
    rw [h2] at h1
    exact h1
  obtain ⟨σ, hσN, hσT⟩ := exists_algEquiv_forall_valuation_sub_lt_one hrel hg
    (Set.finite_range β') (by
      rintro _ ⟨i, rfl⟩
      exact hint i)
  -- the restriction of `σ` to `L` lies in the inertia group
  let σ' := AlgEquiv.restrictNormalHom L σ
  have hσ' (x : L) : (σ' x : Ω) = σ x := AlgEquiv.restrictNormal_commutes σ L x
  have hinert : σ' ∈ (O.comap (algebraMap L Ω)).inertiaGroup (L ≃ₐ[U] L) := by
    rw [mem_inertiaGroup_iff_valuation_lt_one hLU]
    intro y hy
    choose a ha using fun i => residue_surjective (c.repr (residue _ ⟨y, hy⟩) i)
    -- `y` is congruent to a combination of the elements `β i` with coefficients in `U`
    let w : O.comap (algebraMap L Ω) := ⟨y, hy⟩ - ∑ i, restrictAlgebraMap hLU (a i) * β i
    have hw : O.valuation (algebraMap L Ω w) < 1 := by
      have h2 : residue (O.comap (algebraMap L Ω)) ⟨y, hy⟩ =
          residue (O.comap (algebraMap L Ω)) (∑ i, restrictAlgebraMap hLU (a i) * β i) := by
        rw [map_sum, ← c.sum_repr (residue _ ⟨y, hy⟩)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, ← ha, hβ, Algebra.smul_def, ← residueFieldMap_residue]
        rfl
      rw [residue_eq_residue_iff, ← map_one (O.comap (algebraMap L Ω)).valuation,
        ← valuation_algebraMap_lt_iff (rfl : O.comap (algebraMap L Ω) = _), map_one, map_one] at h2
      exact h2
    have hyw : algebraMap L Ω y =
        algebraMap L Ω w + ∑ i, algebraMap U Ω (a i) * algebraMap L Ω (β i) := by
      have h2 : y = w + ∑ i, algebraMap U L (a i) * (β i : L) := by
        have h3 : (⟨y, hy⟩ : O.comap (algebraMap L Ω)) =
            w + ∑ i, restrictAlgebraMap hLU (a i) * β i := (sub_add_cancel _ _).symm
        have h4 := congrArg (O.comap (algebraMap L Ω)).subtype h3
        rw [map_add, map_sum] at h4
        exact h4
      conv_lhs => rw [h2]
      rw [map_add, map_sum]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      rw [map_mul, ← IsScalarTower.algebraMap_apply]
    have h3 : algebraMap L Ω (σ' y - y) = σ (algebraMap L Ω w) - algebraMap L Ω w +
        ∑ i, algebraMap U Ω (a i) * (σ (β' i) - β' i) := by
      rw [map_sub, show algebraMap L Ω (σ' y) = σ (algebraMap L Ω y) from hσ' y, hyw, map_add,
        map_sum, add_sub_add_comm, ← Finset.sum_sub_distrib]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      rw [map_mul, AlgEquiv.commutes, mul_sub]
    rw [← map_one (O.comap (algebraMap L Ω)).valuation,
      ← valuation_algebraMap_lt_iff (rfl : O.comap (algebraMap L Ω) = _), h3, map_one, map_one]
    refine O.valuation.map_add_lt (O.valuation.map_sub_lt ?_ hw)
      (O.valuation.map_sum_lt one_ne_zero fun i _ => ?_)
    · rwa [valuation_algEquiv_apply]
    · rw [map_mul]
      exact (mul_le_of_le_one_left zero_le ((O.valuation_le_one_iff _).2 (a i).2)).trans_lt
        (hσT _ ⟨i, rfl⟩)
  -- a power of `σ` prime to `p` is trivial on `L`
  obtain ⟨a, n, hpn, hn⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (orderOf_pos σ').ne' p hp.ne_one
  have h1 : σ' ^ n = 1 := by
    have h2 : σ' ^ n ∈ (O.comap (algebraMap L Ω)).ramificationGroup U := by
      refine mem_ramificationGroup_of_pow_eq_one hLU (Subgroup.pow_mem _ hinert n) (k := a) ?_
      rw [hpU, ← pow_mul, mul_comm, ← hn, pow_orderOf_eq_one]
    rwa [hU L hLfin hLgal, Subgroup.mem_bot] at h2
  have h3 : g ^ n = 1 := by
    have h4 (m : ℕ) (x : N) : ((g ^ m) x : Ω) = (σ ^ m) x := by
      induction m generalizing x with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ, pow_succ, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ih, hσN]
    refine AlgEquiv.ext fun x => Subtype.ext ?_
    rw [h4]
    have h5 : AlgEquiv.restrictNormalHom L (σ ^ n) ⟨x, hNL x⟩ = ⟨x, hNL x⟩ := by
      rw [map_pow, h1]
      rfl
    have h6 := AlgEquiv.restrictNormal_commutes (σ ^ n) L ⟨x, hNL x⟩
    exact h6.symm.trans (congrArg Subtype.val h5)
  have h4 : orderOf g ∣ p ^ k := orderOf_dvd_of_pow_eq_one hk'
  have h5 : orderOf g ∣ n := orderOf_dvd_of_pow_eq_one h3
  have h6 : (p ^ k).Coprime n := ((Nat.Prime.coprime_iff_not_dvd hp).2 hpn).pow_left k
  exact orderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes h6 h4 h5)

end Sub

/-- A relatively algebraically closed subfield of a perfect field is perfect. -/
theorem perfectField_of_forall_isAlgebraic {C U : Type*} [Field C] [Field U] [Algebra C U]
    [PerfectField U] (hrel : ∀ y : U, IsAlgebraic C y → ∃ c : C, algebraMap C U c = y) :
    PerfectField C := by
  obtain ⟨p, hp⟩ := CharP.exists C
  rcases CharP.char_is_prime_or_zero C p with hp' | rfl
  · have : Fact p.Prime := ⟨hp'⟩
    have : ExpChar C p := .prime hp'
    have : ExpChar U p := expChar_of_injective_algebraMap (algebraMap C U).injective p
    have hsurj : Function.Surjective (frobenius C p) := by
      intro x
      obtain ⟨y, hy⟩ := surjective_frobenius U p (algebraMap C U x)
      rw [frobenius_def] at hy
      obtain ⟨c, rfl⟩ := hrel y (IsAlgebraic.of_pow hp'.pos (hy ▸ isAlgebraic_algebraMap x))
      exact ⟨c, (algebraMap C U).injective (by rw [frobenius_def, map_pow, hy])⟩
    have : PerfectRing C p := PerfectRing.ofSurjective _ p hsurj
    exact PerfectRing.toPerfectField C p
  · have := CharP.charP_to_charZero C
    exact PerfectField.ofCharZero

/-- **Subfields of tame fields.** Let `C` be a relatively algebraically closed subfield of the tame
field `U` such that the residue field of `U` is algebraic over the residue field of `C`. Then `C` is
tame. -/
theorem _root_.ValuationSubring.IsTame.of_isIntegral_residueField {C U : Type u} [Field C] [Field U]
    [Algebra C U] {V : ValuationSubring C} {W : ValuationSubring U} (hU : W.IsTame)
    (hW : W.comap (algebraMap C U) = V)
    (hrel : ∀ y : U, IsAlgebraic C y → ∃ c : C, algebraMap C U c = y)
    (hres : (residueFieldMap hW).IsIntegral) : V.IsTame := by
  obtain ⟨hh, hd, hp⟩ := isTame_iff.1 hU
  have : PerfectField U := hd.isAlgebraicallyMaximal.perfectField_field hp
  have : PerfectField C := perfectField_of_forall_isAlgebraic hrel
  let Ω := AlgebraicClosure U
  let O := W.algebraicExtension Ω
  have hOU : O.comap (algebraMap U Ω) = W := W.comap_algebraicExtension
  have hOC : O.comap (algebraMap C Ω) = V := by
    rw [IsScalarTower.algebraMap_eq C U Ω, ← ValuationSubring.comap_comap, hOU, hW]
  subst hOC
  have hV : HenselianLocalRing (O.comap (algebraMap C Ω)) :=
    hW ▸ henselianLocalRing_of_forall_isAlgebraic hrel W
  have hhU : HenselianLocalRing (O.comap (algebraMap U Ω)) := hOU ▸ hh
  have key : ∀ N : IntermediateField C Ω, FiniteDimensional C N → IsGalois C N →
      (O.comap (algebraMap N Ω)).ramificationGroup C = ⊥ := by
    intro N _ _
    refine ramificationGroup_eq_bot_of_isIntegral hrel (fun L _ _ => ?_)
      (by rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]) ?_ N
    · exact hU.ramificationGroup_eq_bot
        (by rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq, hOU])
    · have h1 : ∀ (W' : ValuationSubring U) (_ : W' = W)
          (h : W'.comap (algebraMap C U) = O.comap (algebraMap C Ω)),
          (residueFieldMap h).IsIntegral := by
        rintro _ rfl h
        exact hres
      exact h1 _ hOU _
  exact isTame_iff.2 ⟨hV, isDefectless_of_forall_ramificationGroup_eq_bot key,
    isPerfectDivisible_of_forall_ramificationGroup_eq_bot key⟩

end P0086.Tame
