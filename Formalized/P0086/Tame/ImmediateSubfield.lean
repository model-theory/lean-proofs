module

public import Formalized.P0086.Tame.AlgebraicElement
public import Formalized.P0086.Tame.ArtinSchreierClosed
public import Formalized.P0086.Tame.Subfield
import Mathlib.FieldTheory.Finite.Basic

/-!
# P0086: immediate extensions in a tame field

Let `C₀ ⊆ C ⊆ U` be valued fields such that `C₀` and `U` are tame, the extension `C` of `C₀` is
immediate, and `C` is relatively algebraically closed in `U`. We show that `C` is tame, under a
condition on the residue fields (`ValuationSubring.IsTame.of_forall_exists_sub_lt`): for every
finite extension `E` of `C₀`, every element of the residue field of `U E` is a sum of an element of
the residue field of `E` and of an element of the form `z ^ p - z`.
-/

@[expose] public section

open IsLocalRing Module IntermediateField ValuationSubring

universe u

namespace P0086.Tame

/-- The ramification group of a subextension, in terms of the valuation of the algebraic closure. -/
theorem mem_ramificationGroup_comap_iff {C Ω : Type*} [Field C] [Field Ω] [Algebra C Ω]
    {O : ValuationSubring Ω} [HenselianLocalRing (O.comap (algebraMap C Ω))]
    {N : IntermediateField C Ω} [Algebra.IsAlgebraic C N] {g : N ≃ₐ[C] N} :
    g ∈ (O.comap (algebraMap N Ω)).ramificationGroup C ↔
      ∀ x : N, x ≠ 0 → O.valuation ((g x : Ω) - x) < O.valuation (x : Ω) := by
  rw [mem_ramificationGroup_iff_of_henselian (A := O.comap (algebraMap C Ω))
    (by rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq])]
  refine forall_congr' fun x => forall_congr' fun _ => ?_
  rw [← valuation_algebraMap_lt_iff (rfl : O.comap (algebraMap N Ω) = _), map_sub]
  rfl

/-- An algebraic extension of a tame field has trivial ramification groups. -/
theorem ramificationGroup_eq_bot_of_isTame {U Ω : Type u} [Field U] [Field Ω] [Algebra U Ω]
    [IsAlgClosed Ω] [Algebra.IsAlgebraic U Ω] {O : ValuationSubring Ω}
    (hU : (O.comap (algebraMap U Ω)).IsTame) (H : IntermediateField U Ω)
    (L : IntermediateField H Ω) [FiniteDimensional H L] [IsGalois H L] :
    (O.comap (algebraMap L Ω)).ramificationGroup H = ⊥ := by
  obtain ⟨hh, hd, hp⟩ := isTame_iff.1 hU
  have : PerfectField U := hd.isAlgebraicallyMaximal.perfectField_field hp
  have : PerfectField H := Algebra.IsAlgebraic.perfectField (K := U)
  have hhH : HenselianLocalRing (O.comap (algebraMap H Ω)) :=
    henselianLocalRing_of_comap_eq (O.comap (algebraMap U Ω))
      (by rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq])
  rw [eq_bot_iff]
  intro g hg
  rw [Subgroup.mem_bot]
  refine AlgEquiv.ext fun θ => Subtype.ext ?_
  -- a finite Galois extension of `U` that contains `θ`
  obtain ⟨N, _, _, hθ⟩ := exists_isGalois_forall_mem (C := U) (Set.finite_singleton (θ : Ω))
    fun x _ => Algebra.IsAlgebraic.isAlgebraic x
  let b := finBasis U N
  obtain ⟨σ, hσg, hσ⟩ := exists_algEquiv_forall_valuation_sub_lt (C := H) (U := H)
    (fun y _ => ⟨y, rfl⟩) hg (Set.finite_range fun i => (b i : Ω))
    fun x _ => Algebra.IsAlgebraic.isAlgebraic x
  have hNb (x : N) : (x : Ω) ∈ adjoin H (Set.range fun i => (b i : Ω)) := by
    have h1 : N.val (∑ i, b.repr x i • b i) ∈ adjoin H (Set.range fun i => (b i : Ω)) := by
      rw [map_sum]
      refine sum_mem fun i _ => ?_
      rw [map_smul, ← algebraMap_smul H]
      exact (adjoin H _).smul_mem (subset_adjoin H _ (Set.mem_range_self i))
    rwa [b.sum_repr] at h1
  let σ' := AlgEquiv.restrictNormalHom N (σ.restrictScalars U)
  have hσ' (x : N) : (σ' x : Ω) = σ x := AlgEquiv.restrictNormal_commutes (σ.restrictScalars U) N x
  have hNU : (O.comap (algebraMap N Ω)).comap (algebraMap U N) = O.comap (algebraMap U Ω) := by
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
  have h1 : σ' ∈ (O.comap (algebraMap N Ω)).ramificationGroup U := by
    rw [mem_ramificationGroup_comap_iff]
    intro x hx
    rw [hσ']
    exact hσ x (hNb x) fun h => hx (Subtype.ext h)
  rw [hU.ramificationGroup_eq_bot hNU, Subgroup.mem_bot] at h1
  have h2 := hσ' ⟨θ, hθ rfl⟩
  rw [h1] at h2
  rw [← hσg]
  exact h2.symm

/-- Divisibility of the value group and perfectness of the residue field pass to immediate
extensions. -/
theorem _root_.ValuationSubring.IsPerfectDivisible.of_forall_exists {K L : Type*} [Field K]
    [Field L] [Algebra K L] {V : ValuationSubring K} {W : ValuationSubring L}
    (hW : W.comap (algebraMap K L) = V) (h : V.IsPerfectDivisible)
    (himm : ∀ y : L, y ≠ 0 → ∃ x : K, W.valuation (y - algebraMap K L x) < W.valuation y) :
    W.IsPerfectDivisible := by
  intro p hp hchar
  have : Fact p.Prime := ⟨hp⟩
  have hchar' : CharP (ResidueField V) p :=
    ((residueFieldMap hW).charP_iff (RingHom.injective _) p).2 hchar
  obtain ⟨hdiv, hperf⟩ := h p hp hchar'
  constructor
  · intro γ
    obtain ⟨y, rfl⟩ := W.valuation_surjective γ
    rcases eq_or_ne y 0 with rfl | hy
    · exact ⟨0, by rw [map_zero, zero_pow hp.ne_zero]⟩
    obtain ⟨x, hx⟩ := himm y hy
    obtain ⟨δ, hδ⟩ := hdiv (V.valuation x)
    obtain ⟨d, rfl⟩ := V.valuation_surjective δ
    refine ⟨W.valuation (algebraMap K L d), ?_⟩
    rw [← map_pow, ← map_pow]
    rw [← map_pow] at hδ
    rw [(valuation_algebraMap_eq_iff hW).2 hδ]
    exact Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap])
  · have : ExpChar (ResidueField V) p := .prime hp
    have : ExpChar (ResidueField W) p := .prime hp
    have hsurj : Function.Surjective (frobenius (ResidueField W) p) := by
      intro z
      obtain ⟨y, rfl⟩ := residue_surjective z
      rcases eq_or_ne (y : L) 0 with hy | hy
      · exact ⟨0, by rw [map_zero, show y = 0 from Subtype.ext hy, map_zero]⟩
      obtain ⟨x, hx⟩ := himm y hy
      have hx1 := hx.trans_le ((W.valuation_le_one_iff _).2 y.2)
      have hxV : x ∈ V := by
        rw [← hW, ValuationSubring.mem_comap]
        have h1 := W.toSubring.sub_mem y.2 ((W.valuation_le_one_iff _).1 hx1.le)
        rwa [sub_sub_cancel] at h1
      obtain ⟨d, hd⟩ := surjective_frobenius (ResidueField V) p (residue V ⟨x, hxV⟩)
      refine ⟨residueFieldMap hW d, ?_⟩
      rw [frobenius_def] at hd ⊢
      rw [← map_pow, hd, residueFieldMap_residue, eq_comm, residue_eq_residue_iff]
      exact hx1
    have : PerfectRing (ResidueField W) p := PerfectRing.ofSurjective _ p hsurj
    exact PerfectRing.toPerfectField (ResidueField W) p

section Immediate

variable {C₀ C U Ω : Type u} [Field C₀] [Field C] [Field U] [Field Ω] [Algebra C₀ C] [Algebra C₀ U]
  [Algebra C U] [Algebra C₀ Ω] [Algebra C Ω] [Algebra U Ω] [IsScalarTower C₀ C Ω]
  [IsScalarTower C₀ U Ω] [IsScalarTower C U Ω] [IsAlgClosed Ω]

/-- Let `C` be an immediate extension of `C₀`. Then every element that is algebraic over `C` can be
approximated by an element that is algebraic over `C₀`. -/
theorem exists_isAlgebraic_valuation_sub_lt {O : ValuationSubring Ω}
    (himm : ∀ x : C, x ≠ 0 → ∃ c : C₀, O.valuation (algebraMap C Ω x - algebraMap C₀ Ω c) <
      O.valuation (algebraMap C Ω x)) {y : Ω} (hy : IsAlgebraic C y) (hy0 : y ≠ 0) :
    ∃ z : Ω, IsAlgebraic C₀ z ∧ O.valuation (y - z) < O.valuation y := by
  obtain ⟨n, hn, a, ha0, ha⟩ := O.valuation.exists_pow_eq_of_isAlgebraic hy hy0
  obtain ⟨c, hc⟩ := himm a ha0
  -- an element that is algebraic over `C₀` and has the same value
  obtain ⟨z₀, hz₀⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap C₀ Ω c) (Nat.pos_of_ne_zero hn)
  have hz₀alg : IsAlgebraic C₀ z₀ :=
    IsAlgebraic.of_pow (Nat.pos_of_ne_zero hn) (hz₀ ▸ isAlgebraic_algebraMap c)
  have hvz₀ : O.valuation z₀ = O.valuation y := by
    refine (pow_left_inj₀ zero_le zero_le hn).1 ?_
    rw [← map_pow, hz₀, ha]
    exact Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap])
  have hy0' : O.valuation y ≠ 0 := O.valuation.ne_zero_iff.2 hy0
  have hz₀0 : z₀ ≠ 0 := O.valuation.ne_zero_iff.1 (hvz₀ ▸ hy0')
  -- an approximation of the residue of `y / z₀`
  have hA₀ : IsAlgClosed (algebraicClosure C₀ Ω) :=
    IsAlgClosure.isAlgClosed (K := algebraicClosure C₀ Ω) C₀
  have hv1 : O.valuation (y / z₀) = 1 := by rw [map_div₀, hvz₀, div_self hy0']
  have hres : ∀ x : C, algebraMap C Ω x ∈ O → ∃ c : algebraicClosure C₀ Ω,
      O.valuation (algebraMap C Ω x - algebraMap (algebraicClosure C₀ Ω) Ω c) < 1 := by
    intro x hx
    rcases eq_or_ne x 0 with rfl | hx0
    · exact ⟨0, by simp⟩
    obtain ⟨d, hd⟩ := himm x hx0
    refine ⟨algebraMap C₀ _ d, ?_⟩
    rw [← IsScalarTower.algebraMap_apply]
    exact hd.trans_le ((O.valuation_le_one_iff _).2 hx)
  obtain ⟨u, hu⟩ := exists_valuation_sub_lt_one_of_isAlgebraic _ O hres
    (div_eq_mul_inv y z₀ ▸ hy.mul (hz₀alg.tower_top C).inv) ((O.valuation_le_one_iff _).1 hv1.le)
  refine ⟨z₀ * algebraMap _ Ω u, hz₀alg.mul (mem_algebraicClosure_iff.1 u.2), ?_⟩
  rw [show y - z₀ * algebraMap _ Ω u = z₀ * (y / z₀ - algebraMap _ Ω u) by field_simp, map_mul,
    hvz₀]
  exact mul_lt_of_lt_one_right (pos_iff_ne_zero.2 hy0') hu

/-- The residue fields of the finite extensions of `U` that come from finite extensions of `C₀` are
generated by the residue fields of these extensions and the elements `z ^ p - z`. -/
def IsResidueArtinSchreier (C₀ U : Type*) {Ω : Type*} [Field C₀] [Field U] [Field Ω] [Algebra C₀ Ω]
    [Algebra U Ω] (O : ValuationSubring Ω) (p : ℕ) : Prop :=
  ∀ E : IntermediateField C₀ Ω, FiniteDimensional C₀ E → ∀ x ∈ adjoin U (E : Set Ω), x ∈ O →
    ∃ c ∈ E, ∃ z ∈ adjoin U (E : Set Ω), z ∈ O ∧ O.valuation (x - c - (z ^ p - z)) < 1

/-- An element whose image under `z ↦ z ^ p - z` is integral is integral. -/
theorem mem_of_pow_sub_mem {Ω : Type*} [Field Ω] {O : ValuationSubring Ω} {p : ℕ} (hp : 1 < p)
    {z : Ω} (hz : z ^ p - z ∈ O) : z ∈ O := by
  by_contra h
  have h1 : 1 < O.valuation z := not_le.1 fun h' => h ((O.valuation_le_one_iff _).1 h')
  have h2 : O.valuation z < O.valuation (z ^ p) := by
    rw [map_pow]
    exact lt_self_pow₀ h1 hp
  have h3 := (O.valuation_le_one_iff _).2 hz
  rw [Valuation.map_sub_eq_of_lt_left _ h2] at h3
  exact absurd (h1.trans h2) (not_lt.2 h3)

omit [Algebra C₀ U] [IsScalarTower C₀ U Ω] in
/-- The residue field of the compositum of `U` and the algebraic closure of `C₀` is Artin–Schreier
closed. -/
theorem IsResidueArtinSchreier.exists_pow_sub_eq {O : ValuationSubring Ω} {p : ℕ} [Fact p.Prime]
    [CharP (ResidueField O) p] (h : IsResidueArtinSchreier C₀ U O p)
    (x : ResidueField (O.comap (algebraMap (adjoin U (algebraicClosure C₀ Ω : Set Ω)) Ω))) :
    ∃ z, z ^ p - z = x := by
  have hp : p.Prime := Fact.out
  obtain ⟨⟨x, hxO⟩, rfl⟩ := residue_surjective x
  obtain ⟨T, hT, hxT⟩ := exists_finset_of_mem_adjoin x.2
  let E := adjoin C₀ (T : Set Ω)
  have hTalg : ∀ y ∈ (T : Set Ω), IsAlgebraic C₀ y := fun y hy => mem_algebraicClosure_iff.1 (hT hy)
  have : FiniteDimensional C₀ E := finiteDimensional_adjoin fun y hy => (hTalg y hy).isIntegral
  have hEA : E ≤ algebraicClosure C₀ Ω := adjoin_le_iff.2 hT
  obtain ⟨c, hcE, z, hz, hzO, hxc⟩ := h E inferInstance x
    (adjoin.mono U _ _ (subset_adjoin C₀ _) hxT) hxO
  -- an Artin–Schreier root of `c`
  have hdeg (F : Type u) [Field F] :
      (Polynomial.X ^ p - Polynomial.X : Polynomial F).natDegree = p :=
    Polynomial.natDegree_X_pow_sub_X hp.one_lt
  obtain ⟨w, hw⟩ : ∃ w : Ω, w ^ p - w = c := by
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_root
      ((Polynomial.X ^ p - Polynomial.X : Polynomial Ω) - Polynomial.C c) (by
        refine Polynomial.degree_ne_of_natDegree_ne ?_
        rw [Polynomial.natDegree_sub_C, hdeg]
        exact hp.ne_zero)
    refine ⟨w, sub_eq_zero.1 ?_⟩
    simpa using hw
  have hwalg : IsAlgebraic C₀ w := by
    refine IsAlgebraic.of_aeval (Polynomial.X ^ p - Polynomial.X : Polynomial C₀)
      (by rw [hdeg]; exact hp.ne_zero) ?_ ?_
    · refine mem_nonZeroDivisors_of_ne_zero (Polynomial.leadingCoeff_ne_zero.2 fun h0 => ?_)
      have h1 := hdeg C₀
      rw [h0, Polynomial.natDegree_zero] at h1
      exact hp.ne_zero h1.symm
    · rw [map_sub, map_pow, Polynomial.aeval_X, hw]
      exact mem_algebraicClosure_iff.1 (hEA hcE)
  have hcO : c ∈ O := by
    have h1 := O.toSubring.sub_mem
      (O.toSubring.sub_mem hxO ((O.valuation_le_one_iff _).1 hxc.le))
      (O.toSubring.sub_mem (O.toSubring.pow_mem hzO p) hzO)
    have h2 : (algebraMap (adjoin U (algebraicClosure C₀ Ω : Set Ω)) Ω x -
        (x - c - (z ^ p - z)) - (z ^ p - z)) = c := by
      change (x : Ω) - _ - _ = c
      ring
    rwa [h2] at h1
  have hwO : w ∈ O := mem_of_pow_sub_mem hp.one_lt (hw ▸ hcO)
  have hzH : z ∈ adjoin U (algebraicClosure C₀ Ω : Set Ω) := adjoin.mono U _ _ hEA hz
  have hwH : w ∈ adjoin U (algebraicClosure C₀ Ω : Set Ω) :=
    subset_adjoin U _ (mem_algebraicClosure_iff.2 hwalg)
  -- the sum of `z` and `w` has the required property
  let R := O.comap (algebraMap (adjoin U (algebraicClosure C₀ Ω : Set Ω)) Ω)
  have : CharP (ResidueField R) p :=
    ((residueFieldMap (rfl : O.comap _ = R)).charP_iff (RingHom.injective _) p).2 inferInstance
  let Z : R := ⟨⟨z, hzH⟩, hzO⟩
  let Y : R := ⟨⟨w, hwH⟩, hwO⟩
  have key : residue R (Y ^ p - Y + (Z ^ p - Z)) = residue R ⟨x, hxO⟩ := by
    rw [eq_comm, residue_eq_residue_iff, ← map_one R.valuation,
      ← valuation_algebraMap_lt_iff (rfl : O.comap _ = R), map_one, map_one]
    have h1 : (x : Ω) - (w ^ p - w + (z ^ p - z)) = x - c - (z ^ p - z) := by
      rw [hw]
      ring
    rw [← h1] at hxc
    exact hxc
  refine ⟨residue R (Y + Z), ?_⟩
  rw [← key, map_add, add_pow_char, map_add, map_sub, map_sub, map_pow, map_pow]
  ring

omit [Algebra C₀ U] [IsScalarTower C₀ U Ω] in
/-- The algebraic closure of `C` lies in the compositum of `U` and the algebraic closure of
`C₀`. -/
theorem IsResidueArtinSchreier.mem_adjoin_of_isAlgebraic {O : ValuationSubring Ω} {p : ℕ}
    [Fact p.Prime] [CharP (ResidueField O) p] (h : IsResidueArtinSchreier C₀ U O p)
    [Algebra.IsAlgebraic U Ω] [PerfectField C] [HenselianLocalRing (O.comap (algebraMap C Ω))]
    (hU : (O.comap (algebraMap U Ω)).IsTame)
    (himm : ∀ x : C, x ≠ 0 → ∃ c : C₀, O.valuation (algebraMap C Ω x - algebraMap C₀ Ω c) <
      O.valuation (algebraMap C Ω x)) {y : Ω} (hy : IsAlgebraic C y) :
    y ∈ adjoin U (algebraicClosure C₀ Ω : Set Ω) := by
  let H := adjoin U (algebraicClosure C₀ Ω : Set Ω)
  obtain ⟨hh, hd, hPD⟩ := isTame_iff.1 hU
  have : PerfectField U := hd.isAlgebraicallyMaximal.perfectField_field hPD
  have : PerfectField H := Algebra.IsAlgebraic.perfectField (K := U)
  have hhH : HenselianLocalRing (O.comap (algebraMap H Ω)) :=
    henselianLocalRing_of_comap_eq (O.comap (algebraMap U Ω))
      (by rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq])
  -- a finite Galois extension of `C` that contains `y`
  obtain ⟨N, _, _, hyN⟩ := exists_isGalois_forall_mem (Set.finite_singleton y) fun x hx => by
    rwa [Set.mem_singleton_iff.1 hx]
  let b := finBasis C N
  obtain ⟨L, _, _, hbL⟩ := exists_isGalois_forall_mem (C := H)
    (Set.finite_range fun i => (b i : Ω)) fun x _ => Algebra.IsAlgebraic.isAlgebraic x
  have hNL (x : N) : (x : Ω) ∈ L := by
    have h1 : N.val (∑ i, b.repr x i • b i) ∈ L := by
      rw [map_sum]
      refine sum_mem fun i _ => ?_
      rw [map_smul, ← algebraMap_smul U, ← algebraMap_smul H]
      exact L.smul_mem (hbL ⟨i, rfl⟩)
    rwa [b.sum_repr] at h1
  have hCH : IsScalarTower C H Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : Algebra C L := ((algebraMap H L).comp (algebraMap C H)).toAlgebra
  have hCHL : IsScalarTower C H L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : Algebra N L := ((algebraMap N Ω).codRestrict L hNL).toAlgebra
  have hT : IsScalarTower C N L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let φ : (L ≃ₐ[H] L) →* (N ≃ₐ[C] N) :=
    (AlgEquiv.restrictNormalHom N).comp (AlgEquiv.restrictScalarsHom C)
  have hφ (g : L ≃ₐ[H] L) (x : N) : (φ g x : Ω) = g (algebraMap N L x) :=
    congrArg Subtype.val (AlgEquiv.restrictNormal_commutes (g.restrictScalars C) N x)
  have hLH : (O.comap (algebraMap L Ω)).comap (algebraMap H L) = O.comap (algebraMap H Ω) := by
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
  have hNC : (O.comap (algebraMap N Ω)).comap (algebraMap C N) = O.comap (algebraMap C Ω) := by
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
  -- the image of `φ` lies in the ramification group
  have hφR (g : L ≃ₐ[H] L) : φ g ∈ (O.comap (algebraMap N Ω)).ramificationGroup C := by
    rw [mem_ramificationGroup_comap_iff]
    intro x hx
    obtain ⟨z, hz, hxz⟩ := exists_isAlgebraic_valuation_sub_lt himm (y := (x : Ω))
      (Algebra.IsAlgebraic.isAlgebraic x).algebraMap fun h => hx (Subtype.ext h)
    let z' : H := ⟨z, subset_adjoin U _ (mem_algebraicClosure_iff.2 hz)⟩
    let w : L := algebraMap N L x - algebraMap H L z'
    have hw : O.valuation (w : Ω) < O.valuation (x : Ω) := hxz
    have hgw : O.valuation (g w : Ω) = O.valuation (w : Ω) :=
      (valuation_algebraMap_eq_iff (rfl : O.comap (algebraMap L Ω) = _)).2
        (valuation_algEquiv hLH g w)
    have h1 : (φ g x : Ω) - x = g w - w := by
      rw [hφ, map_sub, AlgEquiv.commutes]
      change _ = ((g (algebraMap N L x) : Ω) - z) - ((x : Ω) - z)
      ring
    rw [h1]
    exact O.valuation.map_sub_lt (hgw ▸ hw) hw
  have hchar (F : Type u) [Field F] [Algebra F Ω] :
      CharP (ResidueField (O.comap (algebraMap F Ω))) p :=
    ((residueFieldMap (rfl : O.comap (algebraMap F Ω) = _)).charP_iff
      (RingHom.injective _) p).2 inferInstance
  have hφp (g : L ≃ₐ[H] L) : ∃ k : ℕ, φ g ^ p ^ k = 1 := by
    obtain ⟨k, hk⟩ := isPGroup_ramificationGroup hNC ⟨φ g, hφR g⟩
    have : ExpChar (ResidueField (O.comap (algebraMap C Ω))) p := .prime Fact.out
    rw [ringExpChar.eq _ p] at hk
    exact ⟨k, congrArg Subtype.val hk⟩
  have h1 := map_eq_one_of_ramificationGroup_eq_bot hLH h.exists_pow_sub_eq
    (ramificationGroup_eq_bot_of_isTame hU H L) φ hφp
  -- so `y` is fixed by the Galois group of `L`
  have h2 : algebraMap N L ⟨y, hyN rfl⟩ ∈ (⊥ : IntermediateField H L) := by
    rw [IsGalois.mem_bot_iff_fixed]
    intro g
    refine Subtype.ext ?_
    rw [← hφ, h1]
    rfl
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 h2
  have h3 : (a : Ω) = y := congrArg Subtype.val ha
  exact h3 ▸ a.2

/-- The ramification groups over `C` are trivial. -/
theorem IsResidueArtinSchreier.ramificationGroup_eq_bot {O : ValuationSubring Ω} {p : ℕ}
    [Fact p.Prime] [CharP (ResidueField O) p] (h : IsResidueArtinSchreier C₀ U O p)
    [Algebra.IsAlgebraic U Ω] [PerfectField C] [HenselianLocalRing (O.comap (algebraMap C Ω))]
    (hU : (O.comap (algebraMap U Ω)).IsTame) (hC₀ : (O.comap (algebraMap C₀ Ω)).IsTame)
    (himm : ∀ x : C, x ≠ 0 → ∃ c : C₀, O.valuation (algebraMap C Ω x - algebraMap C₀ Ω c) <
      O.valuation (algebraMap C Ω x))
    (hrel : ∀ y : U, IsAlgebraic C y → ∃ c : C, algebraMap C U c = y) (N : IntermediateField C Ω)
    [FiniteDimensional C N] [IsGalois C N] :
    (O.comap (algebraMap N Ω)).ramificationGroup C = ⊥ := by
  obtain ⟨hh₀, hd₀, hp₀⟩ := isTame_iff.1 hC₀
  have : PerfectField C₀ := hd₀.isAlgebraicallyMaximal.perfectField_field hp₀
  obtain ⟨hh, hd, hPD⟩ := isTame_iff.1 hU
  have : PerfectField U := hd.isAlgebraicallyMaximal.perfectField_field hPD
  rw [eq_bot_iff]
  intro g hg
  rw [Subgroup.mem_bot]
  let b := finBasis C N
  -- finitely many algebraic elements over `C₀` that generate `N` over `U`
  choose T hTA hbT using fun i => exists_finset_of_mem_adjoin
    (h.mem_adjoin_of_isAlgebraic hU himm (Algebra.IsAlgebraic.isAlgebraic (b i)).algebraMap)
  obtain ⟨E, _, _, hTE⟩ := exists_isGalois_forall_mem (C := C₀) (T := ⋃ i, (T i : Set Ω))
    (Set.finite_iUnion fun i => (T i).finite_toSet) (by
      intro x hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
      exact mem_algebraicClosure_iff.1 (hTA i hi))
  let e := finBasis C₀ E
  obtain ⟨σ, hσg, hσ⟩ := exists_algEquiv_forall_valuation_sub_lt hrel hg
    (Set.finite_range fun i => (e i : Ω)) (by
      rintro _ ⟨i, rfl⟩
      exact ((Algebra.IsAlgebraic.isAlgebraic (R := C₀) (e i)).algebraMap (A := Ω)).tower_top C)
  have hEe (x : E) : (x : Ω) ∈ adjoin C (Set.range fun i => (e i : Ω)) := by
    have h1 : E.val (∑ i, e.repr x i • e i) ∈ adjoin C (Set.range fun i => (e i : Ω)) := by
      rw [map_sum]
      refine sum_mem fun i _ => ?_
      rw [map_smul, ← algebraMap_smul C]
      exact (adjoin C _).smul_mem (subset_adjoin C _ (Set.mem_range_self i))
    rwa [e.sum_repr] at h1
  -- the restriction of `σ` to `E` lies in the ramification group
  let σ' := AlgEquiv.restrictNormalHom E (σ.restrictScalars C₀)
  have hσ' (x : E) : (σ' x : Ω) = σ x :=
    AlgEquiv.restrictNormal_commutes (σ.restrictScalars C₀) E x
  have h1 : σ' ∈ (O.comap (algebraMap E Ω)).ramificationGroup C₀ := by
    rw [mem_ramificationGroup_comap_iff]
    intro x hx
    rw [hσ']
    exact hσ x (hEe x) fun h => hx (Subtype.ext h)
  rw [hC₀.ramificationGroup_eq_bot
    (by rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]), Subgroup.mem_bot] at h1
  have h2 (x : E) : σ x = x := by rw [← hσ', h1]; rfl
  have h3 (i) : σ (b i) = b i := by
    let F : IntermediateField U Ω := fixedField (Subgroup.zpowers σ)
    have h4 : (T i : Set Ω) ⊆ F := by
      intro x hx
      have h5 : Subgroup.zpowers σ ≤ MulAction.stabilizer _ x :=
        Subgroup.zpowers_le.2 (h2 ⟨x, hTE (Set.mem_iUnion.2 ⟨i, hx⟩)⟩)
      exact (mem_fixedField_iff _ _).2 fun τ hτ => h5 hτ
    exact (mem_fixedField_iff _ _).1 (adjoin_le_iff.2 h4 (hbT i)) σ (Subgroup.mem_zpowers σ)
  have h4 : g.toLinearMap = LinearMap.id :=
    b.ext fun i => Subtype.ext ((hσg (b i)).symm.trans (h3 i))
  exact AlgEquiv.ext fun x => LinearMap.congr_fun h4 x

/-- **Immediate extensions in tame fields.** Let `C` be an immediate extension of the tame field
`C₀` that is a relatively algebraically closed subfield of the tame field `U`. If the residue fields
satisfy the condition `IsResidueArtinSchreier`, then `C` is tame. -/
theorem _root_.ValuationSubring.IsTame.of_isResidueArtinSchreier {O : ValuationSubring Ω}
    [Algebra.IsAlgebraic U Ω] (hU : (O.comap (algebraMap U Ω)).IsTame)
    (hC₀ : (O.comap (algebraMap C₀ Ω)).IsTame)
    (h : ∀ p : ℕ, p.Prime → CharP (ResidueField O) p → IsResidueArtinSchreier C₀ U O p)
    (himm : ∀ x : C, x ≠ 0 → ∃ c : C₀, O.valuation (algebraMap C Ω x - algebraMap C₀ Ω c) <
      O.valuation (algebraMap C Ω x))
    (hrel : ∀ y : U, IsAlgebraic C y → ∃ c : C, algebraMap C U c = y) :
    (O.comap (algebraMap C Ω)).IsTame := by
  obtain ⟨-, -, hp₀⟩ := isTame_iff.1 hC₀
  obtain ⟨hh, hd, hPD⟩ := isTame_iff.1 hU
  have : PerfectField U := hd.isAlgebraicallyMaximal.perfectField_field hPD
  have : PerfectField C := perfectField_of_forall_isAlgebraic hrel
  have hCU : (O.comap (algebraMap U Ω)).comap (algebraMap C U) = O.comap (algebraMap C Ω) := by
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
  have hC : HenselianLocalRing (O.comap (algebraMap C Ω)) :=
    hCU ▸ henselianLocalRing_of_forall_isAlgebraic hrel _
  refine isTame_iff.2 ⟨hC, ?_, ?_⟩
  · obtain ⟨p, hp⟩ := CharP.exists (ResidueField O)
    rcases CharP.char_is_prime_or_zero (ResidueField O) p with hp' | rfl
    · have : Fact p.Prime := ⟨hp'⟩
      exact isDefectless_of_forall_ramificationGroup_eq_bot fun N _ _ =>
        (h p hp' hp).ramificationGroup_eq_bot hU hC₀ himm hrel N
    · have : CharP (ResidueField (O.comap (algebraMap C Ω))) 0 :=
        ((residueFieldMap (rfl : O.comap (algebraMap C Ω) = _)).charP_iff
          (RingHom.injective _) 0).2 hp
      have := CharP.charP_to_charZero (ResidueField (O.comap (algebraMap C Ω)))
      rw [isDefectless_iff_henselianDefect_eq_one]
      intro L _ _ _
      exact henselianDefect_eq_one_of_charZero _
  · refine hp₀.of_forall_exists (L := C) ?_ fun y hy => ?_
    · rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
    · obtain ⟨c, hc⟩ := himm y hy
      refine ⟨c, ?_⟩
      rwa [← valuation_algebraMap_lt_iff (rfl : O.comap (algebraMap C Ω) = _), map_sub,
        ← IsScalarTower.algebraMap_apply]

end Immediate

end P0086.Tame
