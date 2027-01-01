module

public import Formalized.P0117.ZeroCurve.Valuation
public import Mathlib.GroupTheory.Divisible
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Formalized.P0117.HahnClosed
import Formalized.P0117.ZeroCurve.Linearize
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.HahnSeries.PowerSeries
import PaperLib.RingTheory.HahnSeries.Closure

/-!
# P0117: the expansion of a vector field along a curve of zeros

Let `F` be a field of transcendence degree two over the algebraically closed field `k` of
characteristic zero, and let `D` be a derivation of `F` over `k`. Let `R` be a discrete valuation
ring with the field of fractions `F`. We think of `F` as the field of rational functions on a
surface and of `R` as the local ring at the generic point of a curve.

* `P0117.nonempty_zeroExpansion`: suppose that `D` maps `R` into the maximal ideal, and let `l` be
  the residue class of `D t / t`, where `t` is a generator of the maximal ideal. If `l` is not in
  `k`, then `D` has an expansion in the sense of `P0117.ZeroExpansion`.

The proof has two steps.

1. The residue field of `R` is algebraic over `k(l)` (`P0117.isTranscendenceBasis_residueField`).
   Otherwise there are two elements of `R` with algebraically independent residue classes. Since the
   transcendence degree of `F` is two, `t` is algebraic over the ring that they generate, so `t`
   divides a nonzero element of this ring. But the residue class of this element is not zero. So
   there is an embedding of the residue field in the field of series in a variable `s` that takes
   `l` to `s ^ e`, for every exponent `e < 0`.
2. By `P0117.exists_linearization`, `R` embeds in the ring of power series over the residue field
   such that `D` becomes `l X d/dX`.
-/

@[expose] public section

open IsLocalRing

namespace P0117

/-! ### The residue field of a curve on a surface -/

section ResidueField

variable {k F R : Type*} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [CommRing R]
  [IsDomain R] [IsDiscreteValuationRing R] [Algebra k R] [Algebra R F] [IsScalarTower k R F]
  [IsFractionRing R F]

/-- Let `R` be a discrete valuation ring whose field of fractions has transcendence degree two over
`k`. An element of the residue field that is not in `k` is a transcendence basis of the residue
field over `k`. -/
theorem isTranscendenceBasis_residueField (hF : Algebra.trdeg k F = 2) {l : ResidueField R}
    (hl : l ∉ Set.range (algebraMap k (ResidueField R))) :
    IsTranscendenceBasis k fun _ : Unit => l := by
  have hl' : Transcendental k l := fun h => hl <| by
    have h1 : l ∈ algebraicClosure k (ResidueField R) := mem_algebraicClosure_iff.2 h
    rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k _)] at h1
    exact h1
  have h1 : AlgebraicIndependent k fun _ : Unit => l := algebraicIndependent_unique_type_iff.2 hl'
  refine h1.isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun m => ?_⟩
  by_contra hm
  -- otherwise `l` and `m` are algebraically independent, and so are two elements of `R` over them
  let v : Option Unit → ResidueField R := fun o => o.elim m fun _ => l
  have hv : AlgebraicIndependent k v := (h1.option_iff_transcendental m).2 hm
  choose v' hv' using fun o => residue_surjective (R := R) (v o)
  let π : R →ₐ[k] ResidueField R := IsScalarTower.toAlgHom k R (ResidueField R)
  have hπ : π ∘ v' = v := funext hv'
  have h2 : AlgebraicIndependent k v' := .of_comp π (by rwa [hπ])
  let ι : R →ₐ[k] F := IsScalarTower.toAlgHom k R F
  have hι : Function.Injective ι := IsFractionRing.injective R F
  have h3 : AlgebraicIndependent k fun o => ι (v' o) := h2.map' hι
  have h4 := (h3.isTranscendenceBasis_of_lift_trdeg_le_of_finite (by rw [hF]; simp)).isAlgebraic
  -- so a generator of the maximal ideal is algebraic over them
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible R
  have h5 : IsAlgebraic (Algebra.adjoin k (Set.range v')) t := by
    rw [← isAlgebraic_adjoin_image_iff ι hι, ← Set.range_comp]
    exact h4.isAlgebraic _
  obtain ⟨⟨r, hr⟩, hr0, hdvd⟩ := h5.exists_ne_zero_dvd
    (mem_nonZeroDivisors_of_ne_zero ht.ne_zero)
  rw [Algebra.adjoin_range_eq_range_aeval] at hr
  obtain ⟨P, rfl⟩ := hr
  have hmem : MvPolynomial.aeval v' P ∈ maximalIdeal R := by
    rw [ht.maximalIdeal_eq]
    exact Ideal.mem_span_singleton.2 hdvd
  have h6 : MvPolynomial.aeval v P = 0 := by
    rw [← hπ]
    exact (MvPolynomial.comp_aeval_apply v' π P).symm.trans ((residue_eq_zero_iff _).2 hmem)
  refine hr0 (Subtype.ext ?_)
  have h7 := hv.eq_zero_of_aeval_eq_zero P h6
  exact (congrArg (MvPolynomial.aeval v') h7).trans (map_zero _)

end ResidueField

/-! ### Power series as series with more exponents -/

section PowerSeries

open HahnSeries

/-- Let `ε : κ → κ'` be a homomorphism of fields, and let `e₁ > 0`. There is a homomorphism from the
power series over `κ` to the series over `κ'` that applies `ε` to the coefficients and takes the
variable to the monomial with the exponent `e₁`. -/
theorem exists_powerSeries_hom {Γ κ κ' : Type*} [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] [Field κ] [Field κ'] (ε : κ →+* κ') {e₁ : Γ} (he₁ : 0 < e₁) :
    ∃ ψ : PowerSeries κ →+* κ'⟦Γ⟧, (∀ A (n : ℕ), (ψ A).coeff (n • e₁) = ε (PowerSeries.coeff n A)) ∧
      (∀ A γ, (∀ n : ℕ, γ ≠ n • e₁) → (ψ A).coeff γ = 0) ∧
        ∀ c, ψ (PowerSeries.C c) = C (ε c) := by
  have hmono : StrictMono fun n : ℕ => n • e₁ := nsmul_left_strictMono he₁
  let f : ℕ →+ Γ := multiplesHom Γ e₁
  let ψ : PowerSeries κ →+* κ'⟦Γ⟧ := ((embDomainRingHom f hmono.injective
    fun _ _ => hmono.le_iff_le).comp (toPowerSeries (R := κ')).symm.toRingHom).comp
      (PowerSeries.map ε)
  have h1 (A : PowerSeries κ) (n : ℕ) : (ψ A).coeff (n • e₁) = ε (PowerSeries.coeff n A) :=
    (embDomain_coeff (f := ⟨⟨f, hmono.injective⟩, hmono.le_iff_le⟩) (a := n)).trans
      (coeff_toPowerSeries_symm.trans (PowerSeries.coeff_map ε n A))
  have h2 (A : PowerSeries κ) (γ : Γ) (hγ : ∀ n : ℕ, γ ≠ n • e₁) : (ψ A).coeff γ = 0 :=
    embDomain_of_notMem_range fun ⟨n, hn⟩ => hγ n hn.symm
  refine ⟨ψ, h1, h2, fun c => ?_⟩
  ext γ
  by_cases hγ : ∃ n : ℕ, γ = n • e₁
  · obtain ⟨n, rfl⟩ := hγ
    rw [h1, PowerSeries.coeff_C]
    split_ifs with hn
    · rw [hn, zero_nsmul, C_apply, coeff_single_same]
    · rw [map_zero, C_apply, coeff_single_of_ne]
      exact fun h => hn (hmono.injective (h.trans (zero_nsmul e₁).symm))
  · push Not at hγ
    rw [h2 _ _ hγ, C_apply, coeff_single_of_ne]
    exact fun h => hγ 0 (h.trans (zero_nsmul e₁).symm)

end PowerSeries

/-! ### The expansion -/

section Expansion

open HahnSeries

variable {k F R : Type*} [Field k] [Field F] [Algebra k F] [CommRing R] [IsDomain R] [Algebra k R]
  [Algebra R F] [IsScalarTower k R F] [IsFractionRing R F] {D : Derivation k F F}

/-- If the derivation `D` of `F` maps the ring `R` into its ideal `t R`, then it has the form `t E`
on `R` for a derivation `E` of `R`. -/
theorem exists_derivation_eq_mul {t : R} (ht : t ≠ 0)
    (hD : ∀ r : R, ∃ s, D (algebraMap R F r) = algebraMap R F (t * s)) :
    ∃ E : Derivation k R R, ∀ r, D (algebraMap R F r) = algebraMap R F (t * E r) := by
  choose E hE using hD
  have hinj {r s : R} (h : algebraMap R F (t * r) = algebraMap R F (t * s)) : r = s :=
    mul_left_cancel₀ ht (IsFractionRing.injective R F h)
  have hsmul (c : k) (r : R) : algebraMap R F (c • r) = c • algebraMap R F r :=
    map_smul (IsScalarTower.toAlgHom k R F) c r
  refine ⟨Derivation.mk'
    { toFun := E
      map_add' := fun r s => hinj ?_
      map_smul' := fun c r => hinj ?_ } fun r s => hinj ?_, hE⟩
  · rw [← hE, map_add, map_add, hE, hE, mul_add, map_add]
  · rw [← hE, RingHom.id_apply, hsmul, D.map_smul, hE, mul_smul_comm, hsmul]
  · change algebraMap R F (t * E (r * s)) = algebraMap R F (t * (r * E s + s * E r))
    rw [← hE, map_mul, D.leibniz, hE, hE, smul_eq_mul, smul_eq_mul, ← map_mul, ← map_mul,
      ← map_add]
    congr 1
    ring

/-- **The expansion along a curve of zeros.** Let `F` have transcendence degree two over `k`, and
let `R` be a discrete valuation ring with the field of fractions `F`. Suppose that the derivation
`D` maps `R` into the maximal ideal. Let `t` be a generator of this ideal, and let `D t = t u`. If
the residue class of `u` is not in `k`, then `D` has an expansion. -/
theorem nonempty_zeroExpansion [IsAlgClosed k] [CharZero k] [IsDiscreteValuationRing R]
    (hF : Algebra.trdeg k F = 2)
    (hD : ∀ r : R, ∃ s ∈ maximalIdeal R, D (algebraMap R F r) = algebraMap R F s) {t u : R}
    (ht : Irreducible t) (hu : D (algebraMap R F t) = algebraMap R F (t * u))
    (hl : IsLocalRing.residue R u ∉ Set.range (algebraMap k (ResidueField R)))
    {Γ : Type*} [AddCommGroup Γ]
    [LinearOrder Γ] [IsOrderedAddMonoid Γ] [IsDivisibleBy Γ ℕ] {w : Γ →+ ℚ} {e₁ e : Γ}
    (he₁ : 0 < e₁) (hw : w e₁ = 1) (he : e < 0) : Nonempty (ZeroExpansion D w e) := by
  have htm (r : R) : r ∈ maximalIdeal R ↔ t ∣ r := by
    rw [ht.maximalIdeal_eq, Ideal.mem_span_singleton]
  obtain ⟨E, hE⟩ := exists_derivation_eq_mul (D := D) ht.ne_zero fun r => by
    obtain ⟨s, hs, h⟩ := hD r
    obtain ⟨s', rfl⟩ := (htm s).1 hs
    exact ⟨s', h⟩
  have hEt : E t = u :=
    mul_left_cancel₀ ht.ne_zero (IsFractionRing.injective R F ((hE t).symm.trans hu))
  have _ : CharZero (ResidueField R) :=
    charZero_of_injective_algebraMap (algebraMap k (ResidueField R)).injective
  obtain ⟨φ, hφ0, hφ1, hφC, hφD⟩ := exists_linearization (IsLocalRing.residue R) E t
    ((residue_eq_zero_iff t).2 ((htm t).2 dvd_rfl))
    (by rw [hEt]; exact fun h => hl (by rw [h]; exact ⟨0, map_zero _⟩))
  -- the residue field embeds in the field of series over `k`, and the class of `u` has a pole
  obtain ⟨ε, hε⟩ := exists_algHom_apply_eq_single (Γ := Γ)
    (isTranscendenceBasis_residueField hF hl) (e := fun _ => e) (fun m m' h => by
      have hsum (m : Unit →₀ ℕ) : (m.sum fun _ n => n • e) = m () • e :=
        (Finsupp.sum_fintype m (fun _ n => n • e) fun _ => zero_nsmul e).trans
          (Fintype.sum_unique _)
      have h1 : m () • e = m' () • e := (hsum m).symm.trans (h.trans (hsum m'))
      refine Finsupp.unique_ext ((nsmul_left_strictMono (neg_pos.2 he)).injective ?_)
      change m () • -e = m' () • -e
      rw [neg_nsmul, neg_nsmul, h1])
  obtain ⟨ψ, hψ1, hψ2, hψC⟩ := exists_powerSeries_hom (ε : ResidueField R →+* k⟦Γ⟧) he₁
  let x₀ : R →+* k⟦Γ⟧⟦Γ⟧ := ψ.comp φ
  have hφt : φ t ≠ 0 := fun h => by
    rw [h, map_zero] at hφ1
    exact zero_ne_one hφ1
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    by_contra hr0
    obtain ⟨n, v, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr0 ht
    rw [map_mul, map_pow] at hr
    exact mul_ne_zero (v.isUnit.map φ).ne_zero (pow_ne_zero n hφt) hr
  have hψ : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro A hA
    ext n
    refine (ε : ResidueField R →+* k⟦Γ⟧).injective ?_
    rw [← hψ1, hA, coeff_zero, map_zero, map_zero]
  have hx₀ : Function.Injective x₀ := hψ.comp hφ
  let x₁ : F →+* k⟦Γ⟧⟦Γ⟧ := IsFractionRing.lift hx₀
  have hx₁ (r : R) : x₁ (algebraMap R F r) = x₀ r := IsFractionRing.lift_algebraMap hx₀ r
  let x : F →ₐ[k] k⟦Γ⟧⟦Γ⟧ :=
    { x₁ with
      commutes' := fun c => by
        change x₁ (algebraMap k F c) = _
        rw [IsScalarTower.algebraMap_apply k R F, hx₁]
        change ψ (φ (algebraMap k R c)) = _
        rw [hφC, hψC]
        exact congrArg C (ε.commutes c) }
  have hx (r : R) : x (algebraMap R F r) = ψ (φ r) := hx₁ r
  refine ⟨⟨x, fun z => ?_, algebraMap R F t, ?_, ?_⟩⟩
  · refine apply_algHom_eq_of_isAlgebraic x D _ (S := Set.range (algebraMap R F)) ⟨fun z => ?_⟩
      ?_ z
    · obtain ⟨r, s, -, rfl⟩ := IsFractionRing.div_surjective (A := R) z
      have h (r : R) : algebraMap R F r ∈
          IntermediateField.adjoin k (Set.range (algebraMap R F)) :=
        IntermediateField.subset_adjoin _ _ ⟨r, rfl⟩
      exact isAlgebraic_algebraMap (⟨_, div_mem (h r) (h s)⟩ :
        IntermediateField.adjoin k (Set.range (algebraMap R F)))
    · rintro _ ⟨r, rfl⟩
      rw [hE, hx, hx]
      refine HahnSeries.ext (funext fun γ => ?_)
      rw [coeff_curveDeriv, zero_apply, zero_add]
      by_cases hγ : ∃ n : ℕ, γ = n • e₁
      · obtain ⟨n, rfl⟩ := hγ
        have hwn : w (n • e₁) = n := by rw [map_nsmul, hw, nsmul_eq_mul, mul_one]
        have hεu : single e 1 = (ε : ResidueField R →+* k⟦Γ⟧) (IsLocalRing.residue R (E t)) := by
          rw [hEt]
          exact (hε ()).symm
        rw [hψ1, hψ1, hwn, ← hφD, hεu, map_mul, map_mul, map_natCast, Rat.cast_natCast]
        ring
      · push Not at hγ
        rw [hψ2 _ _ hγ, hψ2 _ _ hγ, mul_zero, mul_zero]
  · exact fun h => ht.ne_zero (IsFractionRing.injective R F (h.trans (map_zero _).symm))
  · intro h
    have h1 : (x (algebraMap R F t)).coeff 0 = 0 := by
      have h2 := hψ1 (φ t) 0
      rw [zero_nsmul, hφ0, (residue_eq_zero_iff t).2 ((htm t).2 dvd_rfl), map_zero] at h2
      rw [hx, h2]
    have h3 : x (algebraMap R F t) ≠ 0 := by
      rw [hx]
      exact fun h => hφt (hψ (h.trans (map_zero ψ).symm))
    refine coeff_order_eq_zero.not.2 h3 ?_
    change (x (algebraMap R F t)).coeff (x (algebraMap R F t)).order = 0
    rw [h, h1]

end Expansion

end P0117
