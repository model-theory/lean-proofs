module

public import Formalized.P0117.Hahn
import Formalized.P0117.ZeroCurve.LinearDisjoint

/-!
# P0117: fields of series with the derivation `d + l E`

Let `K` be a field of characteristic zero with a derivation `d`, and let `l` be an element of `K`.
Let `Γ` be an ordered abelian group with a homomorphism `w` to the rational numbers. We regard the
field `K⟦Γ⟧` of the series with exponents in `Γ` with the derivation `d + l E`
(`P0117.curveDeriv`). Here `d` acts on the coefficients, and `E` multiplies the coefficient at `γ`
by `w(γ)`.

* `P0117.nonneg`: the ring of the series without negative exponents, and `P0117.seriesResidue`: the
  constant coefficient as a homomorphism from this ring to `K`.
* `P0117.transcendental_of_residue`: let `M` be a subfield of `K⟦Γ⟧` whose elements have no negative
  exponents. If the residue of `g` is transcendental over the residues of `M`, and if the order of
  `z ≠ 0` is not zero, then `g` and `z` are algebraically independent over `M`.
* `P0117.logDeriv_mem`: the logarithmic derivative of a series `x ≠ 0` has no negative exponents.
  Its residue is `d(u) / u + w(γ) l`, where `γ` is the order and `u` is the leading coefficient
  of `x`.
-/

@[expose] public section

open HahnSeries

namespace P0117

variable {Γ K : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Field K]

instance charZero_hahnSeries [CharZero K] : CharZero K⟦Γ⟧ :=
  charZero_of_injective_algebraMap (algebraMap K K⟦Γ⟧).injective

theorem coeff_single_mul_ratCast_mul (e : Γ) (q : ℚ) (y : K⟦Γ⟧) (γ : Γ) :
    (single e (1 : K) * ((q : K⟦Γ⟧) * y)).coeff γ = (q : K) * y.coeff (γ - e) := by
  rw [coeff_single_mul, one_mul, ← single_zero_ratCast, coeff_single_zero_mul]

/-! ### The ring of the series without negative exponents -/

section Residue

variable (Γ K) in
/-- The ring of the series without negative exponents. -/
def nonneg : Subring K⟦Γ⟧ where
  carrier := {x | 0 ≤ x.orderTop}
  mul_mem' {x y} hx hy := by
    rw [Set.mem_ofPred_eq] at *
    exact (add_nonneg hx hy).trans orderTop_add_le_mul
  one_mem' := by rw [Set.mem_ofPred_eq, orderTop_one]
  add_mem' {x y} hx hy := by
    rw [Set.mem_ofPred_eq] at *
    exact (le_min hx hy).trans min_orderTop_le_orderTop_add
  zero_mem' := by rw [Set.mem_ofPred_eq, orderTop_zero]; exact le_top
  neg_mem' {x} hx := by rwa [Set.mem_ofPred_eq, orderTop_neg]

theorem mem_nonneg {x : K⟦Γ⟧} : x ∈ nonneg Γ K ↔ 0 ≤ x.orderTop := Iff.rfl

theorem mem_nonneg_iff {x : K⟦Γ⟧} : x ∈ nonneg Γ K ↔ ∀ γ < 0, x.coeff γ = 0 := by
  rw [mem_nonneg, le_orderTop_iff_forall]
  exact forall_congr' fun γ => imp_congr_left WithTop.coe_lt_coe

/-- The constant coefficient, as a homomorphism of rings. -/
def seriesResidue : nonneg Γ K →+* K where
  toFun x := (x : K⟦Γ⟧).coeff 0
  map_one' := by rw [OneMemClass.coe_one, coeff_one, ite_eq_left rfl]
  map_mul' x y := by
    have h := coeff_mul_sub_mem ⊥ (S := (x : K⟦Γ⟧)) (x := (y : K⟦Γ⟧)) (α₀ := 0) (β₀ := 0)
      fun α α' hα hα0 => by
        rw [add_zero] at hα
        rw [AddSubgroup.mem_bot]
        rcases lt_or_gt_of_ne hα0 with h | h
        · rw [mem_nonneg_iff.1 x.2 α h, zero_mul]
        · rw [mem_nonneg_iff.1 y.2 α' (by rw [eq_neg_of_add_eq_zero_right hα]
                                          exact neg_lt_zero.2 h), mul_zero]
    rw [add_zero, AddSubgroup.mem_bot, sub_eq_zero] at h
    rw [MulMemClass.coe_mul, h]
  map_zero' := by rw [ZeroMemClass.coe_zero, coeff_zero]
  map_add' x y := by rw [AddMemClass.coe_add, coeff_add]

theorem seriesResidue_apply (x : nonneg Γ K) : seriesResidue x = (x : K⟦Γ⟧).coeff 0 := rfl

theorem C_mem_nonneg (c : K) : (C c : K⟦Γ⟧) ∈ nonneg Γ K := mem_nonneg_iff.2 fun γ hγ => by
  rw [C_apply, coeff_single_of_ne hγ.ne]

theorem seriesResidue_C (c : K) : seriesResidue ⟨(C c : K⟦Γ⟧), C_mem_nonneg c⟩ = c :=
  coeff_single_same 0 c

theorem orderTop_eq_zero_of_seriesResidue_ne_zero {x : nonneg Γ K} (h : seriesResidue x ≠ 0) :
    (x : K⟦Γ⟧).orderTop = 0 :=
  le_antisymm (orderTop_le_of_coeff_ne_zero h) x.2

end Residue

/-! ### Algebraic elements -/

section Algebraic

/-- Let `R` be a ring of series in which all elements except zero have the order zero. A series that
is algebraic over `R` has the order zero, if it is not zero. -/
theorem orderTop_eq_zero_of_isAlgebraic {R : Type*} [CommRing R] [IsDomain R] [Algebra R K⟦Γ⟧]
    (hR : ∀ r : R, r ≠ 0 → (algebraMap R K⟦Γ⟧ r).orderTop = 0) {z : K⟦Γ⟧} (hz : IsAlgebraic R z)
    (hz0 : z ≠ 0) : z.orderTop = 0 := by
  have hR' (r : R) : 0 ≤ (algebraMap R K⟦Γ⟧ r).orderTop := by
    by_cases hr : r = 0
    · rw [hr, map_zero, orderTop_zero]; exact le_top
    · exact (hR r hr).ge
  have key {x : K⟦Γ⟧} (hx : IsAlgebraic R x) : 0 ≤ x.orderTop := by
    obtain ⟨r, hr, hr'⟩ := hx.exists_integral_multiple
    have h1 : 0 ≤ (r • x).orderTop := zero_le_orderTop_of_isIntegralElem hR' hr'
    rwa [Algebra.smul_def, orderTop_mul, hR r hr, zero_add] at h1
  have h1 : z.orderTop + z⁻¹.orderTop = 0 := by
    rw [← orderTop_mul, mul_inv_cancel₀ hz0, orderTop_one]
  have h2 := key hz.inv
  refine le_antisymm ?_ (key hz)
  calc z.orderTop ≤ z.orderTop + z⁻¹.orderTop := le_add_of_nonneg_right h2
    _ = 0 := h1

/-- Let `φ` be an embedding of a field `M` in the ring of the series without negative exponents. Let
`g` be such a series whose residue is transcendental over the residues of `M`, and let `z` be a
series of an order different from zero. Then `g` is transcendental over `M`, and `z` is
transcendental over `M[g]`. -/
theorem transcendental_of_residue {M : Type*} [Field M] [Algebra M K⟦Γ⟧] {φ : M →+* nonneg Γ K}
    (hφ : ∀ m, algebraMap M K⟦Γ⟧ m = φ m) {g z : K⟦Γ⟧} (hg : g ∈ nonneg Γ K)
    (hres : ∀ p : Polynomial M, p ≠ 0 →
      p.eval₂ (seriesResidue.comp φ) (seriesResidue ⟨g, hg⟩) ≠ 0)
    (hz0 : z ≠ 0) (hz : z.orderTop ≠ 0) :
    Transcendental M g ∧ Transcendental (Algebra.adjoin M {g}) z := by
  have key (p : Polynomial M) (hp : p ≠ 0) : (Polynomial.aeval g p).orderTop = 0 := by
    have h1 : Polynomial.aeval g p = (p.eval₂ φ ⟨g, hg⟩ : nonneg Γ K) := by
      rw [← Subring.subtype_apply, Polynomial.hom_eval₂, Polynomial.aeval_def]
      exact Polynomial.eval₂_congr (RingHom.ext hφ) rfl rfl
    rw [h1]
    refine orderTop_eq_zero_of_seriesResidue_ne_zero ?_
    rw [Polynomial.hom_eval₂]
    exact hres p hp
  refine ⟨?_, fun h => hz (orderTop_eq_zero_of_isAlgebraic ?_ h hz0)⟩
  · rintro ⟨p, hp, hp0⟩
    have h1 := key p hp
    rw [hp0, orderTop_zero] at h1
    exact WithTop.top_ne_zero h1
  · rintro ⟨r, hr⟩ hr0
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hr
    obtain ⟨p, rfl⟩ := hr
    exact key p fun hp =>
      hr0 (Subtype.ext ((congrArg (Polynomial.aeval g) hp).trans (map_zero _)))

/-! ### The derivation of a zero curve -/

section Deriv

variable {k : Type*} [Field k] [Algebra k K] [CharZero K]

/-- The derivation `d + l E` of the field of series. Here `d` acts on the coefficients, and `E`
multiplies the coefficient at `γ` by the rational number `w γ`. -/
noncomputable def curveDeriv (d : Derivation k K K) (l : K) (w : Γ →+ ℚ) :
    Derivation k K⟦Γ⟧ K⟦Γ⟧ :=
  coeffDerivation d + (C l : K⟦Γ⟧) • weight k K w

variable (d : Derivation k K K) (l : K) (w : Γ →+ ℚ)

theorem coeff_curveDeriv (x : K⟦Γ⟧) (γ : Γ) :
    (curveDeriv d l w x).coeff γ = d (x.coeff γ) + l * ((w γ : K) * x.coeff γ) := by
  change (coeffDerivation d x + C l * weight k K w x).coeff γ = _
  rw [coeff_add, coeff_coeffDerivation, C_mul_eq_smul, coeff_smul, coeff_weight, smul_eq_mul]

theorem curveDeriv_C (c : K) : curveDeriv d l w (C c : K⟦Γ⟧) = C (d c) := by
  ext γ
  rw [coeff_curveDeriv, C_apply, C_apply]
  by_cases h : γ = 0
  · rw [h, coeff_single_same, coeff_single_same, map_zero, Rat.cast_zero, zero_mul, mul_zero,
      add_zero]
  · rw [coeff_single_of_ne h, coeff_single_of_ne h, map_zero, mul_zero, mul_zero, add_zero]

theorem orderTop_le_curveDeriv (x : K⟦Γ⟧) : x.orderTop ≤ (curveDeriv d l w x).orderTop := by
  rw [le_orderTop_iff_forall]
  intro γ hγ
  rw [coeff_curveDeriv, coeff_eq_zero_of_lt_orderTop hγ, map_zero, mul_zero, mul_zero, add_zero]

/-- The derivation maps the ring of the series without negative exponents into itself, and there the
residue map commutes with the derivations. -/
theorem curveDeriv_mem {x : K⟦Γ⟧} (hx : x ∈ nonneg Γ K) : curveDeriv d l w x ∈ nonneg Γ K :=
  hx.trans (orderTop_le_curveDeriv d l w x)

theorem seriesResidue_curveDeriv (x : nonneg Γ K) :
    seriesResidue ⟨curveDeriv d l w x, curveDeriv_mem d l w x.2⟩ = d (seriesResidue x) := by
  rw [seriesResidue_apply, coeff_curveDeriv, map_zero, Rat.cast_zero, zero_mul, mul_zero, add_zero]
  rfl

/-- The logarithmic derivative `q` of a series `x ≠ 0` has no negative exponents. If `u` is the
leading coefficient of `x`, and `γ` is its order, then `q₀ u = d u + w(γ) l u`. -/
theorem logDeriv_mem {x q : K⟦Γ⟧} (hx : x ≠ 0) (hq : q * x = curveDeriv d l w x) :
    q ∈ nonneg Γ K ∧ q.coeff 0 * x.coeff x.order =
      d (x.coeff x.order) + l * ((w x.order : K) * x.coeff x.order) := by
  have h1 : q ∈ nonneg Γ K := by
    by_cases hq0 : q = 0
    · rw [hq0]; exact zero_mem _
    have h2 := orderTop_le_curveDeriv d l w x
    rw [← hq, orderTop_mul, ← order_eq_orderTop_of_ne_zero hx, ← order_eq_orderTop_of_ne_zero hq0,
      ← WithTop.coe_add, WithTop.coe_le_coe, le_add_iff_nonneg_left] at h2
    rw [mem_nonneg, ← order_eq_orderTop_of_ne_zero hq0]
    exact WithTop.coe_nonneg.2 h2
  refine ⟨h1, ?_⟩
  have h3 := coeff_mul_sub_mem ⊥ (S := q) (x := x) (α₀ := 0) (β₀ := x.order) fun α β hα hα0 => by
    rw [zero_add] at hα
    rw [AddSubgroup.mem_bot]
    rcases lt_or_gt_of_ne hα0 with h | h
    · rw [mem_nonneg_iff.1 h1 α h, zero_mul]
    · rw [coeff_eq_zero_of_lt_order (x := x) (by rw [← hα]; exact lt_add_of_pos_left β h), mul_zero]
  rw [zero_add, AddSubgroup.mem_bot, sub_eq_zero] at h3
  rw [← h3, hq, coeff_curveDeriv]

end Deriv

end Algebraic

end P0117
