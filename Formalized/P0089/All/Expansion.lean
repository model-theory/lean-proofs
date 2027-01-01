module

public import Formalized.Common.LaurentSeries
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.RingTheory.HahnSeries.Summable
public import TauCeti.RingTheory.HahnSeries.Valuation
import Formalized.Common.HahnValuation
import TauCeti.RingTheory.Valuation.LinearIndependent

/-!
# P0089: expansions in power series

Let `F` be a field, and let `F⟦ℚ⟧` be the field of Hahn series in `s` with coefficients in `F` and
exponents in `ℚ`. We show: every finitely generated algebraic extension `E` of `F(s)` in `F⟦ℚ⟧`
embeds into the field `F((t))` of Laurent series over `F`, and `s⁻¹` is mapped to an element outside
`F[[t]]` (`P0089.exists_ringHom_of_finite`). The proof has two parts.

* The orders of the elements of `F(s)` are integers. It follows that elements of `E` with different
  orders between `0` and `1` are linearly independent over `F(s)`. So there are only finitely many
  such orders, and `E` has an element `π` of least positive order (`P0089.exists_least_order`).
* Every element `x` of the valuation ring of `E` has an expansion as a power series in `π` with
  coefficients in `F`: the first coefficient is the constant coefficient `r(x)` of the series `x`,
  the quotient `D(x) = (x - r(x)) / π` belongs to the valuation ring again, and the coefficients are
  the elements `r(Dⁿ(x))`. We do this first in a more general situation
  (`P0089.exists_ringHom_powerSeries`, `P0089.exists_ringHom_laurentSeries`). Neither `E` nor its
  valuation ring has to be complete.
-/

@[expose] public section

open scoped HahnSeries LaurentSeries PowerSeries

namespace P0089

/-! ### Expansion with respect to one element -/

/-- **Expansion.** Let `O` be a ring, let `π` be a nonzerodivisor of `O`, and let `O / π` be
isomorphic to a field `F` that is contained in `O`. Then every element of `O` has an expansion as a
power series in `π` with coefficients in `F`. This gives a homomorphism from `O` to `F⟦X⟧` that maps
`π` to `X`. -/
theorem exists_ringHom_powerSeries {O F : Type*} [CommRing O] [CommRing F] (r : O →+* F)
    (i : F →+* O) (hi : ∀ a, r (i a) = a) {π : O} (hπ : π ∈ nonZeroDivisors O) (h0 : r π = 0)
    (h : ∀ x, r x = 0 → π ∣ x) :
    ∃ T : O →+* F⟦X⟧, (∀ x, PowerSeries.constantCoeff (T x) = r x) ∧
      (∀ a, T (i a) = PowerSeries.C a) ∧ T π = PowerSeries.X := by
  -- `x = i (r x) + π * D x`
  have hD (x : O) : ∃ y, x - i (r x) = π * y := h _ (by rw [map_sub, hi, sub_self])
  choose D hD using hD
  have huniq {x y c : O} (hxy : x = c + π * y) (hc : i (r x) = c) : D x = y := by
    have h1 : π * D x = π * y := by rw [← hD, hc, hxy]; ring
    exact (mul_cancel_left_mem_nonZeroDivisors hπ).1 h1
  have hadd (x y : O) : D (x + y) = D x + D y :=
    huniq (c := i (r x) + i (r y)) (by linear_combination hD x + hD y) (by rw [map_add, map_add])
  have hmul (x y : O) : D (x * y) = D x * y + i (r x) * D y :=
    huniq (c := i (r x) * i (r y)) (by linear_combination y * hD x + i (r x) * hD y)
      (by rw [map_mul, map_mul])
  have hconst (a : F) : D (i a) = 0 := huniq (c := i a) (by ring) (by rw [hi])
  -- the coefficients of the expansion of `x`
  let T (x : O) : F⟦X⟧ := PowerSeries.mk fun n => r (D^[n] x)
  have hT0 (x : O) : PowerSeries.constantCoeff (T x) = r x := by
    simp [T, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hTs (x : O) (n : ℕ) : PowerSeries.coeff (n + 1) (T x) = PowerSeries.coeff n (T (D x)) := by
    simp [T]
  have hT (x : O) : T x = PowerSeries.C (r x) + PowerSeries.X * T (D x) := by
    ext n
    cases n with
    | zero => simp [hT0]
    | succ n => simp [hTs, PowerSeries.coeff_succ_X_mul]
  have hTconst (a : F) : T (i a) = PowerSeries.C a := by
    have h1 : T 0 = 0 := by
      ext n
      induction n with
      | zero => simp [hT0]
      | succ n ih => rw [hTs, ← map_zero i, hconst, ih, map_zero, map_zero]
    rw [hT, hconst, h1, hi, mul_zero, add_zero]
  have hTadd (x y : O) : T (x + y) = T x + T y := by
    ext n
    induction n generalizing x y with
    | zero => simp [hT0]
    | succ n ih => rw [hTs, hadd, ih, map_add, map_add, hTs, hTs]
  have hTmul (x y : O) : T (x * y) = T x * T y := by
    ext n
    induction n generalizing x y with
    | zero => simp [hT0]
    | succ n ih =>
      rw [hTs, hmul, hTadd, map_add, ih, ih, hTconst, hT x, add_mul, map_add, mul_assoc,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, hTs,
        add_comm]
  refine ⟨{ toFun := T, map_one' := ?_, map_mul' := hTmul, map_zero' := ?_, map_add' := hTadd },
    hT0, hTconst, ?_⟩
  · simpa using hTconst 1
  · simpa using hTconst 0
  · have h1 : D π = 1 := huniq (c := 0) (by ring) (by rw [h0, map_zero])
    change T π = _
    have h2 : T 1 = 1 := by simpa using hTconst 1
    rw [hT, h1, h2, h0, map_zero, zero_add, mul_one]

/-- **Expansion in a field with a discrete valuation.** Let `O` be a valuation ring of a field `E`.
Suppose that `O` contains a field `F` that is mapped onto the residue field, that the maximal ideal
of `O` is generated by an element `π ≠ 0`, and that every nonzero element of `O` divides a power of
`π`. Then there is an embedding of `E` into `F((t))` over `F` that maps the elements outside `O` to
elements outside `F[[t]]`. -/
theorem exists_ringHom_laurentSeries {E F : Type*} [Field E] [Field F] (O : ValuationSubring E)
    (i : F →+* O) (hi : ∀ x : O, ∃ a, x - i a ∈ IsLocalRing.maximalIdeal O) {π : O} (hπ0 : π ≠ 0)
    (hπ : π ∈ IsLocalRing.maximalIdeal O) (h : ∀ x ∈ IsLocalRing.maximalIdeal O, π ∣ x)
    (hπn : ∀ x : O, x ≠ 0 → ∃ n, x ∣ π ^ n) :
    ∃ ι : E →+* F⸨X⸩, (∀ a, ι (i a) = HahnSeries.C a) ∧
      ∀ x : E, x ∉ O → ι x ∉ LaurentSeries.powerSeriesRing F := by
  -- the residue map with values in `F`
  have hres : Function.Bijective ((IsLocalRing.residue O).comp i) := by
    refine ⟨RingHom.injective _, fun y => ?_⟩
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
    obtain ⟨a, ha⟩ := hi x
    refine ⟨a, ?_⟩
    rw [RingHom.comp_apply, eq_comm, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
    exact ha
  let e : F ≃+* IsLocalRing.ResidueField O := RingEquiv.ofBijective _ hres
  let r : O →+* F := (e.symm : IsLocalRing.ResidueField O →+* F).comp (IsLocalRing.residue O)
  have hr0 (x : O) : r x = 0 ↔ x ∈ IsLocalRing.maximalIdeal O := by
    rw [← IsLocalRing.residue_eq_zero_iff]
    exact map_eq_zero_iff e.symm e.symm.injective
  -- the expansion on `O`
  obtain ⟨T, hT0, hTi, hTπ⟩ := exists_ringHom_powerSeries r i (fun a => e.symm_apply_apply a)
    (mem_nonZeroDivisors_of_ne_zero hπ0) ((hr0 π).2 hπ) fun x hx => h x ((hr0 x).1 hx)
  have hTinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hx0
    obtain ⟨n, y, hy⟩ := hπn x hx0
    have h1 := congrArg T hy
    rw [map_pow, hTπ, map_mul, hx, zero_mul] at h1
    exact pow_ne_zero n PowerSeries.X_ne_zero h1
  -- and on `E`
  let g : O →+* F⸨X⸩ := (HahnSeries.ofPowerSeries ℤ F).comp T
  have hg : Function.Injective g := HahnSeries.ofPowerSeries_injective.comp hTinj
  let ι : E →+* F⸨X⸩ := IsFractionRing.lift hg
  have hι (x : O) : ι x = HahnSeries.ofPowerSeries ℤ F (T x) := IsFractionRing.lift_algebraMap hg x
  refine ⟨ι, fun a => ?_, fun x hx hx' => ?_⟩
  · rw [hι, hTi, HahnSeries.ofPowerSeries_C]
  · have hx0 : x ≠ 0 := fun h => hx (h ▸ O.zero_mem)
    have hxi : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hx
    obtain ⟨p, hp⟩ := LaurentSeries.mem_powerSeriesRing.1 hx'
    have h1 : (⟨x⁻¹, hxi⟩ : O) ∈ IsLocalRing.maximalIdeal O := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      rintro hu
      obtain ⟨y, hy⟩ := hu.exists_right_inv
      have hy' : x⁻¹ * (y : E) = 1 := congrArg Subtype.val hy
      have hxy : x = y := by
        field_simp at hy'
        exact hy'.symm
      exact hx (hxy ▸ y.2)
    have h2 : p * T ⟨x⁻¹, hxi⟩ = 1 := HahnSeries.ofPowerSeries_injective (Γ := ℤ) (by
      rw [map_mul, hp, ← hι, ← map_mul, mul_inv_cancel₀ hx0, map_one, map_one])
    have h3 := congrArg PowerSeries.constantCoeff h2
    rw [map_mul, hT0, (hr0 _).2 h1, mul_zero, map_one] at h3
    exact zero_ne_one h3

/-! ### Finite extensions of `F(s)` -/

section Finite

-- the coefficientwise algebra structure on the series, and not the one that comes from power series
attribute [-instance] HahnSeries.powerSeriesAlgebra

variable (F : Type*) [Field F]

/-- The variable `s` of the field `F⟦ℚ⟧` of series in `s` with exponents in `ℚ`. -/
noncomputable def seriesVar : F⟦ℚ⟧ := HahnSeries.single 1 1

/-- The variable `s` is not zero. -/
theorem seriesVar_ne_zero : seriesVar F ≠ 0 := HahnSeries.single_ne_zero one_ne_zero

/-- The order of the variable `s` is `1`. -/
theorem order_seriesVar : (seriesVar F).order = 1 := HahnSeries.order_single one_ne_zero

variable {F}

open IntermediateField

/-- The orders of the elements of `F(s)` are integers. -/
theorem exists_order_eq_intCast {x : F⟦ℚ⟧} (hx : x ∈ F⟮seriesVar F⟯) (hx0 : x ≠ 0) :
    ∃ n : ℤ, x.order = n := by
  let f : F⟦ℤ⟧ →ₐ[F] F⟦ℚ⟧ := HahnSeries.embDomainAlgHom (Int.castAddHom ℚ) Int.cast_injective
    fun _ _ => Int.cast_le
  have h1 : F⟮seriesVar F⟯ ≤ f.fieldRange := by
    rw [adjoin_simple_le_iff]
    exact ⟨HahnSeries.single 1 1, HahnSeries.embDomain_single.trans (by simp [seriesVar])⟩
  obtain ⟨y, rfl⟩ := h1 hx
  have hy : y ≠ 0 := by
    rintro rfl
    exact hx0 (map_zero f)
  refine ⟨y.order, ?_⟩
  have h2 : (f y).orderTop = y.orderTop.map (Int.cast : ℤ → ℚ) := HahnSeries.orderTop_embDomain
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hy] at h2
  exact WithTop.coe_injective ((HahnSeries.order_eq_orderTop_of_ne_zero hx0).trans h2)

/-- A finite extension `E` of `F(s)` in `F⟦ℚ⟧` has an element of least positive order. -/
theorem exists_least_order (E : IntermediateField F⟮seriesVar F⟯ F⟦ℚ⟧)
    [FiniteDimensional F⟮seriesVar F⟯ E] :
    ∃ π ∈ E, π ≠ 0 ∧ 0 < π.order ∧ ∀ x ∈ E, x ≠ 0 → 0 < x.order → π.order ≤ x.order := by
  -- elements with different orders between `0` and `1` are linearly independent over `F(s)`
  let V : Set ℚ := {γ | 0 < γ ∧ γ ≤ 1 ∧ ∃ x ∈ E, x ≠ 0 ∧ x.order = γ}
  have hV : V.Finite := by
    have h1 (γ : V) : ∃ x : E, (x : F⟦ℚ⟧) ≠ 0 ∧ (x : F⟦ℚ⟧).order = γ := by
      obtain ⟨x, hx, h⟩ := γ.2.2.2
      exact ⟨⟨x, hx⟩, h⟩
    choose f hf0 hf using h1
    have h2 : LinearIndependent F⟮seriesVar F⟯ f := by
      refine ((HahnSeries.valuation ℚ F).comap
        (algebraMap E F⟦ℚ⟧)).linearIndependent_of_map_smul_ne (fun γ a ha => ?_)
        fun γ δ hγδ a b ha hb h => ?_
      · exact (Valuation.ne_zero_iff _).2 (smul_ne_zero ha fun h => hf0 γ (by rw [h]; rfl))
      · have ha' : (a : F⟦ℚ⟧) ≠ 0 := fun h => ha (Subtype.ext h)
        have hb' : (b : F⟦ℚ⟧) ≠ 0 := fun h => hb (Subtype.ext h)
        have h3 : HahnSeries.valuation ℚ F (a * f γ) = HahnSeries.valuation ℚ F (b * f δ) := h
        rw [HahnSeries.valuation_eq_exp_neg_order (mul_ne_zero ha' (hf0 γ)),
          HahnSeries.valuation_eq_exp_neg_order (mul_ne_zero hb' (hf0 δ)), WithZero.exp_inj,
          neg_inj, HahnSeries.order_mul ha' (hf0 γ), HahnSeries.order_mul hb' (hf0 δ), hf, hf] at h3
        obtain ⟨n, hn⟩ := exists_order_eq_intCast a.2 ha'
        obtain ⟨m, hm⟩ := exists_order_eq_intCast b.2 hb'
        rw [hn, hm] at h3
        have h4 : ((n - m : ℤ) : ℚ) = δ - γ := by
          push_cast
          linarith
        have h5 : ((n - m : ℤ) : ℚ) < 1 := by
          have := γ.2.1
          have := δ.2.2.1
          linarith
        have h6 : (-1 : ℚ) < ((n - m : ℤ) : ℚ) := by
          have := δ.2.1
          have := γ.2.2.1
          linarith
        have h7 : n - m = 0 := by
          have h8 : n - m < 1 := by exact_mod_cast h5
          have h9 : -1 < n - m := by exact_mod_cast h6
          omega
        rw [h7, Int.cast_zero] at h4
        exact hγδ (Subtype.ext (by linarith))
    exact Set.finite_coe_iff.1 h2.finite_of_isNoetherian
  have hs : seriesVar F ∈ E := E.algebraMap_mem ⟨seriesVar F, mem_adjoin_simple_self F _⟩
  obtain ⟨γ, ⟨h0, h1, π, hπ, hπ0, rfl⟩, hmin⟩ := Set.exists_min_image V id hV
    ⟨1, one_pos, le_rfl, seriesVar F, hs, seriesVar_ne_zero F, order_seriesVar F⟩
  refine ⟨π, hπ, hπ0, h0, fun x hx hx0 hx1 => ?_⟩
  rcases le_total x.order 1 with h | h
  · exact hmin _ ⟨hx1, h, x, hx, hx0, rfl⟩
  · exact h1.trans h

/-- **Finite extensions of `F(s)`.** Let `T` be a finite set of elements of `F⟦ℚ⟧` that are
algebraic over `F(s)`. Then there are a subfield `E` of `F⟦ℚ⟧` that contains `F(s)` and `T`, and an
embedding of `E` into `F((t))` over `F` that maps `s⁻¹` to an element outside `F[[t]]`. -/
theorem exists_ringHom_of_finite {T : Set F⟦ℚ⟧} (hT : T.Finite)
    (hT' : ∀ y ∈ T, IsAlgebraic F⟮seriesVar F⟯ y) :
    ∃ (E : IntermediateField F F⟦ℚ⟧) (ι : E →+* F⸨X⸩), T ⊆ E ∧
      (∀ c : F, ι (algebraMap F E c) = HahnSeries.C c) ∧
        ∃ h : (seriesVar F)⁻¹ ∈ E, ι ⟨_, h⟩ ∉ LaurentSeries.powerSeriesRing F := by
  have : Finite T := hT.to_subtype
  let E := adjoin F⟮seriesVar F⟯ T
  have : FiniteDimensional F⟮seriesVar F⟯ E :=
    finiteDimensional_adjoin fun y hy => (hT' y hy).isIntegral
  obtain ⟨π, hπE, hπ0, hπ1, hπ⟩ := exists_least_order E
  let w := HahnSeries.valuation ℚ F
  let v : Valuation E _ := w.comap (algebraMap E F⟦ℚ⟧)
  let O := v.valuationSubring
  have hm (x : O) : x ∈ IsLocalRing.maximalIdeal O ↔ w ((x : E) : F⟦ℚ⟧) < 1 :=
    (O.valuation_lt_one_iff x).trans (v.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one).symm
  have hw {x : F⟦ℚ⟧} (hx : x ≠ 0) : w x = WithZero.exp (-x.order) :=
    HahnSeries.valuation_eq_exp_neg_order hx
  have hw1 {x : F⟦ℚ⟧} (hx : x ≠ 0) : w x < 1 ↔ 0 < x.order := by
    rw [hw hx, ← WithZero.exp_zero, WithZero.exp_lt_exp, neg_lt_zero]
  have hwle {x y : F⟦ℚ⟧} (hx : x ≠ 0) (hy : y ≠ 0) (h : y.order ≤ x.order) : w x ≤ w y := by
    rw [hw hx, hw hy, WithZero.exp_le_exp]
    exact neg_le_neg h
  have hdvd {x y : O} (hy : y ≠ 0) (h : w ((x : E) : F⟦ℚ⟧) ≤ w ((y : E) : F⟦ℚ⟧)) : y ∣ x := by
    have hy' : (y : E) ≠ 0 := fun h => hy (Subtype.ext h)
    have h1 : v ((x : E) / y) ≤ 1 := by
      rw [map_div₀]
      exact div_le_one_of_le₀ h zero_le
    exact ⟨⟨(x : E) / y, h1⟩, Subtype.ext (mul_div_cancel₀ _ hy').symm⟩
  -- the field of constants
  have hconst (c : F) : w (HahnSeries.C c) ≤ 1 := by
    rcases eq_or_ne c 0 with rfl | hc
    · rw [map_zero, map_zero]
      exact zero_le
    · rw [hw (HahnSeries.C_ne_zero hc), HahnSeries.order_C, neg_zero, WithZero.exp_zero]
  let i : F →+* O := ((algebraMap F⟮seriesVar F⟯ E).comp (algebraMap F _)).codRestrict O hconst
  have hπO : w π ≤ 1 := ((hw1 hπ0).2 hπ1).le
  obtain ⟨ι, hι, hι'⟩ := exists_ringHom_laurentSeries O i (π := ⟨⟨π, hπE⟩, hπO⟩)
    (fun x => by
      obtain ⟨c, hc⟩ := HahnSeries.exists_valuation_sub_lt_one (Γ := ℚ) (F := F) x.2
      exact ⟨c, (hm _).2 hc⟩)
    (fun h => hπ0 (congrArg (fun x : O => ((x : E) : F⟦ℚ⟧)) h))
    ((hm _).2 ((hw1 hπ0).2 hπ1))
    (fun x hx => by
      refine hdvd (fun h => hπ0 (congrArg (fun x : O => ((x : E) : F⟦ℚ⟧)) h)) ?_
      rcases eq_or_ne ((x : E) : F⟦ℚ⟧) 0 with h0 | h0
      · rw [h0, map_zero]
        exact zero_le
      · exact hwle h0 hπ0 (hπ _ x.1.2 h0 ((hw1 h0).1 ((hm x).1 hx))))
    fun x hx => by
      have h0 : ((x : E) : F⟦ℚ⟧) ≠ 0 := fun h => hx (Subtype.ext (Subtype.ext h))
      obtain ⟨n, hn⟩ := exists_nat_ge (((x : E) : F⟦ℚ⟧).order / π.order)
      refine ⟨n, hdvd hx ?_⟩
      refine hwle (x := π ^ n) (pow_ne_zero n hπ0) h0 ?_
      rw [HahnSeries.order_pow, nsmul_eq_mul]
      exact (div_le_iff₀ hπ1).1 hn
  have hs : (seriesVar F)⁻¹ ∈ E :=
    E.inv_mem (E.algebraMap_mem ⟨seriesVar F, mem_adjoin_simple_self F _⟩)
  refine ⟨E.restrictScalars F, ι, fun y hy => subset_adjoin _ T hy, hι, hs, hι' ⟨_, hs⟩ fun h => ?_⟩
  have h1 : w (seriesVar F)⁻¹ ≤ 1 := h
  rw [map_inv₀, hw (seriesVar_ne_zero F), order_seriesVar, ← WithZero.exp_neg, neg_neg,
    ← WithZero.exp_zero, WithZero.exp_le_exp] at h1
  exact absurd h1 (by norm_num)

end Finite

end P0089
