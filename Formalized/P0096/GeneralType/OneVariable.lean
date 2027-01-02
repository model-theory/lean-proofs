module

public import Formalized.P0096.GeneralType.Integral
public import Mathlib.RingTheory.Derivation.Basic
public import TauCeti.FieldTheory.FunctionField.Basic
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Adjoin.Polynomial.Transcendental
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.Algebra.Polynomial.CommonXPower

/-!
# P0096: derivations of function fields in one variable

Let `F` be a function field in one variable over a field `k` of characteristic zero, and let `V` be
a valuation ring of `F` that contains `k`, with the uniformizer `π`. A derivation of `F` that maps
`k` into `k` and `π` into `V` maps `V` into `V`.

The ring `V` is a localization of the integral closure of `k[π]`, which is a finite module over
`k[π]`. So the denominators of the values of a derivation on `V` are bounded. They are trivial,
because the residue field is a separable algebraic extension of `k`.

## Main statements

* `P0096.exists_finset_span`: the integral closure of `k[x]` is a finite module.
* `P0096.exists_denominator`: the ring `V` is a localization of the integral closure of `k[π]`.
* `P0096.derivation_mem`: the statement on derivations.
-/

@[expose] public section

namespace P0096

open Polynomial IntermediateField

open scoped IntermediateField.algebraAdjoinAdjoin

section OneVariable

variable {k F : Type} [Field k] [Field F] [Algebra k F]

/-- The integral closure of `k[x]` is a finitely generated module. -/
theorem exists_finset_span [CharZero k] {x : F} (hx : Transcendental k x)
    [FiniteDimensional k⟮x⟯ F] : ∃ b : Finset F,
      ∀ y ∈ integralClosure (Algebra.adjoin k {x}) F,
        y ∈ Submodule.span (Algebra.adjoin k {x}) (b : Set F) := by
  classical
  have h1 : IsIntegrallyClosed (Algebra.adjoin k {x}) :=
    IsIntegrallyClosed.of_equiv (Polynomial.algEquivOfTranscendental k x hx).toRingEquiv
  have h2 : IsNoetherianRing (Algebra.adjoin k {x}) :=
    isNoetherianRing_of_ringEquiv k[X] (Polynomial.algEquivOfTranscendental k x hx).toRingEquiv
  have h3 : CharZero k⟮x⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮x⟯).injective
  have h4 := IsIntegralClosure.finite (Algebra.adjoin k {x}) k⟮x⟯ F
    (integralClosure (Algebra.adjoin k {x}) F)
  obtain ⟨b, hb⟩ := h4.fg_top
  refine ⟨b.image Subtype.val, fun y hy ↦ ?_⟩
  have h5 : (⟨y, hy⟩ : integralClosure (Algebra.adjoin k {x}) F) ∈ Submodule.span
      (Algebra.adjoin k {x}) (b : Set (integralClosure (Algebra.adjoin k {x}) F)) := by
    rw [hb]
    trivial
  have h6 := Submodule.mem_map_of_mem
    (f := (integralClosure (Algebra.adjoin k {x}) F).val.toLinearMap) h5
  rw [Submodule.map_span] at h6
  simpa using h6

variable (V : ValuationSubring F) (hk : ∀ c : k, algebraMap k F c ∈ V)

include hk in
theorem aeval_mem_valuationSubring {x : F} (hx : x ∈ V) (p : k[X]) : aeval x p ∈ V := by
  rw [aeval_eq_sum_range]
  refine sum_mem fun i _ ↦ ?_
  rw [Algebra.smul_def]
  exact mul_mem (hk _) (pow_mem hx i)

include hk in
/-- An element of the integral closure of `k[x]` lies in every valuation ring that contains `k` and
`x`. -/
theorem integralClosure_le {x : F} (hx : x ∈ V) {y : F}
    (hy : y ∈ integralClosure (Algebra.adjoin k {x}) F) : y ∈ V := by
  have h1 : IsIntegral (Algebra.adjoin k {x}) y := hy
  have h2 : ∀ a : Algebra.adjoin k {x}, (a : F) ∈ V := by
    intro a
    have h3 : (a : F) ∈ (aeval x : k[X] →ₐ[k] F).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]
      exact a.2
    obtain ⟨p, hp⟩ := h3
    rw [← hp]
    exact aeval_mem_valuationSubring V hk hx p
  let j : Algebra.adjoin k {x} →+* V := (algebraMap (Algebra.adjoin k {x}) F).codRestrict V h2
  have h3 : IsIntegral V y := by
    obtain ⟨p, hp, hpy⟩ := h1
    refine ⟨p.map j, hp.map j, ?_⟩
    rw [eval₂_map]
    exact hpy
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 h3
  rw [← hz]
  exact z.2

/-- An element that lies in all valuation rings that contain `k` and `x` is integral over
`k[x]`. -/
theorem mem_integralClosure {x y : F}
    (h : ∀ W : ValuationSubring F, (∀ c : k, algebraMap k F c ∈ W) → x ∈ W → y ∈ W) :
    y ∈ integralClosure (Algebra.adjoin k {x}) F := by
  have h1 : y ∈
      (integralClosure (Subring.closure (Set.range (algebraMap k F) ∪ {x})) F).toSubring := by
    rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
    rintro ⟨W, hW⟩
    exact h W (fun c ↦ hW (Or.inl ⟨c, rfl⟩)) (hW (Or.inr rfl))
  have h2 : IsIntegral (Subring.closure (Set.range (algebraMap k F) ∪ {x})) y := h1
  obtain ⟨p, hp, hpy⟩ := h2
  let j : Subring.closure (Set.range (algebraMap k F) ∪ {x}) →+* Algebra.adjoin k {x} :=
    (Subring.subtype _).codRestrict (Algebra.adjoin k {x}) fun a ↦ by
      have h3 : Subring.closure (Set.range (algebraMap k F) ∪ {x}) ≤
          (Algebra.adjoin k {x}).toSubring := by
        refine Subring.closure_le.2 ?_
        rintro _ (⟨c, rfl⟩ | rfl)
        · exact (Algebra.adjoin k {x}).algebraMap_mem c
        · exact Algebra.subset_adjoin rfl
      exact h3 a.2
  refine ⟨p.map j, hp.map j, ?_⟩
  rw [eval₂_map]
  exact hpy

theorem valuationSubring_isUnit {x : V} : IsUnit x ↔ (x : F) ≠ 0 ∧ (x : F)⁻¹ ∈ V := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : ((u : V) : F) * ((u⁻¹ : Vˣ) : V) = 1 := congrArg Subtype.val u.mul_inv
    refine ⟨left_ne_zero_of_mul (h1 ▸ one_ne_zero), ?_⟩
    rw [inv_eq_of_mul_eq_one_right h1]
    exact Subtype.prop _
  · rintro ⟨h1, h2⟩
    exact IsUnit.of_mul_eq_one ⟨_, h2⟩ (Subtype.ext (mul_inv_cancel₀ h1))

theorem residue_eq_zero_iff' {x : V} :
    IsLocalRing.residue V x = 0 ↔ (x : F) = 0 ∨ (x : F)⁻¹ ∉ V := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    valuationSubring_isUnit]
  tauto

include hk in
/-- Every element of the valuation ring `V` is a quotient of elements of the integral closure of
`k[x]` with a denominator that is a unit of `V`, if `x` is not a unit of `V`. -/
theorem exists_denominator {x : F} (hx0 : x ≠ 0) (hx : x ∈ V) (hxu : x⁻¹ ∉ V) {y : F} (hy : y ∈ V)
    (hyalg : IsAlgebraic k⟮x⟯ y) : ∃ s ∈ integralClosure (Algebra.adjoin k {x}) F,
      s * y ∈ integralClosure (Algebra.adjoin k {x}) F ∧ s ∈ V ∧ s ≠ 0 ∧ s⁻¹ ∈ V := by
  classical
  have h1 : IsAlgebraic (Algebra.adjoin k {x}) y :=
    (IsFractionRing.isAlgebraic_iff (Algebra.adjoin k {x}) k⟮x⟯ F).2 hyalg
  obtain ⟨P, hP, hPy⟩ := h1
  have h2 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hP
  let S := Finset.range (P.natDegree + 1)
  obtain ⟨q, hq, i₂, hi₂, hqi₂⟩ := TauCeti.Polynomial.exists_polynomial_relation_of_sum_smul_eq_zero
    hx0 S (fun i ↦ y ^ i) (fun i ↦ P.coeff i) (by rw [← hPy, aeval_eq_sum_range])
    (Finset.mem_range.2 (Nat.lt_succ_self _)) h2
  have hval : ∀ W : ValuationSubring F, IsValRing ⊤ W.toSubring := fun W ↦
    ⟨fun _ _ ↦ trivial, fun z _ ↦ W.mem_or_inv_mem z⟩
  -- the value of the polynomial with a nonzero constant term is a unit
  have hqV : ∀ i, aeval x (q i) ∈ V := fun i ↦ aeval_mem_valuationSubring V hk hx (q i)
  have hu : aeval x (q i₂) ≠ 0 ∧ (aeval x (q i₂))⁻¹ ∈ V := by
    let jk : k →+* V := (algebraMap k F).codRestrict V hk
    have h3 : (⟨_, hqV i₂⟩ : V) = eval₂ jk ⟨x, hx⟩ (q i₂) :=
      Subtype.ext (Polynomial.hom_eval₂ (q i₂) jk V.subtype ⟨x, hx⟩).symm
    have hρx : IsLocalRing.residue V ⟨x, hx⟩ = 0 := (residue_eq_zero_iff' V).2 (Or.inr hxu)
    have h4 : IsLocalRing.residue V ⟨_, hqV i₂⟩ ≠ 0 := by
      rw [h3, Polynomial.hom_eval₂, hρx, Polynomial.eval₂_at_zero]
      exact fun h5 ↦ hqi₂ ((map_eq_zero ((IsLocalRing.residue V).comp jk)).1 h5)
    have h5 := (residue_eq_zero_iff' V).not.1 h4
    push Not at h5
    exact h5
  obtain ⟨s, hsV, hs0, hsi, hsW⟩ := (hval V).exists_denominator hy (S := S)
    (q := fun i ↦ aeval x (q i)) (fun i _ ↦ hqV i) hq ⟨i₂, hi₂, hu⟩
  have key : ∀ W : ValuationSubring F, (∀ c : k, algebraMap k F c ∈ W) → x ∈ W →
      s ∈ W ∧ s * y ∈ W := fun W hkW hxW ↦
    hsW _ (hval W) fun i _ ↦ aeval_mem_valuationSubring W hkW hxW (q i)
  exact ⟨s, mem_integralClosure fun W hkW hxW ↦ (key W hkW hxW).1,
    mem_integralClosure fun W hkW hxW ↦ (key W hkW hxW).2, hsV, hs0, hsi⟩

include hk in
/-- Elements that are algebraic over a field which lies in `V` and contains `k` belong to `V`. -/
theorem mem_of_isAlgebraic_adjoin {y z : F} (hy : ∀ p : k[X], p ≠ 0 → aeval y p ≠ 0 ∧
    (aeval y p)⁻¹ ∈ V) (hyV : y ∈ V) (hz : IsAlgebraic k⟮y⟯ z) : z ∈ V := by
  have h1 : ∀ a : k⟮y⟯, (a : F) ∈ V := by
    intro a
    obtain ⟨p, q, hpq⟩ := (IntermediateField.mem_adjoin_simple_iff k (a : F)).1 a.2
    rw [hpq, div_eq_mul_inv]
    refine mul_mem (aeval_mem_valuationSubring V hk hyV p) ?_
    by_cases hq : q = 0
    · rw [hq, map_zero, inv_zero]
      exact V.zero_mem
    · exact (hy q hq).2
  let j : k⟮y⟯ →+* V := (algebraMap k⟮y⟯ F).codRestrict V h1
  have h3 : IsIntegral V z := by
    obtain ⟨p, hp, hpz⟩ := hz.isIntegral
    refine ⟨p.map j, hp.map j, ?_⟩
    rw [eval₂_map]
    exact hpz
  obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.1 h3
  rw [← hw]
  exact w.2

include hk in
/-- Derivations that map `k` and the uniformizer `π` into `k` and `V` preserve the valuation ring
`V` of a function field in one variable over `k`. -/
theorem derivation_mem [CharZero k] (hF : TauCeti.IsFunctionField k F) {π : F} (hπ0 : π ≠ 0)
    (hπV : π ∈ V) (hπu : π⁻¹ ∉ V) (hπ : ∀ y ∈ V, y⁻¹ ∉ V → y * π⁻¹ ∈ V)
    (hdisc : ∀ y : F, ∃ N : ℕ, π ^ N * y ∈ V) (D : Derivation ℤ F F)
    (hDk : ∀ c : k, ∃ c' : k, D (algebraMap k F c) = algebraMap k F c') (hDπ : D π ∈ V) :
    ∀ y ∈ V, D y ∈ V := by
  classical
  -- `π` is transcendental
  have hπt : Transcendental k π := by
    by_contra h1
    rw [Transcendental, not_not] at h1
    let j : k →+* V := (algebraMap k F).codRestrict V hk
    have h2 : IsIntegral V π⁻¹ := by
      obtain ⟨p, hp, hpz⟩ := h1.isIntegral.inv
      refine ⟨p.map j, hp.map j, ?_⟩
      rw [eval₂_map]
      exact hpz
    obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.1 h2
    exact hπu (hw ▸ w.2)
  have hfin : FiniteDimensional k⟮π⟯ F := hF.finiteDimensional_adjoin hπt
  -- the values of the derivation on `k[π]`
  have hDpoly : ∀ p : k[X], ∀ y ∈ V, ∃ a ∈ V, D (aeval y p) = a + aeval y (derivative p) * D y := by
    intro p y hy
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨a, ha, h1⟩ := hp
      obtain ⟨b, hb, h2⟩ := hq
      refine ⟨a + b, add_mem ha hb, ?_⟩
      rw [map_add, D.map_add, h1, h2, derivative_add, map_add]
      ring
    | monomial n c =>
      obtain ⟨c', hc'⟩ := hDk c
      refine ⟨algebraMap k F c' * y ^ n, mul_mem (hk c') (pow_mem hy n), ?_⟩
      rw [aeval_monomial, D.leibniz, hc', D.leibniz_pow, derivative_monomial, aeval_monomial]
      simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
      ring
  have hadj : ∀ a ∈ Algebra.adjoin k {π}, a ∈ V ∧ D a ∈ V := by
    intro a ha
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
    obtain ⟨p, rfl⟩ := ha
    refine ⟨aeval_mem_valuationSubring V hk hπV p, ?_⟩
    obtain ⟨b, hb, h1⟩ := hDpoly p π hπV
    exact h1 ▸ add_mem hb (mul_mem (aeval_mem_valuationSubring V hk hπV _) hDπ)
  -- bounded denominators
  have hπpow : ∀ {N M : ℕ}, N ≤ M → ∀ y, π ^ N * y ∈ V → π ^ M * y ∈ V := by
    intro N M hNM y hy
    rw [← Nat.sub_add_cancel hNM, pow_add, mul_assoc]
    exact mul_mem (pow_mem hπV _) hy
  have hbound : ∃ N : ℕ, ∀ y ∈ V, π ^ N * D y ∈ V := by
    obtain ⟨b, hb⟩ := exists_finset_span hπt
    choose N hN using fun y : F ↦ hdisc (D y)
    choose N' hN' using hdisc
    let M := b.sup N + b.sup N'
    have h1 : ∀ y ∈ Submodule.span (Algebra.adjoin k {π}) (b : Set F), π ^ M * D y ∈ V := by
      intro y hy
      have h2 : π ^ M * y ∈ V ∧ π ^ M * D y ∈ V := by
        induction hy using Submodule.span_induction with
        | mem y hy =>
          have hyb : y ∈ b := hy
          exact ⟨hπpow ((Finset.le_sup (f := N') hyb).trans (Nat.le_add_left _ _)) _ (hN' y),
            hπpow ((Finset.le_sup (f := N) hyb).trans (Nat.le_add_right _ _)) _ (hN y)⟩
        | zero => simp [V.zero_mem]
        | add y z _ _ hy hz =>
          rw [D.map_add, mul_add, mul_add]
          exact ⟨add_mem hy.1 hz.1, add_mem hy.2 hz.2⟩
        | smul a y _ hy =>
          obtain ⟨ha, hDa⟩ := hadj a a.2
          have h3 : a • y = (a : F) * y := rfl
          rw [h3, D.leibniz]
          simp only [smul_eq_mul]
          constructor
          · rw [mul_left_comm]
            exact mul_mem ha hy.1
          · have h4 : π ^ M * ((a : F) * D y + y * D a) =
                (a : F) * (π ^ M * D y) + (π ^ M * y) * D a := by ring
            rw [h4]
            exact add_mem (mul_mem ha hy.2) (mul_mem hy.1 hDa)
      exact h2.2
    refine ⟨M, fun y hy ↦ ?_⟩
    obtain ⟨s, hsB, hsyB, hsV, hs0, hsi⟩ := exists_denominator V hk hπ0 hπV hπu hy
      (Algebra.IsAlgebraic.isAlgebraic (R := k⟮π⟯) y)
    have h2 := h1 _ (hb _ hsyB)
    have h3 := h1 _ (hb _ hsB)
    rw [D.leibniz] at h2
    simp only [smul_eq_mul] at h2
    have h4 : π ^ M * D y = s⁻¹ * (π ^ M * (s * D y + y * D s) - y * (π ^ M * D s)) := by
      field_simp
      ring
    rw [h4]
    exact mul_mem hsi (sub_mem h2 (mul_mem hy h3))
  -- the smallest denominator
  have hmin := Nat.find_spec hbound
  rcases hN : Nat.find hbound with _ | N
  · intro y hy
    have h1 := hmin y hy
    rwa [hN, pow_zero, one_mul] at h1
  · exfalso
    rw [hN] at hmin
    refine Nat.find_min hbound (m := N) (by omega) fun y hy ↦ ?_
    -- a polynomial of smallest degree with a value at `y` that is not a unit
    have h1 : ∃ n, ∃ p : k[X], (p ≠ 0 ∧ ¬ (aeval y p ≠ 0 ∧ (aeval y p)⁻¹ ∈ V)) ∧
        p.natDegree = n := by
      by_contra h2
      push Not at h2
      have h3 : ∀ p : k[X], p ≠ 0 → aeval y p ≠ 0 ∧ (aeval y p)⁻¹ ∈ V := by
        intro p hp
        by_contra h4
        exact h2 _ p ⟨hp, fun h5 h6 ↦ h4 ⟨h5, h6⟩⟩ rfl
      have hyt : Transcendental k y := by
        rintro ⟨p, hp, hpy⟩
        exact (h3 p hp).1 hpy
      have hfin' : FiniteDimensional k⟮y⟯ F := hF.finiteDimensional_adjoin hyt
      exact hπu (mem_of_isAlgebraic_adjoin V hk h3 hy
        (Algebra.IsAlgebraic.isAlgebraic (R := k⟮y⟯) _))
    obtain ⟨p, ⟨hp0, hp⟩, hpn⟩ := Nat.find_spec h1
    have hpmin : ∀ q : k[X], q ≠ 0 → q.natDegree < p.natDegree →
        aeval y q ≠ 0 ∧ (aeval y q)⁻¹ ∈ V := by
      intro q hq hqp
      by_contra h2
      exact Nat.find_min h1 (hpn ▸ hqp) ⟨q, ⟨hq, h2⟩, rfl⟩
    have hpdeg : 0 < p.natDegree := by
      refine Nat.pos_of_ne_zero fun h2 ↦ hp ?_
      rw [Polynomial.eq_C_of_natDegree_eq_zero h2] at hp0 ⊢
      have h3 : p.coeff 0 ≠ 0 := fun h4 ↦ hp0 (by rw [h4, C_0])
      rw [aeval_C]
      exact ⟨fun h4 ↦ h3 ((map_eq_zero _).1 h4), by rw [← map_inv₀]; exact hk _⟩
    have hp'0 : derivative p ≠ 0 := by
      intro h2
      exact hpdeg.ne' (Polynomial.derivative_eq_zero.1 h2)
    obtain ⟨hu0, hui⟩ := hpmin _ hp'0 (Polynomial.natDegree_derivative_lt hpdeg.ne')
    have hvV := aeval_mem_valuationSubring V hk hy p
    have hc : aeval y p * π⁻¹ ∈ V := by
      by_cases h2 : aeval y p = 0
      · rw [h2, zero_mul]
        exact V.zero_mem
      · exact hπ _ hvV fun h3 ↦ hp ⟨h2, h3⟩
    obtain ⟨a, ha, h2⟩ := hDpoly p y hy
    have h3 : D (aeval y p) = π * D (aeval y p * π⁻¹) + aeval y p * π⁻¹ * D π := by
      have h4 : aeval y p = π * (aeval y p * π⁻¹) := by field_simp
      conv_lhs => rw [h4, D.leibniz]
      simp only [smul_eq_mul]
    have h4 : π ^ N * D y = (aeval y (derivative p))⁻¹ * (π ^ (N + 1) * D (aeval y p * π⁻¹) +
        π ^ N * (aeval y p * π⁻¹ * D π) - π ^ N * a) := by
      have h5 : aeval y (derivative p) * D y =
          π * D (aeval y p * π⁻¹) + aeval y p * π⁻¹ * D π - a := by
        linear_combination h3 - h2
      have h6 : D y = (aeval y (derivative p))⁻¹ *
          (π * D (aeval y p * π⁻¹) + aeval y p * π⁻¹ * D π - a) := by
        rw [← h5, ← mul_assoc, inv_mul_cancel₀ hu0, one_mul]
      rw [h6]
      ring
    rw [h4]
    exact mul_mem hui (sub_mem (add_mem (hmin _ hc) (mul_mem (pow_mem hπV N) (mul_mem hc hDπ)))
      (mul_mem (pow_mem hπV N) ha))

end OneVariable

end P0096
