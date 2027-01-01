module

public import Formalized.P0086.Tame.SortMap
public import Formalized.P0086.Tame.StabilityTheorem

/-!
# P0086: extending a homomorphism by one element

Let `(A, V)` and `(B, W)` be henselian valued fields, and let `r : A → B` be a sort map. Let `H` be
a henselian and defectless field that is embedded in `A`, and let `h : H → B` be a homomorphism that
follows `r`. Let `t` be an element of `A` that is value transcendental or residue transcendental
over `H`. We extend `h` to a henselian and defectless subfield of `A` that contains `t`, such that
the extension follows `r` (`P0086.Tame.exists_step`). This subfield is a henselization of `H(t)`.
-/

@[expose] public section

open IntermediateField IsLocalRing Polynomial ValuationSubring

universe u

namespace P0086.Tame

variable {A B H : Type*} [Field A] [Field B] [Field H] [Algebra H A] [Algebra H B]
  {V : ValuationSubring A} {W : ValuationSubring B} {r : A → B} {t : A}

/-- An element with the Gauss property is transcendental. -/
theorem _root_.ValuationSubring.IsGauss.transcendental (h : V.IsGauss H t) (ht : t ≠ 0) :
    Transcendental H t := by
  rintro ⟨P, hP0, hP⟩
  refine hP0 (leadingCoeff_eq_zero.1 ?_)
  have h1 := h P P.natDegree
  rw [hP, map_zero, nonpos_iff_eq_zero, mul_eq_zero] at h1
  rcases h1 with h1 | h1
  · exact (algebraMap H A).injective (by rw [map_zero]; exact V.valuation.zero_iff.1 h1)
  · exact absurd (V.valuation.zero_iff.1 (eq_zero_of_pow_eq_zero h1)) ht

/-- The value of a polynomial at an element with the Gauss property is the largest value of a
term. -/
theorem _root_.ValuationSubring.IsGauss.valuation_aeval_eq (h : V.IsGauss H t) {P : H[X]} {n : ℕ}
    (hn : ∀ k ∈ P.support, V.valuation (algebraMap H A (P.coeff k) * t ^ k) ≤
      V.valuation (algebraMap H A (P.coeff n) * t ^ n)) :
    V.valuation (aeval t P) = V.valuation (algebraMap H A (P.coeff n) * t ^ n) := by
  refine le_antisymm ?_ ?_
  · rw [aeval_def, eval₂_eq_sum, sum_def]
    exact V.valuation.map_sum_le hn
  · rw [map_mul, map_pow]
    exact h P n

theorem _root_.ValuationSubring.IsValueTranscendental.sortMap (hr : IsSortMap V W r)
    (hh : Follows V W r (algebraMap H A) (algebraMap H B)) (ht : V.IsValueTranscendental H t) :
    W.IsValueTranscendental H (r t) := by
  intro n c hn h
  rw [map_pow, ← hr.valuation_pow, hh.valuation_eq, hr.valuation_eq_iff] at h
  exact ht n c hn h

/-- The values of a polynomial at `t` and at `r t` correspond, if both elements have the Gauss
property. -/
theorem valuation_aeval_eq (hr : IsSortMap V W r)
    (hh : Follows V W r (algebraMap H A) (algebraMap H B)) (ht : V.IsGauss H t)
    (ht' : W.IsGauss H (r t)) (P : H[X]) :
    W.valuation (aeval (r t) P) = W.valuation (r (aeval t P)) := by
  rcases eq_or_ne P 0 with rfl | hP
  · rw [map_zero, map_zero (aeval t), hr.map_zero]
  -- the term of the largest value
  obtain ⟨n, hn, hmax⟩ := P.support.exists_max_image
    (fun k => V.valuation (algebraMap H A (P.coeff k) * t ^ k)) (support_nonempty.2 hP)
  have key (k : ℕ) : W.valuation (algebraMap H B (P.coeff k) * r t ^ k) =
      W.valuation (r (algebraMap H A (P.coeff k) * t ^ k)) := by
    rw [hr.valuation_mul, map_mul, map_mul, hh.valuation_eq, hr.valuation_pow, map_pow]
  rw [ht'.valuation_aeval_eq (n := n) fun k hk => by
      rw [key, key, hr.valuation_le_iff]
      exact hmax k hk,
    key, hr.valuation_eq_iff, ht.valuation_aeval_eq hmax]

/-- The residues of a polynomial with integral coefficients at `t` and at `r t` correspond. -/
theorem residueRel_aeval (hr : IsSortMap V W r)
    (hh : Follows V W r (algebraMap H A) (algebraMap H B)) (ht : t ∈ V) {P : H[X]}
    (hP : ∀ k, algebraMap H A (P.coeff k) ∈ V) :
    ResidueRel V W r (aeval t P) (aeval (r t) P) := by
  rw [aeval_def, eval₂_eq_sum, sum_def, aeval_def, eval₂_eq_sum, sum_def]
  refine ResidueRel.sum hr _ fun k _ => ResidueRel.mul hr ⟨hP k, hh.sub_lt _ (hP k)⟩ ?_
  exact ResidueRel.pow hr ⟨ht, by simp⟩ k

theorem _root_.ValuationSubring.IsResidueTranscendental.sortMap (hr : IsSortMap V W r)
    (hh : Follows V W r (algebraMap H A) (algebraMap H B)) (ht : V.IsResidueTranscendental H t) :
    W.IsResidueTranscendental H (r t) := by
  intro P hP hP1
  have htV : t ∈ V := (V.valuation_le_one_iff t).1 ht.valuation_eq_one.le
  have h1 (c : H) : W.valuation (algebraMap H B c) ≤ 1 ↔ V.valuation (algebraMap H A c) ≤ 1 := by
    rw [hh.valuation_eq, hr.valuation_le_one_iff]
  have h2 (c : H) : W.valuation (algebraMap H B c) = 1 ↔ V.valuation (algebraMap H A c) = 1 := by
    rw [hh.valuation_eq, ← hr.valuation_one, hr.valuation_eq_iff, map_one]
  obtain ⟨k, hk⟩ := hP1
  rw [(residueRel_aeval hr hh htV fun k =>
    (V.valuation_le_one_iff _).1 ((h1 _).1 (hP k))).valuation_eq_one_iff hr]
  exact ht P (fun k => (h1 _).1 (hP k)) ⟨k, (h2 _).1 hk⟩

/-- Homomorphisms from `H(t)` are given by transcendental elements. -/
theorem exists_algHom_adjoin (ht : Transcendental H t) {t' : B} (ht' : Transcendental H t') :
    ∃ φ : H⟮t⟯ →ₐ[H] B, φ (AdjoinSimple.gen H t) = t' := by
  refine ⟨(H⟮t'⟯.val.comp (RatFunc.algEquivOfTranscendental t' ht').toAlgHom).comp
    (RatFunc.algEquivOfTranscendental t ht).symm.toAlgHom, ?_⟩
  change ((RatFunc.algEquivOfTranscendental t' ht')
    ((RatFunc.algEquivOfTranscendental t ht).symm (AdjoinSimple.gen H t)) : B) = t'
  rw [RatFunc.algEquivOfTranscendental_symm_gen, RatFunc.algEquivOfTranscendental_X]

theorem algHom_adjoin_apply (φ : H⟮t⟯ →ₐ[H] B) {x : H⟮t⟯} {P Q : H[X]}
    (hx : (x : A) = aeval t P / aeval t Q) :
    φ x = aeval (φ (AdjoinSimple.gen H t)) P / aeval (φ (AdjoinSimple.gen H t)) Q := by
  have h1 (P : H[X]) : ((aeval (AdjoinSimple.gen H t) P : H⟮t⟯) : A) = aeval t P := by
    have h2 := aeval_algebraMap_apply A (AdjoinSimple.gen H t) P
    rw [AdjoinSimple.algebraMap_gen] at h2
    exact h2.symm
  have h2 : x = aeval (AdjoinSimple.gen H t) P / aeval (AdjoinSimple.gen H t) Q :=
    Subtype.ext (by rw [hx, ← h1, ← h1]; rfl)
  rw [h2, map_div₀, aeval_algHom_apply, aeval_algHom_apply]

/-- The values of the elements of `H(t)` for a residue transcendental element `t`. -/
theorem _root_.ValuationSubring.IsResidueTranscendental.exists_valuation_eq
    (ht : V.IsResidueTranscendental H t) {P : H[X]} (hP : P ≠ 0) :
    ∃ c : H, c ≠ 0 ∧ V.valuation (aeval t P) = V.valuation (algebraMap H A c) := by
  obtain ⟨n, hn, hmax⟩ := P.support.exists_max_image
    (fun k => V.valuation (algebraMap H A (P.coeff k) * t ^ k)) (support_nonempty.2 hP)
  have hc := ht.isGauss.valuation_aeval_eq hmax
  rw [map_mul, map_pow, ht.valuation_eq_one, one_pow, mul_one] at hc
  exact ⟨_, mem_support_iff.1 hn, hc⟩

/-- Every integral element of `H(t)`, for a residue transcendental element `t`, is a quotient of
polynomials with integral coefficients whose denominator has the value `1`. -/
theorem _root_.ValuationSubring.IsResidueTranscendental.exists_eq_div
    (ht : V.IsResidueTranscendental H t) {x : A} (hx : x ∈ H⟮t⟯) (hxV : x ∈ V) :
    ∃ P Q : H[X], (∀ k, algebraMap H A (P.coeff k) ∈ V) ∧ (∀ k, algebraMap H A (Q.coeff k) ∈ V) ∧
      V.valuation (aeval t Q) = 1 ∧ x = aeval t P / aeval t Q := by
  have hG := ht.isGauss
  have ht1 := ht.valuation_eq_one
  obtain ⟨P, Q, hxPQ⟩ := (mem_adjoin_simple_iff H x).1 hx
  rcases eq_or_ne (aeval t Q) 0 with hQt | hQt
  · refine ⟨0, 1, by simp, fun k => ?_, by simp, by rw [hxPQ, hQt]; simp⟩
    rw [coeff_one]
    split_ifs
    exacts [by simp, by simp]
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    exact hQt (map_zero _)
  obtain ⟨c, hc0, hc⟩ := ht.exists_valuation_eq hQ0
  have hcV : V.valuation (algebraMap H A c) ≠ 0 :=
    V.valuation.ne_zero_iff.2 ((_root_.map_ne_zero _).2 hc0)
  -- division by the element `c`
  have hint {R : H[X]} (hR : V.valuation (aeval t R) ≤ V.valuation (algebraMap H A c))
      (k : ℕ) : algebraMap H A ((C c⁻¹ * R).coeff k) ∈ V := by
    rw [← V.valuation_le_one_iff, coeff_C_mul, map_mul, map_mul, map_inv₀, map_inv₀,
      inv_mul_le_one₀ (pos_iff_ne_zero.2 hcV)]
    have h1 := hG R k
    rw [ht1, one_pow, mul_one] at h1
    exact h1.trans hR
  refine ⟨C c⁻¹ * P, C c⁻¹ * Q, hint ?_, hint hc.le, ?_, ?_⟩
  · have h1 : aeval t P = x * aeval t Q := by rw [hxPQ, div_mul_cancel₀ _ hQt]
    rw [h1, map_mul, hc]
    exact mul_le_of_le_one_left zero_le ((V.valuation_le_one_iff _).2 hxV)
  · rw [map_mul, aeval_C, map_mul, hc, map_inv₀, map_inv₀, inv_mul_cancel₀ hcV]
  · rw [map_mul, map_mul, aeval_C, hxPQ]
    exact (mul_div_mul_left _ _ ((_root_.map_ne_zero _).2 (inv_ne_zero hc0))).symm

/-- **The extension to `H(t)`.** -/
theorem exists_follows_adjoin (hr : IsSortMap V W r)
    (hh : Follows V W r (algebraMap H A) (algebraMap H B))
    (ht : V.IsValueTranscendental H t ∨ V.IsResidueTranscendental H t) :
    ∃ φ : H⟮t⟯ →ₐ[H] B, Follows V W r (algebraMap H⟮t⟯ A) (φ : H⟮t⟯ →+* B) := by
  have ht₀ : t ≠ 0 := by
    rcases ht with ht | ht
    · exact ht.ne_zero
    · rintro rfl
      exact zero_ne_one ((map_zero _).symm.trans ht.valuation_eq_one)
  have hG : V.IsGauss H t := ht.elim (fun h => h.isGauss) fun h => h.isGauss
  have hG' : W.IsGauss H (r t) :=
    ht.elim (fun h => (h.sortMap hr hh).isGauss) fun h => (h.sortMap hr hh).isGauss
  have ht₀' : r t ≠ 0 := by
    intro h
    have h1 := (hr.valuation_eq_iff t 0).1 (by rw [h, hr.map_zero])
    rw [map_zero, V.valuation.zero_iff] at h1
    exact ht₀ h1
  obtain ⟨φ, hφt⟩ := exists_algHom_adjoin (hG.transcendental ht₀) (hG'.transcendental ht₀')
  have hφ {x : H⟮t⟯} {P Q : H[X]} (hx : (x : A) = aeval t P / aeval t Q) :
      φ x = aeval (r t) P / aeval (r t) Q := by
    rw [algHom_adjoin_apply φ hx, hφt]
  have hval (x : H⟮t⟯) : W.valuation (φ x) = W.valuation (r x) := by
    obtain ⟨P, Q, hx⟩ := (mem_adjoin_simple_iff H (x : A)).1 x.2
    rw [hφ hx, hx, map_div₀, valuation_aeval_eq hr hh hG hG', valuation_aeval_eq hr hh hG hG',
      div_eq_mul_inv, div_eq_mul_inv, hr.valuation_mul, map_mul, hr.valuation_inv]
  refine ⟨φ, hval, fun x hx => ?_⟩
  rcases ht with ht | ht
  · -- the residue is the residue of an element of `H`
    obtain ⟨c, hc⟩ := ht.exists_valuation_sub_lt_one x.2 hx
    have hcV : algebraMap H A c ∈ V := by
      have h2 := V.toSubring.sub_mem hx ((V.valuation_le_one_iff _).1 hc.le)
      rwa [show algebraMap H⟮t⟯ A x - ((x : A) - algebraMap H A c) = algebraMap H A c from
        sub_sub_cancel _ _] at h2
    have h1 : W.valuation (φ x - algebraMap H B c) < 1 := by
      rw [← φ.commutes, ← map_sub, hval, hr.valuation_lt_one_iff]
      exact hc
    have h2 := hr.sub_lt_one hx hc
    change W.valuation (φ x - r x) < 1
    rw [show φ x - r x = (φ x - algebraMap H B c) + (algebraMap H B c - r (algebraMap H A c)) -
      (r x - r (algebraMap H A c)) by ring]
    exact W.valuation.map_sub_lt (W.valuation.map_add_lt h1 (hh.sub_lt c hcV)) h2
  · -- the element is a quotient of integral polynomials with a denominator of value `1`
    have htV : t ∈ V := (V.valuation_le_one_iff t).1 ht.valuation_eq_one.le
    obtain ⟨P, Q, hP, hQ, hQ1, hxPQ⟩ := ht.exists_eq_div x.2 hx
    have h1 := (residueRel_aeval hr hh htV hP).div hr (residueRel_aeval hr hh htV hQ) hQ1
    rw [← hxPQ, ← hφ hxPQ] at h1
    exact h1.2

/-- An extension of the homomorphism `h : H → B` to a henselian and defectless field that is
embedded in `A` over `H`, such that the extension follows the sort map `r`. -/
structure Extension {A H : Type u} {B : Type*} [Field A] [Field B] [Field H]
    (V : ValuationSubring A) (W : ValuationSubring B) (r : A → B) (i : H →+* A) (h : H →+* B)
    where
  /-- The larger field. -/
  carrier : Type u
  /-- The field operations. -/
  [field : Field carrier]
  /-- The embedding of `H`. -/
  map : H →+* carrier
  /-- The embedding in `A`. -/
  left : carrier →+* A
  /-- The homomorphism that extends `h`. -/
  right : carrier →+* B
  left_comp : left.comp map = i
  right_comp : right.comp map = h
  henselian : HenselianLocalRing (V.comap left)
  isDefectless : (V.comap left).IsDefectless
  follows : Follows V W r left right

attribute [instance] Extension.field

/-- **The extension by one element.** -/
theorem exists_step {A H : Type u} {B : Type*} [Field A] [Field B] [Field H] [Algebra H A]
    [Algebra H B] {V : ValuationSubring A} {W : ValuationSubring B} [HenselianLocalRing V]
    [HenselianLocalRing W] {r : A → B} {t : A} (hr : IsSortMap V W r)
    (hh : Follows V W r (algebraMap H A) (algebraMap H B))
    [HenselianLocalRing (V.comap (algebraMap H A))] (hd : (V.comap (algebraMap H A)).IsDefectless)
    (ht : V.IsValueTranscendental H t ∨ V.IsResidueTranscendental H t) :
    ∃ E : Extension V W r (algebraMap H A) (algebraMap H B), t ∈ E.left.range ∧
      ∀ y : E.carrier, IsAlgebraic H⟮t⟯ (E.left y) ∧
        (y ≠ 0 → ∃ x ∈ H⟮t⟯, V.valuation (E.left y - x) < V.valuation (E.left y)) := by
  obtain ⟨φ, hφ⟩ := exists_follows_adjoin hr hh ht
  let F := H⟮t⟯
  let V₁ := V.comap (algebraMap F A)
  have hφV : W.comap (φ : F →+* B) = V₁ := hφ.comap_eq hr
  let i₁ := henselizationLift (algebraMap F A) (rfl : V.comap (algebraMap F A) = V₁)
  let h₁ := henselizationLift (φ : F →+* B) hφV
  have hi₁ : V.comap i₁ = V₁.henselization := comap_henselizationLift _ _
  have hh₁ : W.comap h₁ = V₁.henselization := comap_henselizationLift _ _
  have hi₁F (x : F) : i₁ (algebraMap F V₁.HenselizationField x) = x :=
    henselizationLift_algebraMap _ _ x
  -- the henselization is an immediate extension
  have happ (y : V₁.HenselizationField) (hy : y ≠ 0) : ∃ x : F,
      V.valuation (i₁ y - x) < V.valuation (i₁ y) := by
    obtain ⟨x, hx⟩ := (isImmediate_henselization V₁).exists_valuation_sub_lt hy
    refine ⟨x, ?_⟩
    rwa [← hi₁, valuation_comap_lt_iff, map_sub, hi₁F] at hx
  have hF : H⟮AdjoinSimple.gen H t⟯ = ⊤ := by
    refine lift_injective F ?_
    rw [lift_adjoin_simple, lift_top]
    rfl
  have hdef : V₁.henselization.IsDefectless := by
    refine hd.henselization (C := H) (F := F) (A := V₁) ?_ hF (ht.imp ?_ ?_)
    · rw [ValuationSubring.comap_comap]
      rfl
    · exact (isValueTranscendental_algebraMap_iff (C := H) (N := F) (N' := A) rfl
        (t := AdjoinSimple.gen H t)).1
    · exact (isResidueTranscendental_algebraMap_iff (C := H) (N := F) (N' := A) rfl
        (t := AdjoinSimple.gen H t)).1
  refine ⟨{
    carrier := V₁.HenselizationField
    map := (algebraMap F _).comp (algebraMap H F)
    left := i₁
    right := h₁
    left_comp := RingHom.ext fun c => hi₁F _
    right_comp := RingHom.ext fun c => ?_
    henselian := hi₁ ▸ inferInstance
    isDefectless := hi₁ ▸ hdef
    follows := ?_ }, ?_, fun y => ⟨?_, fun hy => ?_⟩⟩
  · exact (henselizationLift_algebraMap _ _ _).trans (φ.commutes c)
  · refine Follows.of_forall_exists hr (a := algebraMap F _) ?_ (hh₁.trans hi₁.symm) fun y hy => ?_
    · rw [henselizationLift_comp_algebraMap, henselizationLift_comp_algebraMap]
      exact hφ
    · obtain ⟨x, hx⟩ := happ y hy
      exact ⟨x, by rwa [hi₁F]⟩
  · exact ⟨algebraMap F _ (AdjoinSimple.gen H t), hi₁F _⟩
  · obtain ⟨P, hP0, hP⟩ := Algebra.IsAlgebraic.isAlgebraic (R := F) y
    refine ⟨P, hP0, ?_⟩
    have h1 := congrArg i₁ hP
    rw [aeval_def, hom_eval₂, map_zero, henselizationLift_comp_algebraMap] at h1
    exact h1
  · obtain ⟨x, hx⟩ := happ y hy
    exact ⟨x, x.2, hx⟩

end P0086.Tame
