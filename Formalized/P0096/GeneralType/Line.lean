module

public import Formalized.P0096.GeneralType.Curve
public import Formalized.P0096.GeneralType.Mono

/-!
# P0096: the line is not of general type

Let `t` be transcendental over `F`. There are no regular pluricanonical forms on the line over `F`
except zero. So no extension of `F` of transcendence degree one inside `F(t)` is of general type,
and every extension of general type of `F` inside `F(t)` is equal to `F`.

## Main statements

* `P0096.regForm_line`: the regular forms on the line.
* `P0096.admFor_line`.
-/

@[expose] public section

namespace P0096

open Polynomial

variable {Ω : Type} [Field Ω] {F E : Subfield Ω}

/-- In transcendence degree one every nontrivial valuation ring is a prime divisor. -/
theorem isPrimeDiv_one {V : Subring Ω} (h : IsValRing E V) (hF : ∀ x ∈ F, x ∈ V)
    (hne : ∃ x ∈ E, x ∉ V) : IsPrimeDiv F E 1 V := by
  refine ⟨h, hF, hne, 0, rfl, Fin.elim0, fun i ↦ i.elim0, fun p hp ↦ ?_⟩
  obtain ⟨c, rfl⟩ : ∃ c, p = MvPolynomial.C c := ⟨_, MvPolynomial.eq_C_of_isEmpty p⟩
  have hc : c ≠ 0 := fun h1 ↦ hp (by rw [h1, map_zero])
  rw [MvPolynomial.aeval_C]
  exact ⟨fun h1 ↦ hc (Subtype.ext h1), hF _ (F.inv_mem c.2)⟩

/-- There are no regular pluricanonical forms on the line except zero. -/
theorem regForm_line {t : Ω} (ht : Transcendental F t) {D : Fin 1 → Ω → Ω}
    (hD : Coord F (F ⊔ Subfield.closure {t}) (fun _ ↦ t) D) {m : ℕ} (hm : 0 < m) {g : Ω}
    (hg : RegForm F (F ⊔ Subfield.closure {t}) D m g) : g = 0 := by
  let E := F ⊔ Subfield.closure {t}
  have htE : t ∈ E := mem_sup_closure rfl
  have hDt : D 0 t = 1 := by simpa using hD.dual 0 0
  have hjac : ∀ u : Fin 1 → Ω, jac D u = D 0 (u 0) := fun u ↦ by
    rw [jac, Matrix.det_fin_one]
    rfl
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact ht (isAlgebraic_zero)
  -- the form is a polynomial
  have h1 : ∀ V, IsValRing E V → (F : Set Ω) ∪ {t} ⊆ V → g ∈ V := by
    intro V hV hFV
    have hF : ∀ x ∈ F, x ∈ V := fun x hx ↦ hFV (Or.inl hx)
    by_cases hne : ∃ x ∈ E, x ∉ V
    · obtain ⟨h, hh, u, hu, hgu⟩ := hg.2 V (isPrimeDiv_one hV hF hne)
      rw [hgu, hjac]
      refine V.mul_mem hh (V.pow_mem (hV.stable_line ht hF (hFV (Or.inr rfl)) (hD.der 0)
        (fun x hx ↦ ?_) ?_ _ (hu 0)) m)
      · rw [(hD.der 0).const x hx]
        exact V.zero_mem
      · rw [hDt]
        exact V.one_mem
    · push Not at hne
      exact hne g hg.1
  obtain ⟨P, hP⟩ := exists_polynomial_of_isIntegral ht hg.1 (isIntegral_of_forall
    (E := E) (S := (F : Set Ω) ∪ {t}) (B := (Algebra.adjoin F {t}).toSubring) (by
      rintro x (hx | rfl)
      · exact (le_sup_left : F ≤ E) hx
      · exact htE) (by
      rintro x (hx | rfl)
      · exact (Algebra.adjoin F {t}).algebraMap_mem ⟨x, hx⟩
      · exact Algebra.subset_adjoin rfl) hg.1 h1)
  by_contra hg0
  have hP0 : P ≠ 0 := by
    rintro rfl
    exact hg0 (by rw [← hP, map_zero])
  -- the point at infinity
  obtain ⟨V, hV, hF, htV⟩ : ∃ V, IsValRing E V ∧ (∀ x ∈ F, x ∈ V) ∧ t ∉ V := by
    by_contra h2
    push Not at h2
    have h3 : IsIntegral F.toSubring t := isIntegral_of_forall (E := E) (S := (F : Set Ω))
      (fun x hx ↦ (le_sup_left : F ≤ E) hx) (fun x hx ↦ hx) htE fun W hW hFW ↦ h2 W hW hFW
    obtain ⟨p, hp, hpt⟩ := h3
    exact ht ⟨p, hp.ne_zero, hpt⟩
  have hsV : t⁻¹ ∈ V := (hV.total t htE).resolve_left htV
  have hs : Transcendental F t⁻¹ := fun h2 ↦ ht (by simpa using h2.inv)
  have hE : E = F ⊔ Subfield.closure {t⁻¹} := by
    refine le_antisymm (sup_closure_le.2 ⟨le_sup_left, Set.singleton_subset_iff.2 ?_⟩)
      (sup_closure_le.2 ⟨le_sup_left, Set.singleton_subset_iff.2 (E.inv_mem htE)⟩)
    have h2 : t⁻¹ ∈ F ⊔ Subfield.closure {t⁻¹} := mem_sup_closure rfl
    have h3 := (F ⊔ Subfield.closure {t⁻¹}).inv_mem h2
    rwa [inv_inv] at h3
  obtain ⟨h, hh, u, hu, hgu⟩ := hg.2 V (isPrimeDiv_one hV hF ⟨t, htE, htV⟩)
  have hder : IsDer F E fun x ↦ -t ^ 2 * D 0 x := (hD.der 0).smul _
  have hstab : -t ^ 2 * D 0 (u 0) ∈ V := by
    rw [hE] at hder
    have hV' : IsValRing (F ⊔ Subfield.closure {t⁻¹}) V := hE ▸ hV
    refine hV'.stable_line hs hF hsV hder (fun x hx ↦ ?_) ?_ _ (hu 0)
    · rw [(hD.der 0).const x hx, mul_zero]
      exact V.zero_mem
    · rw [(hD.der 0).inv htE ht0, hDt]
      have h2 : -t ^ 2 * -(1 / t ^ 2) = 1 := by field_simp
      rw [h2]
      exact V.one_mem
  -- the form has a zero at infinity
  have hgt : g * t ∈ V := by
    have h2 : g * t = h * (-(-t ^ 2 * D 0 (u 0))) ^ m * t⁻¹ ^ (2 * m - 1) := by
      have h3 : t⁻¹ ^ (2 * m) = t⁻¹ ^ (2 * m - 1) * t⁻¹ := by
        rw [← pow_succ]
        congr 1
        omega
      have h4 : t ^ (2 * m) * t⁻¹ ^ (2 * m) = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ ht0, one_pow]
      have h5 : -(-t ^ 2 * D 0 (u 0)) = t ^ 2 * D 0 (u 0) := by ring
      have h6 : t ^ (2 * m) * t⁻¹ ^ (2 * m - 1) = t := by
        rw [h3, ← mul_assoc] at h4
        have h7 := congrArg (· * t) h4
        simp only [one_mul, mul_assoc, inv_mul_cancel₀ ht0, mul_one] at h7
        exact h7
      rw [hgu, hjac, h5, mul_pow, ← pow_mul]
      linear_combination (-(h * D 0 (u 0) ^ m)) * h6
    rw [h2]
    exact V.mul_mem (V.mul_mem hh (V.pow_mem (V.neg_mem hstab) m)) (V.pow_mem hsV _)
  -- a polynomial does not have a zero at infinity
  refine htV ?_
  have hc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hP0
  have hc' : (P.leadingCoeff : Ω) ≠ 0 := fun h2 ↦ hc (Subtype.ext h2)
  set n := P.natDegree with hn
  have hpow : ∀ i < n, t ^ i * t * t⁻¹ ^ n = t⁻¹ ^ (n - 1 - i) := by
    intro i hi
    have h2 : t⁻¹ ^ n = t⁻¹ ^ (i + 1) * t⁻¹ ^ (n - 1 - i) := by
      rw [← pow_add]
      congr 1
      omega
    rw [h2, ← mul_assoc, ← pow_succ, ← mul_pow, mul_inv_cancel₀ ht0, one_pow, one_mul]
  have h2 : g * t * t⁻¹ ^ n =
      P.leadingCoeff * t + ∑ i ∈ Finset.range n, (P.coeff i : Ω) * t⁻¹ ^ (n - 1 - i) := by
    rw [← hP, aeval_eq_sum_range, Finset.sum_range_succ, add_mul, add_mul, Finset.sum_mul,
      Finset.sum_mul, add_comm]
    congr 1
    · change (P.leadingCoeff : Ω) * t ^ n * t * t⁻¹ ^ n = P.leadingCoeff * t
      have h3 : t ^ n * t⁻¹ ^ n = 1 := by rw [← mul_pow, mul_inv_cancel₀ ht0, one_pow]
      linear_combination (P.leadingCoeff * t : Ω) * h3
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      change (P.coeff i : Ω) * t ^ i * t * t⁻¹ ^ n = P.coeff i * t⁻¹ ^ (n - 1 - i)
      rw [← hpow i (Finset.mem_range.1 hi)]
      ring
  have h3 : t = (P.leadingCoeff : Ω)⁻¹ *
      (g * t * t⁻¹ ^ n - ∑ i ∈ Finset.range n, (P.coeff i : Ω) * t⁻¹ ^ (n - 1 - i)) := by
    rw [h2, add_sub_cancel_right, ← mul_assoc, inv_mul_cancel₀ hc', one_mul]
  rw [h3]
  exact V.mul_mem (hF _ (F.inv_mem (Subtype.prop _))) (V.sub_mem (V.mul_mem hgt (V.pow_mem hsV n))
    (V.sum_mem fun i _ ↦ V.mul_mem (hF _ (Subtype.prop _)) (V.pow_mem hsV _)))

/-- Every extension of general type of `F` inside `F(t)` is equal to `F`. -/
theorem admFor_line [CharZero Ω] (F : Subfield Ω) (t : Ω) (ht : Transcendental F t) :
    AdmFor IsGeneralType F (F ⊔ Subfield.closure {t}) := by
  refine ⟨le_sup_left, fun E hE hG ↦ ?_⟩
  have hrange : Set.range (fun _ : Fin 1 ↦ t) = {t} := Set.range_const
  have hti : AlgebraicIndependent F fun _ : Fin 1 ↦ t := algebraicIndependent_unique_type_iff.2 ht
  have hEalg : ∀ x ∈ E, IsAlgebraic ↥(F ⊔ Subfield.closure (Set.range fun _ : Fin 1 ↦ t)) x := by
    intro x hx
    rw [hrange]
    exact isAlgebraic_algebraMap (⟨x, hE hx⟩ : ↥(F ⊔ Subfield.closure {t}))
  -- the extension is algebraic
  have halg : ∀ x ∈ E, IsAlgebraic F x := by
    obtain ⟨-, d, x, δ, hC, m, hm, h1⟩ := hG
    have hd : d ≤ 1 := card_le_of_isAlgebraic hC.algebraicIndependent fun i ↦ hEalg _ (hC.mem i)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hd with rfl | rfl
    · intro y hy
      have h2 := hC.alg y hy
      rwa [Set.range_eq_empty, Subfield.closure_empty, sup_bot_eq] at h2
    · obtain ⟨D, hD⟩ := exists_coord (F := F) (E := F ⊔ Subfield.closure {t}) le_sup_left
        (t := fun _ : Fin 1 ↦ t) (fun _ ↦ mem_sup_closure rfl) hti fun y hy ↦ by
          rw [hrange]
          exact isAlgebraic_algebraMap (⟨y, hy⟩ : ↥(F ⊔ Subfield.closure {t}))
      obtain ⟨δ', hC'⟩ := exists_coord (F := F) (E := F ⊔ Subfield.closure {t}) le_sup_left
        (fun i ↦ hE (hC.mem i)) hC.algebraicIndependent fun y hy ↦
          isAlgebraic_of_independent hC.algebraicIndependent (fun i ↦ hEalg _ (hC.mem i)) (by
            rw [hrange]
            exact isAlgebraic_algebraMap (⟨y, hy⟩ : ↥(F ⊔ Subfield.closure {t})))
      have h2 : ∀ g, RegForm F E δ m g → g = 0 := by
        intro g hg
        have h3 := regForm_line ht hD hm ((hg.pullback hC hC' le_rfl hE).change hC' hD)
        exact (mul_eq_zero.1 h3).resolve_right (pow_ne_zero m (hC'.jac_ne_zero hD))
      intro y hy
      refine isAlgebraic_mono (sup_closure_le.2 ⟨le_rfl, ?_⟩) (h1 y hy)
      rintro _ ⟨g, g', -, hg', h0, -⟩
      exact absurd (h2 g' hg') h0
  have hFE : F ≤ E := by
    obtain ⟨-, d, x, δ, hC, -⟩ := hG
    exact hC.le
  have h1 := linDisj_of_algebraicIndependent hFE (algebraicIndependent_of_isAlgebraic halg hti)
  rw [hrange] at h1
  exact fun x hx ↦ h1.mem_of_mem (hE hx) hx

end P0096
