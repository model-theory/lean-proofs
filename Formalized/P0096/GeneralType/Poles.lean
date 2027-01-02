module

public import Formalized.P0096.GeneralType.Curve
public import Formalized.P0096.GeneralType.Gauss
public import Formalized.P0096.GeneralType.Span
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# P0096: regular forms and transcendental extensions of the base field

Let `l` be transcendental over `E`. We show that the regular forms on `E(l)` over `F(l)` are linear
combinations of regular forms on `E` over `F` with coefficients in `F(l)`.

Let the form with the coefficient `p(l) / q(l)` be regular, where the polynomials `p` and `q` over
`E` have no common divisor, and let `r` be an irreducible divisor of `q`. If `r` does not divide a
nonzero polynomial over `F`, then the localization of `E[l]` at `r` is the local ring of a prime
divisor of `E(l)` over `F(l)`. It contains `E`, and so `p(l) / q(l)` belongs to it. This is a
contradiction. So `q` divides a nonzero polynomial over `F`, and up to a constant in `F(l)` the form
is a polynomial in `l`. By `P0096.regForm_coeff` the coefficients of this polynomial are regular.

## Main statements

* `P0096.exists_dvd_map`: the statement on the poles.
* `P0096.regForm_transcendental`.
-/

@[expose] public section

namespace P0096

open Polynomial

variable {Ω : Type} [Field Ω] {F E : Subfield Ω} {l : Ω}

theorem RegForm.smul {d : ℕ} {δ : Fin d → Ω → Ω} {m : ℕ} {g : Ω} (hg : RegForm F E δ m g)
    (hF : F ≤ E) {c : Ω} (hc : c ∈ F) : RegForm F E δ m (c * g) := by
  refine ⟨E.mul_mem (hF hc) hg.1, fun V hV ↦ ?_⟩
  obtain ⟨h, hh, u, hu, hgu⟩ := hg.2 V hV
  exact ⟨c * h, V.mul_mem (hV.const c hc) hh, u, hu, by rw [hgu, mul_assoc]⟩

/-- A valuation ring of `E(l)` in which the value of an irreducible polynomial is not a unit. -/
theorem exists_valRing_of_irreducible (hl : Transcendental E l) {r : E[X]} (hr : Irreducible r) :
    ∃ V, IsValRing (E ⊔ Subfield.closure {l}) V ∧ (∀ x ∈ E, x ∈ V) ∧ l ∈ V ∧
      (aeval l r)⁻¹ ∉ V := by
  by_contra h
  push Not at h
  let K := E ⊔ Subfield.closure {l}
  have hrK : (aeval l r)⁻¹ ∈ K := K.inv_mem (aeval_mem_sup r)
  obtain ⟨q, hq⟩ := exists_polynomial_of_isIntegral hl hrK (isIntegral_of_forall
    (E := K) (S := (E : Set Ω) ∪ {l}) (B := (Algebra.adjoin E {l}).toSubring) (by
      rintro x (hx | rfl)
      · exact (le_sup_left : E ≤ K) hx
      · exact mem_sup_closure rfl) (by
      rintro x (hx | rfl)
      · exact (Algebra.adjoin E {l}).algebraMap_mem ⟨x, hx⟩
      · exact Algebra.subset_adjoin rfl) hrK fun V hV hEV ↦
        h V hV (fun x hx ↦ hEV (Or.inl hx)) (hEV (Or.inr rfl)))
  have h0 : aeval l r ≠ 0 := fun h1 ↦
    hr.ne_zero ((injective_iff_map_eq_zero _).1 (transcendental_iff_injective.1 hl) r h1)
  refine hr.not_isUnit (IsUnit.of_mul_eq_one q ((transcendental_iff_injective.1 hl) ?_))
  rw [map_mul, hq, mul_inv_cancel₀ h0, map_one]

/-- The value of a polynomial that is coprime to a polynomial whose value is not a unit. -/
theorem inv_aeval_mem {K : Subfield Ω} {V : Subring Ω} (hV : IsValRing K V) (hE : ∀ x ∈ E, x ∈ V)
    (hlV : l ∈ V) {r a : E[X]} (hr : (aeval l r)⁻¹ ∉ V) (ha : IsCoprime a r) :
    aeval l a ≠ 0 ∧ (aeval l a)⁻¹ ∈ V := by
  obtain ⟨κ, _, ρ, hρ⟩ := hV.exists_residue
  have hpV : ∀ p : E[X], aeval l p ∈ V := by
    intro p
    rw [aeval_eq_sum_range]
    exact V.sum_mem fun i _ ↦ V.mul_mem (hE _ (p.coeff i).2) (V.pow_mem hlV i)
  obtain ⟨u, v, huv⟩ := ha
  have h1 : (⟨_, hpV u⟩ * ⟨_, hpV a⟩ + ⟨_, hpV v⟩ * ⟨_, hpV r⟩ : V) = 1 := by
    refine Subtype.ext ?_
    have h2 := congrArg (aeval l) huv
    rw [map_add, map_mul, map_mul, map_one] at h2
    exact h2
  have h2 : ρ ⟨_, hpV r⟩ = 0 := (hρ _).2 (Or.inr hr)
  have h3 : ρ ⟨_, hpV a⟩ ≠ 0 := by
    intro h4
    have h5 := congrArg ρ h1
    rw [map_add, map_mul, map_mul, h4, h2, mul_zero, mul_zero, add_zero, map_one] at h5
    exact zero_ne_one h5
  have h4 := (hρ _).not.1 h3
  push Not at h4
  exact h4

section Poles

variable [CharZero Ω] {L : Subfield Ω} (hL : L = F ⊔ Subfield.closure {l})
  (hl : Transcendental E l) {d : ℕ} {t : Fin d → Ω} {δ δ' : Fin d → Ω → Ω} (hC : Coord F E t δ)
  (hC' : Coord L (L ⊔ E) t δ')

omit [CharZero Ω] in
include hL hC in
theorem sup_eq : L ⊔ E = E ⊔ Subfield.closure {l} := by
  rw [hL, sup_assoc, sup_comm (Subfield.closure {l}), ← sup_assoc, sup_eq_right.2 hC.le]

include hL hC hC' in
/-- A valuation ring of `E(l)` over `E` in which all nonzero polynomials over `F` are units is a
prime divisor over `F(l)`. -/
theorem isPrimeDiv_of_le {V : Subring Ω} (hV : IsValRing (L ⊔ E) V) (hE : ∀ x ∈ E, x ∈ V)
    (hLV : ∀ x ∈ L, x ∈ V) (hne : ∃ x ∈ L ⊔ E, x ∉ V) : IsPrimeDiv L (L ⊔ E) d V := by
  refine ⟨hV, hLV, hne, ?_⟩
  rcases d with _ | n
  · obtain ⟨x, hx, hxV⟩ := hne
    refine absurd (hV.mem_of_isIntegral (B := L.toSubring) hLV hx ?_) hxV
    have h1 := hC'.alg x hx
    rw [Set.range_eq_empty, Subfield.closure_empty, sup_bot_eq] at h1
    exact h1.isIntegral
  refine ⟨n, rfl, ?_⟩
  obtain ⟨κ, _, ρ, hρ⟩ := hV.exists_residue
  have hlV : l ∈ V := hLV l (hL ▸ mem_sup_closure rfl)
  have hFV : ∀ x ∈ F, x ∈ V := fun x hx ↦ hE x (hC.le hx)
  have hrange : Set.range (fun _ : Fin 1 ↦ l) = {l} := Set.range_const
  -- the residues of `t`
  let t' : Fin (n + 1) → V := fun i ↦ ⟨t i, hE _ (hC.mem i)⟩
  have h1 : AlgebraicIndependent (resF hρ F) fun i ↦ ρ (t' i) := (resInd_iff hρ hFV t').1 (by
    refine ⟨fun i ↦ hE _ (hC.mem i), fun p hp ↦ ⟨fun h2 ↦ ?_, ?_⟩⟩
    · exact hp (algebraicIndependent_iff.1 hC.algebraicIndependent p h2)
    · exact hE _ (E.inv_mem (aeval_mem hC.le hC.mem p)))
  have h2 : rk (resF hρ F) (resF hρ L) ≤ 1 := by
    have h3 : resF hρ L ≤ resF hρ F ⊔ Subfield.closure (Set.range fun _ : Fin 1 ↦ ρ ⟨l, hlV⟩) := by
      have h4 := resF_closure_le hρ (F := F) (l := fun _ : Fin 1 ↦ l) (fun _ ↦ hlV) (by
        rw [hrange, ← hL]
        exact hLV)
      rw [hrange, ← hL] at h4
      exact h4
    refine (rk_le_of_isAlgebraic (Y := Set.range fun _ : Fin 1 ↦ ρ ⟨l, hlV⟩) fun x hx ↦
      isAlgebraic_algebraMap (⟨x, h3 hx⟩ : ↥(resF hρ F ⊔ Subfield.closure _))).trans ?_
    refine (rk_le_encard _ _).trans ?_
    rw [Set.range_const, Set.encard_singleton]
  have h3 : ((n + 1 : ℕ) : ℕ∞) ≤ 1 + rk (resF hρ L) (resF hρ E) := by
    rw [← rk_range h1]
    refine (rk_mono _ ?_).trans ((rk_union_le_tower _ (resF hρ L) (resF hρ E)).trans (by gcongr))
    rintro _ ⟨i, rfl⟩
    exact Or.inr ⟨t' i, hC.mem i, rfl⟩
  have h4 : (n : ℕ∞) ≤ rk (resF hρ L) (resF hρ E) := by
    push_cast at h3
    rw [add_comm] at h3
    exact (ENat.add_le_add_iff_left ENat.one_ne_top).1 h3
  obtain ⟨x, hx, hxi⟩ := exists_of_le_rk h4
  choose w hwE hw using fun i ↦ (mem_resF hρ).1 (hx i)
  refine ⟨fun i ↦ w i, (resInd_iff hρ hLV w).2 ?_⟩
  convert hxi using 1
  funext i
  exact hw i

include hL hl hC hC' in
/-- An irreducible divisor of the denominator of a regular form divides a nonzero polynomial over
`F`. -/
theorem exists_dvd_map_of_irreducible {m : ℕ} {g : Ω} (hg : RegForm L (L ⊔ E) δ' m g) {p q : E[X]}
    (hpq : IsCoprime p q) (hq : g * aeval l q = aeval l p) {r : E[X]} (hr : Irreducible r)
    (hrq : r ∣ q) : ∃ R : F[X], R ≠ 0 ∧ r ∣ R.map (Subfield.inclusion hC.le) := by
  by_contra h
  push Not at h
  have hK := sup_eq hL hC
  obtain ⟨V, hV, hE, hlV, hrV⟩ := exists_valRing_of_irreducible hl hr
  have hpV : ∀ p : E[X], aeval l p ∈ V := by
    intro p
    rw [aeval_eq_sum_range]
    exact V.sum_mem fun i _ ↦ V.mul_mem (hE _ (p.coeff i).2) (V.pow_mem hlV i)
  have hunit : ∀ {a : E[X]}, IsCoprime a r → aeval l a ≠ 0 ∧ (aeval l a)⁻¹ ∈ V := fun ha ↦
    inv_aeval_mem hV hE hlV hrV ha
  have hmap : ∀ R : F[X], aeval l (R.map (Subfield.inclusion hC.le)) = aeval l R := by
    intro R
    rw [aeval_def, eval₂_map]
    rfl
  -- the field `L` lies in `V`
  have hLV : ∀ x ∈ L, x ∈ V := by
    intro x hx
    rw [hL] at hx
    obtain ⟨A, B, hB, hxB, -⟩ := exists_fraction hx
    have hB0 : B ≠ 0 := by
      rintro rfl
      exact hB (map_zero _)
    have h1 := hunit ((hr.coprime_iff_not_dvd.2 (h B hB0)).symm)
    rw [hmap] at h1
    rw [eq_div_of_mul_eq hB hxB, div_eq_mul_inv, ← hmap A]
    exact V.mul_mem (hpV _) h1.2
  have hV' : IsValRing (L ⊔ E) V := by
    rw [hK]
    exact hV
  have hrK : (aeval l r)⁻¹ ∈ L ⊔ E := by
    rw [hK]
    exact Subfield.inv_mem _ (aeval_mem_sup r)
  obtain ⟨a, ha, u, hu, hgu⟩ := hg.2 V
    (isPrimeDiv_of_le hL hC hC' hV' hE hLV ⟨_, hrK, hrV⟩)
  have hlL : l ∈ L := hL ▸ mem_sup_closure rfl
  have hstab : ∀ i, ∀ v ∈ V, δ' i v ∈ V := by
    intro i
    have hder := hC'.der i
    rw [hK] at hder
    refine hV.stable_line hl hE hlV hder (fun x hx ↦ ?_) ?_
    · have hFL : F ≤ L := hL ▸ le_sup_left
      rw [hC.eqOn hC' hFL le_sup_right i hx]
      exact hE _ (hC.maps i x hx)
    · rw [(hC'.der i).const l hlL]
      exact V.zero_mem
  have hgV : g ∈ V := by
    rw [hgu]
    exact V.mul_mem ha (V.pow_mem (jac_mem fun i j ↦ hstab i _ (hu j)) m)
  -- the numerator is a unit
  obtain ⟨q', rfl⟩ := hrq
  obtain ⟨hp0, hpi⟩ := hunit (hpq.of_mul_right_left)
  have hr0 : aeval l r ≠ 0 := by
    intro h1
    rw [h1, inv_zero] at hrV
    exact hrV V.zero_mem
  refine hrV ?_
  have h1 : (aeval l r)⁻¹ = g * aeval l q' * (aeval l p)⁻¹ := by
    rw [map_mul] at hq
    rw [eq_mul_inv_iff_mul_eq₀ hp0, ← hq]
    field_simp
  rw [h1]
  exact V.mul_mem (V.mul_mem hgV (hpV q')) hpi

/-- A polynomial all of whose irreducible divisors divide nonzero polynomials over `F` divides a
nonzero polynomial over `F`. -/
theorem exists_dvd_map {K K' : Type*} [Field K] [Field K'] (j : K →+* K') (q : K'[X])
    (hq0 : q ≠ 0) (h : ∀ r : K'[X], Irreducible r → r ∣ q → ∃ R : K[X], R ≠ 0 ∧ r ∣ R.map j) :
    ∃ R : K[X], R ≠ 0 ∧ q ∣ R.map j := by
  induction q using WfDvdMonoid.induction_on_irreducible with
  | zero => exact absurd rfl hq0
  | unit u hu => exact ⟨1, one_ne_zero, hu.dvd⟩
  | mul a i ha hi ih =>
    obtain ⟨R₁, hR₁, h1⟩ := ih ha fun r hr hra ↦ h r hr (dvd_mul_of_dvd_right hra i)
    obtain ⟨R₂, hR₂, h2⟩ := h i hi (dvd_mul_right i a)
    exact ⟨R₂ * R₁, mul_ne_zero hR₂ hR₁, by rw [Polynomial.map_mul]; exact mul_dvd_mul h2 h1⟩

include hL hl hC hC' in
/-- The regular forms on `E(l)` over `F(l)` are linear combinations of regular forms on `E` over `F`
with coefficients in `F(l)`. -/
theorem regForm_transcendental (hfg : ∃ S : Finset Ω, E = F ⊔ Subfield.closure S) {m : ℕ} {g : Ω}
    (hg : RegForm L (L ⊔ E) δ' m g) : IsComb F E L δ m g := by
  classical
  have hK := sup_eq hL hC
  have hlL : l ∈ L := hL ▸ mem_sup_closure rfl
  have hFL : F ≤ L := hL ▸ le_sup_left
  have hgK := hg.1
  rw [hK] at hgK
  obtain ⟨p, q, hq, hgq, hpq⟩ := exists_fraction hgK
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact hq (map_zero _)
  obtain ⟨R, hR0, q', hq'⟩ := exists_dvd_map (Subfield.inclusion hC.le) q hq0 fun r hr hrq ↦
    exists_dvd_map_of_irreducible hL hl hC hC' hg hpq hgq hr hrq
  have hmap : aeval l (R.map (Subfield.inclusion hC.le)) = aeval l R := by
    rw [aeval_def, eval₂_map]
    rfl
  have hRL : aeval l R ∈ L := hL ▸ aeval_mem_sup R
  have hR : aeval l R ≠ 0 := by
    have h1 : Transcendental F l := fun h2 ↦ hl (isAlgebraic_mono hC.le h2)
    exact fun h2 ↦ hR0 ((injective_iff_map_eq_zero _).1 (transcendental_iff_injective.1 h1) R h2)
  -- the form is a polynomial up to a constant
  have hP : aeval l R * g = aeval l (q' * p) := by
    rw [← hmap, hq', map_mul, map_mul, ← hgq]
    ring
  let P : MvPolynomial (Fin 1) E :=
    ∑ j ∈ (q' * p).support, MvPolynomial.monomial (Finsupp.single 0 j) ((q' * p).coeff j)
  have hPe : MvPolynomial.aeval (fun _ : Fin 1 ↦ l) P = aeval l R * g := by
    rw [hP, map_sum, aeval_def, eval₂_eq_sum, Polynomial.sum_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_single_index (h := fun _ k ↦ l ^ k) (pow_zero _)]
  have hPc : ∀ j, P.coeff (Finsupp.single 0 j) = (q' * p).coeff j := by
    intro j
    simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single j]
    · rw [ite_eq_left rfl]
    · intro i _ hij
      exact ite_eq_right fun h1 ↦ hij (Finsupp.single_injective (0 : Fin 1) h1).symm
    · intro h1
      rw [ite_eq_left rfl]
      exact notMem_support_iff.1 h1
  have hrange : Set.range (fun _ : Fin 1 ↦ l) = {l} := Set.range_const
  have hreg : ∀ j, RegForm F E δ m ((q' * p).coeff j) := by
    intro j
    rw [← hPc]
    have h1 := hg.smul le_sup_left hRL
    rw [← hPe] at h1
    rw [hK, hL] at h1 hC'
    refine regForm_coeff hC hfg (l := fun _ : Fin 1 ↦ l)
      (algebraicIndependent_unique_type_iff.2 hl) (δ' := δ') ?_ ?_ _
    · rw [hrange]
      exact hC'
    · rw [hrange]
      exact h1
  refine ⟨(q' * p).natDegree + 1, fun j ↦ l ^ (j : ℕ) * (aeval l R)⁻¹,
    fun j ↦ ((q' * p).coeff j : Ω), fun j ↦ L.mul_mem (L.pow_mem hlL _) (L.inv_mem hRL),
    fun j ↦ hreg j, ?_⟩
  have h1 : g = (aeval l R)⁻¹ * aeval l (q' * p) := by
    rw [← hP, ← mul_assoc, inv_mul_cancel₀ hR, one_mul]
  rw [h1, aeval_eq_sum_range (p := q' * p), Finset.sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Algebra.smul_def]
  change (aeval l R)⁻¹ * (((q' * p).coeff j : Ω) * l ^ (j : ℕ)) = _
  ring

end Poles

end P0096
