module

public import Formalized.P0102.Slow.Limit
public import Formalized.P0102.PropertyU.Reembed.Assembly

/-!
# The new tuple for one degree, with a given bound for the defect

This is `P0102.Reembed.exists_tuple` with two changes. The bound for the defect in the rank
`r_n = dim W_n` is a hypothesis, so that condition (S) is not needed. And the lower bound for the
arithmetic Hilbert function of the new tuple `p` holds for all large degrees: it holds for the
degrees `l = j q + 1`, and the arithmetic Hilbert function is monotone.

* `P0102.Slow.exists_tuple`: let the defect in the rank `r_n` be at most `c₀`, let `σ ≥ 0`, and
  let `y = h_n - r_n σ - (c₀ + ρ log (r_n !) + 1) > 0`. Then there is an embedding tuple `p` below
  `a ^ ⊗(n + N)` with `ℓ(p) ≤ (n + N) ℓ(a) - σ + 2 + ρ log r_n` and `h_p(l) ≥ y' l ^ N` for every
  `y' < y` and all large `l`.
-/

@[expose] public noncomputable section

open Filter

universe w

namespace P0102.Slow

open Reembed

variable {e : ℝ} {K : Type w} [Field K] [IsAlgClosed K] (H : GVFHeight e K)
  (hpos : ∃ x, 0 < H.ht x) (hfin : ∀ r : ℕ, 1 ≤ r → ∃ c, H.DefectLE r c) (R : Type w)
  [CommRing R] [IsDomain R] [Algebra K R] [Algebra.FiniteType K R]
  (ℓ : GVFHeight e (FractionRing R))
  (hℓ : ∀ {n : ℕ} (x : Fin n → K), ℓ.toFun (algebraMap K (FractionRing R) ∘ x) = H.toFun x)
  {ι : Type*} [Finite ι]

include hpos hfin hℓ in
/-- The new tuple of the re-embedding lemma for the degree `n`, the shift `σ` and a bound `c₀` for
the defect in the rank `dim W_n`. -/
theorem exists_tuple {a : ι → FractionRing R} (ha : IsEmb K a) (n : ℕ) {c₀ : ℝ}
    (hΔ : H.DefectLE (secRank K a n) c₀) {σ : ℝ} (hσ : 0 ≤ σ)
    (hy : 0 < secHeight H a n - secRank K a n * σ -
      (c₀ + H.rho * Real.log (secRank K a n).factorial + 1)) :
    ∃ (m : ℕ) (p : Fin m → FractionRing R), IsEmb K p ∧
      Below K p (tpow a (n + (dimF K (FractionRing R) + 1))) ∧
      ℓ.height p ≤ ((n + (dimF K (FractionRing R) + 1) : ℕ) : ℝ) * ℓ.height a - σ + 2 +
        H.rho * Real.log (secRank K a n) ∧
      ∀ y' : ℝ, y' < secHeight H a n - secRank K a n * σ -
          (c₀ + H.rho * Real.log (secRank K a n).factorial + 1) →
        ∀ᶠ l : ℕ in atTop, y' * (l : ℝ) ^ (dimF K (FractionRing R) + 1) ≤ secHeight H p l := by
  classical
  obtain ⟨i₀⟩ := ha.1
  set d := dimF K (FractionRing R) with hd
  obtain ⟨j, g, γ, lam, hg, hgW, hγ, hlam, hanti, hsum, hht⟩ :=
    Reembed.exists_sections H hpos hfin ℓ hℓ (ha.2.1 i₀) n hΔ hσ one_pos
  have hj : 0 < j := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp at hsum
      linarith
    · exact hj
  have : Nonempty (Fin j × Fin 2) := ⟨(⟨0, hj⟩, 0)⟩
  have hQ : ∀ q, pairTuple g γ lam q ≠ 0 := fun q =>
    smul_ne_zero (mul_ne_zero (hlam q.1) (pow_ne_zero _ (hγ q.1))) (hg.ne_zero q.1)
  have hA : IsEmb K (tpow a (d + 1)) := ha.tpow (Nat.succ_pos d)
  set p₀ := tmul (tpow a (d + 1)) (pairTuple g γ lam) with hp₀
  have hemb : IsEmb K p₀ := hA.tmul hQ
  have hbelow : Below K p₀ (tpow a (n + (d + 1))) := by
    refine below_tpow_of_mem_W (by omega) fun q => ?_
    have h1 : tpow a (d + 1) q.1 ∈ W K a (d + 1) := Submodule.subset_span ⟨q.1, rfl⟩
    have h2 : pairTuple g γ lam q.2 ∈ W K a n := Submodule.smul_mem _ _ (hgW q.2.1)
    rw [add_comm n]
    exact mul_mem_W h1 h2
  have hheight : ℓ.height p₀ ≤ ((n + (d + 1) : ℕ) : ℝ) * ℓ.height a - σ + 2 +
      H.rho * Real.log (secRank K a n) := by
    have ha0 : a ≠ 0 := fun h => ha.2.1 i₀ (by rw [h]; rfl)
    have h1 : ℓ.height p₀ = ℓ.height (tpow a (d + 1)) + ℓ.height (pairTuple g γ lam) :=
      ℓ.height_prod (fun h => hA.2.1 (fun _ => i₀) (by rw [h]; rfl))
        (fun h => hQ (⟨0, hj⟩, 0) (by rw [h]; rfl))
    have h2 : ℓ.height (tpow a (d + 1)) = ((d + 1 : ℕ) : ℝ) * ℓ.height a :=
      ℓ.height_prod_pi ha0 (d + 1)
    have h3 := hht hj
    push_cast
    push_cast at h2
    linarith
  -- the lower bound for all large degrees
  obtain ⟨q, hq, hdim⟩ := exists_le_finrank_pow_mul R ha
  obtain ⟨i₁⟩ := hemb.1
  have hev (y' : ℝ) (hy' : y' < ∑ i, H.ht (γ i)) :
      ∀ᶠ l : ℕ in atTop, y' * (l : ℝ) ^ (d + 1) ≤ secHeight H p₀ l := by
    have key := eventually_mul_pow_le (u := secHeight H p₀) (fun l => secHeight_nonneg H p₀ l)
      (fun l l' _ hll' => secHeight_mono H (hemb.2.1 i₁) hll') one_pos hq (D := d + 1)
      (c := ∑ i, H.ht (γ i)) (fun k => by
        have h0 : 0 < k * q + 1 := Nat.succ_pos _
        have h1 : (k * q + 1).Coprime q :=
          (Nat.coprime_mul_right_add_left 1 q k).2 (Nat.coprime_one_left q)
        have h2 := mul_sum_ht_le_secHeight H (l := k * q + 1) (tpow a (d + 1)) hg hγ hlam hanti
          fun V _ => by
            rw [W_tpow]
            exact hdim _ h0 h1 V
        rw [one_mul]
        refine le_trans (le_of_eq ?_) h2
        push_cast
        ring) hy'
    filter_upwards [key] with l hl
    simpa using hl
  let τ := (Fin (d + 1) → ι) × (Fin j × Fin 2)
  let σe : Fin (Nat.card τ) ≃ τ := (Finite.equivFin τ).symm
  refine ⟨Nat.card τ, p₀ ∘ σe, isEmb_comp_equiv hemb σe, below_comp_equiv hbelow σe, ?_, ?_⟩
  · rw [ℓ.height_comp_equiv]
    exact hheight
  · intro y' hy'
    refine (hev y' (hy'.trans_le hsum)).mono fun l hl => ?_
    rw [secHeight_comp_equiv]
    exact hl

end P0102.Slow
