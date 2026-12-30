module

public import Formalized.P0102.PropertyU.Reembed.Powers

/-!
# The new tuple for one degree

Let `K` be an algebraically closed field with a height `H`, with condition (S) and with an
element of positive height, `F` the field of fractions of a finitely generated `K`-algebra
without zero divisors, of transcendence degree `d`, `N = d + 1`, `ℓ` a height on `F` that
extends `H`, and `a` an embedding tuple with the Hilbert function `r_n` and the arithmetic
Hilbert function `h_n`.

* `P0102.Reembed.exists_tuple`: there is a constant `C` such that for every `n` and every `σ ≥ 0`
  with
  `y = h_n - r_n σ - (C r_n log (r_n + 1) + 1) > 0` there is an embedding tuple `p` below
  `a ^ ⊗(n + N)` with `ℓ(p) ≤ (n + N) ℓ(a) - σ + 2 + C log (r_n + 1)` and `h_p(l) ≥ y l ^ N` for
  infinitely many `l`.

Proof: `p` is the product of `a ^ ⊗N` and of the tuple of `P0102.Reembed.exists_sections`; its
height
is the sum of the two heights, and `P0102.Reembed.frequently_sum_ht_le_secHeight` bounds its
arithmetic
Hilbert function.
-/

@[expose] public noncomputable section

open Filter

universe w

namespace P0102.Reembed

theorem log_factorial_le (r : ℕ) : Real.log r.factorial ≤ r * Real.log (r + 1) := by
  have h1 : (r.factorial : ℝ) ≤ ((r : ℝ) + 1) ^ r := by
    exact_mod_cast (Nat.factorial_le_pow r).trans (Nat.pow_le_pow_left (Nat.le_succ r) r)
  calc Real.log r.factorial ≤ Real.log (((r : ℝ) + 1) ^ r) :=
        Real.log_le_log (by exact_mod_cast r.factorial_pos) h1
    _ = r * Real.log (r + 1) := by rw [Real.log_pow]

variable {e : ℝ} {K : Type w} [Field K] [IsAlgClosed K] (H : GVFHeight e K)
  (hpos : ∃ x, 0 < H.ht x) (hS : H.HasS) (R : Type w) [CommRing R] [IsDomain R] [Algebra K R]
  [Algebra.FiniteType K R] (ℓ : GVFHeight e (FractionRing R))
  (hℓ : ∀ {n : ℕ} (x : Fin n → K), ℓ.toFun (algebraMap K (FractionRing R) ∘ x) = H.toFun x)
  {ι : Type*} [Finite ι]

include hpos hS hℓ in
/-- The new tuple of the re-embedding lemma for the degree `n` and the shift `σ`. -/
theorem exists_tuple {a : ι → FractionRing R} (ha : IsEmb K a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (σ : ℝ), 0 ≤ σ →
      0 < secHeight H a n - secRank K a n * σ -
        (C * secRank K a n * Real.log (secRank K a n + 1) + 1) →
      ∃ (m : ℕ) (p : Fin m → FractionRing R), IsEmb K p ∧
        Below K p (tpow a (n + (dimF K (FractionRing R) + 1))) ∧
        ℓ.height p ≤ ((n + (dimF K (FractionRing R) + 1) : ℕ) : ℝ) * ℓ.height a - σ + 2 +
          C * Real.log (secRank K a n + 1) ∧
        ∃ᶠ l : ℕ in atTop, secHeight H a n - secRank K a n * σ -
            (C * secRank K a n * Real.log (secRank K a n + 1) + 1) ≤
          secHeight H p l / (l : ℝ) ^ (dimF K (FractionRing R) + 1) := by
  classical
  obtain ⟨C₀, hC₀⟩ := hS
  obtain ⟨i₀⟩ := ha.1
  have hρ := H.rho_nonneg
  refine ⟨max C₀ 0 + H.rho, by positivity, fun n σ hσ hy => ?_⟩
  set d := dimF K (FractionRing R) with hd
  set r := secRank K a n with hr
  have hr1 : 1 ≤ r := secRank_pos (ha.2.1 i₀) n
  have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hlog : 0 ≤ Real.log ((r : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hΔ : H.DefectLE r (max C₀ 0 * r * Real.log (r + 1)) :=
    (hC₀ r hr1).mono (by gcongr; exact le_max_left _ _)
  obtain ⟨j, g, γ, lam, hg, hgW, hγ, hlam, hanti, hsum, hht⟩ :=
    exists_sections H hpos (fun r hr => ⟨_, hC₀ r hr⟩) ℓ hℓ (ha.2.1 i₀) n hΔ hσ one_pos
  have herr : max C₀ 0 * r * Real.log (r + 1) + H.rho * Real.log r.factorial + 1 ≤
      (max C₀ 0 + H.rho) * r * Real.log (r + 1) + 1 := by
    have := mul_le_mul_of_nonneg_left (log_factorial_le r) hρ
    nlinarith
  have hsum' : secHeight H a n - r * σ - ((max C₀ 0 + H.rho) * r * Real.log (r + 1) + 1) ≤
      ∑ i, H.ht (γ i) := by linarith
  have hj : 0 < j := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp at hsum'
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
      (max C₀ 0 + H.rho) * Real.log (r + 1) := by
    have ha0 : a ≠ 0 := fun h => ha.2.1 i₀ (by rw [h]; rfl)
    have h1 : ℓ.height p₀ = ℓ.height (tpow a (d + 1)) + ℓ.height (pairTuple g γ lam) :=
      ℓ.height_prod (fun h => hA.2.1 (fun _ => i₀) (by rw [h]; rfl))
        (fun h => hQ (⟨0, hj⟩, 0) (by rw [h]; rfl))
    have h2 : ℓ.height (tpow a (d + 1)) = ((d + 1 : ℕ) : ℝ) * ℓ.height a :=
      ℓ.height_prod_pi ha0 (d + 1)
    have h3 := hht hj
    have h4 : H.rho * Real.log r ≤ (max C₀ 0 + H.rho) * Real.log (r + 1) := by
      have h5 : Real.log r ≤ Real.log ((r : ℝ) + 1) := Real.log_le_log (by linarith) (by linarith)
      have h6 := mul_le_mul_of_nonneg_left h5 hρ
      have h7 : 0 ≤ max C₀ 0 * Real.log ((r : ℝ) + 1) := by positivity
      nlinarith
    push_cast
    push_cast at h2
    linarith
  let τ := (Fin (d + 1) → ι) × (Fin j × Fin 2)
  let σe : Fin (Nat.card τ) ≃ τ := (Finite.equivFin τ).symm
  refine ⟨Nat.card τ, p₀ ∘ σe, isEmb_comp_equiv hemb σe, below_comp_equiv hbelow σe, ?_, ?_⟩
  · rw [ℓ.height_comp_equiv]
    exact hheight
  · refine (frequently_sum_ht_le_secHeight H R ha hg hγ hlam hanti).mono fun l hl => ?_
    rw [secHeight_comp_equiv]
    exact hsum'.trans hl

end P0102.Reembed
