module

public import Formalized.Vendor.ABC.Lib.Pluricanonical.Logarithmic

@[expose] public section

/-!
# A common positive degree, including the logarithmic case

All fields have characteristic zero. The vanishing degree case is handled
by testing the coefficient over the field of all but one coordinate. Each
nontrivial valuation there gives a prime divisor.
-/

namespace P0096.AbcBridge

open FunctionField

variable {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K]
  {Δ : Set (ValuationSubring K)} {m B : ℕ}

omit [CharZero k] in
/-- In degree zero a nonzero form and all its coordinate multiples can be
regular only in dimension zero, independently of the boundary. -/
theorem zero_degree_dimension {n : ℕ} {z : Fin n → K} {g : K}
    (hz : IsTranscendenceBasis k z) (hne : g ≠ 0)
    (hg : ∀ a ∈ insert 1 (Set.range z), g * a ∈ pluriforms k z 0 Δ) :
    n = 0 := by
  by_contra hn
  let i : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  let F := IntermediateField.adjoin k (Set.range fun j : {j // j ≠ i} ↦ z j)
  have hb : IsTranscendenceBasis F fun _ : Unit ↦ z i := hz.adjoin_ne i
  have halg (f : K) (hf : f ∈ pluriforms k z 0 Δ) : IsAlgebraic F f := by
    refine IsIntegral.isAlgebraic (isIntegral_iff_forall_mem_valuationSubring.2 ?_)
    intro O hO
    by_cases ht : O = ⊤
    · simp [ht]
    have hdiv : IsDivisorial k O := ⟨ht, F, hO, by simp [hb.trdeg_eq_fintypeCard]⟩
    have h := hf O hdiv (fun _ ↦ 0) (by simp [IsTangentAt])
    simpa only [pow_zero, mul_one] using h
  have h₁ := halg _ (hg 1 (Or.inl rfl))
  have h₂ := halg _ (hg _ (Or.inr (Set.mem_range_self i)))
  have hdiv := (algebraicClosure F K).div_mem
    (mem_algebraicClosure_iff.2 h₂) (mem_algebraicClosure_iff.2 h₁)
  exact hb.1.transcendental () (by simpa [hne] using mem_algebraicClosure_iff.1 hdiv)

/-- If a system is big at any degree m ≤ B, its system in degree B! is big. -/
theorem big_factorial (hB : m ≤ B) (big : HasBigPluricanonicalSystem k K m Δ) :
    HasBigPluricanonicalSystem k K (Nat.factorial B) Δ := by
  obtain ⟨n, z, g, hz, hne, hg⟩ := big.exists_mul_mem_self
  rcases m.eq_zero_or_pos with rfl | hm
  · exact hz.hasBigPluricanonicalSystem_of_dim_eq_zero big.fg (zero_degree_dimension hz hne hg)
  obtain ⟨q, hq⟩ := Nat.dvd_factorial hm hB
  cases q with
  | zero => exact (Nat.factorial_pos B).ne' (by simpa using hq) |>.elim
  | succ q =>
    refine HasBigPluricanonicalSystem.of_mul_mem big.fg hz (pow_ne_zero (q+1) hne)
      hz (fun a ha O hO δ hδ ↦ ?_)
    have h₁ := hg 1 (Or.inl rfl) O hO δ hδ
    have h₂ := hg a ha O hO δ hδ
    rw [mul_one] at h₁
    rw [hq, Nat.mul_succ, pow_add (jacobian δ z), pow_mul]
    convert mul_mem (pow_mem h₁ q) h₂ using 1
    ring

end P0096.AbcBridge
