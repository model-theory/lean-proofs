module

public import Formalized.P0096.GeneralType.Val
public import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# P0096: elements that lie in many valuation rings

## Main statements

* `P0096.isIntegral_of_forall`: an element of a field `E` that lies in all valuation rings of `E`
  over a subring `B` is integral over `B`.
* `P0096.IsValRing.mem_of_isIntegral`: the converse.
* `P0096.IsValRing.exists_denominator`: a criterion for an element of a valuation ring `V` to be a
  quotient of elements that lie in all valuation rings over a given ring, where the denominator is a
  unit of `V`.
-/

@[expose] public section

namespace P0096

variable {Ω : Type} [Field Ω] {E : Subfield Ω} {V : Subring Ω}

/-- A valuation ring of the type `E` as a subring of `Ω`. -/
theorem exists_isValRing_of (W : ValuationSubring E) :
    ∃ W' : Subring Ω, IsValRing E W' ∧ ∀ x : E, (x : Ω) ∈ W' ↔ x ∈ W := by
  have h1 : ∀ x : E, (x : Ω) ∈ W.toSubring.map E.subtype ↔ x ∈ W := by
    intro x
    constructor
    · rintro ⟨y, hy, hyx⟩
      rwa [← show y = x from Subtype.ext hyx]
    · exact fun hx ↦ ⟨x, hx, rfl⟩
  refine ⟨W.toSubring.map E.subtype, ⟨?_, fun x hx ↦ ?_⟩, h1⟩
  · rintro _ ⟨y, -, rfl⟩
    exact y.2
  · rcases W.mem_or_inv_mem ⟨x, hx⟩ with h2 | h2
    · exact Or.inl ((h1 _).2 h2)
    · exact Or.inr ((h1 (⟨x, hx⟩ : E)⁻¹).2 h2)

/-- An element that lies in all valuation rings over the ring `B` is integral over `B`. -/
theorem isIntegral_of_forall {S : Set Ω} (hSE : S ⊆ E) {B : Subring Ω} (hSB : S ⊆ B) {x : Ω}
    (hx : x ∈ E) (h : ∀ W, IsValRing E W → S ⊆ W → x ∈ W) : IsIntegral B x := by
  let s : Set E := Subtype.val ⁻¹' S
  have h1 : (⟨x, hx⟩ : E) ∈ (integralClosure (Subring.closure s) E).toSubring := by
    by_contra h2
    rw [← iInf_valuationSubring_superset, Subring.mem_iInf] at h2
    push Not at h2
    obtain ⟨⟨W, hW⟩, hxW⟩ := h2
    obtain ⟨W', hW', hWW⟩ := exists_isValRing_of W
    exact hxW ((hWW ⟨x, hx⟩).1 (h W' hW' fun y hy ↦ (hWW ⟨y, hSE hy⟩).2 (hW hy)))
  have h2 : IsIntegral (Subring.closure s) (⟨x, hx⟩ : E) := h1
  obtain ⟨p, hp, hpx⟩ := h2
  let j : Subring.closure s →+* B := (E.subtype.comp (Subring.subtype _)).codRestrict B fun a ↦ by
    have h3 : Subring.closure s ≤ B.comap E.subtype :=
      Subring.closure_le.2 fun y hy ↦ hSB hy
    exact h3 a.2
  refine ⟨p.map j, hp.map j, ?_⟩
  rw [Polynomial.eval₂_map]
  have h3 := Polynomial.hom_eval₂ p (algebraMap (Subring.closure s) E) E.subtype ⟨x, hx⟩
  rw [hpx, map_zero] at h3
  exact h3.symm

namespace IsValRing

variable (h : IsValRing E V)

include h

/-- An element that is integral over a subring of a valuation ring belongs to the valuation
ring. -/
theorem mem_of_isIntegral {B : Subring Ω} (hB : ∀ x ∈ B, x ∈ V) {x : Ω} (hx : x ∈ E)
    (hi : IsIntegral B x) : x ∈ V := by
  obtain ⟨p, hp, hpx⟩ := hi
  refine h.mem_of_monic (n := p.natDegree) (c := fun i ↦ (p.coeff i : Ω))
    (fun i ↦ hB _ (p.coeff i).2) hx ?_
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, map_one, one_mul,
    Finset.sum_range] at hpx
  rw [add_comm]
  exact hpx

/-- Let `y` be a root of a polynomial with coefficients `q i` in `V` one of which is a unit of `V`.
Then `y` is a quotient of two elements that lie in all valuation rings that contain the
coefficients, and the denominator is a unit of `V`. -/
theorem exists_denominator {y : Ω} (hy : y ∈ V) {S : Finset ℕ} {q : ℕ → Ω}
    (hqV : ∀ i ∈ S, q i ∈ V) (h0 : ∑ i ∈ S, q i * y ^ i = 0)
    (hu : ∃ i ∈ S, q i ≠ 0 ∧ (q i)⁻¹ ∈ V) :
    ∃ s ∈ V, s ≠ 0 ∧ s⁻¹ ∈ V ∧ ∀ W, IsValRing E W → (∀ i ∈ S, q i ∈ W) → s ∈ W ∧ s * y ∈ W := by
  classical
  obtain ⟨κ, _, ρ, hρ⟩ := h.exists_residue
  -- the largest index with a coefficient that is a unit
  let T := S.filter fun i ↦ q i ≠ 0 ∧ (q i)⁻¹ ∈ V
  have hT : T.Nonempty := by
    obtain ⟨i, hi, hi'⟩ := hu
    exact ⟨i, Finset.mem_filter.2 ⟨hi, hi'⟩⟩
  let j := T.max' hT
  obtain ⟨hjS, hj0, hji⟩ := Finset.mem_filter.1 (T.max'_mem hT)
  have hjmax : ∀ i ∈ S, j < i → ¬ (q i ≠ 0 ∧ (q i)⁻¹ ∈ V) := by
    intro i hi hij h3
    exact absurd (T.le_max' i (Finset.mem_filter.2 ⟨hi, h3⟩)) (not_le.2 hij)
  let s := ∑ i ∈ S with j ≤ i, q i * y ^ (i - j)
  let r := ∑ i ∈ S with ¬ j ≤ i, q i * y ^ i
  have hsr : s * y ^ j = -r := by
    have h3 : s * y ^ j = ∑ i ∈ S with j ≤ i, q i * y ^ i := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (Finset.mem_filter.1 hi).2]
    rw [h3, eq_neg_iff_add_eq_zero, Finset.sum_filter_add_sum_filter_not, h0]
  have key : ∀ W, IsValRing E W → (∀ i ∈ S, q i ∈ W) → s ∈ W ∧ s * y ∈ W := by
    intro W hW hqW
    by_cases hyW : y ∈ W
    · have h3 : s ∈ W := W.sum_mem fun i hi ↦
        W.mul_mem (hqW i (Finset.mem_filter.1 hi).1) (W.pow_mem hyW _)
      exact ⟨h3, W.mul_mem h3 hyW⟩
    · have hyi : y⁻¹ ∈ W := (hW.total y (h.le y hy)).resolve_left hyW
      have hy0 : y ≠ 0 := by
        rintro rfl
        exact hyW W.zero_mem
      have hpow : ∀ i < j, y ^ i * y⁻¹ ^ j = y⁻¹ ^ (j - i) := by
        intro i hi
        have h3 : y⁻¹ ^ j = y⁻¹ ^ i * y⁻¹ ^ (j - i) := by
          rw [← pow_add]
          congr 1
          omega
        rw [h3, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hy0, one_pow, one_mul]
      have h3 : s = -∑ i ∈ S with ¬ j ≤ i, q i * y⁻¹ ^ (j - i) := by
        have h4 : s = -r * y⁻¹ ^ j := by
          rw [← hsr, mul_assoc, ← mul_pow, mul_inv_cancel₀ hy0, one_pow, mul_one]
        rw [h4, neg_mul, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [mul_assoc, hpow i (not_le.1 (Finset.mem_filter.1 hi).2)]
      constructor
      · rw [h3]
        exact W.neg_mem (W.sum_mem fun i hi ↦
          W.mul_mem (hqW i (Finset.mem_filter.1 hi).1) (W.pow_mem hyi _))
      · rw [h3, neg_mul, Finset.sum_mul]
        refine W.neg_mem (W.sum_mem fun i hi ↦ ?_)
        have h4 : j - i = (j - i - 1) + 1 := by
          have := not_le.1 (Finset.mem_filter.1 hi).2
          omega
        rw [h4, pow_succ, mul_assoc, mul_assoc, inv_mul_cancel₀ hy0, mul_one]
        exact W.mul_mem (hqW i (Finset.mem_filter.1 hi).1) (W.pow_mem hyi _)
  have hsV := (key V h hqV).1
  -- the denominator is a unit
  have hsV' : ρ ⟨s, hsV⟩ = ρ ⟨q j, hqV j hjS⟩ := by
    have h3 : (⟨s, hsV⟩ : V) = ∑ i ∈ (S.filter fun i ↦ j ≤ i).attach,
        ⟨q i, hqV i (Finset.mem_filter.1 i.2).1⟩ * ⟨y, hy⟩ ^ ((i : ℕ) - j) := by
      refine Subtype.ext ?_
      push_cast
      exact (Finset.sum_attach (S.filter fun i ↦ j ≤ i) fun i ↦ q i * y ^ (i - j)).symm
    rw [h3, map_sum, Finset.sum_eq_single ⟨j, Finset.mem_filter.2 ⟨hjS, le_rfl⟩⟩]
    · rw [map_mul, Nat.sub_self, pow_zero, map_one, mul_one]
    · rintro ⟨i, hi⟩ - hij
      obtain ⟨hiS, hji⟩ := Finset.mem_filter.1 hi
      have h4 : j < i := lt_of_le_of_ne hji fun h5 ↦ hij (Subtype.ext h5.symm)
      have h5 : ρ ⟨q i, hqV i hiS⟩ = 0 := (hρ _).2 (by
        by_contra h6
        push Not at h6
        exact hjmax i hiS h4 h6)
      rw [map_mul, h5, zero_mul]
    · exact fun h4 ↦ absurd (Finset.mem_attach _ _) h4
  have h3 : ρ ⟨s, hsV⟩ ≠ 0 := by
    rw [hsV', Ne, hρ]
    push Not
    exact ⟨hj0, hji⟩
  have h4 := (hρ _).not.1 h3
  push Not at h4
  exact ⟨s, hsV, h4.1, h4.2, key⟩

end IsValRing

end P0096
