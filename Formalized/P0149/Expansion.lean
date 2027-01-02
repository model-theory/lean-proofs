module

public import Formalized.P0149.ScalarRank

/-!
# Existence of expanding polar maps

A failure on a tuple of length s is witnessed by s + 1 independent relations. Counting
ordered tuples of inputs and ordered relations leaves a saving proportional to the
ambient dimension in the exponent. We may take that dimension as large as needed after
fixing the rank, output dimension and range of tuple lengths.
-/

@[expose] public section

open Module Function LinearMap

namespace P0149

noncomputable section

theorem powers_product_le_inv {a b c k : ℕ} (p : ℕ) [Fact p.Prime] (h : a + b + k ≤ c) :
    (p : ℝ) ^ a * ((p : ℝ) ^ b * ((p : ℝ) ^ c)⁻¹) ≤ ((p : ℝ) ^ k)⁻¹ := by
  have hp : 1 ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hpos : 0 < (p : ℝ) := by linarith
  rw [← mul_assoc, ← pow_add, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀
    (by positivity) (by positivity), one_mul, ← pow_add]
  exact pow_le_pow_right₀ hp h

theorem expansion_exponents {s m b k n : ℕ}
    (hs : s ≤ b) (hn : (m + 1) * b * (b + 1) + k ≤ n) :
    n * s + m * s * (s + 1) + k ≤ (n - s) * (s + 1) := by
  rw [Nat.sub_mul]
  apply Nat.le_sub_of_add_le
  have he : (m + 1) * s * (s + 1) + k ≤ n := le_trans (by gcongr) hn
  calc
    _ = n * s + ((m + 1) * s * (s + 1) + k) := by ring
    _ ≤ n * s + n := Nat.add_le_add_left he _
    _ = _ := by ring

/-- Bound the frequency of a violation at a fixed length s. -/
theorem freq_bad_length (p : ℕ) [Fact p.Prime] (X Y : Type*) [AddCommGroup X]
    [Module (ZMod p) X] [AddCommGroup Y] [Module (ZMod p) Y] [Finite X] [Finite Y]
    {s b k : ℕ} (hs : s ≤ b)
    (hn : (finrank (ZMod p) Y + 1) * b * (b + 1) + k ≤ finrank (ZMod p) X) :
    freq (fun B : X →ₗ[ZMod p] X →ₗ[ZMod p] Y =>
      ∃ v : Fin s → X, LinearIndependent (ZMod p) v ∧
        finrank (ZMod p) (row (polar B) v).range < (finrank (ZMod p) Y - 1) * s) ≤
      ((p : ℝ) ^ k)⁻¹ := by
  let P (B : X →ₗ[ZMod p] X →ₗ[ZMod p] Y) (v : Fin s → X)
      (L : (Fin s → Y) →ₗ[ZMod p] V p (s + 1)) :=
    LinearIndependent (ZMod p) v ∧ Surjective L ∧ L.comp (row (polar B) v) = 0
  have h (v : Fin s → X) (L : (Fin s → Y) →ₗ[ZMod p] V p (s + 1)) :
      freq (fun B => P B v L) ≤ ((p : ℝ) ^ ((finrank (ZMod p) X - s) * (s + 1)))⁻¹ := by
    by_cases h : LinearIndependent (ZMod p) v ∧ Surjective L
    · have hc := freq_constraints h.1 h.2
      rw [dim_V] at hc
      exact (freq_mono fun _ hB => hB.2.2).trans hc
    rw [freq_zero (fun _ hB => h ⟨hB.1, hB.2.1⟩)]
    positivity
  have hall := freq_exists_le (fun B v => ∃ L, P B v L) fun v =>
    freq_exists_le (fun B L => P B v L) (h v)
  rw [cardVec_real p, dim_tuple, cardVec_real p, finrank_linearMap, dim_tuple, dim_V] at hall
  refine (freq_mono ?_).trans (hall.trans (powers_product_le_inv p (expansion_exponents hs hn)))
  rintro B ⟨v, hv, hbad⟩
  obtain ⟨L, hL, he⟩ := exists_witness _ hbad
  exact ⟨v, L, hv, hL, he⟩

theorem freq_bad_expansion (p : ℕ) [Fact p.Prime] (X Y : Type*) [AddCommGroup X]
    [Module (ZMod p) X] [AddCommGroup Y] [Module (ZMod p) Y] [Finite X] [Finite Y]
    {b k : ℕ} (hn : (finrank (ZMod p) Y + 1) * b * (b + 1) + k ≤ finrank (ZMod p) X) :
    freq (fun B : X →ₗ[ZMod p] X →ₗ[ZMod p] Y => ¬ Expands (polar B) b) ≤
      ((b : ℝ) + 1) * ((p : ℝ) ^ k)⁻¹ := by
  let P (B : X →ₗ[ZMod p] X →ₗ[ZMod p] Y) (s : Fin (b + 1)) :=
    ∃ v : Fin s.val → X, LinearIndependent (ZMod p) v ∧
      finrank (ZMod p) (row (polar B) v).range < (finrank (ZMod p) Y - 1) * s.val
  have h := freq_exists_le P (fun s => freq_bad_length p X Y (Nat.le_of_lt_succ s.isLt) hn)
  rw [Nat.card_fin, Nat.cast_add, Nat.cast_one] at h
  refine (freq_mono ?_).trans h
  intro B hB
  unfold Expands at hB
  push Not at hB
  obtain ⟨s, hs, v, hv, hb⟩ := hB
  exact ⟨⟨s, Nat.lt_succ_of_le hs⟩, v, hv, hb⟩

/-- One bilinear map satisfies both requirements. -/
theorem choose_polar (p : ℕ) [Fact p.Prime] (X Y : Type*) [AddCommGroup X]
    [Module (ZMod p) X] [AddCommGroup Y] [Module (ZMod p) Y] [Finite X] [Finite Y]
    {b r : ℕ} (hr : finrank (ZMod p) Y + r + (b + 2) + 1 ≤ finrank (ZMod p) X)
    (hn : (finrank (ZMod p) Y + 1) * b * (b + 1) + (b + 2) ≤ finrank (ZMod p) X) :
    ∃ B : X →ₗ[ZMod p] X →ₗ[ZMod p] Y, HighRank (polar B) r ∧ Expands (polar B) b := by
  let a := ((p : ℝ) ^ (b + 2))⁻¹
  have hu : freq (fun B : X →ₗ[ZMod p] X →ₗ[ZMod p] Y => ¬ HighRank (polar B) r) ≤ a :=
    (freq_low_rank p X Y (by omega)).trans (powers_product_le_inv p (by omega))
  have hv := freq_bad_expansion p X Y hn
  have hlt : a + ((b : ℝ) + 1) * a < 1 := by
    rw [show a + ((b : ℝ) + 1) * a = ((b : ℝ) + 2) * a by ring]
    have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
    unfold a
    rw [← div_eq_mul_inv, div_lt_one (by positivity)]
    exact_mod_cast Nat.lt_pow_self (n := b + 2) (Fact.out : p.Prime).one_lt
  have h := (freq_union _ _).trans_lt ((add_le_add hu hv).trans_lt hlt)
  obtain ⟨B, hB⟩ := freq_lt_one h
  exact ⟨B, not_not.mp (not_or.mp hB).1, not_not.mp (not_or.mp hB).2⟩

end

end P0149
