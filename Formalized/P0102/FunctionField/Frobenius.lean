module

public import Formalized.P0102.FunctionField.Minors
public import Mathlib.FieldTheory.Perfect

/-!
# Removing a bounded error by the Frobenius map

Let `K` be a perfect field of characteristic `p` with a global height. The `p ^ b`-th power map
is an automorphism of `K` that multiplies all heights with `p ^ b`. Let `Y` be a matrix with
linearly independent columns, and let `Y⁽ᵇ⁾` be the matrix of the `p ^ b`-th powers of its
entries. Suppose that there is a number `c` such that, for infinitely many `b`, the column space
of `Y⁽ᵇ⁾` has a basis whose heights have a sum of at most the Plücker height plus `c`. The
`p ^ b`-th roots of these vectors form a basis of the column space of `Y`, and the sum of their
heights is at most the Plücker height plus `c / p ^ b`. So the defect of `K` is `0`.

This is the last step of the proof of Proposition 2.8 of the paper on P0102 for function fields
(Appendix A).
-/

@[expose] public section

universe w

namespace P0102.GVFHeight

variable {e : ℝ} {K : Type w} [Field K] (H : GVFHeight e K) {ι : Type*} [Finite ι] {r : ℕ}

/-- The Plücker height of the matrix of the `n`-th powers of the entries. -/
theorem plucker_map_pow {Y : Matrix ι (Fin r) K} (hY : minors Y ≠ 0) (φ : K →+* K) (n : ℕ)
    (hφ : ∀ x, φ x = x ^ n) : H.plucker (Y.map φ) = n * H.plucker Y := by
  have h1 : φ ∘ minors Y = fun f => minors Y f ^ n := funext fun f => hφ _
  rw [plucker, plucker, minors_map φ Y, h1, H.height_pow hY]

/-- The sum of the heights of the columns of the matrix of the `n`-th powers of the entries. -/
theorem colSum_map_pow {Y : Matrix ι (Fin r) K} (hY : ∀ j, Y.col j ≠ 0) (φ : K →+* K) (n : ℕ)
    (hφ : ∀ x, φ x = x ^ n) : H.colSum (Y.map φ) = n * H.colSum Y := by
  rw [colSum, colSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : (fun i => (Y.map φ) i j) = fun i => Y i j ^ n := funext fun i => hφ _
  rw [h1]
  exact H.height_pow (hY j) n

/-- Let `K` be a perfect field of characteristic `p`. If the column spaces of the matrices of
`p ^ b`-th powers of a matrix `Y` have, for infinitely many `b`, bases whose heights have a sum of
at most the Plücker height plus a number that does not depend on `b`, then the defect of `K` in
rank `r` is `0`. -/
theorem DefectLE.of_frobenius (p : ℕ) [ExpChar K p] [PerfectRing K p] (hp : 1 < p)
    (h : ∀ (m : ℕ) (Y : Matrix (Fin m) (Fin r) K), LinearIndependent K Y.col →
      ∃ c : ℝ, ∀ b₀ : ℕ, ∃ b ≥ b₀, ∃ C : Matrix (Fin r) (Fin r) K, C.det ≠ 0 ∧
        H.colSum (Y.map (· ^ p ^ b) * C) ≤ H.plucker (Y.map (· ^ p ^ b)) + c) :
    H.DefectLE r 0 := by
  intro m Y hY ε hε
  obtain ⟨c, hc⟩ := h m Y hY
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  obtain ⟨b₀, hb₀⟩ := pow_unbounded_of_one_lt (c / ε) hp'
  obtain ⟨b, hb, C, hC, hle⟩ := hc b₀
  let φ : K →+* K := (iterateFrobeniusEquiv K p b : K ≃+* K)
  let ψ : K →+* K := ((iterateFrobeniusEquiv K p b).symm : K ≃+* K)
  have hφ (x : K) : φ x = x ^ p ^ b := iterateFrobeniusEquiv_def K p b x
  have hφψ (x : K) : φ (ψ x) = x := (iterateFrobeniusEquiv K p b).apply_symm_apply x
  have hC' : (C.map ψ).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero _).2 hC
  refine ⟨C.map ψ, hC', ?_⟩
  have h0 : Y.map (· ^ p ^ b) = Y.map φ := Matrix.ext fun i j => (hφ _).symm
  have h1 : (Y * C.map ψ).map φ = Y.map (· ^ p ^ b) * C := by
    rw [Matrix.map_mul, h0]
    congr 1
    ext i j
    exact hφψ _
  have hmin : minors Y ≠ 0 := minors_ne_zero hY
  have hYC : minors (Y * C.map ψ) ≠ 0 := by
    rw [minors_mul_right]
    obtain ⟨f, hf⟩ := Function.ne_iff.1 hmin
    exact Function.ne_iff.2 ⟨f, mul_ne_zero hC' hf⟩
  have h2 := H.colSum_map_pow (linearIndependent_col_of_minors_ne_zero hYC).ne_zero φ (p ^ b) hφ
  have h3 := H.plucker_map_pow hmin φ (p ^ b) hφ
  rw [h1] at h2
  rw [h0] at hle h2
  rw [h2, h3] at hle
  have hP : (0 : ℝ) < ((p ^ b : ℕ) : ℝ) := by
    exact_mod_cast pow_pos (zero_lt_one.trans hp) b
  have h4 : c ≤ ε * ((p ^ b : ℕ) : ℝ) := by
    have h5 : (p : ℝ) ^ b₀ ≤ (p : ℝ) ^ b := pow_le_pow_right₀ hp'.le hb
    have h6 := (div_lt_iff₀ hε).1 hb₀
    push_cast
    nlinarith
  refine le_of_mul_le_mul_left ?_ hP
  linarith

end P0102.GVFHeight
