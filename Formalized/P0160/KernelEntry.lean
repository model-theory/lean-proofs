module

public import Formalized.P0160.CurveKernel
public import Formalized.P0160.PlaceBounds

/-!
# The entries of the matrix that belongs to the kernel of a curve

Let `κ(P, Q)` be the kernel of a plane curve, and let `f i` be finitely many polynomials in two
variables. We consider the functions `(f i(Q) / f i(P)) ^ N * κ(P, Q)` of two points of the curve.
If the index `i` is replaced by another one, then the function changes by a combination of finitely
many functions of `Q`, whose number grows linearly with `N` (`P0160.Kernel.exists_entry_sub_eq`).
At a place that is not Archimedean, points that are close to each other give values that are close
to each other, if the two points `P` and `Q` are not close to each other (`P0160.close_entry`).
-/

@[expose] public section

open MvPolynomial Function

namespace P0160

section Entry

variable {k L : Type*} [Field k] [Field L] [Algebra k L] {G : MvPolynomial (Fin 2) k} {ι : Type*}

/-- The entry `(f i(Q) / f i(P)) ^ N * κ(P, Q)` of the matrix. -/
def Kernel.entry (𝔎 : Kernel L G) (f : ι → MvPolynomial (Fin 2) k) (N : ℕ) (P : Fin 2 → L) (i : ι)
    (Q : Fin 2 → L) : L :=
  aeval Q (f i) ^ N / aeval P (f i) ^ N * 𝔎.kappa P Q

/-- If the index `i` is replaced by another one, then the row of a point `P` changes by a
combination of the functions `regular f N B`. -/
theorem Kernel.exists_entry_sub_eq [Fintype ι] (𝔎 : Kernel L G) (f : ι → MvPolynomial (Fin 2) k) :
    ∃ B, ∀ (N : ℕ) (P : Fin 2 → L), aeval P G = 0 → ∀ i i', aeval P (f i) ≠ 0 →
      aeval P (f i') ≠ 0 → ∃ c : (ι × ι) × Fin N × Fin (B + 1) × Fin (B + 1) → L,
        ∀ Q : Fin 2 → L, aeval Q G = 0 → P 0 ≠ Q 0 →
          𝔎.entry f N P i' Q - 𝔎.entry f N P i Q = ∑ ξ, c ξ * regular f N B ξ Q := by
  obtain ⟨B, hB⟩ := 𝔎.exists_mul_pow_sub_eq f
  refine ⟨B, fun N P hP i i' hi hi' => ?_⟩
  obtain ⟨c, hc⟩ := hB N P hP i i'
  refine ⟨fun ξ => (aeval P (f i) ^ N * aeval P (f i') ^ N)⁻¹ * c ξ, fun Q hQ hPQ => ?_⟩
  simp only [mul_assoc]
  rw [← Finset.mul_sum, ← hc Q hQ hPQ, Kernel.entry, Kernel.entry]
  field_simp

end Entry

section Close

variable {L : Type*} [Field L] {k : Subfield L} {G : MvPolynomial (Fin 2) k} {v : AbsoluteValue L ℝ}
  {δ : ℝ} {P P' Q Q' : Fin 2 → L} {ι : Type*}

/-- If `P` is close to `P'` and `Q` is close to `Q'`, but `P` and `Q` are not close to each other,
then the values of the kernel are close to each other. -/
theorem close_kappa (hv : IsNonarchimedean v) (hδ : 0 ≤ δ) (hk : ∀ c ∈ k, v c ≤ 1)
    (𝔎 : Kernel L G) (hP : aeval P G = 0) (hP' : aeval P' G = 0) (hQ : aeval Q G = 0)
    (hQ' : aeval Q' G = 0) (hPP' : ∀ i, Close v δ (P i) (P' i))
    (hQQ' : ∀ i, Close v δ (Q i) (Q' i)) (h0 : P 0 ≠ Q 0) (h0' : P' 0 ≠ Q' 0) {i : Fin 2}
    (h1 : v (P i - Q i) = 1) (h2 : v (P' i - Q' i) = 1) :
    Close v δ (𝔎.kappa P Q) (𝔎.kappa P' Q') := by
  have h3 (Ψ : MvPolynomial (Fin 2 ⊕ Fin 2) k) :
      Close v δ (aeval (Sum.elim P Q) Ψ) (aeval (Sum.elim P' Q') Ψ) := by
    refine .aeval hv hδ hk Ψ fun t => ?_
    rcases t with t | t
    exacts [hPP' t, hQQ' t]
  have h4 : Close v δ (P i - Q i) (P' i - Q' i) := by
    have h5 := (hPP' i).add hv (Close.mul hv (.refl hδ (x := -1) (by simp)) (hQQ' i))
    simpa [sub_eq_add_neg] using h5
  match i, h1, h2, h4 with
  | 0, h1, h2, h4 => exact (h3 𝔎.g₁).div hv h4 h1 h2
  | 1, h1, h2, h4 =>
    have h6 : P 1 - Q 1 ≠ 0 := v.ne_zero_iff.1 (by rw [h1]; exact one_ne_zero)
    have h7 : P' 1 - Q' 1 ≠ 0 := v.ne_zero_iff.1 (by rw [h2]; exact one_ne_zero)
    have h8 : 𝔎.kappa P Q = aeval (Sum.elim P Q) 𝔎.g₀ / (P 1 - Q 1) := by
      rw [← Kernel.sub_mul_kappa' hP hQ h0, mul_div_cancel_left₀ _ h6]
    have h9 : 𝔎.kappa P' Q' = aeval (Sum.elim P' Q') 𝔎.g₀ / (P' 1 - Q' 1) := by
      rw [← Kernel.sub_mul_kappa' hP' hQ' h0', mul_div_cancel_left₀ _ h7]
    rw [h8, h9]
    exact (h3 𝔎.g₀).div hv h4 h1 h2

/-- The entries of the matrix at points that are close to each other. -/
theorem close_entry (hv : IsNonarchimedean v) (hδ : 0 ≤ δ) (hk : ∀ c ∈ k, v c ≤ 1)
    (𝔎 : Kernel L G) (f : ι → MvPolynomial (Fin 2) k) (N : ℕ) (i₀ : ι)
    (hP : aeval P G = 0) (hP' : aeval P' G = 0) (hQ : aeval Q G = 0)
    (hQ' : aeval Q' G = 0) (hPP' : ∀ i, Close v δ (P i) (P' i))
    (hQQ' : ∀ i, Close v δ (Q i) (Q' i)) (h0 : P 0 ≠ Q 0) (h0' : P' 0 ≠ Q' 0) {i : Fin 2}
    (h1 : v (P i - Q i) = 1) (h2 : v (P' i - Q' i) = 1) (hi : v (aeval P (f i₀)) = 1)
    (hi' : v (aeval P' (f i₀)) = 1) :
    Close v δ (𝔎.entry f N P i₀ Q) (𝔎.entry f N P' i₀ Q') :=
  .mul hv (.div hv (.pow hv hδ (.aeval hv hδ hk _ hQQ') N) (.pow hv hδ (.aeval hv hδ hk _ hPP') N)
    (by rw [map_pow, hi, one_pow]) (by rw [map_pow, hi', one_pow]))
    (close_kappa hv hδ hk 𝔎 hP hP' hQ hQ' hPP' hQQ' h0 h0' h1 h2)

/-- The values of the functions `regular f N B` at points that are close to each other. -/
theorem close_regular (hv : IsNonarchimedean v) (hδ : 0 ≤ δ) (hk : ∀ c ∈ k, v c ≤ 1)
    (f : ι → MvPolynomial (Fin 2) k) {N B : ℕ}
    (ξ : (ι × ι) × Fin N × Fin (B + 1) × Fin (B + 1)) (hQQ' : ∀ i, Close v δ (Q i) (Q' i)) :
    Close v δ (Kernel.regular f N B ξ Q) (Kernel.regular f N B ξ Q') :=
  .mul hv (.mul hv (.pow hv hδ (.aeval hv hδ hk _ hQQ') _) (.pow hv hδ (.aeval hv hδ hk _ hQQ') _))
    (.mul hv (.pow hv hδ (hQQ' 0) _) (.pow hv hδ (hQQ' 1) _))

end Close

end P0160
