module

public import Formalized.P0160.MainEstimate.Pivot
public import Formalized.P0160.MainEstimate.Tensor

/-!
# Leading coefficients in several variables

Let `f` be a vector of functions of `n` variables, and let `f = ∑ m, τ m f * h ^ m` be the
expansion in one of the variables at a point. Suppose that a matrix `Y` of functions of this
variable is given. If the coefficients `τ m f` vanish for `m < a`, then the coefficient of `h ^ a`
in `Y f` is the value of `Y` at the point, multiplied by `τ a f`. So for leading coefficients, one
variable after the other, the value of the tensor product of matrices `Y j` can be computed from the
coefficients of `(Y 0 ⊗ … ⊗ Y (n - 1)) f`.

In this file the functions are given by their coordinates in a finite set of basis functions. The
number `τ m k` is the coefficient of `h ^ m` in the expansion of the basis function with the number
`k`, and `vert j` is the matrix of the multiplication by `Y j` (`P0160.ExpansionRel`).

* `P0160.Leading τ α Λ`: the numbers `α j` are exponents of leading coefficients of `Λ`.
* `P0160.Leading.abv_le`: the estimate of the value of the tensor product at leading coefficients.
* `P0160.exists_leading`: the existence of leading coefficients that are not zero.
-/

@[expose] public section

open Matrix

namespace P0160

variable {𝕜 : Type*} [Field 𝕜] {𝒟 𝒟' I S : Type} [Fintype 𝒟] [Fintype 𝒟'] [Fintype I]

/-- The matrix that maps a vector of functions to the vector of the coefficients of `h ^ a`. -/
def coeffMatrix [DecidableEq I] (τ : ℕ → 𝒟 → 𝕜) (a : ℕ) : Matrix I (𝒟 × I) 𝕜 :=
  Matrix.of fun i p => if p.2 = i then τ a p.1 else 0

theorem coeffMatrix_mulVec [DecidableEq I] (τ : ℕ → 𝒟 → 𝕜) (a : ℕ) (x : 𝒟 × I → 𝕜) (i : I) :
    (coeffMatrix τ a *ᵥ x) i = ∑ k, τ a k * x (k, i) := by
  simp only [Matrix.mulVec, dotProduct, coeffMatrix, Matrix.of_apply, Fintype.sum_prod_type,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The relation between the matrix `Y` and the matrix `vert` of the multiplication by `Y`: the
first coefficient that does not vanish is multiplied by the value of `Y`. -/
def ExpansionRel (τ : ℕ → 𝒟 → 𝕜) (τ' : ℕ → 𝒟' → 𝕜) (Y : Matrix S I 𝕜)
    (vert : Matrix (S × 𝒟') (𝒟 × I) 𝕜) : Prop :=
  ∀ (x : 𝒟 × I → 𝕜) (a : ℕ), (∀ m < a, ∀ i, ∑ k, τ m k * x (k, i) = 0) → ∀ s,
    ∑ i, Y s i * ∑ k, τ a k * x (k, i) = ∑ ν, τ' a ν * (vert *ᵥ x) (s, ν)

/-- The numbers `α j` are exponents of leading coefficients of `Λ`, one variable after the other. -/
def Leading (τ : ℕ → 𝒟 → 𝕜) : ∀ {n : ℕ}, (Fin n → ℕ) → ((Fin n → 𝒟 × I) → 𝕜) → Prop
  | 0, _, _ => True
  | _ + 1, α, Λ => (∀ m < α 0, ∀ i p, ∑ k, τ m k * Λ (Fin.cons (k, i) p) = 0) ∧
      ∀ i, Leading τ (Fin.tail α) fun p => ∑ k, τ (α 0) k * Λ (Fin.cons (k, i) p)

omit [Fintype I] in
theorem Leading.sum_mul {τ : ℕ → 𝒟 → 𝕜} {J : Type*} [Fintype J] (c : J → 𝕜) : ∀ {n : ℕ}
    {α : Fin n → ℕ} {Λ : J → (Fin n → 𝒟 × I) → 𝕜}, (∀ j, Leading τ α (Λ j)) →
      Leading τ α fun p => ∑ j, c j * Λ j p := by
  intro n
  induction n with
  | zero => exact fun _ => trivial
  | succ n ih =>
    intro α Λ h
    have h1 (m i p) : ∑ k, τ m k * ∑ j, c j * Λ j (Fin.cons (k, i) p) =
        ∑ j, c j * ∑ k, τ m k * Λ j (Fin.cons (k, i) p) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    refine ⟨fun m hm i p => ?_, fun i => ?_⟩
    · rw [h1]
      exact Finset.sum_eq_zero fun j _ => by rw [(h j).1 m hm i p, mul_zero]
    · simp only [h1]
      exact ih fun j => (h j).2 i

/-- **The value at the leading coefficient.** At a place at which the expansions of the basis
functions have integral coefficients, the value of the tensor product of the `Y j` at the leading
coefficient of `Λ` is bounded by the coordinates of the tensor product of the `vert j`, applied
to `Λ`. -/
theorem Leading.abv_le [DecidableEq I] {v : AbsoluteValue 𝕜 ℝ} (hv : IsNonarchimedean v)
    {τ : ℕ → 𝒟 → 𝕜} {τ' : ℕ → 𝒟' → 𝕜} (hτ' : ∀ a ν, v (τ' a ν) ≤ 1) {M : ℝ} (hM : 0 ≤ M) :
    ∀ {n : ℕ} {Y : Fin n → Matrix S I 𝕜} {vert : Fin n → Matrix (S × 𝒟') (𝒟 × I) 𝕜}
      (_ : ∀ j, ExpansionRel τ τ' (Y j) (vert j)) {α : Fin n → ℕ} {Λ : (Fin n → 𝒟 × I) → 𝕜},
        Leading τ α Λ → (∀ t, v ((tpow vert *ᵥ Λ) t) ≤ M) →
          ∀ s, v ((tpow Y *ᵥ (tpow (fun j => coeffMatrix τ (α j)) *ᵥ Λ)) s) ≤ M := by
  intro n
  induction n with
  | zero =>
    intro Y vert _ α Λ _ h s
    refine le_of_eq_of_le ?_ (h fun j => j.elim0)
    congr 1
    simp [Matrix.mulVec, dotProduct, tpow_apply]
  | succ n ih =>
    intro Y vert hY α Λ hα h s
    obtain ⟨hα1, hα2⟩ := hα
    -- the leading coefficient in the first variable
    let Λ₁ (i : I) (p : Fin n → 𝒟 × I) : 𝕜 := ∑ k, τ (α 0) k * Λ (Fin.cons (k, i) p)
    let Γ (p : Fin n → 𝒟 × I) : 𝕜 := ∑ i, Y 0 (s 0) i * Λ₁ i p
    have hΓ : Leading τ (Fin.tail α) Γ := Leading.sum_mul (Y 0 (s 0)) hα2
    have h1 (i : I) (i' : Fin n → I) : (tpow (fun j => coeffMatrix τ (α j)) *ᵥ Λ) (Fin.cons i i') =
        (tpow (fun j => coeffMatrix τ (Fin.tail α j)) *ᵥ Λ₁ i) i' := by
      rw [tpow_mulVec_cons']
      simp only [Fin.cons_zero, Fin.tail_cons, coeffMatrix_mulVec]
      rfl
    have h2 : (tpow Y *ᵥ (tpow (fun j => coeffMatrix τ (α j)) *ᵥ Λ)) s =
        (tpow (fun j => Y j.succ) *ᵥ (tpow (fun j => coeffMatrix τ (Fin.tail α j)) *ᵥ Γ))
          (Fin.tail s) := by
      rw [tpow_mulVec_cons']
      congr 2
      funext i'
      have h3 : (fun i => (tpow (fun j => coeffMatrix τ (α j)) *ᵥ Λ) (Fin.cons i i')) =
          fun i => (tpow (fun j => coeffMatrix τ (Fin.tail α j)) *ᵥ Λ₁ i) i' :=
        funext fun i => h1 i i'
      rw [h3]
      simp only [Matrix.mulVec, dotProduct, Γ, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [h2]
    refine ih (fun j => hY j.succ) hΓ (fun t => ?_) _
    -- the coordinates in the other variables
    let Ξ (p : 𝒟 × I) : 𝕜 := (tpow (fun j => vert j.succ) *ᵥ fun q => Λ (Fin.cons p q)) t
    have h3 (m : ℕ) (i : I) : ∑ k, τ m k * Ξ (k, i) =
        (tpow (fun j => vert j.succ) *ᵥ fun q => ∑ k, τ m k * Λ (Fin.cons (k, i) q)) t := by
      simp only [Ξ, Matrix.mulVec, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have h4 : (tpow (fun j => vert j.succ) *ᵥ Γ) t =
        ∑ i, Y 0 (s 0) i * ∑ k, τ (α 0) k * Ξ (k, i) := by
      have h5 (i) : ∑ k, τ (α 0) k * Ξ (k, i) =
          (tpow (fun j => vert j.succ) *ᵥ Λ₁ i) t := h3 (α 0) i
      simp only [h5, Γ, Matrix.mulVec, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [h4, hY 0 Ξ (α 0) (fun m hm i => ?_) (s 0)]
    · refine sum_le_of_isNonarchimedean hv _ hM fun ν _ => ?_
      rw [map_mul]
      have h5 := h (Fin.cons (s 0, ν) t)
      rw [tpow_mulVec_cons] at h5
      simp only [Fin.cons_zero, Fin.tail_cons] at h5
      exact (mul_le_mul (hτ' _ _) h5 (v.nonneg _) zero_le_one).trans_eq (one_mul _)
    · rw [h3]
      simp only [hα1 m hm i]
      simp [Matrix.mulVec, dotProduct]

/-- **Leading coefficients exist.** Let the coefficients `τ m` for `m ≤ s` determine every function.
Then for every family of vectors of functions, not all zero, there are exponents that are leading
exponents for all of them, and the leading coefficient of one of them is not zero. -/
theorem exists_leading [DecidableEq I] {τ : ℕ → 𝒟 → 𝕜} {s : ℕ}
    (hτ : ∀ y : 𝒟 → 𝕜, (∀ m ≤ s, ∑ k, τ m k * y k = 0) → y = 0) : ∀ {n : ℕ} {J : Type}
      {Λ : J → (Fin n → 𝒟 × I) → 𝕜}, (∃ j, Λ j ≠ 0) → ∃ α : Fin n → ℕ, (∀ j, α j ≤ s) ∧
        (∀ j, Leading τ α (Λ j)) ∧ ∃ j, tpow (fun j => coeffMatrix τ (α j)) *ᵥ Λ j ≠ 0 := by
  classical
  intro n
  induction n with
  | zero =>
    rintro J Λ ⟨j, hj⟩
    refine ⟨fun i => i.elim0, fun i => i.elim0, fun _ => trivial, j, fun h => hj ?_⟩
    funext p
    have h1 := congrFun h fun i => i.elim0
    simpa [Matrix.mulVec, dotProduct, tpow_apply, Subsingleton.elim p default] using h1
  | succ n ih =>
    rintro J Λ ⟨j, hj⟩
    have hex : ∃ m, ∃ (j : J) (i : I) (p : Fin n → 𝒟 × I),
        ∑ k, τ m k * Λ j (Fin.cons (k, i) p) ≠ 0 := by
      by_contra! h
      refine hj (funext fun p => ?_)
      have h1 := hτ (fun k => Λ j (Fin.cons (k, (p 0).2) (Fin.tail p))) fun m _ => h m j _ _
      have h2 := congrFun h1 (p 0).1
      simpa using h2
    have hle : Nat.find hex ≤ s := by
      by_contra! h
      refine hj (funext fun p => ?_)
      have h1 := hτ (fun k => Λ j (Fin.cons (k, (p 0).2) (Fin.tail p))) fun m hm => by
        by_contra h2
        exact Nat.find_min hex (hm.trans_lt h) ⟨j, _, _, h2⟩
      have h2 := congrFun h1 (p 0).1
      simpa using h2
    obtain ⟨j₁, i₁, p₁, h1⟩ := Nat.find_spec hex
    obtain ⟨α, hα1, hα2, ⟨j₂, i₂⟩, hα3⟩ := ih (J := J × I)
      (Λ := fun c p => ∑ k, τ (Nat.find hex) k * Λ c.1 (Fin.cons (k, c.2) p))
      ⟨(j₁, i₁), fun h => h1 (congrFun h p₁)⟩
    refine ⟨Fin.cons (Nat.find hex) α, fun i => ?_, fun j => ⟨fun m hm i p => ?_, fun i => ?_⟩,
      j₂, fun h => hα3 ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · exact hle
      · exact hα1 i
    · by_contra h2
      exact Nat.find_min hex hm ⟨j, i, p, h2⟩
    · rw [Fin.tail_cons]
      exact hα2 (j, i)
    · funext i'
      have h2 := congrFun h (Fin.cons i₂ i')
      rw [tpow_mulVec_cons'] at h2
      simpa only [Fin.cons_zero, Fin.tail_cons, coeffMatrix_mulVec, Fin.cons_succ,
        Pi.zero_apply] using h2

end P0160
