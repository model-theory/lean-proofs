module

public import Formalized.P0160.MainEstimate.GoodVectors
public import Formalized.P0160.MainEstimate.MinorCompare
public import Formalized.P0160.MainEstimate.PosLog
public import Formalized.P0160.MainEstimate.ProductVert

/-!
# The volume of the norm that is given by finitely many nodes

Let `Y l j` be matrices with `r` columns, for finitely many nodes `l` and for `j < n`. We consider
a matrix `Z` whose columns are numbered by pairs of an element of a finite set `J` and a word of
length `n`. Every row of `Z` belongs to the tensor product `Y l 0 ⊗ … ⊗ Y l (n - 1)` for a node `l`,
with the weight `-W l`, or its entries are bounded. At one place the largest minor of `Z` is small
(`P0160.wminor_stack_le`), because every node gives few linear conditions such that the norm is
small on the vectors that satisfy them (`P0160.exists_conditions`).

`P0160.log_wminor_stack_le` is the same estimate for the absolute values of a representation of a
height. At an Archimedean place it is applied to the images in the field of the complex numbers.
-/

@[expose] public section

open P0102 Matrix

universe w

namespace P0160

section Local

variable {𝕜 : Type*} [Field 𝕜] {v : AbsoluteValue 𝕜 ℝ} {J : Type*} [Fintype J] [DecidableEq J]
  {n m r kn : ℕ} {ι : Type*}

/-- **The volume of the norm that is given by finitely many nodes.** See the explanation at the head
of the file. -/
theorem wminor_stack_le (hv : HasLocalBases v) (hr : 0 < r)
    (Y : Fin kn → Fin n → Matrix (Fin m) (Fin r) 𝕜) {S N : Fin kn → Fin n → ℝ} {W : Fin kn → ℝ}
    (hS : ∀ l j s i, v (Y l j s i) ≤ Real.exp (S l j))
    (hN : ∀ l j f, v ((Y l j).submatrix f id).det ≤ Real.exp (N l j))
    (hN' : ∀ l j, ∃ f, v ((Y l j).submatrix f id).det = Real.exp (N l j)) {G ε A₁ A₂ B₀ : ℝ}
    (hG : 0 ≤ G) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hB₀ : 0 ≤ B₀)
    (h1 : ∀ l, ∑ j, N l j / r + ε * n * G + ∑ j, excess G (dev v r (S l j) (N l j)) - W l ≤ A₁)
    (h2 : ∀ l, ∑ j, S l j - W l ≤ A₂) {Z : Matrix ι (J × (Fin n → Fin r)) 𝕜}
    {ω : ι → (𝕜 → ℝ) → ℝ}
    (hZ : ∀ s, (∃ l k t, (∀ p, Z s p = if p.1 = k then tpow (Y l) t p.2 else 0) ∧
      ω s v = -W l) ∨ ∀ p, v (Z s p) * Real.exp (ω s v) ≤ Real.exp B₀) :
    wminor v Z ω ≤ archFactor v (Fintype.card (J × (Fin n → Fin r))).factorial *
      ((archFactor v (r ^ n * r ^ n * r ^ n) * max 1 (archFactor v (r ^ n))) ^
        Fintype.card (J × (Fin n → Fin r)) *
          Real.exp (Fintype.card (J × (Fin n → Fin r)) * (A₁ + B₀) + Fintype.card J *
            (kn * ((r : ℝ) ^ n * Real.exp (-(ε ^ 2 * n / 4)))) * (A₂ + B₀))) := by
  classical
  choose d B hd hB using fun l => exists_conditions hv hr (Y l) (hS l) (hN l) (hN' l) hG hε hε1
  have hrn : 0 < r ^ n := pow_pos hr n
  have ha : 1 ≤ archFactor v (r ^ n * r ^ n * r ^ n) :=
    one_le_archFactor (Nat.mul_pos (Nat.mul_pos hrn hrn) hrn)
  have hcard : Fintype.card (Fin n → Fin r) = r ^ n := by simp
  have ha' : archFactor v (r ^ n) ≤ archFactor v (r ^ n * r ^ n * r ^ n) :=
    archFactor_mono ((Nat.le_mul_of_pos_left _ (Nat.mul_pos hrn hrn)))
  let B' : Matrix (Σ l : Fin kn, Fin (d l)) (Fin n → Fin r) 𝕜 := Matrix.of fun p => B p.1 p.2
  let Z' : Matrix ι ((Fin n → Fin r) × J) 𝕜 := Z.submatrix id (Equiv.prodComm _ _)
  have hcardβ : (Fintype.card (Σ l : Fin kn, Fin (d l)) : ℝ) ≤
      kn * ((r : ℝ) ^ n * Real.exp (-(ε ^ 2 * n / 4))) := by
    rw [Fintype.card_sigma]
    push_cast
    refine (Finset.sum_le_sum fun l _ => (?_ : _ ≤ (r : ℝ) ^ n * Real.exp (-(ε ^ 2 * n / 4)))).trans
      ?_
    · rw [Fintype.card_fin]
      exact hd l
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have key := wminor_le_of_conditions hv (J := J) B' (Z := Z') (ω := ω) (A₁ := A₁ + B₀)
    (A₂ := A₂ + B₀) ha (add_nonneg hA₁ hB₀) (add_nonneg hA₂ hB₀) (fun k y hy hBy s => ?_)
    fun s p => ?_
  · have hZ' : wminor v Z' ω = wminor v Z ω := wminor_submatrix_equiv v Z ω _
    rw [hZ', hcard, Fintype.card_congr (Equiv.prodComm (Fin n → Fin r) J)] at key
    refine key.trans ?_
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) ?_)
      (archFactor_nonneg _)
    · refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (add_nonneg hA₂ hB₀))
      exact mul_le_mul_of_nonneg_left hcardβ (Nat.cast_nonneg _)
    · exact pow_nonneg (mul_nonneg (archFactor_nonneg _) (zero_le_one.trans (le_max_left _ _))) _
  · -- the vectors that satisfy the conditions
    change v (∑ i, Z s (k, i) * y i) * Real.exp (ω s v) ≤ _
    rcases hZ s with ⟨l, k', t, hs, hω⟩ | hs
    · by_cases hk : k = k'
      · have h3 : ∑ i, Z s (k, i) * y i = (tpow (Y l) *ᵥ y) t :=
          Finset.sum_congr rfl fun i _ => by rw [hs, ite_eq_left hk]
        have h4 : B l *ᵥ y = 0 := funext fun i => congrFun hBy ⟨l, i⟩
        rw [h3, hω]
        refine (mul_le_mul_of_nonneg_right (hB l y hy h4 t) (Real.exp_pos _).le).trans ?_
        rw [mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (archFactor_nonneg _)
        linarith [h1 l]
      · have h3 : ∑ i, Z s (k, i) * y i = 0 :=
          Finset.sum_eq_zero fun i _ => by rw [hs, ite_eq_right hk, zero_mul]
        rw [h3, map_zero, zero_mul]
        exact mul_nonneg (zero_le_one.trans ha) (Real.exp_pos _).le
    · have h3 := abv_dotProduct_le (v := v) (x := fun i => Z s (k, i)) (y := y)
        (M := Real.exp (B₀ - ω s v)) (Real.exp_pos _).le zero_le_one (fun i => by
          rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
          exact hs (k, i)) hy
      rw [hcard, mul_one] at h3
      refine (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le).trans ?_
      rw [mul_assoc, ← Real.exp_add, sub_add_cancel]
      refine mul_le_mul ha' (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le
        (zero_le_one.trans ha)
  · -- the trivial estimate
    change v (Z s (p.2, p.1)) * Real.exp (ω s v) ≤ _
    rcases hZ s with ⟨l, k', t, hs, hω⟩ | hs
    · rw [hs, hω]
      split_ifs
      · have h3 : v (tpow (Y l) t p.1) ≤ Real.exp (∑ j, S l j) := by
          rw [tpow_apply, map_prod, Real.exp_sum]
          exact Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun j _ => hS l j _ _
        refine (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le).trans ?_
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith [h2 l])
      · rw [map_zero, zero_mul]
        exact (Real.exp_pos _).le
    · exact (hs _).trans (Real.exp_le_exp.2 (by linarith))

end Local

section Height

variable {e : ℝ} {L : Type w} [Field L] {H : GVFHeight e L} {R : H.Repr} {J : Type*} [Fintype J]
  [DecidableEq J] {n m r kn : ℕ} {ι : Type*}

/-- **The volume of the norm that is given by finitely many nodes**, for a place of a representation
of the height. -/
theorem log_wminor_stack_le (w : R.Ω) (hr : 0 < r)
    (Y : Fin kn → Fin n → Matrix (Fin m) (Fin r) L) {S N : Fin kn → Fin n → ℝ} {W : Fin kn → ℝ}
    (hS : ∀ l j s i, R.abv w (Y l j s i) ≤ Real.exp (S l j))
    (hN : ∀ l j f, R.abv w ((Y l j).submatrix f id).det ≤ Real.exp (N l j))
    (hN' : ∀ l j, ∃ f, R.abv w ((Y l j).submatrix f id).det = Real.exp (N l j))
    {G ε A₁ A₂ B₀ : ℝ} (hG : 0 ≤ G) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (hB₀ : 0 ≤ B₀) (h1 : ∀ l, ∑ j, N l j / r + ε * n * G +
      ∑ j, excess G (dev (R.abv w) r (S l j) (N l j)) - W l ≤ A₁)
    (h2 : ∀ l, ∑ j, S l j - W l ≤ A₂) {Z : Matrix ι (J × (Fin n → Fin r)) L}
    {ω : ι → (L → ℝ) → ℝ}
    (hZ : ∀ s, (∃ l k t, (∀ p, Z s p = if p.1 = k then tpow (Y l) t p.2 else 0) ∧
      ω s (R.abv w) = -W l) ∨ ∀ p, R.abv w (Z s p) * Real.exp (ω s (R.abv w)) ≤ Real.exp B₀) :
    Real.log (wminor (R.abv w) Z ω) ≤
      archLog (Fintype.card (J × (Fin n → Fin r))).factorial (R.abv w) +
        Fintype.card (J × (Fin n → Fin r)) *
          (archLog (r ^ n * r ^ n * r ^ n) (R.abv w) + archLog (r ^ n) (R.abv w)) +
            (Fintype.card (J × (Fin n → Fin r)) * (A₁ + B₀) + Fintype.card J *
              (kn * ((r : ℝ) ^ n * Real.exp (-(ε ^ 2 * n / 4)))) * (A₂ + B₀)) := by
  have hrn : 0 < r ^ n := pow_pos hr n
  have key : wminor (R.abv w) Z ω ≤
      archFactor (R.abv w) (Fintype.card (J × (Fin n → Fin r))).factorial *
        ((archFactor (R.abv w) (r ^ n * r ^ n * r ^ n) * max 1 (archFactor (R.abv w) (r ^ n))) ^
          Fintype.card (J × (Fin n → Fin r)) *
            Real.exp (Fintype.card (J × (Fin n → Fin r)) * (A₁ + B₀) + Fintype.card J *
              (kn * ((r : ℝ) ^ n * Real.exp (-(ε ^ 2 * n / 4)))) * (A₂ + B₀))) := by
    by_cases hw : IsNonarchimedean (R.abv w)
    · exact wminor_stack_le (hasLocalBases_of_isNonarchimedean hw) hr Y hS hN hN' hG hε hε1 hA₁ hA₂
        hB₀ h1 h2 hZ
    obtain ⟨σ, hσ⟩ := R.exists_ringHom w hw
    have hσ' (c) : absC (σ c) = R.abv w c := (hσ c).symm
    have hdet {κ : Type} [Fintype κ] [DecidableEq κ] (A : Matrix κ κ L) :
        absC (A.map σ).det = R.abv w A.det := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hσ']
    have harch (N : ℕ) : archFactor absC N = archFactor (R.abv w) N := by
      rw [archFactor_absC, archFactor_of_archimedean hw]
    have h3 := wminor_stack_le hasLocalBases_complex hr (fun l j => (Y l j).map σ) (S := S) (N := N)
      (W := W) (fun l j s i => (hσ' _).trans_le (hS l j s i))
      (fun l j f => (hdet ((Y l j).submatrix f id)).trans_le (hN l j f)) (fun l j => by
        obtain ⟨f, hf⟩ := hN' l j
        exact ⟨f, (hdet ((Y l j).submatrix f id)).trans hf⟩) hG hε hε1 hA₁ hA₂ hB₀ (fun l => by
          simp only [dev, harch]
          exact h1 l) h2 (Z := Z.map σ) (ω := fun s _ => ω s (R.abv w)) fun s => by
            refine (hZ s).imp ?_ fun h p => ?_
            · rintro ⟨l, k, t, h4, h5⟩
              refine ⟨l, k, t, fun p => ?_, h5⟩
              change σ (Z s p) = _
              rw [h4, tpow_apply]
              split_ifs
              · rw [tpow_apply, map_prod]
                rfl
              · exact map_zero σ
            · change absC (σ (Z s p)) * _ ≤ _
              rw [hσ']
              exact h p
    simp only [harch] at h3
    refine le_trans (le_of_eq ?_) h3
    refine iSup_congr fun f => ?_
    congr 1
    have h4 (A : Matrix (J × (Fin n → Fin r)) (J × (Fin n → Fin r)) L) :
        absC (A.map σ).det = R.abv w A.det := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hσ']
    exact (h4 (Z.submatrix f id)).symm
  have h3 : 0 ≤ (Fintype.card (J × (Fin n → Fin r)) * (A₁ + B₀) + Fintype.card J *
      (kn * ((r : ℝ) ^ n * Real.exp (-(ε ^ 2 * n / 4)))) * (A₂ + B₀)) := by positivity
  have h4 := archLog_nonneg R w
  rcases (wminor_nonneg (R.abv w) Z ω).eq_or_lt with h0 | h0
  · rw [← h0, Real.log_zero]
    have h5 := h4 (Fintype.card (J × (Fin n → Fin r))).factorial
    have h6 := h4 (r ^ n * r ^ n * r ^ n)
    have h7 := h4 (r ^ n)
    positivity
  · have hrn3 : 0 < r ^ n * r ^ n * r ^ n := Nat.mul_pos (Nat.mul_pos hrn hrn) hrn
    rw [max_eq_right (one_le_archFactor hrn)] at key
    refine (Real.log_le_log h0 key).trans_eq ?_
    have h5 := archFactor_pos (v := R.abv w)
      (Nat.factorial_pos (Fintype.card (J × (Fin n → Fin r))))
    have h6 := archFactor_pos (v := R.abv w) hrn3
    have h7 := archFactor_pos (v := R.abv w) hrn
    rw [Real.log_mul h5.ne' (by positivity), Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_exp, Real.log_pow, Real.log_mul h6.ne' h7.ne',
      log_archFactor w (Nat.factorial_pos _), log_archFactor w hrn3, log_archFactor w hrn]
    ring

end Height

end P0160
