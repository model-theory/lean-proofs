module

public import Formalized.P0158.Chain

/-!
# Information gets lost along the random walk

In the random walk of `Formalized.P0158.Chain`, suppose that for every member `W` of the sequence
and every random variable `J`
`I(J; Y(W)) ≤ lam * I(J; X(W)) + (1 + C) * I(J; Y(W) | X(W))` with `lam < 1`.
Then for the sequence `(ω₀, …, ω_{2m+1})` and every random variable `J`
`I(J; ω_{2m+1}) ≤ lam ^ m * H(J) + ((2 + C) / (1 - lam) + 1) * H(J | ω₀)`
(`P0158.Chain.mi_last_le`).
-/

@[expose] public section

universe u v

open Finset FiniteEntropy

namespace P0158

namespace Chain

variable {Ω : Type u} {𝒳 𝒴 : Type*} [Fintype Ω] {P : Ω → ℝ} {X : Ω → 𝒳} {Y : Ω → 𝒴}

/-- Two neighbours have the same value of `X` or of `Y`, with the indices counted from the
beginning. -/
theorem link_coord (N j : ℕ) (hj : j < N) (c : Chain Ω N) (hc : weight P X Y N c ≠ 0) :
    link X Y j (coord N j c) = link X Y j (coord N (j + 1) c) := by
  have h := link_fromEnd N (N - (j + 1)) c (by omega) hc
  have e1 : N - (N - (j + 1)) - 1 = j := by omega
  have e2 : N - (j + 1) + 1 = N - j := by omega
  rw [e1, e2] at h
  exact h

/-- A function of a member of the sequence has little information in common with `J`, given the
value that the member has in common with its predecessor. -/
theorem cmi_comp_coord_le (hP : ∀ ω, 0 ≤ P ω) (N j : ℕ) (hj : j < N) {κ : Type*} {β : Type*}
    (J : Chain Ω N → κ) (g : Ω → β) :
    cmi (weight P X Y N) J (fun c => g (coord N (j + 1) c))
      (fun c => link X Y j (coord N (j + 1) c)) ≤
    condEntropy (weight P X Y N) J (first N) := by
  have hw := weight_nonneg (X := X) (Y := Y) hP N
  have h1 : cmi (weight P X Y N) J (fun c => g (coord N (j + 1) c))
      (fun c => link X Y j (coord N (j + 1) c)) =
      cmi (weight P X Y N) J (fun c => g (coord N (j + 1) c))
        (fun c => link X Y j (coord N j c)) :=
    cmi_congr_ae (fun _ _ => rfl) fun c hc => (link_coord N j hj c hc).symm
  have h2 := cmi_comp_le hw J (coord N (j + 1)) g fun c => link X Y j (coord N j c)
  have hCI := condIndep_fromEnd (X := X) (Y := Y) hP N (N - (j + 1)) (by omega)
  have e1 : N - (N - (j + 1)) - 1 = j := by omega
  have e2 : N - (j + 1) + 1 = N - j := by omega
  rw [e1, e2] at hCI
  have h3 := cmi_le_of_condIndep hw (first N) (fun c => link X Y j (coord N j c))
    (coord N (j + 1)) J hCI
  rw [h1]
  exact h2.trans h3

/-- **Information gets lost along the random walk.** -/
theorem mi_last_le (hP : ∀ ω, 0 ≤ P ω) {lam C : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hC : 0 ≤ C)
    (hinfo : ∀ (N : ℕ) {κ : Type v} (J : Chain Ω N → κ) (W : Chain Ω N → Ω),
      (∀ g, pmf (weight P X Y N) W g = P g) →
      mi (weight P X Y N) J (fun c => Y (W c)) ≤
        lam * mi (weight P X Y N) J (fun c => X (W c)) +
        (1 + C) * cmi (weight P X Y N) J (fun c => Y (W c)) (fun c => X (W c)))
    (m : ℕ) {κ : Type v} (J : Chain Ω (2 * m + 1) → κ) :
    mi (weight P X Y (2 * m + 1)) J (last (2 * m + 1)) ≤
      lam ^ m * entropy (weight P X Y (2 * m + 1)) J +
      ((2 + C) / (1 - lam) + 1) * condEntropy (weight P X Y (2 * m + 1)) J
        (first (2 * m + 1)) := by
  have hw := weight_nonneg (X := X) (Y := Y) hP (2 * m + 1)
  have hh : 0 ≤ condEntropy (weight P X Y (2 * m + 1)) J (first (2 * m + 1)) :=
    condEntropy_nonneg hw J _
  -- the information about the common value of the members `j` and `j + 1`
  have hae : ∀ j, j + 1 < 2 * m + 1 →
      mi (weight P X Y (2 * m + 1)) J (fun c => link X Y (j + 1) (coord (2 * m + 1) (j + 2) c)) =
      mi (weight P X Y (2 * m + 1)) J
        (fun c => link X Y (j + 1) (coord (2 * m + 1) (j + 1) c)) := fun j hj =>
    mi_congr_ae fun c hc => (link_coord (2 * m + 1) (j + 1) hj c hc).symm
  have stepAny : ∀ j, j + 1 < 2 * m + 1 →
      mi (weight P X Y (2 * m + 1)) J (fun c => link X Y (j + 1) (coord (2 * m + 1) (j + 2) c)) ≤
      mi (weight P X Y (2 * m + 1)) J (fun c => link X Y j (coord (2 * m + 1) (j + 1) c)) +
        condEntropy (weight P X Y (2 * m + 1)) J (first (2 * m + 1)) := by
    intro j hj
    rw [hae j hj]
    refine (mi_le_mi_add_cmi hw J _ fun c => link X Y j (coord (2 * m + 1) (j + 1) c)).trans ?_
    have := cmi_comp_coord_le (X := X) (Y := Y) hP (2 * m + 1) j (by omega) J (link X Y (j + 1))
    linarith
  have stepEven : ∀ j, Even j → j + 1 < 2 * m + 1 →
      mi (weight P X Y (2 * m + 1)) J (fun c => link X Y (j + 1) (coord (2 * m + 1) (j + 2) c)) ≤
      lam * mi (weight P X Y (2 * m + 1)) J
          (fun c => link X Y j (coord (2 * m + 1) (j + 1) c)) +
        (1 + C) * condEntropy (weight P X Y (2 * m + 1)) J (first (2 * m + 1)) := by
    intro j hjeven hj
    rw [hae j hj]
    have hodd : ¬ Even (j + 1) := by
      rw [Nat.even_add_one]
      exact not_not.2 hjeven
    have e1 : (fun c : Chain Ω (2 * m + 1) => link X Y (j + 1) (coord (2 * m + 1) (j + 1) c)) =
        fun c => (Sum.inr (Y (coord (2 * m + 1) (j + 1) c)) : 𝒳 ⊕ 𝒴) := by
      funext c
      simp [link, hodd]
    have e2 : (fun c : Chain Ω (2 * m + 1) => link X Y j (coord (2 * m + 1) (j + 1) c)) =
        fun c => (Sum.inl (X (coord (2 * m + 1) (j + 1) c)) : 𝒳 ⊕ 𝒴) := by
      funext c
      simp [link, hjeven]
    have h1 := hinfo (2 * m + 1) J (coord (2 * m + 1) (j + 1))
      (pmf_fromEnd hP (2 * m + 1) _)
    have h2 := cmi_comp_coord_le (X := X) (Y := Y) hP (2 * m + 1) j (by omega) J Y
    rw [e2] at h2
    have e3 := cmi_comp_injective (p := weight P X Y (2 * m + 1)) (J := J)
      (F := fun c => Y (coord (2 * m + 1) (j + 1) c))
      (S := fun c => X (coord (2 * m + 1) (j + 1) c)) (e := id)
      (e' := (Sum.inl : 𝒳 → 𝒳 ⊕ 𝒴)) Function.injective_id Sum.inl_injective
    simp only [id] at e3
    rw [e3] at h2
    rw [e1, e2, mi_comp_injective Sum.inr_injective, mi_comp_injective Sum.inl_injective]
    have hC1 : 0 ≤ 1 + C := by linarith
    have := mul_le_mul_of_nonneg_left h2 hC1
    linarith
  -- two steps at a time
  have key : ∀ t, t ≤ m →
      mi (weight P X Y (2 * m + 1)) J
        (fun c => link X Y (2 * t) (coord (2 * m + 1) (2 * t + 1) c)) ≤
      lam ^ t * entropy (weight P X Y (2 * m + 1)) J +
        (2 + C) / (1 - lam) * condEntropy (weight P X Y (2 * m + 1)) J
          (first (2 * m + 1)) := by
    have hB : 0 ≤ (2 + C) / (1 - lam) := div_nonneg (by linarith) (by linarith)
    intro t
    induction t with
    | zero =>
      intro _
      have := mi_le_entropy hw J fun c => link X Y (2 * 0) (coord (2 * m + 1) (2 * 0 + 1) c)
      have h0 := mul_nonneg hB hh
      simp only [pow_zero, one_mul]
      linarith
    | succ t ih =>
      intro ht
      have h1 := ih (by omega)
      have h2 := stepEven (2 * t) (even_two_mul t) (by omega)
      have h3 := stepAny (2 * t + 1) (by omega)
      have e : (2 + C) / (1 - lam) * (1 - lam) = 2 + C := by
        field_simp
      have h4 := mul_le_mul_of_nonneg_left h1 hlam0
      have e5 : 2 * (t + 1) = 2 * t + 1 + 1 := by ring
      have e6 : 2 * (t + 1) + 1 = 2 * t + 1 + 2 := by ring
      rw [e6, e5, pow_succ]
      nlinarith [h2, h3, h4, hh, e]
  -- the last member
  have hlast : (last (2 * m + 1) : Chain Ω (2 * m + 1) → Ω) = coord (2 * m + 1) (2 * m + 1) := by
    funext c
    simp [coord, fromEnd_zero]
  have h1 := mi_le_mi_add_cmi hw J (coord (2 * m + 1) (2 * m + 1))
    fun c => link X Y (2 * m) (coord (2 * m + 1) (2 * m + 1) c)
  have h2 := cmi_comp_coord_le (X := X) (Y := Y) hP (2 * m + 1) (2 * m) (by omega) J id
  have h3 := key m le_rfl
  rw [hlast]
  simp only [id] at h2
  linarith

end Chain

end P0158
