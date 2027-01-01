module

public import Formalized.P0117.Hahn

/-!
# P0117: constant series have constant coefficients

This file has the central computation of the proof that a vector field of the special form of
`P0117.Frame` has no new constants. It concerns a derivation `𝔇 = δ + T₁ E₁ + T₂ E₂` of the field of
Hahn series `K⟦Γ⟧`. The coefficients of `T₁` and `T₂` are constants. The leading term of `T₁` has a
negative exponent of weight zero (this comes from the pole of the vector field), and all exponents
of `T₂` have weight at least one (this comes from the zero of the vector field).

The theorem `P0117.coeff_mem_constants` says that `𝔇 G = 0` implies that all coefficients of `G` are
constants. The proof looks at the leading exponent of `G`, and then at the least exponent with a
coefficient that is not constant.
-/

@[expose] public section

open HahnSeries

namespace P0117

section Coefficients

variable {k K Γ : Type*} [Field k] [Field K] [CharZero K] [Algebra k K]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- **The coefficients of a constant series are constants.** Let `𝔇 = δ + T₁ E₁ + T₂ E₂` be a
derivation of `K⟦Γ⟧`, where the coefficients of `T₁` and `T₂` are constants. We suppose that the
weight `w₁` is monotone, and that `w₁ e = 0` for an element `e > 0`. The leading term of `T₁` has
the exponent `-e`, and all exponents of `T₂` have weight at least `1`. If `𝔇 G = 0`, then all
coefficients of `G` are constants. -/
theorem coeff_mem_constants {δ : Derivation k K K} {w₁ w₂ : Γ →+ ℚ} (hw : Monotone w₁) {e : Γ}
    (he : 0 < e) (hwe : w₁ e = 0) {T₁ T₂ : K⟦Γ⟧} (h₁ : ∀ γ, T₁.coeff γ ∈ constants δ)
    (h₂ : ∀ γ, T₂.coeff γ ∈ constants δ) (hT₁ : ∀ γ < -e, T₁.coeff γ = 0)
    (hT₁' : T₁.coeff (-e) ≠ 0) (hT₂ : ∀ γ, w₁ γ < 1 → T₂.coeff γ = 0) {G : K⟦Γ⟧}
    (hG : seriesDeriv δ T₁ w₁ T₂ w₂ G = 0) (γ : Γ) : G.coeff γ ∈ constants δ := by
  by_contra hγ
  have hwe' : w₁ (-e) = 0 := by rw [map_neg, hwe, neg_zero]
  have hcoeff : ∀ γ, δ (G.coeff γ) + (T₁ * weight k K w₁ G).coeff γ +
      (T₂ * weight k K w₂ G).coeff γ = 0 := fun γ => by
    rw [← coeff_seriesDeriv, hG, coeff_zero]
  have hrat : ∀ q : ℚ, (q : K) ∈ constants δ := fun q => SubfieldClass.ratCast_mem _ q
  -- The exponents that occur in `T₁`, in `T₂` and in `G`.
  have hT₁e : ∀ α, T₁.coeff α ≠ 0 → -e ≤ α := fun α hα => not_lt.1 fun h => hα (hT₁ α h)
  have hT₂e : ∀ α, T₂.coeff α ≠ 0 → 1 ≤ w₁ α := fun α hα => not_lt.1 fun h => hα (hT₂ α h)
  have hT₂e' : ∀ α, T₂.coeff α ≠ 0 → -e < α := fun α hα => by
    by_contra h
    have h1 := (hT₂e α hα).trans (hw (not_lt.1 h))
    rw [hwe'] at h1
    exact absurd h1 (by norm_num)
  have hGo : ∀ β, G.coeff β ≠ 0 → G.order ≤ β := fun β hβ => order_le_of_coeff_ne_zero hβ
  have hG0 : G.coeff G.order ≠ 0 := by
    rw [Ne, coeff_order_eq_zero]
    rintro rfl
    exact hγ (by rw [coeff_zero]; exact zero_mem _)
  -- The weight of the leading exponent of `G` is zero.
  have h0 : w₁ G.order = 0 := by
    have h1 : G.coeff (-e + G.order) = 0 :=
      coeff_eq_zero_of_lt_order (by rw [neg_add_lt_iff_lt_add]; exact lt_add_of_pos_left _ he)
    have h2 := coeff_mul_sub_mem ⊥ (S := T₁) (x := weight k K w₁ G) (α₀ := -e) (β₀ := G.order)
      fun α β hαβ hα => by
        rw [AddSubgroup.mem_bot, coeff_weight]
        by_contra h3
        have h4 := (hT₁e α (left_ne_zero_of_mul h3)).lt_of_ne hα.symm
        have h5 := hGo β (right_ne_zero_of_mul (right_ne_zero_of_mul h3))
        exact absurd hαβ (add_lt_add_of_lt_of_le h4 h5).ne'
    have h3 := coeff_mul_mem ⊥ (S := T₂) (x := weight k K w₂ G) (γ := -e + G.order)
      fun α β hαβ => by
        rw [AddSubgroup.mem_bot, coeff_weight]
        by_contra h3
        have h4 := hT₂e' α (left_ne_zero_of_mul h3)
        have h5 := hGo β (right_ne_zero_of_mul (right_ne_zero_of_mul h3))
        exact absurd hαβ (add_lt_add_of_lt_of_le h4 h5).ne'
    rw [AddSubgroup.mem_bot] at h2 h3
    have h4 := hcoeff (-e + G.order)
    rw [h1, map_zero, zero_add, h3, add_zero, sub_eq_zero.1 h2, coeff_weight] at h4
    have h5 := (mul_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left hT₁')).resolve_right hG0
    exact_mod_cast h5
  -- Let `ρ` be the least exponent with a coefficient that is not constant.
  set ρ := (coeffDerivation δ G).order with hρ
  have hρ1 : δ (G.coeff ρ) ≠ 0 := by
    have h1 : (coeffDerivation δ G).coeff ρ ≠ 0 := by
      rw [Ne, hρ, coeff_order_eq_zero]
      intro h1
      exact hγ (by rw [mem_constants, ← coeff_coeffDerivation, h1, coeff_zero])
    rwa [coeff_coeffDerivation] at h1
  have hρ2 : ∀ β < ρ, G.coeff β ∈ constants δ := fun β hβ => by
    rw [mem_constants, ← coeff_coeffDerivation]
    exact coeff_eq_zero_of_lt_order hβ
  have hρ3 : G.coeff ρ ≠ 0 := fun h => hρ1 (by rw [h, map_zero])
  have hwG : ∀ β, G.coeff β ≠ 0 → 0 ≤ w₁ β := fun β hβ => h0 ▸ hw (hGo β hβ)
  rcases (hwG ρ hρ3).eq_or_lt with h1 | h1
  · -- If the weight of `ρ` is zero, look at the coefficient at `ρ`.
    have h2 := coeff_mul_mem ⊥ (S := T₁) (x := weight k K w₁ G) (γ := ρ) fun α β hαβ => by
      rw [AddSubgroup.mem_bot, coeff_weight]
      by_contra h3
      have h4 := hw (hT₁e α (left_ne_zero_of_mul h3))
      have h5 := hwG β (right_ne_zero_of_mul (right_ne_zero_of_mul h3))
      have h6 : w₁ β ≠ 0 := fun h => left_ne_zero_of_mul (right_ne_zero_of_mul h3) (by simp [h])
      have h7 : w₁ α + w₁ β = 0 := by rw [← map_add, hαβ, h1]
      rw [hwe'] at h4
      exact h6 (by linarith)
    have h3 := coeff_mul_mem ⊥ (S := T₂) (x := weight k K w₂ G) (γ := ρ) fun α β hαβ => by
      rw [AddSubgroup.mem_bot, coeff_weight]
      by_contra h3
      have h4 := hT₂e α (left_ne_zero_of_mul h3)
      have h5 := hwG β (right_ne_zero_of_mul (right_ne_zero_of_mul h3))
      have h7 : w₁ α + w₁ β = 0 := by rw [← map_add, hαβ, h1]
      linarith
    rw [AddSubgroup.mem_bot] at h2 h3
    have h4 := hcoeff ρ
    rw [h2, h3, add_zero, add_zero] at h4
    exact hρ1 h4
  · -- If the weight of `ρ` is positive, look at the coefficient at `ρ - e`.
    let A : AddSubgroup K := (constants δ).toSubfield.toSubring.toAddSubgroup
    have hA : ∀ x, x ∈ A ↔ x ∈ constants δ := fun x => Iff.rfl
    have h2 : δ (G.coeff (-e + ρ)) = 0 :=
      hρ2 _ (by rw [neg_add_lt_iff_lt_add]; exact lt_add_of_pos_left _ he)
    have h3 := coeff_mul_sub_mem A (S := T₁) (x := weight k K w₁ G) (α₀ := -e) (β₀ := ρ)
      fun α β hαβ hα => by
        rw [hA, coeff_weight]
        by_cases h3 : T₁.coeff α = 0
        · rw [h3, zero_mul]; exact zero_mem _
        have h4 := (hT₁e α h3).lt_of_ne hα.symm
        have h5 : β < ρ := not_le.1 fun h => absurd hαβ (add_lt_add_of_lt_of_le h4 h).ne'
        exact mul_mem (h₁ α) (mul_mem (hrat _) (hρ2 β h5))
    have h4 := coeff_mul_mem A (S := T₂) (x := weight k K w₂ G) (γ := -e + ρ)
      fun α β hαβ => by
        rw [hA, coeff_weight]
        by_cases h3 : T₂.coeff α = 0
        · rw [h3, zero_mul]; exact zero_mem _
        have h4 := hT₂e' α h3
        have h5 : β < ρ := not_le.1 fun h => absurd hαβ (add_lt_add_of_lt_of_le h4 h).ne'
        exact mul_mem (h₂ α) (mul_mem (hrat _) (hρ2 β h5))
    have h5 := hcoeff (-e + ρ)
    rw [h2, zero_add] at h5
    rw [eq_neg_of_add_eq_zero_left h5] at h3
    have h6 : T₁.coeff (-e) * ((w₁ ρ : K) * G.coeff ρ) ∈ A := by
      have h7 := A.neg_mem (A.add_mem h3 h4)
      rwa [coeff_weight, show ∀ x y : K, -(-x - y + x) = y by intros; ring] at h7
    have h8 : (w₁ ρ : K) ≠ 0 := by exact_mod_cast h1.ne'
    refine hρ1 (mem_constants.1 ?_)
    have h9 : G.coeff ρ = (T₁.coeff (-e) * (w₁ ρ : K))⁻¹ *
        (T₁.coeff (-e) * ((w₁ ρ : K) * G.coeff ρ)) := by
      field_simp
    rw [h9]
    exact mul_mem (inv_mem (mul_mem (h₁ _) (hrat _))) ((hA _).1 h6)

end Coefficients

end P0117
