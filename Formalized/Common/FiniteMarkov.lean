module

public import Formalized.Common.FiniteEntropy

/-!
# Conditional independence on finite probability spaces

In the setting of `Formalized.Common.FiniteEntropy`:

* `FiniteEntropy.condEntropy_sub_le_of_condIndep`: if `A` and `S'` are independent given `S`
  (this is stated with entropies), then `I(J; S' | S) ≤ H(J | A)` for every random variable `J`.
* `FiniteEntropy.pmf_extend`, `FiniteEntropy.entropy_extend`: if a new random element is chosen
  with a distribution that depends only on the value of `S`, then the distributions of the old
  random variables do not change.
* `FiniteEntropy.condIndep_extend`: the new random element is independent of every old random
  variable given `S`.
-/

@[expose] public section

open Finset

namespace FiniteEntropy

variable {Ω Ω₂ α σ σ' κ : Type*} [Fintype Ω] [Fintype Ω₂]

/-- If `A` and `S'` are independent given `S`, then `I(J; S' | S) ≤ H(J | A)`. The assumption is
`H(A, S', S) + H(S) = H(A, S) + H(S', S)`. -/
theorem condEntropy_sub_le_of_condIndep {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (A : Ω → α) (S : Ω → σ)
    (S' : Ω → σ') (J : Ω → κ)
    (hCI : entropy p (fun ω => (A ω, S' ω, S ω)) + entropy p S =
      entropy p (fun ω => (A ω, S ω)) + entropy p fun ω => (S' ω, S ω)) :
    condEntropy p S' S - condEntropy p S' (fun ω => (S ω, J ω)) ≤ condEntropy p J A := by
  have h1 := entropy_add_entropy_le hp A S' fun ω => (S ω, J ω)
  have h2 := condEntropy_nonneg hp J fun ω => (A ω, S' ω, S ω)
  have h3 := entropy_add_entropy_le hp J S A
  have e1 : entropy p (fun ω => (J ω, A ω, S' ω, S ω)) =
      entropy p fun ω => (A ω, S' ω, S ω, J ω) :=
    entropy_congr fun ω ω' => by simp only [Prod.mk.injEq]; tauto
  have e2 : entropy p (fun ω => (A ω, S ω, J ω)) = entropy p fun ω => (J ω, S ω, A ω) :=
    entropy_congr fun ω ω' => by simp only [Prod.mk.injEq]; tauto
  have e3 : entropy p (fun ω => (S ω, A ω)) = entropy p fun ω => (A ω, S ω) :=
    entropy_congr fun ω ω' => by simp only [Prod.mk.injEq]; tauto
  simp only [condEntropy] at h2 ⊢
  linarith

variable {p : Ω → ℝ} {S : Ω → σ} {k : σ → Ω₂ → ℝ}

/-- The distribution of an old random variable does not change. -/
theorem pmf_extend (hk1 : ∀ ω, p ω ≠ 0 → ∑ b, k (S ω) b = 1) (F : Ω → α) (a : α) :
    pmf (fun x : Ω × Ω₂ => p x.1 * k (S x.1) x.2) (fun x => F x.1) a = pmf p F a := by
  classical
  simp only [pmf]
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_filter]
  refine sum_congr rfl fun ω _ => ?_
  by_cases hF : F ω = a
  · simp only [hF, ite_true, ← mul_sum]
    by_cases hω : p ω = 0
    · simp [hω]
    · rw [hk1 ω hω, mul_one]
  · simp [hF]

/-- The entropy of an old random variable does not change. -/
theorem entropy_extend (hk1 : ∀ ω, p ω ≠ 0 → ∑ b, k (S ω) b = 1) (F : Ω → α) :
    entropy (fun x : Ω × Ω₂ => p x.1 * k (S x.1) x.2) (fun x => F x.1) = entropy p F := by
  simp only [entropy, pmf_extend hk1]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun ω _ => ?_
  change ∑ y, p ω * k (S ω) y * -Real.log (pmf p F (F ω)) = _
  rw [← sum_mul, ← mul_sum]
  by_cases hω : p ω = 0
  · simp [hω]
  · rw [hk1 ω hω, mul_one]

/-- **The new random element is independent of the old random variables given `S`.** -/
theorem condIndep_extend (hp : ∀ ω, 0 ≤ p ω)
    (hk1 : ∀ ω, p ω ≠ 0 → ∑ b, k (S ω) b = 1) (A : Ω → α) :
    entropy (fun x : Ω × Ω₂ => p x.1 * k (S x.1) x.2) (fun x => (A x.1, x.2, S x.1)) +
      entropy (fun x : Ω × Ω₂ => p x.1 * k (S x.1) x.2) (fun x => S x.1) =
    entropy (fun x : Ω × Ω₂ => p x.1 * k (S x.1) x.2) (fun x => (A x.1, S x.1)) +
      entropy (fun x : Ω × Ω₂ => p x.1 * k (S x.1) x.2) (fun x => (x.2, S x.1)) := by
  classical
  -- the two distributions that involve the new element
  have h3 : ∀ x : Ω × Ω₂, pmf (fun x : Ω × Ω₂ => p x.1 * k (S x.1) x.2)
      (fun x => (A x.1, x.2, S x.1)) (A x.1, x.2, S x.1) =
      pmf p (fun ω => (A ω, S ω)) (A x.1, S x.1) * k (S x.1) x.2 := by
    intro x
    simp only [pmf]
    rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_filter, sum_mul]
    refine sum_congr rfl fun ω _ => ?_
    by_cases h : (A ω, S ω) = (A x.1, S x.1)
    · have hA := (Prod.mk.inj h).1
      have hS := (Prod.mk.inj h).2
      simp only [ite_true, Prod.mk.injEq, hA, hS, true_and, and_true]
      rw [Finset.sum_ite_eq' univ x.2]
      simp
    · have : ∀ b : Ω₂, ¬ (A ω, b, S ω) = (A x.1, x.2, S x.1) := fun b hb =>
        h (Prod.ext (Prod.mk.inj hb).1 (Prod.mk.inj (Prod.mk.inj hb).2).2)
      simp [h, this]
  have h2 : ∀ x : Ω × Ω₂, pmf (fun x : Ω × Ω₂ => p x.1 * k (S x.1) x.2)
      (fun x => (x.2, S x.1)) (x.2, S x.1) = pmf p S (S x.1) * k (S x.1) x.2 := by
    intro x
    simp only [pmf]
    rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_filter, sum_mul]
    refine sum_congr rfl fun ω _ => ?_
    by_cases h : S ω = S x.1
    · simp only [h, ite_true, Prod.mk.injEq, and_true]
      rw [Finset.sum_ite_eq' univ x.2]
      simp
    · have : ∀ b : Ω₂, ¬ (b, S ω) = (x.2, S x.1) := fun b hb => h (Prod.mk.inj hb).2
      simp [h, this]
  have h1 : ∀ x : Ω × Ω₂, pmf (fun x : Ω × Ω₂ => p x.1 * k (S x.1) x.2)
      (fun x => (A x.1, S x.1)) (A x.1, S x.1) = pmf p (fun ω => (A ω, S ω)) (A x.1, S x.1) :=
    fun x => pmf_extend hk1 (fun ω => (A ω, S ω)) _
  have h0 : ∀ x : Ω × Ω₂, pmf (fun x : Ω × Ω₂ => p x.1 * k (S x.1) x.2)
      (fun x => S x.1) (S x.1) = pmf p S (S x.1) := fun x => pmf_extend hk1 S _
  simp only [entropy, h3, h2, h1, h0]
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : p x.1 * k (S x.1) x.2 = 0
  · simp [hx]
  · have hp0 : p x.1 ≠ 0 := left_ne_zero_of_mul hx
    have hk0 : k (S x.1) x.2 ≠ 0 := right_ne_zero_of_mul hx
    have hpos : 0 < p x.1 := lt_of_le_of_ne (hp x.1) (Ne.symm hp0)
    have hu : pmf p (fun ω => (A ω, S ω)) (A x.1, S x.1) ≠ 0 :=
      (pmf_pos hp (fun ω => (A ω, S ω)) hpos).ne'
    have hv : pmf p S (S x.1) ≠ 0 := (pmf_pos hp S hpos).ne'
    rw [Real.log_mul hu hk0, Real.log_mul hv hk0]
    ring

section Information

variable {p : Ω → ℝ} {β γ : Type*}

/-- The mutual information `I(J; F) = H(F) - H(F | J)`. -/
noncomputable def mi (p : Ω → ℝ) (J : Ω → κ) (F : Ω → α) : ℝ :=
  entropy p F - condEntropy p F J

/-- The conditional mutual information `I(J; F | S) = H(F | S) - H(F | S, J)`. -/
noncomputable def cmi (p : Ω → ℝ) (J : Ω → κ) (F : Ω → α) (S : Ω → σ) : ℝ :=
  condEntropy p F S - condEntropy p F fun ω => (S ω, J ω)

/-- Random variables that are equal with probability one have the same entropy. -/
theorem entropy_congr_ae {F F' : Ω → α} (h : ∀ ω, p ω ≠ 0 → F ω = F' ω) :
    entropy p F = entropy p F' := by
  classical
  simp only [entropy]
  refine sum_congr rfl fun ω _ => ?_
  by_cases hω : p ω = 0
  · simp [hω]
  · have hpmf : pmf p F (F ω) = pmf p F' (F' ω) := by
      simp only [pmf]
      rw [Finset.sum_filter, Finset.sum_filter]
      refine sum_congr rfl fun ω' _ => ?_
      by_cases hω' : p ω' = 0
      · simp [hω']
      · rw [h ω hω, h ω' hω']
    rw [hpmf]

theorem mi_le_entropy (hp : ∀ ω, 0 ≤ p ω) (J : Ω → κ) (F : Ω → α) : mi p J F ≤ entropy p J :=
  entropy_sub_condEntropy_le hp F J

/-- `I(J; F) ≤ I(J; G) + I(J; F | G)`. -/
theorem mi_le_mi_add_cmi (hp : ∀ ω, 0 ≤ p ω) (J : Ω → κ) (F : Ω → α) (G : Ω → β) :
    mi p J F ≤ mi p J G + cmi p J F G := by
  have h := entropy_add_entropy_le hp G J F
  have e1 : entropy p (fun ω => (G ω, J ω, F ω)) = entropy p fun ω => (F ω, G ω, J ω) :=
    entropy_congr fun ω ω' => by simp only [Prod.mk.injEq]; tauto
  have e2 : entropy p (fun ω => (G ω, F ω)) = entropy p fun ω => (F ω, G ω) :=
    entropy_congr fun ω ω' => by simp only [Prod.mk.injEq]; tauto
  have e3 : entropy p (fun ω => (J ω, F ω)) = entropy p fun ω => (F ω, J ω) :=
    entropy_congr fun ω ω' => by simp only [Prod.mk.injEq]; tauto
  simp only [mi, cmi, condEntropy]
  linarith

/-- `I(J; g(F) | S) ≤ I(J; F | S)`. -/
theorem cmi_comp_le (hp : ∀ ω, 0 ≤ p ω) (J : Ω → κ) (F : Ω → α) (g : α → β) (S : Ω → σ) :
    cmi p J (fun ω => g (F ω)) S ≤ cmi p J F S := by
  have h := entropy_add_entropy_le hp F J fun ω => (g (F ω), S ω)
  have e1 : entropy p (fun ω => (F ω, J ω, g (F ω), S ω)) =
      entropy p fun ω => (F ω, S ω, J ω) :=
    entropy_congr fun ω ω' => by
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2, -, h4⟩
        exact ⟨h1, h4, h2⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, h3, by rw [h1], h2⟩
  have e2 : entropy p (fun ω => (F ω, g (F ω), S ω)) = entropy p fun ω => (F ω, S ω) :=
    entropy_congr fun ω ω' => by
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨h1, -, h3⟩
        exact ⟨h1, h3⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by rw [h1], h2⟩
  have e3 : entropy p (fun ω => (J ω, g (F ω), S ω)) =
      entropy p fun ω => (g (F ω), S ω, J ω) :=
    entropy_congr fun ω ω' => by simp only [Prod.mk.injEq]; tauto
  simp only [cmi, condEntropy]
  linarith

/-- If `A` and `F` are independent given `S`, then `I(J; F | S) ≤ H(J | A)`. -/
theorem cmi_le_of_condIndep (hp : ∀ ω, 0 ≤ p ω) (A : Ω → γ) (S : Ω → σ) (F : Ω → α) (J : Ω → κ)
    (hCI : entropy p (fun ω => (A ω, F ω, S ω)) + entropy p S =
      entropy p (fun ω => (A ω, S ω)) + entropy p fun ω => (F ω, S ω)) :
    cmi p J F S ≤ condEntropy p J A :=
  condEntropy_sub_le_of_condIndep hp A S F J hCI

theorem mi_congr_ae {J : Ω → κ} {F F' : Ω → α} (h : ∀ ω, p ω ≠ 0 → F ω = F' ω) :
    mi p J F = mi p J F' := by
  simp only [mi, condEntropy]
  rw [entropy_congr_ae h, entropy_congr_ae (F := fun ω => (F ω, J ω))
    (F' := fun ω => (F' ω, J ω)) fun ω hω => by rw [h ω hω]]

theorem cmi_congr_ae {J : Ω → κ} {F F' : Ω → α} {S S' : Ω → σ}
    (hF : ∀ ω, p ω ≠ 0 → F ω = F' ω) (hS : ∀ ω, p ω ≠ 0 → S ω = S' ω) :
    cmi p J F S = cmi p J F' S' := by
  simp only [cmi, condEntropy]
  rw [entropy_congr_ae hS, entropy_congr_ae (F := fun ω => (F ω, S ω))
      (F' := fun ω => (F' ω, S' ω)) fun ω hω => by rw [hF ω hω, hS ω hω],
    entropy_congr_ae (F := fun ω => (S ω, J ω)) (F' := fun ω => (S' ω, J ω))
      fun ω hω => by rw [hS ω hω],
    entropy_congr_ae (F := fun ω => (F ω, S ω, J ω)) (F' := fun ω => (F' ω, S' ω, J ω))
      fun ω hω => by rw [hF ω hω, hS ω hω]]

theorem mi_comp_injective {J : Ω → κ} {F : Ω → α} {e : α → β} (he : Function.Injective e) :
    mi p J (fun ω => e (F ω)) = mi p J F := by
  simp only [mi, condEntropy]
  rw [entropy_congr (X := fun ω => e (F ω)) (X' := F) fun ω ω' => he.eq_iff,
    entropy_congr (X := fun ω => (e (F ω), J ω)) (X' := fun ω => (F ω, J ω))
      fun ω ω' => by simp only [Prod.mk.injEq, he.eq_iff]]

theorem cmi_comp_injective {J : Ω → κ} {F : Ω → α} {S : Ω → σ} {e : α → β} {e' : σ → γ}
    (he : Function.Injective e) (he' : Function.Injective e') :
    cmi p J (fun ω => e (F ω)) (fun ω => e' (S ω)) = cmi p J F S := by
  simp only [cmi, condEntropy]
  rw [entropy_congr (X := fun ω => e' (S ω)) (X' := S) fun ω ω' => he'.eq_iff,
    entropy_congr (X := fun ω => (e (F ω), e' (S ω))) (X' := fun ω => (F ω, S ω))
      fun ω ω' => by simp only [Prod.mk.injEq, he.eq_iff, he'.eq_iff],
    entropy_congr (X := fun ω => (e' (S ω), J ω)) (X' := fun ω => (S ω, J ω))
      fun ω ω' => by simp only [Prod.mk.injEq, he'.eq_iff],
    entropy_congr (X := fun ω => (e (F ω), e' (S ω), J ω)) (X' := fun ω => (F ω, S ω, J ω))
      fun ω ω' => by simp only [Prod.mk.injEq, he.eq_iff, he'.eq_iff]]

/-- `H(J | X) ≤ H(J | X, ι) + H(ι)`. -/
theorem condEntropy_le_condEntropy_pair_add (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    {β : Type*}
    (J : Ω → κ) (X : Ω → α) (ι : Ω → β) :
    condEntropy p J X ≤ condEntropy p J (fun ω => (X ω, ι ω)) + entropy p ι := by
  have h1 := condEntropy_nonneg hp ι fun ω => (J ω, X ω)
  have h2 := condEntropy_le_entropy hp hp1 ι X
  have e1 : entropy p (fun ω => (ι ω, J ω, X ω)) = entropy p fun ω => (J ω, X ω, ι ω) :=
    entropy_congr fun ω ω' => by simp only [Prod.mk.injEq]; tauto
  have e2 : entropy p (fun ω => (ι ω, X ω)) = entropy p fun ω => (X ω, ι ω) :=
    entropy_congr fun ω ω' => by simp only [Prod.mk.injEq]; tauto
  simp only [condEntropy] at h1 h2 ⊢
  linarith

end Information

end FiniteEntropy
