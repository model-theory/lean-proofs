module

public import Formalized.Common.FiniteEntropy
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# A random pair with little common information

Let `Ω₀` be a finite set with two functions `X₀` and `Y₀`; in the application `Ω₀` is a set of
pairs and these are the two coordinates. For a probability distribution `q` on `Ω₀` and numbers
`lam` and `C` let

`Φ(q) = lam * H(X₀) - H(Y₀) + (1 + C) * H(Y₀ | X₀) - C * E[log d(X₀)]`,

where `d` is a given function. Up to the sign of the last term, which is linear in `q`, this is a
combination of entropies. There is a distribution `q` for which `Φ(q)` is maximal
(`P0158.exists_isMaxOn_Phi`). If a pair `(X, Y)` of random variables on any finite probability
space has such a distribution, then

`I(J; Y) ≤ lam * I(J; X) + (1 + C) * I(J; Y | X)`

for every random variable `J` on this space (`P0158.info_le`). Here the mutual informations are
written as differences of entropies.

The proof compares `Φ` for the distribution of `(X, Y)` with the mean value of `Φ` for the
conditional distributions given the values of `J`.
-/

@[expose] public section

open Finset FiniteEntropy

namespace P0158

variable {A B κ Ω Ω₀ : Type*} [Fintype Ω] [Fintype Ω₀]

/-- The functional `Φ` for the random variables `X` and `Y` on a finite probability space. -/
noncomputable def Phi (lam C : ℝ) (d : A → ℝ) (p : Ω → ℝ) (X : Ω → A) (Y : Ω → B) : ℝ :=
  lam * entropy p X - entropy p Y + (1 + C) * condEntropy p Y X -
    C * ∑ ω, p ω * Real.log (d (X ω))

variable {lam C : ℝ} {d : A → ℝ}

/-- `Φ` depends only on the distribution of the pair. -/
theorem Phi_law (p : Ω → ℝ) (W : Ω → Ω₀) (X₀ : Ω₀ → A) (Y₀ : Ω₀ → B) :
    Phi lam C d (fun g => pmf p W g) X₀ Y₀ = Phi lam C d p (X₀ ∘ W) (Y₀ ∘ W) := by
  rw [Phi, Phi, entropy_law, entropy_law, condEntropy_law,
    sum_law_mul p W fun g => Real.log (d (X₀ g))]
  rfl

/-- The entropy is a continuous function of the distribution. -/
theorem continuous_entropy (f : Ω₀ → A) : Continuous fun q : Ω₀ → ℝ => entropy q f := by
  classical
  have : (fun q : Ω₀ → ℝ => entropy q f) =
      fun q => ∑ a ∈ univ.image f, Real.negMulLog (pmf q f a) := by
    funext q
    exact entropy_eq_sum_negMulLog q f
  rw [this]
  refine continuous_finsetSum _ fun a _ => Real.continuous_negMulLog.comp ?_
  exact continuous_finsetSum _ fun g _ => continuous_apply g

theorem continuous_Phi (lam C : ℝ) (d : A → ℝ) (X₀ : Ω₀ → A) (Y₀ : Ω₀ → B) :
    Continuous fun q : Ω₀ → ℝ => Phi lam C d q X₀ Y₀ := by
  unfold Phi condEntropy
  refine (((continuous_const.mul (continuous_entropy X₀)).sub (continuous_entropy Y₀)).add
    (continuous_const.mul ((continuous_entropy _).sub (continuous_entropy X₀)))).sub
    (continuous_const.mul ?_)
  exact continuous_finsetSum _ fun g _ => (continuous_apply g).mul continuous_const

/-- There is a probability distribution for which `Φ` is maximal. -/
theorem exists_isMaxOn_Phi [Nonempty Ω₀] (lam C : ℝ) (d : A → ℝ) (X₀ : Ω₀ → A) (Y₀ : Ω₀ → B) :
    ∃ q : Ω₀ → ℝ, (∀ g, 0 ≤ q g) ∧ ∑ g, q g = 1 ∧ ∀ q' : Ω₀ → ℝ, (∀ g, 0 ≤ q' g) →
      ∑ g, q' g = 1 → Phi lam C d q' X₀ Y₀ ≤ Phi lam C d q X₀ Y₀ := by
  classical
  obtain ⟨g₀⟩ := ‹Nonempty Ω₀›
  let S : Set (Ω₀ → ℝ) := (Set.pi Set.univ fun _ => Set.Icc 0 1) ∩ {q | ∑ g, q g = 1}
  have hS : IsCompact S := (isCompact_univ_pi fun _ => isCompact_Icc).inter_right
    (isClosed_eq (continuous_finsetSum _ fun g _ => continuous_apply g) continuous_const)
  have hmem : ∀ q : Ω₀ → ℝ, (∀ g, 0 ≤ q g) → ∑ g, q g = 1 → q ∈ S := fun q h0 h1 =>
    ⟨fun g _ => ⟨h0 g, h1 ▸ single_le_sum (fun g _ => h0 g) (mem_univ g)⟩, h1⟩
  obtain ⟨q, hq, hmax⟩ := hS.exists_isMaxOn
    ⟨Pi.single g₀ 1, hmem _ (fun g => by by_cases h : g = g₀ <;> simp [h])
      (by simp)⟩ (continuous_Phi lam C d X₀ Y₀).continuousOn
  exact ⟨q, fun g => (hq.1 g (Set.mem_univ g)).1, hq.2, fun q' h0 h1 => hmax (hmem q' h0 h1)⟩

/-- **The mean value of `Φ` for the conditional distributions** given the values of a random
variable `J`: it is smaller than `Φ` by `lam * I(J; X) - I(J; Y) + (1 + C) * I(J; Y | X)`. -/
theorem sum_pmf_mul_Phi_cond [DecidableEq κ] {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (X : Ω → A)
    (Y : Ω → B) (J : Ω → κ) :
    ∑ z ∈ univ.image J, pmf p J z * Phi lam C d (cond p J z) X Y =
      Phi lam C d p X Y - (lam * (entropy p X - condEntropy p X J) -
        (entropy p Y - condEntropy p Y J) +
        (1 + C) * (condEntropy p Y X - condEntropy p Y fun ω => (X ω, J ω))) := by
  have l := sum_pmf_mul_sum_cond hp J fun ω => Real.log (d (X ω))
  have term : ∀ z, pmf p J z * Phi lam C d (cond p J z) X Y =
      lam * (pmf p J z * entropy (cond p J z) X) - pmf p J z * entropy (cond p J z) Y +
        (1 + C) * (pmf p J z * entropy (cond p J z) (fun ω => (Y ω, X ω)) -
          pmf p J z * entropy (cond p J z) X) -
        C * (pmf p J z * ∑ ω, cond p J z ω * Real.log (d (X ω))) := by
    intro z
    simp only [Phi, condEntropy]
    ring
  have h4 : entropy p (fun ω => ((Y ω, X ω), J ω)) = entropy p fun ω => (Y ω, X ω, J ω) :=
    entropy_congr fun ω ω' => by simp only [Prod.mk.injEq, and_assoc]
  rw [sum_congr rfl fun z _ => term z, sum_sub_distrib, sum_add_distrib, sum_sub_distrib,
    ← mul_sum, ← mul_sum, ← mul_sum, sum_sub_distrib, sum_pmf_mul_entropy_cond hp,
    sum_pmf_mul_entropy_cond hp, sum_pmf_mul_entropy_cond hp, l]
  simp only [Phi, condEntropy, h4]
  ring

/-- **Little common information.** Let the distribution `q` maximize `Φ`, and let `W` be a random
variable with the distribution `q` on a finite probability space. Then for `X = X₀(W)`,
`Y = Y₀(W)` and every random variable `J` on this space
`I(J; Y) ≤ lam * I(J; X) + (1 + C) * I(J; Y | X)`. -/
theorem info_le {q : Ω₀ → ℝ} {X₀ : Ω₀ → A} {Y₀ : Ω₀ → B}
    (hmax : ∀ q' : Ω₀ → ℝ, (∀ g, 0 ≤ q' g) → ∑ g, q' g = 1 →
      Phi lam C d q' X₀ Y₀ ≤ Phi lam C d q X₀ Y₀)
    {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (W : Ω → Ω₀)
    (hW : ∀ g, pmf p W g = q g) (J : Ω → κ) :
    entropy p (Y₀ ∘ W) - condEntropy p (Y₀ ∘ W) J ≤
      lam * (entropy p (X₀ ∘ W) - condEntropy p (X₀ ∘ W) J) +
      (1 + C) * (condEntropy p (Y₀ ∘ W) (X₀ ∘ W) -
        condEntropy p (Y₀ ∘ W) fun ω => ((X₀ ∘ W) ω, J ω)) := by
  classical
  have hq : Phi lam C d q X₀ Y₀ = Phi lam C d p (X₀ ∘ W) (Y₀ ∘ W) := by
    rw [← Phi_law]
    congr 1
    funext g
    exact (hW g).symm
  have h1 : ∀ z, pmf p J z * Phi lam C d (cond p J z) (X₀ ∘ W) (Y₀ ∘ W) ≤
      pmf p J z * Phi lam C d p (X₀ ∘ W) (Y₀ ∘ W) := by
    intro z
    rcases (pmf_nonneg hp J z).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left ?_ h0.le
      rw [← Phi_law, ← hq]
      refine hmax _ (fun g => pmf_nonneg (cond_nonneg hp J z) W g) ?_
      rw [sum_law, sum_cond h0.ne']
  have h2 : ∑ z ∈ univ.image J, pmf p J z * Phi lam C d (cond p J z) (X₀ ∘ W) (Y₀ ∘ W) ≤
      Phi lam C d p (X₀ ∘ W) (Y₀ ∘ W) := by
    refine (sum_le_sum fun z _ => h1 z).trans (le_of_eq ?_)
    rw [← sum_mul, sum_pmf_image, hp1, one_mul]
  rw [sum_pmf_mul_Phi_cond hp] at h2
  linarith

end P0158
