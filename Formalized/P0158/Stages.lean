module

public import Formalized.Common.FiniteGibbs
public import Mathlib.ModelTheory.Semantics
public import Mathlib.Order.Filter.AtTopBot.Defs

/-!
# A sequence of random pairs with witnesses

`P0158.Stages p φ lam C` is the result of the first part of the proof, for a partial type `p(w)`
and a formula `φ(w; x)` in a structure `𝕄`. For every `j` there are a finite probability space
`Ω j`, two random points `X` and `Y` (tuples of the length of `x`) and four random tuples
`Z (s, t)` of the length of `w`, with the following properties.

* Every formula of `p` is satisfied by all `Z (s, t)` from some `j` on.
* `φ(Z (s, t); X)` is true exactly for `s = true`, and `φ(Z (s, t); Y)` exactly for `t = true`.
* For every formula `θ(w; v)` and every `ε > 0`, from some `j` on, for every tuple `b` the
  probability that `θ(w; b)` has different truth values for two of the four tuples is at most `ε`.
* `I(J; Y) ≤ lam * I(J; X) + (1 + C) * I(J; Y | X)` for every random variable `J`, also on a
  larger probability space.

`P0158.cprob` is the probability of an event, with classical decidability.
-/

@[expose] public section

universe u v

open FirstOrder FirstOrder.Language FiniteEntropy Filter

namespace P0158

open Classical in
/-- The probability of an event. -/
noncomputable def cprob {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (E : Ω → Prop) : ℝ := prob P E

theorem cprob_eq_prob {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (E : Ω → Prop) [DecidablePred E] :
    cprob P E = prob P E := by
  unfold cprob prob
  exact Finset.sum_congr rfl fun ω _ => by congr

section

variable {Ω : Type*} [Fintype Ω] {P : Ω → ℝ}

theorem cprob_nonneg (hP : ∀ ω, 0 ≤ P ω) (E : Ω → Prop) : 0 ≤ cprob P E := by
  classical
  rw [cprob_eq_prob]
  exact prob_nonneg hP _

theorem cprob_mono (hP : ∀ ω, 0 ≤ P ω) {E E' : Ω → Prop} (h : ∀ ω, 0 < P ω → E ω → E' ω) :
    cprob P E ≤ cprob P E' := by
  classical
  rw [cprob_eq_prob, cprob_eq_prob]
  exact prob_mono hP h

theorem cprob_le_one (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1) (E : Ω → Prop) :
    cprob P E ≤ 1 := by
  classical
  rw [cprob_eq_prob]
  exact prob_le_one hP hP1 _

theorem cprob_true (hP1 : ∑ ω, P ω = 1) : cprob P (fun _ => True) = 1 := by
  simp [cprob, prob, hP1]

theorem cprob_false : cprob P (fun _ => False) = 0 := by
  simp [cprob, prob]

/-- The probability of a finite union is at most the sum of the probabilities. -/
theorem cprob_exists_le (hP : ∀ ω, 0 ≤ P ω) {ι : Type*} (I : Finset ι) (E : ι → Ω → Prop) :
    cprob P (fun ω => ∃ i ∈ I, E i ω) ≤ ∑ i ∈ I, cprob P (E i) := by
  classical
  unfold cprob prob
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases h : ∃ i ∈ I, E i ω
  · obtain ⟨i, hi, hA⟩ := h
    rw [ite_eq_left ⟨i, hi, hA⟩]
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => if E i ω then P ω else 0)
      (fun i _ => by split_ifs <;> simp [hP]) hi)
    simp [hA]
  · rw [ite_eq_right h]
    exact Finset.sum_nonneg fun i _ => by split_ifs <;> simp [hP]

theorem cprob_or_le (hP : ∀ ω, 0 ≤ P ω) (E F : Ω → Prop) :
    cprob P (fun ω => E ω ∨ F ω) ≤ cprob P E + cprob P F := by
  classical
  unfold cprob prob
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  have := hP ω
  by_cases hE : E ω <;> by_cases hF : F ω <;> simp [hE, hF, this]

/-- The probabilities of an event and of its complement have the sum `1`. -/
theorem cprob_add_cprob_not (hP1 : ∑ ω, P ω = 1) (E : Ω → Prop) :
    cprob P E + cprob P (fun ω => ¬ E ω) = 1 := by
  classical
  unfold cprob prob
  rw [← Finset.sum_add_distrib, ← hP1]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hE : E ω <;> simp [hE]

/-- An event of positive probability contains a point of positive probability. -/
theorem exists_of_cprob_pos (hP : ∀ ω, 0 ≤ P ω) {E : Ω → Prop} (h : 0 < cprob P E) :
    ∃ ω, 0 < P ω ∧ E ω := by
  classical
  by_contra hcon
  push Not at hcon
  have : cprob P E = 0 := by
    unfold cprob prob
    refine Finset.sum_eq_zero fun ω _ => ?_
    by_cases hE : E ω
    · rw [ite_eq_left hE]
      exact le_antisymm (not_lt.1 fun hpos => hcon ω hpos hE) (hP ω)
    · rw [ite_eq_right hE]
  linarith

end

variable {L : Language.{u, v}} {𝕄 : Type (max u v)} [L.Structure 𝕄] {l m : ℕ}

/-- **A sequence of random pairs with witnesses.** -/
structure Stages (p : Set (L.Formula (Fin l))) (φ : L.Formula (Fin l ⊕ Fin m)) (lam C : ℝ) where
  /-- The sample space with number `j`. -/
  Ω : ℕ → Type (max u v)
  /-- The sample spaces are finite. -/
  fin : ∀ j, Fintype (Ω j)
  /-- The probability of a point. -/
  P : ∀ j, Ω j → ℝ
  nonneg : ∀ j ω, 0 ≤ P j ω
  sum_one : ∀ j, ∑ ω, P j ω = 1
  /-- The first random point. -/
  X : ∀ j, Ω j → Fin m → 𝕄
  /-- The second random point. -/
  Y : ∀ j, Ω j → Fin m → 𝕄
  /-- The four witnesses. -/
  Z : ∀ j, Ω j → Bool × Bool → Fin l → 𝕄
  realize_p : ∀ ψ ∈ p, ∀ᶠ j in atTop, ∀ ω st, ψ.Realize (Z j ω st)
  realize_X : ∀ j ω st, φ.Realize (Sum.elim (Z j ω st) (X j ω)) ↔ st.1 = true
  realize_Y : ∀ j ω st, φ.Realize (Sum.elim (Z j ω st) (Y j ω)) ↔ st.2 = true
  indist : ∀ (k : ℕ) (θ : L.Formula (Fin l ⊕ Fin k)) (ε : ℝ), 0 < ε → ∀ᶠ j in atTop,
    ∀ b : Fin k → 𝕄, cprob (P j) (fun ω => ∃ st st', ¬ (θ.Realize (Sum.elim (Z j ω st) b) ↔
      θ.Realize (Sum.elim (Z j ω st') b))) ≤ ε
  info : ∀ (j : ℕ) (Ω' : Type (max u v)) [Fintype Ω'] (P' : Ω' → ℝ), (∀ ω, 0 ≤ P' ω) →
    ∑ ω, P' ω = 1 → ∀ W : Ω' → Ω j, (∀ ω, pmf P' W ω = P j ω) →
    ∀ (κ : Type (max u v)) (J : Ω' → κ),
      mi P' J (fun ω => Y j (W ω)) ≤ lam * mi P' J (fun ω => X j (W ω)) +
        (1 + C) * cmi P' J (fun ω => Y j (W ω)) (fun ω => X j (W ω))
  lam_nonneg : 0 ≤ lam
  lam_lt_one : lam < 1
  C_nonneg : 0 ≤ C

attribute [instance] Stages.fin

end P0158
