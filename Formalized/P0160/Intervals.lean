module

public import Formalized.P0160.Positions

/-!
# Shifts that fix all positions outside of an interval

There are embeddings of the order of the rational numbers that move one or two positions of an open
interval and fix all numbers outside of the interval (`P0160.exists_shift_interval`,
`P0160.exists_shift_interval_two`). If the interval contains `0`, then a position can be moved on
the same side of `0` by a shift that also fixes `0` (`P0160.System.SameSide.exists_shift_zero`).
-/

@[expose] public section

open P0102 Function

universe w

namespace P0160

/-- There is an order embedding of the rational numbers that moves one position of an open interval
to another one and fixes all numbers outside of the interval. -/
theorem exists_shift_interval {a b p p' : ℚ} (hp : a < p ∧ p < b) (hp' : a < p' ∧ p' < b) :
    ∃ σ : ℚ ↪o ℚ, (∀ x, x ≤ a ∨ b ≤ x → σ x = x) ∧ σ p = p' := by
  have h1 : 0 < (p' - a) / (p - a) := div_pos (by linarith) (by linarith)
  have h2 : 0 < (b - p') / (b - p) := div_pos (by linarith) (by linarith)
  have h3 : (p' - a) / (p - a) * (p - a) = p' - a := div_mul_cancel₀ _ (by linarith)
  have h4 : (b - p') / (b - p) * (b - p) = b - p' := div_mul_cancel₀ _ (by linarith)
  set c := (p' - a) / (p - a)
  set d := (b - p') / (b - p)
  let g (x : ℚ) : ℚ :=
    if x ≤ a then x else if x ≤ p then a + c * (x - a) else if x < b then b - d * (b - x) else x
  have hg : StrictMono g := by
    intro x y hxy
    simp only [g]
    split_ifs <;> first | linarith | nlinarith
  refine ⟨OrderEmbedding.ofStrictMono g hg, fun x hx => ?_, ?_⟩
  · change g x = x
    simp only [g]
    rcases hx with hx | hx
    · simp [hx]
    · rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith)]
  · change g p = p'
    simp only [g]
    rw [ite_eq_right (by linarith), ite_eq_left le_rfl]
    linarith

/-- There is an order embedding that moves two positions of an open interval and fixes all numbers
outside of the interval. -/
theorem exists_shift_interval_two {a b p q p' q' : ℚ} (hp : a < p) (hpq : p < q) (hq : q < b)
    (hp' : a < p') (hpq' : p' < q') (hq' : q' < b) :
    ∃ σ : ℚ ↪o ℚ, (∀ x, x ≤ a ∨ b ≤ x → σ x = x) ∧ σ p = p' ∧ σ q = q' := by
  obtain ⟨σ, hσ, hσq⟩ := exists_shift_interval (a := a) (b := b) ⟨hp.trans hpq, hq⟩
    ⟨hp'.trans hpq', hq'⟩
  have h1 : a < σ p := by
    rw [← hσ a (.inl le_rfl)]
    exact σ.strictMono hp
  have h2 : σ p < q' := by
    rw [← hσq]
    exact σ.strictMono hpq
  obtain ⟨τ, hτ, hτp⟩ := exists_shift_interval (a := a) (b := q') ⟨h1, h2⟩ ⟨hp', hpq'⟩
  refine ⟨σ.trans τ, fun x hx => ?_, hτp, ?_⟩
  · change τ (σ x) = x
    rw [hσ x hx, hτ x (hx.imp_right fun h => hq'.le.trans h)]
  · change τ (σ q) = q'
    rw [hσq, hτ q' (.inr le_rfl)]

namespace System

variable {e : ℝ} {S : System.{w} e} {a b : ℚ}

/-- A shift that fixes the positions in `J` and all positions outside of the interval fixes the
field that belongs to `J`. -/
theorem shift_eq_self_of_mem_sector {σ : ℚ ↪o ℚ} {J : Finset ℚ} (hσ : ∀ x ∈ J, σ x = x)
    (hσ' : ∀ x, x < a ∨ b < x → σ x = x) {c : S.L} (hc : c ∈ S.sector a b J) :
    S.shift σ c = c := by
  obtain ⟨F, hF, hc⟩ := hc
  refine shift_eq_self hc fun x hx => ?_
  rcases Finset.mem_union.1 hx with hx | hx
  exacts [hσ x hx, hσ' x (hF x hx)]

/-- Two positions on the same side of `0`. -/
def SameSide (a b p p' : ℚ) : Prop :=
  (a < p ∧ p < 0 ∧ a < p' ∧ p' < 0) ∨ (0 < p ∧ p < b ∧ 0 < p' ∧ p' < b)

theorem SameSide.symm {x y : ℚ} (h : SameSide a b x y) : SameSide a b y x :=
  h.imp (fun h => ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩) fun h => ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩

/-- A shift that fixes `0` and the positions outside of the interval. -/
theorem SameSide.exists_shift_zero {p p' : ℚ} (h : SameSide a b p p')
    (h0 : a < 0 ∧ 0 < b) : ∃ σ : ℚ ↪o ℚ, (∀ q, q < a ∨ b < q → σ q = q) ∧ σ 0 = 0 ∧ σ p = p' := by
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · obtain ⟨σ, hσ, hσp⟩ := exists_shift_interval ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨σ, fun x hx => hσ x (hx.imp le_of_lt fun h => h0.2.le.trans h.le), hσ 0 (.inr le_rfl),
      hσp⟩
  · obtain ⟨σ, hσ, hσp⟩ := exists_shift_interval ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨σ, fun x hx => hσ x (hx.imp (fun h => h.le.trans h0.1.le) le_of_lt),
      hσ 0 (.inl le_rfl), hσp⟩

end System

end P0160
