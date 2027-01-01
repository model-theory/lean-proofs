module

public import Formalized.P0027.Analysis

/-!
# P0027: one level of a row

We have finitely many states `S i` for the positions, a set `A` of positions (a row of the table),
and an event `X`. The aim is a colouring of the positions of `A` with the following property. If we
prescribe one value at all positions of one colour, and the other value at all positions of a second
colour, then the average of `X` is hardly smaller than before. This is done for all states `S i` and
for many pairs of colours at the same time. A few positions of `A` do not get a colour.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0027

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] {K : Submodel V} {k : ℕ}

/-- If all functions `Ψ κ` with `κ < M` have a small average, then all of them are small at one
place. -/
theorem exists_forall_lt_one {Ψ : V → V → RatIn V} {M n : V} (hn : 0 < n)
    (hΨ : RatOver ⊤ fun v : Fin 2 → V ↦ Ψ (v 0) (v 1)) (h0 : ∀ κ < M, ∀ g < n, 0 ≤ Ψ κ g)
    (h : ∀ κ < M, avg n (Ψ κ) * (2 * M) ≤ 1) : ∃ g < n, ∀ κ < M, Ψ κ g < 1 := by
  rcases (zero_le (a := M)).eq_or_lt with rfl | hM
  · exact ⟨0, hn, by simp⟩
  have hM' : (0 : RatIn V) < M := by exact_mod_cast hM
  have hn' : (0 : RatIn V) < n := by exact_mod_cast hn
  have h₁ : isum (fun g ↦ isum (fun κ ↦ Ψ κ g) M) n < n * 1 := by
    have h₂ : avg n (fun g ↦ isum (fun κ ↦ Ψ κ g) M) ≤ 1 / 2 := by
      have h₃ : avg n (fun g ↦ isum (fun κ ↦ Ψ κ g) M) = isum (fun κ ↦ avg n (Ψ κ)) M := by
        simp only [avg, div_eq_mul_inv]
        rw [isum_comm, isum_mul_right]
      rw [h₃]
      calc isum (fun κ ↦ avg n (Ψ κ)) M ≤ isum (fun _ ↦ 1 / (2 * (M : RatIn V))) M :=
            isum_le_isum (fun κ hκ ↦ (le_div_iff₀ (by positivity)).mpr (h κ hκ)) (by show_over)
              (.const _)
        _ = 1 / 2 := by rw [isum_const]; field_simp
    rw [avg, div_le_iff₀ hn'] at h₂
    linarith
  obtain ⟨g, hg, h₂⟩ := exists_lt_of_isum_lt h₁
  exact ⟨g, hg, fun κ hκ ↦ (le_isum (fun κ hκ ↦ h0 κ hκ g hg) hκ).trans_lt h₂⟩

theorem isum_two_points {C p p' : V} (hp : p < C) (hp' : p' < C) (h : p ≠ p') (a b : RatIn V) :
    isum (fun γ ↦ if γ = p then a else if γ = p' then b else 0) C = a + b := by
  have h₁ : isum (fun γ ↦ if γ = p then a else if γ = p' then b else 0) C =
      isum (fun γ ↦ (if γ = p then a else 0) + if γ = p' then b else 0) C := by
    refine isum_congr fun γ _ ↦ ?_
    by_cases h₁ : γ = p
    · simp [h₁, h]
    · simp [h₁]
  rw [h₁, isum_add, isum_ite_eq a hp, isum_ite_eq b hp']

/-- The average commutes with sums. -/
theorem cav_isum {S : V → V} {E : V → V → RatIn V} (hS : FunOver ⊤ fun v : Fin 1 → V ↦ S (v 0))
    (hE : RatOver ⊤ fun v : Fin 2 → V ↦ E (v 0) (v 1)) (n b : V) :
    cav S n (fun f ↦ isum (fun y ↦ E y f) b) = isum (fun y ↦ cav S n (E y)) b := by
  refine PredOver.ind (P := fun b ↦ cav S n (fun f ↦ isum (fun y ↦ E y f) b) =
    isum (fun y ↦ cav S n (E y)) b) (by show_over) ?_ (fun b ih ↦ ?_) b
  · simp only [isum_zero]
    simpa using cav_mul_left (n := n) hS (F := fun _ ↦ 0) (.const 0) 0
  · rw [isum_succ, ← ih, ← cav_add hS (by show_over) (by show_over)]
    exact cav_congr (fun _ _ ↦ rfl) fun f _ ↦ isum_succ

namespace Moves

variable {S : V → V} {T : V → V → V} {C N : V} {θ : RatIn V} (h : Moves S T C N θ)

include h

/-- The estimate for a large event `F`. We assume that the state of a position is only changed if
the influence of this position is small. -/
theorem avg_change_le {F : V → RatIn V} (hF : RatOver ⊤ fun v : Fin 1 → V ↦ F (v 0))
    (hF1 : ∀ u < pw 2 N, F u ^ 2 ≤ 1)
    (hact : ∀ x < N, S x = 0 → cav S N (fun u ↦ F u * sgn u x) ^ 2 ≤ θ ∨ ∀ γ < C, T x γ = 0) :
    avg (pw C N) (fun g ↦ lin S T C N (fun x ↦ cav S N fun u ↦ F u * sgn u x) g ^ 4) ≤
        4 * θ ^ 2 ∧
      avg (pw C N) (fun g ↦ (cav (st T C g) N F - cav S N F -
        lin S T C N (fun x ↦ cav S N fun u ↦ F u * sgn u x) g) ^ 2) ≤ θ ^ 2 := by
  classical
  have hS := h.defS
  have hT := h.defT
  obtain ⟨s, hs⟩ := exists_dec hF (pw 2 N)
  have e₁ (S' : V → V) : cav S' N F = cav S' N (dec s) :=
    cav_congr (fun _ _ ↦ rfl) fun u hu ↦ (hs u hu).symm
  have e₂ (x : V) : cav S N (fun u ↦ F u * sgn u x) = cav S N fun u ↦ dec s u * sgn u x :=
    cav_congr (fun _ _ ↦ rfl) fun u hu ↦ by rw [hs u hu]
  have h₁ : cav S N (fun u ↦ dec s u ^ 2) ≤ 1 := by
    rw [← cav_const hS (n := N) h.le_two 1]
    exact cav_mono hS (by show_over) (.const 1) fun u hu _ ↦ by rw [hs u hu]; exact hF1 u hu
  obtain ⟨-, -, h₂, h₃⟩ := h.second_moment_dec N le_rfl s
  simp only [e₁, e₂] at hact ⊢
  have hθ := h.nonneg
  refine ⟨?_, h₂.trans (by nlinarith [sq_nonneg θ])⟩
  set a : V → RatIn V := fun x ↦ cav S N fun u ↦ dec s u * sgn u x
  have ha : RatOver ⊤ fun v : Fin 1 → V ↦ a (v 0) := by show_over
  obtain ⟨-, h₄⟩ := h.lin_moments ha le_rfl
  set Θ : V → RatIn V := fun x ↦ avg C fun γ ↦ move S T x γ ^ 2
  have hΘ : RatOver ⊤ fun v : Fin 1 → V ↦ Θ (v 0) := by show_over [move]
  -- the weight of a position is `0`, or its influence is small
  have h₅ (x : V) (hx : x < N) : Θ x * a x ^ 2 ≤ θ * (if S x = 0 then a x ^ 2 else 0) ∧
      Θ x * a x ^ 4 ≤ θ ^ 2 * (if S x = 0 then a x ^ 2 else 0) := by
    have hΘ0 : 0 ≤ Θ x := h.avg_move_sq_nonneg x
    have hΘθ : Θ x ≤ θ := h.avg_move_sq_le hx
    by_cases hSx : S x = 0
    · simp only [hSx, ite_true]
      refine ⟨by gcongr, ?_⟩
      rcases hact x hx hSx with h₆ | h₆
      · calc Θ x * a x ^ 4 = Θ x * (a x ^ 2 * a x ^ 2) := by ring
          _ ≤ θ * (θ * a x ^ 2) := by gcongr
          _ = _ := by ring
      · have : Θ x = 0 := by
          refine (avg_congr (G := fun _ ↦ 0) fun γ hγ ↦ ?_).trans (avg_const h.pos 0)
          simp [move, zeta, h₆ γ hγ]
        rw [this, zero_mul]
        positivity
    · have : Θ x = 0 := by
        refine (avg_congr (G := fun _ ↦ 0) fun γ _ ↦ ?_).trans (avg_const h.pos 0)
        simp [move, hSx]
      simp [this, hSx]
  have h₆ : isum (fun x ↦ Θ x * a x ^ 2) N ≤ θ := by
    calc _ ≤ isum (fun x ↦ θ * (if S x = 0 then a x ^ 2 else 0)) N :=
          isum_le_isum (fun x hx ↦ (h₅ x hx).1) (by show_over) (by show_over)
      _ = θ * isum (fun x ↦ if S x = 0 then a x ^ 2 else 0) N := isum_mul_left _ (by show_over)
      _ ≤ θ * 1 := by gcongr; exact h₃.trans h₁
      _ = θ := by ring
  have h₇ : isum (fun x ↦ Θ x * a x ^ 4) N ≤ θ ^ 2 := by
    calc _ ≤ isum (fun x ↦ θ ^ 2 * (if S x = 0 then a x ^ 2 else 0)) N :=
          isum_le_isum (fun x hx ↦ (h₅ x hx).2) (by show_over) (by show_over)
      _ = θ ^ 2 * isum (fun x ↦ if S x = 0 then a x ^ 2 else 0) N :=
          isum_mul_left _ (by show_over)
      _ ≤ θ ^ 2 * 1 := by gcongr; exact h₃.trans h₁
      _ = θ ^ 2 := by ring
  have h₈ : 0 ≤ isum (fun x ↦ Θ x * a x ^ 2) N :=
    isum_nonneg (fun x _ ↦ mul_nonneg (h.avg_move_sq_nonneg x) (sq_nonneg _)) (by show_over)
  calc _ ≤ 3 * isum (fun x ↦ Θ x * a x ^ 2) N ^ 2 + isum (fun x ↦ Θ x * a x ^ 4) N := h₄
    _ ≤ 3 * θ ^ 2 + θ ^ 2 := by gcongr
    _ = _ := by ring

/-- The estimate for one small event `F`. -/
theorem avg_sq_le {F : V → RatIn V} (hF : RatOver ⊤ fun v : Fin 1 → V ↦ F (v 0))
    (hF1 : ∀ u < pw 2 N, 0 ≤ F u ∧ F u ≤ 1) :
    avg (pw C N) (fun g ↦ cav (st T C g) N F ^ 2) ^ 2 ≤ cav S N F ^ 3 := by
  have hS := h.defS
  have hT := h.defT
  obtain ⟨s, hs⟩ := exists_dec hF (pw 2 N)
  obtain ⟨t, ht⟩ := exists_dec (F := fun g ↦ cav (st T C g) N F) (by show_over [st]) (pw C N)
  have e₁ (S' : V → V) : cav S' N F = cav S' N (dec s) :=
    cav_congr (fun _ _ ↦ rfl) fun u hu ↦ (hs u hu).symm
  have h₁ := h.avg_mul_pow_four_le_dec N le_rfl s t fun u hu ↦ by rw [hs u hu]; exact hF1 u hu
  set ρ := avg (pw C N) (fun g ↦ cav (st T C g) N F ^ 2)
  have h₂ : avg (pw C N) (fun g ↦ cav (st T C g) N (dec s) * dec t g) = ρ :=
    avg_congr fun g hg ↦ by rw [ht g hg, ← e₁]; ring
  have h₃ : avg (pw C N) (fun g ↦ dec t g ^ 2) = ρ := avg_congr fun g hg ↦ by rw [ht g hg]
  rw [h₂, h₃, ← e₁] at h₁
  have h₄ : 0 ≤ cav S N F := cav_nonneg hS hF fun u hu _ ↦ (hF1 u hu).1
  rcases (sq_nonneg ρ).eq_or_lt with h₅ | h₅
  · rw [← h₅]
    positivity
  · refine le_of_mul_le_mul_right ?_ h₅
    calc ρ ^ 2 * ρ ^ 2 = ρ ^ 4 := by ring
      _ ≤ _ := h₁

/-- The estimate for a family of small events. -/
theorem avg_family_le {E : V → V → RatIn V} (hE : RatOver ⊤ fun v : Fin 2 → V ↦ E (v 0) (v 1))
    (hE1 : ∀ y, ∀ u < pw 2 N, 0 ≤ E y u ∧ E y u ≤ 1) {b ℓ : V}
    (hℓ : ∀ u < pw 2 N, isum (fun y ↦ E y u) b ≤ ℓ) {κ : RatIn V} (hκ : 0 ≤ κ)
    (hpot : isum (fun y ↦ cav S N (E y) ^ 2) b ≤ κ ^ 4) :
    avg (pw C N) (fun g ↦ isum (fun y ↦ cav (st T C g) N (E y) ^ 2) b) ≤ ℓ * κ := by
  have hS := h.defS
  have hT := h.defT
  have h₁ (y : V) (hy : y < b) :
      avg (pw C N) (fun g ↦ cav (st T C g) N (E y) ^ 2) ≤ cav S N (E y) * κ := by
    have h₂ := h.avg_sq_le (F := E y) (by show_over) (hE1 y)
    have h₃ : cav S N (E y) ^ 2 ≤ κ ^ 4 :=
      (le_isum (F := fun y ↦ cav S N (E y) ^ 2) (fun _ _ ↦ sq_nonneg _) hy).trans hpot
    have h₄ : 0 ≤ cav S N (E y) := cav_nonneg hS (by show_over) fun u hu _ ↦ (hE1 y u hu).1
    have h₅ : cav S N (E y) ≤ κ ^ 2 := by
      refine le_of_sq_le_sq ?_ (by positivity)
      calc _ ≤ _ := h₃
        _ = _ := by ring
    refine le_of_sq_le_sq ?_ (by positivity)
    calc _ ≤ cav S N (E y) ^ 3 := h₂
      _ = cav S N (E y) ^ 2 * cav S N (E y) := by ring
      _ ≤ cav S N (E y) ^ 2 * κ ^ 2 := by gcongr
      _ = _ := by ring
  have h₂ : avg (pw C N) (fun g ↦ isum (fun y ↦ cav (st T C g) N (E y) ^ 2) b) =
      isum (fun y ↦ avg (pw C N) (fun g ↦ cav (st T C g) N (E y) ^ 2)) b := by
    simp only [avg, div_eq_mul_inv]
    rw [isum_comm (by show_over [st]), isum_mul_right _ (by show_over [st])]
  rw [h₂]
  calc _ ≤ isum (fun y ↦ cav S N (E y) * κ) b := isum_le_isum h₁ (by show_over [st])
    _ = isum (fun y ↦ cav S N (E y)) b * κ := isum_mul_right _
    _ = cav S N (fun u ↦ isum (fun y ↦ E y u) b) * κ := by rw [cav_isum hS hE]
    _ ≤ ℓ * κ := by
      refine mul_le_mul_of_nonneg_right ?_ hκ
      rw [← cav_const hS (n := N) h.le_two (ℓ : RatIn V)]
      exact cav_mono hS (by show_over) (.const _) fun u hu _ ↦ hℓ u hu

end Moves

theorem avg_isum {G : V → V → RatIn V} (hG : RatOver ⊤ fun v : Fin 2 → V ↦ G (v 0) (v 1))
    (n b : V) : avg n (fun g ↦ isum (fun y ↦ G y g) b) = isum (fun y ↦ avg n (G y)) b := by
  simp only [avg, div_eq_mul_inv]
  rw [isum_comm, isum_mul_right]

/-- The power `2 ^ n` as a rational number of the model. -/
noncomputable def tw (n : V) : RatIn V := ((pw 2 n : V) : RatIn V)

@[definable_rule]
protected theorem RatOver.tw {f : (Fin k → V) → V} (hf : FunOver K f) :
    RatOver K fun v ↦ tw (f v) := by show_over [tw]

theorem tw_pos (n : V) : 0 < tw n := by
  rw [tw, ← RatIn.of_zero]
  exact RatIn.of_lt.mpr (pw_pos (by simp) n)

theorem tw_add (m n : V) : tw (m + n) = tw m * tw n := by
  rw [tw, pw_add, RatIn.of_mul]; rfl

theorem tw_mono {m n : V} (h : m ≤ n) : tw m ≤ tw n := RatIn.of_le.mpr (pw_mono (by simp) h)

theorem lt_tw (n : V) : (n : RatIn V) < tw n := RatIn.of_lt.mpr (lt_pw (by simp) n)

theorem one_le_tw (n : V) : 1 ≤ tw n := by
  have := tw_mono (zero_le (a := n))
  rwa [tw, pw_zero, RatIn.of_one] at this

/-- **One colouring for many states.** For every `κ < M` let `T κ` describe a change of the state
`S κ`. Let `F` be a large event, and for every `φ < Φ` let `E φ` be a family of small events. If the
proportion `θ` of the changes is small enough, then there is a colouring `g` such that for all `κ`
the average of `F` is hardly smaller than before, and the small events remain small. -/
theorem exists_colouring {S : V → V → V} {T : V → V → V → V} {C N M : V} {θ : RatIn V}
    (hS : FunOver ⊤ fun v : Fin 2 → V ↦ S (v 0) (v 1))
    (hT : FunOver ⊤ fun v : Fin 3 → V ↦ T (v 0) (v 1) (v 2))
    (h : ∀ κ < M, Moves (S κ) (T κ) C N θ) (hC : 0 < C)
    {F : V → RatIn V} (hF : RatOver ⊤ fun v : Fin 1 → V ↦ F (v 0))
    (hF1 : ∀ u < pw 2 N, F u ^ 2 ≤ 1)
    (hact : ∀ κ < M, ∀ x < N, S κ x = 0 →
      cav (S κ) N (fun u ↦ F u * sgn u x) ^ 2 ≤ θ ∨ ∀ γ < C, T κ x γ = 0)
    {lam : RatIn V} (hlam : 1 ≤ lam) (hsmall : (9 * lam ^ 2 * θ) ^ 2 * (4 * M) ≤ 1)
    {Φ b : V} {E : V → V → V → RatIn V}
    (hE : RatOver ⊤ fun v : Fin 3 → V ↦ E (v 0) (v 1) (v 2))
    (hE1 : ∀ φ y, ∀ u < pw 2 N, 0 ≤ E φ y u ∧ E φ y u ≤ 1) {ℓ z : V → V}
    (hz : FunOver ⊤ fun v : Fin 1 → V ↦ z (v 0))
    (hℓE : ∀ φ < Φ, ∀ u < pw 2 N, isum (fun y ↦ E φ y u) b ≤ ℓ φ) {ε : V → RatIn V}
    (hε0 : ∀ φ < Φ, 0 ≤ ε φ)
    (hpot : ∀ κ < M, ∀ φ < Φ, isum (fun y ↦ cav (S κ) N (E φ y) ^ 2) b ≤ ε φ ^ 4)
    (hεz : ∀ φ < Φ, tw (z φ) * (ℓ φ * ε φ) * (4 * M * Φ) ≤ 1) :
    ∃ g < pw C N, ∀ κ < M, cav (S κ) N F * lam ≤ cav (st (T κ) C g) N F * lam + 1 ∧
      ∀ φ < Φ, isum (fun y ↦ cav (st (T κ) C g) N (E φ y) ^ 2) b * tw (z φ) ≤ 1 := by
  rcases (zero_le (a := M)).eq_or_lt with rfl | hM
  · exact ⟨0, pw_pos hC N, by simp⟩
  have hM' : (0 : RatIn V) < M := by exact_mod_cast hM
  have hlam0 : 0 < lam := by linarith
  -- the three parts of the function that has to be small
  let G₁ (κ g : V) : RatIn V :=
    lin (S κ) (T κ) C N (fun x ↦ cav (S κ) N fun u ↦ F u * sgn u x) g
  let G₂ (κ g : V) : RatIn V := cav (st (T κ) C g) N F - cav (S κ) N F - G₁ κ g
  let G₃ (φ κ g : V) : RatIn V := isum (fun y ↦ cav (st (T κ) C g) N (E φ y) ^ 2) b
  have hG₁ : RatOver ⊤ fun v : Fin 2 → V ↦ G₁ (v 0) (v 1) := by show_over [lin, move]
  have hG₂ : RatOver ⊤ fun v : Fin 2 → V ↦ G₂ (v 0) (v 1) := by show_over [st]
  have hG₃ : RatOver ⊤ fun v : Fin 3 → V ↦ G₃ (v 0) (v 1) (v 2) := by show_over [st]
  let Ψ (κ g : V) : RatIn V := (2 * lam) ^ 4 * G₁ κ g ^ 4 + (2 * lam) ^ 2 * G₂ κ g ^ 2 +
    isum (fun φ ↦ tw (z φ) * G₃ φ κ g) Φ
  have hG₃0 (φ κ g : V) : 0 ≤ G₃ φ κ g :=
    isum_nonneg (fun _ _ ↦ sq_nonneg _) (by show_over [st])
  have hΨ₃ (κ g : V) : 0 ≤ isum (fun φ ↦ tw (z φ) * G₃ φ κ g) Φ :=
    isum_nonneg (fun φ _ ↦ mul_nonneg (tw_pos _).le (hG₃0 φ κ g)) (by show_over)
  obtain ⟨g, hg, hgΨ⟩ := exists_forall_lt_one (Ψ := Ψ) (M := M) (n := pw C N) (pw_pos hC N)
    (by show_over) (fun κ _ g _ ↦ by have := hΨ₃ κ g; positivity) fun κ hκ ↦ by
      obtain ⟨h₁, h₂⟩ := (h κ hκ).avg_change_le hF hF1 (hact κ hκ)
      have h₃ : isum (fun φ ↦ avg (pw C N) fun g ↦ tw (z φ) * G₃ φ κ g) Φ * (4 * M) ≤ 1 := by
        have h₄ (φ : V) (hφ : φ < Φ) : avg (pw C N) (fun g ↦ tw (z φ) * G₃ φ κ g) ≤
            tw (z φ) * (ℓ φ * ε φ) := by
          rw [avg_mul_left _ (by show_over)]
          exact mul_le_mul_of_nonneg_left ((h κ hκ).avg_family_le (E := E φ) (by show_over)
            (hE1 φ) (hℓE φ hφ) (hε0 φ hφ) (hpot κ hκ φ hφ)) (tw_pos _).le
        rcases (zero_le (a := Φ)).eq_or_lt with rfl | hΦ
        · simp
        have hΦ' : (0 : RatIn V) < Φ := by exact_mod_cast hΦ
        calc _ ≤ isum (fun _ ↦ 1 / (4 * M * Φ : RatIn V)) Φ * (4 * M) := by
              refine mul_le_mul_of_nonneg_right (isum_le_isum (fun φ hφ ↦ (h₄ φ hφ).trans ?_)
                (by show_over) (.const _)) (by positivity)
              exact (le_div_iff₀ (by positivity)).mpr (hεz φ hφ)
          _ = 1 := by rw [isum_const]; field_simp
      have h₄ : avg (pw C N) (Ψ κ) = (2 * lam) ^ 4 * avg (pw C N) (fun g ↦ G₁ κ g ^ 4) +
          (2 * lam) ^ 2 * avg (pw C N) (fun g ↦ G₂ κ g ^ 2) +
            isum (fun φ ↦ avg (pw C N) fun g ↦ tw (z φ) * G₃ φ κ g) Φ := by
        rw [← avg_isum (by show_over), ← avg_mul_left _ (by show_over),
          ← avg_mul_left _ (by show_over), ← avg_add (by show_over) (by show_over),
            ← avg_add (by show_over) (by show_over)]
      have h₅ : (2 * lam) ^ 4 * (4 * θ ^ 2) + (2 * lam) ^ 2 * θ ^ 2 ≤ (9 * lam ^ 2 * θ) ^ 2 := by
        have : lam ^ 2 ≤ lam ^ 4 := pow_le_pow_right₀ hlam (by norm_num)
        nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg θ), sq_nonneg (lam ^ 2 * θ)]
      rw [h₄]
      have h₆ : ((2 * lam) ^ 4 * avg (pw C N) (fun g ↦ G₁ κ g ^ 4) +
          (2 * lam) ^ 2 * avg (pw C N) (fun g ↦ G₂ κ g ^ 2)) * (4 * M) ≤ 1 := by
        refine le_trans (mul_le_mul_of_nonneg_right (le_trans ?_ h₅) (by positivity)) hsmall
        gcongr
      linarith
  refine ⟨g, hg, fun κ hκ ↦ ?_⟩
  have h₁ : Ψ κ g < 1 := hgΨ κ hκ
  have h₂ := hΨ₃ κ g
  have h₃ : (2 * lam * G₁ κ g) ^ 4 < 1 := by
    have h₄ : 0 ≤ (2 * lam) ^ 2 * G₂ κ g ^ 2 := by positivity
    have h₅ : (2 * lam * G₁ κ g) ^ 4 = (2 * lam) ^ 4 * G₁ κ g ^ 4 := by ring
    linarith
  have h₄ : (2 * lam * G₂ κ g) ^ 2 < 1 := by
    have h₄ : 0 ≤ (2 * lam) ^ 4 * G₁ κ g ^ 4 := by positivity
    have h₅ : (2 * lam * G₂ κ g) ^ 2 = (2 * lam) ^ 2 * G₂ κ g ^ 2 := by ring
    linarith
  refine ⟨?_, fun φ hφ ↦ ?_⟩
  · have h₅ : |2 * lam * G₁ κ g| < 1 := by
      rwa [← pow_lt_one_iff_of_nonneg (abs_nonneg _) (n := 4) (by norm_num), pow_abs,
        abs_of_nonneg (by positivity)]
    have h₆ : |2 * lam * G₂ κ g| < 1 := (sq_lt_one_iff_abs_lt_one _).mp h₄
    have h₇ : cav (st (T κ) C g) N F = cav (S κ) N F + G₁ κ g + G₂ κ g := by
      simp only [G₂]; ring
    rw [abs_lt] at h₅ h₆
    rw [h₇]
    nlinarith
  · have h₅ : tw (z φ) * G₃ φ κ g ≤ isum (fun φ ↦ tw (z φ) * G₃ φ κ g) Φ :=
      le_isum (fun φ _ ↦ mul_nonneg (tw_pos _).le (hG₃0 φ κ g)) hφ (by show_over)
    have h₆ : 0 ≤ (2 * lam) ^ 2 * G₂ κ g ^ 2 := by positivity
    have h₇ : 0 ≤ (2 * lam) ^ 4 * G₁ κ g ^ 4 := by positivity
    rw [mul_comm]
    linarith

end P0027
