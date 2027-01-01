module

public import Formalized.P0158.Core
public import Formalized.P0158.StagesExist

/-!
# The bound in a saturated model, for a countable language

`P0158.exists_card_le_rpow_of_saturated`: let `𝕄` be a saturated model of a theory in a countable
language, in which no formula has the independence property, and let `p(w)` be a partial type of
dp-rank at most one. For every formula `φ(w; x)` and every `r > 1` there are a finite part `p₀` of
`p` and a constant `C'` such that `|T| ≤ C' * |S| ^ r` for all finite nonempty sets `S` of points
and all finite sets `T` of realizations of `p₀` with different traces on `S`.
-/

@[expose] public section

universe u v

open FirstOrder FirstOrder.Language Cardinal

namespace P0158

variable {L : Language.{u, v}} {T : L.Theory} {𝕄 : Type (max u v)} [L.Structure 𝕄] [Nonempty 𝕄]
  [𝕄 ⊨ T] {κ : Cardinal.{max u v}} {l m : ℕ} {p : Set (L.Formula (Fin l))}
  [Countable L.Symbols]

/-- **The bound in a saturated model, for a countable language.** -/
theorem exists_card_le_rpow_of_saturated (hκ : ℵ₀ < κ) (h𝕄 : L.IsSaturated κ 𝕄)
    (hdp : T.DpRankLE p 1)
    (hNIP : ∀ (α β : Type) [Finite α] [Finite β] (θ : L.Formula (α ⊕ β)),
      ∃ n, ¬ θ.HasIndependencePropertyAt 𝕄 n)
    (φ : L.Formula (Fin l ⊕ Fin m)) {r : ℝ} (hr : 1 < r) :
    ∃ (p₀ : Finset (L.Formula (Fin l))) (C' : ℝ), (↑p₀ : Set (L.Formula (Fin l))) ⊆ p ∧
      ∀ (S : Finset (Fin m → 𝕄)) (Tt : Finset (Fin l → 𝕄)), S.Nonempty →
        (∀ w ∈ Tt, ∀ ψ ∈ p₀, ψ.Realize w) →
        (∀ w ∈ Tt, ∀ w' ∈ Tt,
          (∀ a ∈ S, φ.Realize (Sum.elim w a) ↔ φ.Realize (Sum.elim w' a)) → w = w') →
        (Tt.card : ℝ) ≤ C' * (S.card : ℝ) ^ r := by
  by_contra hcon
  have hr0 : 0 < r := by linarith
  obtain ⟨st⟩ := exists_stages (φ := φ) (p := p) hNIP (ξ := 1 / r) (by positivity)
    (by rw [div_lt_one hr0]; exact hr) (fun p₀ hp₀ C' => by
      by_contra h
      refine hcon ⟨p₀, C', hp₀, fun S Tt hS hTp hTd => ?_⟩
      by_contra hlt
      exact h ⟨S, Tt, hS, hTp, hTd, by rw [one_div_one_div]; exact not_le.1 hlt⟩)
  exact false_of_stages st hκ h𝕄 hdp hNIP

end P0158
