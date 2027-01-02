module

public import Formalized.P0149.Evasion
public import Formalized.P0149.Rigidity
public import Formalized.P0149.Slice

/-!
# Quadratic fibres defeat every short list of representatives

For a translate separated from the given list, the direction of any match belongs
to the slice orthogonal to the chosen subspace. On its affine hyperplane, evasion
rules out coverage on enough cosets.
-/

@[expose] public section

open Module Function LinearMap

namespace P0149

noncomputable section

variable {p : ℕ} [Fact p.Prime] {X Y : Type*}
  [AddCommGroup X] [Module (ZMod p) X] [AddCommGroup Y] [Module (ZMod p) Y]
  [Finite X] [Finite Y]

omit [Fact p.Prime] [Module (ZMod p) X] in
theorem misses {A : Set X} {ε : ℝ} (P : X → Prop)
    (hε : ε < freq P) (h : ∀ z, P z → z ∉ A) :
    (Nat.card A : ℝ) < (1 - ε) * Nat.card X := by
  have hp := hε.trans_le (freq_mono (Q := fun z => z ∉ A) h)
  change ε < freq (fun z => ¬z ∈ A) at hp
  rw [freq_not, freq_card] at hp
  have hn : (0 : ℝ) < Nat.card X := by exact_mod_cast Nat.card_pos
  exact (div_lt_iff₀ hn).mp (by linarith)


theorem deficit (B : X →ₗ[ZMod p] X →ₗ[ZMod p] Y) (d : Y) {c K r t : ℕ}
    (hr : HighRank (polar B) r)
    (hb : Expands (polar B) (finrank (ZMod p) Y + c + 1))
    (hm : 2 * ((c + 6) * (K + 1) + c + 10) ≤ finrank (ZMod p) Y)
    (hK : 8 * p ^ (c + 3) ≤ K) (g : Fin t → X)
    (x : X) (ℓ : X →ₗ[ZMod p] ZMod p) (hx : ℓ x = 1) (hg : ∀ i, ℓ (g i) = 0)
    (H : Submodule (ZMod p) X)
    (hd : finrank (ZMod p) (X ⧸ H) < (finrank (ZMod p) Y - 1) *
      (finrank (ZMod p) Y + c + 1))
    (hcut : 3 * finrank (ZMod p) Y + 6 + 2 * finrank (ZMod p) (X ⧸ H) ≤ r) :
    let ε := ((p : ℝ) ^ finrank (ZMod p) Y)⁻¹ / 4
    (Nat.card (covered {v | quad B v = d} ε g x H) : ℝ) < (1 - ε) * Nat.card X := by
  let E := slice (polar B) H
  let a (y : E) := quad B (x - y.val) - quad B x
  obtain ⟨he, ht⟩ := hb.slice_bound (polar_comm B) H hd
  refine misses _ (ht.evasion (ℓ.comp E.subtype) a he hm hK) ?_
  rintro z hz ⟨i, hi⟩
  rw [← cardVec_real p Y] at hi
  obtain ⟨hmem, hval⟩ := rigid B H x (g i) z d hr hcut hi
  let y : E := ⟨x - g i, mem_slice.mpr hmem⟩
  apply hz y
  · change ℓ (x - g i) = 1
    rw [map_sub, hx, hg, sub_zero]
  · change polar B z (x - g i) = quad B (x - (x - g i)) - quad B x
    rw [sub_sub_cancel, hval]

end

end P0149
