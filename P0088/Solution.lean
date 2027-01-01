module

public import Formalized.P0088

/-!
# One rational function defines all henselian valuation rings with a given finite residue field

The theorems of `P0088.Challenge` with their proofs. The proofs are in `Formalized.P0088`.
-/

@[expose] public section

open IsLocalRing Polynomial

universe u

namespace P0088

theorem range_eq_valuationRing {K : Type u} [Field K] (O : ValuationSubring K)
    [HenselianLocalRing O] {q : ℕ} (hq : Nat.card (ResidueField O) = q) (hq₀ : q ≠ 0) :
    (∀ y : K, 1 + (y ^ q - y) ^ 2 ≠ 0) ∧
      Set.range (fun y : K => y / (1 + (y ^ q - y) ^ 2)) = (O : Set K) := by
  obtain ⟨h, h'⟩ := mem_iff_exists_eq_div O hq hq₀
  refine ⟨h, Set.ext fun x => ?_⟩
  rw [SetLike.mem_coe, h', Set.mem_range]
  exact exists_congr fun y => eq_comm

theorem exists_rational_function (q : ℕ) (hq : IsPrimePow q) :
    ∃ f g : ℤ[X], ∀ (K : Type u) [Field K] (O : ValuationSubring K) [HenselianLocalRing O],
      Nat.card (ResidueField O) = q →
        (∀ y : K, aeval y g ≠ 0) ∧
          Set.range (fun y : K => aeval y f / aeval y g) = (O : Set K) :=
  question_3_10 q hq

end P0088
