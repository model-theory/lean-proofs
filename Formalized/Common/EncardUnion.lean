module

public import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Card.Arithmetic

/-!
# A bound for the number of elements of a union

* `Set.encard_biUnion_le_mul`: a union of at most `a` sets with at most `b` elements each has at
  most `a * b` elements. Here `a` and `b` are natural numbers or infinite.
-/

@[expose] public section

namespace Set

/-- A union of at most `a` sets with at most `b` elements each has at most `a * b` elements. -/
theorem encard_biUnion_le_mul {ι α : Type*} {s : Set ι} {t : ι → Set α} {a b : ℕ∞}
    (hs : s.encard ≤ a) (ht : ∀ i ∈ s, (t i).encard ≤ b) : (⋃ i ∈ s, t i).encard ≤ a * b := by
  rcases s.finite_or_infinite with hfin | hinf
  · lift s to Finset ι using hfin
    calc (⋃ i ∈ (s : Set ι), t i).encard ≤ ∑ i ∈ s, (t i).encard := Finset.set_encard_biUnion_le s t
      _ ≤ s.card • b := Finset.sum_le_card_nsmul s _ _ ht
      _ ≤ a * b := by
        rw [nsmul_eq_mul, ← encard_coe_eq_coe_finsetCard]
        gcongr
  · obtain rfl : a = ⊤ := top_le_iff.1 (hinf.encard_eq ▸ hs)
    rcases eq_or_ne b 0 with rfl | hb
    · have : ⋃ i ∈ s, t i = ∅ := by
        simpa using fun i hi => encard_eq_zero.1 (nonpos_iff_eq_zero.1 (ht i hi))
      simp [this]
    · simp [ENat.top_mul hb]

end Set
