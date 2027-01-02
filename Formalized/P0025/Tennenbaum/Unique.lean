module

public import Formalized.P0025.Dichotomy.Main

/-!
# P0025: the uniqueness of remainders and exponents

* `P0025.remainder_unique`: in a model of `PA⁻` the remainder of an element modulo a standard number
  is unique.
* `P0025.exponent_unique`: in a model with induction, a product `u ^ m * 2 ^ r` with `u > 0` and a
  standard number `r < m` determines `r`. This is proved by descent.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

universe u

namespace P0025

open Question

variable {M : Type u} [PAMinus M]

/-- The remainder of an element modulo a standard number is unique. -/
theorem remainder_unique {m r r' : ℕ} {q q' : M} (hr : r < m) (hr' : r' < m)
    (h : (m : M) * q + r = m * q' + r') : r = r' := by
  have key : ∀ {q q' : M} {r r' : ℕ}, r < m → q < q' → (m : M) * q + r < m * q' + r' := by
    intro q q' r r' hr hq
    calc (m : M) * q + r < m * q + m := by
          rw [add_comm, add_comm ((m : M) * q)]
          exact add_lt_add_left (Nat.cast_lt.2 hr) _
      _ = m * (q + 1) := by ring
      _ ≤ m * q' := mul_le_mul_right (add_one_le_iff.2 hq) _
      _ ≤ m * q' + r' := le_add_right le_rfl
  rcases lt_trichotomy q q' with hq | rfl | hq
  · exact absurd h (key hr hq).ne
  · exact Nat.cast_injective (add_left_cancel h)
  · exact absurd h (key hr' hq).ne'

/-- The power `t ^ n` of a term. -/
def Trm.pow {α : Type} (t : Trm α) : ℕ → Trm α
  | 0 => .one
  | n + 1 => .mul (t.pow n) t

@[simp]
theorem Trm.val_pow {α : Type} (t : Trm α) (v : α → M) : ∀ n : ℕ, (t.pow n).val v = t.val v ^ n
  | 0 => (pow_zero _).symm
  | n + 1 => by rw [Trm.pow, Trm.val, Trm.val_pow t v n, pow_succ]

section Induction

variable (hind : ∀ (n : ℕ) (φ : lang.BoundedFormula Empty (n + 1)),
  @SatisfiesInduction M (lstr M) n φ)

include hind

/-- Every element is even or odd. -/
theorem even_or_odd' (x : M) : ∃ y, x = 2 * y ∨ x = 2 * y + 1 := by
  let φ : Fml (Fin 1) := .bex (.var 0) (.or (.eq (.var (some 0)) (.mul (.num 2) (.var none)))
    (.eq (.var (some 0)) (.add (.mul (.num 2) (.var none)) .one)))
  have hφ (x : M) : φ.Holds (Fin.snoc (Fin.elim0 : Fin 0 → M) x : Fin 1 → M) ↔
      ∃ y ≤ x, x = 2 * y ∨ x = 2 * y + 1 := by
    refine exists_congr fun y => and_congr Iff.rfl (or_congr ?_ ?_)
    · change _ = ((2 : ℕ) : M) * y ↔ _
      rw [Nat.cast_ofNat]
      rfl
    · change _ = ((2 : ℕ) : M) * y + 1 ↔ _
      rw [Nat.cast_ofNat]
      rfl
  have hs (x : M) (hx : ∃ y ≤ x, x = 2 * y ∨ x = 2 * y + 1) :
      ∃ y ≤ x + 1, x + 1 = 2 * y ∨ x + 1 = 2 * y + 1 := by
    obtain ⟨y, hy, rfl | rfl⟩ := hx
    · exact ⟨y, hy.trans (le_add_right le_rfl), .inr rfl⟩
    · exact ⟨y + 1, by gcongr, .inl (by ring)⟩
  obtain ⟨y, -, h⟩ := (hφ x).1 (induction_fml hind φ Fin.elim0
    ((hφ 0).2 ⟨0, le_rfl, .inl (mul_zero 2).symm⟩)
    (fun x hx => (hφ _).2 (hs x ((hφ x).1 hx))) x)
  exact ⟨y, h⟩

omit hind in
theorem even_ne_odd (x y : M) : 2 * x ≠ 2 * y + 1 := fun h => by
  have := remainder_unique (M := M) (m := 2) (r := 0) (r' := 1) (q := x) (q' := y) two_pos
    one_lt_two (by simpa using h)
  exact absurd this (by decide)

/-- If a power is even, then so is its base. -/
theorem even_of_pow_even {x y : M} {m : ℕ} (h : x ^ m = 2 * y) : ∃ x', x = 2 * x' := by
  obtain ⟨x', h' | rfl⟩ := even_or_odd' hind x
  · exact ⟨x', h'⟩
  · have key : ∀ m : ℕ, ∃ z : M, (2 * x' + 1) ^ m = 2 * z + 1 := fun m => by
      induction m with
      | zero => exact ⟨0, by simp⟩
      | succ m ih =>
        obtain ⟨z, hz⟩ := ih
        exact ⟨2 * z * x' + z + x', by rw [pow_succ, hz]; ring⟩
    obtain ⟨z, hz⟩ := key m
    exact absurd (h.symm.trans hz) (even_ne_odd _ _)

/-- The equation `x ^ m = v ^ m * 2 ^ t` with `0 < t < m` has no solution `x > 0`. -/
theorem pow_ne_pow_mul_two_pow {m t : ℕ} (ht : 0 < t) (htm : t < m) {x v : M} (hx : x ≠ 0) :
    x ^ m ≠ v ^ m * 2 ^ t := by
  let φ : Fml (Fin 1) := .ball (.var 0) (.ball (.var none) (.imp
    (.eq ((Trm.var (some none)).pow m) (.mul ((Trm.var none).pow m) (.num (2 ^ t))))
    (.eq (.var (some none)) .zero)))
  have hφ (y : M) : φ.Holds (Fin.snoc (Fin.elim0 : Fin 0 → M) y : Fin 1 → M) ↔
      ∀ x ≤ y, ∀ v ≤ x, x ^ m = v ^ m * 2 ^ t → x = 0 := by
    refine forall_congr' fun x => imp_congr Iff.rfl (forall_congr' fun v => imp_congr Iff.rfl
      (imp_congr ?_ Iff.rfl))
    simp only [Fml.Holds, Trm.val, Trm.val_pow, Nat.cast_pow, Nat.cast_ofNat]
    rfl
  have h2 : (0 : M) < 2 := two_pos
  have key := induction_fml hind φ Fin.elim0 ((hφ 0).2 fun x hx _ _ _ => nonpos_iff_eq_zero.1 hx)
    (fun y hy => (hφ _).2 fun x hxy v hvx h => ?_) x
  · intro h
    refine hx ((hφ x).1 key x le_rfl v ?_ h)
    by_contra! hlt
    refine absurd h (ne_of_lt ?_)
    calc x ^ m < v ^ m := pow_lt_pow_left₀ hlt (zero_le) (by omega)
      _ ≤ v ^ m * 2 ^ t := le_mul_of_one_le_right (zero_le) (one_le_two.trans
          (le_self_pow₀ one_le_two (by omega)))
  · have hy := (hφ y).1 hy
    obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    obtain ⟨x', rfl⟩ := even_of_pow_even hind (x := x) (m := m) (y := v ^ m * 2 ^ t)
      (by rw [h, pow_succ]; ring)
    obtain ⟨j, rfl⟩ : ∃ j, m = t + 1 + (j + 1) := ⟨m - t - 2, by omega⟩
    have h₁ : v ^ (t + 1 + (j + 1)) = 2 * (2 ^ j * x' ^ (t + 1 + (j + 1))) := by
      refine mul_right_cancel₀ (pow_pos h2 (t + 1)).ne' (h.symm.trans ?_)
      rw [mul_pow, pow_add 2 (t + 1) (j + 1), pow_succ 2 j]
      ring
    obtain ⟨v', rfl⟩ := even_of_pow_even hind h₁
    have h₂ : x' ^ (t + 1 + (j + 1)) = v' ^ (t + 1 + (j + 1)) * 2 ^ (t + 1) := by
      refine mul_left_cancel₀ (pow_pos h2 (t + 1 + (j + 1))).ne' ?_
      rw [← mul_pow, h]
      ring
    by_cases hx' : x' = 0
    · rw [hx', mul_zero]
    · refine absurd (hy x' ?_ v' (le_of_mul_le_mul_left hvx h2) h₂) hx'
      refine lt_add_one_iff.1 (lt_of_lt_of_le ?_ hxy)
      rw [two_mul]
      exact lt_add_of_pos_left _ (pos_iff_ne_zero.2 hx')

/-- **The uniqueness of the exponent.** A product `u ^ m * 2 ^ r` with `u > 0` and a standard number
`r < m` determines `r`. -/
theorem exponent_unique {m r r' : ℕ} (hr : r < m) (hr' : r' < m) {u u' : M} (hu : u ≠ 0)
    (hu' : u' ≠ 0) (h : u ^ m * 2 ^ r = u' ^ m * 2 ^ r') : r = r' := by
  have h2 : (0 : M) < 2 := two_pos
  have key : ∀ {r r' : ℕ} {u u' : M}, r' < m → u ≠ 0 → u ^ m * 2 ^ r = u' ^ m * 2 ^ r' →
      ¬ r < r' := by
    intro r r' u u' hr' hu h hlt
    obtain ⟨t, rfl⟩ : ∃ t, r' = t + r := ⟨r' - r, by omega⟩
    refine pow_ne_pow_mul_two_pow hind (t := t) (m := m) (by omega) (by omega) hu (v := u') ?_
    refine mul_right_cancel₀ (pow_pos h2 r).ne' (h.trans ?_)
    rw [pow_add, mul_assoc]
  exact le_antisymm (not_lt.1 (key hr hu' h.symm)) (not_lt.1 (key hr' hu h))

end Induction

end P0025
