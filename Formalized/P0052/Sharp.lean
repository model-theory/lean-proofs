module

public import Formalized.Common.VCMinimal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Formalized.Common.VCMinimalBasic
import Formalized.Common.VCMinimalMonster
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# P0052: the exponent is best possible

In a VC-minimal theory there are at most `K * |B| ^ n` types of `n`-tuples `x` over a finite
nonempty set `B` in a formula `φ(x; y)`. Here we show that the exponent `n` cannot be replaced by a
smaller one. This is true in every infinite structure `M`, for the formula `x₁ = y ∨ … ∨ x_n = y`,
where `y` is a single variable.

* `P0052.exists_pow_le_ncard_typeOver_equalsSome`: for every `t` there is a set `B` with `n * t`
  elements over which there are at least `t ^ n` types in this formula.
* `P0052.not_exists_ncard_typeOver_equalsSome_le`: so there is no bound of the form `C * |B| ^ s`
  with a real number `s < n`.
* `P0052.not_hasVCDensityLE_equalsSome`: in particular, in a complete theory with an infinite model
  the VC-density of this formula is not at most `d` for any natural number `d < n`.
-/

@[expose] public section

open Set FirstOrder

universe u v w

namespace P0052

variable {L : Language.{u, v}} {T : L.Theory}

/-- The formula `x₁ = y ∨ … ∨ x_n = y`. -/
noncomputable def equalsSome (L : Language.{u, v}) (n : ℕ) : L.Formula (Fin n ⊕ Fin 1) :=
  Language.Formula.iSup fun j : Fin n =>
    (Language.Term.var (.inl j)).equal (Language.Term.var (.inr 0))

theorem realize_equalsSome {M : Type w} [L.Structure M] {n : ℕ} {x : Fin n → M} {y : Fin 1 → M} :
    (equalsSome L n).Realize (Sum.elim x y) ↔ ∃ j, x j = y 0 := by
  simp [equalsSome]

/-- Let `M` be an infinite structure. For every `t` there is a set `B` with `n * t` elements such
that there are at least `t ^ n` types over `B` in the formula `x₁ = y ∨ … ∨ x_n = y`. -/
theorem exists_pow_le_ncard_typeOver_equalsSome (M : Type w) [L.Structure M] [Infinite M]
    (n t : ℕ) : ∃ B : Finset (Fin 1 → M), B.card = n * t ∧
      t ^ n ≤ (range ((equalsSome L n).typeOver (B : Set (Fin 1 → M)))).ncard := by
  -- The set `B` consists of `n` blocks with `t` elements each.
  let e : Fin n × Fin t ↪ M :=
    (finProdFinEquiv.toEmbedding.trans Fin.valEmbedding).trans (Infinite.natEmbedding M)
  let e' : Fin n × Fin t ↪ (Fin 1 → M) := ⟨fun p _ => e p, fun p p' h => e.injective (congrFun h 0)⟩
  let B : Finset (Fin 1 → M) := Finset.univ.map e'
  refine ⟨B, by simp [B], ?_⟩
  -- Every choice of one element from each block gives a different type.
  have hinj : Function.Injective fun g : Fin n → Fin t =>
      (equalsSome L n).typeOver (B : Set (Fin 1 → M)) fun j => e (j, g j) := by
    intro g g' h
    funext j
    have hj : e' (j, g j) ∈
        (equalsSome L n).typeOver (B : Set (Fin 1 → M)) fun j => e (j, g' j) := by
      rw [← show _ = (equalsSome L n).typeOver (B : Set (Fin 1 → M)) fun j => e (j, g' j) from h]
      exact ⟨by simp [B], realize_equalsSome.2 ⟨j, rfl⟩⟩
    obtain ⟨j', hj'⟩ := realize_equalsSome.1 hj.2
    obtain ⟨rfl, h'⟩ := Prod.mk.injEq .. ▸ e.injective hj'
    exact h'.symm
  have := ((equalsSome L n).finite_range_typeOver B.finite_toSet).to_subtype
  have h := Nat.card_le_card_of_injective
    (fun g : Fin n → Fin t => (⟨_, fun j => e (j, g j), rfl⟩ :
      range ((equalsSome L n).typeOver (B : Set (Fin 1 → M)))))
    fun g g' h => hinj (congrArg Subtype.val h)
  rwa [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    Nat.card_coe_set_eq] at h

/-- **The exponent is best possible**, also among the real numbers. In an infinite structure, the
number of types over a finite nonempty set `B` in the formula `x₁ = y ∨ … ∨ x_n = y` is not bounded
by `C * |B| ^ s` if `s < n`. -/
theorem not_exists_ncard_typeOver_equalsSome_le (M : Type w) [L.Structure M] [Infinite M] {n : ℕ}
    {s : ℝ} (hs : s < n) : ¬ ∃ C : ℝ, ∀ B : Finset (Fin 1 → M), B.Nonempty →
      ((range ((equalsSome L n).typeOver (B : Set (Fin 1 → M)))).ncard : ℝ) ≤
        C * (B.card : ℝ) ^ s := by
  rintro ⟨C, hC⟩
  -- There are a number `k ≥ 1` and sets `B` with `k * t` elements over which there are at least
  -- `t ^ n` types.
  obtain ⟨k, hk, H⟩ : ∃ k > 0, ∀ t, ∃ B : Finset (Fin 1 → M), B.card = k * t ∧
      t ^ n ≤ (range ((equalsSome L n).typeOver (B : Set (Fin 1 → M)))).ncard := by
    rcases n.eq_zero_or_pos with rfl | hn
    · refine ⟨1, one_pos, fun t => ?_⟩
      obtain ⟨B, hB⟩ := Infinite.exists_subset_card_eq (Fin 1 → M) t
      refine ⟨B, by rw [hB, one_mul], ?_⟩
      rw [pow_zero]
      exact (ncard_pos ((equalsSome L 0).finite_range_typeOver B.finite_toSet)).2 (range_nonempty _)
    · exact ⟨n, hn, exists_pow_le_ncard_typeOver_equalsSome M n⟩
  -- For large `t` the number `t ^ (n - s)` is greater than `C * k ^ s`.
  obtain ⟨t, ht, ht₀⟩ := (((tendsto_rpow_atTop (sub_pos.2 hs)).comp
    tendsto_natCast_atTop_atTop).eventually_gt_atTop (C * (k : ℝ) ^ s)).and
      (Filter.eventually_gt_atTop 0) |>.exists
  obtain ⟨B, hB, hle⟩ := H t
  have ht' : (0 : ℝ) < t := Nat.cast_pos.2 ht₀
  refine (hC B (Finset.card_pos.1 (hB ▸ Nat.mul_pos hk ht₀))).not_gt ?_
  calc C * (B.card : ℝ) ^ s = C * (k : ℝ) ^ s * (t : ℝ) ^ s := by
        rw [hB, Nat.cast_mul, Real.mul_rpow k.cast_nonneg t.cast_nonneg, mul_assoc]
    _ < (t : ℝ) ^ (n - s : ℝ) * (t : ℝ) ^ s :=
        mul_lt_mul_of_pos_right ht (Real.rpow_pos_of_pos ht' s)
    _ = (t ^ n : ℕ) := by
        rw [← Real.rpow_add ht', sub_add_cancel, Real.rpow_natCast, Nat.cast_pow]
    _ ≤ _ := Nat.cast_le.2 hle

/-- In a complete theory with an infinite model, the VC-density of the formula
`x₁ = y ∨ … ∨ x_n = y` is not at most `d` for any natural number `d < n`. -/
theorem not_hasVCDensityLE_equalsSome (hc : T.IsComplete) (M : Type w) [L.Structure M] [M ⊨ T]
    [Infinite M] {n d : ℕ} (hd : d < n) : ¬ T.HasVCDensityLE (equalsSome L n) d := by
  rw [hc.hasVCDensityLE_iff M]
  rintro ⟨K, hK⟩
  refine not_exists_ncard_typeOver_equalsSome_le (L := L) M (Nat.cast_lt.2 hd) ⟨K, fun B hB => ?_⟩
  have h := hK B hB
  rw [Language.Formula.encard_typeSpace] at h
  rw [Real.rpow_natCast]
  exact_mod_cast h

end P0052
