module

public import Formalized.Common.VCMinimal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Real
import Formalized.Common.VCMinimalBasic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The VC-density as an infimum

Let `φ(x; y)` be a formula in a theory `T`. The file `Formalized.Common.VCMinimal` defines what it
means that `φ` has VC-density at most `d` for a natural number `d`: there are at most `K * |B| ^ d`
types over `B` in the formula `φ`, for all finite nonempty sets `B` and a constant `K`. Most authors
define the VC-density as a real number or `∞`, namely as the infimum of the possible exponents. This
file contains this definition.

* `FirstOrder.Language.Theory.HasVCExponent`: the real number `r` is a possible exponent.
* `FirstOrder.Language.Theory.vcDensity`: the VC-density of a formula, an element of `[0, ∞]`.
* `FirstOrder.Language.Theory.vc`: the function `vc^T` of M. Aschenbrenner, A. Dolich, D. Haskell,
  D. Macpherson and S. Starchenko, *Vapnik–Chervonenkis density in some theories without the
  independence property, I*, Trans. Amer. Math. Soc. 368 (2016), arXiv:1109.5438v1, Section 3.2. Its
  value at `n` is the supremum of the VC-densities of all formulas in which the tuple whose types
  are counted has length `n`.

In all these definitions we count the types of the tuple `x` over a finite set of tuples `y`, as in
`FirstOrder.Language.Theory.HasVCDensityLE`. Aschenbrenner et al. count the sets `{a ∈ A | φ(a; b)}`
for a finite set `A` of tuples `x` and all tuples `b`. So the two tuples have the opposite roles
there, and the number `n` is the length of the tuple `y` of parameters. This makes no difference for
the function `vc^T`, because its definition refers to all formulas.

## Main results

* `FirstOrder.Language.Theory.hasVCDensityLE_iff_hasVCExponent`: the VC-density of `φ` is at most
  `d` in the sense of `Formalized.Common.VCMinimal` if and only if `d` is a possible exponent.
* `FirstOrder.Language.Theory.vcDensity_le_iff`: the VC-density is at most `d` if and only if
  `d + ε` is a possible exponent for every `ε > 0`.
* `FirstOrder.Language.Theory.natCast_le_vc`: if `T` has an infinite model, then `n ≤ vc^T(n)`.
-/

@[expose] public section

open scoped NNReal ENNReal

universe u v w

namespace FirstOrder.Language

variable {L : Language.{u, v}}

namespace Theory

variable (T : L.Theory)

/-- The real number `r` is a **possible exponent** for the formula `φ(x; y)` in the theory `T`:
there is a constant `C` such that in every model of `T` there are at most `C * |B| ^ r` types over
`B` in the formula `φ`, for every finite nonempty set `B` of tuples. -/
def HasVCExponent {α β : Type} (φ : L.Formula (α ⊕ β)) (r : ℝ) : Prop :=
  ∃ C : ℝ, ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T] (B : Finset (β → M)),
    B.Nonempty → ((Set.range (φ.typeOver (M := M) B)).ncard : ℝ) ≤ C * (B.card : ℝ) ^ r

/-- The **VC-density** of the formula `φ(x; y)` in the theory `T`: the infimum of all possible
exponents `r ≥ 0`. It is `∞` if there is no possible exponent. -/
noncomputable def vcDensity {α β : Type} (φ : L.Formula (α ⊕ β)) : ℝ≥0∞ :=
  ⨅ (r : ℝ≥0) (_ : T.HasVCExponent φ r), (r : ℝ≥0∞)

/-- The function **`vc^T`** of the theory `T`: `T.vc n` is the supremum of the VC-densities of all
formulas `φ(x; y)` in which the tuple `x`, whose types are counted, has length `n`. -/
noncomputable def vc (n : ℕ) : ℝ≥0∞ := ⨆ (m : ℕ) (φ : L.Formula (Fin n ⊕ Fin m)), T.vcDensity φ

variable {T} {α β : Type} {φ : L.Formula (α ⊕ β)}

/-- Every number that is larger than a possible exponent is a possible exponent. -/
theorem HasVCExponent.mono {r r' : ℝ} (h : T.HasVCExponent φ r) (hr : r ≤ r') :
    T.HasVCExponent φ r' := by
  obtain ⟨C, hC⟩ := h
  refine ⟨|C|, fun M _ _ _ B hB => (hC M B hB).trans ?_⟩
  have h1 : (1 : ℝ) ≤ B.card := by exact_mod_cast hB.card_pos
  exact mul_le_mul (le_abs_self C) (Real.rpow_le_rpow_of_exponent_le h1 hr) (by positivity)
    (abs_nonneg C)

/-- The formula `φ` has VC-density at most `d` in the sense of
`FirstOrder.Language.Theory.HasVCDensityLE` if and only if `d` is a possible exponent. -/
theorem hasVCDensityLE_iff_hasVCExponent {d : ℕ} :
    T.HasVCDensityLE φ d ↔ T.HasVCExponent φ d := by
  constructor
  · rintro ⟨K, hK⟩
    refine ⟨K, fun M _ _ _ B hB => ?_⟩
    rw [Real.rpow_natCast]
    exact_mod_cast hK M B hB
  · rintro ⟨C, hC⟩
    refine ⟨⌈C⌉₊, fun M _ _ _ B hB => ?_⟩
    have h1 := hC M B hB
    rw [Real.rpow_natCast] at h1
    have h2 : C * (B.card : ℝ) ^ d ≤ ⌈C⌉₊ * (B.card : ℝ) ^ d := by
      gcongr
      exact Nat.le_ceil C
    exact_mod_cast h1.trans h2

theorem HasVCExponent.vcDensity_le {r : ℝ≥0} (h : T.HasVCExponent φ r) : T.vcDensity φ ≤ r :=
  iInf₂_le r h

/-- The VC-density of `φ` is at most `d` if and only if `d + ε` is a possible exponent for every
`ε > 0`. -/
theorem vcDensity_le_iff {d : ℝ≥0} :
    T.vcDensity φ ≤ d ↔ ∀ ε : ℝ, 0 < ε → T.HasVCExponent φ (d + ε) := by
  constructor
  · intro h ε hε
    have h1 : T.vcDensity φ < (d + ⟨ε, hε.le⟩ : ℝ≥0) :=
      h.trans_lt (ENNReal.coe_lt_coe.2 (lt_add_of_pos_right d hε))
    obtain ⟨r, h2⟩ := iInf_lt_iff.1 h1
    obtain ⟨hr, hr'⟩ := iInf_lt_iff.1 h2
    exact hr.mono (NNReal.coe_le_coe.2 (ENNReal.coe_lt_coe.1 hr').le)
  · intro h
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    rw [← ENNReal.coe_add]
    exact HasVCExponent.vcDensity_le (by exact_mod_cast h ε hε)

end Theory

/-! ### The smallest possible values of `vc^T` -/

/-- The formula `x₁ = y ∨ … ∨ x_n = y`, where `y` is a single variable. -/
noncomputable def Formula.equalsSome (L : Language.{u, v}) (n : ℕ) : L.Formula (Fin n ⊕ Fin 1) :=
  Formula.iSup fun j : Fin n => (Term.var (.inl j)).equal (Term.var (.inr 0))

theorem Formula.realize_equalsSome {M : Type w} [L.Structure M] {n : ℕ} {x : Fin n → M}
    {y : Fin 1 → M} : (Formula.equalsSome L n).Realize (Sum.elim x y) ↔ ∃ j, x j = y 0 := by
  simp [Formula.equalsSome]

/-- Let `M` be an infinite structure. For every `t` there is a set `B` with `n * t` elements such
that there are at least `t ^ n` types over `B` in the formula `x₁ = y ∨ … ∨ x_n = y`. The set
consists of `n` blocks with `t` elements each, and every choice of one element from each block gives
a different type. -/
theorem Formula.exists_pow_le_ncard_equalsSome (M : Type w) [L.Structure M] [Infinite M]
    (n t : ℕ) : ∃ B : Finset (Fin 1 → M), B.card = n * t ∧
      t ^ n ≤ (Set.range ((Formula.equalsSome L n).typeOver (B : Set (Fin 1 → M)))).ncard := by
  let e : Fin n × Fin t ↪ M :=
    (finProdFinEquiv.toEmbedding.trans Fin.valEmbedding).trans (Infinite.natEmbedding M)
  let e' : Fin n × Fin t ↪ (Fin 1 → M) := ⟨fun p _ => e p, fun p p' h => e.injective (congrFun h 0)⟩
  let B : Finset (Fin 1 → M) := Finset.univ.map e'
  have hB (p) : e' p ∈ (B : Set (Fin 1 → M)) := by simp [B]
  refine ⟨B, by simp [B], ?_⟩
  let F : (Fin n → Fin t) → Set (Fin 1 → M) := fun g =>
    (Formula.equalsSome L n).typeOver (B : Set (Fin 1 → M)) fun j => e (j, g j)
  have hF : Function.Injective F := by
    intro g g' h
    funext j
    have hj : e' (j, g j) ∈ F g := ⟨hB _, Formula.realize_equalsSome.2 ⟨j, rfl⟩⟩
    rw [h] at hj
    obtain ⟨j', hj'⟩ := Formula.realize_equalsSome.1 hj.2
    obtain ⟨rfl, h'⟩ := Prod.mk.inj (e.injective hj')
    exact h'.symm
  calc t ^ n = (Set.range F).ncard := by
        rw [Set.ncard_range_of_injective hF, Nat.card_eq_fintype_card, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_fin]
    _ ≤ _ := Set.ncard_le_ncard (Set.range_subset_iff.2 fun g => Set.mem_range_self (f :=
        (Formula.equalsSome L n).typeOver (B : Set (Fin 1 → M))) fun j => e (j, g j))
        (Formula.finite_range_typeOver _ B.finite_toSet)

namespace Theory

variable {T : L.Theory}

/-- If `T` has an infinite model, then no number `r < n` is a possible exponent for the formula
`x₁ = y ∨ … ∨ x_n = y`. -/
theorem HasVCExponent.natCast_le {n : ℕ} {r : ℝ≥0}
    (h : T.HasVCExponent (Formula.equalsSome L n) r) (M : Type (max u v)) [L.Structure M] [M ⊨ T]
    [Infinite M] : (n : ℝ≥0) ≤ r := by
  obtain ⟨C, hC⟩ := h
  by_contra! hr
  have hn : 0 < n := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp at hr
    · exact hn
  have hr' : (0 : ℝ) < n - r := sub_pos.2 (by exact_mod_cast hr)
  -- for large `t` the number `t ^ (n - r)` is greater than `C * n ^ r`
  obtain ⟨t, ht, ht₀⟩ := (((tendsto_rpow_atTop hr').comp
    tendsto_natCast_atTop_atTop).eventually_gt_atTop (C * (n : ℝ) ^ (r : ℝ))).and
      (Filter.eventually_gt_atTop 0) |>.exists
  obtain ⟨B, hB, hle⟩ := Formula.exists_pow_le_ncard_equalsSome (L := L) M n t
  have ht' : (0 : ℝ) < t := Nat.cast_pos.2 ht₀
  refine (hC M B (Finset.card_pos.1 (hB ▸ Nat.mul_pos hn ht₀))).not_gt ?_
  calc C * (B.card : ℝ) ^ (r : ℝ) = C * (n : ℝ) ^ (r : ℝ) * (t : ℝ) ^ (r : ℝ) := by
        rw [hB, Nat.cast_mul, Real.mul_rpow n.cast_nonneg t.cast_nonneg, mul_assoc]
    _ < (t : ℝ) ^ (n - r : ℝ) * (t : ℝ) ^ (r : ℝ) :=
        mul_lt_mul_of_pos_right ht (Real.rpow_pos_of_pos ht' _)
    _ = (t ^ n : ℕ) := by
        rw [← Real.rpow_add ht', sub_add_cancel, Real.rpow_natCast, Nat.cast_pow]
    _ ≤ _ := Nat.cast_le.2 hle

/-- **The values of `vc^T` cannot be smaller**: if `T` has an infinite model, then `n ≤ vc^T(n)` for
all `n`. -/
theorem natCast_le_vc (M : Type (max u v)) [L.Structure M] [M ⊨ T] [Infinite M] (n : ℕ) :
    (n : ℝ≥0∞) ≤ T.vc n :=
  calc (n : ℝ≥0∞) ≤ T.vcDensity (Formula.equalsSome L n) :=
        le_iInf₂ fun _ h => by exact_mod_cast h.natCast_le M
    _ ≤ T.vc n := le_iSup₂ (f := fun (m : ℕ) (φ : L.Formula (Fin n ⊕ Fin m)) => T.vcDensity φ) 1 _

end Theory

end FirstOrder.Language
