module

public import Formalized.Common.DpRank
public import Formalized.Common.VCDensity

/-!
# The VC-density of a formula with respect to a partial type

Let `p(x)` be a partial type in a theory `T`, given by a set of formulas without parameters, and let
`φ(x; y)` be a formula. The file `Formalized.Common.VCDensity` contains the VC-density of `φ` as an
infimum of exponents. Here is the same notion with respect to `p`: we only count the types over a
finite set in the formula `φ` that are consistent with `p`.

* `FirstOrder.Language.Theory.HasVCExponentOn`: the real number `r` is a possible exponent, that is,
  there are at most `C * |B| ^ r` types over `B` in the formula `φ` that are consistent with `p`,
  for all finite nonempty sets `B` and a constant `C`.
* `FirstOrder.Language.Theory.vcDensityOn`: the infimum of the possible exponents, an element of
  `[0, ∞]`.
* `FirstOrder.Language.Theory.vcDensityOn_empty`: for the partial type `x = x` this is the
  VC-density of `φ`.
-/

@[expose] public section

open scoped NNReal ENNReal

universe u v

namespace FirstOrder.Language.Theory

variable {L : Language.{u, v}} (T : L.Theory) {α β : Type}

/-- The real number `r` is a **possible exponent** for the formula `φ(x; y)` with respect to the
partial type `p(x)` in the theory `T`: there is a constant `C` such that in every model of `T` there
are at most `C * |B| ^ r` types over `B` in the formula `φ` that are consistent with `p`, for every
finite nonempty set `B` of tuples. -/
def HasVCExponentOn (p : Set (L.Formula α)) (φ : L.Formula (α ⊕ β)) (r : ℝ) : Prop :=
  ∃ C : ℝ, ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T] (B : Finset (β → M)),
    B.Nonempty → ((φ.typesOver p B).ncard : ℝ) ≤ C * (B.card : ℝ) ^ r

/-- The **VC-density** of the formula `φ(x; y)` with respect to the partial type `p(x)` in the
theory `T`: the infimum of all possible exponents `r ≥ 0`. It is `∞` if there is no possible
exponent. -/
noncomputable def vcDensityOn (p : Set (L.Formula α)) (φ : L.Formula (α ⊕ β)) : ℝ≥0∞ :=
  ⨅ (r : ℝ≥0) (_ : T.HasVCExponentOn p φ r), (r : ℝ≥0∞)

variable {T} {p q : Set (L.Formula α)} {φ : L.Formula (α ⊕ β)}

/-- With respect to the partial type `x = x` the possible exponents are the usual ones. -/
theorem hasVCExponentOn_empty {r : ℝ} : T.HasVCExponentOn ∅ φ r ↔ T.HasVCExponent φ r := by
  simp only [HasVCExponentOn, HasVCExponent, Formula.typesOver_empty]

/-- The VC-density with respect to the partial type `x = x` is the usual VC-density. -/
theorem vcDensityOn_empty : T.vcDensityOn ∅ φ = T.vcDensity φ := by
  simp only [vcDensityOn, vcDensity, hasVCExponentOn_empty]

/-- For a natural number `d` the number `d` is a possible exponent if and only if the formula has
VC-density at most `d` with respect to `p` in the sense of `Formalized.Common.DpRank`. -/
theorem hasVCDensityLEOn_iff_hasVCExponentOn {d : ℕ} :
    T.HasVCDensityLEOn p φ d ↔ T.HasVCExponentOn p φ d := by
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

/-- If more formulas belong to the partial type, then fewer types are consistent with it. -/
theorem HasVCExponentOn.mono {r : ℝ} (h : T.HasVCExponentOn p φ r) (hpq : p ⊆ q) :
    T.HasVCExponentOn q φ r := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun M _ _ _ B hB => (Nat.cast_le.2 ?_).trans (hC M B hB)⟩
  exact Set.ncard_le_ncard (fun S hS s hs => hS s (hs.trans hpq)) (φ.finite_typesOver p B)

theorem HasVCExponentOn.vcDensityOn_le {r : ℝ≥0} (h : T.HasVCExponentOn p φ r) :
    T.vcDensityOn p φ ≤ r :=
  iInf₂_le r h

/-- If `d + ε` is a possible exponent for every `ε > 0`, then the VC-density is at most `d`. -/
theorem vcDensityOn_le {d : ℝ≥0} (h : ∀ ε : ℝ, 0 < ε → T.HasVCExponentOn p φ (d + ε)) :
    T.vcDensityOn p φ ≤ d := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  rw [← ENNReal.coe_add]
  exact HasVCExponentOn.vcDensityOn_le (by exact_mod_cast h ε hε)

end FirstOrder.Language.Theory
