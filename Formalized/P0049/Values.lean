module

public import Formalized.Common.IndependenceProperty
public import Formalized.Common.OmegaStable
public import Formalized.Common.Supersimple
public import Formalized.P0049.Defs
public import Formalized.Vendor.PaperLib.ModelTheory.Stability
import Formalized.Common.DividingLines
import Formalized.P0049.Lower
import Formalized.P0049.NotSimple
import Formalized.P0049.NotSupersimple
import Formalized.P0049.Stable
import Formalized.P0049.Upper

/-!
# The values of the functions `f_T`

Let `T` be a complete theory in a countable language with infinite models, and let `κ ≤ λ` be
infinite cardinals. We determine `f_T(κ, λ)` from the bounds in the other files. The values are
those of Proposition 10.15 in the paper of Chernikov and Jiang. If `T` is NIP, but not simple, then
we only consider the case `2 ^ κ < λ ^ κ` and the generalized continuum hypothesis. A theory is
*superstable* if it is stable and supersimple.

* `FirstOrder.Language.Theory.IsCountableComplete.typeCount_of_isOmegaStable`: the value is `λ` if
  `T` is ω-stable.
* `FirstOrder.Language.Theory.IsCountableComplete.typeCount_of_isStable_of_isSupersimple`: the value
  is `λ + 2 ^ ℵ₀` if `T` is superstable, but not ω-stable.
* `FirstOrder.Language.Theory.IsCountableComplete.typeCount_of_isStable`: the value is `λ ^ ℵ₀` if
  `T` is stable, but not superstable.
* `FirstOrder.Language.Theory.IsCountableComplete.typeCount_of_isSupersimple`: the value is
  `λ + 2 ^ κ` if `T` is supersimple, but not stable.
* `FirstOrder.Language.Theory.IsCountableComplete.typeCount_of_isSimple`: the value is
  `λ ^ ℵ₀ + 2 ^ κ` if `T` is simple, but neither supersimple nor stable.
* `FirstOrder.Language.Theory.IsCountableComplete.typeCount_of_not_isSimple`: the value is `λ ^ κ`
  if `T` is neither simple nor NIP.
* `FirstOrder.Language.Theory.IsCountableComplete.typeCount_of_not_isSimple_of_lt`: the value is
  `λ ^ κ` if `T` is not simple and `2 ^ κ < λ ^ κ`.
* `FirstOrder.Language.Theory.IsCountableComplete.typeCount_of_not_isSimple_of_gch`: under the
  generalized continuum hypothesis the value is `λ ^ κ` if `T` is not simple.
-/

public section

universe u v w

open Cardinal

/-- The sum of two cardinals that are at least `ℵ₀` and `1` is equal to their product. -/
theorem Cardinal.mul_eq_add_of_aleph0_le {a b : Cardinal.{w}} (ha : ℵ₀ ≤ a) (hb : b ≠ 0) :
    a * b = a + b := by
  rw [add_eq_max ha, mul_eq_max_of_aleph0_le_left ha hb]

namespace FirstOrder.Language.Theory.IsCountableComplete

variable {L : Language.{u, v}} {T : L.Theory} {kap lam : Cardinal.{max u v}}

/-- All models of a complete theory with an infinite model are infinite. -/
theorem infinite (hT : T.IsCountableComplete) (M : Type (max u v)) [L.Structure M] [Nonempty M]
    [M ⊨ T] : Infinite M := by
  obtain ⟨N, hN⟩ := hT.exists_infinite
  have h : N ≅[L] M :=
    (hT.isComplete.eq_complete_theory N).symm.trans (hT.isComplete.eq_complete_theory M)
  exact h.infinite_iff.1 hN

variable (hT : T.IsCountableComplete) (hkap : ℵ₀ ≤ kap) (hle : kap ≤ lam)

include hT hkap hle

/-- The value is always at least `λ`. -/
theorem le_typeCount : lam ≤ T.typeCount kap lam :=
  le_typeCount_self hT.isComplete hT.infinite (one_le_aleph0.trans hkap) (hkap.trans hle)

/-- If `T` is ω-stable, then `f_T(κ, λ) = λ`. -/
theorem typeCount_of_isOmegaStable (h : T.IsOmegaStable) : T.typeCount kap lam = lam :=
  (h.typeCount_le hT.card_le hkap hle).antisymm (hT.le_typeCount hkap hle)

/-- If `T` is stable and supersimple, but not ω-stable, then `f_T(κ, λ) = λ + 2 ^ ℵ₀`. -/
theorem typeCount_of_isStable_of_isSupersimple (h : T.IsStable) (h' : T.IsSupersimple)
    (h'' : ¬ T.IsOmegaStable) : T.typeCount kap lam = lam + 2 ^ ℵ₀ := by
  have hlam := hkap.trans hle
  refine le_antisymm ?_ (add_le_of_le (hlam.trans (hT.le_typeCount hkap hle))
    (hT.le_typeCount hkap hle) (two_power_aleph0_le_typeCount hT.infinite hT.card_le h'' hkap hle))
  rw [← mul_eq_add_of_aleph0_le hlam (power_ne_zero _ two_ne_zero)]
  exact h'.typeCount_le_of_isNIP hT.card_le hkap hle h.isNIP

/-- If `T` is stable, but not supersimple, then `f_T(κ, λ) = λ ^ ℵ₀`. -/
theorem typeCount_of_isStable (h : T.IsStable) (h' : ¬ T.IsSupersimple) :
    T.typeCount kap lam = lam ^ ℵ₀ := by
  have hlam := hkap.trans hle
  obtain ⟨hS, hN⟩ := isStable_iff.1 h
  refine le_antisymm ((hS.typeCount_le_of_isNIP hT.card_le hkap hle hN).trans ?_)
    (power_aleph0_le_typeCount_of_not_isSupersimple hT.isComplete hT.infinite hT.card_le hS h' hkap
      hle)
  exact mul_le_of_le (hlam.trans (self_le_power _ one_le_aleph0)) le_rfl
    (power_le_power_right (ofNat_le_aleph0.trans hlam))

/-- If `T` has the independence property, then `2 ^ κ ≤ f_T(κ, λ)`. -/
theorem two_power_le_typeCount (h : ¬ T.IsNIP) : 2 ^ kap ≤ T.typeCount kap lam := by
  simp only [IsNIP, not_forall, not_not] at h
  obtain ⟨_, _, φ, hφ⟩ := h
  exact hφ.two_power_le_typeCount hT.isComplete hT.infinite hkap hle

/-- If `T` is supersimple, but not stable, then `f_T(κ, λ) = λ + 2 ^ κ`. -/
theorem typeCount_of_isSupersimple (h : T.IsSupersimple) (h' : ¬ T.IsStable) :
    T.typeCount kap lam = lam + 2 ^ kap := by
  have hlam := hkap.trans hle
  refine le_antisymm ?_ (add_le_of_le (hlam.trans (hT.le_typeCount hkap hle))
    (hT.le_typeCount hkap hle)
    (hT.two_power_le_typeCount hkap hle fun hN => h' (h.isSimple.isStable hN)))
  rw [← mul_eq_add_of_aleph0_le hlam (power_ne_zero _ two_ne_zero)]
  exact h.typeCount_le hT.card_le hkap hle

/-- If `T` is simple, but neither supersimple nor stable, then `f_T(κ, λ) = λ ^ ℵ₀ + 2 ^ κ`. -/
theorem typeCount_of_isSimple (h : T.IsSimple) (h' : ¬ T.IsSupersimple) (h'' : ¬ T.IsStable) :
    T.typeCount kap lam = lam ^ ℵ₀ + 2 ^ kap := by
  have hlam := hkap.trans hle
  refine le_antisymm ?_ (add_le_of_le (hlam.trans (hT.le_typeCount hkap hle))
    (power_aleph0_le_typeCount_of_not_isSupersimple hT.isComplete hT.infinite hT.card_le h h' hkap
      hle) (hT.two_power_le_typeCount hkap hle fun hN => h'' (h.isStable hN)))
  rw [← mul_eq_add_of_aleph0_le (hlam.trans (self_le_power _ one_le_aleph0))
    (power_ne_zero _ two_ne_zero)]
  exact h.typeCount_le hT.card_le hkap hle

/-- If `T` is not simple and `2 ^ κ < λ ^ κ`, then `f_T(κ, λ) = λ ^ κ`. -/
theorem typeCount_of_not_isSimple_of_lt (h : ¬ T.IsSimple) (hlt : 2 ^ kap < lam ^ kap) :
    T.typeCount kap lam = lam ^ kap :=
  (typeCount_le_power hT.card_le (hkap.trans hle)).antisymm
    (power_le_typeCount_of_not_isSimple hT.isComplete hT.infinite h hkap hle hlt)

/-- If `T` is neither simple nor NIP, then `f_T(κ, λ) = λ ^ κ`, which is the largest possible
value. -/
theorem typeCount_of_not_isSimple (h : ¬ T.IsSimple) (h' : ¬ T.IsNIP) :
    T.typeCount kap lam = lam ^ kap := by
  rcases lt_or_ge (2 ^ kap) (lam ^ kap) with hlt | hlt
  · exact hT.typeCount_of_not_isSimple_of_lt hkap hle h hlt
  · exact (typeCount_le_power hT.card_le (hkap.trans hle)).antisymm
      (hlt.trans (hT.two_power_le_typeCount hkap hle h'))

/-- Under the generalized continuum hypothesis, `f_T(κ, λ) = λ ^ κ` if `T` is not simple. -/
theorem typeCount_of_not_isSimple_of_gch (gch : ∀ c : Cardinal.{max u v}, ℵ₀ ≤ c →
    2 ^ c = Order.succ c) (h : ¬ T.IsSimple) : T.typeCount kap lam = lam ^ kap := by
  rcases lt_or_ge (2 ^ kap) (lam ^ kap) with hlt | hlt
  · exact hT.typeCount_of_not_isSimple_of_lt hkap hle h hlt
  refine (typeCount_le_power hT.card_le (hkap.trans hle)).antisymm (hlt.trans ?_)
  rw [gch kap hkap, Order.succ_le_iff]
  rcases hle.eq_or_lt with rfl | hlt'
  · exact lt_typeCount_of_not_isSimple hT.isComplete hT.infinite h hkap
  · exact hlt'.trans_le (hT.le_typeCount hkap hle)

end FirstOrder.Language.Theory.IsCountableComplete
