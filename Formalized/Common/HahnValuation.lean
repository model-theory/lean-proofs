module

public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.RingTheory.HahnSeries.Summable
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.RingTheory.HahnSeries.Valuation
import PaperLib.RingTheory.HahnSeries.ValuationSubring

/-!
# The valued field of Hahn series

Let `Γ` be an ordered abelian group, and let `F` be a field. We collect some facts about the field
`F⟦Γ⟧` of Hahn series with its natural valuation `HahnSeries.valuation Γ F`.

* `HahnSeries.charP`: the characteristic of `F⟦Γ⟧` is the characteristic of `F`.
* `HahnSeries.exists_valuation_sub_lt_one`: the residue field of `F⟦Γ⟧` is `F`.
* `HahnSeries.nonempty_valueGroup_equiv`: the value group of `F⟦Γ⟧` is isomorphic to `Γ`.
-/

@[expose] public section

open scoped HahnSeries WithZero

/-- If two surjective valuations of a field are equivalent, then their value groups are
isomorphic. -/
theorem Valuation.IsEquiv.nonempty_orderMonoidIso {K Γ Γ' : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Γ'] {v : Valuation K Γ}
    {w : Valuation K Γ'} (h : v.IsEquiv w) (hv : Function.Surjective v)
    (hw : Function.Surjective w) : Nonempty (Γ ≃*o Γ') := by
  choose s hs using hv
  choose t ht using hw
  exact ⟨{
    toFun := fun γ => w (s γ)
    invFun := fun γ => v (t γ)
    left_inv := fun γ => (h.eq_iff.2 (ht _)).trans (hs γ)
    right_inv := fun γ => (h.eq_iff.1 (hs _)).trans (ht γ)
    map_mul' := fun γ δ => by
      rw [← map_mul]
      exact h.eq_iff.1 (by rw [hs, map_mul, hs, hs])
    map_le_map_iff' := fun {γ δ} => by
      show w (s γ) ≤ w (s δ) ↔ γ ≤ δ
      rw [← h, hs, hs] }⟩

namespace HahnSeries

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- The characteristic of `R⟦Γ⟧` is the characteristic of `R`. -/
instance charP {R : Type*} [Ring R] (p : ℕ) [CharP R p] : CharP R⟦Γ⟧ p :=
  charP_of_injective_ringHom C_injective p

variable {F : Type*} [Field F]

/-- **The residue field of `F⟦Γ⟧` is `F`.** Every element of the valuation ring differs from a
constant by an element of the maximal ideal. -/
theorem exists_valuation_sub_lt_one {x : F⟦Γ⟧} (hx : valuation Γ F x ≤ 1) :
    ∃ c : F, valuation Γ F (x - algebraMap F F⟦Γ⟧ c) < 1 := by
  have h₀ := (valuation_le_exp_neg_iff (x := x) 0).1 (by simpa using hx)
  refine ⟨x.coeff 0, ?_⟩
  set y := x - algebraMap F F⟦Γ⟧ (x.coeff 0) with hy
  have hco (g : Γ) : y.coeff g = x.coeff g - (single 0 (x.coeff 0) : F⟦Γ⟧).coeff g := by
    rw [hy, coeff_sub]
    rfl
  suffices h₁ : ((0 : Γ) : WithTop Γ) < y.orderTop by
    simpa using (valuation_lt_exp_neg_iff (x := y) 0).2 h₁
  by_cases hy₀ : y = 0
  · rw [hy₀, orderTop_zero]
    exact WithTop.coe_lt_top _
  rw [← order_eq_orderTop_of_ne_zero hy₀, WithTop.coe_lt_coe]
  by_contra! hle
  refine coeff_order_eq_zero.not.2 hy₀ ?_
  rw [hco]
  rcases hle.lt_or_eq with hlt | heq
  · rw [coeff_single_of_ne hlt.ne, sub_zero]
    exact coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.2 hlt).trans_le h₀)
  · rw [heq, coeff_single_same, sub_self]

variable (Γ F) in
/-- **The value group of `F⟦Γ⟧` is `Γ`.** The value group is written multiplicatively and with an
additional least element `0`. -/
theorem nonempty_valueGroup_equiv :
    Nonempty ((valuation Γ F).valuationSubring.ValueGroup ≃*o Γᵐ⁰) :=
  (Valuation.isEquiv_valuation_valuationSubring _).symm.nonempty_orderMonoidIso
    (valuation Γ F).valuationSubring.valuation_surjective valuation_surjective

end HahnSeries
