module

public import Formalized.Common.Forking
public import Formalized.Common.HahnField.Defs
public import Formalized.P0086.Tame.Defs
import Formalized.Common.FiniteStructure
import Formalized.Common.HahnValuation
import Formalized.P0086.Tame.Basic
import Formalized.P0086.Tame.Main
import Formalized.P0086.ValueGroup
import PaperLib.RingTheory.HahnSeries.PClosed
import TauCeti.RingTheory.Henselian.Quotient

/-!
# P0086: fields of Hahn series are tame

Let `k` be a field, and let `Γ` be an ordered abelian group. By a theorem of W. Krull, the field
`k⟦Γ⟧` of Hahn series has no proper immediate extension
(`P0086.Tame.surjective_algebraMap_of_isImmediate`). If `k` is a perfect field of characteristic
`p > 0` and if `p Γ = Γ`, then it follows that `k⟦Γ⟧` is tame (`P0086.Tame.isTame_hahnSeriesRing`).

Finite fields are perfect and NTP₂. So the theorem on tame fields says that `F⟦Γ⟧` is NTP₂ for every
finite field `F` of characteristic `p` and every group `Γ` with `p Γ = Γ`. By a theorem of
Chernikov, Kaplan and Simon this condition is also necessary
(`P0086.tfae_isNTP2_hahnSeriesTheory`).

## The proof of the theorem of Krull

Let `y` be an element of an immediate extension of `k⟦Γ⟧`. The balls around the elements `a` of
`k⟦Γ⟧` on whose boundary `y` lies have a common point `b` in `k⟦Γ⟧`, because this field is
spherically complete. So `b` is a best approximation of `y`. But in an immediate extension every
element `y ≠ b` has a better one.

## References

* B. Poonen, *Maximally complete fields*, Enseign. Math. (2) 39 (1993), 87–106, Theorem 1.
* A. Chernikov, I. Kaplan and P. Simon, *Groups and fields with NTP₂*, Proc. Amer. Math. Soc. 143
  (2015), 395–406.
-/

@[expose] public section

open FirstOrder FirstOrder.Language HahnField IsLocalRing TauCeti ValuationSubring
open scoped HahnSeries

universe u v w

namespace P0086

namespace Tame

variable {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] {k : Type u} [Field k]

/-- **Krull's theorem.** The field `k⟦Γ⟧` of Hahn series has no proper immediate extension. -/
theorem surjective_algebraMap_of_isImmediate {L : Type w} [Field L] [Algebra k⟦Γ⟧ L]
    {W : ValuationSubring L} (h : (hahnSeriesRing Γ k).IsImmediate W) :
    Function.Surjective (algebraMap k⟦Γ⟧ L) := by
  intro y
  obtain ⟨b, hb⟩ := HahnSeries.exists_mem_nested_balls_valuation W.valuation
    (fun x => by
      rw [W.valuation_le_one_iff, ← ValuationSubring.mem_comap, h.comap_eq, mem_hahnSeriesRing_iff,
        HahnSeries.zero_le_orderTop_iff_support])
    (fun a : k⟦Γ⟧ => a) (fun a => W.valuation (y - algebraMap k⟦Γ⟧ L a)) fun a a' => by
      rw [map_sub, ← sub_sub_sub_cancel_left _ _ y, max_comm]
      exact Valuation.map_sub _ _ _
  refine ⟨b, ?_⟩
  by_contra hne
  obtain ⟨c, hc⟩ := h.exists_valuation_sub_lt (sub_ne_zero.2 (Ne.symm hne))
  have h1 : W.valuation (algebraMap k⟦Γ⟧ L c) = W.valuation (y - algebraMap k⟦Γ⟧ L b) := by
    have h2 := Valuation.map_sub_eq_of_lt_left W.valuation hc
    rwa [sub_sub_cancel] at h2
  have h3 := hb (b + c)
  rw [sub_add_cancel_left, map_neg, Valuation.map_neg, h1, map_add, ← sub_sub] at h3
  exact h3.not_gt hc

/-- The residue field of `k⟦Γ⟧` is isomorphic to `k`. -/
theorem nonempty_residueField_hahnSeriesRing (Γ : Type v) [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] (k : Type u) [Field k] :
    Nonempty (ResidueField (hahnSeriesRing Γ k) ≃+* k) :=
  ⟨(ResidueField.mapEquiv (HahnSeries.nonnegSubringRingEquivValuationSubring Γ k)).symm.trans
    (HahnSeries.residueFieldNonnegSubringEquivField Γ k)⟩

/-- **Fields of Hahn series are tame.** Let `k` be a perfect field of characteristic `p > 0`, and
let `Γ` be an ordered abelian group in which every element is divisible by `p`. Then the valued
field `k⟦Γ⟧` is tame. -/
theorem isTame_hahnSeriesRing [PerfectField k] (p : ℕ) [CharP k p]
    (hΓ : ∀ γ : Γ, ∃ δ : Γ, p • δ = γ) : (hahnSeriesRing Γ k).IsTame where
  henselianLocalRing _ :=
    (HahnSeries.nonnegSubringRingEquivValuationSubring Γ k).henselianLocalRing
  isAlgebraicallyMaximal _ _ _ _ _ _ _ _ hW := surjective_algebraMap_of_isImmediate hW
  exists_pow_eq q hq _ γ := by
    obtain ⟨e⟩ := nonempty_residueField_hahnSeriesRing Γ k
    have : CharP k q := charP_of_injective_ringHom (f := e.toRingHom) e.injective q
    obtain rfl : p = q := CharP.eq k ‹_› ‹_›
    obtain ⟨f⟩ := HahnSeries.nonempty_valueGroup_equiv Γ k
    rcases eq_or_ne γ 0 with rfl | hγ
    · exact ⟨0, zero_pow hq.ne_zero⟩
    · obtain ⟨δ, hδ⟩ := hΓ (WithZero.log (f γ))
      refine ⟨f.symm (WithZero.exp δ), EquivLike.injective f ?_⟩
      rw [map_pow, f.apply_symm_apply, ← WithZero.exp_nsmul, hδ,
        WithZero.exp_log ((map_ne_zero f).2 hγ)]
  perfectField _ _ _ := by
    obtain ⟨e⟩ := nonempty_residueField_hahnSeriesRing Γ k
    exact .of_ringEquiv e.symm

end Tame

/-- **Fields of Hahn series over finite fields.** Let `F` be a finite field of characteristic `p`,
and let `Γ` be an ordered abelian group. The field `F⟦Γ⟧` is NTP₂ if and only if the valued field
`F⟦Γ⟧` is NTP₂, if and only if every element of `Γ` is divisible by `p`. -/
theorem tfae_isNTP2_hahnSeriesTheory (Γ : Type v) [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] (F : Type u) [Field F] [Finite F] (p : ℕ) [CharP F p]
    [Ring.CompatibleRing F⟦Γ⟧] :
    List.TFAE [
      (Language.ring.completeTheory F⟦Γ⟧).IsNTP2,
      (hahnSeriesTheory Γ F).IsNTP2,
      ∀ γ : Γ, ∃ δ : Γ, p • δ = γ] := by
  have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  tfae_have 2 → 1 := isNTP2_hahnSeries_of_hahnSeriesTheory
  tfae_have 1 → 3 := exists_nsmul_eq_of_isNTP2 p
  tfae_have 3 → 2 := fun hΓ => by
    let := Ring.compatibleRingOfRing (ResidueField (hahnSeriesRing Γ F))
    obtain ⟨e⟩ := Tame.nonempty_residueField_hahnSeriesRing Γ F
    have : Finite (ResidueField (hahnSeriesRing Γ F)) := .of_equiv F e.symm
    exact (isNTP2_iff_of_isTame (Tame.isTame_hahnSeriesRing p hΓ)).2
      (Theory.isNTP2_completeTheory_of_finite _)
  tfae_finish

end P0086
