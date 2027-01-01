module

public import Formalized.Common.Forking
public import Formalized.P0086.Tame.Defs
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Henselian
public import TauCeti.ModelTheory.Algebra.ValuedField.Language
public import TauCeti.RingTheory.HahnSeries.Valuation
import Formalized.Common.HahnField.Models
import Formalized.Common.HahnValuation
import Formalized.P0086.Tame.DefectField
import Formalized.P0086.Tame.NovikovSubfield
import Formalized.P0086.Tame.TrivialValuation
import PaperLib.RingTheory.Henselian.Valuation

/-!
# P0086: an NTP₂ field that is not tame

For every prime `p` we construct a perfect henselian valued field `K` with the residue field of `p`
elements and the value group `ℚ` that is NTP₂ and not tame. It has exactly `p` immediate Galois
extensions of degree `p` (`P0086.exists_isNTP2_and_not_isTame`).

Let `k` be the algebraic closure of the field of `p` elements. The field `k⟦ℚ⟧` of Hahn series is
algebraically closed. Let `s` be the automorphism that applies the Frobenius map to the
coefficients. Let `M` be the subfield of Novikov series and `Ω` its algebraic closure in `k⟦ℚ⟧`. The
field `M` does not contain a root of the polynomial `X ^ p - X - t ^ (-1)`. So there is an
automorphism `u` of `Ω` over `M` that moves a root of this polynomial. Since `M` is henselian, `u`
preserves the valuation. Since `M` contains the constants, `u` acts trivially on the residue field.
The field `K` consists of the elements of `Ω` that are fixed by `s` and `u`. It contains the powers
of `t`, so its value group is `ℚ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language HahnField HahnSeries IntermediateField IsLocalRing Module
  TauCeti
open scoped WithZero

universe u

namespace P0086

namespace Tame

/-- A normal extension that contains a root `ξ` of a polynomial `X ^ p - X - b` outside the ground
field has an automorphism that moves `ξ`. -/
theorem exists_algEquiv_apply_ne {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [Normal K Ω]
    (p : ℕ) [Fact p.Prime] [CharP K p] {ξ : Ω} {b : K} (hξ : ξ ^ p - ξ = algebraMap K Ω b)
    (hξK : ξ ∉ Set.range (algebraMap K Ω)) : ∃ u : Ω ≃ₐ[K] Ω, u ξ ≠ ξ := by
  obtain ⟨_, h1⟩ := isGalois_adjoin_simple p hξ hξK
  have : FiniteDimensional K K⟮ξ⟯ :=
    FiniteDimensional.of_finrank_pos (by rw [h1]; exact (Fact.out : p.Prime).pos)
  by_contra! H
  obtain ⟨c, hc⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) (E := K⟮ξ⟯)
      (AdjoinSimple.gen K ξ)).2 fun f => by
    refine Subtype.ext ?_
    have h2 := f.liftNormal_commutes Ω (AdjoinSimple.gen K ξ)
    rw [AdjoinSimple.algebraMap_gen, H] at h2
    exact h2.symm
  exact hξK ⟨c, congrArg Subtype.val hc⟩

/-- The polynomials `X ^ p - X - b` have roots in algebraically closed fields. -/
theorem exists_pow_sub_eq {L : Type*} [Field L] [IsAlgClosed L] {p : ℕ} (hp : p.Prime) (b : L) :
    ∃ ξ : L, ξ ^ p - ξ = b := by
  obtain ⟨ξ, hξ⟩ := IsAlgClosed.exists_root
    (Polynomial.X ^ p - (Polynomial.X + Polynomial.C b) : Polynomial L) (by
      rw [Polynomial.degree_sub_eq_left_of_degree_lt] <;> rw [Polynomial.degree_X_pow]
      · exact_mod_cast hp.ne_zero
      · rw [Polynomial.degree_X_add_C]
        exact_mod_cast hp.one_lt)
  refine ⟨ξ, ?_⟩
  rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, ← sub_sub, sub_eq_zero] at hξ
  exact hξ

/-- **The second automorphism.** Let `L` be an algebraically closed valued field of characteristic
`p`, and let `M` be a henselian subfield that represents all residues. Let `b` be an element of `M`
such that the polynomial `X ^ p - X - b` has no root in `M`. Then `L` has an algebraically closed
subfield `Ω` that contains `M`, with an automorphism `u` over `M` that preserves the valuation, acts
trivially on the residue field, and moves a root of this polynomial. -/
theorem exists_ringEquiv_of_henselian_subfield {L : Type u} [Field L] [IsAlgClosed L] {p : ℕ}
    [Fact p.Prime] [CharP L p] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (w : Valuation L Γ)
    (M : Subfield L) [HenselianLocalRing (w.valuationSubring.comap (algebraMap M L))]
    (hres : ∀ x : L, w x ≤ 1 → ∃ c ∈ M, w (x - c) < 1) {b : L} (hb : b ∈ M)
    (hM : ∀ x ∈ M, x ^ p - x ≠ b) :
    ∃ (Ω : Type u) (_ : Field Ω) (_ : Algebra Ω L) (u : Ω ≃+* Ω), IsAlgClosed Ω ∧
      (∀ x : Ω, w (algebraMap Ω L (u x)) ≤ 1 ↔ w (algebraMap Ω L x) ≤ 1) ∧
      (∀ x : Ω, w (algebraMap Ω L x) ≤ 1 → w (algebraMap Ω L (u x - x)) < 1) ∧
      (∀ c ∈ M, ∃ x : Ω, algebraMap Ω L x = c ∧ u x = x) ∧
      ∃ ξ : Ω, algebraMap Ω L (ξ ^ p - ξ) = b ∧ u ξ ≠ ξ := by
  have hp : p.Prime := Fact.out
  have : CharP M p := M.subtype.charP M.subtype.injective p
  have : IsAlgClosure M (algebraicClosure M L) := inferInstance
  have : IsAlgClosed (algebraicClosure M L) := IsAlgClosure.isAlgClosed M
  have : Normal M (algebraicClosure M L) := IsAlgClosure.normal M _
  -- a root of the polynomial
  obtain ⟨ξ₀, hξ₀⟩ : ∃ ξ : L, ξ ^ p - ξ = algebraMap M L ⟨b, hb⟩ := exists_pow_sub_eq hp b
  let ξ : algebraicClosure M L :=
    ⟨ξ₀, mem_algebraicClosure_iff.2 (isIntegral_of_pow_sub hp hξ₀).isAlgebraic⟩
  have hξM : ξ ∉ Set.range (algebraMap M (algebraicClosure M L)) := by
    rintro ⟨x, hx⟩
    have h1 : (x : L) = ξ₀ := congrArg Subtype.val hx
    exact hM x x.2 (by rw [h1]; exact hξ₀)
  obtain ⟨u, hu⟩ := exists_algEquiv_apply_ne (K := M) p (b := ⟨b, hb⟩) (Subtype.ext hξ₀) hξM
  -- the automorphism preserves the valuation
  let w' : Valuation (algebraicClosure M L) Γ := w.comap (algebraMap (algebraicClosure M L) L)
  have hOu : w'.valuationSubring.comap (u : algebraicClosure M L →+* algebraicClosure M L) =
      w'.valuationSubring := by
    refine ValuationSubring.eq_of_comap_eq (w.valuationSubring.comap (algebraMap M L)) ?_ rfl
    ext c
    change w' (u (algebraMap M (algebraicClosure M L) c)) ≤ 1 ↔ _
    rw [u.commutes]
    rfl
  have huw (x : algebraicClosure M L) : w' (u x) ≤ 1 ↔ w' x ≤ 1 := ValuationSubring.ext_iff.1 hOu x
  have hequiv : (w'.comap (u : algebraicClosure M L →+* algebraicClosure M L)).IsEquiv w' :=
    Valuation.isEquiv_iff_val_le_one.2 (huw _)
  refine ⟨algebraicClosure M L, inferInstance, inferInstance, u, ‹_›, huw, fun x hx => ?_,
    fun c hc => ⟨algebraMap M _ ⟨c, hc⟩, rfl, u.commutes _⟩, ξ, hξ₀, hu⟩
  -- it acts trivially on the residue field
  obtain ⟨c, hc, h1⟩ := hres _ hx
  let c' : algebraicClosure M L := algebraMap M _ ⟨c, hc⟩
  have h2 : w' (x - c') < 1 := h1
  have h3 : w' (u (x - c')) < 1 := hequiv.lt_one_iff_lt_one.2 h2
  have h4 : u x - x = u (x - c') - (x - c') := by
    rw [map_sub, show u c' = c' from u.commutes _, sub_sub_sub_cancel_right]
  change w' (u x - x) < 1
  rw [h4]
  exact Valuation.map_sub_lt _ h3 h2

end Tame

open Tame

/-- **An NTP₂ field that is not tame.** For every prime `p` there is a perfect henselian valued
field `K` of characteristic `p` with the residue field of `p` elements and the value group `ℚ` whose
theory is NTP₂, and which is not tame. Exactly `p` Galois extensions of degree `p` of this field are
immediate. -/
theorem exists_isNTP2_and_not_isTame (p : ℕ) [Fact p.Prime] :
    ∃ (K : Type) (_ : Field K) (V : ValuationSubring K), CharP K p ∧ PerfectField K ∧
      HenselianLocalRing V ∧ Nonempty (ResidueField V ≃+* ZMod p) ∧
      Nonempty (V.ValueGroup ≃*o ℚᵐ⁰) ∧
      (letI := V.valStructure; valLang.completeTheory K).IsNTP2 ∧
      {E : IntermediateField K (AlgebraicClosure K) | IsGalois K E ∧ finrank K E = p ∧
        ∃ W : ValuationSubring E, V.IsImmediate W}.ncard = p ∧ ¬ V.IsTame := by
  have hp : p.Prime := Fact.out
  obtain ⟨k, _, _, _⟩ : ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k), CharP k p :=
    ⟨AlgebraicClosure (ZMod p), inferInstance, inferInstance,
      charP_of_injective_algebraMap (algebraMap (ZMod p) _).injective p⟩
  have : IsAlgClosed k⟦ℚ⟧ := inferInstance
  have : CharP k⟦ℚ⟧ p := inferInstance
  obtain ⟨M, hM, hMC, hMt, hMx⟩ := exists_henselian_subfield_hahnSeries k p
  have : HenselianLocalRing ((valuation ℚ k).valuationSubring.comap (algebraMap M k⟦ℚ⟧)) := hM
  obtain ⟨Ω, _, _, u, _, huw, hu, huM, ξ, hξ, huξ⟩ :=
    exists_ringEquiv_of_henselian_subfield (valuation ℚ k) M (fun x hx => by
      obtain ⟨c, hc⟩ := exists_valuation_sub_lt_one hx
      exact ⟨C c, hMC c, hc⟩) (hMt (-1)) hMx
  have : CharP Ω p := (algebraMap Ω k⟦ℚ⟧).charP (algebraMap Ω k⟦ℚ⟧).injective p
  -- the Frobenius map on the coefficients
  have : PerfectRing k p := PerfectField.toPerfectRing p
  let φ : k ≃+* k := frobeniusEquiv k p
  have hs := isFrobeniusLift_mapRingEquiv (Γ := ℚ) (p := p) (f := 1) (φ := φ) fun c => by
    rw [pow_one]
    rfl
  rw [pow_one] at hs
  have hsingle (q : ℚ) (c : k) : mapRingEquiv φ (single q c : k⟦ℚ⟧) = single q (c ^ p) := by
    rw [mapRingEquiv_apply, mapRingHom_apply]
    exact HahnSeries.map_single (φ : k →+* k).toZeroHom
  -- the constant that the first automorphism moves
  obtain ⟨c₀, hc₀⟩ := exists_pow_sub_eq hp (1 : k)
  obtain ⟨η, hη, huη⟩ := huM (C c₀) (hMC c₀)
  obtain ⟨b, hb, hub⟩ := huM (single (-1 : ℚ) 1) (hMt _)
  refine exists_isNTP2_and_not_isTame_of_automorphisms (η := η) (ξ := ξ) (b := b) hs huw hu
    (fun γ => ?_) ?_ ?_ huη ((algebraMap Ω k⟦ℚ⟧).injective (hξ.trans hb.symm)) ?_ hub huξ
  · rcases eq_or_ne γ 0 with rfl | hγ
    · exact ⟨0, by rw [map_zero, map_zero], by rw [map_zero, map_zero], map_zero u⟩
    · obtain ⟨x, hx, hux⟩ := huM (single (-WithZero.log γ) 1) (hMt _)
      refine ⟨x, ?_, ?_, hux⟩
      · rw [hx, valuation_single _ one_ne_zero, neg_neg, WithZero.exp_log hγ]
      · rw [hx, hsingle, one_pow]
  · refine (algebraMap Ω k⟦ℚ⟧).injective ?_
    rw [map_sub, map_pow, hη, map_one, ← map_pow, ← map_sub, hc₀, map_one]
  · rw [hη, C_apply, hsingle, sub_eq_iff_eq_add.1 hc₀, add_comm, single_add]
    rfl
  · rw [hb, hsingle, one_pow]

end P0086
