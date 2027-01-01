module

public import Formalized.Common.HahnField.Defs
public import Mathlib.RingTheory.Henselian
import Formalized.Common.HahnFrobenius
import PaperLib.RingTheory.HahnSeries.ValuationSubring
import PaperLib.RingTheory.NovikovSeries.HahnEmbedding
import PaperLib.RingTheory.NovikovSeries.Henselian
import TauCeti.RingTheory.Henselian.Quotient

/-!
# P0086: a henselian field of Hahn series without a root of an Artin–Schreier polynomial

Let `k` be a field of characteristic `p`. A Hahn series with rational exponents is a Novikov series
if it has only finitely many exponents below every bound. The Novikov series form a henselian
subfield of `k⟦ℚ⟧`. It contains the constants and the powers of the variable `t`, but it does not
contain a root of the polynomial `X ^ p - X - t ^ (-1)`
(`P0086.Tame.exists_henselian_subfield_hahnSeries`): the exponents of a root include either all
numbers `-p ^ n` or all numbers `-1 / p ^ (n + 1)`.
-/

@[expose] public section

open HahnField HahnSeries TauCeti

universe u

namespace P0086.Tame

/-- **Exponents of a root.** Let `x` be a Hahn series over a field of characteristic `p` with
rational exponents such that `x ^ p - x = t ^ (-1)`. Then infinitely many exponents of `x` are
negative. -/
theorem infinite_setOf_coeff_ne_zero {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    {x : k⟦ℚ⟧} (hx : x ^ p - x = single (-1 : ℚ) 1) : {q : ℚ | x.coeff q ≠ 0 ∧ q < 0}.Infinite := by
  have hp : p.Prime := Fact.out
  have hp0 : (0 : ℚ) < p := Nat.cast_pos.2 hp.pos
  have hp1 : (1 : ℚ) < p := Nat.one_lt_cast.2 hp.one_lt
  have hc (q : ℚ) : x.coeff q ^ p - x.coeff (p * q) = (single (-1 : ℚ) (1 : k)).coeff (p * q) := by
    rw [← hx, coeff_sub, ← nsmul_eq_mul, coeff_pow_char_smul]
  by_cases h0 : x.coeff (-1 / p) = 0
  · -- the exponents `-p ^ n`
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => -(p : ℚ) ^ n)
      (fun i j hij => pow_right_injective₀ hp0 hp1.ne' (neg_injective hij)) fun n =>
        ⟨?_, neg_lt_zero.2 (pow_pos hp0 n)⟩
    induction n with
    | zero =>
      have h1 := hc (-1 / p)
      rw [mul_div_cancel₀ _ hp0.ne', h0, zero_pow hp.ne_zero, zero_sub, coeff_single_same] at h1
      intro h2
      rw [pow_zero] at h2
      rw [h2, neg_zero] at h1
      exact zero_ne_one h1
    | succ n ih =>
      have h1 := hc (-(p : ℚ) ^ n)
      have h2 : (p : ℚ) * -(p : ℚ) ^ n = -(p : ℚ) ^ (n + 1) := by ring
      have h3 : -(p : ℚ) ^ (n + 1) ≠ -1 := fun h =>
        (one_lt_pow₀ hp1 n.succ_ne_zero).ne' (neg_injective h)
      rw [h2, coeff_single_of_ne h3, sub_eq_zero] at h1
      rw [← h1]
      exact pow_ne_zero p ih
  · -- the exponents `-1 / p ^ (n + 1)`
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => -1 / (p : ℚ) ^ (n + 1))
      (fun i j hij => ?_) fun n => ⟨?_, div_neg_of_neg_of_pos neg_one_lt_zero (pow_pos hp0 _)⟩
    · have h1 : (p : ℚ) ^ (i + 1) = (p : ℚ) ^ (j + 1) := by
        have h2 := congrArg (fun z : ℚ => (-z)⁻¹) hij
        simpa [neg_div] using h2
      exact Nat.succ_injective (pow_right_injective₀ hp0 hp1.ne' h1)
    · induction n with
      | zero => simpa using h0
      | succ n ih =>
        have h1 := hc (-1 / (p : ℚ) ^ (n + 1 + 1))
        have h2 : (p : ℚ) * (-1 / (p : ℚ) ^ (n + 1 + 1)) = -1 / (p : ℚ) ^ (n + 1) := by
          field_simp
          ring
        have h3 : -1 / (p : ℚ) ^ (n + 1) ≠ -1 := by
          intro h
          rw [div_eq_iff (pow_pos hp0 _).ne', neg_one_mul, neg_inj] at h
          exact (one_lt_pow₀ hp1 n.succ_ne_zero).ne h
        rw [h2, coeff_single_of_ne h3, sub_eq_zero] at h1
        intro h4
        rw [h4, zero_pow hp.ne_zero] at h1
        exact ih h1.symm

/-- **A henselian subfield of a field of Hahn series.** Let `k` be a field of characteristic `p`.
The field `k⟦ℚ⟧` of Hahn series has a henselian subfield that contains the constants and the powers
of the variable `t`, but no root of the polynomial `X ^ p - X - t ^ (-1)`. -/
theorem exists_henselian_subfield_hahnSeries (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] :
    ∃ M : Subfield k⟦ℚ⟧, HenselianLocalRing ((hahnSeriesRing ℚ k).comap M.subtype) ∧
      (∀ c : k, C c ∈ M) ∧ (∀ q : ℚ, single q 1 ∈ M) ∧
      ∀ x ∈ M, x ^ p - x ≠ single (-1 : ℚ) 1 := by
  let N : ℚ →+ ℝ := (Rat.castHom ℝ).toAddMonoidHom
  have hN (g h : ℚ) : g ≤ h ↔ N g ≤ N h := Rat.cast_le.symm
  have hNi : Function.Injective N := Rat.cast_injective
  let f : NovikovSeries k ℚ N →+* k⟦ℚ⟧ := NovikovSeries.toHahnSeriesRingHom hN
  have hfi : Function.Injective f := NovikovSeries.toHahnSeriesRingHom_injective hN
  let M : Subfield k⟦ℚ⟧ :=
    { f.range with
      inv_mem' := by
        rintro _ ⟨a, rfl⟩
        by_cases ha : a = 0
        · exact ⟨0, by rw [ha, map_zero, inv_zero]⟩
        · refine ⟨NovikovSeries.invOfInjective hNi a, ?_⟩
          refine eq_inv_of_mul_eq_one_right ?_
          rw [← map_mul, NovikovSeries.mul_invOfInjective_cancel hNi ha, map_one] }
  have hsingle (q : ℚ) (c : k) : single q c ∈ M :=
    ⟨NovikovSeries.single q c, NovikovSeries.toHahnSeriesRingHom_single hN q c⟩
  refine ⟨M, ?_, fun c => hsingle 0 c, fun q => hsingle q 1, ?_⟩
  · -- the valuation ring is the ring of Novikov series without negative exponents
    have hmem (a : NovikovSeries k ℚ N) :
        f a ∈ hahnSeriesRing ℚ k ↔ a ∈ NovikovSeries.nonnegSubring k N :=
      (mem_valuation_valuationSubring_iff (f a)).trans
        (NovikovSeries.mem_nonnegSubring_toHahnSeriesRingHom_iff hN a)
    have hfM (a : NovikovSeries k ℚ N) : f a ∈ M := ⟨a, rfl⟩
    let g : NovikovSeries.nonnegSubring k N →+* (hahnSeriesRing ℚ k).comap M.subtype :=
      ((f.codRestrict M hfM).comp (NovikovSeries.nonnegSubring k N).subtype).codRestrict
        ((hahnSeriesRing ℚ k).comap M.subtype) fun a => (hmem a).2 a.2
    have hg : Function.Bijective g := by
      refine ⟨fun a b hab => Subtype.ext (hfi ?_), ?_⟩
      · exact congrArg (fun z : (hahnSeriesRing ℚ k).comap M.subtype => ((z : M) : k⟦ℚ⟧)) hab
      · rintro ⟨⟨_, a, rfl⟩, ha⟩
        exact ⟨⟨a, (hmem a).1 ha⟩, rfl⟩
    have := NovikovSeries.henselianLocalRing_nonnegSubring_field_of_injective (F := k) hNi
    exact (RingEquiv.ofBijective g hg).henselianLocalRing
  · rintro _ ⟨a, rfl⟩ hx
    refine infinite_setOf_coeff_ne_zero p hx ((a.finite_lt 0).subset fun q hq => ⟨?_, ?_⟩)
    · rw [← NovikovSeries.coeff_toHahnSeriesRingHom hN a q]
      exact hq.1
    · exact Rat.cast_lt_zero.2 hq.2

end P0086.Tame
