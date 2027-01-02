module

public import Formalized.P0149.Counting
public import Formalized.P0149.Grid
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.FieldSimp

/-!
# Counting fibres of linear maps

The cardinal of a fibre depends only on whether it is empty. We also record how the
rank of a linear map changes when its domain or its target is cut down.
-/

@[expose] public section

open Module Function LinearMap

namespace P0149

noncomputable section

variable {p : ℕ} [Fact p.Prime] {X Y Z : Type*}
  [AddCommGroup X] [Module (ZMod p) X] [AddCommGroup Y] [Module (ZMod p) Y]
  [AddCommGroup Z] [Module (ZMod p) Z]

scoped instance finiteLinear [Finite X] [Finite Y] : Finite (X →ₗ[ZMod p] Y) :=
  Finite.of_injective (fun f : X →ₗ[ZMod p] Y => ⇑f) DFunLike.coe_injective

variable [Finite X] [Finite Y]

theorem cardVec (p : ℕ) [Fact p.Prime] (X : Type*) [AddCommGroup X] [Module (ZMod p) X]
    [Finite X] : Nat.card X = p ^ finrank (ZMod p) X := by
  rw [natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]

theorem cardVec_real (p : ℕ) [Fact p.Prime] (X : Type*) [AddCommGroup X]
    [Module (ZMod p) X] [Finite X] : (Nat.card X : ℝ) = (p : ℝ) ^ finrank (ZMod p) X := by
  rw [cardVec p X, Nat.cast_pow]

theorem cardDual (p : ℕ) [Fact p.Prime] (X : Type*) [AddCommGroup X]
    [Module (ZMod p) X] [Finite X] : Nat.card (X →ₗ[ZMod p] ZMod p) = Nat.card X := by
  rw [cardVec p, finrank_linearMap_self, cardVec p X]

theorem freq_surj (F : X →ₗ[ZMod p] Y) (hF : Surjective F) (y : Y) :
    freq (fun x => F x = y) = (Nat.card Y : ℝ)⁻¹ := by
  let _ := Fintype.ofFinite Y
  have h (i : Y) : freq (fun x => F x = i) = freq (fun x => F x = y) := by
    obtain ⟨b, hb⟩ := hF (y - i)
    rw [← freq_translate (fun x => F x = y) b]
    refine freq_congr fun x => ?_
    rw [map_add, hb]
    exact ⟨fun h => by rw [h]; abel, fun h => by
      apply add_right_cancel (b := y - i)
      rw [h]
      abel⟩
  apply eq_inv_of_mul_eq_one_right
  have hsum := sum_freq_fibre F
  simp_rw [h] at hsum
  simpa [Nat.card_eq_fintype_card] using hsum

theorem avg_surj (F : X →ₗ[ZMod p] Y) (hF : Surjective F) (g : Y → ℝ) :
    avg (fun x => g (F x)) = avg g := by
  let _ := Fintype.ofFinite Y
  rw [avg_eq_sum_fibres F g]
  conv_rhs => rw [show g = (fun y => g (id y)) from rfl, avg_eq_sum_fibres id g]
  simp only [freq_surj F hF, id_eq, freq_point]

theorem freq_comp_surj (F : X →ₗ[ZMod p] Y) (hF : Surjective F) (P : Y → Prop) :
    freq (fun x => P (F x)) = freq P :=
  avg_surj F hF (fun y => flag (P y))

theorem freq_linear (F : X →ₗ[ZMod p] Y) (y : Y) (hy : y ∈ F.range) :
    freq (fun x => F x = y) = ((p : ℝ) ^ finrank (ZMod p) F.range)⁻¹ := by
  rw [← cardVec_real p, ← freq_surj F.rangeRestrict
    (range_eq_top.mp F.range_rangeRestrict) ⟨y, hy⟩]
  exact freq_congr fun _ => ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

theorem freq_linear_le (F : X →ₗ[ZMod p] Y) (y : Y) {r : ℕ}
    (hr : r ≤ finrank (ZMod p) F.range) :
    freq (fun x => F x = y) ≤ ((p : ℝ) ^ r)⁻¹ := by
  have h : 1 ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  by_cases hy : y ∈ F.range
  · rw [freq_linear F y hy, inv_le_inv₀ (by positivity) (by positivity)]
    exact pow_le_pow_right₀ h hr
  rw [freq_zero (fun x hx => hy ⟨x, hx⟩)]
  positivity

/-- The dimension lost on a subspace does not exceed the dimension of the kernel. -/
theorem rank_on_subspace (F : Y →ₗ[ZMod p] Z) (H : Submodule (ZMod p) Y) :
    finrank (ZMod p) H ≤ finrank (ZMod p) (F.comp H.subtype).range +
      finrank (ZMod p) F.ker := by
  let N := (F.comp H.subtype).ker
  let j := H.subtype.comp N.subtype
  have hj : j.range ≤ F.ker := by
    rintro _ ⟨x, rfl⟩
    exact x.property
  have h := Submodule.finrank_mono hj
  have hinj : Injective j := H.subtype_injective.comp N.subtype_injective
  rw [finrank_range_of_inj hinj] at h
  exact (F.comp H.subtype).finrank_range_add_finrank_ker.ge.trans (Nat.add_le_add_left h _)

omit [Finite X] in
theorem rank_comp (F : X →ₗ[ZMod p] Y) (G : Y →ₗ[ZMod p] Z) :
    finrank (ZMod p) F.range ≤ finrank (ZMod p) (G.comp F).range +
      finrank (ZMod p) G.ker := by
  have h := rank_on_subspace G F.range
  rwa [range_comp, Submodule.range_subtype, ← range_comp] at h

omit [Finite Y] in
theorem rank_restrict (F : X →ₗ[ZMod p] Y) (H : Submodule (ZMod p) X) :
    finrank (ZMod p) F.range ≤ finrank (ZMod p) (F.comp H.subtype).range +
      finrank (ZMod p) (X ⧸ H) := by
  have h := rank_on_subspace F H
  have hn := F.finrank_range_add_finrank_ker
  have hq := H.finrank_quotient_add_finrank
  omega

/-- Restriction of functionals. -/
def restrictForms (H : Submodule (ZMod p) X) :
    (X →ₗ[ZMod p] ZMod p) →ₗ[ZMod p] (H →ₗ[ZMod p] ZMod p) where
  toFun f := f.comp H.subtype
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Finite X] in
theorem restrictForms_onto (H : Submodule (ZMod p) X) : Surjective (restrictForms H) :=
  fun f => f.exists_extend

theorem dim_annihilator (H : Submodule (ZMod p) X) :
    finrank (ZMod p) (restrictForms H).ker = finrank (ZMod p) (X ⧸ H) := by
  have hn := (restrictForms H).finrank_range_add_finrank_ker
  rw [range_eq_top.mpr (restrictForms_onto H), finrank_top, finrank_linearMap_self,
    finrank_linearMap_self] at hn
  have hq := H.finrank_quotient_add_finrank
  omega

/-- Restricting both entries of a bilinear form costs at most twice the codimension. -/
theorem rank_bilinear_restrict (F : X →ₗ[ZMod p] X →ₗ[ZMod p] ZMod p)
    (H : Submodule (ZMod p) X) :
    finrank (ZMod p) F.range ≤
      finrank (ZMod p) ((restrictForms H).comp (F.comp H.subtype)).range +
        2 * finrank (ZMod p) (X ⧸ H) := by
  have h := rank_restrict F H
  have h' := rank_comp (F.comp H.subtype) (restrictForms H)
  rw [dim_annihilator] at h'
  omega

end

end P0149
