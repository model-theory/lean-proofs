module

public import Formalized.P0086.Tame.ValueTranscendental
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Order.Zorn

/-!
# P0086: a maximal immediate extension inside a bigger field

Let `C₀ ≤ G₀` be algebraically closed subfields of a valued field `X`. Among the fields between
`C₀` and `G₀` that are immediate extensions of `C₀` there is a maximal one, `C₁`. It is
algebraically closed, and every element of `G₀` has a best approximation in `C₁`
(`ValuationSubring.exists_isAlgClosed_forall_exists_forall_le`). If `G₀` is rich enough, `C₁` is
spherically complete.
-/

@[expose] public section

open IsLocalRing Polynomial IntermediateField

namespace ValuationSubring

variable {X : Type*} [Field X] (W : ValuationSubring X) (C₀ : Subfield X)

/-- The element `x` is zero, or it has the leading term of an element of `C₀`. -/
def IsNear (x : X) : Prop := x ≠ 0 → ∃ c ∈ C₀, W.valuation (x - c) < W.valuation x

variable {W C₀}

theorem isNear_of_mem {x : X} (hx : x ∈ C₀) : W.IsNear C₀ x := fun h =>
  ⟨x, hx, by rw [sub_self, map_zero]; exact pos_iff_ne_zero.2 (W.valuation.ne_zero_iff.2 h)⟩

theorem IsNear.div {x y : X} (hx : W.IsNear C₀ x) (hy : W.IsNear C₀ y) : W.IsNear C₀ (x / y) := by
  intro h
  have hx0 : x ≠ 0 := fun h0 => h (by rw [h0, zero_div])
  have hy0 : y ≠ 0 := fun h0 => h (by rw [h0, div_zero])
  obtain ⟨c, hc, hxc⟩ := hx hx0
  obtain ⟨d, hd, hyd⟩ := hy hy0
  exact ⟨c / d, C₀.div_mem hc hd, W.valuation.map_div_sub_div_lt hxc hyd⟩

theorem IsNear.mul {x y : X} (hx : W.IsNear C₀ x) (hy : W.IsNear C₀ y) : W.IsNear C₀ (x * y) := by
  have h1 : W.IsNear C₀ (y⁻¹) := by
    rw [← one_div]
    exact (isNear_of_mem C₀.one_mem).div hy
  rw [← div_inv_eq_mul]
  exact hx.div h1

theorem isNear_multiset_prod {s : Multiset X} (h : ∀ x ∈ s, W.IsNear C₀ x) :
    W.IsNear C₀ s.prod := by
  induction s using Multiset.induction with
  | empty => exact isNear_of_mem (by rw [Multiset.prod_zero]; exact C₀.one_mem)
  | cons a s ih =>
    rw [Multiset.prod_cons]
    exact (h a (Multiset.mem_cons_self a s)).mul (ih fun x hx => h x (Multiset.mem_cons_of_mem hx))

/-- An element with the leading term of a near element is near. -/
theorem IsNear.of_valuation_sub_lt {x y : X} (hy : W.IsNear C₀ y)
    (h : W.valuation (x - y) < W.valuation x) : W.IsNear C₀ x := by
  intro _
  have h1 : W.valuation y = W.valuation x := by
    rw [show y = x - (x - y) by ring]
    exact W.valuation.map_sub_eq_of_lt_left h
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [map_zero] at h1
    rw [← h1] at h
    exact not_lt_zero h
  obtain ⟨c, hc, hyc⟩ := hy hy0
  refine ⟨c, hc, ?_⟩
  rw [show x - c = (x - y) + (y - c) by ring]
  exact W.valuation.map_add_lt h (h1 ▸ hyc)

/-- Elements that are algebraic over an immediate extension of the algebraically closed field `C₀`
are near. -/
theorem isNear_of_isAlgebraic [IsAlgClosed C₀] {C₁ : Subfield X} (h01 : C₀ ≤ C₁)
    (hC₁ : ∀ x ∈ C₁, W.IsNear C₀ x) {x : X} (hx : IsAlgebraic C₁ x) : W.IsNear C₀ x := by
  intro hx0
  obtain ⟨n, hn, a, ha, hxa⟩ := W.valuation.exists_pow_eq_of_isAlgebraic hx hx0
  obtain ⟨c, hc, hac⟩ := hC₁ a a.2 fun h => ha (Subtype.ext h)
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (⟨c, hc⟩ : C₀) (pos_iff_ne_zero.2 hn)
  have hb' : (b : X) ^ n = c := congrArg Subtype.val hb
  -- `x` and `b` have the same value
  have hxb : W.valuation x = W.valuation (b : X) := by
    refine (pow_left_inj₀ zero_le zero_le hn).1 ?_
    rw [hxa, ← map_pow, hb']
    conv_rhs => rw [← sub_sub_cancel (a : X) c]
    exact (W.valuation.map_sub_eq_of_lt_left hac).symm
  have hb0 : (b : X) ≠ 0 := by
    rw [← W.valuation.ne_zero_iff, ← hxb]
    exact W.valuation.ne_zero_iff.2 hx0
  have halg : IsAlgebraic C₁ (x / b) := by
    rw [div_eq_mul_inv]
    exact hx.mul (isAlgebraic_algebraMap (⟨b, h01 b.2⟩ : C₁)).inv
  have hmem : x / b ∈ W := by
    rw [← W.valuation_le_one_iff, map_div₀, hxb, div_self (W.valuation.ne_zero_iff.2 hb0)]
  obtain ⟨d, hd⟩ := W.exists_valuation_sub_lt_one_of_isAlgebraic C₀.subtype (fun a haW => by
    by_cases ha0 : a = 0
    · exact ⟨0, by rw [ha0, map_zero, map_zero, sub_zero, map_zero]; exact zero_lt_one⟩
    · obtain ⟨c, hc, h⟩ := hC₁ a a.2 fun h => ha0 (Subtype.ext h)
      exact ⟨⟨c, hc⟩, h.trans_le ((W.valuation_le_one_iff _).2 haW)⟩) halg hmem
  refine ⟨b * d, C₀.mul_mem b.2 d.2, ?_⟩
  rw [show x - b * d = b * (x / b - d) by field_simp, map_mul, hxb]
  exact mul_lt_of_lt_one_right (pos_iff_ne_zero.2 (W.valuation.ne_zero_iff.2 hb0)) hd

/-- **A maximal immediate extension.** -/
theorem exists_isAlgClosed_forall_exists_forall_le (W : ValuationSubring X) {C₀ G₀ : Subfield X}
    (h : C₀ ≤ G₀) [IsAlgClosed C₀] [IsAlgClosed G₀] :
    ∃ C₁ : Subfield X, C₀ ≤ C₁ ∧ C₁ ≤ G₀ ∧ IsAlgClosed C₁ ∧ (∀ x ∈ C₁, W.IsNear C₀ x) ∧
      ∀ x ∈ G₀, ∃ a ∈ C₁, ∀ c ∈ C₁, W.valuation (x - a) ≤ W.valuation (x - c) := by
  let 𝒮 : Set (Subfield X) := {K | C₀ ≤ K ∧ K ≤ G₀ ∧ ∀ x ∈ K, W.IsNear C₀ x}
  obtain ⟨C₁, -, ⟨⟨h0, h1, hnear⟩, hmax⟩⟩ := zorn_le_nonempty₀ 𝒮 (fun c hc hchain y hy => by
    have hdir : DirectedOn (· ≤ ·) c := hchain.directedOn
    refine ⟨sSup c, ⟨(hc hy).1.trans (le_sSup hy), sSup_le fun K hK => (hc hK).2.1,
      fun x hx => ?_⟩, fun K hK => le_sSup hK⟩
    obtain ⟨K, hK, hxK⟩ := (Subfield.mem_sSup_of_directedOn ⟨y, hy⟩ hdir).1 hx
    exact (hc hK).2.2 x hxK) C₀ ⟨le_rfl, h, fun x hx => isNear_of_mem hx⟩
  -- an element of `G₀` lies in `C₁` if all elements of the field that it generates are near
  have key (x : X) (hx : x ∈ G₀) (hnx : ∀ y ∈ C₁⟮x⟯, W.IsNear C₀ y) : x ∈ C₁ := by
    have hle : C₁ ≤ C₁⟮x⟯.toSubfield := fun a ha => C₁⟮x⟯.algebraMap_mem ⟨a, ha⟩
    have hG : C₁⟮x⟯.toSubfield ≤ G₀ :=
      (adjoin_simple_le_iff.2 hx : C₁⟮x⟯ ≤ G₀.toIntermediateField fun a => h1 a.2)
    exact hmax ⟨h0.trans hle, hG, hnx⟩ hle (mem_adjoin_simple_self C₁ x)
  have halg (x : X) (hx : x ∈ G₀) (hxalg : IsAlgebraic C₁ x) : x ∈ C₁ :=
    key x hx fun y hy => isNear_of_isAlgebraic h0 hnear (by
      have := isAlgebraic_adjoin_simple hxalg.isIntegral
      exact (Algebra.IsAlgebraic.isAlgebraic (R := C₁) (⟨y, hy⟩ : C₁⟮x⟯)).algebraMap)
  have hclosed : IsAlgClosed C₁ := by
    refine IsAlgClosed.of_exists_root _ fun p hp hirr => ?_
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (p.map (Subfield.inclusion h1)) (by
      rw [degree_map]
      exact (degree_pos_of_irreducible hirr).ne')
    have hr' : aeval (r : X) p = 0 := by
      have h2 := congrArg G₀.subtype hr
      rw [eval_map, hom_eval₂, map_zero] at h2
      exact h2
    have hrC : (r : X) ∈ C₁ := halg r r.2 ⟨p, hp.ne_zero, hr'⟩
    refine ⟨⟨r, hrC⟩, C₁.subtype_injective ?_⟩
    rw [map_zero, ← coe_aeval_eq_eval]
    exact (aeval_algebraMap_apply X (⟨r, hrC⟩ : C₁) p).symm.trans hr'
  refine ⟨C₁, h0, h1, hclosed, hnear, fun x hx => ?_⟩
  by_contra! hno
  have hsub (r : C₁) : W.IsNear C₀ (x - r) := by
    obtain ⟨c, hc, hcr⟩ := hno r r.2
    refine (hnear _ (C₁.sub_mem hc r.2)).of_valuation_sub_lt ?_
    rwa [sub_sub_sub_cancel_right]
  have hpol (P : C₁[X]) : W.IsNear C₀ (aeval x P) := by
    have h3 := congrArg (aeval x) (IsAlgClosed.splits P).eq_prod_roots
    rw [map_mul, aeval_C, map_multiset_prod, Multiset.map_map] at h3
    rw [h3]
    refine (hnear _ P.leadingCoeff.2).mul (isNear_multiset_prod fun y hy => ?_)
    obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 hy
    rw [Function.comp_apply, map_sub, aeval_X, aeval_C]
    exact hsub r
  have hxC : x ∈ C₁ := key x hx fun y hy => by
    obtain ⟨P, Q, rfl⟩ := (mem_adjoin_simple_iff C₁ y).1 hy
    exact (hpol P).div (hpol Q)
  obtain ⟨c, hc, h2⟩ := hno x hxC
  rw [sub_self, map_zero] at h2
  exact not_lt_zero h2

end ValuationSubring
