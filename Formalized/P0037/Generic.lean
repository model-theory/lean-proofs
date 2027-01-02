module

public import Formalized.P0037.Stationarity
public import Mathlib.Algebra.Field.Equiv
import Mathlib.Tactic.FieldSimp

/-!
# Additive generics of a stable field

We start with the usual independence criterion for a generic of the additive group. First
we prove that every invertible affine change of a generic remains independent of its
parameters. Next stationarity over a model gives invariance under translation. Given a
nonzero shift, write it as a scalar multiple of the difference of two distinct conjugates.
-/

@[expose] public section

universe u v w

open FirstOrder FirstOrder.Language Cardinal Set

namespace P0037

variable {L : Language.{u, v}} {K : Type w} [L.Structure K] {κ : Cardinal.{w}}
  {A B C D : Set K}

section Fixed

variable [BigMonster L κ K] [RegularUncountable κ] [SmallerThan κ C] [SmallerThan κ A]

include κ

/-- Definable dependence implies domination. -/
theorem dom_of_fixed (h : ∀ σ : K ≃[L] K, σ.Fixes (C ∪ A) → σ.Fixes B) :
    L.Dominates C A B := by
  intro E hi
  refine .of_forall_finite_right fun E₀ hs hf => ?_
  have := hf.to_subtype
  have h' : L.ForkIndep C A E₀ := hi.mono_right hs
  refine h'.dcl.mono (fun b hb => mem_dcl_iff_forall_fixes.2 fun σ hσ => h σ hσ b hb) ?_
  exact (subset_union_right.trans (subset_dcl _)).trans subset_union_right

omit κ [BigMonster L κ K] [RegularUncountable κ] [SmallerThan κ C] [SmallerThan κ A] in
theorem fixes_one {x : K} {σ : K ≃[L] K} (h : σ x = x) : σ.Fixes {x} := by
  rintro _ rfl
  exact h

end Fixed

variable [Field K] {x y z : K}

variable (L K) in
/-- The automorphisms of the ambient structure respect the field operations.
This allows arbitrary extra relations in the language. -/
class FieldStructure : Prop where
  equiv : ∀ σ : K ≃[L] K, ∃ ρ : K ≃+* K, ∀ x, σ x = ρ x

variable (L) in
/-- The independence criterion for an additive generic: adding an independent element
leaves a sum independent of that element. -/
def Generic (C : Set K) (x : K) : Prop :=
  ∀ y : K, L.ForkIndep C {x} {y} → L.ForkIndep C {x + y} {y}

variable [FieldStructure L K]

theorem add_map (σ : K ≃[L] K) (x y : K) : σ (x+y) = σ x + σ y := by
  obtain ⟨ρ, hρ⟩ := FieldStructure.equiv σ
  simp only [hρ, map_add]

theorem mul_map (σ : K ≃[L] K) (x y : K) : σ (x*y) = σ x * σ y := by
  obtain ⟨ρ, hρ⟩ := FieldStructure.equiv σ
  simp only [hρ, map_mul]

theorem Generic.image (h : Generic L C x) {σ : K ≃[L] K} (hσ : σ.Fixes C) :
    Generic L C (σ x) := by
  intro y hy
  have hi : L.ForkIndep C {x} {σ.symm y} := by
    simpa only [image_singleton, Language.Equiv.symm_apply_apply] using
      hy.image_of_fixes forkSmall_isInvariant hσ.symm
  simpa only [image_singleton, add_map, Language.Equiv.apply_symm_apply] using
    (h _ hi).image_of_fixes forkSmall_isInvariant hσ

variable [BigMonster L κ K] [RegularUncountable κ] [IsSimpleIn L K]
  [SmallerThan κ C] [SmallerThan κ D]

include κ

/-- Translation by a parameter definable over the larger set. -/
theorem Generic.shift (h : Generic L C x) (hi : L.ForkIndep C {x} D)
    (hy : ∀ σ : K ≃[L] K, σ.Fixes (C ∪ D) → σ y = y) :
    L.ForkIndep C {x + y} D := by
  have hx : L.ForkIndep C {x} (D ∪ {y}) := by
    have hxy : L.Dominates C D (D ∪ {y}) := dom_of_fixed fun σ hσ =>
      (hσ.mono subset_union_right).union (fixes_one (hy σ hσ))
    exact (hxy _ hi.symm).symm
  have ha := h y (hx.mono_right subset_union_right)
  have hb : L.Dominates (C ∪ {y}) {x} {x + y} := by
    apply dom_of_fixed
    intro σ hσ
    exact fixes_one (by rw [add_map, hσ x (.inr rfl), hσ y (.inl (.inr rfl))])
  have hc : L.ForkIndep (C ∪ {y}) {x + y} D := hb _ (by indep only [hx])
  indep only [ha, hc]

theorem Generic.extend (h : Generic L C x) (hCD : C ⊆ D) (hi : L.ForkIndep C {x} D) :
    Generic L D x := by
  intro y hy
  have hx : L.ForkIndep C {x} (D ∪ {y}) := by indep only [hi, hy, hCD]
  have h' : L.ForkIndep C {x + y} (D ∪ {y}) :=
    h.shift hx fun _ hσ => hσ _ (.inr (.inr rfl))
  indep only [h', hCD]

/-- An invertible affine transform of a generic is independent of the parameters. -/
theorem Generic.affine (h : Generic L C x) (hi : L.ForkIndep C {x} D)
    {c b : K} (hc : c ≠ 0) (hcd : c ∈ D) (hbd : b ∈ D) : L.ForkIndep C {c*x + b} D := by
  obtain ⟨σ, hσ, h'⟩ := exists_fixes_forkIndep L C {x} (D ∪ {x})
  rw [image_singleton] at h'
  let u := σ x
  have hu : L.ForkIndep C {u} (D ∪ {x}) := h'
  have hv : L.ForkIndep C {c*x + b + u} (D ∪ {x}) := by
    rw [add_comm]
    apply (h.image hσ).shift hu
    intro τ hτ
    rw [add_map, hτ b (.inr (.inl hbd)), mul_map, hτ c (.inr (.inl hcd)), hτ x (.inr (.inr rfl))]
  have hx : L.ForkIndep C {x} (D ∪ {u}) := by indep only [hi, hu]
  have hy : L.ForkIndep C {x + (b+u)/c} (D ∪ {u}) := by
    apply h.shift hx
    intro τ hτ
    obtain ⟨ρ, hr⟩ := FieldStructure.equiv τ
    rw [hr, map_div₀, ← hr (b+u), add_map, hτ b (.inr (.inl hbd)),
      ← hr c, hτ u (.inr (.inr rfl)), hτ c (.inr (.inl hcd))]
  have hw : L.ForkIndep (C ∪ D) {c*x + b + u} {u} := by
    have hm' : L.Dominates (C ∪ D) {x + (b+u)/c} {c*x + b + u} := by
      apply dom_of_fixed
      intro τ hτ
      apply fixes_one
      have he : c*x + b + u = c*(x+(b+u)/c) := by
        rw [mul_add, mul_div_cancel₀ _ hc, add_assoc]
      rw [he, mul_map, hτ c (.inl (.inr hcd)), hτ _ (.inr rfl)]
    exact hm' _ (by indep only [hy])
  have hs : L.Dominates C ({c*x + b + u} ∪ {u}) {c*x + b} := by
    apply dom_of_fixed
    intro τ hτ
    apply fixes_one
    apply add_right_cancel (b := u)
    rw [← hτ u (.inr (.inr rfl)), ← add_map, hτ u (.inr (.inr rfl)),
      hτ _ (.inr (.inl rfl))]
  exact hs _ (by indep only [hu, hv, hw])

variable [IsModelSet L C]

private theorem Generic.shift_conj (ht : (L.completeTheory K).IsStable) (h : Generic L C x)
    (hi : L.ForkIndep C {x} D) {b c t : K} (hc : c ≠ 0) (he : c*b + z = t)
    (hp : ∃ σ : K ≃[L] K, σ.Fixes C ∧ σ z = t)
    (h0 : (0 : K) ∈ D) (hcd : c ∈ D) (hz : z ∈ D) (htd : t ∈ D) :
    ∃ σ : K ≃[L] K, σ.Fixes (C ∪ D) ∧ σ x = x + b := by
  have hv : L.ForkIndep C {c*x} D := by
    simpa only [add_zero] using h.affine hi hc hcd h0
  obtain ⟨ρ, hρ, hρz⟩ := stationary_one ht hp
    (ForkIndep.symm (hv.mono_right (singleton_subset_iff.2 hz)))
    (ForkIndep.symm (hv.mono_right (singleton_subset_iff.2 htd)))
  have hv' : ∃ τ : K ≃[L] K, τ.Fixes C ∧ τ (c*x+z) = c*x+t :=
    ⟨ρ, hρ.mono subset_union_left, by rw [add_map, hρz, hρ _ (.inr rfl)]⟩
  obtain ⟨σ, hσ, hσ'⟩ := stationary_one ht hv' (h.affine hi hc hcd hz)
    (h.affine hi hc hcd htd)
  refine ⟨σ, hσ, mul_left_cancel₀ hc (add_right_cancel (b := z) ?_)⟩
  rw [add_map, mul_map, hσ c (.inr hcd), hσ z (.inr hz)] at hσ'
  rw [hσ', mul_add, add_assoc, he]

/-- A generic over a model of an infinite stable field has translation-invariant
nonforking extensions. -/
theorem Generic.translate [Infinite K] (ht : (L.completeTheory K).IsStable) (h : Generic L C x)
    (hi : L.ForkIndep C {x} D) {b : K} (hb : b ∈ D) :
    ∃ σ : K ≃[L] K, σ.Fixes (C ∪ D) ∧ σ x = x + b := by
  by_cases hb' : b = 0
  · exact ⟨.refl L K, .refl _, by simp [hb']⟩
  obtain ⟨z, t, hne, hp⟩ := conjugates (L := L) (C := C)
  let c := (t-z)/b
  have hc : c ≠ 0 := div_ne_zero (sub_ne_zero.2 hne) hb'
  have he : c*b + z = t := by rw [div_mul_cancel₀ _ hb', sub_add_cancel]
  let E := ({0, c, z, t} : Set K)
  obtain ⟨τ, hτ, hf⟩ := exists_fixes_forkIndep L (C ∪ D) {x} E
  rw [image_singleton] at hf
  have hτc := hτ.mono (subset_union_left (s := C))
  have hi' : L.ForkIndep C {τ x} D := by
    simpa only [image_singleton, hτ.image_eq_of_subset subset_union_right] using
      hi.image_of_fixes forkSmall_isInvariant hτc
  obtain ⟨σ, hσ, hs⟩ := (h.image hτc).shift_conj ht (hi'.trans hf) hc he hp
    (by simp [E]) (by simp [E]) (by simp [E]) (by simp [E])
  have hσ' : σ.Fixes (C ∪ D) := hσ.mono (union_subset_union_right _ subset_union_left)
  refine ⟨τ.symm.comp (σ.comp τ), hτ.symm.comp (hσ'.comp hτ), ?_⟩
  rw [Language.Equiv.comp_apply, Language.Equiv.comp_apply, hs, add_map,
    Language.Equiv.symm_apply_apply, hτ.symm b (.inr hb)]

end P0037
