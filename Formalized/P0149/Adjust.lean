module

public import Formalized.P0149.Matches

/-!
# Adjusting one coordinate on the matches

Pick matches whose readouts form a basis. Neither obstruction occurs on a good pair,
so these matches span the whole match set and their prescribed values interpolate.
Setting one coordinate of the error on the basis therefore sets it on every match.
-/

@[expose] public section

open Module Function LinearMap

namespace P0149

noncomputable section

variable {p : ℕ} [Fact p.Prime] {X E Y : Type*} [AddCommGroup X] [Module (ZMod p) X]
  [AddCommGroup E] [Module (ZMod p) E] [AddCommGroup Y] [Module (ZMod p) Y]
  {T : X →ₗ[ZMod p] E →ₗ[ZMod p] Y} {ℓ : E →ₗ[ZMod p] ZMod p} {a : E → Y}
  {u : Plane p →ₗ[ZMod p] Y} {z : X} {s : ℕ} {v : Fin s → E}

/-- Pick a basis of the image span from a finite set of vectors. -/
private theorem select_basis [Finite E] (Z : Set E) (φ : E →ₗ[ZMod p] Y) :
    ∃ s ≤ Nat.card Z, ∃ v : Fin s → E, (∀ i, v i ∈ Z) ∧
      LinearIndependent (ZMod p) (φ ∘ v) ∧
      ∀ y ∈ Z, φ y ∈ Submodule.span (ZMod p) (Set.range (φ ∘ v)) := by
  let w : Z → Y := fun y => φ y.val
  obtain ⟨ι, b, hb, hspan, hi⟩ := exists_linearIndependent' (ZMod p) w
  have : Finite ι := Finite.of_injective b hb
  let e := (Finite.equivFin ι).symm
  refine ⟨Nat.card ι, Nat.card_le_card_of_injective b hb, fun i => (b (e i)).val,
    fun i => (b (e i)).property, hi.comp e e.injective, ?_⟩
  intro y hy
  change φ y ∈ Submodule.span (ZMod p) (Set.range ((w ∘ b) ∘ e))
  rw [e.surjective.range_comp, hspan]
  exact Submodule.subset_span ⟨⟨y, hy⟩, rfl⟩

variable [Finite E] [Finite Y] {h : Rich T}

/-- A match outside the span would give an independent tuple witnessing the second obstruction. -/
private theorem match_mem_span (hb : ¬ h.BadB ℓ a u z s)
    (hv : ∀ i, v i ∈ hits T ℓ a u z) (hi : LinearIndependent (ZMod p) (h.readout u ∘ v))
    {y : E} (hy : y ∈ hits T ℓ a u z)
    (hr : h.readout u y ∈ Submodule.span (ZMod p) (Set.range (h.readout u ∘ v))) :
    y ∈ Submodule.span (ZMod p) (Set.range v) := by
  by_contra hout
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod p)).mp hr
  have hf : y - ∑ i, c i • v i ∈ (h.readout u).ker := by
    rw [mem_ker, map_sub, map_sum]
    simp only [map_smul]
    exact sub_eq_zero.mpr hc.symm
  apply hb
  refine ⟨v, c, ⟨_, hf⟩, ?_⟩
  dsimp only
  rw [sub_add_cancel]
  refine ⟨(hi.of_comp (h.readout u)).finCons hout, ?_⟩
  intro i
  cases i using Fin.cases with
  | zero => exact hy
  | succ i => exact hv i

omit [Finite E] [Finite Y] in
/-- Both errors are in the plane. Their difference is the interpolation defect. -/
private theorem interpolate (ha : ¬ BadA T ℓ a u z s)
    (hv : ∀ i, v i ∈ hits T ℓ a u z) (hi : LinearIndependent (ZMod p) v)
    {y : E} (hy : y ∈ hits T ℓ a u z) {c : Fin s → ZMod p}
    (hc : ∑ i, c i • v i = y) : a y = ∑ i, c i • a (v i) := by
  have hd : defect a v c ∈ u.range := by
    have hs : ∑ i, c i • (T z (v i) - a (v i)) ∈ u.range :=
      u.range.sum_mem fun i _ => u.range.smul_mem _ (hv i).2
    have ht : T z y = ∑ i, c i • T z (v i) := by
      rw [← hc, map_sum]
      simp only [map_smul]
    have hm := u.range.sub_mem hs hy.2
    simp only [smul_sub, Finset.sum_sub_distrib, ← ht, sub_sub_sub_cancel_left] at hm
    rw [defect, hc]
    exact hm
  have he : defect a v c = 0 := by_contra fun hn => ha ⟨v, c, hi, hv, hn, hd⟩
  rw [defect, hc, sub_eq_zero] at he
  exact he

variable {K : ℕ}

/-- The matches and their prescribed values are recovered with the same coefficients. -/
private theorem Rich.Good.basis (hg : h.Good ℓ a K u z) :
    ∃ s ≤ K, ∃ v : Fin s → E, LinearIndependent (ZMod p) (h.readout u ∘ v) ∧
      ∀ y ∈ hits T ℓ a u z, ∃ c : Fin s → ZMod p,
        ∑ i, c i • v i = y ∧ a y = ∑ i, c i • a (v i) := by
  obtain ⟨s, hsize, v, hv, hi, hspan⟩ := select_basis (hits T ℓ a u z) (h.readout u)
  have hs := hsize.trans hg.2.1.le
  refine ⟨s, hs, v, hi, fun y hy => ?_⟩
  have hm := match_mem_span (hg.2.2.2 s hs) hv hi hy (hspan y hy)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod p)).mp hm
  exact ⟨c, hc, interpolate (hg.2.2.1 s hs) hv (hi.of_comp _) hy hc⟩

omit [Finite E] [Finite Y] in
/-- Agreement of the scalar error with the hyperplane equation rules out every exact match. -/
private theorem escapes_of_basis (P : steps T u) (ψ : Y →ₗ[ZMod p] ZMod p)
    (hb : ∀ y ∈ hits T ℓ a u z, ∃ c : Fin s → ZMod p,
      ∑ i, c i • v i = y ∧ a y = ∑ i, c i • a (v i))
    (hp : ∀ i, ψ ((T z + u.comp P.val) (v i)) = ℓ (v i) + ψ (a (v i))) :
    Escapes ℓ a (T z + u.comp P.val) := by
  intro y hy he
  have hm : y ∈ hits T ℓ a u z := by
    refine ⟨hy, -(P.val y), ?_⟩
    change T z y + u (P.val y) = a y at he
    rw [map_neg, ← he, sub_add_eq_sub_sub, sub_self, zero_sub]
  obtain ⟨c, hc, ha⟩ := hb y hm
  have hψ : ψ ((T z + u.comp P.val) y) = ℓ y + ψ (a y) := by
    rw [ha, ← hc]
    simp only [map_sum, map_smul, hp, smul_add, Finset.sum_add_distrib]
  rw [he, hy, ← sub_eq_iff_eq_add, sub_self] at hψ
  exact zero_ne_one hψ

/-- For a good pair, at least a fraction `p⁻ᴷ` of the permitted perturbations escape. -/
theorem Rich.Good.adjust {K : ℕ} {u : Plane p →ₗ[ZMod p] Y} {z : X}
    (hg : h.Good ℓ a K u z) :
    ((p : ℝ) ^ K)⁻¹ ≤ freq (fun P : steps T u => Escapes ℓ a (T z + u.comp P.val)) := by
  obtain ⟨s, hs, v, hi, hb⟩ := hg.basis
  let ψ := (h.pick u).comp u.leftInverse
  have hψ (w : Plane p) : ψ (u w) = h.pick u w := by
    exact congrArg (h.pick u) (leftInverse_apply_of_inj (ker_eq_bot.mpr hg.1) w)
  let L : steps T u →ₗ[ZMod p] V p s := (observe v).comp (coord T u (h.pick u))
  let b : V p s := fun i => ℓ (v i) + ψ (a (v i)) - ψ (T z (v i))
  have hL : Surjective L := h.surj_coord u hi
  calc
    ((p : ℝ) ^ K)⁻¹ ≤ ((p : ℝ) ^ s)⁻¹ := by
      have hp : 1 ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
      rw [inv_le_inv₀ (by positivity) (by positivity)]
      exact pow_le_pow_right₀ hp hs
    _ = freq (fun P => L P = b) := by
      have hf := freq_surj (p := p) (X := ↥(steps T u)) (Y := V p s) L hL b
      rw [card_V, Nat.cast_pow] at hf
      exact hf.symm
    _ ≤ _ := by
      refine freq_mono fun P hP => escapes_of_basis P ψ hb ?_
      intro i
      have he : h.pick u (P.val (v i)) = ℓ (v i) + ψ (a (v i)) - ψ (T z (v i)) :=
        congrFun hP i
      change ψ (T z (v i) + u (P.val (v i))) = _
      rw [map_add ψ, hψ, he, add_sub_cancel]

end

end P0149
