module

public import Formalized.P0103.Hulls
import Formalized.P0103.Convex
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/-!
# The Helly property of the sets of the parameters

Let `r` be a directed graph without closed walks of length at most `4`; in this file only the
lengths `1` and `2` matter. We write `Q_y` for the set `D (outer r v)` of a parameter `y = (v, D)`,
and `S_y` for its hull. If any two of finitely many sets `Q_y` have a common point, then all of them
have a common point (`P0103.exists_forall_inLarge`).

The sets `Q_y` are not subtrees, but their unions with the hulls `S_y` are. So these unions have a
common point, and we may assume that it is `1`. If `1` belongs to all sets `Q_y`, we are done.
Otherwise `1` belongs to `S_y`, but not to `Q_y`, for some `y = (v, D)`. Then `D` contains a power
`v ^ s` with `s ≠ 0`. We show that `v ^ s` belongs to the sets `Q_z` of all other parameters
`z = (w, E)`. Let `x` be a common point of `Q_y` and `Q_z`. The letter `v` occurs in `x` with the
total exponent `s`.

* Let `1` belong to `Q_z`. If `v` is not a generator of `outer r w`, then `v = w`, or there is an
  arrow `w → v`. In both cases the exponent of `v` in `x` is `0`, which is not true. So `v ^ s`
  belongs to `outer r w` and to `Q_z`.
* Let `1` belong to `S_z`, but not to `Q_z`. If `v = w`, then `E` contains `v ^ s`. If `v ≠ w`, then
  there are arrows in both directions between `v` and `w` (`P0103.not_inLarge_of_ne`), which is not
  possible.
-/

@[expose] public section

open FreeGroup

namespace P0103

variable {V : Type*} [DecidableEq V] {r : V → V → Prop} {a c d x : FreeGroup V} {y z : Par r}

/-- The letter `v` has the same exponent in all elements of the set `D (outer r v)` of a parameter
`(v, D)`. -/
theorem InLarge.expo_eq (hd : InCoset d y) (hx : InLarge x y) : expo y.1 x = expo y.1 d := by
  obtain ⟨d', hd', h⟩ := hx
  have h₁ : expo y.1 (d⁻¹ * d') = 1 := ((inCoset_iff_of_inCoset hd).1 hd').2
  have h₂ := expo_eq_one_of_mem_outer h
  rw [_root_.map_mul, _root_.map_inv, inv_mul_eq_one] at h₁ h₂
  rw [← h₂, ← h₁]

/-- If the hull of `y = (v, D)` contains `1` and `s` is the exponent of `v` in an element of
`D (outer r v)`, then `D` contains `v ^ s`. -/
theorem inCoset_zpow (h₁ : InHull 1 y) (hx : InLarge x y) :
    InCoset (of y.1 ^ (expo y.1 x).toAdd) y := by
  obtain ⟨d, hd⟩ := exists_inCoset y
  have hd₁ : d ∈ inner r y.1 := by simpa using (inHull_iff_of_inHull h₁).1 hd.inHull
  refine (inCoset_iff_of_inCoset hd).2
    ⟨(inner r y.1).mul_mem (inv_mem hd₁) (zpow_mem (of_mem_inner _) _), ?_⟩
  change expo y.1 _ = 1
  rw [_root_.map_mul, _root_.map_inv, inv_mul_eq_one, map_zpow, expo_of_self, ← ofAdd_zsmul,
    smul_eq_mul, mul_one, ofAdd_toAdd, hx.expo_eq hd]

/-- If the hull of `y = (v, D)` contains `1`, then every element `x` of `D (outer r v)` has a prefix
`a` in `D` such that `a⁻¹ x` belongs to `outer r v`. -/
theorem InLarge.exists_isPrefix (h₁ : InHull 1 y) (hx : InLarge x y) :
    ∃ a, InCoset a y ∧ IsPrefix a x ∧ a⁻¹ * x ∈ outer r y.1 := by
  obtain ⟨s, hs, hso, hsa⟩ := exists_nearest (y := x⁻¹ • y) (by
    have := (inLarge_smul (x := x) (y := y) x⁻¹).2 hx
    rwa [inv_mul_cancel] at this)
  rw [smul_fst] at hso
  refine ⟨x * s, (inCoset_smul x⁻¹).1 (by rwa [inv_mul_cancel_left]), ?_,
    by simpa using inv_mem hso⟩
  have h₂ := hsa _ ((inHull_smul x⁻¹).2 h₁)
  rw [mul_one, isPrefix_iff_between, ← between_mul_left x, mul_one, mul_inv_cancel] at h₂
  exact isPrefix_iff_between.2 h₂.symm

/-- If `1` belongs to the hull of `y = (v, D)`, but not to the set `D (outer r v)`, then the letter
`v` occurs in all elements of `D`. -/
theorem InCoset.mem_letters (ha : InCoset a y) (h₁ : InHull 1 y) (h₁' : ¬ InLarge 1 y) :
    y.1 ∈ letters a := by
  by_contra h
  have ha₁ := (inHull_iff_of_inHull ha.inHull).1 h₁
  refine h₁' (InCoset.inLarge ((inCoset_iff_of_inCoset ha).2 ⟨ha₁, ?_⟩))
  change expo y.1 _ = 1
  rw [mul_one, _root_.map_inv, expo_eq_one h, inv_one]

/-- One half of the proof of `P0103.not_inLarge_of_ne`. -/
theorem false_of_isPrefix (hr : NoShortCycles r) (hyz : y.1 ≠ z.1) (hy : InHull 1 y)
    (hy' : ¬ InLarge 1 y) (hz : InHull 1 z) (hz' : ¬ InLarge 1 z) (ha : InCoset a y)
    (hc : InCoset c z) (hax : a⁻¹ * x ∈ outer r y.1) (hac : IsPrefix a c) (hcx : IsPrefix c x) :
    False := by
  have ha₁ : a ∈ inner r y.1 := by simpa using (inHull_iff_of_inHull hy).1 ha.inHull
  have hc₁ : c ∈ inner r z.1 := by simpa using (inHull_iff_of_inHull hz).1 hc.inHull
  -- the vertex of `y` occurs in `a`, and so in `c`
  have h₁ : r y.1 z.1 := (mem_inner_iff.1 hc₁
    (hac.letters_eq ▸ .inl (ha.mem_letters hy hy'))).resolve_right hyz
  -- the vertex of `z` occurs in `c`, and so in `a` or in `a⁻¹ x`
  have h₂ : z.1 ∈ letters a ∪ letters (a⁻¹ * x) := by
    rw [← (hac.trans hcx).letters_eq, hcx.letters_eq]
    exact .inl (hc.mem_letters hz hz')
  rcases h₂ with h₂ | h₂
  · exact hr.two _ _ h₁ ((mem_inner_iff.1 ha₁ h₂).resolve_right hyz.symm)
  · exact (mem_outer_iff.1 hax h₂).1 h₁

/-- Let `1` belong to the hulls of `y` and `z`, but not to the sets `Q_y` and `Q_z`. If `y` and `z`
belong to different vertices, then `Q_y` and `Q_z` are disjoint. -/
theorem not_inLarge_of_ne (hr : NoShortCycles r) (hyz : y.1 ≠ z.1) (hy : InHull 1 y)
    (hy' : ¬ InLarge 1 y) (hz : InHull 1 z) (hz' : ¬ InLarge 1 z) (hx : InLarge x y) :
    ¬ InLarge x z := by
  intro hx'
  obtain ⟨a, ha, hax, hao⟩ := hx.exists_isPrefix hy
  obtain ⟨c, hc, hcx, hco⟩ := hx'.exists_isPrefix hz
  rcases le_total a.norm c.norm with h | h
  · exact false_of_isPrefix hr hyz hy hy' hz hz' ha hc hao (hax.of_norm_le hcx h) hcx
  · exact false_of_isPrefix hr hyz.symm hz hz' hy hy' hc ha hco (hcx.of_norm_le hax h) hax

/-- Let `1` belong to the set `Q_z` of the parameter `z = (w, E)`, and let `x` be another element of
`Q_z`. If a vertex `v` occurs in `x` with a total exponent different from `0`, then `v` belongs to
`outer r w`. -/
theorem of_mem_outer (hr : NoShortCycles r) (hz : InLarge 1 z) (hx : InLarge x z) {v : V}
    (hv : expo v x ≠ 1) : of v ∈ outer r z.1 := by
  by_contra h
  have h₁ : r z.1 v ∨ v = z.1 := by
    by_contra! h'
    exact h (Subgroup.subset_closure ⟨v, h', rfl⟩)
  -- the elements of `outer r w` and of `core r w` have the exponent `0`
  have hout {g} (hg : g ∈ outer r z.1) : expo v g = 1 :=
    expo_eq_one fun h₂ => h₁.elim (mem_outer_iff.1 hg h₂).1 (mem_outer_iff.1 hg h₂).2
  have hcore {g} (hg : g ∈ core r z.1) : expo v g = 1 := by
    rcases h₁ with h₁ | rfl
    · refine expo_eq_one fun h₂ => ?_
      rcases mem_inner_iff.1 (core_le_inner hg) h₂ with h₃ | h₃
      · exact hr.two _ _ h₁ h₃
      · exact hr.one _ (h₃ ▸ h₁)
    · exact hg.2
  obtain ⟨d, hd, h₂⟩ := hz
  obtain ⟨d', hd', h₃⟩ := hx
  have h₄ := hcore ((inCoset_iff_of_inCoset hd).1 hd')
  have h₅ := hout h₂
  have h₆ := hout h₃
  rw [mul_one, _root_.map_inv, inv_eq_one] at h₅
  rw [_root_.map_mul, _root_.map_inv, h₅, inv_one, one_mul] at h₄
  rw [_root_.map_mul, _root_.map_inv, h₄, inv_one, one_mul] at h₆
  exact hv h₆

/-- **The Helly property, a precise form.** Let `y k` be parameters and let `d k` belong to the
coset of `y k`. Suppose that any two of the sets `Q_{y k}` have a common point, and that `1` belongs
to the unions of these sets and the hulls. Then `1` belongs to all sets `Q_{y k}`, or for some `k`
with `y k = (v, D)` the element `v ^ s` belongs to all of them, where `s` is the exponent of `v` in
`d k`. -/
theorem forall_inLarge_one_or (hr : NoShortCycles r) {K : Type*} {y : K → Par r}
    (h₁ : ∀ k, InHull 1 (y k) ∨ InLarge 1 (y k))
    (h : ∀ k l, ∃ x, InLarge x (y k) ∧ InLarge x (y l)) {d : K → FreeGroup V}
    (hd : ∀ k, InCoset (d k) (y k)) :
    (∀ k, InLarge 1 (y k)) ∨
      ∃ k, ∀ l, InLarge (of (y k).1 ^ (expo (y k).1 (d k)).toAdd) (y l) := by
  by_cases h₀ : ∀ k, InLarge 1 (y k)
  · exact .inl h₀
  push Not at h₀
  obtain ⟨k, hk⟩ := h₀
  have hk₁ := (h₁ k).resolve_right hk
  have hu := inCoset_zpow hk₁ (hd k).inLarge
  refine .inr ⟨k, fun l => ?_⟩
  obtain ⟨x, hxk, hxl⟩ := h k l
  -- the vertex of `y k` has the same exponent in `x` and in `d k`
  have hxx : expo (y k).1 (d k) = expo (y k).1 x := (hxk.expo_eq (hd k)).symm
  have hx₁ : expo (y k).1 x ≠ 1 := by
    intro h'
    rw [hxx, h', toAdd_one, zpow_zero] at hu
    exact hk hu.inLarge
  rw [hxx]
  by_cases hl : InLarge 1 (y l)
  · simpa using hl.mul (zpow_mem (of_mem_outer hr hl hxl hx₁) (expo (y k).1 x).toAdd)
  · have hl₁ := (h₁ l).resolve_right hl
    by_cases hkl : (y k).1 = (y l).1
    · rw [hkl]
      exact (inCoset_zpow hl₁ hxl).inLarge
    · exact (not_inLarge_of_ne hr hkl hk₁ hk hl₁ hl hxk hxl).elim

/-- The same for an arbitrary point `q` in the place of `1`. -/
theorem forall_inLarge_or (hr : NoShortCycles r) {K : Type*} {y : K → Par r} {q : FreeGroup V}
    (hq : ∀ k, InHull q (y k) ∨ InLarge q (y k))
    (h : ∀ k l, ∃ x, InLarge x (y k) ∧ InLarge x (y l)) {d : K → FreeGroup V}
    (hd : ∀ k, InCoset (d k) (y k)) :
    (∀ k, InLarge q (y k)) ∨
      ∃ k, ∀ l, InLarge (q * of (y k).1 ^ (expo (y k).1 (q⁻¹ * d k)).toAdd) (y l) := by
  have key (k) := inLarge_smul (x := q) (y := y k) q⁻¹
  have key' (k) := inHull_smul (x := q) (y := y k) q⁻¹
  simp only [inv_mul_cancel] at key key'
  refine (forall_inLarge_one_or hr (y := fun k => q⁻¹ • y k)
    (fun k => (hq k).imp (key' k).2 (key k).2) (fun k l => ?_) (d := fun k => q⁻¹ * d k)
      fun k => (inCoset_smul q⁻¹).2 (hd k)).imp (fun h k => (key k).1 (h k)) ?_
  · obtain ⟨x, hx, hx'⟩ := h k l
    exact ⟨q⁻¹ * x, (inLarge_smul _).2 hx, (inLarge_smul _).2 hx'⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, fun l => (inLarge_smul q⁻¹).1 (by rw [inv_mul_cancel_left]; exact hk l)⟩

/-- **The Helly property.** Let `r` be a directed graph without closed walks of length at most `4`.
If any two of the sets `D_y (outer r v)` for finitely many parameters `y` have a common point, then
all of them have a common point. -/
theorem exists_forall_inLarge (hr : NoShortCycles r) {K : Type*} [Finite K] {y : K → Par r}
    (h : ∀ k l, ∃ x, InLarge x (y k) ∧ InLarge x (y l)) : ∃ x, ∀ k, InLarge x (y k) := by
  obtain ⟨q, hq⟩ := exists_forall_mem_of_isConvex (fun k => isConvex_hull_union (y k))
    fun k l => (h k l).imp fun x hx => ⟨.inr hx.1, .inr hx.2⟩
  choose d hd using fun k => exists_inCoset (y k)
  rcases forall_inLarge_or hr hq h hd with h | ⟨k, h⟩
  exacts [⟨q, h⟩, ⟨_, h⟩]

/-- **Few points are enough.** For finitely many parameters `y i` there is a set `X` of at most
`ℓ (ℓ + 1)` points, where `ℓ` is the number of the indices, with the following property. If the sets
`D_y (outer r v)` for some of the parameters have a common point, then they have a common point in
`X`. -/
theorem exists_finset_points (hr : NoShortCycles r) {I : Type*} [Fintype I] [Nonempty I]
    (y : I → Par r) : ∃ X : Finset (FreeGroup V),
      X.card ≤ Fintype.card I * (Fintype.card I + 1) ∧ ∀ E : Finset I,
        (∃ x, ∀ i ∈ E, InLarge x (y i)) → ∃ x ∈ X, ∀ i ∈ E, InLarge x (y i) := by
  classical
  choose d hd using fun k => exists_inCoset (y k)
  -- the shortest elements of the unions of the hulls and the sets
  choose g hg hga using fun i => (isConvex_hull_union (y i)).exists_forall_isPrefix
    ⟨d i, .inl (hd i).inHull⟩
  let p (z : I × Option I) : FreeGroup V := z.2.elim (g z.1) fun k =>
    g z.1 * of (y k).1 ^ (expo (y k).1 ((g z.1)⁻¹ * d k)).toAdd
  refine ⟨Finset.univ.image p, Finset.card_image_le.trans (by simp), fun E ⟨x, hx⟩ => ?_⟩
  have hp (z) : p z ∈ Finset.univ.image p := Finset.mem_image_of_mem p (Finset.mem_univ z)
  rcases E.eq_empty_or_nonempty with rfl | hE
  · exact ⟨_, hp (Classical.arbitrary _), by simp⟩
  -- the longest one among those of the parameters in `E` belongs to all these unions
  obtain ⟨i, hi, hmax⟩ := E.exists_max_image (fun i => (g i).norm) hE
  have hgE (j : E) : InHull (g i) (y j) ∨ InLarge (g i) (y j) := by
    have h₁ := hga i x (.inr (hx i hi))
    have h₂ := hga j x (.inr (hx j j.2))
    exact isConvex_hull_union (y j) _ (hg j) x (.inr (hx j j.2)) _
      ((h₂.of_norm_le h₁ (hmax j j.2)).between h₁)
  rcases forall_inLarge_or hr (y := fun j : E => y j) hgE
    (fun j l => ⟨x, hx j j.2, hx l l.2⟩) (d := fun j => d j) fun j => hd j with h | ⟨k, h⟩
  · exact ⟨_, hp (i, none), fun j hj => h ⟨j, hj⟩⟩
  · exact ⟨_, hp (i, some k), fun j hj => h ⟨j, hj⟩⟩

end P0103
