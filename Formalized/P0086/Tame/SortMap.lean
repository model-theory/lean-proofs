module

public import Formalized.Common.GermValuation
public import Formalized.Common.ValuedExtension
public import PaperLib.RingTheory.Valuation.Ramification.Basic

/-!
# P0086: maps between value groups and residue fields

Let `(A, V)` and `(B, W)` be valued fields. An embedding of the value group and the residue field of
`A` into the value group and the residue field of `B` can be described by a map `r : A → B` that
chooses, for every element `x` of `A`, an element `r x` with the prescribed value and, if `x` is
integral, with the prescribed residue. Such a map is called a *sort map*
(`P0086.Tame.IsSortMap`).

Let `i : C → A` and `h : C → B` be homomorphisms of fields. The homomorphism `h` *follows* `r`
(`P0086.Tame.Follows`) if `h y` and `r (i y)` have the same value and, if they are integral, the
same residue, for all `y` in `C`. We want to extend homomorphisms that follow a given sort map.
-/

@[expose] public section

open Filter IsLocalRing ValuationSubring

namespace P0086.Tame

variable {A B C : Type*} [Field A] [Field B] [Field C]

/-- The map `r` describes an embedding of the value group and the residue field of `(A, V)` into the
value group and the residue field of `(B, W)`. -/
structure IsSortMap (V : ValuationSubring A) (W : ValuationSubring B) (r : A → B) : Prop where
  map_zero : r 0 = 0
  valuation_le_iff (x y : A) :
    W.valuation (r x) ≤ W.valuation (r y) ↔ V.valuation x ≤ V.valuation y
  valuation_mul (x y : A) : W.valuation (r (x * y)) = W.valuation (r x * r y)
  sub_add_lt (x y : A) : x ∈ V → y ∈ V → W.valuation (r (x + y) - (r x + r y)) < 1
  sub_mul_lt (x y : A) : x ∈ V → y ∈ V → W.valuation (r (x * y) - r x * r y) < 1
  sub_one_lt : W.valuation (r 1 - 1) < 1

/-- The homomorphism `h` induces the map between value groups and residue fields that is described
by `r`. -/
structure Follows (V : ValuationSubring A) (W : ValuationSubring B) (r : A → B) (i : C →+* A)
    (h : C →+* B) : Prop where
  valuation_eq (y : C) : W.valuation (h y) = W.valuation (r (i y))
  sub_lt (y : C) : i y ∈ V → W.valuation (h y - r (i y)) < 1

/-- The identity is a sort map. -/
theorem isSortMap_id (V : ValuationSubring A) : IsSortMap V V id where
  map_zero := rfl
  valuation_le_iff _ _ := Iff.rfl
  valuation_mul _ _ := rfl
  sub_add_lt _ _ _ _ := by simp
  sub_mul_lt _ _ _ _ := by simp
  sub_one_lt := by simp

namespace IsSortMap

variable {V : ValuationSubring A} {W : ValuationSubring B} {r : A → B} (hr : IsSortMap V W r)

include hr

theorem valuation_eq_iff (x y : A) :
    W.valuation (r x) = W.valuation (r y) ↔ V.valuation x = V.valuation y := by
  rw [le_antisymm_iff, le_antisymm_iff, hr.valuation_le_iff, hr.valuation_le_iff]

theorem valuation_lt_iff (x y : A) :
    W.valuation (r x) < W.valuation (r y) ↔ V.valuation x < V.valuation y := by
  rw [← not_le, ← not_le, hr.valuation_le_iff]

theorem valuation_one : W.valuation (r 1) = 1 := by
  have h := Valuation.map_eq_of_sub_lt W.valuation (x := 1) (y := r 1)
    (by rw [_root_.map_one]; exact hr.sub_one_lt)
  rw [h, _root_.map_one]

theorem valuation_le_one_iff (x : A) : W.valuation (r x) ≤ 1 ↔ V.valuation x ≤ 1 := by
  rw [← hr.valuation_one, hr.valuation_le_iff, _root_.map_one]

theorem valuation_lt_one_iff (x : A) : W.valuation (r x) < 1 ↔ V.valuation x < 1 := by
  rw [← hr.valuation_one, hr.valuation_lt_iff, _root_.map_one]

theorem mem_iff (x : A) : r x ∈ W ↔ x ∈ V := by
  rw [← W.valuation_le_one_iff, hr.valuation_le_one_iff, V.valuation_le_one_iff]

theorem valuation_pow (x : A) (n : ℕ) : W.valuation (r (x ^ n)) = W.valuation (r x) ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, hr.valuation_one]
  | succ n ih => rw [pow_succ, pow_succ, hr.valuation_mul, _root_.map_mul, ih]

theorem valuation_inv (x : A) : W.valuation (r x⁻¹) = (W.valuation (r x))⁻¹ := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [inv_zero, hr.map_zero, _root_.map_zero, inv_zero]
  · refine eq_inv_of_mul_eq_one_left ?_
    rw [← _root_.map_mul, ← hr.valuation_mul, inv_mul_cancel₀ hx, hr.valuation_one]

theorem valuation_zpow (x : A) (n : ℤ) : W.valuation (r (x ^ n)) = W.valuation (r x) ^ n := by
  cases n with
  | ofNat n => simpa using hr.valuation_pow x n
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc, hr.valuation_inv, hr.valuation_pow]

/-- Integral elements with the same residue are mapped to elements with the same residue. -/
theorem sub_lt_one {x y : A} (hx : x ∈ V) (h : V.valuation (x - y) < 1) :
    W.valuation (r x - r y) < 1 := by
  have h1 : x - y ∈ V := (V.valuation_le_one_iff _).1 h.le
  have hy : y ∈ V := by
    have h2 := V.toSubring.sub_mem hx h1
    rwa [sub_sub_cancel] at h2
  have h2 := hr.sub_add_lt (x - y) y h1 hy
  rw [sub_add_cancel] at h2
  have h3 := (hr.valuation_lt_one_iff (x - y)).2 h
  have h4 := W.valuation.map_add_lt h2 h3
  rwa [show r x - (r (x - y) + r y) + r (x - y) = r x - r y by ring] at h4

end IsSortMap

namespace Follows

variable {V : ValuationSubring A} {W : ValuationSubring B} {r : A → B} {i : C →+* A} {h : C →+* B}

/-- The two homomorphisms induce the same valuation ring. -/
theorem comap_eq (hr : IsSortMap V W r) (hh : Follows V W r i h) : W.comap h = V.comap i := by
  ext y
  rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, ← W.valuation_le_one_iff,
    hh.valuation_eq, hr.valuation_le_one_iff, V.valuation_le_one_iff]

theorem comp {C₀ : Type*} [Field C₀] (hh : Follows V W r i h) (a : C₀ →+* C) :
    Follows V W r (i.comp a) (h.comp a) where
  valuation_eq y := hh.valuation_eq (a y)
  sub_lt y := hh.sub_lt (a y)

/-- A homomorphism that preserves the valuation ring follows `r` if it does so on a subfield such
that every element can be approximated by elements of the subfield. -/
theorem of_forall_exists (hr : IsSortMap V W r) {C₀ : Type*} [Field C₀] {a : C₀ →+* C}
    (hh : Follows V W r (i.comp a) (h.comp a)) (hcomap : W.comap h = V.comap i)
    (happ : ∀ y, y ≠ 0 → ∃ c, V.valuation (i y - i (a c)) < V.valuation (i y)) :
    Follows V W r i h := by
  -- the homomorphism `h` preserves the order of the values
  have key (x y : C) : W.valuation (h x) < W.valuation (h y) ↔
      V.valuation (i x) < V.valuation (i y) := by
    rw [← valuation_comap_lt_iff, ← valuation_comap_lt_iff, hcomap]
  constructor
  · intro y
    rcases eq_or_ne y 0 with rfl | hy
    · rw [map_zero h, map_zero i, hr.map_zero]
    obtain ⟨c, hc⟩ := happ y hy
    have h1 := hc
    rw [← map_sub, ← key, map_sub] at h1
    rw [← Valuation.map_eq_of_sub_lt W.valuation (by rwa [Valuation.map_sub_swap]),
      show W.valuation (h (a c)) = _ from hh.valuation_eq c, hr.valuation_eq_iff]
    exact Valuation.map_eq_of_sub_lt V.valuation (by rwa [Valuation.map_sub_swap])
  · intro y hy
    rcases eq_or_ne y 0 with rfl | hy0
    · rw [map_zero h, map_zero i, hr.map_zero, sub_zero, map_zero]
      exact zero_lt_one
    obtain ⟨c, hc⟩ := happ y hy0
    have hc1 : V.valuation (i y - i (a c)) < 1 := hc.trans_le ((V.valuation_le_one_iff _).2 hy)
    have h1 : W.valuation (h y - h (a c)) < 1 := by
      rw [← map_one V.valuation, ← map_one i, ← map_sub, ← key, map_sub, map_one, map_one] at hc1
      exact hc1
    have hcV : i (a c) ∈ V := by
      have h2 := V.toSubring.sub_mem hy ((V.valuation_le_one_iff _).1 hc1.le)
      rwa [sub_sub_cancel] at h2
    have h2 := hh.sub_lt c hcV
    have h3 := hr.sub_lt_one hy hc1
    rw [show h y - r (i y) = (h y - h (a c)) + (h (a c) - r (i (a c))) - (r (i y) - r (i (a c)))
      by ring]
    exact W.valuation.map_sub_lt (W.valuation.map_add_lt h1 h2) h3

end Follows

/-! ### Elements with corresponding residues -/

/-- The element `x` is integral, and the residue of `y` is the image of the residue of `x`. -/
def ResidueRel (V : ValuationSubring A) (W : ValuationSubring B) (r : A → B) (x : A) (y : B) :
    Prop := x ∈ V ∧ W.valuation (y - r x) < 1

namespace ResidueRel

variable {V : ValuationSubring A} {W : ValuationSubring B} {r : A → B}

theorem mem (hr : IsSortMap V W r) {x : A} {y : B} (h : ResidueRel V W r x y) : y ∈ W := by
  have h1 := W.toSubring.add_mem ((W.valuation_le_one_iff _).1 h.2.le) ((hr.mem_iff x).2 h.1)
  rwa [sub_add_cancel] at h1

theorem add (hr : IsSortMap V W r) {x x' : A} {y y' : B} (h : ResidueRel V W r x y)
    (h' : ResidueRel V W r x' y') : ResidueRel V W r (x + x') (y + y') := by
  refine ⟨V.toSubring.add_mem h.1 h'.1, ?_⟩
  rw [show y + y' - r (x + x') =
    (y - r x) + (y' - r x') - (r (x + x') - (r x + r x')) by ring]
  exact W.valuation.map_sub_lt (W.valuation.map_add_lt h.2 h'.2) (hr.sub_add_lt _ _ h.1 h'.1)

theorem mul (hr : IsSortMap V W r) {x x' : A} {y y' : B} (h : ResidueRel V W r x y)
    (h' : ResidueRel V W r x' y') : ResidueRel V W r (x * x') (y * y') := by
  refine ⟨V.toSubring.mul_mem h.1 h'.1, ?_⟩
  rw [show y * y' - r (x * x') =
    (y - r x) * y' + r x * (y' - r x') - (r (x * x') - r x * r x') by ring]
  refine W.valuation.map_sub_lt (W.valuation.map_add_lt ?_ ?_) (hr.sub_mul_lt _ _ h.1 h'.1)
  · rw [map_mul]
    exact (mul_le_of_le_one_right zero_le ((W.valuation_le_one_iff _).2 (h'.mem hr))).trans_lt h.2
  · rw [map_mul]
    exact (mul_le_of_le_one_left zero_le ((hr.valuation_le_one_iff x).2
      ((V.valuation_le_one_iff x).2 h.1))).trans_lt h'.2

theorem one (hr : IsSortMap V W r) : ResidueRel V W r 1 1 := by
  refine ⟨V.one_mem, ?_⟩
  rw [Valuation.map_sub_swap]
  exact hr.sub_one_lt

theorem zero (hr : IsSortMap V W r) : ResidueRel V W r 0 0 := by
  refine ⟨V.zero_mem, ?_⟩
  rw [hr.map_zero, sub_zero, map_zero]
  exact zero_lt_one

theorem pow (hr : IsSortMap V W r) {x : A} {y : B} (h : ResidueRel V W r x y) (n : ℕ) :
    ResidueRel V W r (x ^ n) (y ^ n) := by
  induction n with
  | zero => simpa using one hr
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul hr h

theorem sum (hr : IsSortMap V W r) {κ : Type*} (s : Finset κ) {f : κ → A} {g : κ → B}
    (h : ∀ k ∈ s, ResidueRel V W r (f k) (g k)) :
    ResidueRel V W r (∑ k ∈ s, f k) (∑ k ∈ s, g k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero hr
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self k s)).add hr
      (ih fun k' hk' => h k' (Finset.mem_insert_of_mem hk'))

theorem valuation_eq_one_iff (hr : IsSortMap V W r) {x : A} {y : B} (h : ResidueRel V W r x y) :
    W.valuation y = 1 ↔ V.valuation x = 1 := by
  have h1 : V.valuation x = 1 ↔ W.valuation (r x) = 1 := by
    rw [← hr.valuation_one, hr.valuation_eq_iff, map_one]
  rw [h1]
  constructor
  · intro h2
    rw [← h2]
    exact Valuation.map_eq_of_sub_lt _ (by rw [Valuation.map_sub_swap, h2]; exact h.2)
  · intro h2
    rw [← h2]
    exact Valuation.map_eq_of_sub_lt _ (by rw [h2]; exact h.2)

theorem inv (hr : IsSortMap V W r) {x : A} {y : B} (h : ResidueRel V W r x y)
    (hx : V.valuation x = 1) : ResidueRel V W r x⁻¹ y⁻¹ := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact zero_ne_one ((map_zero _).symm.trans hx)
  have hy := (h.valuation_eq_one_iff hr).2 hx
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact zero_ne_one ((map_zero _).symm.trans hy)
  have hxV : x⁻¹ ∈ V := by
    rw [← V.valuation_le_one_iff, map_inv₀, hx, inv_one]
  refine ⟨hxV, ?_⟩
  have h1 : ResidueRel V W r x⁻¹ (r x⁻¹) := ⟨hxV, by simp⟩
  have h2 := (h.mul hr h1).2
  rw [mul_inv_cancel₀ hx0] at h2
  have h3 : W.valuation (y * r x⁻¹ - 1) < 1 := by
    rw [show y * r x⁻¹ - 1 = (y * r x⁻¹ - r 1) + (r 1 - 1) by ring]
    exact W.valuation.map_add_lt h2 hr.sub_one_lt
  rw [show y⁻¹ - r x⁻¹ = -(y⁻¹ * (y * r x⁻¹ - 1)) by field_simp; ring, Valuation.map_neg, map_mul,
    map_inv₀, hy, inv_one, one_mul]
  exact h3

theorem div (hr : IsSortMap V W r) {x x' : A} {y y' : B} (h : ResidueRel V W r x y)
    (h' : ResidueRel V W r x' y') (hx' : V.valuation x' = 1) :
    ResidueRel V W r (x / x') (y / y') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact h.mul hr (h'.inv hr hx')

end ResidueRel

/-! ### Ultrapowers -/

section Germ

variable {V : ValuationSubring A} {W : ValuationSubring B} {r : A → B} {ι : Type*}

/-- A comparison with `1` in an ultrapower. -/
theorem valuation_germ_lt_one_iff (W : ValuationSubring B) {D : Ultrafilter ι} {f : ι → B} :
    (W.germ D).valuation (f : (D : Filter ι).Germ B) < 1 ↔
      ∀ᶠ n in (D : Filter ι), W.valuation (f n) < 1 := by
  have h1 := W.valuation_germ_lt_iff (D := D) (f := f) (g := fun _ => 1)
  rw [show (((fun _ => 1 : ι → B)) : (D : Filter ι).Germ B) = 1 from rfl, map_one] at h1
  simpa only [map_one] using h1

/-- A sort map induces a sort map between the ultrapowers. -/
theorem IsSortMap.germ (hr : IsSortMap V W r) (D : Ultrafilter ι) :
    IsSortMap (V.germ D) (W.germ D) (Germ.map r : (D : Filter ι).Germ A → (D : Filter ι).Germ B)
    where
  map_zero := congrArg _ (funext fun _ => hr.map_zero)
  valuation_le_iff x y := by
    induction x, y using Filter.Germ.inductionOn₂ with | _ f g => ?_
    refine (W.valuation_germ_le_iff).trans (Iff.trans ?_ (V.valuation_germ_le_iff).symm)
    exact eventually_congr (Eventually.of_forall fun n => hr.valuation_le_iff _ _)
  valuation_mul x y := by
    induction x, y using Filter.Germ.inductionOn₂ with | _ f g => ?_
    exact le_antisymm
      ((W.valuation_germ_le_iff).2 (Eventually.of_forall fun n => (hr.valuation_mul _ _).le))
      ((W.valuation_germ_le_iff).2 (Eventually.of_forall fun n => (hr.valuation_mul _ _).ge))
  sub_add_lt x y := by
    induction x, y using Filter.Germ.inductionOn₂ with | _ f g => ?_
    intro hf hg
    refine (valuation_germ_lt_one_iff W).2 ?_
    filter_upwards [hf, hg] with n hf hg using hr.sub_add_lt _ _ hf hg
  sub_mul_lt x y := by
    induction x, y using Filter.Germ.inductionOn₂ with | _ f g => ?_
    intro hf hg
    refine (valuation_germ_lt_one_iff W).2 ?_
    filter_upwards [hf, hg] with n hf hg using hr.sub_mul_lt _ _ hf hg
  sub_one_lt := (valuation_germ_lt_one_iff W).2 (Eventually.of_forall fun _ => hr.sub_one_lt)

theorem Follows.germ {i : C →+* A} {h : C →+* B} (hh : Follows V W r i h) (D : Ultrafilter ι) :
    Follows (V.germ D) (W.germ D) (Germ.map r) (i.mapGerm (D : Filter ι))
      (h.mapGerm (D : Filter ι)) where
  valuation_eq y := by
    induction y using Filter.Germ.inductionOn with | _ f => ?_
    rw [RingHom.mapGerm_coe, RingHom.mapGerm_coe]
    exact le_antisymm
      ((W.valuation_germ_le_iff).2 (Eventually.of_forall fun n => (hh.valuation_eq _).le))
      ((W.valuation_germ_le_iff).2 (Eventually.of_forall fun n => (hh.valuation_eq _).ge))
  sub_lt y := by
    induction y using Filter.Germ.inductionOn with | _ f => ?_
    rw [RingHom.mapGerm_coe, RingHom.mapGerm_coe]
    intro hf
    refine (valuation_germ_lt_one_iff W).2 ?_
    filter_upwards [hf] with n hf using hh.sub_lt _ hf

end Germ

end P0086.Tame
