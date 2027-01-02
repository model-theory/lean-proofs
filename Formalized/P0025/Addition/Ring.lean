module

public import Formalized.P0025.Dichotomy.Models
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.GroupTheory.MonoidLocalization.Order
import TauCeti.RingTheory.GrothendieckRing

/-!
# P0025: the ring of differences of a model of `PA⁻`

Every model `M` of `PA⁻` is the set of the nonnegative elements of a discretely ordered ring
(`P0025.exists_ring`). In this ring we can calculate with signs.

Let `J` be an initial segment of `M` that is closed under addition and multiplication. Then the
elements of the ring whose absolute value is at most an element of `J` form a convex subring
(`P0025.hull`).
-/

@[expose] public section

universe u

namespace P0025

/-- The ordered ring `R` is the ring of differences of the model `M` of `PA⁻`, by means of the map
`f` from `M` to `R`. -/
structure IsRingOf {M : Type u} [PAMinus M] {R : Type u} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (f : M →+* R) : Prop where
  strictMono : StrictMono f
  exists_eq {r : R} : 0 ≤ r → ∃ x, f x = r

/-- Every model of `PA⁻` has a ring of differences. -/
theorem exists_ring (M : Type u) [PAMinus M] : ∃ (R : Type u) (_ : CommRing R) (_ : LinearOrder R)
    (_ : IsStrictOrderedRing R) (f : M →+* R), IsRingOf f := by
  let R := Algebra.GrothendieckAddGroup M
  let _ : LinearOrder R := inferInstanceAs (LinearOrder (AddLocalization (⊤ : AddSubmonoid M)))
  have _ : IsOrderedAddMonoid R :=
    inferInstanceAs (IsOrderedAddMonoid (AddLocalization (⊤ : AddSubmonoid M)))
  let f : M →+* R := Algebra.GrothendieckAddGroup.ofRingHom
  have hof (z : M) : f z = Algebra.GrothendieckAddGroup.of z :=
    Algebra.GrothendieckAddGroup.ofRingHom_apply z
  have hf : StrictMono f := by
    intro x y h
    have h₁ (z : M) : f z = AddLocalization.mk z (0 : (⊤ : AddSubmonoid M)) :=
      (hof z).trans
        (AddLocalization.mk_zero_eq_addMonoidOf_mk (S := (⊤ : AddSubmonoid M)) z).symm
    rw [h₁, h₁]
    exact (AddLocalization.mkOrderEmbedding (0 : (⊤ : AddSubmonoid M))).strictMono h
  have hpos {r : R} (hr : 0 ≤ r) : ∃ x, f x = r := by
    obtain ⟨a, b, rfl⟩ := Algebra.GrothendieckAddGroup.exists_eq_sub_of r
    rw [← hof, ← hof] at hr ⊢
    have h₁ : b ≤ a := hf.le_iff_le.1 (sub_nonneg.1 hr)
    obtain ⟨c, rfl⟩ := exists_add_of_le h₁
    exact ⟨c, eq_sub_of_add_eq' (map_add f b c).symm⟩
  have _ : ZeroLEOneClass R := ⟨by
    have h := hf.monotone (zero_le_one (α := M))
    rwa [map_zero, map_one] at h⟩
  have _ : Nontrivial R := ⟨0, 1, fun h => by
    rw [← map_zero f, ← map_one f] at h
    exact zero_ne_one (hf.injective h)⟩
  have _ : IsStrictOrderedRing R := IsStrictOrderedRing.of_mul_pos fun a b ha hb => by
    obtain ⟨x, rfl⟩ := hpos ha.le
    obtain ⟨y, rfl⟩ := hpos hb.le
    rw [← map_zero f] at ha hb ⊢
    rw [← map_mul]
    exact hf (mul_pos (hf.lt_iff_lt.1 ha) (hf.lt_iff_lt.1 hb))
  exact ⟨R, inferInstance, inferInstance, inferInstance, f, hf, hpos⟩

section

variable {M : Type u} [PAMinus M] {R : Type u} [CommRing R] [LinearOrder R]
  [IsStrictOrderedRing R] {f : M →+* R}

namespace IsRingOf

variable (hf : IsRingOf f)

include hf

theorem map_nonneg (x : M) : 0 ≤ f x := by
  rw [← map_zero f]
  exact hf.strictMono.monotone zero_le

theorem le_iff {x y : M} : f x ≤ f y ↔ x ≤ y := hf.strictMono.le_iff_le

theorem lt_iff {x y : M} : f x < f y ↔ x < y := hf.strictMono.lt_iff_lt

theorem inj {x y : M} : f x = f y ↔ x = y := hf.strictMono.injective.eq_iff

/-- The ring of differences is discretely ordered. -/
theorem one_le_of_pos {r : R} (h : 0 < r) : 1 ≤ r := by
  obtain ⟨x, rfl⟩ := hf.exists_eq h.le
  rw [← map_zero f, hf.lt_iff] at h
  rw [← map_one f, hf.le_iff]
  exact PAMinus.one_le_of_pos' x h

/-- If `M` has division with remainder, then the same is true for its ring of differences. -/
theorem exists_div (hdiv : ∀ y z : M, 0 < z → ∃ q j, y = z * q + j ∧ j < z) (r : R) {z : R}
    (hz : 0 < z) : ∃ q j, r = z * q + j ∧ 0 ≤ j ∧ j < z := by
  obtain ⟨z, rfl⟩ := hf.exists_eq hz.le
  have hz' : 0 < z := by rwa [← map_zero f, hf.lt_iff] at hz
  rcases le_total 0 r with hr | hr
  · obtain ⟨y, rfl⟩ := hf.exists_eq hr
    obtain ⟨q, j, rfl, hj⟩ := hdiv y z hz'
    exact ⟨f q, f j, by rw [map_add, map_mul], hf.map_nonneg j, hf.lt_iff.2 hj⟩
  · obtain ⟨y, hy⟩ := hf.exists_eq (neg_nonneg.2 hr)
    obtain ⟨q, j, rfl, hj⟩ := hdiv y z hz'
    have h : r = -(f z * f q + f j) := by rw [← map_mul, ← map_add, hy, neg_neg]
    rcases (hf.map_nonneg j).eq_or_lt with h₀ | h₀
    · exact ⟨-f q, 0, by rw [h, ← h₀]; ring, le_rfl, hz⟩
    · refine ⟨-f q - 1, f z - f j, by rw [h]; ring, ?_, sub_lt_self _ h₀⟩
      exact sub_nonneg.2 (hf.lt_iff.2 hj).le

end IsRingOf

/-! ### The convex subring that belongs to an initial segment -/

variable {J : Type u} [PAMinus J]

/-- The elements of the ring whose absolute value is at most an element of the initial segment `J`
of `M`. -/
def hull (hf : IsRingOf f) (g : J →+* M) : Subring R where
  carrier := {r | ∃ x, |r| ≤ f (g x)}
  zero_mem' := ⟨0, by simp⟩
  one_mem' := ⟨1, by simp⟩
  neg_mem' := fun ⟨x, hx⟩ => ⟨x, (abs_neg _).trans_le hx⟩
  add_mem' := fun ⟨x, hx⟩ ⟨y, hy⟩ => ⟨x + y, (abs_add_le _ _).trans (by
    rw [map_add, map_add]; exact add_le_add hx hy)⟩
  mul_mem' := fun ⟨x, hx⟩ ⟨y, hy⟩ => ⟨x * y, by
    rw [abs_mul, map_mul, map_mul]
    exact mul_le_mul hx hy (abs_nonneg _) (hf.map_nonneg _)⟩

section hull

variable {hf : IsRingOf f} {g : J →+* M}

theorem mem_hull {r : R} : r ∈ hull hf g ↔ ∃ x, |r| ≤ f (g x) := Iff.rfl

theorem map_mem_hull (x : J) : f (g x) ∈ hull hf g := ⟨x, (abs_of_nonneg (hf.map_nonneg _)).le⟩

/-- The subring is convex. -/
theorem mem_hull_of_abs_le {r s : R} (h : |r| ≤ |s|) (hs : s ∈ hull hf g) :
    r ∈ hull hf g := by
  obtain ⟨x, hx⟩ := hs
  exact ⟨x, h.trans hx⟩

/-- The nonnegative elements of the subring come from the initial segment. -/
theorem exists_of_mem_hull (hg : IsInitial g) {r : R} (hr : r ∈ hull hf g) (h : 0 ≤ r) :
    ∃ x, f (g x) = r := by
  obtain ⟨x, hx⟩ := hr
  rw [abs_of_nonneg h] at hx
  obtain ⟨y, rfl⟩ := hf.exists_eq h
  obtain ⟨z, rfl⟩ := hg.exists_eq (hf.le_iff.1 hx)
  exact ⟨z, rfl⟩

/-- An element whose absolute value does not belong to the subring is larger than all elements of
the subring. -/
theorem lt_of_not_mem_hull {r s : R} (hr : r ∉ hull hf g) (h : 0 ≤ r) (hs : s ∈ hull hf g) :
    s < r := by
  by_contra! hle
  exact hr (mem_hull_of_abs_le (by rwa [abs_of_nonneg h, abs_of_nonneg (h.trans hle)]) hs)

end hull

end

end P0025
