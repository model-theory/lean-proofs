module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Formalized.P0128.GroupsSpace
import Mathlib.Data.Finsupp.Encodable

/-!
# P0128: central products of copies of a group

Let `G` be a group and let `K` be a subgroup of the centre of `G`. The *(restricted) central
product* of copies of `G` that are indexed by a set `I`, amalgamated over `K`, is the following
group (`P0128.CentralPower`). One takes the restricted direct product of the copies, that is, the
group of all families in `I → G` with only finitely many entries different from `1`, and divides by
the subgroup of all families of elements of `K` whose product is `1`. So the copies of `K` in the
different factors are identified. If `I` has one element, then this group is `G`, and if `I` is
empty, then it is trivial.

Let `p` be an odd prime, and let `G` be a finite group whose centre has `p` elements, such that all
commutators and all `p`-th powers are central, and such that `x ^ p ≠ 1` for some `x`. We take
central products that are amalgamated over the centre.

* `P0128.CentralPower.exists_pow_eq_commutator_iff`: the central product of copies of `G` contains
  an element `a` with `x ^ p = [x, a]` for all `x` if and only if the number of copies is finite.
* `P0128.CentralPower.powerNotInner`: so the central product of infinitely many copies has the
  property `P0128.PowerNotInner`.

If there are infinitely many copies, then only finitely many entries of `a` are different from `1`,
and one can take `x` in another factor. If there are finitely many copies, then the central product
is finite, and all groups with the property `P0128.PowerNotInner` are infinite.
-/

@[expose] public section

namespace P0128

open Subgroup
open scoped commutatorElement IsMulCommutative

variable {I G : Type*} [Group G]

/-! ### The definition -/

variable (I G) in
/-- The restricted direct product of copies of `G`: the group of all families with only finitely
many entries different from `1`. -/
def restrictedPower : Subgroup (I → G) where
  carrier := {x | (Function.mulSupport x).Finite}
  one_mem' := by simp [Function.mulSupport_one]
  mul_mem' hx hy := (hx.union hy).subset (Function.mulSupport_mul _ _)
  inv_mem' {x} hx := by
    change (Function.mulSupport x⁻¹).Finite
    rwa [Function.mulSupport_inv]

variable (I) in
/-- The group of all families in the restricted direct product whose entries belong to `K`. -/
def familiesIn (K : Subgroup G) : Subgroup (restrictedPower I G) where
  carrier := {x | ∀ i, x.1 i ∈ K}
  one_mem' _ := K.one_mem
  mul_mem' hx hy i := K.mul_mem (hx i) (hy i)
  inv_mem' hx i := K.inv_mem (hx i)

/-- The product of all entries of a family in a subgroup `K` of the centre. -/
noncomputable def familyProd (K : Subgroup G) (hK : K ≤ center G) :
    familiesIn I K →* center G where
  toFun x := ∏ᶠ i, ⟨x.1.1 i, hK (x.2 i)⟩
  map_one' := finprod_one
  map_mul' x y := by
    have h (x : familiesIn I K) :
        Function.HasFiniteMulSupport fun i => (⟨x.1.1 i, hK (x.2 i)⟩ : center G) :=
      x.1.2.subset fun i hi hxi => hi (Subtype.ext hxi)
    exact finprod_mul_distrib (h x) (h y)

variable (I) in
/-- The group of all families of elements of `K` whose product is `1`. -/
noncomputable def amalgam (K : Subgroup G) (hK : K ≤ center G) : Subgroup (restrictedPower I G) :=
  (familyProd K hK).ker.map (familiesIn I K).subtype

instance (K : Subgroup G) (hK : K ≤ center G) : (amalgam I K hK).Normal := ⟨by
  rintro _ ⟨x, hx, rfl⟩ y
  refine ⟨x, hx, Subtype.ext (funext fun i => ?_)⟩
  exact eq_mul_inv_of_mul_eq (mem_center_iff.1 (hK (x.2 i)) (y.1 i)).symm⟩

variable (I) in
/-- **The central product** of copies of `G` that are indexed by `I`, amalgamated over the subgroup
`K` of the centre. -/
abbrev CentralPower (K : Subgroup G) (hK : K ≤ center G) : Type _ :=
  restrictedPower I G ⧸ amalgam I K hK

namespace CentralPower

/-! ### Families with one entry -/

section Single

variable [DecidableEq I]

/-- The family with the entry `g` at `i` and the entries `1` elsewhere. -/
def single (i : I) : G →* restrictedPower I G :=
  (MonoidHom.mulSingle (fun _ => G) i).codRestrict _ fun _ =>
    (Set.finite_singleton i).subset (Pi.mulSupport_mulSingle_subset)

theorem single_apply (i j : I) (g : G) : (single i g).1 j = if j = i then g else 1 :=
  Pi.mulSingle_apply ..

/-- The product of a family with one entry `g` is `g`. -/
theorem familyProd_single {K : Subgroup G} (hK : K ≤ center G) (i : I) (g : G)
    (h : single i g ∈ familiesIn I K) : (familyProd K hK ⟨single i g, h⟩ : G) = g := by
  have h₁ : familyProd K hK ⟨single i g, h⟩ = ⟨(single i g).1 i, hK (h i)⟩ :=
    finprod_eq_single _ i fun j hj => Subtype.ext ((single_apply i j g).trans (ite_eq_right hj))
  exact (congrArg Subtype.val h₁).trans ((single_apply i i g).trans (ite_eq_left rfl))

/-- If a family with one entry `g` represents `1` in a central product, then `g = 1`. -/
theorem eq_one_of_single_mem {K : Subgroup G} {hK : K ≤ center G} {i : I} {g : G}
    (h : single i g ∈ amalgam I K hK) : g = 1 := by
  obtain ⟨⟨x, hx⟩, hx1, hxg⟩ := h
  obtain rfl : x = single i g := hxg
  exact (familyProd_single hK i g hx).symm.trans (congrArg Subtype.val hx1)

/-- The commutator of a family with a family with one entry is a family with one entry. -/
theorem commutator_single (x : restrictedPower I G) (i : I) (g : G) :
    ⁅x, single i g⁆ = single i ⁅x.1 i, g⁆ := by
  refine Subtype.ext (funext fun j => ?_)
  change ⁅x.1 j, (single i g).1 j⁆ = _
  rw [single_apply, single_apply]
  split_ifs with h
  · rw [h]
  · exact commutatorElement_one_right _

/-- An element of a central product is central if and only if all entries of a family that
represents it are central. -/
theorem mk_mem_center_iff {K : Subgroup G} {hK : K ≤ center G} (x : restrictedPower I G) :
    (x : CentralPower I K hK) ∈ center (CentralPower I K hK) ↔ ∀ i, x.1 i ∈ center G := by
  constructor
  · intro h i
    refine mem_center_iff.2 fun g => ((commutatorElement_eq_one_iff_mul_comm.1 ?_).symm)
    refine eq_one_of_single_mem (I := I) (hK := hK) (i := i) ?_
    rw [← commutator_single, ← QuotientGroup.eq_one_iff]
    exact commutatorElement_eq_one_iff_mul_comm.2 (mem_center_iff.1 h (single i g)).symm
  · refine fun h => mem_center_iff.2 fun y => ?_
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    exact congrArg _ (Subtype.ext (funext fun i => mem_center_iff.1 (h i) (y.1 i)) :
      y * x = x * y)

end Single

/-! ### Finitely many and infinitely many copies -/

/-- A central product of countably many copies of a countable group is countable. -/
instance [Countable I] [Countable G] (K : Subgroup G) (hK : K ≤ center G) :
    Countable (CentralPower I K hK) := by
  have : Countable (Additive G) := ‹Countable G›
  have : Countable (restrictedPower I G) := Function.Injective.countable
    (f := fun x => Finsupp.ofSupportFinite (fun i => Additive.ofMul (x.1 i)) x.2)
    fun x y h => Subtype.ext (funext fun i => DFunLike.congr_fun h i)
  infer_instance

section Powers

variable {p : ℕ} (hc : Nat.card (center G) = p) (hp : ∀ x : G, x ^ p ∈ center G)
  (hcomm : ∀ x y : G, ⁅x, y⁆ ∈ center G)

include hc hp hcomm

/-- Let `G` be a group whose centre has `p` elements, such that all `p`-th powers and all
commutators are central. Then the central product of at least one copy of `G`, amalgamated over the
centre, has the same three properties. So it has the property `P0128.PowerNotInner` if and only if
it does not contain an element `a` with `x ^ p = [x, a]` for all `x`. -/
theorem powerNotInner_iff [Nonempty I] : PowerNotInner p (CentralPower I (center G) le_rfl) ↔
    ¬ ∃ a : CentralPower I (center G) le_rfl, ∀ x, x ^ p = ⁅x, a⁆ := by
  classical
  refine ⟨fun h => h.not_inner, fun h => ⟨?_, fun x => ?_, fun x y => ?_, h⟩⟩
  · -- the centre is the common copy of the centre of `G`
    obtain ⟨i⟩ := ‹Nonempty I›
    have h (z : center G) (j : I) : (single i (z : G)).1 j ∈ center G := by
      rw [single_apply]
      split_ifs
      exacts [z.2, one_mem _]
    let θ (z : center G) : center (CentralPower I (center G) le_rfl) :=
      ⟨(single i (z : G) : restrictedPower I G), (mk_mem_center_iff _).2 (h z)⟩
    rw [← hc]
    refine (Nat.card_eq_of_bijective θ ⟨fun z w hzw => ?_, fun ⟨c, hc⟩ => ?_⟩).symm
    · have h₁ := QuotientGroup.eq.1 (congrArg Subtype.val hzw)
      rw [← map_inv, ← map_mul] at h₁
      exact Subtype.ext (inv_mul_eq_one.1 (eq_one_of_single_mem h₁))
    · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
      have hx := (mk_mem_center_iff x).1 hc
      let z := familyProd (center G) le_rfl ⟨x, hx⟩
      refine ⟨z, Subtype.ext (QuotientGroup.eq.2 ?_)⟩
      refine ⟨(⟨single i (z : G), h z⟩ : familiesIn I (center G))⁻¹ * ⟨x, hx⟩, ?_, rfl⟩
      have h₁ : familyProd (center G) le_rfl ⟨single i (z : G), h z⟩ = z :=
        Subtype.ext (familyProd_single le_rfl i _ _)
      exact MonoidHom.mem_ker.2 (by rw [map_mul, map_inv, h₁, inv_mul_cancel])
  · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    exact (mk_mem_center_iff (x ^ p)).2 fun i => hp (x.1 i)
  · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    exact (mk_mem_center_iff ⁅x, y⁆).2 fun i => hcomm (x.1 i) (y.1 i)

/-- **Finitely many and infinitely many copies are different.** Let `p` be an odd prime, and let `G`
be a finite group whose centre has `p` elements, such that all `p`-th powers and all commutators are
central, and such that `x ^ p ≠ 1` for some `x`. The central product of copies of `G`, amalgamated
over the centre, contains an element `a` with `x ^ p = [x, a]` for all `x` if and only if the number
of copies is finite. -/
theorem exists_pow_eq_commutator_iff [Fact p.Prime] [Finite G] (hp2 : p ≠ 2)
    (hx : ∃ x : G, x ^ p ≠ 1) :
    (∃ a : CentralPower I (center G) le_rfl, ∀ x, x ^ p = ⁅x, a⁆) ↔ Finite I := by
  classical
  constructor
  · rintro ⟨a, ha⟩
    by_contra! hI
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨x, hx⟩ := hx
    -- a factor in which the entry of `a` is `1`
    obtain ⟨i, hi⟩ := a.2.exists_notMem
    have hi' : a.1 i = 1 := not_not.1 hi
    refine hx (eq_one_of_single_mem (I := I) (hK := le_rfl) (i := i) ?_)
    have h₁ : ⁅single i x, a⁆ = 1 := by
      rw [← inv_eq_one, commutatorElement_inv, commutator_single, hi', commutatorElement_one_left,
        map_one]
    rw [← QuotientGroup.eq_one_iff, map_pow]
    exact (ha (single i x)).trans (congrArg _ h₁)
  · intro hI
    by_contra h
    obtain hI' | hI' := isEmpty_or_nonempty I
    · have : Subsingleton (CentralPower I (center G) le_rfl) :=
        (QuotientGroup.mk_surjective (s := amalgam I (center G) le_rfl)).subsingleton
      exact h ⟨1, fun x => Subsingleton.elim _ _⟩
    · exact not_finite_iff_infinite.2 (((powerNotInner_iff hc hp hcomm).2 h).infinite hp2)
        inferInstance

/-- **Central products of infinitely many copies.** Under the same assumptions, the central product
of infinitely many copies of `G`, amalgamated over the centre, has the property
`P0128.PowerNotInner`. -/
theorem powerNotInner [Fact p.Prime] [Finite G] [Infinite I] (hp2 : p ≠ 2)
    (hx : ∃ x : G, x ^ p ≠ 1) : PowerNotInner p (CentralPower I (center G) le_rfl) :=
  (powerNotInner_iff hc hp hcomm).2 fun h =>
    not_finite_iff_infinite.2 ‹_› ((exists_pow_eq_commutator_iff hc hp hcomm hp2 hx).1 h)

end Powers

end CentralPower

end P0128
