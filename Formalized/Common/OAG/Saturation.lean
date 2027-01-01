module

public import Formalized.Common.Monster
public import Formalized.Common.OAG.Convex
public import Formalized.Common.OAG.Definable
import Formalized.Common.Monster.Saturated
import Formalized.Common.OAG.Extension
import Formalized.Common.SameType
import Formalized.Common.SaturatedDefinable
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic

/-!
# Saturated ordered abelian groups

Let `D` be an ordered vector space over `ℚ` and `G` a subgroup that contains a multiple of every
element of `D`. We suppose now that `G` is an `ℵ₁`-monster model in the language of ordered groups
(`OAG.IsMonster`). This means that countable partial types are realized, and that countable families
with the same type are conjugate. We prove the consequences that will be needed.

* `OAG.IsBasic`: a convex subspace is *basic* if its intersection with `G` is type-definable, that
  is, the intersection of countably many definable sets. Examples are the heights, the subspaces
  `core v`, and countable intersections of basic subspaces.
* `OAG.IsTall`: a convex subspace `C` is *tall* if countable subsets of `G ∩ C` have bounds in
  `G ∩ C`. Basic subspaces are tall (`OAG.IsMonster.isTall`).
* `OAG.IsMonster.exists_lift`: if `C` is tall and `U` is a vector space over `ℚ`, then every
  homomorphism from `U` to `(G + C) / G` can be lifted to a linear map from `U` to `C`.
* `OAG.IsMonster.height_lt_iInf`: if a height is strictly contained in countably many basic
  subspaces, then it is strictly contained in their intersection.
* `OAG.IsMonster.mem_modG_iInf`: if a class is in the image of countably many basic subspaces, then
  it is in the image of their intersection.
* `OAG.IsMonster.sub_mem_height`: let `C` be a height and `core v = C`. An automorphism that
  preserves `C` acts trivially on `hull v / C`.
* `OAG.IsMonster.exists_aut`: conjugacy of countable families with the same type.
-/

@[expose] public section

open Cardinal FirstOrder FirstOrder.Language TauCeti

universe u

set_option linter.unusedSectionVars false

namespace OAG

attribute [local instance] addStructure

/-! ### Saturation in terms of type-definable sets -/

/-- **Saturation.** Countably many type-definable sets have a common element if every finite part of
the family has one. -/
theorem exists_forall_mem_of_isTypeDef {N : Type u} [AddCommGroup N] [LinearOrder N]
    (hN : orderedGroup.IsMonster ℵ₁ N) {I : Type*} [Countable I] {P : I → Set N}
    (hP : ∀ i, IsTypeDef (P i)) (h : ∀ t : Finset I, ∃ x, ∀ i ∈ t, x ∈ P i) :
    ∃ x, ∀ i, x ∈ P i := by
  classical
  choose S hS hdef hPS using hP
  have hT : (⋃ i, S i).Countable := Set.countable_iUnion hS
  obtain ⟨x, hx⟩ := hN.isSaturated.exists_forall_mem (aleph0_le_aleph 1) (γ := ↥(⋃ i, S i))
    (lt_of_le_of_lt (mk_le_aleph0_iff.2 hT.to_subtype) (by simp))
    (n := 1) (S := fun s => {v | v 0 ∈ (s : Set N)})
    (fun s => by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 s.2
      exact isDefinableSet_iff_definable₁.1 (hdef i s hi))
    (fun t => by
      choose i hi using fun s : ↥(⋃ i, S i) => Set.mem_iUnion.1 s.2
      obtain ⟨x, hx⟩ := h (t.image i)
      exact ⟨fun _ => x, fun s hs => (hPS _ x).1 (hx _ (Finset.mem_image_of_mem i hs)) s (hi s)⟩)
  exact ⟨x 0, fun i => (hPS i _).2 fun s hs => hx ⟨s, Set.mem_iUnion.2 ⟨i, hs⟩⟩⟩

/-- **Saturation for sequences.** -/
theorem exists_forall_mem_of_isTypeDef_nat {N : Type u} [AddCommGroup N] [LinearOrder N]
    (hN : orderedGroup.IsMonster ℵ₁ N) {P : ℕ → Set N} (hP : ∀ n, IsTypeDef (P n))
    (h : ∀ m, ∃ x, ∀ n ≤ m, x ∈ P n) : ∃ x, ∀ n, x ∈ P n :=
  exists_forall_mem_of_isTypeDef hN hP fun t => by
    obtain ⟨x, hx⟩ := h (t.sup id)
    exact ⟨x, fun n hn => hx n (Finset.le_sup (f := id) hn)⟩

variable {D : Type u} [AddCommGroup D] [LinearOrder D] [IsOrderedAddMonoid D] [Module ℚ D]
  [IsStrictOrderedModule ℚ D]

/-- The ordered group `G` is an `ℵ₁`-monster model of its theory, and `D` is its divisible hull. -/
structure IsMonster (G : AddSubgroup D) : Prop where
  /-- Every element of `D` has a multiple in `G`. -/
  exists_nsmul_mem : ∀ v : D, ∃ n : ℕ, n ≠ 0 ∧ n • v ∈ G
  /-- Countable partial types are realized, and countable families with the same type are
  conjugate. -/
  isMonster : orderedGroup.IsMonster ℵ₁ G

variable (G : AddSubgroup D)

/-- A convex subspace `C` is **basic** if `G ∩ C` is the intersection of countably many definable
sets. -/
structure IsBasic (C : Submodule ℚ D) : Prop where
  isConvex : IsConvex C
  isTypeDef : IsTypeDef {x : G | (x : D) ∈ C}

/-- A convex subspace `C` is **tall** if countable subsets of `G ∩ C` have bounds in `G ∩ C`. -/
structure IsTall (C : Submodule ℚ D) : Prop where
  isConvex : IsConvex C
  exists_bound : ∀ g : ℕ → G, (∀ n, (g n : D) ∈ C) → ∃ u : G, (u : D) ∈ C ∧ ∀ n, |g n| ≤ u

variable {G}

theorem coe_abs (x : G) : ((|x| : G) : D) = |(x : D)| := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (by exact_mod_cast h)]
  · rw [abs_of_nonpos h, abs_of_nonpos (by exact_mod_cast h)]
    rfl

theorem IsConvex.abs_mem_iff {C : Submodule ℚ D} (hC : IsConvex C) {x : D} : |x| ∈ C ↔ x ∈ C :=
  ⟨hC (by simp), hC (by simp)⟩

/-! ### Basic subspaces -/

theorem isBasic_top : IsBasic G (⊤ : Submodule ℚ D) :=
  ⟨.top, by simpa using IsTypeDef.of_definableMap (N := G) (P := fun _ => True) (by fun_prop)⟩

theorem isBasic_bot : IsBasic G (⊥ : Submodule ℚ D) :=
  ⟨.bot, by simpa using IsTypeDef.of_definableMap (N := G) (P := fun x => x = 0) (by fun_prop)⟩

theorem isBasic_iInf {I : Type*} [Countable I] {C : I → Submodule ℚ D}
    (h : ∀ i, IsBasic G (C i)) : IsBasic G (⨅ i, C i) :=
  ⟨.iInf fun i => (h i).isConvex, by
    simpa [Submodule.mem_iInf] using IsTypeDef.iInter fun i => (h i).isTypeDef⟩

theorem IsBasic.inf {C C' : Submodule ℚ D} (h : IsBasic G C) (h' : IsBasic G C') :
    IsBasic G (C ⊓ C') := by
  rw [inf_eq_iInf]
  exact isBasic_iInf fun b => by cases b <;> assumption

namespace IsMonster

variable (hG : IsMonster G)
include hG

/-- Every class is the class of `g / m` for suitable `g ∈ G` and `m ≥ 1`. -/
theorem exists_eq_mk (w : D ⧸ G) :
    ∃ (g : G) (m : ℕ), m ≠ 0 ∧ (((m : ℚ)⁻¹ • (g : D) : D) : D ⧸ G) = w := by
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective w
  obtain ⟨m, hm, hmv⟩ := hG.exists_nsmul_mem v
  have h : (m : ℚ)⁻¹ • m • v = v := by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hm), one_smul]
  exact ⟨⟨m • v, hmv⟩, m, hm, congrArg QuotientAddGroup.mk h⟩

/-- The condition that a class `w` is in the image of the hull of `x` is a definable condition on
the element `x` of `G`. -/
theorem definableMap_mem_modG_hull (w : D ⧸ G) :
    orderedGroup.DefinableMap G fun x : G => w ∈ modG G (hull (x : D)) := by
  obtain ⟨g, m, hm, rfl⟩ := hG.exists_eq_mk w
  have (x : G) : (((m : ℚ)⁻¹ • (g : D) : D) : D ⧸ G) ∈ modG G (hull (x : D)) ↔
      ∃ t : G, |g + m • t| ≤ m • |x| := by
    rw [mk_mem_modG_hull_iff x.2 hm]
    constructor
    · rintro ⟨t, ht, h⟩
      refine ⟨⟨t, ht⟩, ?_⟩
      rw [← Subtype.coe_le_coe, coe_abs]
      simpa [coe_abs] using h
    · rintro ⟨t, h⟩
      refine ⟨t, t.2, ?_⟩
      rw [← Subtype.coe_le_coe, coe_abs] at h
      simpa [coe_abs] using h
  simp only [this]
  fun_prop

/-- Heights are definable. -/
theorem definableMap_mem_height (w : D ⧸ G) :
    orderedGroup.DefinableMap G fun x : G => (x : D) ∈ height G w := by
  by_cases hw : w = 0
  · subst hw
    simp only [height_zero, Submodule.mem_bot, ZeroMemClass.coe_eq_zero]
    fun_prop
  · simp only [mem_height hw]
    exact (hG.definableMap_mem_modG_hull w).not

theorem isBasic_height (w : D ⧸ G) : IsBasic G (height G w) :=
  ⟨isConvex_height w, .of_definableMap (hG.definableMap_mem_height w)⟩

/-- For `v ∈ D` the condition `k |x| < |v|` is a definable condition on the element `x` of `G`. -/
theorem definableMap_nsmul_abs_lt (v : D) (k : ℕ) :
    orderedGroup.DefinableMap G fun x : G => k • |(x : D)| < |v| := by
  obtain ⟨n, hn, hnv⟩ := hG.exists_nsmul_mem v
  have (x : G) : k • |(x : D)| < |v| ↔ (n * k) • |x| < |(⟨n • v, hnv⟩ : G)| := by
    rw [← Subtype.coe_lt_coe, coe_abs]
    simp only [AddSubgroup.coe_nsmul, coe_abs, abs_nsmul, mul_smul]
    exact (nsmul_right_strictMono hn).lt_iff_lt.symm
  simp only [this]
  fun_prop

theorem isBasic_core (v : D) : IsBasic G (core v) := by
  by_cases hv : v = 0
  · have : core v = ⊥ := by simp [core, largest, hv]
    rw [this]
    exact isBasic_bot
  refine ⟨isConvex_core hv, ?_⟩
  simp only [mem_core hv]
  exact IsTypeDef.iInter fun k => .of_definableMap (hG.definableMap_nsmul_abs_lt v k)

/-- Basic subspaces are tall. -/
theorem isTall {C : Submodule ℚ D} (hC : IsBasic G C) : IsTall G C := by
  refine ⟨hC.isConvex, fun g hg => ?_⟩
  obtain ⟨u, hu⟩ := exists_forall_mem_of_isTypeDef_nat hG.isMonster
    (P := fun n => {x : G | (x : D) ∈ C ∧ |g n| ≤ x}) (fun n => by
      have := IsTypeDef.iInter (I := Bool) (s := fun b => bif b then {x : G | (x : D) ∈ C} else
        {x : G | |g n| ≤ x}) fun b => by
          cases b
          · exact .of_definableMap (P := fun x => |g n| ≤ x) (by fun_prop)
          · exact hC.isTypeDef
      simpa [Bool.forall_bool, and_comm] using this) fun m => by
      -- the largest of `|g 0|, …, |g m|`
      obtain ⟨k, -, hk⟩ := (Finset.range (m + 1)).exists_max_image (fun n => |g n|) ⟨0, by simp⟩
      refine ⟨|g k|, fun n hn => ⟨?_, hk n (by simpa using Nat.lt_succ_of_le hn)⟩⟩
      rw [coe_abs, hC.isConvex.abs_mem_iff]
      exact hg k
  exact ⟨u, (hu 0).1, fun n => (hu n).2⟩

/-- **Room above a height.** If a height is strictly contained in countably many basic subspaces,
then it is strictly contained in their intersection. -/
theorem height_lt_iInf {z : D ⧸ G} {I : Type*} [Countable I] {C : I → Submodule ℚ D}
    (hC : ∀ i, IsBasic G (C i)) (hlt : ∀ i, height G z < C i) (htop : height G z < ⊤) :
    height G z < ⨅ i, C i := by
  obtain ⟨x, hx⟩ := exists_forall_mem_of_isTypeDef hG.isMonster
    (P := fun o : Option I => {x : G | o.elim ((x : D) ∉ height G z) fun i => (x : D) ∈ C i})
    (fun o => by
      cases o with
      | none => exact .of_definableMap (hG.definableMap_mem_height z).not
      | some i => exact (hC i).isTypeDef) fun t => by
      classical
      have key : ∃ C' : Submodule ℚ D, height G z < C' ∧ ∀ i, some i ∈ t → C' ≤ C i := by
        rcases (t.preimage some (Option.some_injective I).injOn).eq_empty_or_nonempty with h | h
        · refine ⟨⊤, htop, fun i hi => ?_⟩
          have : i ∈ t.preimage some (Option.some_injective I).injOn := by simpa using hi
          simp [h] at this
        · obtain ⟨i, -, hi⟩ := IsConvex.exists_le_of_finset (fun i => (hC i).isConvex) h
          exact ⟨C i, hlt i, fun j hj => hi j (by simpa using hj)⟩
      obtain ⟨C', hC', hle⟩ := key
      obtain ⟨g, hg, hgC, hgz⟩ := exists_mem_of_lt hG.exists_nsmul_mem hC'
      refine ⟨⟨g, hg⟩, fun o ho => ?_⟩
      cases o with
      | none => exact hgz
      | some i => exact hle i ho hgC
  refine (isConvex_height z).lt_of_not_le (.iInf fun i => (hC i).isConvex) fun hle => ?_
  exact hx none (hle (Submodule.mem_iInf _ |>.2 fun i => hx (some i)))

/-- If a class is in the image of countably many basic subspaces, then it is in the image of their
intersection. -/
theorem mem_modG_iInf {I : Type*} [Countable I] {C : I → Submodule ℚ D}
    (hC : ∀ i, IsBasic G (C i)) {w : D ⧸ G} (hw : ∀ i, w ∈ modG G (C i)) :
    w ∈ modG G (⨅ i, C i) := by
  obtain ⟨g, m, hm, rfl⟩ := hG.exists_eq_mk w
  have hm' : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have key (x : G) (i : I) : ((g - m • x : G) : D) ∈ C i ↔ (m : ℚ)⁻¹ • (g : D) - x ∈ C i := by
    have : ((g - m • x : G) : D) = (m : ℚ) • ((m : ℚ)⁻¹ • (g : D) - x) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hm', one_smul]
      simp [Nat.cast_smul_eq_nsmul]
    rw [this, (C i).smul_mem_iff hm']
  obtain ⟨x, hx⟩ := exists_forall_mem_of_isTypeDef hG.isMonster
    (P := fun i => {x : G | ((g - m • x : G) : D) ∈ C i})
    (fun i => (hC i).isTypeDef.preimage (f := fun x => g - m • x) (by fun_prop)) fun t => by
      rcases t.eq_empty_or_nonempty with rfl | ht
      · exact ⟨0, by simp⟩
      · obtain ⟨i, -, hi⟩ := IsConvex.exists_le_of_finset (fun i => (hC i).isConvex) ht
        obtain ⟨c, hc, hcw⟩ := hw i
        have hcw' : (c : D ⧸ G) = (((m : ℚ)⁻¹ • (g : D) : D) : D ⧸ G) := hcw
        rw [QuotientAddGroup.eq] at hcw'
        refine ⟨⟨_, hcw'⟩, fun j hj => (key _ j).2 (hi j hj ?_)⟩
        have : (m : ℚ)⁻¹ • (g : D) - (-c + (m : ℚ)⁻¹ • (g : D)) = c := by abel
        rwa [this]
  refine ⟨(m : ℚ)⁻¹ • (g : D) - x, (Submodule.mem_iInf _).2 fun i => (key x i).1 (hx i), ?_⟩
  change (((m : ℚ)⁻¹ • (g : D) - x : D) : D ⧸ G) = _
  rw [QuotientAddGroup.mk_sub, (QuotientAddGroup.eq_zero_iff _).2 x.2, sub_zero]

/-! ### Lifting of homomorphisms -/

/-- The one-dimensional case of `exists_lift`. -/
private theorem exists_lift_rat {C : Submodule ℚ D} (hC : IsTall G C) (χ : ℚ →+ D ⧸ G)
    (hχ : ∀ q, χ q ∈ modG G C) : ∃ c ∈ C, ∀ q : ℚ, ((q • c : D) : D ⧸ G) = χ q := by
  have hfac (n : ℕ) : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  -- `c n` is a representative of `χ (1 / n!)`
  choose c hcC hc using fun n : ℕ => hχ ((n.factorial : ℚ)⁻¹)
  replace hc (n : ℕ) : ((c n : D) : D ⧸ G) = χ (n.factorial : ℚ)⁻¹ := hc n
  -- the elements `g n = n! c n - c 0` of `G`, and their differences
  have hg (n : ℕ) : n.factorial • c n - c 0 ∈ G := by
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_nsmul, hc,
      hc, ← map_nsmul, nsmul_eq_mul, mul_inv_cancel₀ (hfac n)]
    simp
  have hstep (n : ℕ) : (n + 1) • c (n + 1) - c n ∈ G := by
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_nsmul, hc,
      hc, ← map_nsmul, nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul, mul_inv,
      mul_inv_cancel_left₀ (by exact_mod_cast n.succ_ne_zero), sub_self]
  have hdiv (n k : ℕ) : ∃ t : G, (⟨_, hg (n + k)⟩ - ⟨_, hg n⟩ : G) = n.factorial • t := by
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      obtain ⟨t, ht⟩ := ih
      obtain ⟨d, hd⟩ := Nat.factorial_dvd_factorial (Nat.le_add_right n k)
      refine ⟨t + d • ⟨_, hstep (n + k)⟩, Subtype.ext ?_⟩
      have ht' : (n + k).factorial • c (n + k) - c 0 - (n.factorial • c n - c 0) =
          n.factorial • (t : D) := congrArg Subtype.val ht
      have h₁ : (n + (k + 1)).factorial • c (n + (k + 1)) - (n + k).factorial • c (n + k) =
          n.factorial • d • ((n + k + 1) • c (n + k + 1) - c (n + k)) := by
        rw [← mul_smul, ← hd, smul_sub, ← mul_smul, mul_comm _ (n + k + 1), ← Nat.factorial_succ]
        rfl
      calc (n + (k + 1)).factorial • c (n + (k + 1)) - c 0 - (n.factorial • c n - c 0)
          = ((n + k).factorial • c (n + k) - c 0 - (n.factorial • c n - c 0)) +
            ((n + (k + 1)).factorial • c (n + (k + 1)) - (n + k).factorial • c (n + k)) := by abel
        _ = _ := by rw [ht', h₁, ← smul_add]; rfl
  -- a limit `p` of the sequence `g`
  obtain ⟨u, huC, hu⟩ := hC.exists_bound (fun n => ⟨_, hg n⟩)
    fun n => sub_mem (nsmul_mem (hcC n) _) (hcC 0)
  obtain ⟨p, hp⟩ := exists_forall_mem_of_isTypeDef_nat hG.isMonster
    (P := fun n => {x : G | |x| ≤ u ∧ ∃ t : G, x - ⟨_, hg n⟩ = n.factorial • t})
    (fun n => .of_definableMap (P := fun x : G => _ ∧ _) (by fun_prop)) fun m =>
      ⟨⟨_, hg m⟩, fun n hn => ⟨hu m, by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
        exact hdiv n k⟩⟩
  have hpC : (p : D) ∈ C := by
    refine hC.isConvex ?_ huC
    rw [← coe_abs]
    exact (Subtype.coe_le_coe.2 (hp 0).1).trans (le_abs_self _)
  refine ⟨c 0 + p, add_mem (hcC 0) hpC, fun q => ?_⟩
  -- the elements `1 / n!`
  have key (n : ℕ) : ((((n.factorial : ℚ)⁻¹ • (c 0 + p) : D)) : D ⧸ G) = χ (n.factorial : ℚ)⁻¹ := by
    obtain ⟨t, ht⟩ := (hp n).2
    have ht' : (p : D) - (n.factorial • c n - c 0) = n.factorial • (t : D) :=
      congrArg Subtype.val ht
    have : c 0 + (p : D) = (n.factorial : ℚ) • (c n + t) := by
      rw [Nat.cast_smul_eq_nsmul, smul_add, ← ht']
      abel
    rw [this, smul_smul, inv_mul_cancel₀ (hfac n), one_smul, QuotientAddGroup.mk_add, hc,
      (QuotientAddGroup.eq_zero_iff _).2 t.2, add_zero]
  -- every rational number is an integral multiple of some `1 / n!`
  have hq : q = (q.num * (q.den - 1).factorial : ℤ) • (q.den.factorial : ℚ)⁻¹ := by
    have h₁ : (q.den.factorial : ℚ) = q.den * (q.den - 1).factorial := by
      exact_mod_cast (Nat.mul_factorial_pred q.den_ne_zero).symm
    rw [zsmul_eq_mul, h₁]
    push_cast
    rw [mul_inv, mul_mul_mul_comm, mul_inv_cancel₀ (hfac _), mul_one, ← div_eq_mul_inv,
      Rat.num_div_den]
  rw [hq, map_zsmul, ← key, smul_assoc]
  exact QuotientAddGroup.mk_zsmul _ _ _

/-- **Lifting.** Let `C` be tall. Every homomorphism `χ` from a vector space `U` over `ℚ` to
`(G + C) / G` can be lifted to a linear map from `U` to `C`. -/
theorem exists_lift {C : Submodule ℚ D} (hC : IsTall G C) {U : Type*} [AddCommGroup U] [Module ℚ U]
    (χ : U →+ D ⧸ G) (hχ : ∀ u, χ u ∈ modG G C) :
    ∃ δ : U →ₗ[ℚ] D, ∀ u, δ u ∈ C ∧ ((δ u : D) : D ⧸ G) = χ u := by
  let b := Module.Basis.ofVectorSpace ℚ U
  choose c hcC hc using fun i =>
    hG.exists_lift_rat hC (χ.comp ((smulAddHom ℚ U).flip (b i))) fun q => hχ _
  refine ⟨b.constr ℚ c, fun u => ?_⟩
  suffices h : ∀ s, b.constr ℚ c (b.repr.symm s) ∈ C ∧
      ((b.constr ℚ c (b.repr.symm s) : D) : D ⧸ G) = χ (b.repr.symm s) by
    simpa using h (b.repr u)
  intro s
  induction s using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simp only [map_add]
    exact ⟨add_mem hf.1 hg.1, by rw [QuotientAddGroup.mk_add, hf.2, hg.2]⟩
  | single i q =>
    have h₁ : b.repr.symm (Finsupp.single i q) = q • b i := by simp
    rw [h₁, map_smul, Module.Basis.constr_basis]
    exact ⟨C.smul_mem q (hcC i), hc i q⟩

/-! ### The discrete case -/

/-- Let `C` be a height, and let `v` be an element with `core v = C`. An automorphism that preserves
`C` acts trivially on `hull v / C`. In this case the ordered group `G / (G ∩ C)` has a smallest
convex subgroup, which is discrete. -/
theorem sub_mem_height {z : D ⧸ G} {v : D} (hv : v ≠ 0) (hcore : core v = height G z)
    {α : autGroup G} (hα : α ∈ autGroup.stabilizer G (height G z)) {u : D} (hu : u ∈ hull v) :
    α u - u ∈ height G z := by
  set C := height G z with hCdef
  -- by saturation the elements of `G` outside of `C` are not much smaller than `v`
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, ∀ x : G, (x : D) ∉ C → |v| ≤ k₀ • |(x : D)| := by
    by_contra! hcon
    obtain ⟨x, hx⟩ := exists_forall_mem_of_isTypeDef_nat hG.isMonster
      (P := fun k => {x : G | (x : D) ∉ C ∧ k • |(x : D)| < |v|})
      (fun k => .of_definableMap (P := fun x : G => _ ∧ _)
        ((hG.definableMap_mem_height z).not.and (hG.definableMap_nsmul_abs_lt v k)))
      fun m => by
        obtain ⟨x, hx, hlt⟩ := hcon m
        exact ⟨x, fun k hk => ⟨hx, (nsmul_le_nsmul_left (abs_nonneg _) hk).trans_lt hlt⟩⟩
    exact (hx 0).1 (hcore ▸ (mem_core hv).2 fun k => (hx k).2)
  -- the main step
  have key (β : autGroup G) (hβ : β ∈ autGroup.stabilizer G C) (u : D) (huG : u ∈ G) (h0 : 0 < u)
      (huv : u ∈ hull v) (hlt : 0 < u - β u) : u - β u ∈ C := by
    by_contra hC
    have hstep (m : ℕ) : m • |v| ≤ k₀ • (u - (β ^ m) u) := by
      induction m with
      | zero => simp
      | succ m ih =>
        have hpos : 0 < (β ^ m) (u - β u) := by
          simpa using (autGroup.strictMono (β ^ m)).lt_iff_lt.2 hlt
        have h₁ := hk₀ ⟨(β ^ m) (u - β u),
          (autGroup.mem_iff _).2 (sub_mem huG ((autGroup.mem_iff β).2 huG))⟩
          fun h => hC ((pow_mem hβ m _).1 h)
        rw [abs_of_pos hpos] at h₁
        have h₂ : u - (β ^ (m + 1)) u = (u - (β ^ m) u) + (β ^ m) (u - β u) := by
          rw [pow_succ, autGroup.mul_apply, map_sub]
          abel
        rw [h₂, smul_add, succ_nsmul]
        exact add_le_add ih h₁
    obtain ⟨j, hj⟩ := huv
    have h₁ := hstep (k₀ * j + 1)
    have h₂ : 0 < (β ^ (k₀ * j + 1)) u := by
      simpa using (autGroup.strictMono (β ^ (k₀ * j + 1))).lt_iff_lt.2 h0
    have h₃ : k₀ • (u - (β ^ (k₀ * j + 1)) u) ≤ (k₀ * j) • |v| := by
      rw [mul_smul]
      refine nsmul_le_nsmul_right (le_trans ?_ hj) k₀
      exact (sub_le_self _ h₂.le).trans (le_abs_self u)
    exact absurd (h₁.trans h₃) (not_le.2
      (nsmul_lt_nsmul_left (abs_pos.2 hv) (Nat.lt_succ_self _)))
  -- reduction to `u ∈ G`, `u > 0`
  have hG' (u : D) (huG : u ∈ G) (h0 : 0 < u) (huv : u ∈ hull v) : α u - u ∈ C := by
    rcases lt_trichotomy (α u) u with h | h | h
    · rw [← neg_mem_iff, neg_sub]
      exact key α hα u huG h0 huv (sub_pos.2 h)
    · rw [h, sub_self]
      exact zero_mem _
    · have h' : α⁻¹ u < u := by
        rw [← (autGroup.strictMono α).lt_iff_lt, autGroup.apply_inv_apply]
        exact h
      have := key α⁻¹ (inv_mem hα) u huG h0 huv (sub_pos.2 h')
      rw [← hα, map_sub, autGroup.apply_inv_apply] at this
      exact this
  obtain ⟨n, hn, hnu⟩ := hG.exists_nsmul_mem u
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hn
  suffices h : α (n • u) - n • u ∈ C by
    rwa [map_nsmul, ← smul_sub, ← Nat.cast_smul_eq_nsmul ℚ, C.smul_mem_iff hn'] at h
  have hnu' : n • u ∈ hull v := nsmul_mem hu n
  rcases lt_trichotomy 0 (n • u) with h | h | h
  · exact hG' _ hnu h hnu'
  · simp [← h]
  · have := hG' (-(n • u)) (neg_mem hnu) (neg_pos.2 h) (neg_mem hnu')
    rw [map_neg, ← neg_mem_iff] at this
    simpa [sub_eq_add_neg, add_comm] using this

/-! ### Automorphisms -/

/-- An automorphism of the ordered group `G` extends to `D`. -/
theorem exists_autGroup (σ : G ≃+ G) (hσ : StrictMono σ) :
    ∃ α : autGroup G, ∀ g : G, α (g : D) = σ g := by
  have hdiv : IsDivisible (⊤ : AddSubgroup D) := fun n hn q _ =>
    ⟨(n : ℚ)⁻¹ • q, trivial, by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn),
        one_smul]⟩
  have hext (τ : G ≃+ G) : ∃ F : D →+ D, ∀ g : G, F (g : D) = τ g := by
    obtain ⟨F, -, hF⟩ := exists_extension hdiv G.subtype (G.subtype.comp τ.toAddMonoidHom)
      (fun _ => trivial) fun a ha => by
        have : a = 0 := Subtype.ext ha
        simp [this]
    exact ⟨F, hF⟩
  have hinj {n : ℕ} (hn : n ≠ 0) {x y : D} (h : n • x = n • y) : x = y := nsmul_right_injective hn h
  have hcomp (τ τ' : G ≃+ G) (hτ : ∀ g, τ (τ' g) = g) (F F' : D →+ D)
      (hF : ∀ g : G, F (g : D) = τ g) (hF' : ∀ g : G, F' (g : D) = τ' g) (v : D) :
      F (F' v) = v := by
    obtain ⟨n, hn, hnv⟩ := hG.exists_nsmul_mem v
    refine hinj hn ?_
    rw [← map_nsmul, ← map_nsmul, hF' ⟨_, hnv⟩, hF, hτ]
  obtain ⟨F, hF⟩ := hext σ
  obtain ⟨F', hF'⟩ := hext σ.symm
  have h₁ := hcomp σ σ.symm σ.apply_symm_apply F F' hF hF'
  have h₂ := hcomp σ.symm σ σ.symm_apply_apply F' F hF' hF
  refine ⟨⟨LinearEquiv.ofLinearMap F.toRatLinearMap F'.toRatLinearMap (LinearMap.ext h₁)
    (LinearMap.ext h₂), fun u v huv => ?_, fun v => ⟨fun hv => ?_, fun hv => ?_⟩⟩, hF⟩
  · change F u < F v
    obtain ⟨n, hn, hnv⟩ := hG.exists_nsmul_mem (v - u)
    have h0 : 0 < (⟨n • (v - u), hnv⟩ : G) := nsmul_pos (sub_pos.2 huv) hn
    have h₃ : 0 < F (n • (v - u)) := by
      rw [hF ⟨_, hnv⟩]
      have := hσ h0
      rw [map_zero] at this
      exact this
    rw [map_nsmul, map_sub] at h₃
    exact sub_pos.1 ((nsmul_pos_iff hn).1 h₃)
  · have hv' : F v ∈ G := hv
    rw [← h₂ v, hF' ⟨_, hv'⟩]
    exact (σ.symm _).2
  · change F v ∈ G
    rw [hF ⟨_, hv⟩]
    exact (σ _).2

/-- **Homogeneity.** Two countable families of elements of `G` with the same type are conjugate
under an automorphism. -/
theorem exists_aut {ι : Type*} [Countable ι] {a b : ι → G}
    (hab : ∀ φ : orderedGroup.Formula ι, φ.Realize a ↔ φ.Realize b) :
    ∃ α : autGroup G, ∀ i, α (a i : D) = b i := by
  obtain ⟨ι', e, hι'⟩ := exists_equiv_of_lift_mk_lt (κ := ℵ₁)
    (lift_mk_lt_of_countable (ι := ι) aleph0_lt_aleph_one)
  obtain ⟨σ, hσ⟩ := hG.isMonster.exists_equiv (a ∘ e.symm) (b ∘ e.symm) hι'
    (SameType.comp (L := orderedGroup) (a := a) (b := b) hab e.symm)
  have hadd (x y : G) : σ (x + y) = σ x + σ y := by
    have := σ.map_fun (Sum.inl Group.mulFunc : orderedGroup.Functions 2) ![x, y]
    rwa [funMap_add, funMap_add] at this
  have hle (x y : G) : σ x ≤ σ y ↔ x ≤ y := by
    have := σ.map_rel (leSymb : orderedGroup.Relations 2) ![x, y]
    rw [relMap_leSymb, relMap_leSymb] at this
    exact this
  obtain ⟨α, hα⟩ := hG.exists_autGroup ⟨σ.toEquiv, hadd⟩
    fun x y hxy => lt_of_le_not_ge ((hle x y).2 hxy.le) fun h => hxy.not_ge ((hle y x).1 h)
  refine ⟨α, fun i => (hα (a i)).trans ?_⟩
  have := hσ (e i)
  simp only [Function.comp_apply, Equiv.symm_apply_apply] at this
  exact congrArg Subtype.val this

end IsMonster

end OAG
