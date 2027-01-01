module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Module.Submodule.Equiv
public import Mathlib.Algebra.Order.Module.Basic
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic

/-!
# Convex subspaces of an ordered vector space and a subgroup

Let `D` be an ordered vector space over `ℚ` and `G` a subgroup of `D` that contains a multiple of
every element of `D`. This is the situation of an ordered abelian group `G` and its divisible hull
`D`. The convex subspaces of `D` correspond to the convex subgroups of `G`. We introduce

* `OAG.IsConvex`: convex subspaces; they form a chain;
* `OAG.hull v`, `OAG.core v`: the smallest convex subspace that contains `v`, and the largest one
  that does not;
* `OAG.modG G C`: the image `(G + C) / G` of a subspace `C` in the torsion group `D ⧸ G`;
* `OAG.height G w`: the largest convex subspace `C` such that `w` is not in `(G + C) / G`;
* `OAG.autGroup G`: the automorphisms of the ordered vector space `D` that preserve `G`. They are
  the automorphisms of the ordered group `G`.

The largest convex subspace that does not have a certain property is treated in general, in
`OAG.IsLocal`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace OAG

variable {D : Type*} [AddCommGroup D] [LinearOrder D] [IsOrderedAddMonoid D] [Module ℚ D]
  [IsStrictOrderedModule ℚ D]

/-! ### Convex subspaces -/

/-- A subspace `C` of `D` is **convex** if `|u| ≤ |v|` and `v ∈ C` imply `u ∈ C`. -/
def IsConvex (C : Submodule ℚ D) : Prop := ∀ ⦃u v : D⦄, |u| ≤ |v| → v ∈ C → u ∈ C

namespace IsConvex

variable {C C' : Submodule ℚ D}

theorem bot : IsConvex (⊥ : Submodule ℚ D) := by
  intro u v huv hv
  rw [Submodule.mem_bot] at hv ⊢
  simpa [hv] using huv

theorem top : IsConvex (⊤ : Submodule ℚ D) := fun _ _ _ _ => trivial

theorem iInf {ι : Sort*} {C : ι → Submodule ℚ D} (h : ∀ i, IsConvex (C i)) :
    IsConvex (⨅ i, C i) := by
  intro u v huv hv
  rw [Submodule.mem_iInf] at hv ⊢
  exact fun i => h i huv (hv i)

theorem inf (h : IsConvex C) (h' : IsConvex C') : IsConvex (C ⊓ C') :=
  fun _ _ huv hv => ⟨h huv hv.1, h' huv hv.2⟩

theorem abs_lt (h : IsConvex C) {u v : D} (hv : v ∉ C) (hu : u ∈ C) : |u| < |v| :=
  lt_of_not_ge fun hvu => hv (h hvu hu)

/-- The convex subspaces form a chain. -/
theorem total (h : IsConvex C) (h' : IsConvex C') : C ≤ C' ∨ C' ≤ C := by
  by_contra! hcon
  obtain ⟨h₁, h₂⟩ := hcon
  obtain ⟨v, hv, hv'⟩ := not_le_iff_exists_mem_notMem.1 h₁
  obtain ⟨u, hu, hu'⟩ := not_le_iff_exists_mem_notMem.1 h₂
  exact hv' (h' (h.abs_lt hu' hv).le hu)

theorem lt_of_not_le (h : IsConvex C) (h' : IsConvex C') (hn : ¬ C' ≤ C) : C < C' :=
  lt_of_le_not_ge ((h.total h').resolve_right hn) hn

theorem not_le_iff_lt (h : IsConvex C) (h' : IsConvex C') : ¬ C' ≤ C ↔ C < C' :=
  ⟨h.lt_of_not_le h', fun hlt => hlt.not_ge⟩

/-- Finitely many convex subspaces have a smallest member. -/
theorem exists_le_of_finset {ι : Type*} {C : ι → Submodule ℚ D} (h : ∀ i, IsConvex (C i))
    {t : Finset ι} (ht : t.Nonempty) : ∃ i ∈ t, ∀ j ∈ t, C i ≤ C j := by
  classical
  induction ht using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨a, by simp, by simp⟩
  | cons a s _ _ ih =>
    obtain ⟨i, hi, hle⟩ := ih
    rcases (h a).total (h i) with h' | h'
    · exact ⟨a, by simp, fun j hj => (Finset.mem_cons.1 hj).elim (fun hj => hj ▸ le_rfl)
        fun hj => h'.trans (hle j hj)⟩
    · exact ⟨i, by simp [hi], fun j hj => (Finset.mem_cons.1 hj).elim (fun hj => hj ▸ h')
        fun hj => hle j hj⟩

/-- An element of a convex subspace does not change the sign of an element outside. -/
theorem add_pos (h : IsConvex C) {v c : D} (hv : 0 < v) (hvC : v ∉ C) (hc : c ∈ C) :
    0 < v + c := by
  have h₁ := h.abs_lt hvC hc
  rw [abs_of_pos hv] at h₁
  exact neg_lt_iff_pos_add'.1 (neg_lt_of_abs_lt h₁)

end IsConvex

/-- The smallest convex subspace that contains `v`. -/
def hull (v : D) : Submodule ℚ D where
  carrier := {u | ∃ k : ℕ, |u| ≤ k • |v|}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro u u' ⟨k, hk⟩ ⟨k', hk'⟩
    exact ⟨k + k', (abs_add_le u u').trans (by rw [add_smul]; exact add_le_add hk hk')⟩
  smul_mem' := by
    rintro q u ⟨k, hk⟩
    obtain ⟨n, hn⟩ := exists_nat_ge |q|
    refine ⟨n * k, ?_⟩
    rw [abs_smul, mul_smul]
    calc |q| • |u| ≤ (n : ℚ) • |u| := smul_le_smul_of_nonneg_right hn (abs_nonneg u)
      _ = n • |u| := Nat.cast_smul_eq_nsmul ℚ n _
      _ ≤ n • k • |v| := nsmul_le_nsmul_right hk n

theorem mem_hull {u v : D} : u ∈ hull v ↔ ∃ k : ℕ, |u| ≤ k • |v| := Iff.rfl

theorem self_mem_hull (v : D) : v ∈ hull v := ⟨1, by simp⟩

theorem isConvex_hull (v : D) : IsConvex (hull v) := by
  rintro u u' huu' ⟨k, hk⟩
  exact ⟨k, huu'.trans hk⟩

theorem IsConvex.hull_le_iff {C : Submodule ℚ D} (h : IsConvex C) {v : D} :
    hull v ≤ C ↔ v ∈ C := by
  refine ⟨fun hle => hle (self_mem_hull v), fun hv u ⟨k, hk⟩ => ?_⟩
  refine h (v := k • v) ?_ (nsmul_mem hv k)
  rwa [abs_nsmul]

/-- The integer part of `u / c`. -/
theorem exists_zsmul_le_lt {c u : D} (hc : 0 < c) {k : ℕ} (hk : |u| ≤ k • c) :
    ∃ j : ℤ, j • c ≤ u ∧ u < (j + 1) • c := by
  have hbdd : ∃ b : ℤ, ∀ z : ℤ, z • c ≤ u → z ≤ b := by
    refine ⟨k, fun z hz => ?_⟩
    have h₁ : z • c ≤ (k : ℤ) • c := by
      rw [natCast_zsmul]
      exact hz.trans ((le_abs_self u).trans hk)
    exact (zsmul_le_zsmul_iff_left hc).1 h₁
  have hex : ∃ z : ℤ, z • c ≤ u := by
    refine ⟨-k, ?_⟩
    rw [neg_smul, natCast_zsmul]
    exact neg_le_of_neg_le ((neg_le_abs u).trans hk)
  obtain ⟨j, hj, hjmax⟩ := Int.exists_greatest_of_bdd hbdd hex
  exact ⟨j, hj, lt_of_not_ge fun hle => absurd (hjmax _ hle) (by omega)⟩

@[simp]
theorem hull_zero : hull (0 : D) = ⊥ :=
  le_bot_iff.1 (IsConvex.bot.hull_le_iff.2 (zero_mem _))

/-! ### Largest convex subspaces -/

/-- The property `P` of subspaces is **local**: it is inherited by larger convex subspaces, it does
not hold for `⊥`, and if it holds for a convex subspace `C`, then it holds for the hull of some
element of `C`. -/
structure IsLocal (P : Submodule ℚ D → Prop) : Prop where
  mono : ∀ ⦃C C' : Submodule ℚ D⦄, C ≤ C' → P C → P C'
  bot : ¬ P ⊥
  exists_mem : ∀ ⦃C : Submodule ℚ D⦄, IsConvex C → P C → ∃ c ∈ C, P (hull c)

/-- The union of all convex subspaces that do not have the property `P`. If `P` is local, it is the
largest one of them. -/
noncomputable def largest (P : Submodule ℚ D → Prop) : Submodule ℚ D :=
  sSup {C | IsConvex C ∧ ¬ P C}

namespace IsLocal

variable {P : Submodule ℚ D → Prop}

/-- An element `c` belongs to the largest convex subspace without the property `P`, if and only if
the hull of `c` does not have it. -/
theorem mem_largest_iff (h : IsLocal P) {c : D} : c ∈ largest P ↔ ¬ P (hull c) := by
  have hne : {C : Submodule ℚ D | IsConvex C ∧ ¬ P C}.Nonempty := ⟨⊥, IsConvex.bot, h.bot⟩
  rw [largest, Submodule.mem_sSup_of_directed hne]
  · constructor
    · rintro ⟨C, ⟨hC, hPC⟩, hc⟩ hP
      exact hPC (h.mono (hC.hull_le_iff.2 hc) hP)
    · exact fun hP => ⟨hull c, ⟨isConvex_hull c, hP⟩, self_mem_hull c⟩
  · rintro C ⟨hC, hPC⟩ C' ⟨hC', hPC'⟩
    rcases hC.total hC' with hle | hle
    · exact ⟨C', ⟨hC', hPC'⟩, hle, le_rfl⟩
    · exact ⟨C, ⟨hC, hPC⟩, le_rfl, hle⟩

theorem isConvex_largest (h : IsLocal P) : IsConvex (largest P) := by
  intro u v huv hv
  rw [h.mem_largest_iff] at hv ⊢
  exact fun hP => hv (h.mono ((isConvex_hull v).hull_le_iff.2 ⟨1, by simpa using huv⟩) hP)

/-- A convex subspace has the property `P` if and only if it is strictly larger than `largest P`. -/
theorem iff_largest_lt (h : IsLocal P) {C : Submodule ℚ D} (hC : IsConvex C) :
    P C ↔ largest P < C := by
  rw [← h.isConvex_largest.not_le_iff_lt hC]
  constructor
  · intro hP hle
    obtain ⟨c, hc, hPc⟩ := h.exists_mem hC hP
    exact h.mem_largest_iff.1 (hle hc) hPc
  · intro hle
    obtain ⟨c, hc, hc'⟩ := not_le_iff_exists_mem_notMem.1 hle
    rw [h.mem_largest_iff, not_not] at hc'
    exact h.mono (hC.hull_le_iff.2 hc) hc'

theorem not_largest (h : IsLocal P) : ¬ P (largest P) := fun hP =>
  lt_irrefl _ ((h.iff_largest_lt h.isConvex_largest).1 hP)

theorem le_largest (h : IsLocal P) {C : Submodule ℚ D} (hC : IsConvex C) (hP : ¬ P C) :
    C ≤ largest P := by
  rw [h.iff_largest_lt hC, h.isConvex_largest.not_le_iff_lt hC |>.symm, not_not] at hP
  exact hP

theorem of_lt (h : IsLocal P) {C : Submodule ℚ D} (hC : IsConvex C) (hlt : largest P < C) : P C :=
  (h.iff_largest_lt hC).2 hlt

end IsLocal

/-- The largest convex subspace that does not contain `v`, for `v ≠ 0`. -/
noncomputable def core (v : D) : Submodule ℚ D := largest fun C => v ∈ C

theorem isLocal_mem {v : D} (hv : v ≠ 0) : IsLocal fun C : Submodule ℚ D => v ∈ C where
  mono _ _ h hC := h hC
  bot := by simpa using hv
  exists_mem _ _ h := ⟨v, h, self_mem_hull v⟩

theorem isConvex_core {v : D} (hv : v ≠ 0) : IsConvex (core v) := (isLocal_mem hv).isConvex_largest

theorem self_notMem_core {v : D} (hv : v ≠ 0) : v ∉ core v := (isLocal_mem hv).not_largest

theorem mem_core {u v : D} (hv : v ≠ 0) : u ∈ core v ↔ ∀ k : ℕ, k • |u| < |v| := by
  rw [core, (isLocal_mem hv).mem_largest_iff, mem_hull]
  push Not
  rfl

/-- A convex subspace contains `v ≠ 0` if and only if it is strictly larger than the core. -/
theorem mem_iff_core_lt {v : D} (hv : v ≠ 0) {C : Submodule ℚ D} (hC : IsConvex C) :
    v ∈ C ↔ core v < C := (isLocal_mem hv).iff_largest_lt hC

theorem le_core {v : D} (hv : v ≠ 0) {C : Submodule ℚ D} (hC : IsConvex C) (hvC : v ∉ C) :
    C ≤ core v := (isLocal_mem hv).le_largest hC hvC

theorem core_lt_hull {v : D} (hv : v ≠ 0) : core v < hull v :=
  (mem_iff_core_lt hv (isConvex_hull v)).1 (self_mem_hull v)

/-! ### The quotient by a subgroup -/

variable (G : AddSubgroup D)

/-- The image `(G + C) / G` of the subspace `C` in `D ⧸ G`. -/
def modG (C : Submodule ℚ D) : AddSubgroup (D ⧸ G) :=
  C.toAddSubgroup.map (QuotientAddGroup.mk' G)

variable {G}

theorem mem_modG {C : Submodule ℚ D} {w : D ⧸ G} : w ∈ modG G C ↔ ∃ c ∈ C, (c : D ⧸ G) = w :=
  Iff.rfl

theorem mk_mem_modG {C : Submodule ℚ D} {c : D} (hc : c ∈ C) : (c : D ⧸ G) ∈ modG G C :=
  ⟨c, hc, rfl⟩

theorem modG_mono {C C' : Submodule ℚ D} (h : C ≤ C') : modG G C ≤ modG G C' :=
  AddSubgroup.map_mono h

@[simp]
theorem modG_bot : modG G ⊥ = ⊥ := by
  ext w
  simp [mem_modG, eq_comm]

@[simp]
theorem modG_top : modG G ⊤ = ⊤ := by
  ext w
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective w
  simpa using mk_mem_modG (G := G) (Submodule.mem_top (R := ℚ) (x := v))

/-- The groups `(G + C) / G` are divisible. -/
theorem exists_nsmul_eq {C : Submodule ℚ D} {w : D ⧸ G} (hw : w ∈ modG G C) {n : ℕ} (hn : n ≠ 0) :
    ∃ w' ∈ modG G C, n • w' = w := by
  obtain ⟨c, hc, rfl⟩ := hw
  refine ⟨((n : ℚ)⁻¹ • c : D), mk_mem_modG (C.smul_mem _ hc), ?_⟩
  have h : n • ((n : ℚ)⁻¹ • c) = c := by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn), one_smul]
  exact congrArg (QuotientAddGroup.mk : D → D ⧸ G) h

variable (G) in
/-- The largest convex subspace `C` such that `w` is not in `(G + C) / G`, for `w ≠ 0`. -/
noncomputable def height (w : D ⧸ G) : Submodule ℚ D := largest fun C => w ∈ modG G C

theorem isLocal_mem_sup_modG {Y : AddSubgroup (D ⧸ G)} {w : D ⧸ G} (hw : w ∉ Y) :
    IsLocal fun C : Submodule ℚ D => w ∈ Y ⊔ modG G C where
  mono _ _ h hC := sup_le_sup_left (modG_mono h) _ hC
  bot := by simpa using hw
  exists_mem C _ h := by
    obtain ⟨y, hy, _, ⟨c, hc, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 h
    exact ⟨c, hc, AddSubgroup.add_mem_sup hy (mk_mem_modG (self_mem_hull c))⟩

theorem isLocal_mem_modG {w : D ⧸ G} (hw : w ≠ 0) :
    IsLocal fun C : Submodule ℚ D => w ∈ modG G C := by
  simpa using isLocal_mem_sup_modG (Y := ⊥) (w := w) (by simpa using hw)

@[simp]
theorem height_zero : height G 0 = ⊥ := by
  simp [height, largest, zero_mem]

theorem isConvex_height (w : D ⧸ G) : IsConvex (height G w) := by
  by_cases hw : w = 0
  · simpa [hw] using IsConvex.bot
  · exact (isLocal_mem_modG hw).isConvex_largest

theorem notMem_modG_height {w : D ⧸ G} (hw : w ≠ 0) : w ∉ modG G (height G w) :=
  (isLocal_mem_modG hw).not_largest

theorem mem_height {w : D ⧸ G} (hw : w ≠ 0) {c : D} :
    c ∈ height G w ↔ w ∉ modG G (hull c) := (isLocal_mem_modG hw).mem_largest_iff

theorem mem_modG_iff {w : D ⧸ G} (hw : w ≠ 0) {C : Submodule ℚ D} (hC : IsConvex C) :
    w ∈ modG G C ↔ height G w < C := (isLocal_mem_modG hw).iff_largest_lt hC

theorem mem_modG_of_height_lt {w : D ⧸ G} {C : Submodule ℚ D} (hC : IsConvex C)
    (h : height G w < C) : w ∈ modG G C := by
  by_cases hw : w = 0
  · rw [hw]
    exact zero_mem _
  · exact (mem_modG_iff hw hC).2 h

theorem le_height {w : D ⧸ G} {C : Submodule ℚ D} (hC : IsConvex C) (h : w ∉ modG G C) :
    C ≤ height G w :=
  (isLocal_mem_modG fun hw => h (by rw [hw]; exact zero_mem _)).le_largest hC h

@[simp]
theorem height_neg (w : D ⧸ G) : height G (-w) = height G w := by
  simp [height, largest]

/-- The height of a sum is at most the maximum of the heights. -/
theorem height_add_le {w w' : D ⧸ G} {C : Submodule ℚ D} (hC : IsConvex C) (hw : height G w ≤ C)
    (hw' : height G w' ≤ C) : height G (w + w') ≤ C := by
  by_contra h
  have hlt := hC.lt_of_not_le (isConvex_height _) h
  have h0 : w + w' ≠ 0 := by
    intro h0
    rw [h0, height_zero] at hlt
    exact not_lt_bot hlt
  exact notMem_modG_height h0 (add_mem
    (mem_modG_of_height_lt (isConvex_height _) (hw.trans_lt hlt))
    (mem_modG_of_height_lt (isConvex_height _) (hw'.trans_lt hlt)))

theorem height_sub_le {w w' : D ⧸ G} {C : Submodule ℚ D} (hC : IsConvex C) (hw : height G w ≤ C)
    (hw' : height G w' ≤ C) : height G (w - w') ≤ C := by
  rw [sub_eq_add_neg]
  exact height_add_le hC hw (by rwa [height_neg])

/-- If `w` and `w'` have different heights, then the height of `w - w'` is the larger one. -/
theorem height_sub_eq_of_lt {w w' : D ⧸ G} (h : height G w' < height G w) :
    height G (w - w') = height G w := by
  refine le_antisymm (height_sub_le (isConvex_height w) le_rfl h.le) ?_
  rcases (isConvex_height w).total (isConvex_height (w - w')) with hle | hle
  · exact hle
  · by_contra hcon
    have hlt := lt_of_le_not_ge hle hcon
    -- `w = (w - w') + w'` has a height that is too small
    rcases (isConvex_height w').total (isConvex_height (w - w')) with h₁ | h₁
    · have := height_add_le (isConvex_height (w - w')) le_rfl h₁
      rw [sub_add_cancel] at this
      exact hcon this
    · have := height_add_le (isConvex_height w') h₁ le_rfl
      rw [sub_add_cancel] at this
      exact absurd h this.not_gt

theorem height_zsmul_le (k : ℤ) (w : D ⧸ G) : height G (k • w) ≤ height G w := by
  by_contra h
  have hlt := (isConvex_height w).lt_of_not_le (isConvex_height _) h
  have h0 : k • w ≠ 0 := by
    intro h0
    rw [h0, height_zero] at hlt
    exact not_lt_bot hlt
  exact notMem_modG_height h0
    (zsmul_mem (mem_modG_of_height_lt (isConvex_height _) hlt) k)

/-! ### Automorphisms -/

variable (G) in
/-- The automorphisms of the ordered vector space `D` that preserve the subgroup `G`. -/
def autGroup : Subgroup (D ≃ₗ[ℚ] D) where
  carrier := {α | StrictMono α ∧ ∀ v, α v ∈ G ↔ v ∈ G}
  one_mem' := ⟨strictMono_id, fun _ => Iff.rfl⟩
  mul_mem' {α β} hα hβ := ⟨hα.1.comp hβ.1, fun v => (hα.2 (β v)).trans (hβ.2 v)⟩
  inv_mem' {α} hα := by
    refine ⟨fun u v huv => ?_, fun v => ?_⟩
    · rw [← hα.1.lt_iff_lt]
      simpa [LinearEquiv.coe_inv] using huv
    · rw [← hα.2]
      simp [LinearEquiv.coe_inv]

namespace autGroup

variable (α : autGroup G)

instance : FunLike (autGroup G) D D where
  coe α := α.1
  coe_injective _ _ h := Subtype.ext (DFunLike.coe_injective h)

instance : LinearMapClass (autGroup G) ℚ D D where
  map_add α := α.1.map_add
  map_smulₛₗ α := α.1.map_smul

theorem strictMono : StrictMono α := α.2.1

@[simp]
theorem mem_iff {v : D} : α v ∈ G ↔ v ∈ G := α.2.2 v

theorem injective : Function.Injective α := (strictMono α).injective

@[simp]
theorem mul_apply (α β : autGroup G) (v : D) : (α * β) v = α (β v) := rfl

@[simp]
theorem one_apply (v : D) : (1 : autGroup G) v = v := rfl

@[simp]
theorem apply_inv_apply (v : D) : α (α⁻¹ v) = v := by
  rw [← mul_apply, mul_inv_cancel, one_apply]

@[simp]
theorem inv_apply_apply (v : D) : α⁻¹ (α v) = v := by
  rw [← mul_apply, inv_mul_cancel, one_apply]

theorem abs_apply (v : D) : |α v| = α |v| := by
  rcases le_total 0 v with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (by simpa using (strictMono α).monotone h)]
  · rw [abs_of_nonpos h, abs_of_nonpos (by simpa using (strictMono α).monotone h), map_neg]

theorem abs_le_abs_iff {u v : D} : |α u| ≤ |α v| ↔ |u| ≤ |v| := by
  rw [abs_apply, abs_apply, (strictMono α).le_iff_le]

theorem mem_hull_iff {u v : D} : α u ∈ hull (α v) ↔ u ∈ hull v := by
  refine exists_congr fun k => ?_
  rw [← abs_nsmul, ← map_nsmul, abs_le_abs_iff, abs_nsmul]

/-- The automorphism of `D ⧸ G` induced by an automorphism. -/
def quot : D ⧸ G ≃+ D ⧸ G :=
  QuotientAddGroup.congr G G α.1.toAddEquiv <| by
    ext v
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact (mem_iff α).2 hu
    · exact fun hv => ⟨α⁻¹ v, (mem_iff α).1 (by rwa [apply_inv_apply]), apply_inv_apply α v⟩

@[simp]
theorem quot_mk (v : D) : quot α (v : D ⧸ G) = (α v : D) := rfl

theorem quot_mul (α β : autGroup G) (w : D ⧸ G) : quot (α * β) w = quot α (quot β w) := by
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective w
  rfl

@[simp]
theorem quot_one (w : D ⧸ G) : quot (1 : autGroup G) w = w := by
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective w
  rfl

/-- If membership in `C` and in `C'` correspond to each other under `α`, then so do membership in
`(G + C) / G` and in `(G + C') / G`. -/
theorem quot_mem_modG_iff {C C' : Submodule ℚ D} (h : ∀ v, α v ∈ C' ↔ v ∈ C) {w : D ⧸ G} :
    quot α w ∈ modG G C' ↔ w ∈ modG G C := by
  constructor
  · rintro ⟨c, hc, hcw⟩
    refine ⟨α⁻¹ c, (h _).1 (by rwa [apply_inv_apply]), (quot α).injective ?_⟩
    rw [← hcw]
    exact congrArg _ (apply_inv_apply α c)
  · rintro ⟨c, hc, rfl⟩
    exact ⟨α c, (h c).2 hc, rfl⟩

/-- Automorphisms preserve heights. -/
theorem mem_height_iff {w : D ⧸ G} {c : D} : α c ∈ height G (quot α w) ↔ c ∈ height G w := by
  by_cases hw : w = 0
  · simp [hw, map_eq_zero_iff α (injective α)]
  · rw [mem_height hw, mem_height (by simpa using hw), quot_mem_modG_iff α fun v => mem_hull_iff α]

theorem mem_core_iff {u v : D} : α u ∈ core (α v) ↔ u ∈ core v := by
  by_cases hv : v = 0
  · simp [hv, core, largest, map_eq_zero_iff α (injective α)]
  · rw [mem_core hv, mem_core (by simpa [map_eq_zero_iff α (injective α)] using hv)]
    refine forall_congr' fun k => ?_
    rw [abs_apply, abs_apply, ← map_nsmul, (strictMono α).lt_iff_lt]

variable (G) in
/-- The automorphisms that preserve the subspace `C`. -/
def stabilizer (C : Submodule ℚ D) : Subgroup (autGroup G) where
  carrier := {α | ∀ v, α v ∈ C ↔ v ∈ C}
  one_mem' _ := Iff.rfl
  mul_mem' {_ β} hα hβ v := (hα (β v)).trans (hβ v)
  inv_mem' {α} hα v := by rw [← hα, apply_inv_apply]

theorem mem_stabilizer {C : Submodule ℚ D} : α ∈ stabilizer G C ↔ ∀ v, α v ∈ C ↔ v ∈ C := Iff.rfl

theorem mem_stabilizer_height {w : D ⧸ G} (h : quot α w = w) : α ∈ stabilizer G (height G w) :=
  fun v => by simpa only [h] using mem_height_iff α (w := w) (c := v)

theorem mem_stabilizer_core {v : D} (h : α v = v) : α ∈ stabilizer G (core v) :=
  fun u => by simpa only [h] using mem_core_iff α (u := u) (v := v)

theorem mem_stabilizer_iInf {ι : Sort*} {C : ι → Submodule ℚ D}
    (h : ∀ i, α ∈ stabilizer G (C i)) : α ∈ stabilizer G (⨅ i, C i) := fun v => by
  simp only [Submodule.mem_iInf]
  exact forall_congr' fun i => h i v

theorem quot_mem_modG_iff_of_mem {C : Submodule ℚ D} (h : α ∈ stabilizer G C) {w : D ⧸ G} :
    quot α w ∈ modG G C ↔ w ∈ modG G C := quot_mem_modG_iff α h

/-- An automorphism that fixes `e` acts trivially on `hull e / core e`. -/
theorem sub_mem_core {e : D} (he : e ≠ 0) (h : α e = e) {u : D} (hu : u ∈ hull e) :
    α u - u ∈ core e := by
  have he' : 0 < |e| := abs_pos.2 he
  have hαe : α |e| = |e| := by rw [← abs_apply, h]
  rw [mem_core he]
  -- it suffices to show `k |α u - u| ≤ |e|` for all `k`
  suffices hsuff : ∀ k : ℕ, k • |α u - u| ≤ |e| by
    intro k
    rcases (abs_nonneg (α u - u)).eq_or_lt with h0 | h0
    · simpa [← h0] using he
    · refine lt_of_lt_of_le ?_ (hsuff (k + 1))
      exact nsmul_lt_nsmul_left h0 k.lt_succ_self
  intro k
  obtain ⟨l, hl⟩ := hu
  obtain ⟨j, hj₁, hj₂⟩ := exists_zsmul_le_lt he' (u := k • u) (k := k * l) (by
    rw [abs_nsmul, mul_smul]
    exact nsmul_le_nsmul_right hl k)
  have h₁ := (strictMono α).monotone hj₁
  have h₂ := (strictMono α).monotone hj₂.le
  rw [map_zsmul, hαe, map_nsmul] at h₁ h₂
  rw [← abs_nsmul, smul_sub, abs_le]
  rw [add_smul, one_smul] at h₂ hj₂
  constructor
  · rw [neg_le_sub_iff_le_add]
    calc k • u ≤ j • |e| + |e| := hj₂.le
      _ ≤ k • α u + |e| := by gcongr
  · rw [sub_le_iff_le_add']
    exact h₂.trans (by gcongr)

end autGroup

/-! ### The subgroup `G` is large -/

/-- If `G` contains a multiple of every element of `D`, then a subspace is determined by the
elements of `G` in it. -/
theorem le_iff_forall_mem (hG : ∀ v : D, ∃ n : ℕ, n ≠ 0 ∧ n • v ∈ G) {C C' : Submodule ℚ D} :
    C ≤ C' ↔ ∀ g ∈ G, g ∈ C → g ∈ C' := by
  refine ⟨fun h g _ hg => h hg, fun h v hv => ?_⟩
  obtain ⟨n, hn, hnv⟩ := hG v
  have := h _ hnv (nsmul_mem hv n)
  rw [← Nat.cast_smul_eq_nsmul ℚ] at this
  exact (C'.smul_mem_iff (Nat.cast_ne_zero.2 hn)).1 this

theorem exists_mem_of_lt (hG : ∀ v : D, ∃ n : ℕ, n ≠ 0 ∧ n • v ∈ G) {C C' : Submodule ℚ D}
    (h : C < C') : ∃ g ∈ G, g ∈ C' ∧ g ∉ C := by
  by_contra! hcon
  exact h.not_ge ((le_iff_forall_mem hG).2 fun g hg hgC' => hcon g hg hgC')

/-- **Definability of heights.** Let `g` and `c` be elements of `G` and `m ≥ 1`. The class of
`g / m` is in the image of the hull of `c`, if and only if the coset `g + m G` meets the interval
`[-m|c|, m|c|]`. -/
theorem mk_mem_modG_hull_iff {g c : D} (hc : c ∈ G) {m : ℕ} (hm : m ≠ 0) :
    (((m : ℚ)⁻¹ • g : D) : D ⧸ G) ∈ modG G (hull c) ↔ ∃ t ∈ G, |g + m • t| ≤ m • |c| := by
  have hm' : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have hmg (t : D) : m • ((m : ℚ)⁻¹ • g + t) = g + m • t := by
    rw [smul_add, ← Nat.cast_smul_eq_nsmul ℚ m ((m : ℚ)⁻¹ • g), smul_smul, mul_inv_cancel₀ hm',
      one_smul]
  rw [mem_modG]
  constructor
  · rintro ⟨u, ⟨k, hk⟩, hu⟩
    rw [QuotientAddGroup.eq] at hu
    -- `s = g / m - u` is in `G`; round `m u` to a multiple of `m |c|`
    set s := -u + (m : ℚ)⁻¹ • g with hs
    have hus : (m : ℚ)⁻¹ • g + -s = u := by rw [hs]; abel
    by_cases hc0 : c = 0
    · subst hc0
      refine ⟨-s, neg_mem hu, ?_⟩
      have hu0 : u = 0 := by simpa using hk
      rw [← hmg, hus, hu0]
      simp
    have hc0' : 0 < |c| := abs_pos.2 hc0
    obtain ⟨j, hj₁, hj₂⟩ := exists_zsmul_le_lt hc0' hk
    have hcG : |c| ∈ G := by
      rcases abs_choice c with h | h <;> rw [h]
      exacts [hc, neg_mem hc]
    refine ⟨-s - j • |c|, sub_mem (neg_mem hu) (zsmul_mem hcG j), ?_⟩
    have h₂ : (m : ℚ)⁻¹ • g + (-s - j • |c|) = u - j • |c| := by rw [← hus]; abel
    rw [← hmg, h₂, abs_nsmul]
    refine nsmul_le_nsmul_right ?_ m
    rw [abs_of_nonneg (sub_nonneg.2 hj₁)]
    rw [add_smul, one_smul] at hj₂
    exact (sub_lt_iff_lt_add'.2 hj₂).le
  · rintro ⟨t, ht, hle⟩
    refine ⟨(m : ℚ)⁻¹ • g + t, ⟨1, ?_⟩, ?_⟩
    · rw [← hmg, abs_nsmul] at hle
      rw [one_smul]
      exact le_of_nsmul_le_nsmul_right hm hle
    · rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff t).2 ht, add_zero]

end OAG
