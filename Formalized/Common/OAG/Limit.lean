module

public import Formalized.Common.OAG.Glue
public import Formalized.Common.OAG.Residue
import Formalized.Common.SameType
import Mathlib.LinearAlgebra.Countable
import Mathlib.Tactic

/-!
# Automorphisms near a limit

Let `G` be a saturated ordered abelian group with divisible hull `D`, and let `C` be the height of a
class `z` in `D ⧸ G`. We suppose that `C` is a **limit**: it is not of the form `core v`, so that
there is no smallest convex subspace above `C`. We consider pairs `(f, g)` of compatible
homomorphisms on countable subgroups of `D` and `D ⧸ G` that are close to the identity above `C`,
are the identity on `C`, and preserve divisibility for the classes of height `C`
(`OAG.IsLimitMap`).

* `OAG.IsLimitMap.exists_extension`: such a pair can be extended to larger countable subgroups.
* `OAG.IsLimitMap.exists_aut`: it is induced by an automorphism. The proof is a back-and-forth
  argument, which shows that `f` preserves all formulas.
* `OAG.IsMonster.exists_move_class`: an application, in which an automorphism moves one class to
  another one and fixes everything else.
-/

@[expose] public section

set_option linter.unusedSectionVars false

open FirstOrder FirstOrder.Language TauCeti

namespace OAG

universe u

variable {D : Type u} [AddCommGroup D] [LinearOrder D] [IsOrderedAddMonoid D] [Module ℚ D]
  [IsStrictOrderedModule ℚ D] {G : AddSubgroup D}

/-- The pair of the homomorphisms `f` and `g`, on the countable subspace `F` of `D` and the
countable subgroup `Y` of `D ⧸ G`, is close to the identity above the height `C` of `z`, is the
identity on `C`, and preserves divisibility for the classes of height `C`. The sequence `c` is a
decreasing sequence of convex subspaces that witnesses this. -/
structure IsLimitMap (z : D ⧸ G) (F : Submodule ℚ D) (Y : AddSubgroup (D ⧸ G)) (f : D →+ D)
    (g : D ⧸ G →+ D ⧸ G) (c : ℕ → Submodule ℚ D) (n : ℕ) : Prop where
  countable_left : Countable F
  countable_right : Countable Y
  mk_mem : ∀ v ∈ F, (v : D ⧸ G) ∈ Y
  mk_eq : ∀ v ∈ F, g v = (f v : D)
  zero : c 0 = ⊤
  isBasic : ∀ j, IsBasic G (c j)
  lt : ∀ j, height G z < c j
  anti : ∀ j, c (j + 1) ≤ c j
  apply_sub_mem : ∀ j < n, ∀ v ∈ F, v ∈ c j → f v - v ∈ c (j + 1)
  mem_of_mem : ∀ v ∈ F, v ∈ c n → v ∈ height G z
  eq_self : ∀ v ∈ F, v ∈ height G z → f v = v
  apply_sub_mem_modG : ∀ j < n, ∀ w ∈ Y, w ∈ modG G (c j) → g w - w ∈ modG G (c (j + 1))
  height_le : ∀ w ∈ Y, w ∈ modG G (c n) → height G w ≤ height G z
  mk_eq_self : ∀ w ∈ Y, w ∈ modG G (height G z) → g w = w
  height_apply_le : ∀ w ∈ Y, height G w ≤ height G z → height G (g w) ≤ height G z
  isMultiple_iff : ∀ w ∈ Y, height G w ≤ height G z → ∀ k,
    IsMultiple (heightLE G _ (isConvex_height z)) (modG G (height G z)) k w ↔
      IsMultiple (heightLE G _ (isConvex_height z)) (modG G (height G z)) k (g w)

theorem isMultiple_zero_iff {W : Type*} [AddCommGroup W] {P E : AddSubgroup W} {w : W} :
    IsMultiple P E 0 w ↔ w ∈ E := by
  simp only [IsMultiple, zero_smul, sub_zero]
  exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨0, zero_mem _, h⟩⟩

/-- The supremum of two countable subgroups is countable. -/
theorem countable_sup {W : Type*} [AddCommGroup W] (A B : AddSubgroup W) [Countable A]
    [Countable B] : Countable ↥(A ⊔ B) := by
  have : ((A ⊔ B : AddSubgroup W) : Set W) ⊆ Set.range fun p : A × B => (p.1 + p.2 : W) := by
    intro w hw
    obtain ⟨a, ha, b, hb, rfl⟩ := AddSubgroup.mem_sup.1 hw
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  exact ((Set.countable_range _).mono this).to_subtype

namespace IsLimitMap

variable {z : D ⧸ G} {F : Submodule ℚ D} {Y : AddSubgroup (D ⧸ G)} {f : D →+ D}
  {g : D ⧸ G →+ D ⧸ G} {c : ℕ → Submodule ℚ D} {n : ℕ} (h : IsLimitMap z F Y f g c n)
include h

theorem antitone : Antitone c := antitone_nat_of_succ_le h.anti

/-- An element of `F` outside of `C` is in some difference `c j ∖ c (j + 1)`. -/
theorem exists_index {v : D} (hv : v ∈ F) (hvC : v ∉ height G z) :
    ∃ j < n, v ∈ c j ∧ v ∉ c (j + 1) ∧ f v - v ∈ c (j + 1) := by
  by_contra! hcon
  have key (j : ℕ) (hj : j ≤ n) : v ∈ c j := by
    induction j with
    | zero => simp [h.zero]
    | succ j ih =>
      by_contra hvj
      exact hcon j hj (ih (Nat.le_of_lt hj)) hvj (h.apply_sub_mem j hj v hv (ih (Nat.le_of_lt hj)))
  exact hvC (h.mem_of_mem v hv (key n le_rfl))

/-- A class in `Y` of height greater than `C` is in some difference `c j ∖ c (j + 1)`. -/
theorem exists_index_mk {w : D ⧸ G} (hw : w ∈ Y) (hwC : ¬ height G w ≤ height G z) :
    ∃ j < n, w ∈ modG G (c j) ∧ w ∉ modG G (c (j + 1)) ∧ g w - w ∈ modG G (c (j + 1)) := by
  by_contra! hcon
  have key (j : ℕ) (hj : j ≤ n) : w ∈ modG G (c j) := by
    induction j with
    | zero => simp [h.zero]
    | succ j ih =>
      by_contra hvj
      exact hcon j hj (ih (Nat.le_of_lt hj)) hvj
        (h.apply_sub_mem_modG j hj w hw (ih (Nat.le_of_lt hj)))
  exact hwC (h.height_le w hw (key n le_rfl))

theorem apply_mem_iff {v : D} (hv : v ∈ F) (i : ℕ) : f v ∈ c i ↔ v ∈ c i := by
  by_cases hvC : v ∈ height G z
  · rw [h.eq_self v hv hvC]
  obtain ⟨j, hj, hvj, hvj', hsub⟩ := h.exists_index hv hvC
  rcases Nat.lt_or_ge j i with hij | hij
  · have hle := h.antitone (Nat.succ_le_of_lt hij)
    refine iff_of_false (fun hfv => hvj' ?_) fun hvi => hvj' (hle hvi)
    simpa using sub_mem (hle hfv) hsub
  · refine iff_of_true ?_ (h.antitone hij hvj)
    simpa using add_mem (h.antitone (hij.trans j.le_succ) hsub) (h.antitone hij hvj)

theorem apply_mem_height_iff {v : D} (hv : v ∈ F) : f v ∈ height G z ↔ v ∈ height G z := by
  refine ⟨fun hfv => h.mem_of_mem v hv ((h.apply_mem_iff hv n).1 ((h.lt n).le hfv)), fun hvC => ?_⟩
  rwa [h.eq_self v hv hvC]

theorem apply_mem_modG_iff {w : D ⧸ G} (hw : w ∈ Y) (i : ℕ) :
    g w ∈ modG G (c i) ↔ w ∈ modG G (c i) := by
  by_cases hwC : height G w ≤ height G z
  · have key {w : D ⧸ G} (hw : height G w ≤ height G z) : w ∈ modG G (c i) :=
      mem_modG_of_height_lt (h.isBasic i).isConvex (hw.trans_lt (h.lt i))
    exact iff_of_true (key (h.height_apply_le w hw hwC)) (key hwC)
  obtain ⟨j, hj, hwj, hwj', hsub⟩ := h.exists_index_mk hw hwC
  rcases Nat.lt_or_ge j i with hij | hij
  · have hle := modG_mono (G := G) (h.antitone (Nat.succ_le_of_lt hij))
    refine iff_of_false (fun hgw => hwj' ?_) fun hwi => hwj' (hle hwi)
    simpa using sub_mem (hle hgw) hsub
  · refine iff_of_true ?_ (modG_mono (h.antitone hij) hwj)
    simpa using add_mem (modG_mono (h.antitone (hij.trans j.le_succ)) hsub)
      (modG_mono (h.antitone hij) hwj)

theorem height_apply_le_iff {w : D ⧸ G} (hw : w ∈ Y) :
    height G (g w) ≤ height G z ↔ height G w ≤ height G z := by
  refine ⟨fun hgw => h.height_le w hw ((h.apply_mem_modG_iff hw n).1 ?_), h.height_apply_le w hw⟩
  exact mem_modG_of_height_lt (h.isBasic n).isConvex (hgw.trans_lt (h.lt n))

theorem apply_mem_modG_height_iff {w : D ⧸ G} (hw : w ∈ Y) :
    g w ∈ modG G (height G z) ↔ w ∈ modG G (height G z) := by
  constructor
  · intro hgw
    have hle : height G w ≤ height G z :=
      (h.height_apply_le_iff hw).1 (modG_le_heightLE (hC := isConvex_height z) hgw)
    exact isMultiple_zero_iff.1 ((h.isMultiple_iff w hw hle 0).2 (isMultiple_zero_iff.2 hgw))
  · intro hw'
    rwa [h.mk_eq_self w hw hw']

theorem apply_eq_zero_iff {v : D} (hv : v ∈ F) : f v = 0 ↔ v = 0 := by
  refine ⟨fun h0 => ?_, fun h0 => by rw [h0, map_zero]⟩
  have hvC : v ∈ height G z := (h.apply_mem_height_iff hv).1 (by rw [h0]; exact zero_mem _)
  rw [← h.eq_self v hv hvC, h0]

theorem mk_apply_eq_zero_iff {w : D ⧸ G} (hw : w ∈ Y) : g w = 0 ↔ w = 0 := by
  refine ⟨fun h0 => ?_, fun h0 => by rw [h0, map_zero]⟩
  have hwC : w ∈ modG G (height G z) :=
    (h.apply_mem_modG_height_iff hw).1 (by rw [h0]; exact zero_mem _)
  rw [← h.mk_eq_self w hw hwC, h0]

theorem apply_mem_iff_mem {v : D} (hv : v ∈ F) : f v ∈ G ↔ v ∈ G := by
  rw [← QuotientAddGroup.eq_zero_iff, ← h.mk_eq v hv, h.mk_apply_eq_zero_iff (h.mk_mem v hv),
    QuotientAddGroup.eq_zero_iff]

theorem apply_pos {v : D} (hv : v ∈ F) (h0 : 0 < v) : 0 < f v := by
  by_cases hvC : v ∈ height G z
  · rwa [h.eq_self v hv hvC]
  obtain ⟨j, -, -, hvj', hsub⟩ := h.exists_index hv hvC
  simpa using (h.isBasic (j + 1)).isConvex.add_pos h0 hvj' hsub

theorem apply_le_iff {u v : D} (hu : u ∈ F) (hv : v ∈ F) : f u ≤ f v ↔ u ≤ v := by
  have key {u v : D} (hu : u ∈ F) (hv : v ∈ F) (huv : u < v) : f u < f v := by
    have := h.apply_pos (Submodule.sub_mem F hv hu) (sub_pos.2 huv)
    rwa [map_sub, sub_pos] at this
  rcases lt_trichotomy u v with huv | rfl | huv
  · exact iff_of_true (key hu hv huv).le huv.le
  · simp
  · exact iff_of_false (key hv hu huv).not_ge huv.not_ge

/-! ### The inverse map -/

/-- The inverse of a map that is close to the identity has the same property. -/
theorem symm : ∃ (F' : Submodule ℚ D) (Y' : AddSubgroup (D ⧸ G)) (f' : D →+ D)
    (g' : D ⧸ G →+ D ⧸ G), IsLimitMap z F' Y' f' g' c n ∧ ∀ v ∈ F, f v ∈ F' ∧ f' (f v) = v := by
  have hlin (q : ℚ) (v : D) : f (q • v) = q • f v := map_rat_smul f q v
  let F' : Submodule ℚ D :=
    { (F.toAddSubgroup.map f) with
      smul_mem' := by
        rintro q _ ⟨v, hv, rfl⟩
        exact ⟨q • v, F.smul_mem q hv, hlin q v⟩ }
  have hF' {v : D} : v ∈ F' ↔ ∃ u ∈ F, f u = v := Iff.rfl
  let Y' : AddSubgroup (D ⧸ G) := Y.map g
  have hY' {w : D ⧸ G} : w ∈ Y' ↔ ∃ u ∈ Y, g u = w := Iff.rfl
  obtain ⟨f', -, hf'⟩ := exists_extension (isDivisible_toAddSubgroup (⊤ : Submodule ℚ D))
    (f.comp F.toAddSubgroup.subtype) F.toAddSubgroup.subtype (fun _ => trivial)
    fun v hv => (h.apply_eq_zero_iff v.2).1 hv
  replace hf' (v : D) (hv : v ∈ F) : f' (f v) = v := hf' ⟨v, hv⟩
  obtain ⟨g', -, hg'⟩ := exists_extension isDivisible_top (g.comp Y.subtype) Y.subtype
    (fun _ => trivial) fun w hw => (h.mk_apply_eq_zero_iff w.2).1 hw
  replace hg' (w : D ⧸ G) (hw : w ∈ Y) : g' (g w) = w := hg' ⟨w, hw⟩
  refine ⟨F', Y', f', g', ⟨?_, ?_, ?_, ?_, h.zero, h.isBasic, h.lt, h.anti, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩, fun v hv => ⟨⟨v, hv, rfl⟩, hf' v hv⟩⟩
  · have := h.countable_left
    exact ((Set.to_countable (F : Set D)).image f).to_subtype
  · have := h.countable_right
    exact ((Set.to_countable (Y : Set (D ⧸ G))).image g).to_subtype
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨v, h.mk_mem v hv, h.mk_eq v hv⟩
  · rintro _ ⟨v, hv, rfl⟩
    rw [← h.mk_eq v hv, hg' _ (h.mk_mem v hv), hf' v hv]
  · rintro j hj _ ⟨v, hv, rfl⟩ hvj
    rw [hf' v hv, ← neg_sub, neg_mem_iff]
    exact h.apply_sub_mem j hj v hv ((h.apply_mem_iff hv j).1 hvj)
  · rintro _ ⟨v, hv, rfl⟩ hvn
    exact (h.apply_mem_height_iff hv).2 (h.mem_of_mem v hv ((h.apply_mem_iff hv n).1 hvn))
  · rintro _ ⟨v, hv, rfl⟩ hvC
    rw [hf' v hv, h.eq_self v hv ((h.apply_mem_height_iff hv).1 hvC)]
  · rintro j hj _ ⟨w, hw, rfl⟩ hwj
    rw [hg' w hw, ← neg_sub, neg_mem_iff]
    exact h.apply_sub_mem_modG j hj w hw ((h.apply_mem_modG_iff hw j).1 hwj)
  · rintro _ ⟨w, hw, rfl⟩ hwn
    exact h.height_apply_le w hw (h.height_le w hw ((h.apply_mem_modG_iff hw n).1 hwn))
  · rintro _ ⟨w, hw, rfl⟩ hwC
    rw [hg' w hw, h.mk_eq_self w hw ((h.apply_mem_modG_height_iff hw).1 hwC)]
  · rintro _ ⟨w, hw, rfl⟩ hwC
    rw [hg' w hw]
    exact (h.height_apply_le_iff hw).1 hwC
  · rintro _ ⟨w, hw, rfl⟩ hwC k
    rw [hg' w hw]
    exact (h.isMultiple_iff w hw ((h.height_apply_le_iff hw).1 hwC) k).symm

end IsLimitMap

namespace IsMonster

variable (hG : IsMonster G)
include hG

/-! ### Extension to larger countable subgroups -/

/-- If the height `C` of `z` is a limit, then there is a basic subspace above `C` that separates `C`
from countably many given elements and classes. -/
theorem exists_isBasic_gt {z : D ⧸ G} (hlim : ∀ v : D, v ≠ 0 → core v ≠ height G z)
    (F : Submodule ℚ D) [Countable F] (Y : AddSubgroup (D ⧸ G)) [Countable Y] {C₀ : Submodule ℚ D}
    (hC₀ : IsBasic G C₀) (hlt : height G z < C₀) :
    ∃ E : Submodule ℚ D, IsBasic G E ∧ height G z < E ∧ E ≤ C₀ ∧
      (∀ v ∈ F, v ∈ E → v ∈ height G z) ∧ ∀ w ∈ Y, w ∈ modG G E → height G w ≤ height G z := by
  classical
  let K : Option (F ⊕ Y) → Submodule ℚ D := fun o => o.elim C₀ (Sum.elim
    (fun v => if (v : D) ∈ height G z then ⊤ else core (v : D))
    fun w => if height G (w : D ⧸ G) ≤ height G z then ⊤ else height G (w : D ⧸ G))
  have hz := isConvex_height z
  have hK (o) : IsBasic G (K o) ∧ height G z < K o := by
    rcases o with _ | v | w
    · exact ⟨hC₀, hlt⟩
    · change IsBasic G (if (v : D) ∈ height G z then ⊤ else core (v : D)) ∧
        height G z < if (v : D) ∈ height G z then ⊤ else core (v : D)
      split_ifs with hv
      · exact ⟨isBasic_top, hlt.trans_le le_top⟩
      · have hv0 : (v : D) ≠ 0 := by
          intro h0
          exact hv (by rw [h0]; exact zero_mem _)
        exact ⟨hG.isBasic_core v, lt_of_le_of_ne (le_core hv0 hz hv) (hlim v hv0).symm⟩
    · change IsBasic G (if height G (w : D ⧸ G) ≤ height G z then ⊤ else height G (w : D ⧸ G)) ∧
        height G z < if height G (w : D ⧸ G) ≤ height G z then ⊤ else height G (w : D ⧸ G)
      split_ifs with hw
      · exact ⟨isBasic_top, hlt.trans_le le_top⟩
      · exact ⟨hG.isBasic_height w, hz.lt_of_not_le (isConvex_height _) hw⟩
  refine ⟨⨅ o, K o, isBasic_iInf fun o => (hK o).1,
    hG.height_lt_iInf (fun o => (hK o).1) (fun o => (hK o).2) (hlt.trans_le le_top),
    iInf_le K none, fun v hv hvE => ?_, fun w hw hwE => ?_⟩
  · by_contra hvC
    have h₁ : v ∈ K (some (.inl ⟨v, hv⟩)) := iInf_le K _ hvE
    have h₂ : K (some (.inl ⟨v, hv⟩)) = core v := ite_eq_right hvC
    have hv0 : v ≠ 0 := by
      rintro rfl
      exact hvC (zero_mem _)
    exact self_notMem_core hv0 (h₂ ▸ h₁)
  · by_contra hwC
    have h₁ : w ∈ modG G (K (some (.inr ⟨w, hw⟩))) := modG_mono (iInf_le K _) hwE
    have h₂ : K (some (.inr ⟨w, hw⟩)) = height G w := ite_eq_right hwC
    have hw0 : w ≠ 0 := by
      rintro rfl
      exact hwC (by simp)
    exact notMem_modG_height hw0 (h₂ ▸ h₁)

end IsMonster

namespace IsLimitMap

variable {z : D ⧸ G} {F : Submodule ℚ D} {Y : AddSubgroup (D ⧸ G)} {f : D →+ D}
  {g : D ⧸ G →+ D ⧸ G} {c : ℕ → Submodule ℚ D} {n : ℕ}

/-- **The extension step.** Let the height `C` of `z` be a limit. A map that is close to the
identity above `C` can be extended to larger countable subgroups. -/
theorem exists_extension (h : IsLimitMap z F Y f g c n) (hG : IsMonster G)
    (hlim : ∀ v : D, v ≠ 0 → core v ≠ height G z) {F' : Submodule ℚ D} [Countable F']
    {Y' : AddSubgroup (D ⧸ G)} [Countable Y'] (hY : Y ≤ Y')
    (hFY : ∀ v ∈ F', (v : D ⧸ G) ∈ Y') :
    ∃ f' g' c' n', IsLimitMap z F' Y' f' g' c' n' ∧ (∀ v ∈ F, f' v = f v) ∧
      ∀ w ∈ Y, g' w = g w := by
  classical
  have := h.countable_left
  have := h.countable_right
  have hz := isConvex_height z
  -- a new member of the chain
  have := countable_sup F.toAddSubgroup F'.toAddSubgroup
  have : Countable ↥(F ⊔ F') := by
    rwa [← Submodule.sup_toAddSubgroup] at this
  obtain ⟨E, hE, hzE, hEn, hE₁, hE₂⟩ := hG.exists_isBasic_gt hlim (F ⊔ F') Y' (h.isBasic n) (h.lt n)
  let c' : ℕ → Submodule ℚ D := fun j => if j ≤ n then c j else E
  have hc' (j : ℕ) (hj : j ≤ n) : c' j = c j := ite_eq_left hj
  have hcE (j : ℕ) (hj : n < j) : c' j = E := ite_eq_right hj.not_ge
  have hc₀ : c' 0 = ⊤ := by rw [hc' 0 n.zero_le, h.zero]
  have hbasic (j : ℕ) : IsBasic G (c' j) := by
    rcases Nat.lt_or_ge n j with hj | hj
    · rwa [hcE j hj]
    · rw [hc' j hj]
      exact h.isBasic j
  have hlt (j : ℕ) : height G z < c' j := by
    rcases Nat.lt_or_ge n j with hj | hj
    · rwa [hcE j hj]
    · rw [hc' j hj]
      exact h.lt j
  have hanti (j : ℕ) : c' (j + 1) ≤ c' j := by
    rcases Nat.lt_trichotomy n j with hj | rfl | hj
    · rw [hcE j hj, hcE (j + 1) (hj.trans j.lt_succ_self)]
    · rw [hc' n le_rfl, hcE (n + 1) n.lt_succ_self]
      exact hEn
    · rw [hc' j hj.le, hc' (j + 1) hj]
      exact h.anti j
  -- the classes of height at most `C`
  obtain ⟨h₀, hh₁, hh₂, hh₃, hh₄⟩ := exists_extension_subquotient (Y := Y) (Y' := Y')
    (P := heightLE G _ hz) isDivisible_top (isDivisible_modG (height G z)) modG_le_heightLE
    (hG.divisibilitySaturated z) hG.exists_nsmul_eq_zero g h.mk_eq_self h.height_apply_le
    h.isMultiple_iff
  have hPE : heightLE G _ hz ≤ modG G E := heightLE_le_modG hE.isConvex hzE
  obtain ⟨h', hh'E, hh'⟩ := OAG.exists_extension (isDivisible_modG (G := G) E)
    (Y' ⊓ heightLE G _ hz).subtype (h₀.comp (Y' ⊓ heightLE G _ hz).subtype)
    (fun w => hPE (hh₃ w w.2.1 w.2.2)) fun w hw => by
      have : w = 0 := Subtype.ext hw
      rw [this, map_zero]
  replace hh' (w : D ⧸ G) (hw : w ∈ Y') (hwz : height G w ≤ height G z) : h' w = h₀ w :=
    hh' ⟨w, hw, hwz⟩
  have hh'self (w : D ⧸ G) (hw : w ∈ Y') (hwz : w ∈ modG G (height G z)) : h' w = w := by
    rw [hh' w hw (modG_le_heightLE (hC := hz) hwz), hh₂ w hwz]
  -- a compatible map on `E`
  obtain ⟨k, hk₁, -, hk⟩ := hG.exists_common_lift (hG.isTall hE) (Z := E)
    (h'.comp (QuotientAddGroup.mk' G)) (fun v _ => hh'E _) (Y₁ := (F ⊔ F') ⊓ height G z) (Y₂ := ⊥)
    (inf_le_right.trans hzE.le) bot_le (AddMonoidHom.id D) 0
    (fun v _ hv => by
      rw [(Submodule.mem_bot ℚ).1 hv]
      simp)
    (fun v hv => ⟨hzE.le hv.2, by
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hv.1
      have hvY : (v : D ⧸ G) ∈ Y' := by
        rw [← hab, QuotientAddGroup.mk_add]
        exact add_mem (hY (h.mk_mem a ha)) (hFY b hb)
      exact (hh'self _ hvY (mk_mem_modG hv.2)).symm⟩)
    fun v hv => by
      rw [(Submodule.mem_bot ℚ).1 hv]
      simp
  -- extension along the chain
  obtain ⟨f', g', hf', hg', hf'E, hg'E, hfg, hf'sub, hg'sub⟩ := hG.exists_extension_pair
    (m := n + 1) hc₀ (fun j => hG.isTall (hbasic j)) hanti (fun _ => 1) (fun _ _ => one_mem _) f g
    h.mk_mem h.mk_eq
    (fun j hj v hv hvj => by
      rw [autGroup.one_apply]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · rw [hc' (j + 1) hj]
        exact h.apply_sub_mem j hj v hv (by rwa [hc' j hj.le] at hvj)
      · rw [h.eq_self v hv (h.mem_of_mem v hv (by rwa [hc' j le_rfl] at hvj)), sub_self]
        exact zero_mem _)
    (fun j hj w hw hwj => by
      rw [autGroup.quot_one]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · rw [hc' (j + 1) hj]
        exact h.apply_sub_mem_modG j hj w hw (by rwa [hc' j hj.le] at hwj)
      · have hwz := h.height_le w hw (by rwa [hc' j le_rfl] at hwj)
        rw [hcE (j + 1) j.lt_succ_self]
        exact sub_mem (hPE (h.height_apply_le w hw hwz)) (hPE hwz))
    k h' (by
      rw [hcE (n + 1) n.lt_succ_self]
      exact fun v hv => (hk v hv).1) (by
      rw [hcE (n + 1) n.lt_succ_self]
      exact fun v hv => (hk v hv).2.symm) (by
      rw [hcE (n + 1) n.lt_succ_self]
      intro v hv hvE
      have hvz := hE₁ v (Submodule.mem_sup_left hv) hvE
      rw [h.eq_self v hv hvz]
      exact hk₁ v ⟨Submodule.mem_sup_left hv, hvz⟩) (by
      rw [hcE (n + 1) n.lt_succ_self]
      intro w hw hwE
      have hwz := hE₂ w (hY hw) hwE
      rw [hh' w (hY hw) hwz, hh₁ w hw hwz])
  rw [hcE (n + 1) n.lt_succ_self] at hf'E hg'E
  have hg'z (w : D ⧸ G) (hw : w ∈ Y') (hwz : height G w ≤ height G z) : g' w = h₀ w := by
    rw [hg'E w (hPE hwz), hh' w hw hwz]
  refine ⟨f', g', c', n + 1, ⟨inferInstance, inferInstance, hFY, fun v _ => hfg v, hc₀, hbasic, hlt,
    hanti, fun j hj v _ hv => by simpa using hf'sub j hj v hv, ?_, ?_,
    fun j hj w _ hw => by simpa [autGroup.quot_one] using hg'sub j hj w hw, ?_, ?_, ?_, ?_⟩, hf',
    hg'⟩
  · rw [hcE (n + 1) n.lt_succ_self]
    exact fun v hv => hE₁ v (Submodule.mem_sup_right hv)
  · intro v hv hvz
    rw [hf'E v (hzE.le hvz)]
    exact hk₁ v ⟨Submodule.mem_sup_right hv, hvz⟩
  · rw [hcE (n + 1) n.lt_succ_self]
    exact hE₂
  · intro w hw hwz
    rw [hg'z w hw (modG_le_heightLE (hC := hz) hwz), hh₂ w hwz]
  · intro w hw hwz
    rw [hg'z w hw hwz]
    exact hh₃ w hw hwz
  · intro w hw hwz
    rw [hg'z w hw hwz]
    exact hh₄ w hw hwz

/-- The extension step for a countable set of elements of `D`. -/
theorem exists_extension_set (h : IsLimitMap z F Y f g c n) (hG : IsMonster G)
    (hlim : ∀ v : D, v ≠ 0 → core v ≠ height G z) {S : Set D} (hS : S.Countable) :
    ∃ F' Y' f' g' c' n', IsLimitMap z F' Y' f' g' c' n' ∧ (∀ v ∈ F, v ∈ F' ∧ f' v = f v) ∧
      (∀ w ∈ Y, g' w = g w) ∧ ∀ v ∈ S, v ∈ F' := by
  have := h.countable_left
  have := h.countable_right
  have hFS : ((F : Set D) ∪ S).Countable := (Set.to_countable _).union hS
  have := hFS.to_subtype
  have : Countable (Submodule.span ℚ ((F : Set D) ∪ S)) := by
    have : Countable (Submodule.span ℚ
        (Set.range ((↑) : ((F : Set D) ∪ S : Set D) → D))) := inferInstance
    rwa [Subtype.range_coe] at this
  have : Countable ((Submodule.span ℚ ((F : Set D) ∪ S)).toAddSubgroup.map
      (QuotientAddGroup.mk' G)) :=
    ((Set.to_countable ((Submodule.span ℚ ((F : Set D) ∪ S) : Submodule ℚ D) : Set D)).image
      (QuotientAddGroup.mk' G)).to_subtype
  have := countable_sup Y ((Submodule.span ℚ ((F : Set D) ∪ S)).toAddSubgroup.map
    (QuotientAddGroup.mk' G))
  obtain ⟨f', g', c', n', h', hf', hg'⟩ := h.exists_extension hG hlim
    (F' := Submodule.span ℚ ((F : Set D) ∪ S)) (Y' := Y ⊔ (Submodule.span ℚ
      ((F : Set D) ∪ S)).toAddSubgroup.map (QuotientAddGroup.mk' G)) le_sup_left
    fun v hv => AddSubgroup.mem_sup_right ⟨v, hv, rfl⟩
  exact ⟨_, _, f', g', c', n', h', fun v hv => ⟨Submodule.subset_span (.inl hv), hf' v hv⟩, hg',
    fun v hv => Submodule.subset_span (.inr hv)⟩

/-! ### Back and forth -/

attribute [local instance] addStructure

/-- A homomorphism on a subspace commutes with all terms. -/
theorem realize_term {ι : Type*} (t : orderedGroup.Term ι)
    {v v' : ι → G} (hv : ∀ i, (v i : D) ∈ F ∧ f (v i) = v' i) :
    ((t.realize v : G) : D) ∈ F ∧ f ((t.realize v : G) : D) = (t.realize v' : G) := by
  induction t with
  | var i => exact hv i
  | func φ ts ih =>
    rw [Term.realize_func, Term.realize_func]
    rcases φ with φ | φ
    · cases φ
      · rw [funMap_zero, funMap_zero]
        exact ⟨zero_mem F, map_zero f⟩
      · rw [funMap_neg, funMap_neg]
        refine ⟨neg_mem (ih 0).1, ?_⟩
        rw [AddSubgroup.coe_neg, map_neg, (ih 0).2]
        rfl
      · rw [funMap_add, funMap_add]
        refine ⟨add_mem (ih 0).1 (ih 1).1, ?_⟩
        rw [AddSubgroup.coe_add, map_add, (ih 0).2, (ih 1).2]
        rfl
    · exact isEmptyElim φ

/-- **Back and forth.** A map that is close to the identity above a limit preserves all
formulas. -/
theorem realize_iff (hG : IsMonster G) (hlim : ∀ v : D, v ≠ 0 → core v ≠ height G z) {ι : Type*}
    {k : ℕ} (φ : orderedGroup.BoundedFormula ι k) :
    ∀ {F : Submodule ℚ D} {Y : AddSubgroup (D ⧸ G)} {f : D →+ D} {g : D ⧸ G →+ D ⧸ G}
      {c : ℕ → Submodule ℚ D} {n : ℕ}, IsLimitMap z F Y f g c n → ∀ {v v' : ι → G}
      {x x' : Fin k → G}, (∀ i, (v i : D) ∈ F ∧ f (v i) = v' i) →
        (∀ i, (x i : D) ∈ F ∧ f (x i) = x' i) → (φ.Realize v x ↔ φ.Realize v' x') := by
  induction φ with
  | falsum =>
    intros
    exact Iff.rfl
  | equal t₁ t₂ =>
    intro F Y f g c n h v v' x x' hv hx
    have h₁ := realize_term t₁ (v := Sum.elim v x) (v' := Sum.elim v' x') (Sum.rec hv hx)
    have h₂ := realize_term t₂ (v := Sum.elim v x) (v' := Sum.elim v' x') (Sum.rec hv hx)
    change t₁.realize (Sum.elim v x) = t₂.realize (Sum.elim v x) ↔
      t₁.realize (Sum.elim v' x') = t₂.realize (Sum.elim v' x')
    rw [← Subtype.coe_inj, ← Subtype.coe_inj, ← h₁.2, ← h₂.2, le_antisymm_iff, le_antisymm_iff,
      h.apply_le_iff h₁.1 h₂.1, h.apply_le_iff h₂.1 h₁.1]
  | rel r ts =>
    intro F Y f g c n h v v' x x' hv hx
    have ht (i) := realize_term (ts i) (v := Sum.elim v x) (v' := Sum.elim v' x') (Sum.rec hv hx)
    rcases r with r | r
    · exact isEmptyElim r
    · cases r
      refine (relMap_leSymb _).trans (Iff.trans ?_ (relMap_leSymb _).symm)
      rw [← Subtype.coe_le_coe, ← Subtype.coe_le_coe, ← (ht 0).2, ← (ht 1).2,
        h.apply_le_iff (ht 0).1 (ht 1).1]
  | imp φ ψ ih₁ ih₂ => exact fun h _ _ _ _ hv hx => imp_congr (ih₁ h hv hx) (ih₂ h hv hx)
  | all φ ih =>
    intro F Y f g c n h v v' x x' hv hx
    rw [BoundedFormula.realize_all, BoundedFormula.realize_all]
    constructor
    · intro hφ b'
      obtain ⟨F₁, Y₁, f₁, g₁, h₁, hF₁⟩ := h.symm
      obtain ⟨F₂, Y₂, f₂, g₂, c₂, n₂, h₂, hF₂, -, hb⟩ :=
        h₁.exists_extension_set hG hlim (Set.countable_singleton (b' : D))
      have hbF : (b' : D) ∈ F₂ := hb _ rfl
      have key {a a' : G} (ha : (a : D) ∈ F ∧ f a = a') : (a' : D) ∈ F₂ ∧ f₂ a' = a := by
        rw [← ha.2]
        obtain ⟨h₃, h₄⟩ := hF₂ _ (hF₁ a ha.1).1
        exact ⟨h₃, h₄.trans (hF₁ a ha.1).2⟩
      refine (ih h₂ (v := v') (v' := v) (x := Fin.snoc x' b')
        (x' := Fin.snoc x ⟨f₂ b', (h₂.apply_mem_iff_mem hbF).2 b'.2⟩) (fun i => key (hv i))
        (Fin.lastCases ?_ fun i => ?_)).2 (hφ _)
      · simpa using hbF
      · simpa using key (hx i)
    · intro hφ b
      obtain ⟨F₂, Y₂, f₂, g₂, c₂, n₂, h₂, hF₂, -, hb⟩ :=
        h.exists_extension_set hG hlim (Set.countable_singleton (b : D))
      have hbF : (b : D) ∈ F₂ := hb _ rfl
      have key {a a' : G} (ha : (a : D) ∈ F ∧ f a = a') : (a : D) ∈ F₂ ∧ f₂ a = a' :=
        ⟨(hF₂ a ha.1).1, (hF₂ a ha.1).2.trans ha.2⟩
      refine (ih h₂ (v := v) (v' := v') (x := Fin.snoc x b)
        (x' := Fin.snoc x' ⟨f₂ b, (h₂.apply_mem_iff_mem hbF).2 b.2⟩) (fun i => key (hv i))
        (Fin.lastCases ?_ fun i => ?_)).2 (hφ _)
      · simpa using hbF
      · simpa using key (hx i)

/-- **A map that is close to the identity above a limit is induced by an automorphism.** -/
theorem exists_aut (h : IsLimitMap z F Y f g c n) (hG : IsMonster G)
    (hlim : ∀ v : D, v ≠ 0 → core v ≠ height G z) :
    ∃ α : autGroup G, (∀ v ∈ F, α v = f v) ∧ ∀ w ∈ Y, autGroup.quot α w = g w := by
  -- we may assume that the elements of `Y` are classes of elements of `F`
  have := h.countable_right
  choose r hr using fun w : Y => QuotientAddGroup.mk_surjective (w : D ⧸ G)
  obtain ⟨F', Y', f', g', c', n', h', hF, hY, hS⟩ :=
    h.exists_extension_set hG hlim (Set.countable_range r)
  have := h'.countable_left
  have : Countable {x : G // (x : D) ∈ F'} :=
    Function.Injective.countable (f := fun x : {x : G // (x : D) ∈ F'} => (⟨x.1, x.2⟩ : F'))
      fun _ _ hxy => Subtype.ext (Subtype.ext (Subtype.mk.inj hxy))
  obtain ⟨α, hα⟩ := hG.exists_aut (a := fun x : {x : G // (x : D) ∈ F'} => x.1)
    (b := fun x => ⟨f' x.1, (h'.apply_mem_iff_mem x.2).2 x.1.2⟩) fun φ =>
      realize_iff hG hlim φ h' (fun i => ⟨i.2, rfl⟩) fun i => i.elim0
  have hαF (v : D) (hv : v ∈ F') : α v = f' v := by
    obtain ⟨m, hm, hmv⟩ := hG.exists_nsmul_mem v
    have h₁ : α (m • v) = f' (m • v) := hα ⟨⟨m • v, hmv⟩, nsmul_mem hv m⟩
    rw [map_nsmul, map_nsmul] at h₁
    exact nsmul_right_injective hm h₁
  refine ⟨α, fun v hv => by rw [hαF v (hF v hv).1, (hF v hv).2], fun w hw => ?_⟩
  have h₁ : r ⟨w, hw⟩ ∈ F' := hS _ ⟨_, rfl⟩
  have h₂ : ((r ⟨w, hw⟩ : D) : D ⧸ G) = w := hr ⟨w, hw⟩
  rw [← hY w hw, ← h₂, autGroup.quot_mk, hαF _ h₁, h'.mk_eq _ h₁]

end IsLimitMap

/-- **Moving a class.** Let the height `C` of `z` be a limit. Let `F` be a countable subspace of `D`
and `Y` a countable subgroup of `D ⧸ G` that contains the classes of the elements of `F`. Let `x₁`
and `x₂` be classes of height at most `C` with the same multiple `l • x₁ = l • x₂` in `Y`, for a
prime number `l`, that are not in `Y + (G + C) / G`. If the elements `y + k x₁` and `y + k x₂` have
the same divisibility modulo `(G + C) / G`, then there is an automorphism that is the identity on
`F` and `Y` and maps `x₁` to `x₂`. -/
theorem IsMonster.exists_move_class (hG : IsMonster G) {z : D ⧸ G} (hz : z ≠ 0)
    (hlim : ∀ v : D, v ≠ 0 → core v ≠ height G z) {F : Submodule ℚ D} [Countable F]
    {Y : AddSubgroup (D ⧸ G)} [Countable Y] (hFY : ∀ v ∈ F, (v : D ⧸ G) ∈ Y) {x₁ x₂ : D ⧸ G} {l : ℕ}
    (hl : l.Prime) (hlx : l • x₁ ∈ Y) (h₁₂ : l • x₁ = l • x₂) (hx₁ : height G x₁ ≤ height G z)
    (hx₂ : height G x₂ ≤ height G z) (hx₁' : x₁ ∉ Y ⊔ modG G (height G z))
    (hx₂' : x₂ ∉ Y ⊔ modG G (height G z))
    (H : ∀ y ∈ Y, height G y ≤ height G z → ∀ (k : ℤ) (n : ℕ), n ≠ 0 →
      (IsMultiple (heightLE G _ (isConvex_height z)) (modG G (height G z)) n (y + k • x₁) ↔
        IsMultiple (heightLE G _ (isConvex_height z)) (modG G (height G z)) n (y + k • x₂))) :
    ∃ α : autGroup G, (∀ v ∈ F, α v = v) ∧ (∀ y ∈ Y, autGroup.quot α y = y) ∧
      autGroup.quot α x₁ = x₂ := by
  have hzC := isConvex_height z
  obtain ⟨g, hg⟩ := exists_extension_add_zsmul (AddMonoidHom.id (D ⧸ G)) hl hlx
    (fun h => hx₁' (AddSubgroup.mem_sup_left h)) h₁₂
  replace hg (y : D ⧸ G) (hy : y ∈ Y) (k : ℤ) : g (y + k • x₁) = y + k • x₂ := hg y hy k
  -- multiples of `x₁` and `x₂` in `Y + (G + C) / G`
  have hk₁ {k : ℤ} (hk : k • x₁ ∈ Y ⊔ modG G (height G z)) : k • x₁ = k • x₂ := by
    obtain ⟨m, rfl⟩ := exists_eq_mul_of_zsmul_mem hl (AddSubgroup.mem_sup_left hlx) hx₁' hk
    rw [mul_smul, mul_smul, natCast_zsmul, natCast_zsmul, h₁₂]
  have hk₂ {k : ℤ} (hk : k • x₂ ∈ Y ⊔ modG G (height G z)) : k • x₁ = k • x₂ := by
    obtain ⟨m, rfl⟩ := exists_eq_mul_of_zsmul_mem hl
      (AddSubgroup.mem_sup_left (h₁₂ ▸ hlx)) hx₂' hk
    rw [mul_smul, mul_smul, natCast_zsmul, natCast_zsmul, h₁₂]
  have hsup {y x : D ⧸ G} (hy : y ∈ Y) (hx : y + x ∈ modG G (height G z)) :
      x ∈ Y ⊔ modG G (height G z) := by
    have : x = -y + (y + x) := by abel
    rw [this]
    exact add_mem (AddSubgroup.mem_sup_left (neg_mem hy)) (AddSubgroup.mem_sup_right hx)
  have hmem {w : D ⧸ G} (hw : w ∈ Y ⊔ AddSubgroup.zmultiples x₁) :
      ∃ y ∈ Y, ∃ k : ℤ, y + k • x₁ = w := by
    obtain ⟨y, hy, _, ⟨k, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 hw
    exact ⟨y, hy, k, rfl⟩
  have hdiff (k : ℤ) : height G (k • x₂ - k • x₁) ≤ height G z :=
    height_sub_le hzC ((height_zsmul_le k x₂).trans hx₂) ((height_zsmul_le k x₁).trans hx₁)
  have htop : height G z < ⊤ := by
    refine lt_top_iff_ne_top.2 fun h => notMem_modG_height hz ?_
    rw [h, modG_top]
    trivial
  have := countable_sup Y (AddSubgroup.zmultiples x₁)
  obtain ⟨E, hE, hzE, -, hE₁, hE₂⟩ :=
    hG.exists_isBasic_gt hlim F (Y ⊔ AddSubgroup.zmultiples x₁) isBasic_top htop
  have h : IsLimitMap z F (Y ⊔ AddSubgroup.zmultiples x₁) (AddMonoidHom.id D) g
      (fun | 0 => ⊤ | _ + 1 => E) 1 := by
    refine ⟨inferInstance, inferInstance, fun v hv => AddSubgroup.mem_sup_left (hFY v hv),
      fun v hv => by simpa using hg v (hFY v hv) 0, rfl, ?_, ?_, ?_, fun j _ v _ _ => by simp, hE₁,
      fun v _ _ => rfl, ?_, hE₂, ?_, ?_, ?_⟩
    · rintro (_ | j)
      exacts [isBasic_top, hE]
    · rintro (_ | j)
      exacts [htop, hzE]
    · rintro (_ | j)
      exacts [le_top, le_rfl]
    · intro j hj w hw _
      obtain rfl : j = 0 := by omega
      obtain ⟨y, hy, k, rfl⟩ := hmem hw
      rw [hg y hy, add_sub_add_left_eq_sub]
      exact mem_modG_of_height_lt hE.isConvex ((hdiff k).trans_lt hzE)
    · intro w hw hwz
      obtain ⟨y, hy, k, rfl⟩ := hmem hw
      rw [hg y hy, hk₁ (hsup hy hwz)]
    · intro w hw hwz
      obtain ⟨y, hy, k, rfl⟩ := hmem hw
      have : y + k • x₂ = (y + k • x₁) + (k • x₂ - k • x₁) := by abel
      rw [hg y hy, this]
      exact height_add_le hzC hwz (hdiff k)
    · intro w hw hwz m
      obtain ⟨y, hy, k, rfl⟩ := hmem hw
      rw [hg y hy]
      rcases eq_or_ne m 0 with rfl | hm
      · rw [isMultiple_zero_iff, isMultiple_zero_iff]
        exact ⟨fun h => hk₁ (hsup hy h) ▸ h, fun h => (hk₂ (hsup hy h)).symm ▸ h⟩
      · refine H y hy ?_ k m hm
        have : y = (y + k • x₁) - k • x₁ := by abel
        rw [this]
        exact height_sub_le hzC hwz ((height_zsmul_le k x₁).trans hx₁)
  obtain ⟨α, hα, hα'⟩ := h.exists_aut hG hlim
  refine ⟨α, hα, fun y hy => ?_, ?_⟩
  · rw [hα' y (AddSubgroup.mem_sup_left hy)]
    simpa using hg y hy 0
  · rw [hα' x₁ (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples x₁))]
    simpa using hg 0 (zero_mem Y) 1

end OAG
