module

public import Formalized.Common.DefinableOver
public import PaperLib.ModelTheory.Geometric.OMinimal.Basic
import Formalized.Common.Generic.Nhds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.DenselyOrdered
import PaperLib.ModelTheory.OMinimality.Basic
import PaperLib.ModelTheory.OMinimality.Closure.Pregeometry
import PaperLib.ModelTheory.OMinimality.Monotonicity.Global

/-!
# Definable functions of one variable

Let `K` be an o-minimal expansion of an ordered field. This file has the calculus of definable
functions of one variable that is needed for the calculus of several variables.

* `sub_le_mul_of_forall_eventually` is the mean value inequality in a form without derivatives: if
  `g` is continuous on `[x₀, x₁]` and `g (x + t) - g x ≤ (B + ε) * t` for all small `t > 0`, for
  every `x` in `[x₀, x₁)` and every `ε > 0`, then `g x₁ - g x₀ ≤ B * (x₁ - x₀)`. The proof looks at
  the supremum of all `x` for which the inequality holds on `[x₀, x]`. No theorem of Rolle and no
  inverse function is needed.
* `rightDeriv g x` is the right derivative of `g` at `x`. It is a definable function
  (`definableOver_rightDeriv`).
* If `g` is definable over `D` and `t` is not definable over `D`, then near `t` the function `g` is
  continuous (`eventually_continuousAt_of_notMem_dcl`), monotone or antitone
  (`exists_monotoneOn_or_antitoneOn`), and it has a right derivative (`eventually_isRightDeriv`).
  The first two facts are the monotonicity theorem of o-minimal structures.

The structure `K` need not be saturated here.

The results are well known, see L. van den Dries, *Tame topology and o-minimal structures*, London
Mathematical Society Lecture Note Series 248, Cambridge University Press, 1998, chapters 3 and 7.
-/

@[expose] public section

open Set Filter Topology CoordSpace

universe u v w

namespace FirstOrder.Language

section RightDeriv

variable {K : Type w} [Field K] [LinearOrder K] [TopologicalSpace K]

/-- The number `r` is the right derivative of `g` at `x`: for every `ε > 0` and all small `t > 0`
the difference `g (x + t) - g x` lies between `(r - ε) * t` and `(r + ε) * t`. -/
def IsRightDeriv (g : K → K) (x r : K) : Prop :=
  ∀ ε > 0, ∀ᶠ t in 𝓝[>] (0 : K),
    (r - ε) * t < g (x + t) - g x ∧ g (x + t) - g x ≤ (r + ε) * t

open Classical in
/-- The right derivative of `g` at `x`, or `0` if there is none. -/
noncomputable def rightDeriv (g : K → K) (x : K) : K :=
  if h : ∃ r, IsRightDeriv g x r then h.choose else 0

/-- There is at most one right derivative. -/
theorem IsRightDeriv.unique [IsStrictOrderedRing K] [OrderTopology K] {g : K → K} {x r r' : K}
    (h : IsRightDeriv g x r) (h' : IsRightDeriv g x r') : r = r' := by
  have key : ∀ {r r' : K}, IsRightDeriv g x r → IsRightDeriv g x r' → r' ≤ r := by
    intro r r' h h'
    by_contra! hlt
    have hε : 0 < (r' - r) / 2 := by linarith
    obtain ⟨t, ⟨h₁, h₂⟩, ht⟩ := ((h _ hε).and (h' _ hε)).and
      (self_mem_nhdsWithin : Ioi (0 : K) ∈ 𝓝[>] 0) |>.exists
    have h₃ : (r' - (r' - r) / 2) * t < (r + (r' - r) / 2) * t := h₂.1.trans_le h₁.2
    exact absurd h₃ (by rw [show r' - (r' - r) / 2 = r + (r' - r) / 2 by ring]; exact lt_irrefl _)
  exact le_antisymm (key h' h) (key h h')

/-- If there is a right derivative, then it is the value of `rightDeriv`. -/
theorem IsRightDeriv.rightDeriv_eq [IsStrictOrderedRing K] [OrderTopology K] {g : K → K} {x r : K}
    (h : IsRightDeriv g x r) : rightDeriv g x = r := by
  have h₁ : ∃ r, IsRightDeriv g x r := ⟨r, h⟩
  rw [rightDeriv, dite_eq_left h₁]
  exact h₁.choose_spec.unique h

/-- If there is a right derivative, then the value of `rightDeriv` is a right derivative. -/
theorem isRightDeriv_rightDeriv {g : K → K} {x : K} (h : ∃ r, IsRightDeriv g x r) :
    IsRightDeriv g x (rightDeriv g x) := by
  rw [rightDeriv, dite_eq_left h]
  exact h.choose_spec

end RightDeriv

variable {L : Language.{u, v}} {K : Type w} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [OrderTopology K] [L.IsOrdered] [L.Structure K] [L.OrderedStructure K]
  [L.IsOMinimal K] [DefinableField L K] {D : Set K}

/-- The mean value inequality: a definable function that is continuous on `[x₀, x₁]` and grows to
the right of every point at most with the speed `B` satisfies `g x₁ - g x₀ ≤ B * (x₁ - x₀)`. -/
theorem sub_le_mul_of_forall_eventually {g : K → K} (hg : L.DefinableOver (univ : Set K) g)
    {x₀ x₁ B : K} (h₀ : x₀ ≤ x₁) (hc : ContinuousOn g (Icc x₀ x₁))
    (h : ∀ x ∈ Ico x₀ x₁, ∀ ε > 0, ∀ᶠ t in 𝓝[>] (0 : K), g (x + t) - g x ≤ (B + ε) * t) :
    g x₁ - g x₀ ≤ B * (x₁ - x₀) := by
  -- it is enough to prove this for all larger numbers `B + ε`
  suffices h₁ : ∀ ε > 0, g x₁ - g x₀ ≤ (B + ε) * (x₁ - x₀) by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h₂ : 0 < x₁ - x₀ + 1 := by linarith
    have h₃ := h₁ (ε / (x₁ - x₀ + 1)) (by positivity)
    have h₄ : ε / (x₁ - x₀ + 1) * (x₁ - x₀) ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ h₂]
      exact mul_le_mul_of_nonneg_left (by linarith) hε.le
    linarith [add_mul B (ε / (x₁ - x₀ + 1)) (x₁ - x₀)]
  intro ε hε
  -- let `c` be the supremum of all `x` such that the inequality holds on `[x₀, x]`
  let T : Set K := {x | (x₀ ≤ x ∧ x ≤ x₁) ∧ ∀ y : K, x₀ ≤ y → y ≤ x →
    g y - g x₀ ≤ (B + ε) * (y - x₀)}
  have hT : (Set.univ : Set K).Definable₁ L T := by
    refine definableOver_iff_definable₁.1 ?_
    have hmem : ∀ c : K, c ∈ L.dcl K Set.univ := fun c => (L.dcl K).le_closure _ (mem_univ c)
    fun_prop (disch := exact hmem _)
  have h₀T : x₀ ∈ T := ⟨⟨le_rfl, h₀⟩, fun y h₁ h₂ => by
    rw [le_antisymm h₂ h₁]
    simp⟩
  obtain ⟨c, hcT⟩ := exists_isLUB_of_definable₁ hT ⟨x₀, h₀T⟩ ⟨x₁, fun x hx => hx.1.2⟩
  have hc₀ : x₀ ≤ c := hcT.1 h₀T
  have hc₁ : c ≤ x₁ := hcT.2 fun x hx => hx.1.2
  have hlt : ∀ y, x₀ ≤ y → y < c → g y - g x₀ ≤ (B + ε) * (y - x₀) := fun y hy hyc => by
    obtain ⟨x, hx, hyx⟩ := (lt_isLUB_iff hcT).1 hyc
    exact hx.2 y hy hyx.le
  -- by continuity the inequality holds at `c`
  have hcc : g c - g x₀ ≤ (B + ε) * (c - x₀) := by
    rcases hc₀.eq_or_lt with rfl | hc₀'
    · simp
    have h₁ : c ∈ closure (Ico x₀ c) := by
      rw [closure_Ico hc₀'.ne]
      exact ⟨hc₀, le_rfl⟩
    have h₂ : ContinuousWithinAt g (Ico x₀ c) c :=
      (hc c ⟨hc₀, hc₁⟩).mono fun y hy => ⟨hy.1, hy.2.le.trans hc₁⟩
    exact ContinuousWithinAt.closure_le (f := fun y => g y - g x₀)
      (g := fun y => (B + ε) * (y - x₀)) h₁ (h₂.sub continuousWithinAt_const)
      (continuousWithinAt_const.mul (continuousWithinAt_id.sub continuousWithinAt_const))
      fun y hy => hlt y hy.1 hy.2
  have hle : ∀ y, x₀ ≤ y → y ≤ c → g y - g x₀ ≤ (B + ε) * (y - x₀) := fun y hy hyc =>
    hyc.lt_or_eq.elim (hlt y hy) fun h => h ▸ hcc
  -- if `c < x₁`, then the inequality holds on a larger interval
  rcases hc₁.lt_or_eq with hc₁ | rfl
  · obtain ⟨η, hη, h₁⟩ := eventually_nhdsGT_zero_iff.1 (h c ⟨hc₀, hc₁⟩ ε hε)
    have hs : 0 < min (η / 2) (x₁ - c) := lt_min (half_pos hη) (sub_pos.2 hc₁)
    have hs₁ : min (η / 2) (x₁ - c) ≤ η / 2 := min_le_left _ _
    have hs₂ : min (η / 2) (x₁ - c) ≤ x₁ - c := min_le_right _ _
    have hmem : c + min (η / 2) (x₁ - c) ∈ T := by
      refine ⟨⟨by linarith, by linarith⟩, fun y hy hy' => ?_⟩
      rcases le_or_gt y c with hyc | hyc
      · exact hle y hy hyc
      · have h₂ := h₁ (y - c) (sub_pos.2 hyc) (by linarith)
        rw [add_sub_cancel] at h₂
        have h₃ : (B + ε) * (y - x₀) = (B + ε) * (y - c) + (B + ε) * (c - x₀) := by ring
        linarith
    linarith [hcT.1 hmem]
  · exact hcc

omit [L.IsOMinimal K] in
/-- The right derivative of a function that depends definably on `x`, at a point that depends
definably on `x`, depends definably on `x`. -/
theorem definableOver_rightDeriv {Z : Type*} [PlotSpace L K Z] {F : Z → K → K} {f : Z → K}
    (hF : L.DefinableOver D fun p : Z × K => F p.1 p.2) (hf : L.DefinableOver D f) :
    L.DefinableOver D fun x => rightDeriv (F x) (f x) := by
  have hF' : L.DefinableOver D fun p : (Z × K) × K => F p.1.1 p.2 :=
    hF.comp (g := fun p : (Z × K) × K => (p.1.1, p.2)) (by fun_prop)
  refine .of_unique (P := fun x r => IsRightDeriv (F x) (f x) r) ?_
    (fun x r r' h h' => h.unique h') (fun x h => isRightDeriv_rightDeriv h)
    fun x h => dite_eq_right h
  simp only [IsRightDeriv, eventually_nhdsGT_zero_iff]
  fun_prop

/-- A condition that is definable over `D` and fails only for finitely many elements holds near
every element that is not definable over `D`. -/
theorem eventually_of_finite_not {L : Language.{u, v}} {K : Type w} [LinearOrder K]
    [TopologicalSpace K] [OrderTopology K] [L.IsOrdered] [L.Structure K] [L.OrderedStructure K]
    [L.IsOMinimal K] {D : Set K} {P : K → Prop} (hP : L.DefinableOver D P)
    (hfin : {x | ¬ P x}.Finite) {t : K} (ht : t ∉ L.dcl K D) : ∀ᶠ x in 𝓝 t, P x := by
  refine eventually_of_notMem_dcl hP ht ?_
  by_contra h
  exact ht (definable₁_singleton_of_finite_definable₁ hfin
    (definableOver_iff_definable₁.1 hP.not) h)

/-- A function that is definable over `D` is continuous near every point that is not definable
over `D`. -/
theorem eventually_continuousAt_of_notMem_dcl {g : K → K} (hg : L.DefinableOver D g) {t : K}
    (ht : t ∉ L.dcl K D) : ∀ᶠ x in 𝓝 t, ContinuousAt g x :=
  eventually_of_finite_not (.continuousAt (F := fun _ => g) (by fun_prop) .id)
    (finite_not_continuousAt_of_definableFun (definableOver_iff_definableFun₁.1 hg)) ht

omit [DefinableField L K] in
/-- A function that is definable over `D` is monotone or antitone near every point that is not
definable over `D`. -/
theorem exists_monotoneOn_or_antitoneOn {g : K → K} (hg : L.DefinableOver D g) {t : K}
    (ht : t ∉ L.dcl K D) :
    ∃ c < t, ∃ e > t, MonotoneOn g (Ioo c e) ∨ AntitoneOn g (Ioo c e) := by
  let P : K → Prop := fun x => ∃ c : K, c < x ∧ ∃ e : K, x < e ∧
    ((∀ y : K, c < y ∧ y < e → ∀ z : K, c < z ∧ z < e → y ≤ z → g y ≤ g z) ∨
      ∀ y : K, c < y ∧ y < e → ∀ z : K, c < z ∧ z < e → y ≤ z → g z ≤ g y)
  have hP : L.DefinableOver D P := by fun_prop
  have hfin : {x | ¬ P x}.Finite := by
    obtain ⟨S, 𝒥, h⟩ := exists_isMonotonicityPartition_univ
      (definableOver_iff_definable₂_graph.1 hg)
    refine h.finite_points.subset fun x hx => ?_
    by_contra hxS
    obtain ⟨J, hJ, hxJ⟩ : x ∈ ⋃₀ 𝒥 := (h.eq_union ▸ mem_univ x : x ∈ S ∪ ⋃₀ 𝒥).resolve_left hxS
    obtain ⟨c, e, ⟨hc, he⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1
      ((h.isOpenIntervalOrRay_of_mem hJ).isOpen.mem_nhds hxJ)
    rcases (h.isConstOrStrictMonoOn_of_mem hJ).monotoneOn_or_antitoneOn with h | h
    · exact hx ⟨c, hc, e, he, .inl fun y hy z hz => h (hsub hy) (hsub hz)⟩
    · exact hx ⟨c, hc, e, he, .inr fun y hy z hz => h (hsub hy) (hsub hz)⟩
  obtain ⟨c, hc, e, he, h⟩ := (eventually_of_finite_not hP hfin ht).self_of_nhds
  exact ⟨c, hc, e, he, h⟩

/-- At a point that is not definable over `D`, the difference quotient of a function that is
definable over `D` does not tend to `-∞`. -/
theorem not_forall_eventually_sub_le {g : K → K} (hg : L.DefinableOver D g) {t : K}
    (ht : t ∉ L.dcl K D) : ¬ ∀ B : K, ∀ᶠ s in 𝓝[>] (0 : K), g (t + s) - g t ≤ B * s := by
  intro h
  have hdef : L.DefinableOver D fun x : K =>
      ∀ B : K, ∀ᶠ s in 𝓝[>] (0 : K), g (x + s) - g x ≤ B * s := by
    simp only [eventually_nhdsGT_zero_iff]
    fun_prop
  -- otherwise the same holds near `t`, which contradicts the mean value inequality
  obtain ⟨c, e, ⟨hc, he⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1
    ((eventually_of_notMem_dcl hdef ht h).and (eventually_continuousAt_of_notMem_dcl hg ht))
  obtain ⟨x₁, hx₁, hx₁'⟩ := exists_between he
  have hmem : ∀ x ∈ Icc t x₁, x ∈ Ioo c e := fun x hx => ⟨hc.trans_le hx.1, hx.2.trans_lt hx₁'⟩
  have h₁ : ∀ B : K, g x₁ - g t ≤ B * (x₁ - t) := fun B =>
    sub_le_mul_of_forall_eventually (hg.mono (subset_univ D)) hx₁.le
      (fun x hx => (hsub (hmem x hx)).2.continuousWithinAt)
      fun x hx ε _ => (hsub (hmem x ⟨hx.1, hx.2.le⟩)).1 (B + ε)
  have h₂ := h₁ ((g x₁ - g t - 1) / (x₁ - t))
  rw [div_mul_cancel₀ _ (sub_pos.2 hx₁).ne'] at h₂
  linarith

/-- A function that is definable over `D` has a right derivative at all points near a point that is
not definable over `D`. -/
theorem eventually_isRightDeriv {g : K → K} (hg : L.DefinableOver D g) {t : K}
    (ht : t ∉ L.dcl K D) : ∀ᶠ x in 𝓝 t, IsRightDeriv g x (rightDeriv g x) := by
  have hdef : L.DefinableOver D fun x : K => ∃ r : K, IsRightDeriv g x r := by
    simp only [IsRightDeriv, eventually_nhdsGT_zero_iff]
    fun_prop
  refine (eventually_of_notMem_dcl hdef ht ?_).mono fun x => isRightDeriv_rightDeriv
  -- the right derivative is the supremum of the set `S` of all `B` with
  -- `B * s < g (t + s) - g t` for all small `s > 0`
  let S : Set K := {B | ∀ᶠ s in 𝓝[>] (0 : K), B * s < g (t + s) - g t}
  have hS : (Set.univ : Set K).Definable₁ L S := by
    refine definableOver_iff_definable₁.1 (.eventually_nhdsGT
      (P := fun B s => B * s < g (t + s) - g t) ?_)
    have hmem : t ∈ L.dcl K Set.univ := (L.dcl K).le_closure _ (mem_univ t)
    have hg' := hg.mono (subset_univ D)
    fun_prop (disch := assumption)
  have hmono : ∀ B B', B' ≤ B → B ∈ S → B' ∈ S := fun B B' hB h => by
    have h₁ : ∀ᶠ s in 𝓝[>] (0 : K), B * s < g (t + s) - g t := h
    change ∀ᶠ s in 𝓝[>] (0 : K), B' * s < g (t + s) - g t
    filter_upwards [h₁, self_mem_nhdsWithin] with s hs hs₀
    exact (mul_le_mul_of_nonneg_right hB (mem_Ioi.1 hs₀).le).trans_lt hs
  have hneg : ∀ B, B ∉ S → ∀ᶠ s in 𝓝[>] (0 : K), g (t + s) - g t ≤ B * s := fun B hB => by
    have hmem : ∀ c : K, c ∈ L.dcl K Set.univ := fun c => (L.dcl K).le_closure _ (mem_univ c)
    have hg' := hg.mono (subset_univ D)
    exact ((eventually_or_eventually_not (L := L) (P := fun s => B * s < g (t + s) - g t)
      (by fun_prop (disch := exact hmem _))).resolve_left hB).mono fun s hs => not_lt.1 hs
  have hne : S.Nonempty := by
    by_contra h
    exact not_forall_eventually_sub_le hg ht fun B => hneg B fun hB => h ⟨B, hB⟩
  have hbdd : BddAbove S := by
    by_contra h
    have h₁ : L.DefinableOver D fun x => -g x := by fun_prop
    refine not_forall_eventually_sub_le h₁ ht fun B => ?_
    obtain ⟨B', hB', hlt⟩ := not_bddAbove_iff.1 h (-B)
    have h₂ : ∀ᶠ s in 𝓝[>] (0 : K), -B * s < g (t + s) - g t := hmono B' _ hlt.le hB'
    exact h₂.mono fun s hs => by linarith
  obtain ⟨r, hr⟩ := exists_isLUB_of_definable₁ hS hne hbdd
  refine ⟨r, fun ε hε => ?_⟩
  obtain ⟨B, hB, hlt⟩ := (lt_isLUB_iff hr).1 (sub_lt_self r hε)
  exact (show ∀ᶠ s in 𝓝[>] (0 : K), _ from hmono B _ hlt.le hB).and
    (hneg _ fun h => (hr.1 h).not_gt (lt_add_of_pos_right r hε))

end FirstOrder.Language
