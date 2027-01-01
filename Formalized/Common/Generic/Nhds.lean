module

public import Formalized.Common.Generic.Points
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.DenselyOrdered
import PaperLib.ModelTheory.OMinimality.Basic
import PaperLib.ModelTheory.OMinimality.Closure.Pregeometry

/-!
# Definable conditions near generic points

Let `K` be a saturated o-minimal expansion of an ordered field (`FirstOrder.Language.IsBig`), and
let `D` be a set of parameters with fewer than `κ` elements. This file shows:

* a condition that is definable over `D` and holds at a point `a` that is generic over `D` holds
  near `a` (`IsGen.eventually`);
* every nonempty open set has a generic point (`IsBig.exists_isGen`);
* a point can be enclosed in an arbitrarily small neighbourhood that is definable over a larger set
  `D'` such that `a` is still generic over `D'` (`IsGen.exists_definable_nhds`).

These three facts replace the theory of cells and dimensions of definable sets in all that follows.

The last two theorems are about functions of one variable `ε` near `0`: a definable condition on `ε`
holds for all small positive `ε` or for none of them, and a bounded definable function has a limit
for `ε → 0+`.
-/

@[expose] public section

open Set Filter Topology Cardinal CoordSpace

universe u v w

namespace FirstOrder.Language

variable {L : Language.{u, v}} {K : Type w} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [OrderTopology K] [L.IsOrdered] [L.Structure K] [L.OrderedStructure K]
  [L.IsOMinimal K] [DefinableField L K] {κ : Cardinal.{w}}

variable {X Y : Type w} [AddCommGroup X] [Module K X] [TopologicalSpace X] [CoordSpace K X]
  [AddCommGroup Y] [Module K Y] [TopologicalSpace Y] [CoordSpace K Y]
  [PlotSpace L K X] [PlotSpace L K Y] [DefinableCoord L K X] [DefinableCoord L K Y]
  {D D' : Set K} {x a : X} {y : Y}

/-! ### Generic points in open sets -/

omit [OrderTopology K] [L.IsOMinimal K] [DefinableField L K] in
/-- Every open interval has an element that is not definable over `D`. -/
theorem IsBig.exists_mem_Ioo_notMem_dcl (hK : IsBig L K κ) (hD : #D < κ) {b c : K} (h : b < c) :
    ∃ t ∈ Ioo b c, t ∉ L.dcl K D := by
  by_contra! h₁
  have h₂ : L.IsDefinableSetOver (Set.univ : Set K) (Ioo b c) := by
    have hb : b ∈ L.dcl K Set.univ := (L.dcl K).le_closure _ (mem_univ b)
    have hc : c ∈ L.dcl K Set.univ := (L.dcl K).le_closure _ (mem_univ c)
    change L.DefinableOver _ fun x : K => b < x ∧ x < c
    fun_prop (disch := assumption)
  exact Ioo_infinite h (hK.finite_of_crd_subset hD h₂ fun x hx => by
    rw [crd_self]
    exact singleton_subset_iff.2 (h₁ x hx))

omit [DefinableField L K] [DefinableCoord L K X] [PlotSpace L K X] in
/-- Every nonempty open set has a generic point. -/
theorem IsBig.exists_isGen (hK : IsBig L K κ) (hD : #D < κ) {U : Set X} (hU : IsOpen U)
    (hne : U.Nonempty) : ∃ x ∈ U, IsGen L D x := by
  obtain ⟨u, hu⟩ := hne
  obtain ⟨δ, hδ, hδU⟩ := (mem_nhds_iff_exists_box (K := K)).1 (hU.mem_nhds hu)
  -- choose the coordinates one after the other
  have h₁ : ∀ (n : ℕ) (w : Fin n → K), ∃ v : Fin n → K, (∀ i, |v i - w i| < δ) ∧ IsGen L D v := by
    intro n
    induction n with
    | zero => exact fun w => ⟨w, fun i => i.elim0, fun i => i.elim0, by
        rintro _ ⟨i, _⟩
        exact Fin.elim0 i⟩
    | succ n ih =>
      intro w
      obtain ⟨v, hv, hgen⟩ := ih (Fin.tail w)
      obtain ⟨t, ht, htD⟩ := hK.exists_mem_Ioo_notMem_dcl (D := D ∪ crd v)
        (hK.mk_union_lt hD (hK.mk_crd_lt v)) (show w 0 - δ < w 0 + δ by linarith)
      refine ⟨Fin.cons t v, Fin.cases ?_ hv, isGen_cons_iff.2 (isGen_prod_iff.2
        ⟨hgen, isGen_self_iff.2 htD⟩)⟩
      rw [Fin.cons_zero, abs_sub_lt_iff]
      constructor <;> linarith [ht.1, ht.2]
  let e := Fintype.equivFin (Idx K X)
  obtain ⟨v, hv, hgen⟩ := h₁ _ (coord K u ∘ e.symm)
  refine ⟨(coordEquiv K X).symm (v ∘ e), hδU _ fun i => ?_, ?_⟩
  · simpa using hv (e i)
  · have h₂ := hgen.comp_injective e.injective
    rwa [← coord_coordEquiv_symm (X := X) (v ∘ e)] at h₂

omit [DefinableField L K] [DefinableCoord L K X] [PlotSpace L K X] [DefinableCoord L K Y]
  [PlotSpace L K Y] in
/-- Every nonempty open set has a point `y` such that a given point `a` that is generic over `D` is
generic over `D` and `y` as well. -/
theorem IsGen.exists_isGen_union (hK : IsBig L K κ) (hD : #D < κ) (ha : IsGen L D a) {U : Set Y}
    (hU : IsOpen U) (hne : U.Nonempty) : ∃ y ∈ U, IsGen L (D ∪ crd y) a := by
  obtain ⟨y, hy, hgen⟩ := hK.exists_isGen (hK.mk_union_lt hD (hK.mk_crd_lt a)) hU hne
  exact ⟨y, hy, (isGen_prod_iff.1 (isGen_prod_comm.1 (isGen_prod_iff.2 ⟨ha, hgen⟩))).2⟩

omit [DefinableField L K] [DefinableCoord L K X] [PlotSpace L K X] in
/-- Every interval around `t` contains a smaller interval `(c, e)` around `t` such that a given
point `a` that is generic over `D` is generic over `D` and the endpoints `c`, `e` as well. -/
theorem IsGen.exists_Ioo (hK : IsBig L K κ) (hD : #D < κ) (ha : IsGen L D a) {c₀ t e₀ : K}
    (hc₀ : c₀ < t) (he₀ : t < e₀) :
    ∃ c e, (c₀ < c ∧ c < t ∧ t < e ∧ e < e₀) ∧ IsGen L (D ∪ {c, e}) a := by
  obtain ⟨⟨c, e⟩, h, hgen⟩ := ha.exists_isGen_union hK hD
    (U := {p : K × K | c₀ < p.1 ∧ p.1 < t ∧ t < p.2 ∧ p.2 < e₀})
    ((isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        ((isOpen_lt continuous_const continuous_snd).inter
          (isOpen_lt continuous_snd continuous_const))))
    (by
      obtain ⟨c, hc⟩ := exists_between hc₀
      obtain ⟨e, he⟩ := exists_between he₀
      exact ⟨(c, e), hc.1, hc.2, he.1, he.2⟩)
  rw [crd_prodMk, crd_self, crd_self, singleton_union] at hgen
  exact ⟨c, e, h, hgen⟩

/-! ### Definable conditions at generic points -/

/-- A condition on elements of `K` that is definable over `D` and holds at an element that is not
definable over `D` holds near this element. Here the structure `K` need not be saturated. -/
theorem eventually_of_notMem_dcl {L : Language.{u, v}} {K : Type w} [LinearOrder K]
    [TopologicalSpace K] [OrderTopology K] [L.IsOrdered] [L.Structure K] [L.OrderedStructure K]
    [L.IsOMinimal K] {D : Set K} {P : K → Prop} (hP : L.DefinableOver D P) {t : K}
    (ht : t ∉ L.dcl K D) (h : P t) : ∀ᶠ s in 𝓝 t, P s := by
  have hS : D.Definable₁ L {s | P s} := definableOver_iff_definable₁.1 hP
  by_contra hn
  refine ht (definable₁_singleton_of_finite_definable₁ hS.finite_sdiff_interior
    (hS.sdiff (definable₁_interior hS)) ⟨h, fun h' => hn ?_⟩)
  exact mem_interior_iff_mem_nhds.1 h'

omit [DefinableField L K] in
/-- A condition that is definable over `D` and holds at a point that is generic over `D` holds near
this point. -/
theorem IsGen.eventually (hK : IsBig L K κ) (hD : #D < κ) (ha : IsGen L D a) {P : X → Prop}
    (hP : L.DefinableOver D P) (h : P a) : ∀ᶠ x in 𝓝 a, P x := by
  -- induction on the number of the coordinates
  have h₁ : ∀ (n : ℕ) {D : Set K}, #D < κ → ∀ {a : Fin n → K}, IsGen L D a →
      ∀ {P : (Fin n → K) → Prop}, L.DefinableOver D P → P a → ∀ᶠ x in 𝓝 a, P x := by
    intro n
    induction n with
    | zero =>
      intro D _ a _ P _ h
      exact .of_forall fun x => by rwa [Subsingleton.elim x a]
    | succ n ih =>
      intro D hD a ha P hP h
      let a' : Fin n → K := Fin.tail a
      let t := a 0
      have hcons : (Fin.cons t a' : Fin (n + 1) → K) = a := Fin.cons_self_tail a
      have hgen : IsGen L D (a', t) := isGen_cons_iff.1 (hcons.symm ▸ ha)
      -- the condition holds for `(a', s)` if `s` belongs to an interval `(c₀, e₀)` around `t`
      have h₂ : ∀ᶠ s in 𝓝 t, P (Matrix.vecCons s a') := by
        refine eventually_of_notMem_dcl (D := D ∪ crd a') ?_
          (isGen_self_iff.1 (isGen_prod_iff.1 hgen).2) (by
            change P (Fin.cons t a')
            rwa [hcons])
        have hP' := hP.mono (subset_union_left (t := crd a'))
        have ha' : ∀ i, a' i ∈ L.dcl K (D ∪ crd a') :=
          coord_mem_dcl (L := L) (K := K) (D := D) a'
        fun_prop (disch := assumption)
      obtain ⟨c₀, e₀, ⟨hc₀, he₀⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 h₂
      -- choose `c < t < e` in this interval such that `a'` is generic over `D`, `c`, `e`
      obtain ⟨c, e, ⟨hc₁, hc₂, he₁, he₂⟩, hgen'⟩ := hgen.exists_Ioo hK hD hc₀ he₀
      have hc : c ∈ L.dcl K (D ∪ {c, e}) := (L.dcl K).le_closure _ (by simp)
      have he : e ∈ L.dcl K (D ∪ {c, e}) := (L.dcl K).le_closure _ (by simp)
      have h₃ := ih (hK.mk_union_lt hD (hK.mk_lt_of_finite (toFinite _))) (isGen_prod_iff.1 hgen').1
        (P := fun x => ∀ s : K, c < s → s < e → P (Matrix.vecCons s x)) (by
          have hP' := hP.mono (subset_union_left (t := {c, e}))
          fun_prop (disch := assumption))
        fun s hs hs' => hsub ⟨hc₁.trans hs, hs'.trans he₂⟩
      -- so the condition holds near `(a', t)`
      have h₄ := h₃.prod_mk (Ioo_mem_nhds hc₂ he₁)
      rw [← nhds_prod_eq] at h₄
      have h₅ : Continuous fun x : Fin (n + 1) → K => (Fin.tail x, x 0) :=
        (continuous_pi fun i => continuous_apply i.succ).prodMk (continuous_apply 0)
      filter_upwards [(h₅.tendsto a).eventually h₄] with x hx
      have h₆ := hx.1 (x 0) hx.2.1 hx.2.2
      rwa [show Matrix.vecCons (x 0) (Fin.tail x) = x from Fin.cons_self_tail x] at h₆
  let e := Fintype.equivFin (Idx K X)
  have h₂ : IsGen L D (coord K a ∘ e.symm) :=
    IsGen.comp_injective (v := coord K a) ha e.symm.injective
  have h₃ := h₁ _ hD h₂ (P := fun v => P ((coordEquiv K X).symm fun i => v (e i)))
    (hP.comp ((DefinableCoord.symm.mono (empty_subset D)).comp
      (.pi fun i => DefinableOver.apply (e i))))
    (by simpa using h)
  have h₄ : Continuous fun x : X => coord K x ∘ e.symm :=
    continuous_pi fun i => (continuous_apply (e.symm i)).comp continuous_coord
  filter_upwards [(h₄.tendsto a).eventually h₃] with x hx
  simpa using hx

omit [DefinableField L K] [DefinableCoord L K X] [PlotSpace L K X] in
/-- Every neighbourhood of a point `y` contains a neighbourhood of `y` that is definable over a set
`D'` such that a given point `a` that is generic over `D` is generic over `D'` as well. -/
theorem IsGen.exists_definable_nhds (hK : IsBig L K κ) (hD : #D < κ) (ha : IsGen L D a) (y : Y)
    {N : Set Y} (hN : N ∈ 𝓝 y) :
    ∃ D' ⊇ D, #D' < κ ∧ IsGen L D' a ∧ ∃ Q ∈ 𝓝 y, Q ⊆ N ∧ L.IsDefinableSetOver D' Q := by
  obtain ⟨δ, hδ, hδN⟩ := (mem_nhds_iff_exists_box (K := K)).1 hN
  -- choose the endpoints `c i < y i < e i` of the sides of a box
  obtain ⟨⟨c, e⟩, hce, hgen⟩ := ha.exists_isGen_union hK hD
    (U := {p : (Idx K Y → K) × (Idx K Y → K) | ∀ i, (coord K y i - δ < p.1 i ∧
      p.1 i < coord K y i) ∧ coord K y i < p.2 i ∧ p.2 i < coord K y i + δ})
    (by
      have h₁ : ∀ i, Continuous fun p : (Idx K Y → K) × (Idx K Y → K) => p.1 i := fun i =>
        (continuous_apply i).comp continuous_fst
      have h₂ : ∀ i, Continuous fun p : (Idx K Y → K) × (Idx K Y → K) => p.2 i := fun i =>
        (continuous_apply i).comp continuous_snd
      simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun i =>
        ((isOpen_lt continuous_const (h₁ i)).inter (isOpen_lt (h₁ i) continuous_const)).inter
          ((isOpen_lt continuous_const (h₂ i)).inter (isOpen_lt (h₂ i) continuous_const)))
    ⟨(fun i => coord K y i - δ / 2, fun i => coord K y i + δ / 2), fun i => by
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith⟩
  have hce' := coord_mem_dcl (L := L) (D := D) (c, e)
  have hc : ∀ i, c i ∈ L.dcl K (D ∪ crd (c, e)) := fun i => hce' (Sum.inl i)
  have he : ∀ i, e i ∈ L.dcl K (D ∪ crd (c, e)) := fun i => hce' (Sum.inr i)
  refine ⟨D ∪ crd (c, e), subset_union_left, hK.mk_union_lt hD (hK.mk_crd_lt _), hgen,
    {z | ∀ i, c i < coord K z i ∧ coord K z i < e i}, ?_, fun z hz => hδN z fun i => ?_, ?_⟩
  · refine eventually_all.2 fun i => ?_
    have h₁ : Continuous fun z : Y => coord K z i := (continuous_apply i).comp continuous_coord
    exact (h₁.tendsto y).eventually (Ioo_mem_nhds (hce i).1.2 (hce i).2.1)
  · rw [coord_sub, Pi.sub_apply, abs_sub_lt_iff]
    constructor <;> linarith [(hz i).1, (hz i).2, (hce i).1.1, (hce i).2.2]
  · have h₁ : L.DefinableOver (D ∪ crd (c, e)) fun z : Y => coord K z := DefinableOver.id.coord
    change L.DefinableOver _ fun z : Y => ∀ i, c i < coord K z i ∧ coord K z i < e i
    fun_prop (disch := first | apply hc | apply he)

/-! ### Definable topological conditions -/

omit [L.IsOMinimal K] in
attribute [local fun_prop] DefinableOver.forall_point in
/-- Continuity of `F z` at the point `f z` is a definable condition on `z`. -/
theorem DefinableOver.continuousAt {Z : Type*} [PlotSpace L K Z] {F : Z → X → Y} {f : Z → X}
    (hF : L.DefinableOver D fun p : Z × X => F p.1 p.2) (hf : L.DefinableOver D f) :
    L.DefinableOver D fun z => ContinuousAt (F z) (f z) := by
  simp only [continuousAt_iff_box (K := K), coord_sub, Pi.sub_apply]
  fun_prop

/-! ### Functions of one variable near `0` -/

omit [L.IsOrdered] [L.Structure K] [L.OrderedStructure K] [L.IsOMinimal K] [DefinableField L K] in
/-- A condition holds for all small positive `ε` if and only if it holds on an interval
`(0, η)`. -/
theorem eventually_nhdsGT_zero_iff {P : K → Prop} :
    (∀ᶠ ε in 𝓝[>] (0 : K), P ε) ↔ ∃ η : K, 0 < η ∧ ∀ ε : K, 0 < ε → ε < η → P ε := by
  rw [(nhdsGT_basis (0 : K)).eventually_iff]
  exact exists_congr fun η => and_congr_right fun _ =>
    ⟨fun h ε h₁ h₂ => h ⟨h₁, h₂⟩, fun h ε hε => h ε hε.1 hε.2⟩

omit [L.IsOMinimal K] in
/-- The condition that something holds for all small positive `ε` is definable. -/
theorem DefinableOver.eventually_nhdsGT {Z : Type*} [PlotSpace L K Z] {P : Z → K → Prop}
    (hP : L.DefinableOver D fun p : Z × K => P p.1 p.2) :
    L.DefinableOver D fun z => ∀ᶠ ε in 𝓝[>] (0 : K), P z ε := by
  simp only [eventually_nhdsGT_zero_iff]
  fun_prop

omit [DefinableField L K] in
/-- A definable condition holds for all small positive `ε`, or its negation does. -/
theorem eventually_or_eventually_not {P : K → Prop} (hP : L.DefinableOver (univ : Set K) P) :
    (∀ᶠ ε in 𝓝[>] (0 : K), P ε) ∨ ∀ᶠ ε in 𝓝[>] (0 : K), ¬ P ε := by
  by_contra! h
  -- `0` belongs to the closure of the set of all positive `ε` with the property `P`
  have h₀ : (0 : K) ∈ L.dcl K Set.univ := (L.dcl K).le_closure _ (mem_univ 0)
  have hdef : L.DefinableOver (Set.univ : Set K) fun ε : K => 0 < ε ∧ P ε := by
    fun_prop (disch := assumption)
  have hS := (definableOver_iff_definable₁.1 hdef).isFiniteUnionOfPointsAndIntervals
  have hcl : (0 : K) ∈ closure {ε : K | 0 < ε ∧ P ε} \ {ε : K | 0 < ε ∧ P ε} := by
    refine ⟨mem_closure_iff_frequently.2 ?_, fun h => lt_irrefl _ h.1⟩
    have h₁ := h.2.and_eventually (self_mem_nhdsWithin : Ioi (0 : K) ∈ 𝓝[>] 0)
    exact (h₁.mono fun ε hε => ⟨hε.2, hε.1⟩).filter_mono nhdsWithin_le_nhds
  rcases exists_Ioo_subset_of_mem_closure_sdiff hS hcl with ⟨u, hu, hsub⟩ | ⟨v, hv, hsub⟩
  · obtain ⟨s, hs⟩ := exists_between hu
    exact lt_asymm hs.2 (hsub hs).1
  · exact h.1 (mem_of_superset (Ioo_mem_nhdsGT hv) fun ε hε h' => h' (hsub hε).2)

/-- A definable function that is bounded for small positive `ε` has a limit for `ε → 0+`. -/
theorem exists_tendsto_of_bounded {g : K → K} (hg : L.DefinableOver (univ : Set K) g) {C : K}
    (hC : ∀ᶠ ε in 𝓝[>] (0 : K), |g ε| ≤ C) : ∃ l, Tendsto g (𝓝[>] 0) (𝓝 l) := by
  -- the limit is the supremum of all `b` with `b < g ε` for all small `ε`
  let B : Set K := {b | ∀ᶠ ε in 𝓝[>] (0 : K), b < g ε}
  have hB : (Set.univ : Set K).Definable₁ L B := by
    refine definableOver_iff_definable₁.1 ?_
    exact DefinableOver.eventually_nhdsGT (P := fun b ε => b < g ε) (by fun_prop)
  obtain ⟨l, hl⟩ := exists_isLUB_of_definable₁ hB
    ⟨-C - 1, hC.mono fun ε hε => by linarith [(abs_le.1 hε).1]⟩
    ⟨C, fun b hb => by
      obtain ⟨ε, hε, hε'⟩ := ((show ∀ᶠ ε in 𝓝[>] (0 : K), b < g ε from hb).and hC).exists
      linarith [(abs_le.1 hε').2]⟩
  refine ⟨l, tendsto_order.2 ⟨fun b hb => ?_, fun c hc => ?_⟩⟩
  · obtain ⟨b', hb', hbb'⟩ := (lt_isLUB_iff hl).1 hb
    exact (show ∀ᶠ ε in 𝓝[>] (0 : K), b' < g ε from hb').mono fun ε hε => hbb'.trans hε
  · obtain ⟨c', hc', hc''⟩ := exists_between hc
    have hcd : c' ∈ L.dcl K Set.univ := (L.dcl K).le_closure _ (mem_univ c')
    rcases eventually_or_eventually_not (L := L) (P := fun ε => c' < g ε)
      (by fun_prop (disch := assumption)) with h | h
    · exact ((hl.1 h).not_gt hc').elim
    · exact h.mono fun ε hε => (not_lt.1 hε).trans_lt hc''

end FirstOrder.Language
