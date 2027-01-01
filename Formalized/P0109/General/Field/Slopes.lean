module

public import Formalized.P0109.General.Field.ConvexFun
public import Formalized.P0109.General.Field.EndGerms
public import Formalized.P0109.General.Field.OrderedQuotient
import Formalized.Common.FieldSort
import Formalized.P0109.General.Field.ChartInterval
import Formalized.P0109.General.Field.IntervalLemmas
import Formalized.P0109.General.Field.SlopeDifferences
import Mathlib.Topology.Algebra.Group.Order

/-!
# A function that is not linear, and its slopes

Let `V` be an ordered abelian group with a chart, and let `h` be a definable, continuous and
strictly increasing function on an interval `J` of `V`. The germ at the right of `0` of the function
`slope h a y = h (a + y) - h a` replaces the derivative of `h` at `a`. Suppose that
`slope h a < slope h b` for `a < b` (`IntervalChart.IsConvexFun`). A germ is small if it is smaller
than all differences of slopes (`IntervalChart.IsSmall`).

* `IsConvexFun.exists_sub_le_sub`: for `c < d` and every `a` there is `b > a` such that the
  difference of the slopes at `b` and `a` is at most the difference of the slopes at `d` and `c`. So
  the slopes satisfy the conditions for a family of letters (`IsLetterFamily`).
* `IsConvexFun.eq_of_small_increments`: the mean value theorem. A function whose increments are
  small is constant.
* For `p < p'` let `θ = shift h p p'` be the substitution with `slope h p' ∘ θ = slope h p`. The
  composition with `θ` acts on the differences of slopes. This action is not trivial: for some `p`,
  `p'` and `c < d` in given intervals, the germ `slopeSub h c d ∘ θ` is not small
  (`IsConvexFun.exists_not_isSmall_comp_shift`), and it differs from `slopeSub h c d` by a germ that
  is not small (`IsConvexFun.exists_not_isSmall_sub_comp_shift`).

In the file `SlopeGroup` the slopes are the chart of an ordered abelian group, the substitutions are
endomorphisms of this group, and the last two theorems show that there are infinitely many of them.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set Filter Topology

universe u v w

namespace P0109.General

variable {L : Language.{u, v}} {M : Type w} [LinearOrder M] [DenselyOrdered M] [L.IsOrdered]
  [L.Structure M] [L.OrderedStructure M] [L.IsOMinimal M] {V : Type w} [AddCommGroup V]
  [LinearOrder V] [IsOrderedAddMonoid V] [TopologicalSpace V] [OrderTopology V]

namespace IntervalChart

variable {κ : IntervalChart L M V} {lo hi : M} {h : V → V}

/-! ### Differences of slopes are not separated -/

/-- After the interval has been made smaller, the differences of two slopes are not separated: for
all `a` and `c < d` there are `b > a` and `b' < a` such that the differences of the slopes at `b`
and `a`, and at `a` and `b'`, are at most the difference of the slopes at `d` and `c`. -/
theorem IsConvexFun.exists_sub_le_sub [NoMinOrder M] [NoMaxOrder M]
    (hh : κ.IsConvexFun lo hi h) :
    ∃ lo' hi', lo ≤ lo' ∧ lo' < hi' ∧ hi' ≤ hi ∧
      ∀ a ∈ κ.toFun '' Ioo lo' hi', ∀ c ∈ κ.toFun '' Ioo lo' hi', ∀ d ∈ κ.toFun '' Ioo lo' hi',
        c < d → (∃ b ∈ κ.toFun '' Ioo lo' hi', a < b ∧
          ∀ᶠ y in 𝓝[>] (0 : V), slopeSub h a b y ≤ slopeSub h c d y) ∧
        ∃ b ∈ κ.toFun '' Ioo lo' hi', b < a ∧
          ∀ᶠ y in 𝓝[>] (0 : V), slopeSub h b a y ≤ slopeSub h c d y := by
  let := κ.plotSpace
  have := κ.definableOrderedAdd
  have hκ := κ.definableOver_toFun
  have hlt : ∀ {a b}, a ∈ Ioo lo hi → b ∈ Ioo lo hi → (κ.toFun a < κ.toFun b ↔ a < b) :=
    fun ha hb => κ.strictMonoOn.lt_iff_lt (hh.subset_source ha) (hh.subset_source hb)
  have hIoo : L.DefinableOver (univ : Set M) fun m : M => m ∈ Ioo lo hi :=
    isDefinableSetOver_Ioo lo hi
  -- the differences of slopes increase with the interval
  have hle : ∀ c ∈ Ioo lo hi, ∀ d ∈ Ioo lo hi, ∀ c' d', c ≤ c' → c' < d' → d' ≤ d →
      ∀ᶠ y in 𝓝[>] (0 : V), slopeSub h (κ.toFun c') (κ.toFun d') y ≤
        slopeSub h (κ.toFun c) (κ.toFun d) y := by
    intro c hc d hd c' d' hcc' hcd' hdd'
    have hc' : c' ∈ Ioo lo hi := ⟨hc.1.trans_le hcc', hcd'.trans (hdd'.trans_lt hd.2)⟩
    have hd' : d' ∈ Ioo lo hi := ⟨hc'.1.trans hcd', hdd'.trans_lt hd.2⟩
    filter_upwards [hh.eventually_slope_le ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
      ((κ.strictMonoOn.le_iff_le (hh.subset_source hc) (hh.subset_source hc')).2 hcc'),
      hh.eventually_slope_le ⟨d', hd', rfl⟩ ⟨d, hd, rfl⟩
        ((κ.strictMonoOn.le_iff_le (hh.subset_source hd') (hh.subset_source hd)).2 hdd')]
      with y h₁ h₂
    exact _root_.sub_le_sub h₂ h₁
  -- the comparison of two differences is definable
  have hdef : ∀ {X : Type w} [PlotSpace L M X] {a b c d : X → M},
      L.DefinableOver (univ : Set M) a → L.DefinableOver (univ : Set M) b →
        L.DefinableOver (univ : Set M) c → L.DefinableOver (univ : Set M) d →
          L.DefinableOver (univ : Set M) fun x => ∀ᶠ y in 𝓝[>] (0 : V),
            slopeSub h (κ.toFun (c x)) (κ.toFun (d x)) y <
              slopeSub h (κ.toFun (a x)) (κ.toFun (b x)) y := fun ha hb hc hd =>
    κ.definableOver_eventually_nhdsGT ((hh.definableOver_slopeSub (hκ.comp hc)
      (hκ.comp hd)).lt_ordered (hh.definableOver_slopeSub (hκ.comp ha) (hκ.comp hb)))
  have hor : ∀ a b c d : M, (¬ ∀ᶠ y in 𝓝[>] (0 : V), slopeSub h (κ.toFun c) (κ.toFun d) y <
      slopeSub h (κ.toFun a) (κ.toFun b) y) → ∀ᶠ y in 𝓝[>] (0 : V),
        slopeSub h (κ.toFun a) (κ.toFun b) y ≤ slopeSub h (κ.toFun c) (κ.toFun d) y := by
    intro a b c d h₁
    exact ((κ.eventually_nhdsGT_or ((hh.definableOver_slopeSub' c d).lt_ordered
      (hh.definableOver_slopeSub' a b))).resolve_left h₁).mono fun y hy => not_lt.1 hy
  -- the first part holds on a smaller interval
  obtain ⟨lo₁, hi₁, hlo₁, hlt₁, hhi₁, h₁⟩ := exists_interval_forall_not (L := L)
    (Q := fun a c d => ∀ b, b ∈ Ioo lo hi → a < b → ∀ᶠ y in 𝓝[>] (0 : V),
      slopeSub h (κ.toFun c) (κ.toFun d) y < slopeSub h (κ.toFun a) (κ.toFun b) y)
    (.forall_elem (P := fun (p : M × M × M) b => b ∈ Ioo lo hi → p.1 < b → ∀ᶠ y in 𝓝[>] (0 : V),
      slopeSub h (κ.toFun p.2.1) (κ.toFun p.2.2) y < slopeSub h (κ.toFun p.1) (κ.toFun b) y)
      (.imp (hIoo.comp .snd) (.imp (.lt (.comp .fst .fst) .snd) (hdef (.comp .fst .fst) .snd
        (.comp .fst (.comp .snd .fst)) (.comp .snd (.comp .snd .fst)))))) hh.lt
    (fun a ha c hc d hd h₁ c' d' hcc' hcd' hdd' b hb hab =>
      ((hle c hc d hd c' d' hcc' hcd' hdd').and (h₁ b hb hab)).mono fun y hy => hy.1.trans_lt hy.2)
    fun A C D hA hC hD hAJ hCJ hDJ hCD => by
      obtain ⟨a, ha, b, hb, hab, c, hc, d, hd, h₁⟩ :=
        hh.exists_not_slopeSub_lt hA hC hD hAJ hCJ hDJ hCD
      exact ⟨a, ha, c, hc, d, hd, fun h₂ => h₁ (h₂ b (hAJ hb) hab)⟩
  -- the second part
  have hsub₁ : Ioo lo₁ hi₁ ⊆ Ioo lo hi := Ioo_subset_Ioo hlo₁ hhi₁
  obtain ⟨lo₂, hi₂, hlo₂, hlt₂, hhi₂, h₂⟩ := exists_interval_forall_not (L := L)
    (Q := fun a c d => ∀ b, b ∈ Ioo lo hi → b < a → ∀ᶠ y in 𝓝[>] (0 : V),
      slopeSub h (κ.toFun c) (κ.toFun d) y < slopeSub h (κ.toFun b) (κ.toFun a) y)
    (.forall_elem (P := fun (p : M × M × M) b => b ∈ Ioo lo hi → b < p.1 → ∀ᶠ y in 𝓝[>] (0 : V),
      slopeSub h (κ.toFun p.2.1) (κ.toFun p.2.2) y < slopeSub h (κ.toFun b) (κ.toFun p.1) y)
      (.imp (hIoo.comp .snd) (.imp (.lt .snd (.comp .fst .fst)) (hdef .snd (.comp .fst .fst)
        (.comp .fst (.comp .snd .fst)) (.comp .snd (.comp .snd .fst)))))) hlt₁
    (fun a ha c hc d hd h₁ c' d' hcc' hcd' hdd' b hb hab =>
      ((hle c (hsub₁ hc) d (hsub₁ hd) c' d' hcc' hcd' hdd').and (h₁ b hb hab)).mono
        fun y hy => hy.1.trans_lt hy.2)
    fun A C D hA hC hD hAJ hCJ hDJ hCD => by
      obtain ⟨a, ha, b, hb, hab, c, hc, d, hd, h₁⟩ := hh.exists_not_slopeSub_lt hA hC hD
        (hAJ.trans hsub₁) (hCJ.trans hsub₁) (hDJ.trans hsub₁) hCD
      exact ⟨b, hb, c, hc, d, hd, fun h₂ => h₁ (h₂ a (hsub₁ (hAJ ha)) hab)⟩
  have hsub₂ : Ioo lo₂ hi₂ ⊆ Ioo lo₁ hi₁ := Ioo_subset_Ioo hlo₂ hhi₂
  refine ⟨lo₂, hi₂, hlo₁.trans hlo₂, hlt₂, hhi₂.trans hhi₁, ?_⟩
  rintro - ⟨a, ha, rfl⟩ - ⟨c, hc, rfl⟩ - ⟨d, hd, rfl⟩ hcd
  have ha' := hsub₁ (hsub₂ ha)
  have hc' := hsub₁ (hsub₂ hc)
  have hd' := hsub₁ (hsub₂ hd)
  replace hcd := (hlt hc' hd').1 hcd
  constructor
  · have h₃ := h₁ a (hsub₂ ha) c hc' d hd' hcd
    simp only [not_forall] at h₃
    obtain ⟨b, hb, hab, h₄⟩ := h₃
    obtain ⟨b', hb', hb''⟩ := exists_between (lt_min hab ha.2)
    have hb₁ : b' ∈ Ioo lo₂ hi₂ := ⟨ha.1.trans hb', hb''.trans_le (min_le_right _ _)⟩
    refine ⟨_, ⟨b', hb₁, rfl⟩, (hlt ha' (hsub₁ (hsub₂ hb₁))).2 hb', ?_⟩
    exact ((hle a ha' b hb a b' le_rfl hb' (hb''.trans_le (min_le_left _ _)).le).and
      (hor a b c d h₄)).mono fun y hy => hy.1.trans hy.2
  · have h₃ := h₂ a ha c (hsub₂ hc) d (hsub₂ hd) hcd
    simp only [not_forall] at h₃
    obtain ⟨b, hb, hab, h₄⟩ := h₃
    obtain ⟨b', hb', hb''⟩ := exists_between (max_lt hab ha.1)
    have hb₁ : b' ∈ Ioo lo₂ hi₂ := ⟨(le_max_right _ _).trans_lt hb', hb''.trans ha.2⟩
    refine ⟨_, ⟨b', hb₁, rfl⟩, (hlt (hsub₁ (hsub₂ hb₁)) ha').2 hb'', ?_⟩
    exact ((hle b hb a ha' b' a ((le_max_left _ _).trans_lt hb').le hb'' le_rfl).and
      (hor b a c d h₄)).mono fun y hy => hy.1.trans hy.2

/-! ### The mean value theorem -/

/-- **Mean value theorem.** Let `k` be a definable continuous function on `[0, x₀]` whose
increments to the right of every point are small. Then `k` is constant. -/
theorem IsConvexFun.eq_of_small_increments (hh : κ.IsConvexFun lo hi h) {k : V → V}
    (hk : letI := κ.plotSpace; L.DefinableOver (univ : Set M) k) {x₀ a : V} (hx₀ : 0 < x₀)
    (ha : a ∈ κ.toFun '' Ioo lo hi) (hax : a + x₀ ∈ κ.toFun '' Ioo lo hi)
    (hcont : ContinuousOn k (Icc 0 x₀))
    (hsmall : ∀ x ∈ Ico 0 x₀, IsSmall h (κ.toFun '' Ioo lo hi) fun y => k (x + y) - k x) :
    k x₀ = k 0 := by
  let := κ.plotSpace
  have := κ.definableOrderedAdd
  have key : ∀ᶠ b in 𝓝[>] a, ∀ x ∈ Ico 0 x₀, ∀ᶠ y in 𝓝[>] (0 : V),
      |k (x + y) - k x| < slopeSub h (a + x) (b + x) y := by
    filter_upwards [hh.eventually_nhdsGT_mem ha hax] with b hb x hx
    have hmem : ∀ {p}, p ∈ κ.toFun '' Ioo lo hi → p + x₀ ∈ κ.toFun '' Ioo lo hi →
        p + x ∈ κ.toFun '' Ioo lo hi := fun {p} hp hp' =>
      hh.ordConnected.out hp hp' ⟨le_add_of_nonneg_right hx.1, add_le_add_right hx.2.le p⟩
    exact hsmall x hx _ (hmem ha hax) _ (hmem hb.2.1 hb.2.2) (add_lt_add_left hb.1 x)
  refine le_antisymm (hh.le_of_increments_lt hk hx₀ ha hax hcont (key.mono fun b hb x hx =>
    (hb x hx).mono fun y hy => (le_abs_self _).trans_lt hy)) (neg_le_neg_iff.1 ?_)
  refine hh.le_of_increments_lt (k := fun x => -k x) hk.neg_ordered hx₀ ha hax hcont.neg
    (key.mono fun b hb x hx => (hb x hx).mono fun y hy => ?_)
  rw [neg_sub_neg, ← neg_sub]
  exact (neg_le_abs _).trans_lt hy

/-! ### The action of the substitutions on the slopes -/

/-- **The substitutions do not kill the slopes.** Let `P`, `P'` and `C` be intervals. For some `p`
in `P`, `p'` in `P'` and `c < d` in `C`, the difference of the slopes at `d` and `c` does not become
small by the substitution `shift h p p'`. -/
theorem IsConvexFun.exists_not_isSmall_comp_shift (hh : κ.IsConvexFun lo hi h) {P P' C : Set M}
    (hP : IsInterval P) (hP' : IsInterval P') (hC : IsInterval C) (hPJ : P ⊆ Ioo lo hi)
    (hPJ' : P' ⊆ Ioo lo hi) (hCJ : C ⊆ Ioo lo hi) (hlt : ∀ p ∈ P, ∀ p' ∈ P', p < p') :
    ∃ p ∈ P, ∃ p' ∈ P', ∃ c ∈ C, ∃ d ∈ C, c < d ∧
      ¬ IsSmall h (κ.toFun '' Ioo lo hi) fun y => slopeSub h (κ.toFun c) (κ.toFun d)
        (shift h (κ.toFun '' Ioo lo hi) (κ.toFun p) (κ.toFun p') y) := by
  by_contra! hcon
  let := κ.plotSpace
  have := κ.definableOrderedAdd
  have hκ : ∀ {a b}, a ∈ Ioo lo hi → b ∈ Ioo lo hi → a < b → κ.toFun a < κ.toFun b :=
    fun ha hb => κ.strictMonoOn (hh.subset_source ha) (hh.subset_source hb)
  obtain ⟨p, hp⟩ := hP.nonempty
  obtain ⟨q, hq⟩ := hP'.nonempty
  obtain ⟨c₁, c₂, rfl, hhC⟩ := hh.exists_restrict hC hCJ
  obtain ⟨c, hc, hc'⟩ := exists_between hhC.lt
  obtain ⟨d, hd, hd'⟩ := exists_between hc'
  have hcC : κ.toFun c ∈ κ.toFun '' Ioo c₁ c₂ := ⟨c, ⟨hc, hc'⟩, rfl⟩
  have hdC : κ.toFun d ∈ κ.toFun '' Ioo c₁ c₂ := ⟨d, ⟨hc.trans hd, hd'⟩, rfl⟩
  have hcd : κ.toFun c < κ.toFun d := hκ (hCJ ⟨hc, hc'⟩) (hCJ ⟨hc.trans hd, hd'⟩) hd
  obtain ⟨p₁, p₂, rfl, hhP⟩ := hh.exists_restrict hP hPJ
  obtain ⟨q₁, q₂, rfl, hhP'⟩ := hh.exists_restrict hP' hPJ'
  have hpJ := image_mono (f := κ.toFun) hPJ ⟨p, hp, rfl⟩
  have hqJ := image_mono (f := κ.toFun) hPJ' ⟨q, hq, rfl⟩
  have hsubC := image_mono (f := κ.toFun) hCJ
  -- the function `T` near `p`
  have hW : ∀ {m : M}, κ.toFun m ∈ κ.toFun '' Ioo c₁ c₂ →
      ∀ᶠ u in 𝓝 (κ.toFun q), κ.toFun m + (u - κ.toFun q) ∈ κ.toFun '' Ioo c₁ c₂ := fun {m} hm => by
    have h₁ : ContinuousAt (fun u => κ.toFun m + (u - κ.toFun q)) (κ.toFun q) :=
      (continuous_const.add (continuous_id.sub continuous_const)).continuousAt
    refine h₁.eventually (hhC.isOpen.mem_nhds ?_)
    beta_reduce
    rwa [sub_self, add_zero]
  obtain ⟨T, ε, hε, hTdef, hTp, hT⟩ := hh.exists_translate hpJ hqJ
    (hhP.isOpen.mem_nhds ⟨p, hp, rfl⟩) (inter_mem (hhP'.isOpen.mem_nhds ⟨q, hq, rfl⟩)
      (inter_mem (hW hcC) (hW hdC)))
  have hrange : ∀ {x}, x ∈ Icc 0 ε → κ.toFun p + x ∈ Icc (κ.toFun p - ε) (κ.toFun p + ε) :=
    fun {x} hx => ⟨(sub_le_self _ hε.le).trans (le_add_of_nonneg_right hx.1),
      add_le_add_right hx.2 _⟩
  -- the increments of the function `k` are small
  let k : V → V := fun x => h (κ.toFun d + (T (κ.toFun p + x) - κ.toFun q)) -
    h (κ.toFun c + (T (κ.toFun p + x) - κ.toFun q))
  have hconst : ∀ {v}, v ∈ κ.toFun '' Ioo lo hi → L.DefinableOver (univ : Set M) fun _ : V => v :=
    fun hv => κ.definableOver_const (hh.subset_target hv)
  have hkdef : L.DefinableOver (univ : Set M) k := by
    have h₁ : ∀ {v}, v ∈ κ.toFun '' Ioo lo hi →
        L.DefinableOver (univ : Set M) fun x => h (v + (T (κ.toFun p + x) - κ.toFun q)) :=
      fun hv => hh.definable.comp ((hconst hv).add_ordered ((hTdef.comp
        ((hconst hpJ).add_ordered .id)).sub_ordered (hconst hqJ)))
    exact (h₁ (hsubC hdC)).sub_ordered (h₁ (hsubC hcC))
  have hkcont : ContinuousOn k (Icc 0 ε) := fun x hx => by
    obtain ⟨-, ⟨⟨-, h₁, h₂⟩, -⟩, -, h₃, -⟩ := hT _ (hrange hx)
    have h₄ : ∀ {m : M}, κ.toFun m + (T (κ.toFun p + x) - κ.toFun q) ∈ κ.toFun '' Ioo c₁ c₂ →
        ContinuousAt (fun x => h (κ.toFun m + (T (κ.toFun p + x) - κ.toFun q))) x := fun {m} hm =>
      ContinuousAt.comp (g := h) (f := fun x => κ.toFun m + (T (κ.toFun p + x) - κ.toFun q))
        (hh.continuousOn.continuousAt (hh.isOpen.mem_nhds (hsubC hm)))
        (continuousAt_const.add ((ContinuousAt.comp (g := T) (f := fun x => κ.toFun p + x) h₃
          (continuous_const.add continuous_id).continuousAt).sub continuousAt_const))
    exact ((h₄ h₂).sub (h₄ h₁)).continuousWithinAt
  have hk := hh.eq_of_small_increments hkdef hε hpJ (hT _ (hrange ⟨hε.le, le_rfl⟩)).1.2 hkcont
    fun x hx => by
      obtain ⟨⟨⟨p', hp', hp₁⟩, -⟩, ⟨⟨⟨q', hq', hq₁⟩, ⟨c', hc₁, hc₂⟩, ⟨d', hd₁, hd₂⟩⟩, -⟩,
        -, -, h₁⟩ := hT _ (hrange ⟨hx.1, hx.2.le⟩)
      have hcd' : c' < d' := by
        rw [← κ.strictMonoOn.lt_iff_lt (hh.subset_source (hCJ hc₁)) (hh.subset_source (hCJ hd₁)),
          hc₂, hd₂]
        exact add_lt_add_left hcd _
      have h₂ := hcon p' hp' q' hq' c' hc₁ d' hd₁ hcd'
      rw [hp₁, hq₁, hc₂, hd₂] at h₂
      refine (congrArg (IsSmall h _) (funext fun y => ?_)).mp h₂
      have h₃ : ∀ v : V, v + (T (κ.toFun p + x) - κ.toFun q) + (T (κ.toFun p + x + y) -
          T (κ.toFun p + x)) = v + (T (κ.toFun p + x + y) - κ.toFun q) := fun v => by abel
      simp only [k]
      rw [h₁, slopeSub, slope, slope, ← add_assoc (κ.toFun p), h₃, h₃]
      abel
  -- but the function `k` is strictly increasing
  obtain ⟨⟨-, h₁⟩, ⟨⟨-, h₂, h₃⟩, h₄⟩, h₅, -⟩ := hT _ (hrange ⟨hε.le, le_rfl⟩)
  have h₆ := (hh.lt_and_sub_lt_sub hpJ h₁ hqJ h₄ (hκ (hPJ hp) (hPJ' hq) (hlt p hp q hq))
    (lt_add_of_pos_right _ hε) h₅).1
  have h₇ := hh.sub_lt_sub (hsubC hcC) (hsubC h₃) hcd (sub_pos.2 h₆)
  simp only [k, add_zero, hTp, sub_self] at hk
  exact h₇.ne hk.symm

/-- **The substitutions do not fix the slopes.** Let `P` and `C` be intervals. For some `p < p'` in
`P` and `c < d` in `C`, the substitution `shift h p p'` changes the difference of the slopes at `d`
and `c` by a germ that is not small.

The idea of the proof: suppose that this is false. Let `T` be the function with `T p = q > p` for
which `h (T v) - h v` is constant, and `θ x = T (p + x) - q`, so that `θ x < x` for `x > 0` and
`x < θ x` for `x < 0`. Let `ψ z = h (c + z + e) - h (c + z)`, a strictly increasing function. The
increments of `k x = ψ (θ x) - ψ x` are the differences of the slopes at `c + θ x + e` and `c + θ x`
minus those at `c + x + e` and `c + x`, up to small functions. If these differences of slopes do not
depend on the point, then `k` is constant, but `k x < 0 = k 0` for `x > 0`. If they increase with
the point, then `k` increases for `x < 0`, but `k x > 0` there. If they decrease, then `k` increases
for `x > 0`, but `k x < 0` there. -/
theorem IsConvexFun.exists_not_isSmall_sub_comp_shift [NoMinOrder M] [NoMaxOrder M]
    (hh : κ.IsConvexFun lo hi h) {P C : Set M} (hP : IsInterval P) (hC : IsInterval C)
    (hPJ : P ⊆ Ioo lo hi) (hCJ : C ⊆ Ioo lo hi) :
    ∃ p ∈ P, ∃ p' ∈ P, p < p' ∧ ∃ c ∈ C, ∃ d ∈ C, c < d ∧
      ¬ IsSmall h (κ.toFun '' Ioo lo hi) fun y => slopeSub h (κ.toFun c) (κ.toFun d)
        (shift h (κ.toFun '' Ioo lo hi) (κ.toFun p) (κ.toFun p') y) -
          slopeSub h (κ.toFun c) (κ.toFun d) y := by
  by_contra! hcon
  let := κ.plotSpace
  have := κ.definableOrderedAdd
  have := κ.densely
  have := κ.nontrivial
  have hlt : ∀ {s t}, s ∈ Ioo lo hi → t ∈ Ioo lo hi → (κ.toFun s < κ.toFun t ↔ s < t) :=
    fun hs ht => κ.strictMonoOn.lt_iff_lt (hh.subset_source hs) (hh.subset_source ht)
  have hsmall : ∀ u ∈ κ.toFun '' P, ∀ u' ∈ κ.toFun '' P, u < u' → ∀ v ∈ κ.toFun '' C,
      ∀ v' ∈ κ.toFun '' C, v < v' → IsSmall h (κ.toFun '' Ioo lo hi) fun y =>
        slopeSub h v v' (shift h (κ.toFun '' Ioo lo hi) u u' y) - slopeSub h v v' y := by
    rintro - ⟨s, hs, rfl⟩ - ⟨s', hs', rfl⟩ h₁ - ⟨t, ht, rfl⟩ - ⟨t', ht', rfl⟩ h₂
    exact hcon s hs s' hs' ((hlt (hPJ hs) (hPJ hs')).1 h₁) t ht t' ht'
      ((hlt (hCJ ht) (hCJ ht')).1 h₂)
  clear hcon
  -- the points `p < q` and `c`
  obtain ⟨e, he, lo', hi', hlt', hsubC, hadd, htri⟩ := hh.exists_interval_slopeSub hC hCJ
  obtain ⟨hlo', hhi'⟩ := (Ioo_subset_Ioo_iff hlt').1 (hsubC.trans hCJ)
  have hC' := hh.mono hlo' hlt' hhi'
  have hsubJ : κ.toFun '' Ioo lo' hi' ⊆ κ.toFun '' Ioo lo hi := image_mono (hsubC.trans hCJ)
  obtain ⟨c, hc⟩ : ∃ c, c ∈ κ.toFun '' Ioo lo' hi' :=
    (exists_between hlt').imp' κ.toFun fun n hn => ⟨n, hn, rfl⟩
  obtain ⟨p₁, p₂, rfl, hP'⟩ := hh.exists_restrict hP hPJ
  obtain ⟨p, hpP, q, hqP, hpq⟩ : ∃ p ∈ κ.toFun '' Ioo p₁ p₂, ∃ q ∈ κ.toFun '' Ioo p₁ p₂, p < q := by
    obtain ⟨m, hm⟩ := exists_between hP'.lt
    obtain ⟨m', hm', hm''⟩ := exists_between hm.2
    have h₁ : m' ∈ Ioo p₁ p₂ := ⟨hm.1.trans hm', hm''⟩
    exact ⟨_, ⟨m, hm, rfl⟩, _, ⟨m', h₁, rfl⟩, (hlt (hPJ hm) (hPJ h₁)).2 hm'⟩
  have hpJ := image_mono (f := κ.toFun) hPJ hpP
  have hqJ := image_mono (f := κ.toFun) hPJ hqP
  -- the function `T`; everything takes place in the right intervals
  obtain ⟨r, hpr, hrq⟩ := exists_between hpq
  have hnear : ∀ p : V, {v | c + (v - p) ∈ κ.toFun '' Ioo lo' hi'} ∈ 𝓝 p := fun p => by
    have h₁ : ContinuousAt (fun v => c + (v - p)) p :=
      (continuous_const.add (continuous_id.sub continuous_const)).continuousAt
    exact h₁.preimage_mem_nhds (hC'.isOpen.mem_nhds (by simpa using hc))
  have hnear' : {v | v - p ∈ κ.target} ∈ 𝓝 p := by
    have h₁ : ContinuousAt (fun v => v - p) p := (continuous_id.sub continuous_const).continuousAt
    refine h₁.preimage_mem_nhds ((κ.isOpen_image le_rfl le_rfl).mem_nhds ?_)
    rw [sub_self]
    exact κ.zero_mem_target
  obtain ⟨T, ε, hε, hTdef, hTp, hT⟩ := hh.exists_translate hpJ hqJ
    (inter_mem (inter_mem (hP'.isOpen.mem_nhds hpP) (Iio_mem_nhds hpr))
      (inter_mem (hnear p) hnear'))
    (inter_mem (inter_mem (hP'.isOpen.mem_nhds hqP) (Ioi_mem_nhds hrq)) (hnear q))
  let θ : V → V := fun x => T (p + x) - q
  have hθ : ∀ x, q + θ x = T (p + x) := fun x => add_sub_cancel _ _
  have hθ₀ : θ 0 = 0 := by simp only [θ, add_zero, hTp, sub_self]
  have hx : ∀ x ∈ Icc (-ε) ε, (p + x ∈ κ.toFun '' Ioo p₁ p₂ ∧ q + θ x ∈ κ.toFun '' Ioo p₁ p₂ ∧
      p + x < q + θ x) ∧ (c + x ∈ κ.toFun '' Ioo lo' hi' ∧ c + θ x ∈ κ.toFun '' Ioo lo' hi') ∧
        x ∈ κ.target := fun x hx => by
    obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃, h₄⟩, -⟩, ⟨⟨⟨h₅, h₆⟩, h₇⟩, -⟩, -⟩ := hT (p + x)
      ⟨(sub_eq_add_neg p ε).trans_le (add_le_add_right hx.1 p), add_le_add_right hx.2 p⟩
    rw [mem_ofPred_eq, add_sub_cancel_left] at h₃ h₄
    rw [hθ]
    exact ⟨⟨h₁, h₅, h₂.trans h₆⟩, ⟨h₃, h₇⟩, h₄⟩
  have hT' : ∀ x ∈ Icc (-ε) ε, h (q + θ x) - h (p + x) = h q - h p ∧ ContinuousAt θ x ∧
      ∀ y, θ (x + y) = θ x + shift h (κ.toFun '' Ioo lo hi) (p + x) (q + θ x) y := fun x hx => by
    obtain ⟨-, -, h₁, h₂, h₃⟩ := hT (p + x)
      ⟨(sub_eq_add_neg p ε).trans_le (add_le_add_right hx.1 p), add_le_add_right hx.2 p⟩
    refine ⟨by rwa [hθ], (ContinuousAt.comp (g := T) (f := fun x => p + x) h₂
      (continuous_const.add continuous_id).continuousAt).sub continuousAt_const, fun y => ?_⟩
    rw [hθ, h₃, add_assoc]
    simp only [θ]
    abel
  have hθpos : ∀ x ∈ Icc (-ε) ε, 0 < x → θ x < x := fun x hx' hx₀ => by
    obtain ⟨h₁, h₂, -⟩ := (hx x hx').1
    have h₃ := (hh.lt_and_sub_lt_sub hpJ (image_mono hPJ h₁) hqJ (image_mono hPJ h₂) hpq
      (lt_add_of_pos_right p hx₀) (hT' x hx').1).2
    rw [add_sub_add_comm] at h₃
    exact sub_neg.1 ((add_lt_iff_neg_left _).1 h₃)
  have hθneg : ∀ x ∈ Icc (-ε) ε, x < 0 → x < θ x := fun x hx' hx₀ => by
    obtain ⟨h₁, h₂, h₃⟩ := (hx x hx').1
    have h₄ := (hh.lt_and_sub_lt_sub (image_mono hPJ h₁) hpJ (image_mono hPJ h₂) hqJ h₃
      (add_lt_of_neg_right p hx₀) (hT' x hx').1.symm).2
    rw [add_sub_add_comm] at h₄
    exact sub_pos.1 ((lt_add_iff_pos_right _).1 h₄)
  -- the function `ψ` and its increments
  let ψ : V → V := fun z => h (c + z + e) - h (c + z)
  have hψ : ∀ z y, ψ (z + y) - ψ z = slopeSub h (c + z) (c + z + e) y := fun z y => by
    simp only [ψ, slopeSub, slope]
    rw [show c + (z + y) + e = c + z + e + y by abel, ← add_assoc c z y]
    abel
  have hψmono : ∀ {z z'}, c + z ∈ κ.toFun '' Ioo lo' hi' → c + z' ∈ κ.toFun '' Ioo lo' hi' →
      z < z' → ψ z < ψ z' := fun {z z'} hz hz' hzz' => by
    have h₁ := hh.sub_lt_sub_of_lt (c := c) (d := c + e) (s := z) (s' := z') (hsubJ hz)
      (by rw [add_right_comm]; exact image_mono hCJ (hadd _ hz')) (lt_add_of_pos_right c he) hzz'
    rwa [add_right_comm c e z, add_right_comm c e z'] at h₁
  -- the function `k`
  let k : V → V := fun x => ψ (θ x) - ψ x
  have hk₀ : k 0 = 0 := by simp only [k, hθ₀, sub_self]
  have hkcont : ContinuousOn k (Icc (-ε) ε) := by
    have h₁ : ∀ {f : V → V}, ContinuousOn f (Icc (-ε) ε) →
        (∀ x ∈ Icc (-ε) ε, c + f x ∈ κ.toFun '' Ioo lo' hi') →
          ContinuousOn (fun x => ψ (f x)) (Icc (-ε) ε) := fun {f} hf hf' =>
      (hh.continuousOn.comp ((continuousOn_const.add hf).add continuousOn_const)
        fun x hx' => image_mono hCJ (hadd _ (hf' x hx'))).sub
          (hh.continuousOn.comp (continuousOn_const.add hf) fun x hx' => hsubJ (hf' x hx'))
    exact (h₁ (fun x hx' => (hT' x hx').2.1.continuousWithinAt) fun x hx' => (hx x hx').2.1.2).sub
      (h₁ continuousOn_id fun x hx' => (hx x hx').2.1.1)
  have hkdef : L.DefinableOver (univ : Set M) k := by
    have hconst : ∀ {v}, v ∈ κ.toFun '' Ioo lo hi → L.DefinableOver (univ : Set M) fun _ : V => v :=
      fun hv => κ.definableOver_const (hh.subset_target hv)
    have hcdef := hconst (hsubJ hc)
    have hedef : L.DefinableOver (univ : Set M) fun _ : V => e :=
      ((hconst (image_mono hCJ (hadd c hc))).sub_ordered hcdef).congr' fun _ =>
        add_sub_cancel_left c e
    have hψdef : L.DefinableOver (univ : Set M) ψ :=
      (hh.definable.comp ((hcdef.add_ordered .id).add_ordered hedef)).sub_ordered
        (hh.definable.comp (hcdef.add_ordered .id))
    exact (hψdef.comp ((hTdef.comp ((hconst hpJ).add_ordered .id)).sub_ordered
      (hconst hqJ))).sub_ordered hψdef
  -- the increments of `k`: a small function, and a difference of differences of slopes
  let α : V → V → V := fun x y => slopeSub h (c + θ x) (c + θ x + e)
    (shift h (κ.toFun '' Ioo lo hi) (p + x) (q + θ x) y) - slopeSub h (c + θ x) (c + θ x + e) y
  let β : V → V → V := fun x y => slopeSub h (c + θ x) (c + θ x + e) y -
    slopeSub h (c + x) (c + x + e) y
  have hkinc : ∀ x ∈ Icc (-ε) ε, ∀ y, k (x + y) - k x = α x y + β x y := fun x hx' y => by
    simp only [k, α, β]
    rw [(hT' x hx').2.2, ← hψ, ← hψ, ← hψ]
    abel
  have hα : ∀ x ∈ Icc (-ε) ε, IsSmall h (κ.toFun '' Ioo lo hi) (α x) := fun x hx' => by
    obtain ⟨⟨h₁, h₂, h₃⟩, ⟨-, h₄⟩, -⟩ := hx x hx'
    exact hsmall _ h₁ _ h₂ h₃ _ (image_mono hsubC h₄) _ (hadd _ h₄) (lt_add_of_pos_right _ he)
  have hinc : ∀ x ∈ Icc (-ε) ε, (∃ c ∈ κ.toFun '' Ioo lo hi, ∃ d ∈ κ.toFun '' Ioo lo hi, c < d ∧
      ∀ᶠ y in 𝓝[>] (0 : V), slopeSub h c d y ≤ β x y) → ∀ᶠ y in 𝓝[>] (0 : V), k x < k (x + y) := by
    rintro x hx' ⟨c', hc', d', hd', hcd', h₁⟩
    filter_upwards [h₁, hα x hx' c' hc' d' hd' hcd'] with y h₂ h₃
    rw [← sub_pos, hkinc x hx', ← neg_lt_iff_pos_add']
    exact (neg_le_abs _).trans_lt (h₃.trans_le h₂)
  -- the three cases
  have hε' : -ε < 0 := neg_neg_of_pos hε
  have hl : -ε ∈ Icc (-ε) ε := ⟨le_rfl, (hε'.trans hε).le⟩
  have hr : ε ∈ Icc (-ε) ε := ⟨(hε'.trans hε).le, le_rfl⟩
  have hkl : 0 < k (-ε) := sub_pos.2 (hψmono (hx _ hl).2.1.1 (hx _ hl).2.1.2 (hθneg _ hl hε'))
  have hkr : k ε < 0 := sub_neg.2 (hψmono (hx _ hr).2.1.2 (hx _ hr).2.1.1 (hθpos _ hr hε))
  obtain h₁ | h₁ | h₁ := htri
  · have h₂ := hh.eq_of_small_increments hkdef hε (hsubJ hc) (hsubJ (hx _ hr).2.1.1)
      (hkcont.mono (Icc_subset_Icc_left hε'.le)) fun x hx₁ => by
        have hx' : x ∈ Icc (-ε) ε := ⟨hε'.le.trans hx₁.1, hx₁.2.le⟩
        have h₃ := (hα x hx').add_of_isConvexFun hh (h₁ _ (hx x hx').2.1.1 _ (hx x hx').2.1.2)
        exact fun c' hc' d' hd' hcd' => (h₃ c' hc' d' hd' hcd').mono fun y hy =>
          (congrArg abs (hkinc x hx' y)).trans_lt hy
    exact hkr.ne (h₂.trans hk₀)
  · have h₂ := κ.le_of_eventually_lt hkdef (hx _ hl).2.2 κ.zero_mem_target hε'
      (hkcont.mono (Icc_subset_Icc_right hε.le)) fun x hx₁ => by
        have hx' : x ∈ Icc (-ε) ε := ⟨hx₁.1.le, hx₁.2.le.trans hε.le⟩
        exact hinc x hx' (h₁ _ (hx x hx').2.1.1 _ (hx x hx').2.1.2
          ((add_lt_add_iff_left c).2 (hθneg x hx' hx₁.2)))
    exact (h₂.trans_eq hk₀).not_gt hkl
  · have h₂ := κ.le_of_eventually_lt hkdef κ.zero_mem_target (hx _ hr).2.2 hε
      (hkcont.mono (Icc_subset_Icc_left hε'.le)) fun x hx₁ => by
        have hx' : x ∈ Icc (-ε) ε := ⟨hε'.le.trans hx₁.1.le, hx₁.2.le⟩
        exact hinc x hx' (h₁ _ (hx x hx').2.1.1 _ (hx x hx').2.1.2
          ((add_lt_add_iff_left c).2 (hθpos x hx' hx₁.1)))
    exact (hk₀.symm.trans_le h₂).not_gt hkr

/-! ### The substitutions -/

omit [OrderTopology V] in
/-- The substitutions form a definable family. -/
theorem IsConvexFun.definableOver_shift (hh : κ.IsConvexFun lo hi h) {X : Type*} [PlotSpace L M X]
    {f g : X → V} (hf : letI := κ.plotSpace; L.DefinableOver (univ : Set M) f)
    (hg : letI := κ.plotSpace; L.DefinableOver (univ : Set M) g) :
    letI := κ.plotSpace
    L.DefinableOver (univ : Set M) fun q : X × V =>
      shift h (κ.toFun '' Ioo lo hi) (f q.1) (g q.1) q.2 := by
  let := κ.plotSpace
  have := κ.definableOrderedAdd
  exact (hh.definableOver_invOn.comp ((hh.definable.comp (hg.comp .fst)).add_ordered
    (κ.definableOver_slope hh.definable hf))).sub_ordered (hg.comp .fst)

omit [OrderTopology V] in
/-- The substitution for two fixed points is definable. -/
theorem IsConvexFun.definableOver_shift' (hh : κ.IsConvexFun lo hi h) (p p' : M) :
    letI := κ.plotSpace; L.DefinableOver (univ : Set M)
      (shift h (κ.toFun '' Ioo lo hi) (κ.toFun p) (κ.toFun p')) := by
  let := κ.plotSpace
  exact (hh.definableOver_shift (X := M × M) (κ.definableOver_toFun.comp .fst)
    (κ.definableOver_toFun.comp .snd)).comp (g := fun y : V => ((p, p'), y))
      (((DefinableOver.const_sort p).prodMk (.const_sort p')).prodMk .id)

/-- For `p < p'` and small `y > 0` the value of the substitution lies between `0` and `y`. -/
theorem IsConvexFun.eventually_shift (hh : κ.IsConvexFun lo hi h) {p p' : V}
    (hp : p ∈ κ.toFun '' Ioo lo hi) (hp' : p' ∈ κ.toFun '' Ioo lo hi) (hlt : p < p') :
    ∀ᶠ y in 𝓝[>] (0 : V), 0 < shift h (κ.toFun '' Ioo lo hi) p p' y ∧
      shift h (κ.toFun '' Ioo lo hi) p p' y < y ∧
        slope h p' (shift h (κ.toFun '' Ioo lo hi) p p' y) = slope h p y := by
  filter_upwards [(tendsto_add_nhdsGT p).eventually (hh.eventually_invOn hp hp' univ_mem),
    (hh.eventually_add_mem hp).filter_mono nhdsWithin_le_nhds,
    (hh.eventually_add_mem hp').filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with y h₁ hpy hpy' hy₀
  obtain ⟨⟨-, hu⟩, hy⟩ := h₁
  rw [shift_eq]
  refine ⟨sub_pos.2 ((hh.strictMonoOn.lt_iff_lt hp' hu).1 ?_),
    sub_lt_iff_lt_add'.2 ((hh.strictMonoOn.lt_iff_lt hu hpy').1 ?_), ?_⟩
  · rw [hy, ← sub_lt_iff_lt_add, sub_sub_cancel]
    exact hh.strictMonoOn hp hpy (lt_add_of_pos_right p hy₀)
  · rw [hy, ← lt_sub_iff_add_lt']
    exact hh.sub_lt_sub hp hpy' hlt hy₀
  · rw [slope, add_sub_cancel, hy, slope]
    abel

/-- The composition of two substitutions. -/
theorem IsConvexFun.eventually_shift_shift (hh : κ.IsConvexFun lo hi h) {p p' p'' : V}
    (hp : p ∈ κ.toFun '' Ioo lo hi) (hp' : p' ∈ κ.toFun '' Ioo lo hi) (hlt : p < p') :
    ∀ᶠ y in 𝓝[>] (0 : V), shift h (κ.toFun '' Ioo lo hi) p' p''
      (shift h (κ.toFun '' Ioo lo hi) p p' y) = shift h (κ.toFun '' Ioo lo hi) p p'' y := by
  filter_upwards [hh.eventually_shift hp hp' hlt] with y hy
  rw [shift, hy.2.2, shift]

/-- The difference of two slopes is a strictly increasing function near `0`. -/
theorem IsConvexFun.exists_strictMonoOn_slopeSub (hh : κ.IsConvexFun lo hi h) {c d : V}
    (hc : c ∈ κ.toFun '' Ioo lo hi) (hd : d ∈ κ.toFun '' Ioo lo hi) (hlt : c < d) :
    ∃ δ > 0, StrictMonoOn (slopeSub h c d) (Ico 0 δ) := by
  have := κ.densely
  have := κ.nontrivial
  have := κ.neBot_nhdsGT_zero
  obtain ⟨δ, ⟨h₁, h₂⟩, hδ⟩ := (((hh.eventually_add_mem hc).and
    (hh.eventually_add_mem hd)).filter_mono nhdsWithin_le_nhds |>.and self_mem_nhdsWithin).exists
      (f := 𝓝[>] (0 : V))
  refine ⟨δ, hδ, fun s hs s' hs' hlt' => ?_⟩
  have h₃ := hh.sub_lt_sub_of_lt (c := c) (d := d)
    (hh.ordConnected.out hc h₁ ⟨le_add_of_nonneg_right hs.1, add_le_add_right hs.2.le c⟩)
    (hh.ordConnected.out hd h₂ ⟨le_add_of_nonneg_right hs'.1, add_le_add_right hs'.2.le d⟩) hlt hlt'
  have h₄ : ∀ z, slopeSub h c d z = h (d + z) - h (c + z) - (h d - h c) := fun z => by
    rw [slopeSub, slope, slope]
    abel
  rw [h₄, h₄]
  exact sub_lt_sub_right h₃ _

end IntervalChart

end P0109.General
