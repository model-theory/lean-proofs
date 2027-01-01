module

public import Formalized.P0109.General.Field.Slopes
import Formalized.Common.FieldSort

/-!
# The group of slopes and its endomorphisms

Let `h` be a function on an interval of an ordered abelian group with a chart whose slopes are
strictly increasing (`IntervalChart.IsConvexFun`). There is a definable field whose universe is
contained in this interval (`IntervalChart.IsConvexFun.exists_defField`).

* The slopes of `h` are the chart of an ordered abelian group `T`
  (`IntervalChart.IsConvexFun.exists_isSlopeGroup`). The elements of `T` are the germs of definable
  functions, up to germs that are smaller than all differences of slopes.
* For `p < p'` the substitution `θ = shift h p p'` satisfies `slope h p' ∘ θ = slope h p`. The map
  `φ ↦ φ ∘ θ` is an endomorphism of `T` (`IntervalChart.IsConvexFun.exists_addMonoidHom`), and these
  endomorphisms form a definable family (`IntervalChart.IsConvexFun.definableOver_shiftHom`).
* For a fixed `p'` they are strictly increasing in `p`, by the two theorems on substitutions in the
  file `Slopes`. So there are infinitely many of them, and the theorem on endomorphisms gives the
  field (`IntervalChart.exists_defField` in the file `EndGerms`).

In differential calculus, the slope of `h` at `p` is the derivative, `T` is a group of real numbers,
and the endomorphism is the multiplication with the quotient of the derivatives at `p` and `p'`.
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

variable (κ) in
/-- The slopes of `h` on the interval `(lo, hi)` are the chart `τ` of an ordered abelian group `T`.
The elements of `T` are the classes `cls φ` of the germs of definable functions `φ` modulo the small
germs. The class of the slope at the point `o` is the zero of the chart. -/
structure IsSlopeGroup (h : V → V) (lo hi o : M) {T : Type w} [AddCommGroup T] [LinearOrder T]
    (τ : IntervalChart L M T) (cls : (V → V) → T) : Prop where
  lo_le : lo ≤ τ.lo
  le_hi : τ.hi ≤ hi
  zero_eq : τ.zero = o
  cls_add : letI := κ.plotSpace; ∀ φ ψ, L.DefinableOver (univ : Set M) φ →
    L.DefinableOver (univ : Set M) ψ → cls (fun y => φ y + ψ y) = cls φ + cls ψ
  cls_le : letI := κ.plotSpace; ∀ φ ψ, L.DefinableOver (univ : Set M) φ →
    L.DefinableOver (univ : Set M) ψ → (∀ᶠ y in 𝓝[>] (0 : V), φ y ≤ ψ y) → cls φ ≤ cls ψ
  cls_eq_zero : letI := κ.plotSpace; ∀ φ, L.DefinableOver (univ : Set M) φ →
    (cls φ = 0 ↔ IsSmall h (κ.toFun '' Ioo lo hi) φ)
  cls_surjective : letI := κ.plotSpace; ∀ t, ∃ φ, L.DefinableOver (univ : Set M) φ ∧ cls φ = t
  toFun_eq : ∀ a ∈ τ.source, τ.toFun a = cls (slopeSub h (κ.toFun o) (κ.toFun a))

/-- **The group of slopes.** Suppose that the differences of slopes are not separated on the whole
interval. Then the slopes are the chart of an ordered abelian group. -/
theorem IsConvexFun.exists_isSlopeGroup (hh : κ.IsConvexFun lo hi h)
    (hR : ∀ a ∈ κ.toFun '' Ioo lo hi, ∀ c ∈ κ.toFun '' Ioo lo hi, ∀ d ∈ κ.toFun '' Ioo lo hi,
      c < d → (∃ b ∈ κ.toFun '' Ioo lo hi, a < b ∧
        ∀ᶠ y in 𝓝[>] (0 : V), slopeSub h a b y ≤ slopeSub h c d y) ∧
      ∃ b ∈ κ.toFun '' Ioo lo hi, b < a ∧
        ∀ᶠ y in 𝓝[>] (0 : V), slopeSub h b a y ≤ slopeSub h c d y) {o : M} (ho : o ∈ Ioo lo hi) :
    ∃ (T : Type w) (_ : AddCommGroup T) (_ : LinearOrder T) (_ : IsOrderedAddMonoid T)
      (τ : IntervalChart L M T) (cls : (V → V) → T), κ.IsSlopeGroup h lo hi o τ cls := by
  let := κ.plotSpace
  have := κ.definableOrderedAdd
  have := κ.densely
  have hκ := κ.definableOver_toFun
  have hsub : Ioo lo hi ⊆ κ.source := Ioo_subset_Ioo hh.lo_le hh.le_hi
  have := κ.neBot_nhdsGT_zero
  -- the slopes are definable
  have hslope : L.DefinableOver (univ : Set M) fun p : M × V => slope h (κ.toFun p.1) p.2 :=
    κ.definableOver_slope hh.definable hκ
  have hslope' : ∀ a : M, L.DefinableOver (univ : Set M) (slope h (κ.toFun a)) := fun a =>
    hslope.comp (g := fun y : V => (a, y)) ((DefinableOver.const_sort a).prodMk .id)
  have hslopeSub := hh.definableOver_slopeSub'
  -- the group of germs
  obtain ⟨W, _, _, _, g, hg, hgs⟩ := κ.exists_germs
  have hgadd : ∀ {φ ψ : V → V}, L.DefinableOver (univ : Set M) φ →
      L.DefinableOver (univ : Set M) ψ → g (fun y => φ y + ψ y) = g φ + g ψ :=
    fun hφ hψ => (hg _ _ hφ hψ).1
  have hgle : ∀ {φ ψ : V → V}, L.DefinableOver (univ : Set M) φ → L.DefinableOver (univ : Set M) ψ →
      (g φ ≤ g ψ ↔ ∀ᶠ y in 𝓝[>] (0 : V), φ y ≤ ψ y) := fun hφ hψ => (hg _ _ hφ hψ).2
  have hgsub : ∀ {φ ψ : V → V}, L.DefinableOver (univ : Set M) φ →
      L.DefinableOver (univ : Set M) ψ → g (fun y => φ y - ψ y) = g φ - g ψ := fun hφ hψ => by
    rw [eq_sub_iff_add_eq, ← hgadd (hφ.sub_ordered hψ) hψ]
    simp only [sub_add_cancel]
  have hglt : ∀ {φ ψ : V → V}, L.DefinableOver (univ : Set M) φ → L.DefinableOver (univ : Set M) ψ →
      (g φ < g ψ ↔ ∀ᶠ y in 𝓝[>] (0 : V), φ y < ψ y) := fun {φ ψ} hφ hψ => by
    rw [← not_le, hgle hψ hφ]
    constructor
    · intro h₁
      refine ((κ.eventually_nhdsGT_or (P := fun y => ψ y ≤ φ y) (hψ.le_ordered hφ)).resolve_left
        h₁).mono fun y hy => not_le.1 hy
    · intro h₁ h₂
      obtain ⟨y, hy₁, hy₂⟩ := (h₁.and h₂).exists
      exact hy₂.not_gt hy₁
  -- the slopes as a family in the group of germs
  let x : M → W := fun a => g (slope h (κ.toFun a))
  have hxsub : ∀ c d, x d - x c = g (slopeSub h (κ.toFun c) (κ.toFun d)) := fun c d =>
    (hgsub (hslope' d) (hslope' c)).symm
  have hIoo : L.DefinableOver (univ : Set M) fun a : M => a ∈ Ioo lo hi :=
    isDefinableSetOver_Ioo lo hi
  have hlt : ∀ {a b}, a ∈ Ioo lo hi → b ∈ Ioo lo hi → (κ.toFun a < κ.toFun b ↔ a < b) :=
    fun ha hb => κ.strictMonoOn.lt_iff_lt (hsub ha) (hsub hb)
  have hev : ∀ {X : Type w} [PlotSpace L M X] {P : X → V → Prop},
      (L.DefinableOver (univ : Set M) fun p : X × V => P p.1 p.2) →
        L.DefinableOver (univ : Set M) fun x => ∀ᶠ y in 𝓝[>] (0 : V), P x y := fun hP =>
    κ.definableOver_eventually_nhdsGT hP
  obtain ⟨T, _, _, _, τ, π, hlo, hhi, hzero, hmono, hsurj, hτ, hker⟩ :=
    exists_intervalChart_of_letters_add (L := L) ho (x := x)
      (fun a ha b hb hab => (hglt (hslope' a) (hslope' b)).2
        (hh.slope_lt _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ ((hlt ha hb).2 hab)))
      (fun a ha c hc d hd hcd => by
        obtain ⟨⟨-, ⟨b, hb, rfl⟩, hab, h₁⟩, -⟩ := hR _ ⟨a, ha, rfl⟩ _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩
          ((hlt hc hd).2 hcd)
        refine ⟨b, hb, (hlt ha hb).1 hab, ?_⟩
        rw [hxsub, hxsub]
        exact (hgle (hslopeSub a b) (hslopeSub c d)).2 h₁)
      (fun a ha c hc d hd hcd => by
        obtain ⟨-, ⟨-, ⟨b, hb, rfl⟩, hab, h₁⟩⟩ := hR _ ⟨a, ha, rfl⟩ _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩
          ((hlt hc hd).2 hcd)
        refine ⟨b, hb, (hlt hb ha).1 hab, ?_⟩
        rw [hxsub, hxsub]
        exact (hgle (hslopeSub b a) (hslopeSub c d)).2 h₁)
      (fun γ => by
        obtain ⟨φ, hφ, rfl⟩ := hgs γ
        exact (hIoo.and (hev (P := fun a y => slope h (κ.toFun a) y ≤ φ y)
          (hslope.le_ordered (hφ.comp .snd)))).congr' fun a =>
            propext (and_congr_right fun _ => (hgle (hslope' a) hφ).symm))
      (by
        have hs : ∀ {f : (M × M) × (M × M) × M × M → M}, L.DefinableOver (univ : Set M) f →
            L.DefinableOver (univ : Set M) fun p : ((M × M) × (M × M) × M × M) × V =>
              slope h (κ.toFun (f p.1)) p.2 := fun hf =>
          κ.definableOver_slope hh.definable (hκ.comp hf)
        have h₁ : L.DefinableOver (univ : Set M) fun p : (M × M) × (M × M) × M × M =>
            ∀ᶠ y in 𝓝[>] (0 : V), slope h (κ.toFun p.1.1) y + slope h (κ.toFun p.1.2) y ≤
              slope h (κ.toFun p.2.2.2) y - slope h (κ.toFun p.2.2.1) y +
                (slope h (κ.toFun p.2.1.1) y + slope h (κ.toFun p.2.1.2) y) :=
          hev (((hs (.comp .fst .fst)).add_ordered (hs (.comp .snd .fst))).le_ordered
            (((hs (.comp .snd (.comp .snd .snd))).sub_ordered
              (hs (.comp .fst (.comp .snd .snd)))).add_ordered
                ((hs (.comp .fst (.comp .fst .snd))).add_ordered
                  (hs (.comp .snd (.comp .fst .snd))))))
        refine (DefinableOver.and (.and (.and (hIoo.comp (.comp .fst .fst))
          (hIoo.comp (.comp .snd .fst))) (.and (.and (hIoo.comp (.comp .fst (.comp .fst .snd)))
            (hIoo.comp (.comp .snd (.comp .fst .snd)))) (.and
              (hIoo.comp (.comp .fst (.comp .snd .snd)))
                (hIoo.comp (.comp .snd (.comp .snd .snd)))))) h₁).congr' fun p =>
                propext (and_congr_right fun _ => ?_)
        rw [← hgadd (hslope' _) (hslope' _), ← hgadd (hslope' _) (hslope' _),
          ← hgsub (hslope' _) (hslope' _), ← hgadd ((hslope' _).sub_ordered (hslope' _))
            ((hslope' _).add_ordered (hslope' _))]
        exact (hgle ((hslope' _).add_ordered (hslope' _)) (((hslope' _).sub_ordered
          (hslope' _)).add_ordered ((hslope' _).add_ordered (hslope' _)))).symm)
  refine ⟨T, _, _, ‹_›, τ, fun φ => π (g φ), hlo, hhi, hzero, fun φ ψ hφ hψ => ?_,
    fun φ ψ hφ hψ h₁ => ?_, fun φ hφ => ?_, fun t => ?_, fun a ha => ?_⟩
  · rw [hgadd hφ hψ, map_add]
  · exact hmono ((hgle hφ hψ).2 h₁)
  · -- the small germs are the kernel of the projection
    have habs : ∀ c d, |g φ| < x d - x c ↔
        ∀ᶠ y in 𝓝[>] (0 : V), |φ y| < slopeSub h (κ.toFun c) (κ.toFun d) y := fun c d => by
      rw [abs_lt, neg_sub, hxsub, hxsub, hglt (hslopeSub d c) hφ, hglt hφ (hslopeSub c d),
        ← eventually_and]
      refine eventually_congr (.of_forall fun y => ?_)
      rw [abs_lt, show slopeSub h (κ.toFun d) (κ.toFun c) y =
        -slopeSub h (κ.toFun c) (κ.toFun d) y from (neg_sub _ _).symm]
    refine (hker (g φ)).trans ⟨?_, fun h₁ c hc d hd hcd =>
      (habs c d).2 (h₁ _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ ((hlt hc hd).2 hcd))⟩
    rintro h₁ - ⟨c, hc, rfl⟩ - ⟨d, hd, rfl⟩ hcd
    exact (habs c d).1 (h₁ c hc d hd ((hlt hc hd).1 hcd))
  · obtain ⟨γ, rfl⟩ := hsurj t
    obtain ⟨φ, hφ, rfl⟩ := hgs γ
    exact ⟨φ, hφ, rfl⟩
  · rw [hτ a ha, hxsub]

namespace IsSlopeGroup

variable {o : M} {T : Type w} [AddCommGroup T] [LinearOrder T] {τ : IntervalChart L M T}
  {cls : (V → V) → T}

omit [OrderTopology V] in
theorem cls_sub (hT : κ.IsSlopeGroup h lo hi o τ cls) {φ ψ : V → V}
    (hφ : letI := κ.plotSpace; L.DefinableOver (univ : Set M) φ)
    (hψ : letI := κ.plotSpace; L.DefinableOver (univ : Set M) ψ) :
    cls (fun y => φ y - ψ y) = cls φ - cls ψ := by
  let := κ.plotSpace
  have := κ.definableOrderedAdd
  rw [eq_sub_iff_add_eq, ← hT.cls_add _ _ (hφ.sub_ordered hψ) hψ]
  simp only [sub_add_cancel]

omit [OrderTopology V] in
/-- The classes are equal if and only if the difference is small. -/
theorem cls_eq_iff (hT : κ.IsSlopeGroup h lo hi o τ cls) {φ ψ : V → V}
    (hφ : letI := κ.plotSpace; L.DefinableOver (univ : Set M) φ)
    (hψ : letI := κ.plotSpace; L.DefinableOver (univ : Set M) ψ) :
    cls φ = cls ψ ↔ IsSmall h (κ.toFun '' Ioo lo hi) fun y => φ y - ψ y := by
  let := κ.plotSpace
  have := κ.definableOrderedAdd
  rw [← hT.cls_eq_zero _ (hφ.sub_ordered hψ), hT.cls_sub hφ hψ, sub_eq_zero]

end IsSlopeGroup

/-- A substitution maps small positive elements to small positive elements. -/
theorem IsConvexFun.tendsto_shift (hh : κ.IsConvexFun lo hi h) {p p' : V}
    (hp : p ∈ κ.toFun '' Ioo lo hi) (hp' : p' ∈ κ.toFun '' Ioo lo hi) (hlt : p < p') :
    Tendsto (shift h (κ.toFun '' Ioo lo hi) p p') (𝓝[>] 0) (𝓝[>] 0) := by
  have h₁ := hh.eventually_shift hp hp' hlt
  refine tendsto_nhdsWithin_iff.2 ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_id.mono_left nhdsWithin_le_nhds) (h₁.mono fun y hy => hy.1.le)
    (h₁.mono fun y hy => hy.2.1.le), h₁.mono fun y hy => hy.1⟩

/-- Small germs stay small after a substitution. -/
theorem IsConvexFun.isSmall_comp_shift (hh : κ.IsConvexFun lo hi h) {p p' : V}
    (hp : p ∈ κ.toFun '' Ioo lo hi) (hp' : p' ∈ κ.toFun '' Ioo lo hi) (hlt : p < p') {φ : V → V}
    (hφ : IsSmall h (κ.toFun '' Ioo lo hi) φ) :
    IsSmall h (κ.toFun '' Ioo lo hi)
      fun y => φ (shift h (κ.toFun '' Ioo lo hi) p p' y) := by
  intro c hc d hd hcd
  obtain ⟨δ, hδ, hmono⟩ := hh.exists_strictMonoOn_slopeSub hc hd hcd
  filter_upwards [(hh.tendsto_shift hp hp' hlt).eventually (hφ c hc d hd hcd),
    hh.eventually_shift hp hp' hlt, Ioo_mem_nhdsGT hδ] with y h₁ h₂ h₃
  exact h₁.trans (hmono ⟨h₂.1.le, h₂.2.1.trans h₃.2⟩ ⟨h₃.1.le, h₃.2⟩ h₂.2.1)

/-- **The endomorphisms of the group of slopes.** The substitution `shift h p p'` gives an
endomorphism of `T`. -/
theorem IsConvexFun.exists_addMonoidHom (hh : κ.IsConvexFun lo hi h) {o : M} {T : Type w}
    [AddCommGroup T] [LinearOrder T] {τ : IntervalChart L M T} {cls : (V → V) → T}
    (hT : κ.IsSlopeGroup h lo hi o τ cls) {p p' : M} (hp : p ∈ Ioo lo hi) (hp' : p' ∈ Ioo lo hi)
    (hlt : p < p') :
    letI := κ.plotSpace
    ∃ E : T →+ T, ∀ φ, L.DefinableOver (univ : Set M) φ →
      E (cls φ) = cls fun y => φ (shift h (κ.toFun '' Ioo lo hi) (κ.toFun p) (κ.toFun p') y) := by
  let := κ.plotSpace
  have := κ.definableOrderedAdd
  have hsub : Ioo lo hi ⊆ κ.source := Ioo_subset_Ioo hh.lo_le hh.le_hi
  have hlt' : κ.toFun p < κ.toFun p' := κ.strictMonoOn (hsub hp) (hsub hp') hlt
  have hθ := hh.definableOver_shift' p p'
  -- the class of the composition depends only on the class of the function
  have key : ∀ φ ψ, L.DefinableOver (univ : Set M) φ → L.DefinableOver (univ : Set M) ψ →
      cls φ = cls ψ →
        cls (fun y => φ (shift h (κ.toFun '' Ioo lo hi) (κ.toFun p) (κ.toFun p') y)) =
          cls fun y => ψ (shift h (κ.toFun '' Ioo lo hi) (κ.toFun p) (κ.toFun p') y) :=
    fun φ ψ hφ hψ h₁ => (hT.cls_eq_iff (hφ.comp hθ) (hψ.comp hθ)).2
      (hh.isSmall_comp_shift ⟨p, hp, rfl⟩ ⟨p', hp', rfl⟩ hlt' ((hT.cls_eq_iff hφ hψ).1 h₁))
  choose r hr hr' using hT.cls_surjective
  refine ⟨AddMonoidHom.mk' (fun t => cls fun y =>
    r t (shift h (κ.toFun '' Ioo lo hi) (κ.toFun p) (κ.toFun p') y)) fun t t' => ?_,
      fun φ hφ => key _ _ (hr _) hφ (hr' _)⟩
  rw [← hT.cls_add _ _ ((hr t).comp hθ) ((hr t').comp hθ)]
  refine key _ (fun y => r t y + r t' y) (hr _) ((hr t).add_ordered (hr t')) ?_
  rw [hr', hT.cls_add _ _ (hr t) (hr t'), hr', hr']

/-- A substitution makes the difference of two slopes smaller, but it stays positive. -/
theorem IsConvexFun.eventually_slopeSub_shift (hh : κ.IsConvexFun lo hi h) {p p' c d : V}
    (hp : p ∈ κ.toFun '' Ioo lo hi) (hp' : p' ∈ κ.toFun '' Ioo lo hi) (hlt : p < p')
    (hc : c ∈ κ.toFun '' Ioo lo hi) (hd : d ∈ κ.toFun '' Ioo lo hi) (hcd : c < d) :
    ∀ᶠ y in 𝓝[>] (0 : V),
      0 < slopeSub h c d (shift h (κ.toFun '' Ioo lo hi) p p' y) ∧
        slopeSub h c d (shift h (κ.toFun '' Ioo lo hi) p p' y) < slopeSub h c d y := by
  obtain ⟨δ, hδ, hmono⟩ := hh.exists_strictMonoOn_slopeSub hc hd hcd
  have h₀ : slopeSub h c d 0 = 0 := by simp [slopeSub, slope]
  filter_upwards [hh.eventually_shift hp hp' hlt, Ioo_mem_nhdsGT hδ] with y h₂ h₃
  refine ⟨?_, hmono ⟨h₂.1.le, h₂.2.1.trans h₃.2⟩ ⟨h₃.1.le, h₃.2⟩ h₂.2.1⟩
  rw [← h₀]
  exact hmono ⟨le_rfl, hδ⟩ ⟨h₂.1.le, h₂.2.1.trans h₃.2⟩ h₂.1

/-- The family of the endomorphisms `E p p'` of the group of slopes. -/
def IsShiftHom (κ : IntervalChart L M V) (h : V → V) (lo hi : M) {T : Type w} [AddCommGroup T]
    (cls : (V → V) → T) (E : M → M → T →+ T) : Prop :=
  letI := κ.plotSpace
  ∀ p ∈ Ioo lo hi, ∀ p' ∈ Ioo lo hi, p < p' → ∀ φ, L.DefinableOver (univ : Set M) φ →
    E p p' (cls φ) = cls fun y => φ (shift h (κ.toFun '' Ioo lo hi) (κ.toFun p) (κ.toFun p') y)

section ShiftHom

variable {o : M} {T : Type w} [AddCommGroup T] [LinearOrder T] [IsOrderedAddMonoid T]
  {τ : IntervalChart L M T} {cls : (V → V) → T} {E : M → M → T →+ T}

/-- On positive elements of the chart, the endomorphisms have values between `0` and the
identity. -/
theorem IsConvexFun.shiftHom_nonneg_le (hh : κ.IsConvexFun lo hi h)
    (hT : κ.IsSlopeGroup h lo hi o τ cls) (hE : IsShiftHom κ h lo hi cls E) {p p' : M}
    (hp : p ∈ Ioo lo hi) (hp' : p' ∈ Ioo lo hi) (hlt : p < p') {a : M} (ha : a ∈ τ.source)
    (hoa : o ≤ a) : 0 ≤ E p p' (τ.toFun a) ∧ E p p' (τ.toFun a) ≤ τ.toFun a := by
  let := κ.plotSpace
  have := κ.definableOrderedAdd
  have hsub : Ioo lo hi ⊆ κ.source := Ioo_subset_Ioo hh.lo_le hh.le_hi
  have hτsub : τ.source ⊆ Ioo lo hi := Ioo_subset_Ioo hT.lo_le hT.le_hi
  obtain rfl | hoa := hoa.eq_or_lt
  · rw [← hT.zero_eq, τ.map_zero, _root_.map_zero]
    exact ⟨le_rfl, le_rfl⟩
  have ho : o ∈ τ.source := hT.zero_eq ▸ ⟨τ.lo_lt_zero, τ.zero_lt_hi⟩
  have hs := hh.definableOver_slopeSub' o a
  have hθ := hh.definableOver_shift' p p'
  have hev := hh.eventually_slopeSub_shift ⟨p, hp, rfl⟩ ⟨p', hp', rfl⟩
    (κ.strictMonoOn (hsub hp) (hsub hp') hlt) ⟨o, hτsub ho, rfl⟩ ⟨a, hτsub ha, rfl⟩
      (κ.strictMonoOn (hsub (hτsub ho)) (hsub (hτsub ha)) hoa)
  have h₀ : L.DefinableOver (univ : Set M) fun _ : V => (0 : V) := by
    simpa only [sub_self] using hs.sub_ordered hs
  have hcls₀ : cls (fun _ => 0) = 0 := by
    have h₁ := hT.cls_add _ _ h₀ h₀
    simpa only [add_zero, left_eq_add] using h₁
  rw [hT.toFun_eq a ha, hE p hp p' hp' hlt _ hs]
  refine ⟨?_, hT.cls_le _ _ (hs.comp hθ) hs (hev.mono fun y hy => hy.2.le)⟩
  rw [← hcls₀]
  exact hT.cls_le _ _ h₀ (hs.comp hθ) (hev.mono fun y hy => hy.1.le)

/-- The endomorphisms map the image of the chart to itself. -/
theorem IsConvexFun.shiftHom_mem_target (hh : κ.IsConvexFun lo hi h)
    (hT : κ.IsSlopeGroup h lo hi o τ cls) (hE : IsShiftHom κ h lo hi cls E) {p p' : M}
    (hp : p ∈ Ioo lo hi) (hp' : p' ∈ Ioo lo hi) (hlt : p < p') {a : M} (ha : a ∈ τ.source) :
    E p p' (τ.toFun a) ∈ τ.target := by
  have ho : o ∈ τ.source := hT.zero_eq ▸ ⟨τ.lo_lt_zero, τ.zero_lt_hi⟩
  have hτ₀ : τ.toFun o = 0 := hT.zero_eq ▸ τ.map_zero
  have h₁ : ∀ {a}, a ∈ τ.source → o ≤ a → E p p' (τ.toFun a) ∈ τ.target := fun {a} ha hoa =>
    τ.ordConnected.out ⟨o, ho, rfl⟩ ⟨a, ha, rfl⟩
      (hτ₀ ▸ hh.shiftHom_nonneg_le hT hE hp hp' hlt ha hoa)
  rcases le_total o a with hoa | hoa
  · exact h₁ ha hoa
  · obtain ⟨b, hb, hb'⟩ := τ.neg_mem _ ⟨a, ha, rfl⟩
    have h₂ : o ≤ b := by
      rw [← τ.strictMonoOn.le_iff_le ho hb, hb', hτ₀, neg_nonneg, ← hτ₀]
      exact (τ.strictMonoOn.le_iff_le ha ho).2 hoa
    have h₃ := τ.neg_mem _ (h₁ hb h₂)
    rwa [hb', map_neg, neg_neg] at h₃

/-- **The endomorphisms form a definable family.** Here `P` is a definable subset of the
interval. -/
theorem IsConvexFun.definableOver_shiftHom (hh : κ.IsConvexFun lo hi h)
    (hT : κ.IsSlopeGroup h lo hi o τ cls) (hE : IsShiftHom κ h lo hi cls E) {P : Set M}
    [DecidablePred fun p => p ∈ P]
    (hP : L.IsDefinableSetOver (univ : Set M) P) (hPJ : P ⊆ Ioo lo hi) {p' : M}
    (hp' : p' ∈ Ioo lo hi) (hlt : ∀ p ∈ P, p < p') :
    letI := τ.plotSpace
    L.DefinableOver (univ : Set M) fun q : M × T => if q.1 ∈ P then E q.1 p' q.2 else 0 := by
  classical
  let := κ.plotSpace
  have := κ.definableOrderedAdd
  let := τ.plotSpace
  have hsub : Ioo lo hi ⊆ κ.source := Ioo_subset_Ioo hh.lo_le hh.le_hi
  have ho : o ∈ τ.source := hT.zero_eq ▸ ⟨τ.lo_lt_zero, τ.zero_lt_hi⟩
  have hκ := κ.definableOver_toFun
  have hs := hh.definableOver_slopeSub' o
  -- the coordinate of the image of a point of the chart
  let R : M × M → M := fun x => if x.1 ∈ P ∧ x.2 ∈ τ.source then τ.symm (E x.1 p' (τ.toFun x.2))
    else o
  have hR : ∀ x, R x ∈ τ.source := fun x => by
    dsimp only [R]
    split_ifs
    · exact τ.symm_mem _
    · exact ho
  have hRiff : ∀ p ∈ P, ∀ a ∈ τ.source, ∀ n, R (p, a) = n ↔ n ∈ τ.source ∧
      IsSmall h (κ.toFun '' Ioo lo hi) fun y => slopeSub h (κ.toFun o) (κ.toFun a)
        (shift h (κ.toFun '' Ioo lo hi) (κ.toFun p) (κ.toFun p') y) -
          slopeSub h (κ.toFun o) (κ.toFun n) y := by
    intro p hp a ha n
    have h₁ := hh.shiftHom_mem_target hT hE (hPJ hp) hp' (hlt p hp) ha
    have h₂ : R (p, a) = τ.symm (E p p' (τ.toFun a)) := ite_eq_left ⟨hp, ha⟩
    have h₃ : n ∈ τ.source → (E p p' (τ.toFun a) = τ.toFun n ↔ IsSmall h (κ.toFun '' Ioo lo hi)
        fun y => slopeSub h (κ.toFun o) (κ.toFun a) (shift h (κ.toFun '' Ioo lo hi) (κ.toFun p)
          (κ.toFun p') y) - slopeSub h (κ.toFun o) (κ.toFun n) y) := fun hn => by
      rw [hT.toFun_eq a ha, hT.toFun_eq n hn, hE p (hPJ hp) p' hp' (hlt p hp) _ (hs a)]
      exact hT.cls_eq_iff ((hs a).comp (hh.definableOver_shift' p p')) (hs n)
    rw [h₂]
    constructor
    · rintro rfl
      exact ⟨τ.symm_mem _, (h₃ (τ.symm_mem _)).1 (τ.apply_symm h₁).symm⟩
    · rintro ⟨hn, h₄⟩
      rw [(h₃ hn).2 h₄, τ.symm_apply hn]
  have hsmall : L.DefinableOver (univ : Set M) fun x : (M × M) × M =>
      IsSmall h (κ.toFun '' Ioo lo hi) fun y => slopeSub h (κ.toFun o) (κ.toFun x.1.2)
        (shift h (κ.toFun '' Ioo lo hi) (κ.toFun x.1.1) (κ.toFun p') y) -
          slopeSub h (κ.toFun o) (κ.toFun x.2) y := by
    have h₁ : L.DefinableOver (univ : Set M) fun z : ((M × M) × M) × V =>
        shift h (κ.toFun '' Ioo lo hi) (κ.toFun z.1.1.1) (κ.toFun p') z.2 :=
      hh.definableOver_shift (hκ.comp (.comp .fst .fst)) (hκ.comp (.const_sort p'))
    have h₂ : L.DefinableOver (univ : Set M) fun q : M × V =>
        slopeSub h (κ.toFun o) (κ.toFun q.1) q.2 :=
      hh.definableOver_slopeSub (hκ.comp (.const_sort o)) hκ
    exact hh.definableOver_isSmall ((h₂.comp (g := fun z : ((M × M) × M) × V => (z.1.1.2,
      shift h (κ.toFun '' Ioo lo hi) (κ.toFun z.1.1.1) (κ.toFun p') z.2)) ((DefinableOver.snd.comp
        (.comp .fst .fst)).prodMk h₁)).sub_ordered (h₂.comp ((DefinableOver.snd.comp .fst).prodMk
          .snd)))
  have hRdef : L.DefinableOver (univ : Set M) R := by
    have hdom : L.DefinableOver (univ : Set M) fun q : (M × M) × M =>
        q.1.1 ∈ P ∧ q.1.2 ∈ τ.source :=
      .and (DefinableOver.comp hP (.comp .fst .fst)) (τ.definableOver_mem_source.comp
        (.comp .snd .fst))
    refine .of_graph (DefinableOver.congr' (.or (hdom.and (.and (τ.definableOver_mem_source.comp
      .snd) hsmall)) (hdom.not.and (.eq (.const_sort o) .snd))) fun q => propext ?_)
    by_cases hq : q.1.1 ∈ P ∧ q.1.2 ∈ τ.source
    · refine Iff.trans ?_ (hRiff _ hq.1 _ hq.2 _).symm
      exact ⟨fun h₁ => h₁.elim (fun h₂ => h₂.2) fun h₂ => absurd hq h₂.1, fun h₁ => .inl ⟨hq, h₁⟩⟩
    · have h₁ : R q.1 = o := ite_eq_right hq
      rw [h₁]
      exact ⟨fun h₂ => h₂.elim (fun h₃ => absurd h₃.1 hq) fun h₃ => h₃.2, fun h₂ => .inr ⟨hq, h₂⟩⟩
  -- a map to `T` is a multiple of a point of the chart
  refine definableOver_univ_iff.2 fun ι _ x hx => ?_
  obtain ⟨hx₁, n, q, hq, hx₂⟩ := hx
  refine ⟨n, fun v => R ((x v).1, q v), definableOver_univ_iff.1 hRdef ι
    (fun v => ((x v).1, q v)) ⟨hx₁, hq⟩, fun v => ⟨hR _, ?_⟩⟩
  beta_reduce
  by_cases hv : (x v).1 ∈ P
  · have h₁ : R ((x v).1, q v) = τ.symm (E (x v).1 p' (τ.toFun (q v))) :=
      ite_eq_left ⟨hv, (hx₂ v).1⟩
    have h₂ : (x v).2 = (2 ^ n : ℕ) • τ.toFun (q v) := (hx₂ v).2
    rw [h₁, τ.apply_symm (hh.shiftHom_mem_target hT hE (hPJ hv) hp' (hlt _ hv) (hx₂ v).1),
      ite_eq_left hv, h₂, map_nsmul]
  · have h₁ : R ((x v).1, q v) = o := ite_eq_right fun h₂ => hv h₂.1
    rw [h₁, ite_eq_right hv, ← hT.zero_eq, τ.map_zero, smul_zero]

open scoped Classical in
/-- A single endomorphism is definable. -/
theorem IsConvexFun.definableOver_shiftHom' (hh : κ.IsConvexFun lo hi h)
    (hT : κ.IsSlopeGroup h lo hi o τ cls) (hE : IsShiftHom κ h lo hi cls E) {p p' : M}
    (hp : p ∈ Ioo lo hi) (hp' : p' ∈ Ioo lo hi) (hlt : p < p') :
    letI := τ.plotSpace; L.DefinableOver (univ : Set M) (E p p') := by
  let := τ.plotSpace
  have hP : L.IsDefinableSetOver (univ : Set M) {p} := DefinableOver.eq .id (.const_sort p)
  have h₁ := hh.definableOver_shiftHom hT hE hP (singleton_subset_iff.2 hp) hp'
    fun _ h₂ => (mem_singleton_iff.1 h₂) ▸ hlt
  refine (h₁.comp (g := fun t : T => (p, t)) ((DefinableOver.const_sort p).prodMk .id)).congr'
    fun t => ?_
  exact ite_eq_left (mem_singleton p)

omit [DenselyOrdered M] [L.IsOrdered] [L.OrderedStructure M] [L.IsOMinimal M]
  [IsOrderedAddMonoid V] [OrderTopology V] [IsOrderedAddMonoid T] in
/-- Functions that agree near `0` have the same class. -/
theorem IsSlopeGroup.cls_congr (hT : κ.IsSlopeGroup h lo hi o τ cls) {φ ψ : V → V}
    (hφ : letI := κ.plotSpace; L.DefinableOver (univ : Set M) φ)
    (hψ : letI := κ.plotSpace; L.DefinableOver (univ : Set M) ψ)
    (heq : ∀ᶠ y in 𝓝[>] (0 : V), φ y = ψ y) : cls φ = cls ψ :=
  le_antisymm (hT.cls_le _ _ hφ hψ (heq.mono fun _ h₁ => h₁.le))
    (hT.cls_le _ _ hψ hφ (heq.mono fun _ h₁ => h₁.ge))

omit [IsOrderedAddMonoid T] in
/-- The composition of two of the endomorphisms. -/
theorem IsConvexFun.shiftHom_shiftHom (hh : κ.IsConvexFun lo hi h)
    (hT : κ.IsSlopeGroup h lo hi o τ cls) (hE : IsShiftHom κ h lo hi cls E) {p p' p'' : M}
    (hp : p ∈ Ioo lo hi) (hp' : p' ∈ Ioo lo hi) (hp'' : p'' ∈ Ioo lo hi) (hlt : p < p')
    (hlt' : p' < p'') (t : T) : E p p' (E p' p'' t) = E p p'' t := by
  let := κ.plotSpace
  have hsub : Ioo lo hi ⊆ κ.source := Ioo_subset_Ioo hh.lo_le hh.le_hi
  obtain ⟨φ, hφ, rfl⟩ := hT.cls_surjective t
  have h₁ := hφ.comp (hh.definableOver_shift' p' p'')
  rw [hE p' hp' p'' hp'' hlt' φ hφ, hE p hp p' hp' hlt _ h₁, hE p hp p'' hp'' (hlt.trans hlt') φ hφ]
  exact hT.cls_congr (h₁.comp (hh.definableOver_shift' p p'))
    (hφ.comp (hh.definableOver_shift' p p''))
    ((hh.eventually_shift_shift ⟨p, hp, rfl⟩ ⟨p', hp', rfl⟩
      (κ.strictMonoOn (hsub hp) (hsub hp') hlt)).mono fun y hy => congrArg φ hy)

/-- On positive elements of the chart, the value of `E p p''` increases with `p`. -/
theorem IsConvexFun.shiftHom_le_shiftHom (hh : κ.IsConvexFun lo hi h)
    (hT : κ.IsSlopeGroup h lo hi o τ cls) (hE : IsShiftHom κ h lo hi cls E) {p p' p'' : M}
    (hp : p ∈ Ioo lo hi) (hp' : p' ∈ Ioo lo hi) (hp'' : p'' ∈ Ioo lo hi) (hlt : p < p')
    (hlt' : p' < p'') {a : M} (ha : a ∈ τ.source) (hoa : o ≤ a) :
    E p p'' (τ.toFun a) ≤ E p' p'' (τ.toFun a) := by
  rw [← hh.shiftHom_shiftHom hT hE hp hp' hp'' hlt hlt']
  have h₁ := hh.shiftHom_mem_target hT hE hp' hp'' hlt' ha
  obtain ⟨b, hb, hb'⟩ := h₁
  have ho : o ∈ τ.source := hT.zero_eq ▸ ⟨τ.lo_lt_zero, τ.zero_lt_hi⟩
  have h₂ : o ≤ b := by
    rw [← τ.strictMonoOn.le_iff_le ho hb, hb', ← hT.zero_eq, τ.map_zero]
    exact (hh.shiftHom_nonneg_le hT hE hp' hp'' hlt' ha hoa).1
  rw [← hb']
  exact (hh.shiftHom_nonneg_le hT hE hp hp' hlt hb h₂).2

end ShiftHom

variable [NoMinOrder M] [NoMaxOrder M]

/-- **A field from a function that is not linear.** The universe of the field is contained in the
interval on which the function is considered. -/
theorem IsConvexFun.exists_defField (hh : κ.IsConvexFun lo hi h) :
    ∃ (F : Type w) (_ : Field F) (_ : LinearOrder F) (C : DefField L M F),
      IsStrictOrderedRing F ∧ range C.code ⊆ Ioo lo hi := by
  classical
  let := κ.plotSpace
  obtain ⟨lo₁, hi₁, hlo₁, hlt₁, hhi₁, hR⟩ := hh.exists_sub_le_sub
  replace hh := hh.mono hlo₁ hlt₁ hhi₁
  obtain ⟨o, ho₁⟩ := exists_between hlt₁
  -- the group of slopes and its endomorphisms
  obtain ⟨T, _, _, _, τ, cls, hT⟩ := hh.exists_isSlopeGroup hR (o := o) ho₁
  let : TopologicalSpace T := Preorder.topology T
  have : OrderTopology T := ⟨rfl⟩
  have hE₀ : ∀ p p' : M, ∃ E : T →+ T, letI := κ.plotSpace
      p ∈ Ioo lo₁ hi₁ → p' ∈ Ioo lo₁ hi₁ → p < p' → ∀ φ, L.DefinableOver (univ : Set M) φ →
        E (cls φ) = cls fun y =>
          φ (shift h (κ.toFun '' Ioo lo₁ hi₁) (κ.toFun p) (κ.toFun p') y) := fun p p' => by
    by_cases h₁ : p ∈ Ioo lo₁ hi₁ ∧ p' ∈ Ioo lo₁ hi₁ ∧ p < p'
    · obtain ⟨E, hE⟩ := hh.exists_addMonoidHom hT h₁.1 h₁.2.1 h₁.2.2
      exact ⟨E, fun _ _ _ => hE⟩
    · exact ⟨0, fun h₂ h₃ h₄ => absurd ⟨h₂, h₃, h₄⟩ h₁⟩
  choose E hE₁ using hE₀
  have hE : IsShiftHom κ h lo₁ hi₁ cls E := fun p hp p' hp' hlt => hE₁ p p' hp hp' hlt
  have hτsub : τ.source ⊆ Ioo lo₁ hi₁ := Ioo_subset_Ioo hT.lo_le hT.le_hi
  have ho : o ∈ τ.source := hT.zero_eq ▸ ⟨τ.lo_lt_zero, τ.zero_lt_hi⟩
  have hτ₀ : τ.toFun o = 0 := hT.zero_eq ▸ τ.map_zero
  -- a fixed positive point of the chart
  obtain ⟨a₁, hoa₁, ha₁hi⟩ := exists_between ho.2
  have ha₁ : a₁ ∈ τ.source := ⟨ho.1.trans hoa₁, ha₁hi⟩
  let t₁ : T := τ.toFun a₁
  have ht₁ : t₁ ∈ τ.target := ⟨a₁, ha₁, rfl⟩
  have ht₁₀ : 0 < t₁ := by
    rw [← hτ₀]
    exact τ.strictMonoOn ho ha₁ hoa₁
  have hsource : IsInterval τ.source := ⟨τ.lo, τ.hi, τ.lo_lt_zero.trans τ.zero_lt_hi, rfl⟩
  have hslopeSub := hh.definableOver_slopeSub'
  -- the difference of two slopes in the group
  have hτsub' : ∀ c ∈ τ.source, ∀ d ∈ τ.source,
      cls (slopeSub h (κ.toFun c) (κ.toFun d)) = τ.toFun d - τ.toFun c := fun c hc d hd => by
    rw [hT.toFun_eq c hc, hT.toFun_eq d hd, ← hT.cls_sub (hslopeSub o d) (hslopeSub o c)]
    refine congrArg cls (funext fun y => ?_)
    simp only [slopeSub]
    abel
  -- some of the endomorphisms do not vanish
  obtain ⟨p₀, hp₀, p', hp', hpp', hpos⟩ : ∃ p₀ ∈ Ioo lo₁ hi₁, ∃ p' ∈ Ioo lo₁ hi₁, p₀ < p' ∧
      0 < E p₀ p' t₁ := by
    obtain ⟨p, hp, p', hp', c, hc, d, hd, hcd, hns⟩ := hh.exists_not_isSmall_comp_shift
      ⟨lo₁, o, ho₁.1, rfl⟩ ⟨o, hi₁, ho₁.2, rfl⟩ hsource (Ioo_subset_Ioo_right ho₁.2.le)
      (Ioo_subset_Ioo_left ho₁.1.le) hτsub fun p hp p' hp' => hp.2.trans hp'.1
    have hp₁ : p ∈ Ioo lo₁ hi₁ := ⟨hp.1, hp.2.trans ho₁.2⟩
    have hp₂ : p' ∈ Ioo lo₁ hi₁ := ⟨ho₁.1.trans hp'.1, hp'.2⟩
    have hlt := hp.2.trans hp'.1
    refine ⟨p, hp₁, p', hp₂, hlt, lt_of_le_of_ne
      (hh.shiftHom_nonneg_le hT hE hp₁ hp₂ hlt ha₁ hoa₁.le).1 fun h₀ => hns ?_⟩
    have h₁ : ∀ a ∈ τ.source, E p p' (τ.toFun a) = 0 := fun a ha =>
      τ.apply_eq_zero_of_apply_eq_zero (hh.definableOver_shiftHom' hT hE hp₁ hp₂ hlt) ht₁ ht₁₀
        h₀.symm ⟨a, ha, rfl⟩
    refine (hT.cls_eq_zero _ (DefinableOver.comp (hslopeSub c d)
      (hh.definableOver_shift' p p'))).1 ?_
    rw [← hE p hp₁ p' hp₂ hlt _ (hslopeSub c d), hτsub' c hc d hd, map_sub, h₁ c hc, h₁ d hd,
      sub_zero]
  have hP : Ioo p₀ p' ⊆ Ioo lo₁ hi₁ := Ioo_subset_Ioo hp₀.1.le hp'.2.le
  have hpos' : ∀ p ∈ Ioo p₀ p', 0 < E p p' t₁ := fun p hp =>
    hpos.trans_le (hh.shiftHom_le_shiftHom hT hE hp₀ (hP hp) hp' hp.1 hp.2 ha₁ hoa₁.le)
  -- the value of the endomorphisms at the fixed point is strictly increasing
  have hmono : ∀ p ∈ Ioo p₀ p', ∀ q ∈ Ioo p₀ p', p < q → E p p' t₁ < E q p' t₁ := by
    intro p hp q hq hpq
    refine lt_of_le_of_ne (hh.shiftHom_le_shiftHom hT hE (hP hp) (hP hq) hp' hpq hq.2 ha₁ hoa₁.le)
      fun heq => ?_
    have hsub : Ioo p q ⊆ Ioo p₀ p' := Ioo_subset_Ioo hp.1.le hq.2.le
    -- the value is constant between `p` and `q`
    have hconst : ∀ r ∈ Ioo p q, E r p' t₁ = E q p' t₁ := fun r hr => le_antisymm
      (hh.shiftHom_le_shiftHom hT hE (hP (hsub hr)) (hP hq) hp' hr.2 hq.2 ha₁ hoa₁.le)
      (heq ▸ hh.shiftHom_le_shiftHom hT hE (hP hp) (hP (hsub hr)) hp' hr.1 (hsub hr).2 ha₁ hoa₁.le)
    obtain ⟨r, hr, r', hr', hrr', c, hc, d, hd, hcd, hns⟩ :=
      hh.exists_not_isSmall_sub_comp_shift ⟨p, q, hpq, rfl⟩ hsource (hsub.trans hP) hτsub
    have hr₁ := hP (hsub hr)
    have hr₂ := hP (hsub hr')
    -- the endomorphism `E r r' - 1` vanishes at a positive point of the chart
    have h₁ : ∀ a ∈ τ.source, (E r r' - AddMonoidHom.id T) (τ.toFun a) = 0 := fun a ha => by
      let := τ.plotSpace
      have := τ.definableOrderedAdd
      refine τ.apply_eq_zero_of_apply_eq_zero (t := E r' p' t₁)
        ((hh.definableOver_shiftHom' hT hE hr₁ hr₂ hrr').sub_ordered .id)
        (hh.shiftHom_mem_target hT hE hr₂ hp' (hsub hr').2 ha₁) (hpos' r' (hsub hr')) ?_
          ⟨a, ha, rfl⟩
      rw [AddMonoidHom.sub_apply, AddMonoidHom.id_apply,
        hh.shiftHom_shiftHom hT hE hr₁ hr₂ hp' hrr' (hsub hr').2, hconst r hr, hconst r' hr',
        sub_self]
    refine hns ((hT.cls_eq_iff (DefinableOver.comp (hslopeSub c d) (hh.definableOver_shift' r r'))
      (hslopeSub c d)).1 ?_)
    have h₂ : (E r r' - AddMonoidHom.id T) (cls (slopeSub h (κ.toFun c) (κ.toFun d))) = 0 := by
      rw [hτsub' c hc d hd, map_sub, h₁ c hc, h₁ d hd, sub_zero]
    rw [← hE r hr₁ r' hr₂ hrr' _ (hslopeSub c d)]
    exact sub_eq_zero.1 h₂
  -- the infinite family of endomorphisms
  have hτlo : lo < τ.zero := hT.zero_eq ▸ hlo₁.trans_lt ho₁.1
  have hτhi : τ.zero < hi := hT.zero_eq ▸ ho₁.2.trans_le hhi₁
  refine τ.exists_defField (P := Ioo p₀ p') ⟨p₀, p', hpp', rfl⟩ ht₁₀
    (Λ := fun p t => if p ∈ Ioo p₀ p' then E p p' t else 0)
    (hh.definableOver_shiftHom hT hE (isDefinableSetOver_Ioo _ _) hP hp' fun p hp => hp.2)
    (fun p hp x y _ _ _ => ?_) (fun p hp q hq hpq => ?_) hτlo hτhi
  · simp only [ite_eq_left hp, map_add]
  · let := τ.plotSpace
    have := τ.definableOrderedAdd
    have h₁ := τ.eventually_apply_pos (l := E q p' - E p p')
      ((hh.definableOver_shiftHom' hT hE (hP hq) hp' hq.2).sub_ordered
        (hh.definableOver_shiftHom' hT hE (hP hp) hp' hp.2)) ht₁ ht₁₀
      (sub_pos.2 (hmono p hp q hq hpq))
    refine h₁.mono fun x hx => ?_
    simp only [ite_eq_left hp, ite_eq_left hq]
    exact sub_pos.1 hx

end IntervalChart

end P0109.General
