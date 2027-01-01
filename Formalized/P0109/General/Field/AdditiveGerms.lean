module

public import Formalized.P0109.General.Field.ChartedGroup
import Formalized.P0109.General.Field.ChartInterval
import Formalized.P0109.General.Field.ImplicitFunction
import Mathlib.Topology.Algebra.Group.Order

/-!
# Additive functions near `0`

Let `V` be an ordered abelian group with a chart from an interval of the o-minimal structure `M`. We
consider definable functions `l` from `V` to `V` that are additive near `0`.

* Let `l` be additive on `[0, δ)` (`IsAddUpTo`). If it is positive at one point, then it is strictly
  increasing (`IntervalChart.strictMonoOn_of_apply_pos`). It is continuous
  (`IntervalChart.continuousOn_of_sub_eq`), so it takes all values between `0` and `l b`
  (`IntervalChart.exists_apply_eq_of_add`). Two such functions that agree at one point `x > 0` are
  equal on `[0, δ)` (`IntervalChart.eqOn_of_apply_eq`).
* `IntervalChart.IsEndGerm`: the definable functions that are additive in a neighbourhood of `0`.
  They are closed under addition and composition. Such a function vanishes near `0`, or it has an
  inverse function of the same kind (`IntervalChart.IsEndGerm.exists_inverse`).

In the file `EndGerms` the germs of these functions are the elements of a division ring. In the end,
this ring is the definable field that we are looking for.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set Filter Topology

universe u v w

namespace P0109.General

variable {L : Language.{u, v}} {M : Type w} [LinearOrder M] [DenselyOrdered M] [L.IsOrdered]
  [L.Structure M] [L.OrderedStructure M] [L.IsOMinimal M] {V : Type w} [AddCommGroup V]
  [LinearOrder V] [IsOrderedAddMonoid V] [TopologicalSpace V] [OrderTopology V]

namespace IntervalChart

variable (κ : IntervalChart L M V)

section Additive

variable {κ} {l l' : V → V} {δ : V}

/-- A definable additive function on `[0, δ)` that is positive at one point is strictly
increasing. -/
theorem strictMonoOn_of_apply_pos (hl : letI := κ.plotSpace; L.DefinableOver (univ : Set M) l)
    (hδ : δ ∈ κ.target) (hadd : IsAddUpTo δ l) {x : V} (hx : x ∈ Ioo 0 δ) (hpos : 0 < l x) :
    StrictMonoOn l (Ico 0 δ) := by
  have h₀ : (0 : V) ∈ Ico 0 δ := ⟨le_rfl, hx.1.trans hx.2⟩
  have h₁ := hadd.apply_zero h₀.2
  rcases κ.eq_zero_or_strictMonoOn hl h₀.2 hδ hadd with h | h | h
  · exact absurd (h x ⟨hx.1.le, hx.2⟩) hpos.ne'
  · exact h
  · have h₂ := h h₀ ⟨hx.1.le, hx.2⟩ hx.1
    rw [h₁] at h₂
    exact absurd h₂ hpos.not_gt

/-- A definable additive function on `[0, δ)` that is positive near `0` is strictly increasing. -/
theorem strictMonoOn_of_eventually_pos
    (hl : letI := κ.plotSpace; L.DefinableOver (univ : Set M) l) (hδ₀ : 0 < δ) (hδ : δ ∈ κ.target)
    (hadd : IsAddUpTo δ l) (hpos : ∀ᶠ x in 𝓝[>] (0 : V), 0 < l x) : StrictMonoOn l (Ico 0 δ) := by
  have := κ.neBot_nhdsGT_zero
  obtain ⟨x, hx, hx'⟩ := (hpos.and (Ioo_mem_nhdsGT hδ₀)).exists
  exact strictMonoOn_of_apply_pos hl hδ hadd hx' hx

/-- Two definable additive functions on `[0, δ)` that agree at one point are equal. -/
theorem eqOn_of_apply_eq (hl : letI := κ.plotSpace; L.DefinableOver (univ : Set M) l)
    (hl' : letI := κ.plotSpace; L.DefinableOver (univ : Set M) l') (hδ : δ ∈ κ.target)
    (hadd : IsAddUpTo δ l) (hadd' : IsAddUpTo δ l') {x : V} (hx : x ∈ Ioo 0 δ)
    (heq : l x = l' x) : EqOn l l' (Ico 0 δ) := by
  let := κ.plotSpace
  have := κ.definableOrderedAdd
  have h₀ : (0 : V) ∈ Ico 0 δ := ⟨le_rfl, hx.1.trans hx.2⟩
  have h₁ : l 0 - l' 0 = 0 := (hadd.sub hadd').apply_zero h₀.2
  rcases κ.eq_zero_or_strictMonoOn (l := fun x => l x - l' x) (hl.sub_ordered hl') h₀.2 hδ
    (hadd.sub hadd') with h | h | h
  · exact fun y hy => sub_eq_zero.1 (h y hy)
  all_goals
    have h₂ := h h₀ ⟨hx.1.le, hx.2⟩ hx.1
    simp only [h₁, heq, sub_self, lt_irrefl] at h₂

/-- Let `m` be a definable additive function on `[0, δ)`. If the increments of a function `f` on a
set `J` are the values of `m`, then `f` is continuous on `J`. -/
theorem continuousOn_of_sub_eq {f m : V → V}
    (hm : letI := κ.plotSpace; L.DefinableOver (univ : Set M) m) (hδ : 0 < δ)
    (hadd : IsAddUpTo δ m) {J : Set V}
    (h : ∀ x ∈ J, ∀ x' ∈ J, x ≤ x' → x' - x < δ → f x' - f x = m (x' - x)) : ContinuousOn f J := by
  have := κ.densely
  have : Nontrivial V := ⟨δ, 0, hδ.ne'⟩
  have h₀ := hadd.apply_zero hδ
  have h₁ : ContinuousWithinAt m (Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, h₀]
    exact κ.tendsto_zero_of_add hm hδ hadd
  intro x hx
  have h₂ : Tendsto (fun x' : V => |x' - x|) (𝓝[J] x) (𝓝[≥] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun x' => abs_nonneg _⟩
    have h₃ : Tendsto (fun x' : V => |x' - x|) (𝓝 x) (𝓝 |x - x|) :=
      (continuous_id.sub continuous_const).abs.tendsto x
    rw [sub_self, abs_zero] at h₃
    exact h₃.mono_left nhdsWithin_le_nhds
  have h₃ := (h₁.tendsto.comp h₂).abs
  rw [h₀, abs_zero] at h₃
  refine tendsto_sub_nhds_zero_iff.1 (tendsto_zero_iff_abs_tendsto_zero _ |>.2 (h₃.congr' ?_))
  filter_upwards [self_mem_nhdsWithin, (eventually_abs_sub_lt x hδ).filter_mono nhdsWithin_le_nhds]
    with x' hx' hlt
  change |m (|x' - x|)| = |f x' - f x|
  rcases le_total x x' with h₄ | h₄
  · rw [abs_of_nonneg (sub_nonneg.2 h₄)] at hlt ⊢
    rw [h x hx x' hx' h₄ hlt]
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h₄)] at hlt ⊢
    rw [← h x' hx' x hx h₄ hlt, abs_sub_comm]

/-- **Intermediate values.** If a definable function `l` is additive on `[0, δ)`, then it takes on
`[0, b)` all values between `0` and `l b`. -/
theorem exists_apply_eq_of_add (hl : letI := κ.plotSpace; L.DefinableOver (univ : Set M) l)
    (hδ : δ ∈ κ.target) (hadd : IsAddUpTo δ l) {b y : V} (hb : b ∈ Ioo 0 δ) (hy : y ∈ κ.target)
    (hy₀ : 0 ≤ y) (hyb : y < l b) : ∃ x ∈ Ico 0 b, l x = y := by
  let := κ.plotSpace
  have := κ.definableOrderedAdd
  have hδ₀ : 0 < δ := hb.1.trans hb.2
  have hl₀ := hadd.apply_zero hδ₀
  have hcont : ContinuousOn l (Icc 0 b) := continuousOn_of_sub_eq hl hδ₀ hadd
    fun x hx x' hx' h _ => sub_eq_iff_eq_add'.2 (by
      rw [← hadd x (x' - x) hx.1 (sub_nonneg.2 h) (by
        rw [add_sub_cancel]
        exact hx'.2.trans_lt hb.2), add_sub_cancel])
  obtain ⟨x, hx, hxy⟩ := κ.exists_apply_eq_zero (g := fun x => l x - y)
    (hl.sub_ordered (κ.definableOver_const hy)) κ.zero_mem_target
    (κ.mem_target_of_mem_Icc κ.zero_mem_target hδ ⟨hb.1.le, hb.2.le⟩) hb.1.le
    (hcont.sub continuousOn_const) (by simpa [hl₀] using hy₀) (sub_nonneg.2 hyb.le)
  have hxy' := sub_eq_zero.1 hxy
  exact ⟨x, ⟨hx.1, hx.2.lt_of_ne fun h => hyb.ne' (h ▸ hxy')⟩, hxy'⟩

end Additive

/-- A definable function that is additive in a neighbourhood of `0`. -/
structure IsEndGerm (l : V → V) : Prop where
  definable : letI := κ.plotSpace; L.DefinableOver (univ : Set M) l
  exists_add : ∃ δ > 0, ∀ x y, |x| < δ → |y| < δ → l (x + y) = l x + l y

namespace IsEndGerm

variable {κ} {l l' : V → V}

omit [TopologicalSpace V] [OrderTopology V] in
theorem add (hl : κ.IsEndGerm l) (hl' : κ.IsEndGerm l') : κ.IsEndGerm fun x => l x + l' x := by
  let := κ.plotSpace
  have := κ.definableOrderedAdd
  obtain ⟨δ, hδ, h₁⟩ := hl.exists_add
  obtain ⟨δ', hδ', h₂⟩ := hl'.exists_add
  refine ⟨hl.definable.add_ordered hl'.definable, min δ δ', lt_min hδ hδ', fun x y hx hy => ?_⟩
  rw [h₁ x y (hx.trans_le (min_le_left _ _)) (hy.trans_le (min_le_left _ _)),
    h₂ x y (hx.trans_le (min_le_right _ _)) (hy.trans_le (min_le_right _ _))]
  abel

/-- A definable function that is additive near `0` is continuous at `0`. -/
theorem tendsto (hl : κ.IsEndGerm l) : Tendsto l (𝓝 0) (𝓝 0) := by
  obtain ⟨δ, hδ, hadd⟩ := hl.exists_add
  have h₀ : l 0 = 0 := by simpa using hadd 0 0 (by simpa using hδ) (by simpa using hδ)
  have hright : Tendsto l (𝓝[>] 0) (𝓝 0) := κ.tendsto_zero_of_add hl.definable hδ (.of_abs hadd)
  have hneg : ∀ x, |x| < δ → l x = -l (-x) := fun x hx => by
    have h₁ := hadd x (-x) hx (by rwa [abs_neg])
    rw [add_neg_cancel, h₀] at h₁
    exact eq_neg_of_add_eq_zero_left h₁.symm
  have hleft : Tendsto l (𝓝[<] 0) (𝓝 0) := by
    have h₁ : Tendsto (fun x : V => -x) (𝓝[<] 0) (𝓝[>] 0) := by
      simpa using tendsto_neg_nhdsLT (a := (0 : V))
    have h₂ : Tendsto (fun x => -l (-x)) (𝓝[<] 0) (𝓝 0) := by
      simpa using (hright.comp h₁).neg
    refine h₂.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.2 hδ)] with x hx
    refine (hneg x ?_).symm
    rw [abs_of_neg hx.2]
    exact neg_lt_of_neg_lt hx.1
  have h₃ : Tendsto l (pure 0 ⊔ (𝓝[<] 0 ⊔ 𝓝[>] 0)) (𝓝 0) :=
    tendsto_sup.2 ⟨tendsto_pure_left.2 fun s hs => h₀.symm ▸ mem_of_mem_nhds hs,
      tendsto_sup.2 ⟨hleft, hright⟩⟩
  rwa [nhdsLT_sup_nhdsGT, pure_sup_nhdsNE] at h₃

theorem comp (hl : κ.IsEndGerm l) (hl' : κ.IsEndGerm l') : κ.IsEndGerm (l ∘ l') := by
  let := κ.plotSpace
  have := κ.densely
  obtain ⟨δ, hδ, h₁⟩ := hl.exists_add
  obtain ⟨δ', hδ', h₂⟩ := hl'.exists_add
  have h₃ : ∀ᶠ x in 𝓝 (0 : V), |l' x| < δ := by
    have h₄ := (continuous_abs.tendsto (0 : V)).comp hl'.tendsto
    rw [abs_zero] at h₄
    exact h₄.eventually (gt_mem_nhds hδ)
  have : Nontrivial V := ⟨δ, 0, hδ.ne'⟩
  obtain ⟨δ'', hδ'', h₄⟩ := (nhds_basis_zero_abs_lt V).eventually_iff.1 h₃
  refine ⟨hl.definable.comp hl'.definable, min δ' δ'', lt_min hδ' hδ'', fun x y hx hy => ?_⟩
  change l (l' (x + y)) = l (l' x) + l (l' y)
  rw [h₂ x y (hx.trans_le (min_le_left _ _)) (hy.trans_le (min_le_left _ _)),
    h₁ _ _ (h₄ (hx.trans_le (min_le_right _ _))) (h₄ (hy.trans_le (min_le_right _ _)))]

omit [DenselyOrdered M] [L.IsOrdered] [L.OrderedStructure M] [L.IsOMinimal M]
  [TopologicalSpace V] [OrderTopology V] in
theorem apply_zero (hl : κ.IsEndGerm l) : l 0 = 0 := by
  obtain ⟨δ, hδ, hadd⟩ := hl.exists_add
  simpa using hadd 0 0 (by simpa using hδ) (by simpa using hδ)

omit [DenselyOrdered M] [L.IsOrdered] [L.OrderedStructure M] [L.IsOMinimal M] in
theorem eventually_apply_neg (hl : κ.IsEndGerm l) : ∀ᶠ x in 𝓝 (0 : V), l (-x) = -l x := by
  obtain ⟨δ, hδ, hadd⟩ := hl.exists_add
  filter_upwards [eventually_abs_sub_lt 0 hδ] with x hx
  rw [sub_zero] at hx
  have h₁ := hadd x (-x) hx (by rwa [abs_neg])
  rw [add_neg_cancel, hl.apply_zero] at h₁
  exact eq_neg_of_add_eq_zero_right h₁.symm

omit [DenselyOrdered M] [L.IsOrdered] [L.OrderedStructure M] [L.IsOMinimal M] in
/-- Two definable functions that are additive near `0` and agree at the right of `0` are equal
near `0`. -/
theorem eventually_eq_of_nhdsGT (hl : κ.IsEndGerm l) (hl' : κ.IsEndGerm l')
    (h : ∀ᶠ x in 𝓝[>] (0 : V), l x = l' x) : ∀ᶠ x in 𝓝 (0 : V), l x = l' x := by
  have h₁ : ∀ᶠ x in 𝓝[<] (0 : V), l x = l' x := by
    have h₂ : Tendsto (fun x : V => -x) (𝓝[<] 0) (𝓝[>] 0) := by
      simpa using tendsto_neg_nhdsLT (a := (0 : V))
    filter_upwards [h₂.eventually h, hl.eventually_apply_neg.filter_mono nhdsWithin_le_nhds,
      hl'.eventually_apply_neg.filter_mono nhdsWithin_le_nhds] with x h₃ h₄ h₅
    rwa [h₄, h₅, neg_inj] at h₃
  rw [← pure_sup_nhdsNE, ← nhdsLT_sup_nhdsGT, eventually_sup, eventually_sup]
  exact ⟨by rw [eventually_pure, hl.apply_zero, hl'.apply_zero], h₁, h⟩

omit [L.IsOrdered] [L.OrderedStructure M] [L.IsOMinimal M] [IsOrderedAddMonoid V]
  [TopologicalSpace V] [OrderTopology V] in
theorem id : κ.IsEndGerm fun x => x := by
  let := κ.plotSpace
  obtain ⟨m, hm₁, hm₂⟩ := exists_between κ.zero_lt_hi
  have h₁ := κ.strictMonoOn κ.zero_mem_source ⟨κ.lo_lt_zero.trans hm₁, hm₂⟩ hm₁
  rw [κ.map_zero] at h₁
  exact ⟨.id, κ.toFun m, h₁, fun _ _ _ _ => rfl⟩

omit [TopologicalSpace V] [OrderTopology V] in
theorem neg (hl : κ.IsEndGerm l) : κ.IsEndGerm fun x => -l x := by
  let := κ.plotSpace
  have := κ.definableOrderedAdd
  obtain ⟨δ, hδ, hadd⟩ := hl.exists_add
  exact ⟨hl.definable.neg_ordered, δ, hδ, fun x y hx hy => by rw [hadd x y hx hy, neg_add]⟩

omit [TopologicalSpace V] [OrderTopology V] in
theorem zero : κ.IsEndGerm fun _ => (0 : V) := by
  simpa only [add_neg_cancel] using (id (κ := κ)).add id.neg

/-- **The inverse function.** If a definable function is additive near `0` and does not vanish near
`0`, then it has an inverse function near `0`, and the inverse function is definable and additive
near `0`, too. -/
theorem exists_inverse (hl : κ.IsEndGerm l) (hne : ¬ ∀ᶠ x in 𝓝[>] (0 : V), l x = 0) :
    ∃ l', κ.IsEndGerm l' ∧ (∀ᶠ x in 𝓝 (0 : V), l (l' x) = x) ∧
      ∀ᶠ x in 𝓝 (0 : V), l' (l x) = x := by
  let := κ.plotSpace
  have := κ.definableOrderedAdd
  have hκ := κ.definableOver_toFun
  obtain ⟨δ, hδ, hadd⟩ := hl.exists_add
  have hneg : ∀ x, |x| < δ → l (-x) = -l x := fun x hx => by
    have h₁ := hadd x (-x) hx (by rwa [abs_neg])
    rw [add_neg_cancel, hl.apply_zero] at h₁
    exact eq_neg_of_add_eq_zero_right h₁.symm
  -- three points `0 < κ c < κ b < κ a < δ`, each one is half of the next one
  obtain ⟨a, ha, -, ha₀, haδ⟩ := κ.exists_apply_lt hδ
  obtain ⟨b, hb, hba⟩ := κ.exists_two_nsmul_eq ha
  obtain ⟨c, hc, hcb⟩ := κ.exists_two_nsmul_eq hb
  have hb₀ : 0 < κ.toFun b := (nsmul_pos_iff two_ne_zero).1 (hba.symm ▸ ha₀)
  have hc₀ : 0 < κ.toFun c := (nsmul_pos_iff two_ne_zero).1 (hcb.symm ▸ hb₀)
  rw [two_nsmul] at hba hcb
  have hba' : κ.toFun b < κ.toFun a := hba ▸ lt_add_of_pos_left _ hb₀
  have hcb' : κ.toFun c < κ.toFun b := hcb ▸ lt_add_of_pos_left _ hc₀
  have hadd' : IsAddUpTo (κ.toFun a) l := (IsAddUpTo.of_abs hadd).mono haδ.le
  -- the function `l` has no zero in `(0, κ a)`, and it is injective on `(-κ b, κ b)`
  have hne₀ : ∀ x ∈ Ioo 0 (κ.toFun a), l x ≠ 0 := by
    rcases κ.eq_zero_or_strictMonoOn hl.definable ha₀ ⟨a, ha, rfl⟩ hadd' with h | h | h
    · exact absurd (by filter_upwards [Ioo_mem_nhdsGT ha₀] with x hx using h x ⟨hx.1.le, hx.2⟩) hne
    · exact fun x hx => (hl.apply_zero ▸ h ⟨le_rfl, ha₀⟩ ⟨hx.1.le, hx.2⟩ hx.1).ne'
    · exact fun x hx => (hl.apply_zero ▸ h ⟨le_rfl, ha₀⟩ ⟨hx.1.le, hx.2⟩ hx.1).ne
  have hker : ∀ x, |x| < κ.toFun a → l x = 0 → x = 0 := fun x hx h => by
    rcases lt_trichotomy x 0 with h₁ | h₁ | h₁
    · refine absurd ?_ (hne₀ (-x) ⟨neg_pos.2 h₁, by rwa [abs_of_neg h₁] at hx⟩)
      rw [hneg x (hx.trans haδ), h, neg_zero]
    · exact h₁
    · exact absurd h (hne₀ x ⟨h₁, by rwa [abs_of_pos h₁] at hx⟩)
  have hinj : ∀ x y, |x| < κ.toFun b → |y| < κ.toFun b → l x = l y → x = y :=
    fun x y hx hy hxy => by
      have hx' := hx.trans (hba'.trans haδ)
      have hy' := hy.trans (hba'.trans haδ)
      refine sub_eq_zero.1 (hker _ ((abs_sub x y).trans_lt (hba ▸ add_lt_add hx hy)) ?_)
      rw [sub_eq_add_neg, hadd _ _ hx' (by rwa [abs_neg]), hneg y hy', hxy, add_neg_cancel]
  -- the values of `l` on `(-κ c, κ c)` are a neighbourhood of `0`
  obtain ⟨η, hη, himg⟩ : ∃ η > 0, ∀ y, |y| < η → ∃ x, |x| < κ.toFun c ∧ l x = y := by
    have hca : κ.toFun c ∈ Ioo 0 (κ.toFun a) := ⟨hc₀, hcb'.trans hba'⟩
    obtain ⟨d, hd, -, hd₀, hdl⟩ := κ.exists_apply_lt (abs_pos.2 (hne₀ _ hca))
    have h₀ : ∀ y, 0 ≤ y → y < κ.toFun d → ∃ x, |x| < κ.toFun c ∧ l x = y := fun y hy hyd => by
      have hyκ : y ∈ κ.target :=
        κ.ordConnected.out κ.zero_mem_target ⟨d, hd, rfl⟩ ⟨hy, hyd.le⟩
      rcases abs_choice (l (κ.toFun c)) with h | h
      · obtain ⟨x, hx, hxy⟩ := exists_apply_eq_of_add hl.definable ⟨a, ha, rfl⟩ hadd' hca hyκ hy
          (hyd.trans (h ▸ hdl))
        exact ⟨x, (abs_of_nonneg hx.1).trans_lt hx.2, hxy⟩
      · obtain ⟨x, hx, hxy⟩ := exists_apply_eq_of_add (κ := κ) (l := fun x => -l x)
          hl.definable.neg_ordered ⟨a, ha, rfl⟩ hadd'.neg hca hyκ hy (hyd.trans (h ▸ hdl))
        have hx' : |x| < κ.toFun c := (abs_of_nonneg hx.1).trans_lt hx.2
        exact ⟨-x, by rwa [abs_neg], by rw [hneg x (hx'.trans (hca.2.trans haδ)), hxy]⟩
    refine ⟨κ.toFun d, hd₀, fun y hy => ?_⟩
    rcases le_total 0 y with h | h
    · exact h₀ y h (by rwa [abs_of_nonneg h] at hy)
    · obtain ⟨x, hx, hxy⟩ := h₀ (-y) (neg_nonneg.2 h) (by rwa [abs_of_nonpos h] at hy)
      exact ⟨-x, by rwa [abs_neg], by rw [hneg x (hx.trans (hca.2.trans haδ)), hxy, neg_neg]⟩
  -- the inverse function
  obtain ⟨l', hl'def, hl'⟩ : ∃ l' : V → V, L.DefinableOver (univ : Set M) l' ∧
      ∀ x, |x| < κ.toFun b → l' (l x) = x := by
    have : Nonempty M := ⟨κ.zero⟩
    have hκ' : L.DefinableOver (univ : Set M) fun z : V × M => κ.toFun z.2 := hκ.comp .snd
    have hκb : L.DefinableOver (univ : Set M) fun _ : V × M => κ.toFun b :=
      hκ.comp (.const_sort b)
    obtain ⟨q, hq, hq'⟩ := exists_definableOver_of_unique (L := L) (M := M) (X := V)
      (P := fun y m => ((κ.lo < m ∧ m < κ.hi) ∧ -κ.toFun b < κ.toFun m ∧
        κ.toFun m < κ.toFun b) ∧ l (κ.toFun m) = y)
      (.and (.and (.and (.lt (.const_sort κ.lo) .snd) (.lt .snd (.const_sort κ.hi)))
        (.and (hκb.neg_ordered.lt_ordered hκ') (hκ'.lt_ordered hκb)))
          ((hl.definable.comp hκ').eq_ordered .fst))
    refine ⟨fun y => κ.toFun (q y), hκ.comp hq, fun x hx => ?_⟩
    obtain ⟨hx₁, hx₂⟩ := abs_lt.1 hx
    obtain ⟨m, hm, rfl⟩ := κ.ordConnected.out (κ.neg_mem _ ⟨b, hb, rfl⟩) ⟨b, hb, rfl⟩
      ⟨hx₁.le, hx₂.le⟩
    exact congrArg κ.toFun (hq' _ m ⟨⟨hm, hx₁, hx₂⟩, rfl⟩ fun m' hm' =>
      κ.strictMonoOn.injOn hm'.1.1 hm (hinj _ _ (abs_lt.2 hm'.1.2) hx hm'.2))
  refine ⟨l', ⟨hl'def, η, hη, fun y y' hy hy' => ?_⟩, ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := himg y hy
    obtain ⟨x', hx', rfl⟩ := himg y' hy'
    have hcδ := hcb'.trans (hba'.trans haδ)
    rw [← hadd x x' (hx.trans hcδ) (hx'.trans hcδ), hl' x (hx.trans hcb'),
      hl' x' (hx'.trans hcb'), hl' _ ((abs_add_le x x').trans_lt (hcb ▸ add_lt_add hx hx'))]
  · filter_upwards [eventually_abs_sub_lt 0 hη] with y hy
    rw [sub_zero] at hy
    obtain ⟨x, hx, rfl⟩ := himg y hy
    rw [hl' x (hx.trans hcb')]
  · filter_upwards [eventually_abs_sub_lt 0 hb₀] with x hx
    rw [sub_zero] at hx
    exact hl' x hx

end IsEndGerm

end IntervalChart

end P0109.General
