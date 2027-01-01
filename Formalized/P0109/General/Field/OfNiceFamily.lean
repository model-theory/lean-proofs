module

public import Formalized.P0109.General.Field.GermGroup
public import Formalized.P0109.General.Field.Letters
public import Formalized.P0109.General.Field.SlopeGroup
public import Formalized.P0109.General.Field.Transport
import Formalized.P0109.General.Field.ChartMaps
import Formalized.P0109.General.Field.Crossing
import Formalized.P0109.General.Field.ImplicitFunction

/-!
# A field from a nice family of functions

Let `F` be a nice family of functions in an o-minimal structure `M`, with slopes in an interval `A`
of `M`. We show that there is a definable ordered field whose universe is contained in `A`
(`IsNiceFamily.exists_defField`). It is real closed by `DefField.isRealClosed` in the file
`Induced`.

* The quotients of lines through one point are germs of increasing functions that fix this point.
  They form a group with a total order (`exists_germGroup`). If we divide by the germs that are
  smaller than all quotients of two lines, then the slopes become a chart of an ordered abelian
  group `V` (`IsNiceFamily.exists_intervalChart`).
* So we may add slopes, and with the help of `F` also the coordinates of points
  (`IsNiceFamily.exists_transport`). If all lines are additive near their points, then the lines
  through one point are infinitely many endomorphisms of `V`, and we get a field
  (`IsNiceFamily.exists_defField_of_isAddNearZero`). Otherwise there is a line that is nowhere
  additive, and we get a field from this line (`IsNiceFamily.exists_defField_of_not_isAddNearZero`).

This is a part of the trichotomy theorem of Y. Peterzil and S. Starchenko, *A trichotomy theorem for
o-minimal structures*, Proc. London Math. Soc. (3) 77 (1998), 481–523. We do not need the whole
theorem, because in a group the lines are given.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set Filter Topology

universe u v w

namespace P0109.General.IsNiceFamily

variable {L : Language.{u, v}} {M : Type w} [LinearOrder M] [DenselyOrdered M] [NoMinOrder M]
  [NoMaxOrder M] [L.IsOrdered] [L.Structure M] [L.OrderedStructure M] [L.IsOMinimal M]
  [TopologicalSpace M] [OrderTopology M] {X Y A : Set M} {F : M → M → M → M → M}

omit [NoMinOrder M] in
/-- **An ordered abelian group from the lines through a point.** Let `f a`, for `a` in an interval,
be the lines through `(i, j)`, and let `e s` and `G c` be lines from two other nice families,
through `(l, i)` and `(j, k)`, such that changes of the slopes of `f` and `e`, and of `f` and `G`,
can be compared. Then the slopes of the lines `f a` are the chart of an ordered abelian group. -/
theorem exists_intervalChart_of_isGoodPair {W Z : Set M} {S S' : Type w} [LinearOrder S]
    [TopologicalSpace S] [PlotSpace L M S] [IsSort L M S] [LinearOrder S'] [TopologicalSpace S']
    [PlotSpace L M S'] [IsSort L M S'] {E : Set S} {C : Set S'} {e : M → M → S → M → M}
    {G : M → M → S' → M → M} (hF : IsNiceFamily L X Y A F) (he : IsNiceFamily L W X E e)
    (hG : IsNiceFamily L Y Z C G) (hE : E.Nonempty) (hC : C.Nonempty)
    (hFG : IsGoodPair X Y Z A C F G) (heF : IsGoodPair W X Y E A e F) :
    ∃ (V : Type w) (_ : AddCommGroup V) (_ : LinearOrder V) (_ : IsOrderedAddMonoid V)
      (κ : IntervalChart L M V), κ.source ⊆ A := by
  obtain ⟨i, hi⟩ := hF.isInterval_source.nonempty
  obtain ⟨j, hj⟩ := hF.isInterval_target.nonempty
  obtain ⟨l, hl⟩ := he.isInterval_source.nonempty
  obtain ⟨k, hk⟩ := hG.isInterval_target.nonempty
  have : Nonempty M := ⟨i⟩
  obtain ⟨s, hs⟩ := hE
  obtain ⟨γ, hγ⟩ := hC
  obtain ⟨lo, hi', hlohi, hA⟩ := hF.isInterval_slopes
  obtain ⟨o, ho₁⟩ := exists_between hlohi
  have ho : o ∈ A := hA ▸ ho₁
  -- the lines through `(i, j)`
  let f : M → M → M := fun a => F i j a
  have hfdef : L.DefinableOver (univ : Set M) fun p : M × M => f p.1 p.2 := hF.definable_lines i j
  have hfmap : ∀ a ∈ A, map (f a) (𝓝[>] i) = 𝓝[>] j := fun a ha => hF.map_nhdsGT hi hj ha
  have hft : ∀ a ∈ A, Tendsto (f a) (𝓝[>] i) (𝓝[>] j) := fun a ha => (hfmap a ha).le
  have hAdef : L.DefinableOver (univ : Set M) fun x : M => x ∈ A :=
    hF.isInterval_slopes.isDefinableSetOver
  have hXi : X ∈ 𝓝[>] i := mem_nhdsWithin_of_mem_nhds (hF.isInterval_source.mem_nhds hi)
  have hYj : Y ∈ 𝓝[>] j := mem_nhdsWithin_of_mem_nhds (hF.isInterval_target.mem_nhds hj)
  -- the inverse functions
  obtain ⟨R', hRdef, hR'⟩ := exists_definableOver_of_unique (L := L) (M := M) (X := M × M)
    (P := fun p x => (p.1 ∈ A ∧ x ∈ X) ∧ f p.1 x = p.2)
    (.and (.and (hAdef.comp (.comp .fst .fst)) (hF.isInterval_source.isDefinableSetOver.comp .snd))
      (.eq (hfdef.comp ((DefinableOver.fst.comp .fst).prodMk .snd)) (.comp .snd .fst)))
  let R : M → M → M := fun a t => R' (a, t)
  have hR : ∀ a ∈ A, ∀ x ∈ X, R a (f a x) = x := fun a ha x hx =>
    hR' (a, f a x) x ⟨⟨ha, hx⟩, rfl⟩ fun x' hx' =>
      (hF.strictMonoOn i hi j hj a ha).injOn hx'.1.2 hx hx'.2
  have hRt : ∀ a ∈ A, Tendsto (R a) (𝓝[>] j) (𝓝[>] i) := fun a ha => by
    rw [← hfmap a ha, tendsto_map'_iff]
    exact tendsto_id.congr' (mem_of_superset hXi fun x hx => (hR a ha x hx).symm)
  -- the group of germs at `j`
  obtain ⟨Γ, _, _, _, _, g, hg, hgs⟩ := exists_germGroup L j
  have : MulLeftMono Γ := mulLeftMono_of_mulLeftStrictMono Γ
  have : MulRightMono Γ := mulRightMono_of_mulRightStrictMono Γ
  have hgle : ∀ {φ ψ}, IsIncGerm L j φ → IsIncGerm L j ψ →
      (g φ ≤ g ψ ↔ ∀ᶠ t in 𝓝[>] j, φ t ≤ ψ t) := fun h h' => (hg _ _ h h').2
  have hgmul : ∀ {φ ψ}, IsIncGerm L j φ → IsIncGerm L j ψ → g (φ ∘ ψ) = g φ * g ψ :=
    fun h h' => (hg _ _ h h').1
  have hcomp : ∀ {φ ψ}, IsIncGerm L j φ → IsIncGerm L j ψ → IsIncGerm L j (φ ∘ ψ) :=
    fun h h' => ⟨h.definable.comp h'.definable, h.tendsto.comp h'.tendsto⟩
  have hgeq : ∀ {φ ψ}, IsIncGerm L j φ → IsIncGerm L j ψ →
      (g φ = g ψ ↔ ∀ᶠ t in 𝓝[>] j, φ t = ψ t) := fun h h' => by
    rw [le_antisymm_iff, hgle h h', hgle h' h, ← eventually_and]
    exact eventually_congr (.of_forall fun x => le_antisymm_iff.symm)
  have hid : IsIncGerm L j id := ⟨.id, tendsto_id⟩
  have hgid : g id = 1 := by
    have h := hgmul hid hid
    rw [Function.id_comp] at h
    exact left_eq_mul.1 h
  -- the elements that belong to the lines
  let φ : M → M → M := fun a t => f a (R o t)
  have hφdef : L.DefinableOver (univ : Set M) fun p : M × M => φ p.1 p.2 :=
    hfdef.comp (g := fun p : M × M => (p.1, R o p.2))
      (.prodMk .fst (hRdef.comp ((DefinableOver.const_sort o).prodMk .snd)))
  have hφ : ∀ a ∈ A, IsIncGerm L j (φ a) := fun a ha =>
    ⟨hφdef.comp (g := fun t : M => (a, t)) ((DefinableOver.const_sort a).prodMk .id),
      (hft a ha).comp (hRt o ho)⟩
  have hφf : ∀ a, ∀ᶠ x in 𝓝[>] i, φ a (f o x) = f a x := fun a =>
    mem_of_superset hXi fun x hx => congrArg (f a) (hR o ho x hx)
  have htr : ∀ {P : M → Prop}, (∀ᶠ x in 𝓝[>] i, P (f o x)) → ∀ᶠ t in 𝓝[>] j, P t := fun {P} h => by
    rw [← hfmap o ho]
    exact eventually_map.2 h
  let x : M → Γ := fun a => g (φ a)
  have hxo : x o = 1 := by
    rw [← hgid]
    exact (hgeq (hφ o ho) hid).2 (htr (hφf o))
  -- changes of the slope of `G` are compared with left translations
  have hright : ∀ c ∈ A, ∀ d ∈ A, c < d → ∃ γ' ∈ C, γ' < γ ∧ ∀ a ∈ A, ∀ b ∈ A,
      (∀ᶠ x in 𝓝[>] i, G j k γ' (f b x) ≤ G j k γ (f a x)) → x b * (x a)⁻¹ ≤ x d * (x c)⁻¹ := by
    intro c hc d hd hcd
    obtain ⟨γ', hγ', hγγ', h₁⟩ := hFG.exists_lt_right i hi j hj k hk γ hγ c hc d hd hcd
    obtain ⟨ψ, hψ, hψg⟩ := hgs (x d * (x c)⁻¹)
    have h₂ : ∀ᶠ t in 𝓝[>] j, ψ (φ c t) = φ d t := by
      refine (hgeq (hcomp hψ (hφ c hc)) (hφ d hd)).1 ?_
      rw [hgmul hψ (hφ c hc), hψg, inv_mul_cancel_right]
    have h₃ : ∀ᶠ t in 𝓝[>] j, G j k γ t ≤ G j k γ' (ψ t) := by
      rw [← hfmap c hc]
      refine eventually_map.2 ?_
      filter_upwards [h₁, (hft o ho).eventually h₂, hφf c, hφf d] with x h₃ h₄ h₅ h₆
      rw [h₅, h₆] at h₄
      rwa [h₄]
    refine ⟨γ', hγ', hγγ', fun a ha b hb h => ?_⟩
    rw [← hψg, mul_inv_le_iff_le_mul, ← hgmul hψ (hφ a ha), hgle (hφ b hb) (hcomp hψ (hφ a ha))]
    refine htr ?_
    filter_upwards [h, hφf a, hφf b, (hft a ha).eventually h₃, (hft b hb).eventually hYj,
      (hψ.tendsto.comp (hft a ha)).eventually hYj] with x h₃ h₄ h₅ h₆ h₇ h₈
    change φ b (f o x) ≤ ψ (φ a (f o x))
    rw [h₄, h₅]
    exact ((hG.strictMonoOn j hj k hk γ' hγ').le_iff_le h₇ h₈).1 (h₃.trans h₆)
  -- changes of the slope of `e` are compared with right translations
  have het : ∀ s ∈ E, Tendsto (e l i s) (𝓝[>] l) (𝓝[>] i) := fun s hs =>
    (he.map_nhdsGT hl hi hs).le
  have hleft : ∀ c ∈ A, ∀ d ∈ A, c < d → ∃ s' ∈ E, s < s' ∧ ∀ a ∈ A, ∀ b ∈ A,
      (∀ᶠ y in 𝓝[>] l, f b (e l i s y) ≤ f a (e l i s' y)) → (x a)⁻¹ * x b ≤ (x c)⁻¹ * x d := by
    intro c hc d hd hcd
    obtain ⟨s', hs', hss', h₁⟩ := heF.exists_gt_left l hl i hi j hj s hs c hc d hd hcd
    obtain ⟨ψ, hψ, hψg⟩ := hgs ((x c)⁻¹ * x d)
    have h₂ : ∀ᶠ t in 𝓝[>] j, φ c (ψ t) = φ d t := by
      refine (hgeq (hcomp (hφ c hc) hψ) (hφ d hd)).1 ?_
      rw [hgmul (hφ c hc) hψ, hψg, mul_inv_cancel_left]
    have hRX : ∀ᶠ x in 𝓝[>] i, R o (ψ (f o x)) ∈ X :=
      ((hRt o ho).comp (hψ.tendsto.comp (hft o ho))).eventually hXi
    refine ⟨s', hs', hss', fun a ha b hb h => ?_⟩
    rw [← hψg, inv_mul_le_iff_le_mul, ← hgmul (hφ a ha) hψ, hgle (hφ b hb) (hcomp (hφ a ha) hψ)]
    refine htr ?_
    rw [← he.map_nhdsGT hl hi hs]
    refine eventually_map.2 ?_
    filter_upwards [h, h₁, (het s hs).eventually ((hft o ho).eventually h₂),
      (het s hs).eventually (hφf d), (het s hs).eventually (hφf b), (het s hs).eventually hRX,
      (het s' hs').eventually hXi] with y h₃ h₄ h₅ h₆ h₇ h₈ h₉
    have h₁₀ : e l i s' y ≤ R o (ψ (f o (e l i s y))) :=
      ((hF.strictMonoOn i hi j hj c hc).le_iff_le h₉ h₈).1 (h₄.trans_eq (h₆.symm.trans h₅.symm))
    change φ b (f o (e l i s y)) ≤ f a (R o (ψ (f o (e l i s y))))
    rw [h₇]
    exact h₃.trans (((hF.strictMonoOn i hi j hj a ha).le_iff_le h₉ h₈).2 h₁₀)
  have hletters : IsLetterFamily A x := by
    refine ⟨fun a ha b hb hab => ?_, fun a ha c hc d hd hcd => ?_, fun a ha c hc d hd hcd => ?_,
      fun a ha c hc d hd hcd => ?_, fun a ha c hc d hd hcd => ?_⟩
    · -- the elements increase with the slope
      have h₁ : ∀ᶠ t in 𝓝[>] j, φ a t < φ b t := by
        refine htr ?_
        filter_upwards [hXi, hφf a, hφf b, self_mem_nhdsWithin] with x hx h₂ h₃ h₄
        rw [h₂, h₃]
        exact hF.lt_of_lt i hi j hj a ha b hb hab x hx h₄
      refine lt_of_le_not_ge ((hgle (hφ a ha) (hφ b hb)).2 (h₁.mono fun _ h => h.le)) fun h₂ => ?_
      obtain ⟨t, h₃, h₄⟩ := (h₁.and ((hgle (hφ b hb) (hφ a ha)).1 h₂)).exists
      exact h₄.not_gt h₃
    · obtain ⟨γ', hγ', hγγ', h⟩ := hright c hc d hd hcd
      obtain ⟨b, hb, hab, h₂⟩ := hFG.exists_gt_left i hi j hj k hk a ha γ' hγ' γ hγ hγγ'
      exact ⟨b, hb, hab, h a ha b hb h₂⟩
    · obtain ⟨γ', hγ', hγγ', h⟩ := hright c hc d hd hcd
      obtain ⟨b, hb, hab, h₂⟩ := hFG.exists_lt_left i hi j hj k hk a ha γ' hγ' γ hγ hγγ'
      exact ⟨b, hb, hab, h b hb a ha h₂⟩
    · obtain ⟨s', hs', hss', h⟩ := hleft c hc d hd hcd
      obtain ⟨b, hb, hab, h₂⟩ := heF.exists_gt_right l hl i hi j hj a ha s hs s' hs' hss'
      exact ⟨b, hb, hab, h a ha b hb h₂⟩
    · obtain ⟨s', hs', hss', h⟩ := hleft c hc d hd hcd
      obtain ⟨b, hb, hab, h₂⟩ := heF.exists_lt_right l hl i hi j hj a ha s hs s' hs' hss'
      exact ⟨b, hb, hab, h b hb a ha h₂⟩
  have hsup : ∀ γ : Γ, L.DefinableOver (univ : Set M) fun a : M => a ∈ A ∧ x a ≤ γ := fun γ => by
    obtain ⟨ψ, hψ, rfl⟩ := hgs γ
    have h₁ : L.DefinableOver (univ : Set M) fun a : M => ∀ᶠ t in 𝓝[>] j, φ a t ≤ ψ t :=
      definableOver_eventually_nhdsGT (c := fun _ : M => j) (.const_sort j)
        (.le hφdef (hψ.definable.comp .snd))
    exact (congrArg _ (funext fun a => propext (and_congr_right fun ha =>
      (hgle (hφ a ha) hψ).symm))).mp (hAdef.and h₁)
  -- the inverse elements
  let δ : M → M → M := fun a t => f o (R a t)
  have hδdef : L.DefinableOver (univ : Set M) fun p : M × M => δ p.1 p.2 :=
    hfdef.comp (g := fun p : M × M => (o, R p.1 p.2)) ((DefinableOver.const_sort o).prodMk hRdef)
  have hδ : ∀ a ∈ A, IsIncGerm L j (δ a) := fun a ha =>
    ⟨hδdef.comp (g := fun t : M => (a, t)) ((DefinableOver.const_sort a).prodMk .id),
      (hft o ho).comp (hRt a ha)⟩
  have hinv : ∀ a ∈ A, (x a)⁻¹ = g (δ a) := fun a ha => by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← hgmul (hφ a ha) (hδ a ha), ← hgid]
    refine (hgeq (hcomp (hφ a ha) (hδ a ha)) hid).2 ?_
    rw [← hfmap a ha]
    refine eventually_map.2 (mem_of_superset hXi fun x hx => ?_)
    change f a (R o (f o (R a (f a x)))) = f a x
    rw [hR a ha x hx, hR o ho x hx]
  -- the relation that gives the addition of the chart
  have hrel : L.DefinableOver (univ : Set M) fun p : (M × M) × (M × M) × M × M =>
      ((p.1.1 ∈ A ∧ p.1.2 ∈ A) ∧ (p.2.1.1 ∈ A ∧ p.2.1.2 ∈ A) ∧ p.2.2.1 ∈ A ∧ p.2.2.2 ∈ A) ∧
        x p.1.1 * x p.1.2 ≤ x p.2.2.2 * (x p.2.2.1)⁻¹ * (x p.2.1.1 * x p.2.1.2) := by
    have h₁ : ∀ {q : (M × M) × (M × M) × M × M → M} {r : ((M × M) × (M × M) × M × M) × M → M},
        L.DefinableOver (univ : Set M) q → L.DefinableOver (univ : Set M) r →
          L.DefinableOver (univ : Set M) fun z => φ (q z.1) (r z) := fun hq hr =>
      hφdef.comp ((hq.comp .fst).prodMk hr)
    have h₂ : L.DefinableOver (univ : Set M) fun p : (M × M) × (M × M) × M × M =>
        ∀ᶠ t in 𝓝[>] j, φ p.1.1 (φ p.1.2 t) ≤ φ p.2.2.2 (δ p.2.2.1 (φ p.2.1.1 (φ p.2.1.2 t))) :=
      definableOver_eventually_nhdsGT (c := fun _ : (M × M) × (M × M) × M × M => j)
        (.const_sort j) (.le (h₁ (.comp .fst .fst) (h₁ (.comp .snd .fst) .snd))
          (h₁ (.comp .snd (.comp .snd .snd)) (hδdef.comp ((DefinableOver.fst.comp (.comp .snd
            (.comp .snd .fst))).prodMk (h₁ (.comp .fst (.comp .fst .snd))
              (h₁ (.comp .snd (.comp .fst .snd)) .snd))))))
    refine (congrArg _ (funext fun p => propext (and_congr_right fun hp => ?_))).mp
      (DefinableOver.and (.and (.and (hAdef.comp (.comp .fst .fst)) (hAdef.comp (.comp .snd .fst)))
        (.and (.and (hAdef.comp (.comp .fst (.comp .fst .snd))) (hAdef.comp (.comp .snd
          (.comp .fst .snd)))) (.and (hAdef.comp (.comp .fst (.comp .snd .snd)))
            (hAdef.comp (.comp .snd (.comp .snd .snd)))))) h₂)
    obtain ⟨⟨ha, hb⟩, ⟨hc, hc'⟩, hd, he'⟩ := hp
    have h₃ := hcomp (hφ _ he') (hδ _ hd)
    have h₄ := hcomp (hφ _ hc) (hφ _ hc')
    rw [hinv _ hd, ← hgmul (hφ _ ha) (hφ _ hb), ← hgmul (hφ _ he') (hδ _ hd),
      ← hgmul (hφ _ hc) (hφ _ hc'), ← hgmul h₃ h₄]
    exact (hgle (hcomp (hφ _ ha) (hφ _ hb)) (hcomp h₃ h₄)).symm
  subst hA
  obtain ⟨V, _, _, _, κ, hlo, hhi, -⟩ := exists_intervalChart_of_letters ho₁ hletters hxo hsup hrel
  exact ⟨V, _, _, ‹_›, κ, Ioo_subset_Ioo hlo hhi⟩

/-- **An ordered abelian group from a nice family.** The group has a chart on an interval of
slopes. -/
theorem exists_intervalChart (hF : IsNiceFamily L X Y A F) :
    ∃ (V : Type w) (_ : AddCommGroup V) (_ : LinearOrder V) (_ : IsOrderedAddMonoid V)
      (κ : IntervalChart L M V), κ.source ⊆ A := by
  have : Nonempty M := hF.isInterval_source.nonempty.to_type
  obtain ⟨X₁, Y₁, A₁, F', hX₁, hY₁, hA₁, hF', -⟩ := hF.exists_inverse
  have hA₁' : IsInterval A₁ := by
    obtain ⟨p, q, hpq, h⟩ := hF'.isInterval_slopes
    refine ⟨OrderDual.ofDual q, OrderDual.ofDual p, hpq, Set.ext fun a => ?_⟩
    exact (Set.ext_iff.1 h (OrderDual.toDual a)).trans and_comm
  have hF₁ : IsNiceFamily L X₁ Y₁ A₁ F :=
    hF.mono hF'.isInterval_target hX₁ hF'.isInterval_source hY₁ hA₁' hA₁
  obtain ⟨X₂, Y₂, Z₂, A₂, C₂, hX₂, hX₂₁, hY₂, hY₂₁, hZ₂, hZ₂₁, hA₂, hA₂₁, hC₂, hC₂₁, hgood⟩ :=
    exists_isGoodPair hF₁ hF'
  have hF₂ : IsNiceFamily L X₂ Y₂ A₂ F := hF₁.mono hX₂ hX₂₁ hY₂ hY₂₁ hA₂ hA₂₁
  obtain ⟨W₃, X₃, Y₃, E₃, A₃, hW₃, hW₃₁, hX₃, hX₃₂, hY₃, hY₃₂, hE₃, hE₃₁, hA₃, hA₃₂, hgood'⟩ :=
    exists_isGoodPair (hF'.mono hF'.isInterval_source subset_rfl hX₂ hX₂₁ hF'.isInterval_slopes
      subset_rfl) hF₂
  obtain ⟨V, _, _, _, κ, hκ⟩ := exists_intervalChart_of_isGoodPair
    (hF₂.mono hX₃ hX₃₂ hY₃ hY₃₂ hA₃ hA₃₂) (hF'.mono hW₃ hW₃₁ hX₃ (hX₃₂.trans hX₂₁) hE₃ hE₃₁)
    (hF'.mono hY₃ (hY₃₂.trans hY₂₁) hZ₂ hZ₂₁ hC₂ hC₂₁)
    hE₃.nonempty hC₂.nonempty (hgood.mono hF₂ (hF'.mono hY₂ hY₂₁ hZ₂ hZ₂₁ hC₂ hC₂₁) hX₃₂ hY₃₂
      subset_rfl hA₃₂ hA₃ subset_rfl hC₂) hgood'
  exact ⟨V, _, _, ‹_›, κ, hκ.trans (hA₃₂.trans (hA₂₁.trans hA₁))⟩

section Line

variable {V : Type w} [AddCommGroup V] [LinearOrder V]

/-- The line through `(i, j)` with the slope `a` as a function on the group `V`, moved to `0`. -/
noncomputable def lineGerm (κ : IntervalChart L M V) (F : M → M → M → M → M) (i j a : M) (y : V) :
    V :=
  κ.toFun (F i j a (κ.symm (κ.toFun i + y))) - κ.toFun j

variable [IsOrderedAddMonoid V] [TopologicalSpace V] [OrderTopology V] {κ : IntervalChart L M V}

/-- If all lines are additive near their points, then the lines through one point are infinitely
many endomorphisms, and there is a definable field. Its universe can be chosen in a given
neighbourhood of the zero of the chart. -/
theorem exists_defField_of_isAddNearZero (hF : IsNiceFamily L X Y A F) (hX : X ⊆ κ.source)
    (hY : Y ⊆ κ.source)
    (hadd : ∀ i ∈ X, ∀ j ∈ Y, ∀ a ∈ A, IsAddNearZero (lineGerm κ F i j a)) {lo hi : M}
    (hlo : lo < κ.zero) (hhi : κ.zero < hi) :
    ∃ (E : Type w) (_ : Field E) (_ : LinearOrder E) (C : DefField L M E),
      IsStrictOrderedRing E ∧ range C.code ⊆ Ioo lo hi := by
  let := κ.plotSpace
  have := κ.definableOrderedAdd
  have hκ := κ.definableOver_toFun
  obtain ⟨i, hi⟩ := hF.isInterval_source.nonempty
  obtain ⟨j, hj⟩ := hF.isInterval_target.nonempty
  obtain ⟨a₁, a₂, ha₁₂, hA⟩ := hF.isInterval_slopes
  have hΛ : L.DefinableOver (univ : Set M) fun p : M × V => lineGerm κ F i j p.1 p.2 :=
    (hκ.comp (hF.definable.comp ((DefinableOver.const_sort i).prodMk
      ((DefinableOver.const_sort j).prodMk (DefinableOver.fst.prodMk (κ.definableOver_symm.comp
        ((hκ.comp (.const_sort i)).add_ordered .snd))))))).sub_ordered (hκ.comp (.const_sort j))
  -- the lines are additive on a common interval
  have hP : L.DefinableOver (univ : Set M) fun p : (Fin 1 → M) × M =>
      p.2 ∈ κ.source ∧ IsAddUpTo (κ.toFun p.2) (lineGerm κ F i j (p.1 0)) :=
    κ.definableOver_isAddUpTo (X := (Fin 1 → M) × M) (l := fun p => lineGerm κ F i j (p.1 0))
      (hΛ.comp (((DefinableOver.apply 0).comp (.comp .fst .fst)).prodMk .snd)) .snd
  obtain ⟨a', b', d, hbox, hd, hPd⟩ := exists_box_forall_right_const
    (P := fun x t => t ∈ κ.source ∧ IsAddUpTo (κ.toFun t) (lineGerm κ F i j (x 0))) hP κ.zero
      (a := fun _ => a₁) (b := fun _ => a₂) (fun _ => ha₁₂) fun x hx =>
        κ.eventually_isAddUpTo (hadd i hi j hj (x 0) (hA ▸ hx 0))
  obtain ⟨t₀, ht₀, ht₀d⟩ := exists_between hd
  have hPA : Ioo (a' 0) (b' 0) ⊆ A := hA ▸ Ioo_subset_Ioo (hbox.left 0) (hbox.right 0)
  have hPt : ∀ r ∈ Ioo (a' 0) (b' 0), t₀ ∈ κ.source ∧ IsAddUpTo (κ.toFun t₀) (lineGerm κ F i j r) :=
    fun r hr => hPd (fun _ => r) (fun i => Subsingleton.elim 0 i ▸ hr) t₀ ⟨ht₀, ht₀d⟩
  obtain ⟨r₀, hr₀⟩ := exists_between (hbox.lt 0)
  refine κ.exists_defField ⟨_, _, hbox.lt 0, rfl⟩ (δ := κ.toFun t₀) (Λ := lineGerm κ F i j)
    ((κ.apply_pos_iff (hPt r₀ hr₀).1).2 ht₀) hΛ (fun p hp => (hPt p hp).2)
      (fun p hp p' hp' hpp' => ?_) hlo hhi
  -- the lines with larger slopes are larger to the right of `i`
  have hlim : ∀ a ∈ A, ∀ᶠ x in 𝓝[>] i, F i j a x ∈ κ.source := fun a ha =>
    (hF.tendsto_line hi hj ha).eventually (mem_nhdsWithin_of_mem_nhds
      (κ.isOpen_source.mem_nhds (hY hj)))
  filter_upwards [(κ.tendsto_symm_add (hX hi)).eventually (hlim p (hPA hp)),
    (κ.tendsto_symm_add (hX hi)).eventually (hlim p' (hPA hp')),
    κ.eventually_symm_add (hX hi) (hF.isInterval_source.mem_nhds hi)] with y h₁ h₂ h₃
  exact sub_lt_sub_right (κ.strictMonoOn h₁ h₂
    (hF.lt_of_lt i hi j hj p (hPA hp) p' (hPA hp') hpp' _ h₃.2.1 h₃.1)) _

/-- If no line is additive near its points, then the slopes of a single line are strictly monotone
on some interval, and this line or its inverse function gives a definable field. -/
theorem exists_defField_of_not_isAddNearZero (hF : IsNiceFamily L X Y A F) (hX : X ⊆ κ.source)
    (hY : Y ⊆ κ.source)
    (hadd : ∀ i ∈ X, ∀ j ∈ Y, ∀ a ∈ A, ¬ IsAddNearZero (lineGerm κ F i j a)) :
    ∃ (E : Type w) (_ : Field E) (_ : LinearOrder E) (C : DefField L M E),
      IsStrictOrderedRing E ∧ range C.code ⊆ X ∪ Y := by
  obtain ⟨i, hi⟩ := hF.isInterval_source.nonempty
  obtain ⟨j, hj⟩ := hF.isInterval_target.nonempty
  obtain ⟨a, ha⟩ := hF.isInterval_slopes.nonempty
  -- a single line
  have hdef := hF.definable_line i j a
  have hcont : ContinuousOn (F i j a) X := hF.continuousOn_line hi hj ha
  have hmono := hF.strictMonoOn i hi j hj a ha
  have hXi : X ∈ 𝓝 i := hF.isInterval_source.mem_nhds hi
  obtain ⟨p, q, hpq, hsub⟩ : ∃ p q, i ∈ Ioo p q ∧ Ioo p q ⊆ {x | x ∈ X ∧ F i j a x ∈ Y} :=
    mem_nhds_iff_exists_Ioo_subset.1 (Filter.Eventually.and hXi
      ((hcont.continuousAt hXi).eventually (hF.isInterval_target.mem_nhds
        ((hF.apply_self i hi j hj a ha).symm ▸ hj))))
  have hpqX : Ioo p q ⊆ X := fun x hx => (hsub hx).1
  obtain ⟨E, _, _, C, hE, hC⟩ := κ.exists_defField_of_forall_not_isAddNearZero hdef
    (hpq.1.trans hpq.2) (hpqX.trans hX) (fun x hx => hY (hsub hx).2) (hcont.mono hpqX)
      (hmono.mono hpqX) fun s hs h => hadd s (hsub hs).1 _ (hsub hs).2 a ha (by
        -- the slopes of the line belong to the lines through its points
        have hs' := hX (hsub hs).1
        have h₁ : ∀ x ∈ X, F s (F i j a s) a x = F i j a x :=
          hF.apply_apply i hi j hj a ha s (hsub hs).1 (hsub hs).2
        refine h.congr ?_ ?_
        · simp only [slope, lineGerm, add_zero, κ.chartMap_apply _ hs', κ.symm_apply hs',
            h₁ s (hsub hs).1]
        · filter_upwards [κ.eventually_symm_add hs' (hF.isInterval_source.mem_nhds
            (hsub hs).1)] with y hy
          rw [slope, lineGerm, κ.chartMap_apply _ hs', h₁ _ hy.2.1]
          rfl)
  refine ⟨E, _, _, C, hE, hC.trans (union_subset_union hpqX ?_)⟩
  rintro - ⟨x, hx, rfl⟩
  exact (hsub hx).2

end Line

/-- **A field from a nice family.** The universe of the field is contained in the interval of the
slopes, and it is isomorphic to a definable subset of `X` as an ordered set. -/
theorem exists_defField (hF : IsNiceFamily L X Y A F) :
    ∃ (E : Type w) (_ : Field E) (_ : LinearOrder E) (C : DefField L M E) (e : M → M),
      IsStrictOrderedRing E ∧ range C.code ⊆ A ∧
        L.DefinableOver (univ : Set M) e ∧ StrictMonoOn e (range C.code) ∧
          MapsTo e (range C.code) X := by
  obtain ⟨V, _, _, _, κ, hκ⟩ := hF.exists_intervalChart
  let : TopologicalSpace V := Preorder.topology V
  have : OrderTopology V := ⟨rfl⟩
  obtain ⟨lo, hi, X₁, Y₁, A₁, F₁, e, hlo, hhi, ho, hX₁, hY₁, -, hF₁, he, hmono, hmaps⟩ :=
    hF.exists_transport (o := κ.zero) ⟨κ.lo_lt_zero, κ.zero_lt_hi⟩ hκ
  have hsource : Ioo lo hi ⊆ κ.source := Ioo_subset_Ioo hlo hhi
  -- it is enough to find a field whose universe lies in the interval `(lo, hi)`
  suffices h : ∃ (E : Type w) (_ : Field E) (_ : LinearOrder E) (C : DefField L M E),
      IsStrictOrderedRing E ∧ range C.code ⊆ Ioo lo hi by
    obtain ⟨E, _, _, C, hE, hC⟩ := h
    exact ⟨E, _, _, C, e, hE, (hC.trans hsource).trans hκ, he, hmono.mono hC, hmaps.mono_left hC⟩
  -- the lines are additive near their points for all points and slopes in a box, or for none
  obtain ⟨p₁, q₁, h₁, hX⟩ := hF₁.isInterval_source
  obtain ⟨p₂, q₂, h₂, hY⟩ := hF₁.isInterval_target
  obtain ⟨p₃, q₃, h₃, hA⟩ := hF₁.isInterval_slopes
  have hdef : L.DefinableOver (univ : Set M) fun x : Fin 3 → M =>
      IsAddNearZero (lineGerm κ F₁ (x 0) (x 1) (x 2)) := by
    refine κ.definableOver_isAddNearZero ?_
    let := κ.plotSpace
    have := κ.definableOrderedAdd
    have h₄ := κ.definableOver_toFun
    have h₅ := κ.definableOver_symm
    have hx : ∀ i : Fin 3, L.DefinableOver (univ : Set M) fun p : (Fin 3 → M) × V => p.1 i :=
      fun i => (DefinableOver.apply i).comp .fst
    have h₆ : L.DefinableOver (univ : Set M) fun p : (Fin 3 → M) × V =>
        κ.symm (κ.toFun (p.1 0) + p.2) := h₅.comp ((h₄.comp (hx 0)).add_ordered .snd)
    exact (h₄.comp (hF₁.definable.comp ((hx 0).prodMk ((hx 1).prodMk ((hx 2).prodMk h₆))))
      ).sub_ordered (h₄.comp (hx 1))
  obtain ⟨a', b', hsub, hbox⟩ := exists_box_forall_or hdef (a := ![p₁, p₂, p₃])
    (b := ![q₁, q₂, q₃]) (by simp [Fin.forall_fin_succ, h₁, h₂, h₃])
  have hF₂ : IsNiceFamily L (Ioo (a' 0) (b' 0)) (Ioo (a' 1) (b' 1)) (Ioo (a' 2) (b' 2)) F₁ :=
    hF₁.mono ⟨_, _, hsub.lt 0, rfl⟩ (hX ▸ Ioo_subset_Ioo (hsub.left 0) (hsub.right 0))
      ⟨_, _, hsub.lt 1, rfl⟩ (hY ▸ Ioo_subset_Ioo (hsub.left 1) (hsub.right 1))
      ⟨_, _, hsub.lt 2, rfl⟩ (hA ▸ Ioo_subset_Ioo (hsub.left 2) (hsub.right 2))
  have hX₂ : Ioo (a' 0) (b' 0) ⊆ Ioo lo hi :=
    (hX ▸ Ioo_subset_Ioo (hsub.left 0) (hsub.right 0) : Ioo (a' 0) (b' 0) ⊆ X₁).trans hX₁
  have hY₂ : Ioo (a' 1) (b' 1) ⊆ Ioo lo hi :=
    (hY ▸ Ioo_subset_Ioo (hsub.left 1) (hsub.right 1) : Ioo (a' 1) (b' 1) ⊆ Y₁).trans hY₁
  rcases hbox with h | h
  · exact hF₂.exists_defField_of_isAddNearZero (hX₂.trans hsource) (hY₂.trans hsource)
      (fun i hi j hj a ha => h _ (vec_mem_box hi hj ha)) ho.1 ho.2
  · obtain ⟨E, _, _, C, hE, hC⟩ := hF₂.exists_defField_of_not_isAddNearZero (hX₂.trans hsource)
      (hY₂.trans hsource) fun i hi j hj a ha => h _ (vec_mem_box hi hj ha)
    exact ⟨E, _, _, C, hE, hC.trans (union_subset hX₂ hY₂)⟩

end P0109.General.IsNiceFamily
