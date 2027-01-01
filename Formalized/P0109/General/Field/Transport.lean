module

public import Formalized.P0109.General.Field.NiceFamily
import Formalized.P0109.General.Field.ImplicitFunction

/-!
# Points and slopes in the same interval

Let `F` be a nice family of functions on the intervals `X` and `Y`, with slopes in an interval `A`
of `M`. The points and the slopes may belong to very different parts of `M`. But if we fix a line
through `(i₀, j₀)`, a point `x₁ > i₀` of `X` and a slope `o`, then the map `c ↦ F i₀ j₀ c x₁`
identifies a neighbourhood of `o` in `A` with an interval of `Y`, and the line with the slope `o`
identifies an interval of `X` with an interval of `Y`. So one can move the family such that the
points and the slopes belong to the same small interval around `o`
(`IsNiceFamily.exists_transport`). The new family has slopes in a smaller interval.

In the file `OfNiceFamily` a neighbourhood of `o` in `A` is a chart of an ordered abelian group.
After the transport, the lines are functions on this group.

* `exists_inverse_of_strictMonoOn`: the inverse of a definable strictly increasing function.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set Filter Topology

universe u v w

namespace P0109.General

variable {L : Language.{u, v}} {M : Type w} [LinearOrder M] [DenselyOrdered M] [NoMinOrder M]
  [NoMaxOrder M] [L.IsOrdered] [L.Structure M] [L.OrderedStructure M] [L.IsOMinimal M]
  [TopologicalSpace M] [OrderTopology M] {X Y A : Set M} {F : M → M → M → M → M}

omit [NoMinOrder M] [NoMaxOrder M] in
/-- **Inverse functions.** A definable function that is continuous and strictly increasing on
`[p, q]` has a definable, continuous and strictly increasing inverse function on the interval
between `f p` and `f q`. -/
theorem exists_inverse_of_strictMonoOn {f : M → M} (hf : L.DefinableOver (univ : Set M) f)
    {p q : M} (hpq : p < q) (hcont : ContinuousOn f (Icc p q)) (hmono : StrictMonoOn f (Icc p q)) :
    ∃ g : M → M, L.DefinableOver (univ : Set M) g ∧ ContinuousOn g (Ioo (f p) (f q)) ∧
      StrictMonoOn g (Ioo (f p) (f q)) ∧ (∀ w ∈ Ioo (f p) (f q), g w ∈ Ioo p q ∧ f (g w) = w) ∧
        ∀ x ∈ Ioo p q, g (f x) = x := by
  obtain ⟨g, hg, hgc, h⟩ := exists_solution (L := L) (P := M) (f := fun _ x => f x)
    (y := fun w => w) (W := Ioo (f p) (f q)) (hf.comp .snd) .id hpq
    (hcont.comp continuousOn_snd fun z hz => hz.2) continuousOn_id
    (.inl fun w hw => ⟨hmono, hw.1, hw.2⟩)
  refine ⟨g, hg, hgc, fun w hw w' hw' hww' => ?_, fun w hw => ⟨(h w hw).1, (h w hw).2.1⟩,
    fun x hx => ?_⟩
  · have h₁ := (h w hw).2.1
    have h₂ := (h w' hw').2.1
    refine (hmono.lt_iff_lt (Ioo_subset_Icc_self (h w hw).1)
      (Ioo_subset_Icc_self (h w' hw').1)).1 ?_
    rwa [h₁, h₂]
  · have h₁ : f x ∈ Ioo (f p) (f q) :=
      ⟨hmono (left_mem_Icc.2 hpq.le) (Ioo_subset_Icc_self hx) hx.1,
        hmono (Ioo_subset_Icc_self hx) (right_mem_Icc.2 hpq.le) hx.2⟩
    exact ((h _ h₁).2.2 x (Ioo_subset_Icc_self hx) rfl).symm

/-- **The points can be taken from the interval of the slopes.** Let `o` be a point of an interval
`(lo, hi)` of slopes. One can move the family such that `X`, `Y` and the slopes become subintervals
of a neighbourhood `(lo', hi')` of `o`. The map `e` identifies this neighbourhood with a subinterval
of the old interval `X`. -/
theorem IsNiceFamily.exists_transport (hF : IsNiceFamily L X Y A F) {o lo hi : M}
    (ho : o ∈ Ioo lo hi) (hA : Ioo lo hi ⊆ A) :
    ∃ (lo' hi' : M) (X' Y' A' : Set M) (F' : M → M → M → M → M) (e : M → M), lo ≤ lo' ∧ hi' ≤ hi ∧
      o ∈ Ioo lo' hi' ∧ X' ⊆ Ioo lo' hi' ∧ Y' ⊆ Ioo lo' hi' ∧ A' ⊆ A ∧
        IsNiceFamily L X' Y' A' F' ∧ L.DefinableOver (univ : Set M) e ∧
          StrictMonoOn e (Ioo lo' hi') ∧ MapsTo e (Ioo lo' hi') X := by
  have hIcc : ∀ {S : Set M} {x}, S ∈ 𝓝 x → ∃ p q, x ∈ Ioo p q ∧ Icc p q ⊆ S := fun {S x} hS => by
    obtain ⟨p, q, -, h₁, h₂⟩ := exists_Icc_mem_subset_of_mem_nhds hS
    exact ⟨p, q, Icc_mem_nhds_iff.1 h₁, h₂⟩
  obtain ⟨i₀, hi₀⟩ := hF.isInterval_source.nonempty
  obtain ⟨j₀, hj₀⟩ := hF.isInterval_target.nonempty
  have hoA : o ∈ A := hA ho
  -- the line through `(i₀, j₀)` with the slope `o`
  let σ : M → M := fun x => F i₀ j₀ o x
  have hσdef : L.DefinableOver (univ : Set M) σ := hF.definable_line i₀ j₀ o
  have hσ : ContinuousOn σ X := hF.continuousOn_line hi₀ hj₀ hoA
  have hσm : StrictMonoOn σ X := hF.strictMonoOn i₀ hi₀ j₀ hj₀ o hoA
  have hσi : σ i₀ = j₀ := hF.apply_self i₀ hi₀ j₀ hj₀ o hoA
  obtain ⟨x₁, ⟨hx₁, hx₁Y⟩, hix⟩ : ∃ x₁, (x₁ ∈ X ∧ σ x₁ ∈ Y) ∧ i₀ < x₁ := by
    have h₀ : X ∈ 𝓝 i₀ := hF.isInterval_source.mem_nhds hi₀
    have h₁ : ∀ᶠ x in 𝓝 i₀, x ∈ X ∧ σ x ∈ Y := Filter.Eventually.and h₀
      ((hσ.continuousAt h₀).eventually
        (hF.isInterval_target.mem_nhds (hσi.symm ▸ hj₀)))
    exact ((h₁.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi i₀))).exists
  -- the values of the lines at the point `x₁`
  let π : M → M := fun c => F i₀ j₀ c x₁
  have hπdef : L.DefinableOver (univ : Set M) π :=
    (hF.definable_lines i₀ j₀).comp (g := fun c : M => (c, x₁))
      (DefinableOver.id.prodMk (.const_sort x₁))
  have hπ : ContinuousOn π A := hF.continuousOn_slope hi₀ hj₀ hx₁
  have hπm : StrictMonoOn π A := fun c hc c' hc' h =>
    hF.lt_of_lt i₀ hi₀ j₀ hj₀ c hc c' hc' h x₁ hx₁ hix
  -- the inverse functions near `x₁` and near `o`
  obtain ⟨p, q, hpq, hpqX⟩ := hIcc (hF.isInterval_source.mem_nhds hx₁)
  have hpq' := hpq.1.trans hpq.2
  obtain ⟨g, hg, hgc, hgm, hgr, hgl⟩ :=
    exists_inverse_of_strictMonoOn hσdef hpq' (hσ.mono hpqX) (hσm.mono hpqX)
  obtain ⟨a, b, hab, habA⟩ := hIcc (x := o) (S := {c | c ∈ Ioo lo hi ∧ π c ∈ Y ∧
      π c ∈ Ioo (σ p) (σ q)}) (by
    have h₀ : A ∈ 𝓝 o := hF.isInterval_slopes.mem_nhds hoA
    have h₁ := (hπ.continuousAt h₀).eventually (hF.isInterval_target.mem_nhds hx₁Y)
    have h₂ := (hπ.continuousAt h₀).eventually (isOpen_Ioo.mem_nhds
      (⟨hσm (hpqX (left_mem_Icc.2 hpq'.le)) hx₁ hpq.1,
        hσm hx₁ (hpqX (right_mem_Icc.2 hpq'.le)) hpq.2⟩ : π o ∈ Ioo (σ p) (σ q)))
    filter_upwards [isOpen_Ioo.mem_nhds ho, h₁, h₂] with c h₃ h₄ h₅ using ⟨h₃, h₄, h₅⟩)
  have hab' := hab.1.trans hab.2
  have hsub : Icc a b ⊆ A := fun c hc => hA (habA hc).1
  obtain ⟨g', hg', hgc', hgm', hgr', hgl'⟩ :=
    exists_inverse_of_strictMonoOn hπdef hab' (hπ.mono hsub) (hπm.mono hsub)
  -- the map to the interval `X`
  let e : M → M := fun c => g (π c)
  have hem : StrictMonoOn e (Icc a b) := fun c hc d hd hcd =>
    hgm (habA hc).2.2 (habA hd).2.2 (hπm (hsub hc) (hsub hd) hcd)
  have hec : ContinuousOn e (Icc a b) := hgc.comp (hπ.mono hsub) fun c hc => (habA hc).2.2
  have heX : MapsTo e (Icc a b) X := fun c hc =>
    hpqX (Ioo_subset_Icc_self (hgr _ (habA hc).2.2).1)
  have heo : e o = x₁ := hgl x₁ hpq
  -- the family with the new coordinates
  let Φ : M × M × M × M → M := fun z => F (e z.1) (π z.2.1) z.2.2.1 (e z.2.2.2)
  have hΦdef : L.DefinableOver (univ : Set M) Φ :=
    hF.definable.comp (g := fun z : M × M × M × M => (e z.1, π z.2.1, z.2.2.1, e z.2.2.2))
      (((hg.comp hπdef).comp .fst).prodMk ((hπdef.comp (.comp .fst .snd)).prodMk
        ((DefinableOver.fst.comp (.comp .snd .snd)).prodMk
          ((hg.comp hπdef).comp (.comp .snd (.comp .snd .snd))))))
  have hΦ : ContinuousOn Φ (Icc a b ×ˢ Icc a b ×ˢ A ×ˢ Icc a b) := by
    have h₁ : ContinuousOn (fun z : M × M × M × M => e z.1) (Icc a b ×ˢ Icc a b ×ˢ A ×ˢ Icc a b) :=
      hec.comp continuousOn_fst fun z hz => hz.1
    have h₂ : ContinuousOn (fun z : M × M × M × M => π z.2.1)
        (Icc a b ×ˢ Icc a b ×ˢ A ×ˢ Icc a b) :=
      (hπ.mono hsub).comp (by fun_prop) fun z hz => hz.2.1
    have h₃ : ContinuousOn (fun z : M × M × M × M => e z.2.2.2)
        (Icc a b ×ˢ Icc a b ×ˢ A ×ˢ Icc a b) := hec.comp (by fun_prop) fun z hz => hz.2.2.2
    have h₄ : ContinuousOn (fun z : M × M × M × M => z.2.2.1)
        (Icc a b ×ˢ Icc a b ×ˢ A ×ˢ Icc a b) := by fun_prop
    exact hF.continuousOn.comp (h₁.prodMk (h₂.prodMk (h₄.prodMk h₃))) fun z hz =>
      ⟨heX hz.1, (habA hz.2.1).2.1, hz.2.2.1, heX hz.2.2.2⟩
  have hΦs : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ c ∈ A, Φ (s, t, c, s) = π t :=
    fun s hs t ht c hc => hF.apply_self (e s) (heX hs) (π t) (habA ht).2.1 c hc
  -- close to `o` the values of the lines belong to the image of the chart
  obtain ⟨l, r, hlr, hlra, hΦlr⟩ : ∃ l r, o ∈ Ioo l r ∧ Ioo l r ⊆ Ioo a b ∧ ∀ s ∈ Ioo l r,
      ∀ t ∈ Ioo l r, ∀ c ∈ Ioo l r, ∀ u ∈ Ioo l r, Φ (s, t, c, u) ∈ Ioo (π a) (π b) := by
    have h₀ : Icc a b ∈ 𝓝 o := Icc_mem_nhds hab.1 hab.2
    have h₁ : Icc a b ×ˢ Icc a b ×ˢ A ×ˢ Icc a b ∈ 𝓝 (o, o, o, o) :=
      prod_mem_nhds h₀ (prod_mem_nhds h₀ (prod_mem_nhds
        (hF.isInterval_slopes.mem_nhds hoA) h₀))
    have ho' := Ioo_subset_Icc_self hab
    have h₂ : Φ (o, o, o, o) ∈ Ioo (π a) (π b) := by
      rw [hΦs o ho' o ho' o hoA]
      exact ⟨hπm (hsub (left_mem_Icc.2 hab'.le)) hoA hab.1,
        hπm hoA (hsub (right_mem_Icc.2 hab'.le)) hab.2⟩
    have h₃ := (hΦ.continuousAt h₁).eventually (isOpen_Ioo.mem_nhds h₂)
    obtain ⟨S₁, h₄, S₂, h₅, h₆⟩ := mem_nhds_prod_iff.1 h₃
    obtain ⟨S₃, h₇, S₄, h₈, h₉⟩ := mem_nhds_prod_iff.1 h₅
    obtain ⟨S₅, h₁₀, S₆, h₁₁, h₁₂⟩ := mem_nhds_prod_iff.1 h₈
    obtain ⟨l, r, h₁₃, h₁₄⟩ := mem_nhds_iff_exists_Ioo_subset.1 (inter_mem (inter_mem h₄ h₇)
      (inter_mem (inter_mem h₁₀ h₁₁) (Ioo_mem_nhds hab.1 hab.2)))
    exact ⟨l, r, h₁₃, fun x hx => (h₁₄ hx).2.2, fun s hs t ht c hc u hu =>
      h₆ ⟨(h₁₄ hs).1.1, h₉ ⟨(h₁₄ ht).1.2, h₁₂ ⟨(h₁₄ hc).2.1.1, (h₁₄ hu).2.1.2⟩⟩⟩⟩
  have hlt : l < r := hlr.1.trans hlr.2
  have hI : ∀ {x}, x ∈ Ioo l r → x ∈ Icc a b := fun hx => Ioo_subset_Icc_self (hlra hx)
  refine ⟨a, b, Ioo l r, Ioo l r, Ioo l r, fun s t c u => g' (Φ (s, t, c, u)), e,
    (habA (left_mem_Icc.2 hab'.le)).1.1.le, (habA (right_mem_Icc.2 hab'.le)).1.2.le, hab, hlra,
    hlra, fun x hx => hsub (hI hx), ?_, hg.comp hπdef, hem.mono Ioo_subset_Icc_self,
    heX.mono_left Ioo_subset_Icc_self⟩
  exact
    { isInterval_source := ⟨l, r, hlt, rfl⟩
      isInterval_target := ⟨l, r, hlt, rfl⟩
      isInterval_slopes := ⟨l, r, hlt, rfl⟩
      definable := hg'.comp hΦdef
      apply_self := fun s hs t ht c hc => by
        rw [hΦs s (hI hs) t (hI ht) c (hsub (hI hc))]
        exact hgl' t (hlra ht)
      apply_apply := fun s hs t ht c hc s' hs' h u hu => by
        have h₁ := hΦlr s hs t ht c hc s' hs'
        have h₂ : Φ (s', g' (Φ (s, t, c, s')), c, u) = Φ (s, t, c, u) := by
          change F (e s') (π (g' (Φ (s, t, c, s')))) c (e u) = _
          rw [(hgr' _ h₁).2]
          refine hF.apply_apply (e s) (heX (hI hs)) (π t) (habA (hI ht)).2.1 c (hsub (hI hc))
            (e s') (heX (hI hs')) ?_ (e u) (heX (hI hu))
          have h₃ := (habA (hI h)).2.1
          rwa [(hgr' _ h₁).2] at h₃
        rw [h₂]
      continuousOn := hgc'.comp (hΦ.mono (prod_mono (fun x => hI) (prod_mono (fun x => hI)
        (prod_mono (fun x hx => hsub (hI hx)) fun x => hI)))) fun z hz =>
          hΦlr _ hz.1 _ hz.2.1 _ hz.2.2.1 _ hz.2.2.2
      strictMonoOn := fun s hs t ht c hc u hu u' hu' h =>
        hgm' (hΦlr s hs t ht c hc u hu) (hΦlr s hs t ht c hc u' hu')
          (hF.strictMonoOn (e s) (heX (hI hs)) (π t) (habA (hI ht)).2.1 c (hsub (hI hc))
            (heX (hI hu)) (heX (hI hu')) (hem (hI hu) (hI hu') h))
      lt_of_lt := fun s hs t ht c hc c' hc' h u hu h' =>
        hgm' (hΦlr s hs t ht c hc u hu) (hΦlr s hs t ht c' hc' u hu)
          (hF.lt_of_lt (e s) (heX (hI hs)) (π t) (habA (hI ht)).2.1 c (hsub (hI hc)) c'
            (hsub (hI hc')) h (e u) (heX (hI hu)) (hem (hI hs) (hI hu) h'))
      gt_of_lt := fun s hs t ht c hc c' hc' h u hu h' =>
        hgm' (hΦlr s hs t ht c' hc' u hu) (hΦlr s hs t ht c hc u hu)
          (hF.gt_of_lt (e s) (heX (hI hs)) (π t) (habA (hI ht)).2.1 c (hsub (hI hc)) c'
            (hsub (hI hc')) h (e u) (heX (hI hu)) (hem (hI hu) (hI hs) h')) }

end P0109.General
