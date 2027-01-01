module

public import Formalized.P0109.General.Field.Translates

/-!
# Continuity of the multiplication near the diagonal

Let `G` be a definable group in an o-minimal structure, and let `c` be a chart of `G`: an injective
definable map from an open box in `M ^ d` to `G`, where `d` is the dimension of `G`. We show that
the map `(z, z', t) ↦ c z * (c z')⁻¹ * c t` is given by a continuous function in the coordinates, if
`z` and `z'` lie in a suitable small box and `t` lies in another small box
(`exists_continuousOn_chart`).

In the literature one uses that `G` is a topological group. We avoid the topology of `G`. The map is
the composition of `(z', t) ↦ e * (c z')⁻¹ * c t` and `(z, w) ↦ c z * e⁻¹ * c w`, and by a count of
dimensions (`exists_dimension_translate_eq`) there is an element `e` such that both maps have values
in the image of the chart on some boxes. A definable function is continuous on a smaller box.

In the file `Orthogonal` the theorem is used to divide the coordinates of `G` into two kinds that do
not influence each other.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set Filter Topology

universe u v w

namespace P0109.General

variable {L : Language.{u, v}} {M : Type w} [LinearOrder M] [DenselyOrdered M] [NoMinOrder M]
  [NoMaxOrder M] [Nonempty M] [L.IsOrdered] [L.Structure M] [L.OrderedStructure M] [L.IsOMinimal M]
  {G : Type w} [Group G] [PlotSpace L M G] [IsSort L M G] [HasCoordinates L M G]
  [DefinableMul L M G]

/-- **Continuity of the multiplication near the diagonal.** Let `c` be a chart of the definable
group `G`. For `z` and `z'` in a small box and `t` in another small box the element
`c z * (c z')⁻¹ * c t` lies in the image of the chart, and its coordinates are continuous functions
of `z`, `z'` and `t`. -/
theorem exists_continuousOn_chart [TopologicalSpace M] [OrderTopology M] {d : ℕ}
    (hd : L.dimension M (univ : Set G) = d)
    {c : (Fin d → M) → G} (hc : L.DefinableOver (univ : Set M) c) {a b : Fin d → M}
    (hab : ∀ i, a i < b i) (hinj : InjOn c (box a b)) :
    ∃ (a₁ b₁ a₂ b₂ : Fin d → M) (θ : (Fin d → M) × (Fin d → M) × (Fin d → M) → Fin d → M),
      IsSubbox a b a₁ b₁ ∧ IsSubbox a b a₂ b₂ ∧ L.DefinableOver (univ : Set M) θ ∧
      ContinuousOn θ (box a₁ b₁ ×ˢ box a₁ b₁ ×ˢ box a₂ b₂) ∧
      (∀ z ∈ box a₁ b₁, ∀ z' ∈ box a₁ b₁, ∀ t ∈ box a₂ b₂, θ (z, z', t) ∈ box a b ∧
        c z * (c z')⁻¹ * c t = c (θ (z, z', t))) ∧
      ∀ z ∈ box a₁ b₁, ∀ t ∈ box a₂ b₂, θ (z, z, t) = t := by
  have hB : L.IsDefinableSetOver (univ : Set M) (box a b) := isDefinableSetOver_box
  have : Nonempty (Fin d → M) := ⟨a⟩
  -- The image of the chart has full dimension, and `κ` gives the coordinates of its points.
  obtain ⟨κ, hκ, hκ'⟩ := exists_leftInverse_of_injOn hc hB hinj
  have hX : L.IsDefinableSetOver (univ : Set M) (c '' box a b) :=
    .exists_sort (.and (hB.comp .snd) (.eq_sort (hc.comp .snd) .fst))
  have hXd : L.dimension M (c '' box a b) = L.dimension M (univ : Set G) := by
    rw [dimension_image_of_injOn hc hB hinj, hd]
    exact dimension_box hab
  have hκX {g : G} (hg : g ∈ c '' box a b) : κ g ∈ box a b ∧ c (κ g) = g := by
    obtain ⟨z, hz, rfl⟩ := hg
    rw [hκ' z hz]
    exact ⟨hz, rfl⟩
  -- For some `e` in `G` and all `(z', t)` in a product of boxes `W₁ × W₂` the element
  -- `e * (c z')⁻¹ * c t` lies in the image of the chart. Its coordinates `ν (z', t)` are
  -- continuous.
  have hv : L.DefinableOver (univ : Set M)
      fun q : (Fin d → M) × (Fin d → M) => (c q.1)⁻¹ * c q.2 :=
    .mul_group (.inv_group (hc.comp .fst)) (hc.comp .snd)
  obtain ⟨e, he⟩ := exists_dimension_translate_eq hX hXd (hB.prod hB) (u := fun _ => 1)
    (.const_sort 1) hv
  simp only [one_mul] at he
  let ν (q : (Fin d → M) × (Fin d → M)) : Fin d → M := κ (e * ((c q.1)⁻¹ * c q.2))
  have hν : L.DefinableOver (univ : Set M) ν := hκ.comp (.mul_group (.const_sort e) hv)
  obtain ⟨p₁, q₁, p₂, q₂, h₁, h₂, hsub⟩ := exists_box_prod_subset
    (A := {q | q ∈ box a b ×ˢ box a b ∧ e * ((c q.1)⁻¹ * c q.2) ∈ c '' box a b})
    (.and (hB.prod hB) (hX.comp (.mul_group (.const_sort e) hv)))
    (he.trans (dimension_box_prod hab hab))
  obtain ⟨a₁, b₁, a₂, b₂, hs₁, hs₂, hνc⟩ := exists_box_prod_continuousOn hν h₁ h₂
  have hW {q : (Fin d → M) × (Fin d → M)} (hq : q ∈ box a₁ b₁ ×ˢ box a₂ b₂) :
      (q.1 ∈ box a b ∧ q.2 ∈ box a b) ∧ c (ν q) = e * ((c q.1)⁻¹ * c q.2) := by
    have h₃ := hsub ⟨hs₁.subset hq.1, hs₂.subset hq.2⟩
    exact ⟨h₃.1, (hκX h₃.2).2⟩
  -- The map `(z', t) ↦ (z', ν (z', t))` is injective on `W₁ × W₂`, so its image contains a product
  -- of boxes `V₁ × V₂`. On `V₁ × V₂` the coordinates `μ (z, w)` of `c z * e⁻¹ * c w` are
  -- continuous.
  have hWdef : L.IsDefinableSetOver (univ : Set M) (box a₁ b₁ ×ˢ box a₂ b₂) :=
    isDefinableSetOver_box.prod isDefinableSetOver_box
  have hH : L.DefinableOver (univ : Set M)
      fun q : (Fin d → M) × (Fin d → M) => (q.1, ν q) := .prodMk .fst hν
  have hHinj : InjOn (fun q : (Fin d → M) × (Fin d → M) => (q.1, ν q))
      (box a₁ b₁ ×ˢ box a₂ b₂) := by
    intro q hq q' hq' heq
    obtain ⟨h₃, h₄⟩ := Prod.mk.inj heq
    have h₅ := (hW hq).2.symm.trans ((congrArg c h₄).trans (hW hq').2)
    rw [h₃] at h₅
    exact Prod.ext h₃ (hinj (hW hq).1.2 (hW hq').1.2 (mul_left_cancel (mul_left_cancel h₅)))
  obtain ⟨p₃, q₃, p₄, q₄, h₃, h₄, hsub'⟩ := exists_box_prod_subset
    (A := (fun q : (Fin d → M) × (Fin d → M) => (q.1, ν q)) '' box a₁ b₁ ×ˢ box a₂ b₂)
    (.exists_sort (.and (hWdef.comp .snd) (.eq_sort (hH.comp .snd) .fst)))
    ((dimension_image_of_injOn hH hWdef hHinj).trans (dimension_box_prod hs₁.lt hs₂.lt))
  let μ (q : (Fin d → M) × (Fin d → M)) : Fin d → M := κ (c q.1 * e⁻¹ * c q.2)
  have hμ : L.DefinableOver (univ : Set M) μ :=
    hκ.comp (.mul_group (.mul_group (hc.comp .fst) (.const_sort e⁻¹)) (hc.comp .snd))
  obtain ⟨a₃, b₃, a₄, b₄, hs₃, hs₄, hμc⟩ := exists_box_prod_continuousOn hμ h₃ h₄
  -- A point `(z₀, ν (z₀, t₀))` of `V₁ × V₂`.
  obtain ⟨z₀, hz₀⟩ := nonempty_box hs₃.lt
  obtain ⟨w₀, hw₀⟩ := nonempty_box hs₄.lt
  obtain ⟨⟨z₁, t₀⟩, hzt, heq⟩ := @hsub' (z₀, w₀) ⟨hs₃.subset hz₀, hs₄.subset hw₀⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  have hN : {q | q ∈ box a₁ b₁ ×ˢ box a₂ b₂ ∧ ν q ∈ box a₄ b₄} ∈ 𝓝 (z₁, t₀) :=
    inter_mem (((isOpen_box a₁ b₁).prod (isOpen_box a₂ b₂)).mem_nhds hzt)
      ((hνc.continuousAt (((isOpen_box a₁ b₁).prod (isOpen_box a₂ b₂)).mem_nhds hzt))
        ((isOpen_box a₄ b₄).mem_nhds hw₀))
  obtain ⟨N₁, hN₁, N₂, hN₂, hN₁₂⟩ := mem_nhds_prod_iff.1 hN
  obtain ⟨a₅, b₅, hs₅, -, hO⟩ := exists_isSubbox_of_mem_nhds (hW hzt).1.1
    (inter_mem hN₁ ((isOpen_box a₃ b₃).mem_nhds hz₀))
  obtain ⟨a₆, b₆, hs₆, -, hO'⟩ := exists_isSubbox_of_mem_nhds (hW hzt).1.2 hN₂
  -- Let `z` and `z'` be close to `z₀`, and `t` to `t₀`. Then `(z, ν (z', t))` lies in `V₁ × V₂`, so
  -- it is equal to `(z, ν (z, t₁))` for some `t₁`. This means that `c z * (c z')⁻¹ * c t = c t₁`.
  have key {z z' t : Fin d → M} (hz : z ∈ box a₅ b₅) (hz' : z' ∈ box a₅ b₅) (ht : t ∈ box a₆ b₆) :
      ((z', t) ∈ box a₁ b₁ ×ˢ box a₂ b₂ ∧ (z, ν (z', t)) ∈ box a₃ b₃ ×ˢ box a₄ b₄) ∧
        c z * (c z')⁻¹ * c t ∈ c '' box a b ∧
          κ (c z * (c z')⁻¹ * c t) = μ (z, ν (z', t)) := by
    have h₅ := hN₁₂ (mk_mem_prod (hO hz').1 (hO' ht))
    have h₆ : (z, ν (z', t)) ∈ box a₃ b₃ ×ˢ box a₄ b₄ := ⟨(hO hz).2, h₅.2⟩
    obtain ⟨⟨z₂, t₁⟩, hzt₁, heq⟩ := hsub' ⟨hs₃.subset h₆.1, hs₄.subset h₆.2⟩
    obtain ⟨rfl, h₇⟩ := Prod.mk.inj heq
    refine ⟨⟨h₅.1, h₆⟩, ⟨t₁, (hW hzt₁).1.2, ?_⟩, congrArg κ ?_⟩
    · have h₈ := mul_left_cancel
        ((hW hzt₁).2.symm.trans ((congrArg c h₇).trans (hW h₅.1).2))
      rw [mul_assoc, ← h₈, mul_inv_cancel_left]
    · rw [(hW h₅.1).2]
      simp only [mul_assoc, inv_mul_cancel_left]
  refine ⟨a₅, b₅, a₆, b₆, fun q => κ (c q.1 * (c q.2.1)⁻¹ * c q.2.2), hs₅, hs₆, ?_, ?_, ?_, ?_⟩
  · exact hκ.comp (.mul_group (.mul_group (hc.comp .fst) (.inv_group (hc.comp (.comp .fst .snd))))
      (hc.comp (.comp .snd .snd)))
  · have h₅ : ContinuousOn (fun q : (Fin d → M) × (Fin d → M) × (Fin d → M) => μ (q.1, ν q.2))
        (box a₅ b₅ ×ˢ box a₅ b₅ ×ˢ box a₆ b₆) :=
      hμc.comp (continuousOn_fst.prodMk (hνc.comp continuousOn_snd fun q hq =>
        (key hq.1 hq.2.1 hq.2.2).1.1)) fun q hq => (key hq.1 hq.2.1 hq.2.2).1.2
    exact h₅.congr fun q hq => (key hq.1 hq.2.1 hq.2.2).2.2
  · intro z hz z' hz' t ht
    have h₅ := hκX (key hz hz' ht).2.1
    exact ⟨h₅.1, h₅.2.symm⟩
  · intro z hz t ht
    change κ (c z * (c z)⁻¹ * c t) = t
    rw [mul_inv_cancel, one_mul, hκ' t (hs₆.subset ht)]

end P0109.General
