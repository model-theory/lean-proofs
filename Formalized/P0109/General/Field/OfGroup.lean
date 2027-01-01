module

public import Formalized.P0109.General.Field.Coherent
public import Formalized.P0109.General.Field.OfNiceFamily
public import Formalized.P0109.General.Field.TwoParameters
public import Formalized.P0109.General.OMinimal.Sorts

/-!
# A field from a definable group that is not commutative

Let `G` be a definable group in an o-minimal structure `M` without proper definable subgroups of
finite index, and let `a` be a definable curve in `G`. Suppose that for no `x` the elements
`a t * (a x)⁻¹` belong to the centre of `G` for all `t > x` that are close to `x`. Then there is a
definable ordered field, and its universe can be identified with a definable subset of the interval
on which the curve is defined (`exists_defField_of_group`). The field is real closed by
`DefField.isRealClosed` in the file `Induced`.

* We consider the functions `x ↦ (u * a x * v) i`, where `(u * a x * v) i` is a coordinate, and `u`
  and `v` are parameters. If two of these functions that have the same value at a point were always
  equal to the right of this point, then `a t * (a x)⁻¹` would commute with all elements of `G` for
  `t` close to `x` (file `Coherent`). So for one coordinate the family is not coherent on any
  smaller box (`exists_not_isCoherent`).
* We compare the functions of such a family with one another and fix all parameters but two (file
  `TwoParameters`). The result is a nice family of functions
  (`exists_isNiceFamily_of_not_isCoherent`).
* A nice family gives a field (`IsNiceFamily.exists_defField` in the file `OfNiceFamily`).

The observation about the curves `u * a x * u⁻¹` is due to Y. Peterzil, A. Pillay and S. Starchenko,
*Definably simple groups in o-minimal structures*, Trans. Amer. Math. Soc. 352 (2000), 4397–4419,
Section 3.2.1.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set Filter Topology

universe u v w

namespace P0109.General

variable {L : Language.{u, v}} {M : Type w} [LinearOrder M] [DenselyOrdered M] [NoMinOrder M]
  [NoMaxOrder M] [Nonempty M] [L.IsOrdered] [L.Structure M] [L.OrderedStructure M] [L.IsOMinimal M]
  [TopologicalSpace M] [OrderTopology M] {n : ℕ}

omit [Nonempty M] in
/-- **A nice family from a family that is nowhere coherent.** -/
theorem exists_isNiceFamily_of_not_isCoherent {Φ : (Fin n → M) → M → M}
    (hΦ : L.DefinableOver (univ : Set M) fun p : (Fin n → M) × M => Φ p.1 p.2)
    {a b : Fin n → M} (hab : ∀ i, a i < b i) {p q : M} (hpq : p < q)
    (h : IsNowhereCoherent Φ a b p q) :
    ∃ (X Y A : Set M) (F : M → M → M → M → M), X ⊆ Ioo p q ∧ IsNiceFamily L X Y A F := by
  obtain ⟨m, Ψ, a₁, b₁, p₁, q₁, hΨ, hab₁, hp₁, hpq₁, hq₁, h₁, hmono⟩ :=
    h.exists_strictMonoOn hΦ hab hpq
  obtain ⟨A, B, X, G, hX, hG, hfam | hfam⟩ :=
    exists_isTwoParameterFamily hΨ hab₁ hpq₁ h₁ fun w hw => (hmono w hw).1
  · -- the slope is the parameter `a`
    obtain ⟨X', Y', A', F, hX', -, -, hF⟩ := exists_isNiceFamily_of_two_parameters hfam.definable
      hfam.isInterval_left hfam.isInterval_right hfam.isInterval_source hfam.continuousOn
      hfam.strictMonoOn hfam.monotone_right hfam.eventually
    exact ⟨X', Y', A', F, (hX'.trans hX).trans (Ioo_subset_Ioo hp₁ hq₁), hF⟩
  · -- the slope is the parameter `a` with the opposite order, and we take the inverse functions
    obtain ⟨lo, hi, hlt, rfl⟩ := hfam.isInterval_left
    have hdef : L.DefinableOver (univ : Set M) fun p : Mᵒᵈ × M × M =>
        G (OrderDual.ofDual p.1) p.2.1 p.2.2 := hfam.definable
    have hcont : ContinuousOn (fun p : Mᵒᵈ × M × M => G (OrderDual.ofDual p.1) p.2.1 p.2.2)
        ((OrderDual.ofDual ⁻¹' Ioo lo hi) ×ˢ B ×ˢ X) := hfam.continuousOn
    obtain ⟨X', Y', A', F, hX', -, hY', hF⟩ := exists_isNiceFamily_of_two_parameters hdef
      ⟨OrderDual.toDual hi, OrderDual.toDual lo, hlt, by
        ext a
        exact and_comm⟩
      hfam.isInterval_right hfam.isInterval_source hcont
      (fun a ha => hfam.strictMonoOn a ha) (by
        rcases hfam.monotone_right with h | h
        · exact .inl fun a ha => h a ha
        · exact .inr fun a ha => h a ha)
      fun a ha a' ha' haa' b hb b' hb' x hx heq =>
        hfam.eventually a' ha' a ha haa' b' hb' b hb x hx heq.symm
    obtain ⟨X₂, Y₂, A₂, F₂, hX₂, hY₂, -, hF₂, -⟩ := hF.exists_inverse
    refine ⟨Y₂, X₂, _, _, fun y hy => ?_, hF₂.comp_orderIso (OrderIso.dualDual M) .id⟩
    obtain ⟨s, hs, t, ht, x, hx, rfl⟩ := hY' (hY₂ hy)
    obtain ⟨w, hw, hGw⟩ := hG _ hs t ht
    rw [hGw]
    exact (hmono w hw).2 (hX hx)

variable {G : Type w} [Group G] [PlotSpace L M G] [IsSort L M G] [HasCoordinates L M G]
  [DefinableMul L M G]

/-- **A family of functions from a curve in a group.** -/
theorem exists_not_isCoherent
    (hc : ∀ H : Subgroup G, L.IsDefinableSetOver (univ : Set M) (H : Set G) → H.index ≠ 0 → H = ⊤)
    {a : M → G} (ha : L.DefinableOver (univ : Set M) a) {p q : M} (hpq : p < q)
    (h : ∀ x ∈ Ioo p q, ¬ ∀ᶠ t in 𝓝[>] x, a t * (a x)⁻¹ ∈ Subgroup.center G) :
    ∃ (n : ℕ) (Φ : (Fin n → M) → M → M) (a' b' : Fin n → M) (p' q' : M),
      L.DefinableOver (univ : Set M) (fun p : (Fin n → M) × M => Φ p.1 p.2) ∧ (∀ i, a' i < b' i) ∧
        p ≤ p' ∧ p' < q' ∧ q' ≤ q ∧ IsNowhereCoherent Φ a' b' p' q' := by
  classical
  obtain ⟨_, hdim⟩ := exists_dimension_eq L M G
  obtain ⟨d, -, hd⟩ := hdim univ univ_nonempty
  obtain ⟨α, β, c, hαβ, hcD, -, hinj⟩ := exists_box_injOn hd
  have hγ := coordinates_injective (L := L) (M := M) (Y := G)
  have hγD := definableOver_coordinates (L := L) (M := M) (Y := G)
  set γ := coordinates L M G
  -- The coordinates of `c u * a x * c v`, where `w` is the pair of `u` and `v`.
  let Φ i (w : Fin (d + d) → M) (x : M) : M := γ (c (halves w).1 * a x * c (halves w).2) i
  have hc₁ : L.DefinableOver (univ : Set M) fun w : Fin (d + d) → M => c (halves w).1 :=
    hcD.comp (.comp .fst definableOver_halves)
  have hc₂ : L.DefinableOver (univ : Set M) fun w : Fin (d + d) → M => c (halves w).2 :=
    hcD.comp (.comp .snd definableOver_halves)
  have hΦ (i) : L.DefinableOver (univ : Set M) fun p : (Fin (d + d) → M) × M => Φ i p.1 p.2 :=
    (DefinableOver.apply i).comp (hγD.comp (.mul_group (.mul_group (hc₁.comp .fst) (ha.comp .snd))
      (hc₂.comp .fst)))
  by_contra! hcon
  -- If the theorem is false, then all coordinates are coherent on a common box.
  have hstep (S : Finset (Fin _)) : ∃ a' b' p' q',
      IsSubbox (Fin.append α α) (Fin.append β β) a' b' ∧ p ≤ p' ∧ p' < q' ∧ q' ≤ q ∧
        ∀ i ∈ S, IsCoherent (Φ i) a' b' p' q' := by
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨_, _, p, q, .refl (append_lt_append hαβ hαβ), le_rfl, hpq, le_rfl, by simp⟩
    | insert i S _ ih =>
      obtain ⟨a₁, b₁, p₁, q₁, hsub, hp, hpq₁, hq, hS⟩ := ih
      have h₁ := hcon _ (Φ i) a₁ b₁ p₁ q₁ (hΦ i) hsub.lt hp hpq₁ hq
      unfold IsNowhereCoherent at h₁
      push Not at h₁
      obtain ⟨a₂, b₂, p₂, q₂, hsub₂, hp₂, hpq₂, hq₂, h₂⟩ := h₁
      refine ⟨a₂, b₂, p₂, q₂, hsub.trans hsub₂, hp.trans hp₂, hpq₂, hq₂.trans hq, fun j hj => ?_⟩
      obtain rfl | hj := Finset.mem_insert.1 hj
      · exact h₂
      · exact fun w hw w' hw' x hx => hS j hj w (hsub₂.subset hw) w' (hsub₂.subset hw') x
          ⟨hp₂.trans_lt hx.1, hx.2.trans_le hq₂⟩
  obtain ⟨a', b', p', q', hsub, hp, hpq', hq, hcoh⟩ := hstep Finset.univ
  obtain ⟨x, hx⟩ := nonempty_Ioo.2 hpq'
  have hbox (w) (hw : w ∈ box a' b') : (halves w).1 ∈ box α β ∧ (halves w).2 ∈ box α β := by
    have h₁ := halves_mem_iff.2 (hsub.subset hw)
    rwa [halves_append, halves_append] at h₁
  refine h x ⟨hp.trans_lt hx.1, hx.2.trans_le hq⟩ (eventually_mem_center_of_coherent hc ha
    isDefinableSetOver_box hd (dimension_box hsub.lt) hc₁ hc₂ (fun w hw w' hw' h₁ => ?_)
      fun w hw w' hw' h₁ => ?_)
  · refine injective_halves (Prod.ext ?_ ?_)
    · exact hinj (hbox w hw).1 (hbox w' hw').1 (congrArg Prod.fst h₁)
    · exact hinj (hbox w hw).2 (hbox w' hw').2 (congrArg Prod.snd h₁)
  · have h₂ := (eventually_all (ι := Fin _)).2 fun i => hcoh i (Finset.mem_univ i) w hw w' hw' x hx
      (congrArg (γ · i) h₁)
    filter_upwards [h₂] with t ht using hγ (funext ht)

/-- **A field from a curve in a group.** The map `e` identifies the universe of the field with a
definable subset of the interval on which the curve is defined. -/
theorem exists_defField_of_group
    (hc : ∀ H : Subgroup G, L.IsDefinableSetOver (univ : Set M) (H : Set G) → H.index ≠ 0 → H = ⊤)
    {a : M → G} (ha : L.DefinableOver (univ : Set M) a) {p q : M} (hpq : p < q)
    (h : ∀ x ∈ Ioo p q, ¬ ∀ᶠ t in 𝓝[>] x, a t * (a x)⁻¹ ∈ Subgroup.center G) :
    ∃ (E : Type w) (_ : Field E) (_ : LinearOrder E) (C : DefField L M E) (e : M → M),
      IsStrictOrderedRing E ∧ L.DefinableOver (univ : Set M) e ∧
        InjOn e (range C.code) ∧ MapsTo e (range C.code) (Ioo p q) := by
  obtain ⟨n, Φ, a', b', p', q', hΦ, hab, hp, hpq', hq, hΦ'⟩ := exists_not_isCoherent hc ha hpq h
  obtain ⟨X, Y, A, F, hX, hF⟩ := exists_isNiceFamily_of_not_isCoherent hΦ hab hpq' hΦ'
  obtain ⟨E, _, _, C, e, hE, -, he, heC, heX⟩ := hF.exists_defField
  exact ⟨E, _, _, C, e, hE, he, heC.injOn, fun x hx =>
    Ioo_subset_Ioo hp hq (hX (heX hx))⟩

end P0109.General
