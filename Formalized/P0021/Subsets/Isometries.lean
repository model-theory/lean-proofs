module

public import Formalized.P0021.Subsets.Points
import Formalized.Common.MinimalSubgroup
import Formalized.P0021.Planes

/-!
# The translations as elements of a group that is interpretable in the structure

Let `Y` be the strongly minimal sort that represents the points of the open unit ball of `K`
(`P0021.PointSort`). The generic isometries of `Y` form a group `Γ` that is interpretable in the
strongly minimal structure `M` (`FirstOrder.Language.FiniteInvariant.exists_interpGroup`). For every
`t` in the ball there is exactly one element `γ t` of `Γ` that maps `pt x` to `pt (x + t)` for
almost all points `x` of the ball. So `γ` is a homomorphism from the ball to `Γ`. It is definable in
`K`, because the quantifier "for almost all points" is definable
(`P0021.TranslationGroup`, `P0021.PointSort.nonempty_translationGroup`).
-/

@[expose] public section

open Set Filter FirstOrder FirstOrder.Language TauCeti

universe u u' v' w'

namespace P0021

/-- The group `Γ` of the generic isometries of the sort of the points, with its action on this sort,
and the homomorphism `γ` from the open unit ball to `Γ` that is given by the translations. -/
structure TranslationGroup {K : Type u} [Field K] [ValuedField K] {L' : Language.{u', v'}}
    {M : Type w'} [L'.Structure M] [PlotSpace valLang K M] {G : BallLabels K L' M}
    (P : PointSort G) where
  /-- The group. -/
  Γ : Type w'
  [group : Group Γ]
  /-- The interpretation of the group in `M`. -/
  interp : L'.InterpGroup M Γ
  /-- The action of the group on the sort of the points. -/
  act : Γ → P.Y → P.Y
  definable_act : letI := P.sort.plotSpace; letI := (interp.toSort interp.isOver_univ).plotSpace
    L'.DefinableOver (univ : Set M) fun p : Γ × P.Y => act p.1 p.2
  eq_of_act : ∀ g h, (∀ᶠ y in cofinite, act g y = act h y) → g = h
  /-- If the group is infinite, then it has a strongly minimal subgroup of finite index. -/
  exists_subgroup : Infinite Γ → ∃ (H : Subgroup Γ) (hH : interp.IsDefinable (H : Set Γ)),
    H.FiniteIndex ∧ (interp.subgroup H hH).IsStronglyMinimal
  /-- The group as a sort of `K`. -/
  sortK : SortOver valLang (univ : Set K) Γ
  def_proj : letI := sortK.plotSpace; Def[K] (interp.toSort interp.isOver_univ).proj
  /-- The group has dimension one in `K`. -/
  not_hasPattern : letI := sortK.plotSpace; ¬ HasPattern K (univ : Set Γ) 2
  /-- The element of the group that is the translation by an element of the ball. -/
  γ : K → Γ
  def_γ : letI := sortK.plotSpace; Def[K] γ
  γ_add : ∀ s t, v s < 1 → v t < 1 → γ (s + t) = γ s * γ t
  act_γ : ∀ t, v t < 1 → ∀ᶠ x in ballFilter K, act (γ t) (P.pt x) = P.pt (x + t)

attribute [instance] TranslationGroup.group

variable {K : Type u} [Field K] [ValuedField K] [IsAlgClosed K] {L' : Language.{u', v'}}
  {M : Type w'} [L'.Structure M] [PlotSpace valLang K M] [IsInduced K L' M] [IsSort valLang K M]
  {G : BallLabels K L' M}

omit [IsAlgClosed K] in
/-- The group of the generic isometries, with the translations. -/
theorem PointSort.nonempty_translationGroup (P : PointSort G) : Nonempty (TranslationGroup P) := by
  classical
  -- the sort of the points as a sort of `M` and of `K`
  let _ := P.sort.plotSpace
  have _ : IsSort L' M P.Y := P.sort.isSort'
  let _ := P.sortK.plotSpace
  have _ : IsSort valLang K P.Y := P.sortK.isSort
  have _ : CommonSort K L' M P.Y :=
    ⟨P.sort.n, P.sort.proj, P.sort.surjective, P.sort.definableOver_proj (subset_univ _),
      P.def_proj⟩
  have hY : Infinite P.Y := P.stronglyMinimal.1
  obtain ⟨Γ₁, _, D, act, rel, k₀, hD, hiso, hsurj, hinj, hmul, hact, hrel, -, htot, hfin⟩ :=
    P.inv.exists_interpGroup P.stronglyMinimal
  -- the group as a sort of `M` and of `K`
  let πΓ := D.toSort D.isOver_univ
  let _ := πΓ.plotSpace
  have _ : IsSort L' M Γ₁ := πΓ.isSort'
  obtain ⟨πΓ', hπΓ'⟩ := exists_sortK (K := K) πΓ
  let _ := πΓ'.plotSpace
  have _ : IsSort valLang K Γ₁ := πΓ'.isSort
  have _ : CommonSort K L' M Γ₁ :=
    ⟨πΓ.n, πΓ.proj, πΓ.surjective, πΓ.definableOver_proj subset_rfl, hπΓ'⟩
  have hact' : L'.DefinableOver (univ : Set M) fun p : Γ₁ × P.Y => act p.1 p.2 := by
    refine .of_graph_sort (((D.isOver_univ.definableOver_iff
      (P := fun (y : P.Y × P.Y) g => act g y.1 = y.2) subset_rfl).2 ?_).comp
        (g := fun p : (Γ₁ × P.Y) × P.Y => ((p.1.2, p.2), p.1.1)) (by fun_prop))
    exact (hact.mono (subset_univ _)).comp (g := fun x : (P.Y × P.Y) × (Fin D.n → M) =>
      ((x.2, x.1.1), x.1.2)) (by fun_prop)
  have hrel' : L'.DefinableOver (univ : Set M) fun p : (P.Y × P.Y) × Γ₁ => rel p.2 p.1.1 p.1.2 := by
    refine (D.isOver_univ.definableOver_iff
      (P := fun (y : P.Y × P.Y) g => rel g y.1 y.2) subset_rfl).2 ?_
    exact (hrel.mono (subset_univ _)).comp (g := fun x : (P.Y × P.Y) × (Fin D.n → M) =>
      ((x.2, x.1.1), x.1.2)) (by fun_prop)
  have hactK : Def[K] fun p : Γ₁ × P.Y => act p.1 p.2 := def_map_of_definable (L' := L') hact'
  have hpt := P.def_pt
  -- an element of the group is determined by its values at almost all points
  have huniq {g h : Γ₁} (H : ∀ᶠ x in ballFilter K, act g (P.pt x) = act h (P.pt x)) : g = h :=
    hinj g h ((P.eventually_iff (fun y => act g y = act h y)
      (.eq_sort (hact'.comp (.prodMk (.const_sort _) .id))
        (hact'.comp (.prodMk (.const_sort _) .id)))).1 H)
  have hex (t : K) (ht : v t < 1) :
      ∃ g, ∀ᶠ x in ballFilter K, act g (P.pt x) = P.pt (x + t) := by
    obtain ⟨τ, hτ, h⟩ := P.exists_translation t ht
    obtain ⟨g, hg⟩ := hsurj τ hτ
    refine ⟨g, ?_⟩
    filter_upwards [h, (P.eventually_iff (fun y => act g y = τ y)
      (.eq_sort (hact'.comp (.prodMk (.const_sort _) .id)) hτ.1)).2 hg] with x hx hx'
    rw [hx', hx]
  choose! γ hγ using hex
  let γ' (t : K) : Γ₁ := if v t < 1 then γ t else 1
  have hγ' (t : K) (ht : v t < 1) :
      ∀ᶠ x in ballFilter K, act (γ' t) (P.pt x) = P.pt (x + t) := by
    simpa only [γ', ht, ite_true] using hγ t ht
  have hγK : Def[K] γ' := by
    have h : Def[K] fun p : K × Γ₁ =>
        (v p.1 < 1 ∧ ∀ᶠ x in ballFilter K, act p.2 (P.pt x) = P.pt (x + p.1)) ∨
          (¬ v p.1 < 1 ∧ 1 = p.2) := by
      have h₁ : Def[K] fun p : K × Γ₁ => v p.1 < 1 := by fun_prop
      refine .or (.and h₁ (def_eventually_ball ?_)) (.and h₁.not (by fun_prop))
      exact .eq_sort (hactK.comp (g := fun q : (K × Γ₁) × K => (q.1.2, P.pt q.2)) (by fun_prop))
        (hpt.comp (by fun_prop))
    refine .of_graph_sort ((congrArg Def[K] (funext fun p => propext ?_)).mp h)
    by_cases hp : v p.1 < 1
    · simp only [hp, true_and, not_true_eq_false, false_and, or_false]
      constructor
      · exact fun h' => huniq (((hγ' _ hp).and h').mono fun x hx => hx.1.trans hx.2.symm)
      · intro h'
        rw [← h']
        exact hγ' _ hp
    · simp only [hp, false_and, not_false_eq_true, true_and, false_or, γ', ite_false]
  -- the bounds for the group
  obtain ⟨T, hT⟩ : ∃ T : Set P.Y, T = {y | (∀ g, {y' | rel g y y'}.encard ≤ P.inv.m₀) ∧
    ∀ y', {g | rel g y y'}.encard ≤ P.inv.m₀} := ⟨_, rfl⟩
  have hTinf : T.Infinite := by
    rw [hT]
    exact frequently_cofinite_iff_infinite.1 hfin.frequently
  have _ : Infinite T := hTinf.to_subtype
  have hTg (y : T) : (∀ g, {y' | rel g y y'}.encard ≤ P.inv.m₀) ∧
      ∀ y', {g | rel g y y'}.encard ≤ P.inv.m₀ := hT.subset y.2
  refine ⟨{
    Γ := Γ₁
    interp := D
    act := act
    definable_act := hact'
    eq_of_act := hinj
    exists_subgroup := fun _ => ?_
    sortK := πΓ'
    def_proj := hπΓ'
    not_hasPattern := fun h => ?_
    γ := γ'
    def_γ := hγK
    γ_add := fun s t hs ht => ?_
    act_γ := hγ' }⟩
  · obtain ⟨h₁, h₂⟩ := D.exists_bounds_of_correspondence P.stronglyMinimal
      (R := fun (y : T) g y' => rel g y y') (k₀ := k₀) (m₁ := P.inv.m₀) (m₂ := P.inv.m₀)
      (fun y => (hrel.mono (subset_univ _)).comp (g := fun p : (Fin D.n → M) × P.Y =>
        ((p.1, (y : P.Y)), p.2)) (.prodMk (.prodMk .fst (.const_sort _)) .snd))
      (fun g => by
        rw [← Subtype.val_injective.encard_image]
        refine (encard_le_encard ?_).trans (htot g)
        rintro _ ⟨y, hy, rfl⟩
        exact hy) (fun y => (hTg y).1) fun y => (hTg y).2
    exact D.exists_isStronglyMinimal_subgroup _ h₁ h₂
  · -- the group is related to the sort of the points, and this sort is related to `M`
    let e := Infinite.natEmbedding T
    have hU : (univ : Set Γ₁) = ⋃ i : Fin (k₀ + 1), {g | ∃ y', rel g (e i) y'} := by
      refine (eq_univ_of_forall fun g => ?_).symm
      by_contra hg
      simp only [mem_iUnion, not_exists] at hg
      refine Set.encard_gt_iff_exists_fin.2 ⟨fun i : Fin (k₀ + 1) => ((e i : T) : P.Y),
        fun i j hij h => ?_, fun i => ?_⟩ (htot g)
      · exact hij (Fin.ext (e.injective (Subtype.ext h)))
      · rintro ⟨y', hy'⟩
        exact hg i ⟨y', hy'⟩
    rw [hU] at h
    obtain ⟨i, hi⟩ := exists_hasPattern_of_iUnion h
    have h₁ : HasPattern K (univ : Set P.Y) 2 := by
      refine hi.of_relation (G := {p | rel p.1 (e i) p.2}) ?_ (hTg (e i)).2
        fun g ⟨y', hy'⟩ => ⟨y', mem_univ _, hy'⟩
      exact def_of_definable (L' := L') (hrel'.comp (g := fun p : Γ₁ × P.Y =>
        ((((e i : T) : P.Y), p.2), p.1)) (.prodMk (.prodMk (.const_sort _) .snd) .fst))
    have hlab := P.definable_lab
    have h₂ : {y | ¬ ∃ m, (y, m) ∈ P.lab}.Finite :=
      (P.eventually_iff (fun y => ∃ m, (y, m) ∈ P.lab) (.exists_elem hlab)).1
        (P.pt_mem_lab.mono fun x hx => ⟨_, hx⟩)
    rw [← union_compl_self {y | ∃ m, (y, m) ∈ P.lab}] at h₁
    refine G.not_hasPattern (((hasPattern_union h₁).resolve_right
      (not_hasPattern_of_finite h₂ 1)).of_relation (G := P.lab) (def_of_definable (L' := L') hlab)
        P.encard_lab_snd fun y ⟨m, hm⟩ => ⟨m, mem_univ _, hm⟩)
  · refine huniq ?_
    filter_upwards [hγ' _ (v.map_add_lt hs ht), hγ' t ht, (eventually_ball_add_iff ht).2 (hγ' s hs),
      (P.eventually_iff (fun y => act (γ' s * γ' t) y = act (γ' s) (act (γ' t) y))
        (.eq_sort (hact'.comp (.prodMk (.const_sort _) .id)) (hact'.comp (.prodMk (.const_sort _)
          (hact'.comp (.prodMk (.const_sort _) .id)))))).2 (hmul _ _)] with x h₁ h₂ h₃ h₄
    rw [h₁, h₄, h₂, h₃]
    congr 1
    ring

end P0021
