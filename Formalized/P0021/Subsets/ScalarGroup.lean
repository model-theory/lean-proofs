module

public import Formalized.P0021.Subsets.Isometries
import Formalized.P0021.Planes

/-!
# A strongly minimal group that contains a ball, with multiplication by scalars

Let `M` be a strongly minimal structure with labels for the points and the translations of the open
unit ball of the valued field `K` (`P0021.BallLabels`). In this file we complete the construction of
the group: there is a commutative strongly minimal group `V` that is interpretable in `M`, together
with an injective homomorphism `γ` from the open unit ball in the additive group of `K` to `V` that
is definable in `K` (`P0021.ScalarGroup`, `P0021.BallLabels.nonempty_scalarGroup`). Moreover there
is a family of relations `E c` on `V` with bounded finite fibres, definable in `M`, such that for
infinitely many scalars `l` some relation `E c` contains the pairs `(γ t, γ (l * t))` for all `t` in
a neighbourhood of `0`.

## The proof

* The kernel of the homomorphism `γ` to the group `Γ` of the generic isometries is finite. For if
  `t` belongs to the kernel, then `x` and `x + t` are represented by the same element of the sort
  `Y` for almost all `x`, and only boundedly many points are represented by the same element. So `γ`
  is injective on a smaller ball.
* The group `Γ` has a strongly minimal subgroup `V` of finite index. For almost all `x` the elements
  `γ x` belong to the same coset of `V`. This remains true if we add an element `t` of the ball to
  `x`. So `γ t` belongs to `V` (`P0021.TranslationGroup.γ_mem`).
* The strongly minimal group `V` has infinitely many elements that commute, so it is commutative.
* The relation `E c` consists of all pairs `(g, h)` such that for almost all `y` in `Y` the labels
  of the points that are represented by `y`, `g y` and `h y` are in the relation `T c`.
-/

@[expose] public section

open Set Filter FirstOrder FirstOrder.Language TauCeti

universe u u' v' w'

namespace P0021

/-- A commutative strongly minimal group `V` that is interpretable in the structure `M`, an
injective homomorphism `γ` from the open unit ball in the additive group of `K` to `V` that is
definable in `K`, and a definable family of relations on `V` with bounded finite fibres, in which
the multiplication by infinitely many scalars of `K` occurs near `0`. -/
structure ScalarGroup (K : Type u) [Field K] [ValuedField K] (L' : Language.{u', v'}) (M : Type w')
    [L'.Structure M] [PlotSpace valLang K M] where
  /-- The group. -/
  V : Type w'
  [group : CommGroup V]
  /-- The group as a sort of `M`. -/
  sort : SortOver L' (univ : Set M) V
  stronglyMinimal : sort.IsStronglyMinimal
  definable_mul : letI := sort.plotSpace
    L'.DefinableOver (univ : Set M) fun p : V × V => p.1 * p.2
  definable_inv : letI := sort.plotSpace; L'.DefinableOver (univ : Set M) fun g : V => g⁻¹
  /-- The group as a sort of `K`. -/
  sortK : SortOver valLang (univ : Set K) V
  def_proj : letI := sortK.plotSpace; Def[K] sort.proj
  /-- The group has dimension one in `K`. -/
  not_hasPattern : letI := sortK.plotSpace; ¬ HasPattern K (univ : Set V) 2
  /-- The homomorphism from the ball to the group. -/
  γ : K → V
  def_γ : letI := sortK.plotSpace; Def[K] γ
  γ_add : ∀ s t, v s < 1 → v t < 1 → γ (s + t) = γ s * γ t
  injOn_γ : InjOn γ {x | v x < 1}
  /-- The number of the parameters of the relations. -/
  m : ℕ
  /-- The family of relations. -/
  E : (Fin m → M) → Set (V × V)
  definable_E : letI := sort.plotSpace; L'.DefinableOver (univ : Set M) E
  /-- A bound for the numbers of elements in the fibres of the relations. -/
  N : ℕ
  encard_E_le : ∀ c g, {h | (g, h) ∈ E c}.encard ≤ N
  /-- For infinitely many scalars `l` there is a relation `E c` that contains the pairs
  `(γ t, γ (l * t))` for all `t` near `0`. -/
  infinite_mul : {l : K | l ≠ 0 ∧ ∃ (c : Fin m → M) (δ : Γ K), δ ≠ 0 ∧ ∀ t, v t < δ →
    (γ t, γ (l * t)) ∈ E c}.Infinite

attribute [instance] ScalarGroup.group

variable {K : Type u} [Field K] [ValuedField K] [IsAlgClosed K] {L' : Language.{u', v'}}
  {M : Type w'} [L'.Structure M] [PlotSpace valLang K M] [IsInduced K L' M] [IsSort valLang K M]
  {G : BallLabels K L' M} {P : PointSort G}

namespace TranslationGroup

variable (T : TranslationGroup P)

omit [IsAlgClosed K] [IsInduced K L' M] [IsSort valLang K M] in
/-- The translation by `0` is the unit element. -/
theorem γ_zero : T.γ 0 = 1 := by
  have h := T.γ_add 0 0 (by simp) (by simp)
  rwa [add_zero, left_eq_mul] at h

omit [IsInduced K L' M] [IsSort valLang K M] in
/-- The kernel of the homomorphism `γ` is finite. -/
theorem finite_ker : {t | v t < 1 ∧ T.γ t = 1}.Finite := by
  refine finite_of_encard_le_coe (k := P.r) ?_
  by_contra h
  obtain ⟨t, ht, htk⟩ := Set.encard_gt_iff_exists_fin.1 h
  have h₁ (i) : ∀ᶠ x in ballFilter K, P.pt (x + t i) = P.pt x := by
    filter_upwards [T.act_γ _ (htk i).1, T.act_γ 0 (by simp)] with x hx hx'
    rw [← hx, (htk i).2, ← T.γ_zero, hx', add_zero]
  obtain ⟨x, hx, hx', hx₁⟩ :=
    ((eventually_all.2 h₁).and (P.encard_pt_le.and eventually_ball)).exists
  refine Set.encard_gt_iff_exists_fin.2 ⟨fun i => x + t i, fun i j hij h => ht i j hij
    (add_left_cancel h), fun i => ?_⟩ hx'
  exact ⟨v.map_add_lt hx₁ (htk i).1, hx i⟩

/-- Every definable subgroup of finite index contains all elements `γ t`. -/
theorem γ_mem {H : Subgroup T.Γ} (hH : T.interp.IsDefinable (H : Set T.Γ)) [H.FiniteIndex] {t : K}
    (ht : v t < 1) : T.γ t ∈ H := by
  let π := T.interp.toSort T.interp.isOver_univ
  let _ := π.plotSpace
  have _ : IsSort L' M T.Γ := π.isSort'
  let _ := T.sortK.plotSpace
  have _ : IsSort valLang K T.Γ := T.sortK.isSort
  have _ : CommonSort K L' M T.Γ :=
    ⟨π.n, π.proj, π.surjective, π.definableOver_proj subset_rfl, T.def_proj⟩
  have hH' := (InterpGroup.isDefinable_iff T.interp.isOver_univ).1 hH
  have hγ := T.def_γ
  have hmul := T.interp.isOver_univ.definableOver_mul
  have _ : Finite (T.Γ ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  -- almost all elements belong to the same coset
  obtain ⟨i, hi⟩ := exists_eventually_ball (P := fun (i : T.Γ ⧸ H) x => (T.γ x : T.Γ ⧸ H) = i)
    (fun i => by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective i
      have h : L'.DefinableOver (univ : Set M) fun h : T.Γ => g⁻¹ * h ∈ H :=
        DefinableOver.comp hH' (hmul.comp (.prodMk (.const_sort _) .id))
      refine (congrArg Def[K] (funext fun x => propext ?_)).mp
        ((def_of_definable (L' := L') h).comp hγ)
      rw [eq_comm, QuotientGroup.eq]) (.of_forall fun x => ⟨_, rfl⟩)
  obtain ⟨x, hx, hx', hx₁⟩ :=
    (hi.and (((eventually_ball_add_iff ht).2 hi).and eventually_ball)).exists
  rw [T.γ_add x t hx₁ ht, ← hx, eq_comm, QuotientGroup.eq] at hx'
  simpa using hx'

end TranslationGroup

/-- **The strongly minimal group.** Labels for the points and the translations of the open unit ball
give a strongly minimal group that contains a ball. -/
theorem BallLabels.nonempty_scalarGroup (G : BallLabels K L' M) (hM : L'.IsStronglyMinimal M)
    (hacl : ∀ A : Set M, A.Finite → L'.acl M A ≠ Set.univ) : Nonempty (ScalarGroup K L' M) := by
  obtain ⟨P⟩ := G.nonempty_pointSort hM hacl
  obtain ⟨T⟩ := P.nonempty_translationGroup
  -- the sort of the points as a sort of `M` and of `K`
  let _ := P.sort.plotSpace
  have _ : IsSort L' M P.Y := P.sort.isSort'
  let _ := P.sortK.plotSpace
  have _ : IsSort valLang K P.Y := P.sortK.isSort
  -- the group `Γ` as a sort of `M` and of `K`
  let πΓ := T.interp.toSort T.interp.isOver_univ
  let _ := πΓ.plotSpace
  have _ : IsSort L' M T.Γ := πΓ.isSort'
  let _ := T.sortK.plotSpace
  have _ : IsSort valLang K T.Γ := T.sortK.isSort
  have _ : CommonSort K L' M T.Γ :=
    ⟨πΓ.n, πΓ.proj, πΓ.surjective, πΓ.definableOver_proj subset_rfl, T.def_proj⟩
  -- a ball on which `γ` is injective
  obtain ⟨ρ, hρ, hρ'⟩ := exists_ne_zero_forall_le (K := K)
    (s := insert 1 (v '' ({t | v t < 1 ∧ T.γ t = 1} \ {0})))
    (((T.finite_ker.subset sdiff_subset).image _).insert 1) (by
      rintro γ (rfl | ⟨t, ht, rfl⟩)
      · exact one_ne_zero
      · exact v_ne_zero ht.2)
  obtain ⟨c₀, rfl⟩ := v_surjective ρ
  have hc₀ : c₀ ≠ 0 := fun h => hρ (by rw [h, map_zero])
  have hc₁ : v c₀ ≤ 1 := hρ' 1 (mem_insert _ _)
  have hball {t : K} (ht : v t < 1) : v (c₀ * t) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_left' hc₁).trans_lt ht
  have hinj : InjOn (fun t => T.γ (c₀ * t)) {t | v t < 1} := by
    intro s hs t ht hst
    have hst : T.γ (c₀ * s) = T.γ (c₀ * t) := hst
    have h₁ : v (s - t) < 1 := v.map_sub_lt hs ht
    have h₂ : T.γ (c₀ * (s - t)) = 1 := by
      have h := T.γ_add (c₀ * (s - t)) (c₀ * t) (hball h₁) (hball ht)
      rwa [← mul_add, sub_add_cancel, hst, right_eq_mul] at h
    by_contra hne
    have h₃ : v c₀ ≤ v (c₀ * (s - t)) := hρ' _ (mem_insert_of_mem _ ⟨_, ⟨⟨hball h₁, h₂⟩,
      mul_ne_zero hc₀ (sub_ne_zero.2 hne)⟩, rfl⟩)
    rw [map_mul] at h₃
    exact h₃.not_gt (mul_lt_of_lt_one_right (v_pos hc₀) h₁)
  have hinf : {t : K | v t < 1}.Infinite := infinite_of_eventually_ball eventually_ball
  have _ : Infinite T.Γ := infinite_univ_iff.1 ((hinf.image hinj).mono (subset_univ _))
  -- the strongly minimal subgroup
  obtain ⟨H, hH, hHf, hsm⟩ := T.exists_subgroup inferInstance
  let D := T.interp.subgroup H hH
  let π := D.toSort D.isOver_univ
  have hπ : π.IsStronglyMinimal := (D.isStronglyMinimal_toSort_iff D.isOver_univ).2 hsm
  let γ (t : K) : H := if h : v t < 1 then ⟨T.γ (c₀ * t), T.γ_mem hH (hball h)⟩ else 1
  have hγ {t : K} (ht : v t < 1) : (γ t : T.Γ) = T.γ (c₀ * t) := by
    simp only [γ, ht, dite_true]
  have hγadd (s t : K) (hs : v s < 1) (ht : v t < 1) : γ (s + t) = γ s * γ t := Subtype.ext (by
    rw [Subgroup.coe_mul, hγ hs, hγ ht, hγ (v.map_add_lt hs ht), mul_add,
      T.γ_add _ _ (hball hs) (hball ht)])
  have hγinj : InjOn γ {t | v t < 1} := fun s hs t ht hst => hinj hs ht (by
    change T.γ (c₀ * s) = T.γ (c₀ * t)
    rw [← hγ hs, ← hγ ht, hst])
  have hcomm : ∀ a b : H, a * b = b * a := by
    refine hsm.mul_comm_of_infinite (hinf.image hγinj) ?_
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    rw [← hγadd s t hs ht, ← hγadd t s ht hs, add_comm]
  -- the subgroup as a sort of `M` and of `K`
  let _ := π.plotSpace
  have _ : IsSort L' M H := π.isSort'
  obtain ⟨π', hπ'⟩ := exists_sortK (K := K) π
  let _ := π'.plotSpace
  have _ : IsSort valLang K H := π'.isSort
  have _ : CommonSort K L' M H := ⟨π.n, π.proj, π.surjective, π.definableOver_proj subset_rfl, hπ'⟩
  have hcoe : L'.DefinableOver (univ : Set M) fun h : H => (h : T.Γ) := by
    refine .of_graph_sort (((D.isOver_univ.definableOver_iff
      (P := fun (g : T.Γ) (h : H) => (h : T.Γ) = g) subset_rfl).2 ?_).comp
        (g := fun p : H × T.Γ => (p.2, p.1)) (by fun_prop))
    have h₁ : L'.DefinableOver (univ : Set M) fun x : T.Γ × (Fin D.n → M) =>
        x.2 ∈ D.carrier ∧ πΓ.proj x.2 = x.1 := by
      refine .and (D.isOver_univ.definableOver_mem.comp .snd) (.eq_sort ?_ .fst)
      exact (πΓ.definableOver_proj subset_rfl).comp (g := fun x : T.Γ × (Fin D.n → M) => x.2) .snd
    refine (congrArg (L'.DefinableOver _) (funext fun x => propext ?_)).mp h₁
    refine and_congr_right fun hx => ?_
    rw [InterpGroup.coe_proj_subgroup hH hx.2, InterpGroup.toSort_proj T.interp.isOver_univ hx.1]
  have hcoeK := def_map_of_definable (K := K) (L' := L') hcoe
  have hγK : Def[K] γ := by
    have hT := T.def_γ
    have hc : c₀ ∈ valLang.dcl K (univ : Set K) := (valLang.dcl K).le_closure _ (mem_univ c₀)
    have h : Def[K] fun p : K × H =>
        (v p.1 < 1 ∧ T.γ (c₀ * p.1) = (p.2 : T.Γ)) ∨ (¬ v p.1 < 1 ∧ 1 = p.2) := by
      have h₁ : Def[K] fun p : K × H => v p.1 < 1 := by fun_prop
      refine .or (.and h₁ (.eq_sort (hT.comp ?_) (hcoeK.comp .snd))) (.and h₁.not (by fun_prop))
      fun_prop (disch := assumption)
    refine .of_graph_sort ((congrArg Def[K] (funext fun p => propext ?_)).mp h)
    by_cases hp : v p.1 < 1
    · simp only [hp, true_and, not_true_eq_false, false_and, or_false]
      rw [← hγ hp, Subtype.coe_inj]
    · simp only [hp, false_and, not_false_eq_true, true_and, false_or, γ, dite_false]
  -- the action of the subgroup
  have hact : L'.DefinableOver (univ : Set M) fun p : H × P.Y => T.act p.1 p.2 :=
    T.definable_act.comp (g := fun p : H × P.Y => ((p.1 : T.Γ), p.2))
      (.prodMk (hcoe.comp .fst) .snd)
  -- the relations for the multiplication
  have hlab := P.definable_lab
  have hTd := G.definable_T
  let R (c : Fin G.m → M) (g h : H) (y : P.Y) : Prop := ∃ r s t, ((y, r) ∈ P.lab ∧
    (T.act g y, s) ∈ P.lab ∧ (T.act h y, t) ∈ P.lab) ∧ ((r, s), t) ∈ G.T c
  have hR : L'.DefinableOver (univ : Set M) fun q : ((Fin G.m → M) × (H × H)) × P.Y =>
      R q.1.1 q.1.2.1 q.1.2.2 q.2 := by
    refine .exists_elem (.exists_elem (.exists_elem (.and (.and ?_ (.and ?_ ?_)) ?_)))
    · exact DefinableOver.comp hlab (by fun_prop)
    · exact DefinableOver.comp hlab (.prodMk (hact.comp (g := fun x : (((((Fin G.m → M) × (H × H)) ×
        P.Y) × M) × M) × M => (x.1.1.1.1.2.1, x.1.1.1.2)) (by fun_prop)) (by fun_prop))
    · exact DefinableOver.comp hlab (.prodMk (hact.comp (g := fun x : (((((Fin G.m → M) × (H × H)) ×
        P.Y) × M) × M) × M => (x.1.1.1.1.2.2, x.1.1.1.2)) (by fun_prop)) (by fun_prop))
    · exact .mem (hTd.comp (by fun_prop)) (by fun_prop)
  let grp : CommGroup H := { H.toGroup with mul_comm := hcomm }
  refine ⟨{
    V := H
    group := grp
    sort := π
    stronglyMinimal := hπ
    definable_mul := D.isOver_univ.definableOver_mul
    definable_inv := D.isOver_univ.definableOver_inv
    sortK := π'
    def_proj := hπ'
    not_hasPattern := fun h => T.not_hasPattern ?_
    γ := γ
    def_γ := hγK
    γ_add := hγadd
    injOn_γ := hγinj
    m := G.m
    E := fun c => {p | ∀ᶠ y in cofinite, R c p.1 p.2 y}
    definable_E := .ofPred (P.stronglyMinimal.definableOver_eventually (subset_univ _)
      (P := fun (q : (Fin G.m → M) × (H × H)) y => R q.1 q.2.1 q.2.2 y) hR)
    N := P.r * (P.r * (G.N * P.r))
    encard_E_le := fun c g => ?_
    infinite_mul := ?_ }⟩
  · -- the subgroup is a subset of the group
    refine h.of_relation (G := {p | (p.1 : T.Γ) = p.2}) (N₀ := 1) ?_ (fun y => ?_)
      fun h _ => ⟨h, mem_univ _, rfl⟩
    · exact .eq_sort (hcoeK.comp .fst) .snd
    · refine encard_le_one_iff.2 fun a b ha hb => Subtype.ext ?_
      have ha : (a : T.Γ) = y := ha
      have hb : (b : T.Γ) = y := hb
      rw [ha, hb]
  · -- different elements have different values almost everywhere
    have hY : Infinite P.Y := P.stronglyMinimal.1
    by_contra hN
    obtain ⟨h, hne, hE⟩ := Set.encard_gt_iff_exists_fin.1 hN
    have h₁ : ∀ᶠ y in cofinite, ∀ i j, i ≠ j → T.act (h i) y ≠ T.act (h j) y := by
      refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
      by_cases hij : i = j
      · exact .of_forall fun y h => (h hij).elim
      · have h₂ (i) : L'.DefinableOver (univ : Set M) fun y => T.act (h i) y :=
          hact.comp (.prodMk (.const_sort (h i)) .id)
        exact (P.stronglyMinimal.eventually_not (.eq_sort (h₂ i) (h₂ j)) fun H =>
          hne i j hij (Subtype.ext (T.eq_of_act _ _ H))).mono fun y hy _ => hy
    obtain ⟨y, hy, hy'⟩ := (h₁.and (eventually_all.2 hE)).exists
    have h₂ : {y' | ∃ r, (y, r) ∈ P.lab ∧ ∃ s, (T.act g y, s) ∈ P.lab ∧ ∃ t, ((r, s), t) ∈ G.T c ∧
        (y', t) ∈ P.lab}.encard ≤ (P.r * (P.r * (G.N * P.r)) : ℕ) :=
      encard_exists_le (P.encard_lab_fst _) fun r => encard_exists_le (P.encard_lab_fst _)
        fun s => encard_exists_le (G.encard_mul_le c r s) fun t => P.encard_lab_snd t
    refine Set.encard_gt_iff_exists_fin.2 ⟨fun i => T.act (h i) y, hy, fun i => ?_⟩ h₂
    obtain ⟨r, s, t, ⟨h₃, h₄, h₅⟩, h₆⟩ := hy' i
    exact ⟨r, h₃, s, h₄, t, h₆, h₅⟩
  · refine G.infinite_mul.mono ?_
    rintro l ⟨hl, c, δ, hδ, h⟩
    obtain ⟨δ', hδ', hle⟩ := exists_ne_zero_forall_le (K := K)
      (s := {1, δ, (v l)⁻¹}) (by simp) (by simp [hδ, hl])
    refine ⟨hl, c, δ', hδ', fun t ht => ?_⟩
    have ht₁ : v t < 1 := ht.trans_le (hle _ (by simp))
    have ht₂ : v (c₀ * t) < δ := by
      rw [map_mul]
      exact (mul_le_of_le_one_left' hc₁).trans_lt (ht.trans_le (hle _ (by simp)))
    have ht₃ : v (l * t) < 1 := by
      have h₁ := ht.trans_le (hle (v l)⁻¹ (by simp))
      rw [map_mul, mul_comm]
      rwa [← one_div, lt_div_iff₀ (v_pos hl)] at h₁
    refine (P.eventually_iff (fun y => R c (γ t) (γ (l * t)) y) (hR.comp
      (g := fun y : P.Y => ((c, (γ t, γ (l * t))), y)) (.prodMk (.const_sort _) .id))).1 ?_
    filter_upwards [eventually_ball, P.pt_mem_lab, T.act_γ _ (hball ht₁), T.act_γ _ (hball ht₃),
      (eventually_ball_add_iff (hball ht₁)).2 P.pt_mem_lab,
      (eventually_ball_add_iff (hball ht₃)).2 P.pt_mem_lab] with x hx h₁ h₂ h₃ h₄ h₅
    refine ⟨_, _, _, ⟨h₁, ?_, ?_⟩, h (c₀ * t) ht₂ x hx⟩
    · rw [hγ ht₁, h₂]
      exact h₄
    · rw [hγ ht₃, h₃, show l * (c₀ * t) = c₀ * (l * t) by ring]
      exact h₅

end P0021
