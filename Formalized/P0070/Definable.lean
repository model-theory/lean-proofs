module

public import Formalized.Common.CMinimal
public import Formalized.Common.DefinableSort
public import Formalized.P0070.Valued

/-!
# Definable sets in one variable in a C-minimal field

Let `K` be a valued field with more structure, such that every definable set in one variable is a
Boolean combination of balls and points (`P0070.CMin`). *Definable* always means definable with
parameters, and `Def[L, K] f` says that the map `f` between sorts of `K` is definable. The value
group `Γ K`, with `0`, is a sort of `K` in the sense of `Formalized.Common.DefinableSort`. The
tactic `fun_prop` proves that maps are definable.

* `P0070.eventually_or`: a definable property holds for the generic points of a closed ball, or it
  fails for the generic points.
* `P0070.exists_ball`: an infinite definable set contains a ball.
* `P0070.exists_right` and `P0070.exists_top`: near a given radius `ρ`, from the right side, and for
  all large radii, a definable property depends only on the centre of the annulus.
* `P0070.exists_Ioo`, `P0070.exists_isLUB`, `P0070.exists_isGLB`: an infinite definable set of
  values contains an interval; suprema and infima exist.
* `P0070.def_eventually`: the quantifier `∀ᶠ x in gen p γ` preserves definability.
-/

@[expose] public section

open Set Filter FirstOrder FirstOrder.Language

universe u

namespace P0070

/-- The valued field `K` has the structure of a language `L` in which the addition, the
multiplication and the comparison of values are definable without parameters, and every subset of
`K` that is definable with parameters is a Boolean combination of balls and points. -/
class CMin (L : Language) (K : Type u) [Field K] [ValField K] [L.Structure K] : Prop extends
    DefinableField L K where
  /-- The comparison of values is definable. -/
  lt : L.DefinableOver (∅ : Set K) fun z : Fin 2 → K => v (z 0) < v (z 1)
  /-- Definable sets in one variable are Boolean combinations of balls and points. -/
  mem_closure : ∀ S : Set K, L.IsDefinableSetOver (univ : Set K) S →
    S ∈ BooleanSubalgebra.closure (cInstances fun x y z : K => v (y - z) < v (x - y))

/-- `Def[L, K] f`: the map `f` between sorts of `K` is definable with parameters in the
`L`-structure `K`. -/
scoped notation:max "Def[" L ", " K "]" =>
  FirstOrder.Language.DefinableOver L (Set.univ : Set K)

variable {L : Language} {K : Type u} [Field K] [ValField K] [L.Structure K] [CMin L K]
  {X Y : Type*} [PlotSpace L K X] [PlotSpace L K Y]

/-! ### The value group as a sort -/

@[fun_prop]
theorem definableOver_v_lt {A : Set K} {f g : X → K} (hf : L.DefinableOver A f)
    (hg : L.DefinableOver A g) : L.DefinableOver A fun x => v (f x) < v (g x) :=
  ((CMin.lt (L := L) (K := K)).mono (empty_subset A)).comp (g := fun x => ![f x, g x])
    (by fun_prop)

@[fun_prop]
theorem definableOver_v_le {A : Set K} {f g : X → K} (hf : L.DefinableOver A f)
    (hg : L.DefinableOver A g) : L.DefinableOver A fun x => v (f x) ≤ v (g x) := by
  simpa using (definableOver_v_lt hg hf).not

variable (L K) in
/-- The value group (with `0`) as a sort of `K`. -/
noncomputable def sortΓ : SortOver L (univ : Set K) (Γ K) where
  n := 1
  proj u := v (u 0)
  surjective γ := by
    obtain ⟨x, hx⟩ := exists_v_eq γ
    exact ⟨fun _ => x, hx⟩
  definable_eq := by
    refine (definableOver_iff_definable (P := fun z : Fin 1 ⊕ Fin 1 → K =>
      v (z (.inl 0)) = v (z (.inr 0)))).1 ?_
    simp only [le_antisymm_iff]
    fun_prop

noncomputable instance : PlotSpace L K (Γ K) := (sortΓ L K).plotSpace

instance : IsSort L K (Γ K) := (sortΓ L K).isSort

/-- The valuation is a definable map. -/
@[fun_prop]
theorem def_v {f : X → K} (hf : Def[L, K] f) : Def[L, K] fun x => v (f x) :=
  ((sortΓ L K).definableOver_proj subset_rfl).comp (g := fun x _ => f x) (by fun_prop)

@[fun_prop]
theorem def_lt {f g : X → Γ K} (hf : Def[L, K] f) (hg : Def[L, K] g) :
    Def[L, K] fun x => f x < g x := by
  have h₁ : Function.Surjective (v : K → Γ K) := exists_v_eq
  have h₂ : Def[L, K] fun p : Γ K × Γ K => p.1 < p.2 :=
    .of_comp_surjective (h₁.prodMap h₁) (.prodMk (def_v .fst) (def_v .snd))
      (definableOver_v_lt .fst .snd)
  exact h₂.comp (hf.prodMk hg)

@[fun_prop]
theorem def_le {f g : X → Γ K} (hf : Def[L, K] f) (hg : Def[L, K] g) :
    Def[L, K] fun x => f x ≤ g x := by
  simpa using (def_lt hg hf).not

omit [Field K] [ValField K] [CMin L K] in
/-- A member of a definable family of properties is definable. -/
theorem def_fiber [IsSort L K X] {P : X → Y → Prop} (hP : Def[L, K] fun z : X × Y => P z.1 z.2)
    (x : X) : Def[L, K] fun y => P x y :=
  hP.comp (g := fun y => (x, y)) ((DefinableOver.const_sort x).prodMk .id)

/-! ### Boolean combinations -/

/-- Let `R i`, for `i ∈ ι`, be relations between points. Suppose that for every generator `U` of a
Boolean algebra of sets there is a finite set of indices such that two points that satisfy these
relations belong both to `U` or both to the complement. Then the same is true for all sets of the
Boolean algebra. -/
theorem _root_.BooleanSubalgebra.exists_finite_forall_mem_iff {α ι : Type*} {𝓢 : Set (Set α)}
    {S : Set α} (hS : S ∈ BooleanSubalgebra.closure 𝓢) (R : ι → α → α → Prop)
    (h : ∀ U ∈ 𝓢, ∃ s : Set ι, s.Finite ∧ ∀ x y, (∀ i ∈ s, R i x y) → (x ∈ U ↔ y ∈ U)) :
    ∃ s : Set ι, s.Finite ∧ ∀ x y, (∀ i ∈ s, R i x y) → (x ∈ S ↔ y ∈ S) := by
  induction hS using BooleanSubalgebra.closure_bot_sup_induction with
  | mem U hU => exact h U hU
  | bot => exact ⟨∅, finite_empty, fun x y _ => Iff.rfl⟩
  | sup U _ W _ hU hW =>
    obtain ⟨s, hs, hs'⟩ := hU
    obtain ⟨t, ht, ht'⟩ := hW
    exact ⟨s ∪ t, hs.union ht, fun x y hxy => or_congr (hs' x y fun i hi => hxy i (.inl hi))
      (ht' x y fun i hi => hxy i (.inr hi))⟩
  | compl U _ hU =>
    obtain ⟨s, hs, hs'⟩ := hU
    exact ⟨s, hs, fun x y hxy => not_congr (hs' x y hxy)⟩

/-- A definable property of `x` depends only on finitely many comparisons of a distance `v (x - a)`
with a radius `β`. -/
theorem exists_finite_forall_iff {ι : Type*} {P : K → Prop} (hP : Def[L, K] P)
    (R : ι → K → K → Prop)
    (h : ∀ (a : K) (β : Γ K), ∃ s : Set ι, s.Finite ∧ ∀ x y, (∀ i ∈ s, R i x y) →
      ((v (x - a) < β ↔ v (y - a) < β) ∧ (β < v (x - a) ↔ β < v (y - a)))) :
    ∃ s : Set ι, s.Finite ∧ ∀ x y, (∀ i ∈ s, R i x y) → (P x ↔ P y) := by
  refine BooleanSubalgebra.exists_finite_forall_mem_iff
    (CMin.mem_closure (L := L) {x | P x} hP) R ?_
  rintro _ ⟨a, b, rfl | rfl | rfl⟩
  · obtain ⟨s, hs, h⟩ := h a (v (a - b))
    exact ⟨s, hs, fun x y hxy => (h x y hxy).2⟩
  · have h₁ (x : K) : v (x - b) < v (a - x) ↔ v (x - b) < v (a - b) := by
      constructor
      · intro h
        have h₂ : v (b - a) = v (x - a) :=
          v_sub_eq_of_lt (by rwa [v_sub_comm b x, v_sub_comm x a])
        rwa [v_sub_comm a b, h₂, v_sub_comm x a]
      · intro h
        have h₂ : v (x - a) = v (b - a) := v_sub_eq_of_lt (by rwa [v_sub_comm b a])
        rwa [v_sub_comm a x, h₂, v_sub_comm b a]
    obtain ⟨s, hs, h⟩ := h b (v (a - b))
    exact ⟨s, hs, fun x y hxy => (h₁ x).trans ((h x y hxy).1.trans (h₁ y).symm)⟩
  · obtain ⟨s, hs, h⟩ := h a 0
    refine ⟨s, hs, fun x y hxy => ?_⟩
    have := (h x y hxy).2
    simpa [pos_iff_ne_zero, sub_eq_zero, not_iff_not] using this

/-- Near a point that is different from finitely many given points, a definable property is
constant. -/
theorem exists_finite_centres {P : K → Prop} (hP : Def[L, K] P) :
    ∃ A : Set K, A.Finite ∧ ∀ x y, (∀ a ∈ A, v (y - x) < v (x - a)) → (P x ↔ P y) := by
  refine exists_finite_forall_iff hP (fun a x y => v (y - x) < v (x - a)) fun a β => ?_
  refine ⟨{a}, finite_singleton a, fun x y h => ?_⟩
  rw [v_sub_eq_of_lt (h a rfl)]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- Let `p` be a point. A definable property of `x` depends only on the position of `v (x - p)` with
respect to finitely many radii, unless `v (x - p)` is equal to one of these radii. -/
theorem exists_finite_radii {P : K → Prop} (hP : Def[L, K] P) (p : K) :
    ∃ F : Set (Γ K), F.Finite ∧ ∀ x y, (∀ f ∈ F, v (x - p) ≠ f ∧ v (y - p) ≠ f ∧
      (v (x - p) < f ↔ v (y - p) < f)) → (P x ↔ P y) := by
  refine exists_finite_forall_iff hP (fun f x y => v (x - p) ≠ f ∧ v (y - p) ≠ f ∧
      (v (x - p) < f ↔ v (y - p) < f)) fun a β => ?_
  refine ⟨{v (p - a), β}, by simp, fun x y h => ?_⟩
  have h₁ {z : K} (hz : v (z - p) ≠ v (p - a)) : v (z - a) = max (v (z - p)) (v (p - a)) := by
    rw [← sub_add_sub_cancel z p a]
    exact Valuation.map_add_of_distinct_val v hz
  obtain ⟨hx, hy, -⟩ := h _ (.inl rfl)
  obtain ⟨hx', hy', h'⟩ := h β (.inr rfl)
  have h₂ : β < v (x - p) ↔ β < v (y - p) := by
    rw [← not_iff_not, not_lt, not_lt, le_iff_lt_or_eq, le_iff_lt_or_eq, or_iff_left hx',
      or_iff_left hy', h']
  rw [h₁ hx, h₁ hy, max_lt_iff, max_lt_iff, lt_max_iff, lt_max_iff, h', h₂]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-! ### Finite sets of values -/

theorem exists_gt_forall {F : Set (Γ K)} (hF : F.Finite) (ρ : Γ K) :
    ∃ ρ', ρ < ρ' ∧ ∀ f ∈ F, f ≤ ρ ∨ ρ' ≤ f := by
  induction F, hF using Set.Finite.induction_on with
  | empty =>
    obtain ⟨ρ', h⟩ := exists_gt ρ
    exact ⟨ρ', h, by simp⟩
  | @insert f F _ _ ih =>
    obtain ⟨ρ', h, h'⟩ := ih
    rcases le_or_gt f ρ with hf | hf
    · refine ⟨ρ', h, ?_⟩
      rintro g (rfl | hg)
      exacts [.inl hf, h' g hg]
    · refine ⟨min ρ' f, lt_min h hf, ?_⟩
      rintro g (rfl | hg)
      exacts [.inr (min_le_right _ _), (h' g hg).imp_right (min_le_left _ _).trans]

theorem exists_lt_forall {F : Set (Γ K)} (hF : F.Finite) {ρ : Γ K} (hρ : ρ ≠ 0) :
    ∃ ρ', ρ' < ρ ∧ ∀ f ∈ F, f ≤ ρ' ∨ ρ ≤ f := by
  induction F, hF using Set.Finite.induction_on with
  | empty => exact ⟨0, pos_iff_ne_zero.2 hρ, by simp⟩
  | @insert f F _ _ ih =>
    obtain ⟨ρ', h, h'⟩ := ih
    rcases le_or_gt ρ f with hf | hf
    · refine ⟨ρ', h, ?_⟩
      rintro g (rfl | hg)
      exacts [.inr hf, h' g hg]
    · refine ⟨max ρ' f, max_lt h hf, ?_⟩
      rintro g (rfl | hg)
      exacts [.inl (le_max_right _ _), (h' g hg).imp_left fun h => h.trans (le_max_left _ _)]

theorem exists_ne_zero_forall_le {F : Set (Γ K)} (hF : F.Finite) (h : ∀ f ∈ F, f ≠ 0) :
    ∃ γ ≠ 0, ∀ f ∈ F, γ ≤ f := by
  obtain ⟨γ, h₁, h₂⟩ := exists_gt_forall hF 0
  exact ⟨γ, h₁.ne', fun f hf => (h₂ f hf).resolve_left fun h' => h f hf (nonpos_iff_eq_zero.1 h')⟩

/-! ### Infinite sets, and sets near a given radius -/

/-- An infinite definable set contains a ball. -/
theorem exists_ball {P : K → Prop} (hP : Def[L, K] P) (h : {x | P x}.Infinite) :
    ∃ p, P p ∧ ∃ γ ≠ 0, ∀ x, v (x - p) < γ → P x := by
  obtain ⟨A, hA, hA'⟩ := exists_finite_centres hP
  obtain ⟨p, hp, hpA⟩ := (h.sdiff hA).nonempty
  obtain ⟨γ, hγ, h'⟩ := exists_ne_zero_forall_le (hA.image fun a => v (p - a)) (by
    rintro _ ⟨a, ha, rfl⟩ h
    rw [Valuation.zero_iff, sub_eq_zero] at h
    exact hpA (h ▸ ha))
  exact ⟨p, hp, γ, hγ, fun x hx => (hA' p x fun a ha => hx.trans_le (h' _ ⟨a, ha, rfl⟩)).1 hp⟩

/-- If a definable property depends only on the position of the radius with respect to `F`, then it
is constant on every annulus that contains no radius from `F`. -/
theorem forall_or_of_radii {P : K → Prop} {p : K} {F : Set (Γ K)}
    (h : ∀ x y, (∀ f ∈ F, v (x - p) ≠ f ∧ v (y - p) ≠ f ∧ (v (x - p) < f ↔ v (y - p) < f)) →
      (P x ↔ P y)) {I : Set (Γ K)} (hI : ∀ f ∈ F, (∀ δ ∈ I, f < δ) ∨ ∀ δ ∈ I, δ < f) :
    (∀ x, v (x - p) ∈ I → P x) ∨ ∀ x, v (x - p) ∈ I → ¬ P x := by
  by_contra! h'
  obtain ⟨⟨x, hx, hPx⟩, y, hy, hPy⟩ := h'
  refine hPx ((h x y fun f hf => ?_).2 hPy)
  rcases hI f hf with h₁ | h₁
  · exact ⟨(h₁ _ hx).ne', (h₁ _ hy).ne', iff_of_false (h₁ _ hx).not_gt (h₁ _ hy).not_gt⟩
  · exact ⟨(h₁ _ hx).ne, (h₁ _ hy).ne, iff_of_true (h₁ _ hx) (h₁ _ hy)⟩

/-- A definable property holds at all points of a small annulus with the inner radius `ρ`, or it
holds at no point of this annulus. -/
theorem exists_right {P : K → Prop} (hP : Def[L, K] P) (p : K) (ρ : Γ K) :
    ∃ ρ', ρ < ρ' ∧ ((∀ x, v (x - p) ∈ Ioo ρ ρ' → P x) ∨ ∀ x, v (x - p) ∈ Ioo ρ ρ' → ¬ P x) := by
  obtain ⟨F, hF, h⟩ := exists_finite_radii hP p
  obtain ⟨ρ', h₁, h₂⟩ := exists_gt_forall hF ρ
  exact ⟨ρ', h₁, forall_or_of_radii h fun f hf => (h₂ f hf).imp
    (fun h δ hδ => h.trans_lt hδ.1) fun h δ hδ => hδ.2.trans_le h⟩

/-- A definable property holds at all points that are far away from `p`, or it holds at no point
that is far away. -/
theorem exists_top {P : K → Prop} (hP : Def[L, K] P) (p : K) :
    ∃ η, (∀ x, v (x - p) ∈ Ioi η → P x) ∨ ∀ x, v (x - p) ∈ Ioi η → ¬ P x := by
  obtain ⟨F, hF, h⟩ := exists_finite_radii hP p
  obtain ⟨η, hη⟩ := hF.bddAbove
  exact ⟨η, forall_or_of_radii h fun f hf => .inl fun δ hδ => (hη hf).trans_lt hδ⟩

/-! ### Definable sets of values -/

/-- An infinite definable set of values contains an interval. -/
theorem exists_Ioo {T : Γ K → Prop} (hT : Def[L, K] T) (h : {δ | T δ}.Infinite) :
    ∃ α β, α < β ∧ ∀ δ ∈ Ioo α β, T δ := by
  obtain ⟨F, hF, hF'⟩ := exists_finite_radii (P := fun x => T (v x)) (hT.comp (def_v .id)) 0
  obtain ⟨β, hβ, hβF⟩ := (h.sdiff (hF.insert 0)).nonempty
  rw [mem_insert_iff, not_or] at hβF
  obtain ⟨α, hα, h'⟩ := exists_lt_forall hF hβF.1
  have h₁ := forall_or_of_radii hF' (I := Ioc α β) fun f hf => (h' f hf).imp
    (fun h δ hδ => h.trans_lt hδ.1)
    fun h δ hδ => lt_of_le_of_ne (hδ.2.trans h) fun h' => hβF.2 ((h.antisymm (h' ▸ hδ.2)) ▸ hf)
  obtain ⟨y, hy⟩ := exists_v_eq β
  refine ⟨α, β, hα, fun δ hδ => ?_⟩
  obtain ⟨x, hx⟩ := exists_v_eq δ
  have h₂ := h₁.resolve_right fun h => h y (by simpa [hy] using hα) (by simpa [hy] using hβ)
  simpa [hx] using h₂ x (by simpa [hx] using ⟨hδ.1, hδ.2.le⟩)

/-- A definable proper initial segment of the value group has a supremum. -/
theorem exists_isLUB {T : Γ K → Prop} (hT : Def[L, K] T)
    (hlow : ∀ {α β}, α ≤ β → T β → T α) {α₀ β₀ : Γ K} (h₀ : T α₀) (h₁ : ¬ T β₀) :
    ∃ s, IsLUB {δ | T δ} s := by
  by_contra! hno
  obtain ⟨F, hF, hF'⟩ := exists_finite_radii (P := fun x => T (v x)) (hT.comp (def_v .id)) 0
  -- the two parts are not separated by an element of `F`
  have key : ∃ α β, T α ∧ ¬ T β ∧ ∀ f ∈ F, f < α ∨ β < f := by
    clear hF'
    induction F, hF using Set.Finite.induction_on with
    | empty => exact ⟨α₀, β₀, h₀, h₁, by simp⟩
    | @insert f F _ _ ih =>
      obtain ⟨α, β, hα, hβ, h⟩ := ih
      by_cases hf : T f
      · obtain ⟨α', hα', hf'⟩ : ∃ α', T α' ∧ f < α' := by
          by_contra! h'
          exact hno f ⟨fun δ hδ => h' δ hδ, fun s hs => hs hf⟩
        refine ⟨max α α', β, ?_, hβ, ?_⟩
        · rcases max_choice α α' with h | h <;> rw [h] <;> assumption
        · rintro g (rfl | hg)
          · exact .inl (hf'.trans_le (le_max_right _ _))
          · exact (h g hg).imp_left fun h => h.trans_le (le_max_left _ _)
      · obtain ⟨β', hβ', hf'⟩ : ∃ β', ¬ T β' ∧ β' < f := by
          by_contra! h'
          have hub : f ∈ upperBounds {δ | T δ} := fun δ hδ =>
            le_of_not_gt fun h => hf (hlow h.le hδ)
          refine hno f ⟨hub, fun s hs => le_of_not_gt fun hsf => ?_⟩
          exact hno s ⟨hs, fun t ht => ht (by_contra fun h => (h' s h).not_gt hsf)⟩
        refine ⟨α, min β β', hα, ?_, ?_⟩
        · rcases min_choice β β' with h | h <;> rw [h] <;> assumption
        · rintro g (rfl | hg)
          · exact .inr ((min_le_right _ _).trans_lt hf')
          · exact (h g hg).imp_right (min_le_left _ _).trans_lt
  obtain ⟨α, β, hα, hβ, h⟩ := key
  have hαβ : α ≤ β := le_of_not_ge fun h => hβ (hlow h hα)
  obtain ⟨x, hx⟩ := exists_v_eq α
  obtain ⟨y, hy⟩ := exists_v_eq β
  have h₂ := forall_or_of_radii hF' (I := Icc α β) fun f hf => (h f hf).imp
    (fun h δ hδ => h.trans_le hδ.1) fun h δ hδ => hδ.2.trans_lt h
  rcases h₂ with h₂ | h₂
  · exact hβ (by simpa [hy] using h₂ y (by simpa [hy] using hαβ))
  · exact h₂ x (by simpa [hx] using hαβ) (by simpa [hx] using hα)

/-- A nonempty definable set of values has an infimum. -/
theorem exists_isGLB {T : Γ K → Prop} (hT : Def[L, K] T) {α : Γ K} (hα : T α) :
    ∃ s, IsGLB {δ | T δ} s := by
  obtain ⟨β, hβ⟩ := exists_gt α
  obtain ⟨s, hs⟩ := exists_isLUB (L := L) (T := fun γ => ∀ δ, T δ → γ ≤ δ) (by fun_prop)
    (fun h h' δ hδ => h.trans (h' δ hδ)) (α₀ := 0) (β₀ := β) (fun _ _ => zero_le)
    fun h => (h α hα).not_gt hβ
  exact ⟨s, isLUB_lowerBounds.1 hs⟩

/-! ### Generic points -/

variable [Ample K]

/-- A definable property holds for the generic points of a closed ball, or it fails for the generic
points. -/
theorem eventually_or {P : K → Prop} (hP : Def[L, K] P) (p : K) (γ : Γ K) :
    (∀ᶠ x in gen p γ, P x) ∨ ∀ᶠ x in gen p γ, ¬ P x := by
  obtain ⟨A, hA, h⟩ := exists_finite_forall_iff hP (fun a x y => v (x - a) = max γ (v (p - a)) ∧
    v (y - a) = max γ (v (p - a))) fun a β => ⟨{a}, finite_singleton a, fun x y h => by
      rw [(h a rfl).1, (h a rfl).2]; exact ⟨Iff.rfl, Iff.rfl⟩⟩
  have h₁ : ∀ᶠ x in gen p γ, ∀ a ∈ A, v (x - a) = max γ (v (p - a)) :=
    (eventually_all_finite hA).2 fun a _ => eventually_gen_max a
  obtain ⟨y, hy⟩ := h₁.exists
  by_cases hPy : P y
  · exact .inl (h₁.mono fun x hx => (h x y fun a ha => ⟨hx a ha, hy a ha⟩).2 hPy)
  · exact .inr (h₁.mono fun x hx => (h x y fun a ha => ⟨hx a ha, hy a ha⟩).not.2 hPy)

theorem not_eventually_iff {P : K → Prop} (hP : Def[L, K] P) {p : K} {γ : Γ K} :
    (¬ ∀ᶠ x in gen p γ, P x) ↔ ∀ᶠ x in gen p γ, ¬ P x := by
  refine ⟨(eventually_or hP p γ).resolve_left, fun h h' => ?_⟩
  obtain ⟨x, h₁, h₂⟩ := (h.and h').exists
  exact h₁ h₂

/-! ### Definability of the generic quantifier -/

/-- A definable property holds for the generic points of a closed ball if and only if the ball is
covered by the set that is defined by the property and by a translate of this set. -/
theorem eventually_iff_exists {P : K → Prop} (hP : Def[L, K] P) {p : K} {γ : Γ K} :
    (∀ᶠ x in gen p γ, P x) ↔
      ∃ t, v t ≤ γ ∧ ∀ x, v (x - p) ≤ γ → P x ∨ P (x + t) := by
  constructor
  · intro h
    obtain ⟨A, hA, h⟩ := eventually_gen.1 h
    obtain ⟨t, ht, htA⟩ := (eventually_gen_le.and ((eventually_all_finite
      ((hA.prod hA).image fun z : K × K => z.1 - z.2)).2
        fun a _ => eventually_gen_ge (p := 0) (γ := γ) a)).exists
    rw [sub_zero] at ht
    refine ⟨t, ht, fun x hx => ?_⟩
    by_contra! hx'
    obtain ⟨a, ha, hxa⟩ : ∃ a ∈ A, v (x - a) < γ := by
      by_contra! h'
      exact hx'.1 (h x hx h')
    obtain ⟨b, hb, hxb⟩ : ∃ b ∈ A, v (x + t - b) < γ := by
      by_contra! h'
      exact hx'.2 (h (x + t) (by
        rw [add_sub_right_comm]
        exact Valuation.map_add_le v hx ht) h')
    refine (htA (b - a) ⟨(b, a), ⟨hb, ha⟩, rfl⟩).not_gt ?_
    rw [show t - (b - a) = (x + t - b) - (x - a) by ring]
    exact Valuation.map_sub_lt v hxb hxa
  · rintro ⟨t, ht, h⟩
    by_contra h'
    have h₁ := (not_eventually_iff hP).1 h'
    have h₂ : ∀ᶠ x in gen p γ, ¬ P (x + t) := by
      obtain ⟨A, hA, h₁⟩ := eventually_gen.1 h₁
      refine eventually_gen.2 ⟨(· - t) '' A, hA.image _, fun x hx hxA => h₁ _ ?_ fun a ha => ?_⟩
      · rw [add_sub_right_comm]
        exact Valuation.map_add_le v hx ht
      · simpa [sub_sub_eq_add_sub] using hxA _ ⟨a, ha, rfl⟩
    obtain ⟨x, hx, h₃, h₄⟩ := (eventually_gen_le.and (h₁.and h₂)).exists
    exact (h x hx).elim h₃ h₄

@[fun_prop]
theorem def_eventually [IsSort L K X] {P : X → K → Prop} {p : X → K} {γ : X → Γ K}
    (hP : Def[L, K] fun z : X × K => P z.1 z.2) (hp : Def[L, K] p) (hγ : Def[L, K] γ) :
    Def[L, K] fun x => ∀ᶠ y in gen (p x) (γ x), P x y := by
  simp only [fun x => eventually_iff_exists (def_fiber hP x) (p := p x) (γ := γ x)]
  fun_prop

/-- For a definable family of sets, it is definable whether a member is infinite. -/
theorem def_infinite [IsSort L K X] {P : X → K → Prop}
    (hP : Def[L, K] fun z : X × K => P z.1 z.2) : Def[L, K] fun x => {y | P x y}.Infinite := by
  have h (x : X) : {y | P x y}.Infinite ↔ ∃ p, ∃ γ : Γ K, γ ≠ 0 ∧ ∀ y, v (y - p) < γ → P x y := by
    constructor
    · intro h
      obtain ⟨p, -, γ, hγ, h⟩ := exists_ball (def_fiber hP x) h
      exact ⟨p, γ, hγ, h⟩
    · rintro ⟨p, γ, hγ, h⟩
      exact infinite_of_ball hγ h
  simp only [h]
  fun_prop

end P0070
