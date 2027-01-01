module

public import Formalized.P0070.Definable

/-!
# Radii that are chosen at generic points

Let `K` be a valued field with more structure as in `Formalized.P0070.Definable`. The main result of
this file says that the value group and the set of the open balls of radius `γ` in a closed ball of
radius `γ` (a copy of the residue field) have little to do with each other:

* `P0070.exists_eventually`: let `P` be a definable relation between points and values. If for every
  generic point `x` of a closed ball there is a value `δ` with `P x δ`, then there is one value `δ`
  such that `P x δ` holds for all generic points.
* `P0070.eventually_forall`: if for every `δ` the relation `P x δ` holds for the generic points `x`,
  then the generic points satisfy `P x δ` for all `δ`.

We draw some conclusions on finite sets.

* `P0070.finite_exists`: the union of a definable family of finite subsets of `K` is finite if the
  family is indexed by the value group.
* `P0070.finite_values`: a definable function that is constant on all open balls of radius `γ` takes
  only finitely many values on a closed ball of radius `γ`.
* `P0070.exists_gt_forall_ball`: a uniform choice of a radius.
-/

@[expose] public section

open Set Filter FirstOrder FirstOrder.Language

universe u

namespace P0070

variable {L : Language} {K : Type u} [Field K] [ValField K] [L.Structure K] [CMin L K]
  {p : K} {γ : Γ K}

/-- The function `h` is constant on the open ball with centre `x` and radius `δ`. -/
def Const (h : K → K) (x : K) (δ : Γ K) : Prop := ∀ y, v (y - x) < δ → h y = h x

theorem Const.of_lt {h : K → K} {x y : K} {δ : Γ K} (hx : Const h x δ) (hy : v (y - x) < δ) :
    Const h y δ := fun z hz => by rw [hx y hy, hx z (v_sub_lt hz hy)]

theorem Const.mono {h : K → K} {x : K} {δ δ' : Γ K} (hx : Const h x δ) (hδ : δ' ≤ δ) :
    Const h x δ' := fun y hy => hx y (hy.trans_le hδ)

@[fun_prop]
theorem def_const {X : Type*} [PlotSpace L K X] [IsSort L K X] {h : K → K}
    (hh : Def[L, K] h) {f : X → K} {δ : X → Γ K} (hf : Def[L, K] f) (hδ : Def[L, K] δ) :
    Def[L, K] fun x => Const h (f x) (δ x) := by
  unfold Const
  fun_prop

/-! ### The choice of a radius -/

variable [Ample K]

/-- A special case of `exists_eventually`, for functions that are constant on the open balls of
radius `γ`. If there was no such value, then the image of the function would contain an interval. So
it would contain two disjoint intervals, and the preimages of both would be generic. -/
theorem exists_eventually_of_unique {P : K → Γ K → Prop}
    (hP : Def[L, K] fun z : K × Γ K => P z.1 z.2)
    (hinv : ∀ x y δ, v (y - x) < γ → P x δ → P y δ) (huniq : ∀ x δ δ', P x δ → P x δ' → δ = δ')
    (h : ∀ᶠ x in gen p γ, ∃ δ, P x δ) : ∃ δ, ∀ᶠ x in gen p γ, P x δ := by
  by_contra hno
  have h₁ (δ : Γ K) : ∀ᶠ x in gen p γ, ¬ P x δ :=
    (not_eventually_iff (L := L) (by fun_prop)).1 fun h => hno ⟨δ, h⟩
  have hT : Def[L, K] fun δ : Γ K => ∃ x, v (x - p) ≤ γ ∧ P x δ := by fun_prop
  have hinf : {δ : Γ K | ∃ x, v (x - p) ≤ γ ∧ P x δ}.Infinite := by
    intro hfin
    obtain ⟨x, hx, ⟨δ, hδ⟩, h₂⟩ := (eventually_gen_le.and (h.and
      ((eventually_all_finite hfin).2 fun δ _ => h₁ δ))).exists
    exact h₂ δ ⟨x, hx, hδ⟩ hδ
  obtain ⟨α, β, hαβ, hI⟩ := exists_Ioo hT hinf
  obtain ⟨c, hc, hc'⟩ := exists_between hαβ
  have key (α' β' : Γ K) (h₁ : α ≤ α') (h₂ : α' < β') (h₃ : β' ≤ β) :
      ∀ᶠ x in gen p γ, ∃ δ, δ ∈ Ioo α' β' ∧ P x δ := by
    by_contra h'
    have hd : Def[L, K] fun x => ∃ δ, δ ∈ Ioo α' β' ∧ P x δ := by
      simp only [mem_Ioo]
      fun_prop
    obtain ⟨A, hA, h'⟩ := eventually_gen.1 ((not_eventually_iff hd).1 h')
    refine Ioo_infinite h₂ ((hA.image fun a => Classical.epsilon (P a)).subset fun δ hδ => ?_)
    obtain ⟨x, hx, hxδ⟩ := hI δ ⟨h₁.trans_lt hδ.1, hδ.2.trans_le h₃⟩
    obtain ⟨a, ha, hxa⟩ : ∃ a ∈ A, v (x - a) < γ := by
      by_contra! h₅
      exact h' x hx h₅ ⟨δ, hδ, hxδ⟩
    have haδ := hinv x a δ (v_sub_comm x a ▸ hxa) hxδ
    exact ⟨a, ha, huniq a _ _ (Classical.epsilon_spec ⟨δ, haδ⟩) haδ⟩
  obtain ⟨x, ⟨δ, hδ, h₂⟩, δ', hδ', h₃⟩ :=
    ((key α c le_rfl hc hc'.le).and (key c β hc.le hc' le_rfl)).exists
  obtain rfl := huniq x _ _ h₂ h₃
  exact hδ.2.not_gt hδ'.1

/-- **Choice of a radius.** Let `P` be a definable relation between points and values. If for every
generic point `x` of a closed ball there is a value `δ` with `P x δ`, then there is one value `δ`
such that `P x δ` holds for all generic points. -/
theorem exists_eventually {P : K → Γ K → Prop} (hP : Def[L, K] fun z : K × Γ K => P z.1 z.2)
    (h : ∀ᶠ x in gen p γ, ∃ δ, P x δ) : ∃ δ, ∀ᶠ x in gen p γ, P x δ := by
  rcases eq_or_ne γ 0 with rfl | hγ
  · -- the ball is a point
    have h₀ {x : K} (hx : v (x - p) ≤ 0) : x = p := by simpa [sub_eq_zero] using hx
    obtain ⟨x, hx, δ, hδ⟩ := (eventually_gen_le.and h).exists
    exact ⟨δ, eventually_gen_le.mono fun y hy => h₀ hy ▸ h₀ hx ▸ hδ⟩
  by_contra hno
  -- we replace `P` by a relation that depends only on the open ball of radius `γ`
  let Q : K → Γ K → Prop := fun x δ => ∃ y, v (y - x) < γ ∧ P y δ
  have hQ : Def[L, K] fun z : K × Γ K => Q z.1 z.2 := by fun_prop
  have hinv (x y : K) (h : v (y - x) < γ) : Q x = Q y := by
    have h₁ (x y : K) (h : v (y - x) < γ) (δ) : Q x δ → Q y δ := fun ⟨z, hz, h'⟩ =>
      ⟨z, v_sub_lt hz (v_sub_comm x y ▸ h), h'⟩
    exact funext fun δ => propext ⟨h₁ x y h δ, h₁ y x (v_sub_comm x y ▸ h) δ⟩
  have h₂ (δ : Γ K) : ∀ᶠ x in gen p γ, ¬ Q x δ :=
    (eventually_gen_ball ((not_eventually_iff (L := L) (by fun_prop)).1
      fun h => hno ⟨δ, h⟩)).mono fun x hx ⟨y, hy, h⟩ => hx y hy h
  have h₃ : ∀ᶠ x in gen p γ, ∃ δ, Q x δ := h.mono fun x ⟨δ, hδ⟩ =>
    ⟨δ, x, by simpa [pos_iff_ne_zero] using hγ, hδ⟩
  -- the infimum of the values `δ` with `Q x δ` is constant
  obtain ⟨i, hi⟩ := exists_eventually_of_unique (P := fun x i => (∀ δ, Q x δ → i ≤ δ) ∧
      ∀ β, (∀ δ, Q x δ → β ≤ δ) → β ≤ i) (p := p) (γ := γ) (L := L) (by fun_prop)
    (fun x y δ h h' => by rwa [← hinv x y h])
    (fun x δ δ' h h' => (h'.2 _ h.1).antisymm (h.2 _ h'.1))
    (h₃.mono fun x ⟨δ, hδ⟩ =>
      let ⟨i, hi⟩ := exists_isGLB (def_fiber hQ x) hδ
      ⟨i, fun δ hδ => hi.1 hδ, fun β hβ => hi.2 hβ⟩)
  -- the supremum of the values `j` with `Q x δ` for all `δ` between `i` and `j` is constant
  let J : K → Γ K → Prop := fun x j => ∀ δ, i < δ → δ < j → Q x δ
  have hJ : Def[L, K] fun z : K × Γ K => J z.1 z.2 := by fun_prop
  obtain ⟨j, hj⟩ := exists_eventually_of_unique (P := fun x j => (∀ δ, J x δ → δ ≤ j) ∧
      ∀ β, (∀ δ, J x δ → δ ≤ β) → j ≤ β) (p := p) (γ := γ) (L := L) (by fun_prop)
    (fun x y δ h h' => by simpa only [J, ← hinv x y h] using h')
    (fun x δ δ' h h' => (h.2 _ h'.1).antisymm (h'.2 _ h.1)) (by
      obtain ⟨β, hβ⟩ := exists_gt i
      obtain ⟨δ, hδ, hδ'⟩ := exists_between hβ
      refine (h₂ δ).mono fun x hx => ?_
      obtain ⟨j, hj⟩ := exists_isLUB (def_fiber hJ x) (fun h h' δ h₁ h₂ => h' δ h₁ (h₂.trans_le h))
        (α₀ := i) (β₀ := β) (fun δ h₁ h₂ => absurd h₁ h₂.not_gt) fun h => hx (h δ hδ hδ')
      exact ⟨j, fun δ hδ => hj.1 hδ, fun β hβ => hj.2 hβ⟩)
  -- the infimum is not attained, so `i < j`
  have hij : i < j := by
    obtain ⟨x, hxi, hxj, hxQ⟩ := (hi.and (hj.and (h₂ i))).exists
    obtain ⟨ρ, hρ, h₄⟩ := exists_right (P := fun y => Q x (v y))
      ((def_fiber hQ x).comp (def_v .id)) 0 i
    refine hρ.trans_le (hxj.1 ρ ?_)
    rcases h₄ with h₄ | h₄
    · intro δ h₁ h₂
      obtain ⟨y, rfl⟩ := exists_v_eq δ
      exact h₄ y (by simpa using ⟨h₁, h₂⟩)
    · refine absurd (hxi.2 ρ fun δ hδ => not_lt.1 fun h₅ => ?_) hρ.not_ge
      obtain ⟨y, rfl⟩ := exists_v_eq δ
      have h₆ : i < v y := lt_of_le_of_ne (hxi.1 _ hδ) fun h => hxQ (h ▸ hδ)
      exact h₄ y (by simpa using ⟨h₆, h₅⟩) hδ
  obtain ⟨δ, hδ, hδ'⟩ := exists_between hij
  obtain ⟨x, hx, hx'⟩ := (hj.and (h₂ δ)).exists
  refine hδ'.not_ge (hx.2 δ fun δ' h => not_lt.1 fun h' => hx' (h δ hδ h'))

/-- If for every value `δ` the relation `P x δ` holds for the generic points `x` of a closed ball,
then the generic points satisfy `P x δ` for all `δ`. -/
theorem eventually_forall {P : K → Γ K → Prop} (hP : Def[L, K] fun z : K × Γ K => P z.1 z.2)
    (h : ∀ δ, ∀ᶠ x in gen p γ, P x δ) : ∀ᶠ x in gen p γ, ∀ δ, P x δ := by
  by_contra h'
  have h₁ := (not_eventually_iff (L := L) (by fun_prop)).1 h'
  simp only [not_forall] at h₁
  obtain ⟨δ, hδ⟩ := exists_eventually (L := L) (P := fun x δ => ¬ P x δ) (by fun_prop) h₁
  obtain ⟨x, h₁, h₂⟩ := (hδ.and (h δ)).exists
  exact h₁ h₂

/-- The union of a definable family of finite subsets of `K` that is indexed by the value group is
finite. -/
theorem finite_exists {D : Γ K → K → Prop} (hD : Def[L, K] fun z : Γ K × K => D z.1 z.2)
    (h : ∀ δ, {x | D δ x}.Finite) : {x | ∃ δ, D δ x}.Finite := by
  by_contra h'
  obtain ⟨p, -, η, hη, hp⟩ := exists_ball (L := L) (P := fun x => ∃ δ, D δ x) (by fun_prop) h'
  obtain ⟨γ, h₀, h₁⟩ := exists_between (pos_iff_ne_zero.2 hη)
  obtain ⟨δ, hδ⟩ := exists_eventually (L := L) (P := fun x δ => D δ x) (p := p) (γ := γ)
    (by fun_prop)    (eventually_gen_le.mono fun x hx => hp x (hx.trans_lt h₁))
  exact infinite_of_eventually_gen h₀.ne' hδ (h δ)

/-- Consider the open balls of radius `γ` in a closed ball of radius `γ` on which the definable
function `h` is constant. On these balls `h` takes only finitely many values. -/
theorem finite_values {h : K → K} (hh : Def[L, K] h) (p : K) (γ : Γ K) :
    {z | ∃ x, v (x - p) ≤ γ ∧ Const h x γ ∧ h x = z}.Finite := by
  by_contra hinf
  obtain ⟨z₀, -, η, hη, hz⟩ := exists_ball (L := L)
    (P := fun z => ∃ x, v (x - p) ≤ γ ∧ Const h x γ ∧ h x = z) (by fun_prop) hinf
  obtain ⟨δ₀, hδ₀⟩ := exists_eventually (L := L) (P := fun x δ => v (h x - z₀) = δ) (p := p)
    (γ := γ) (by fun_prop) (.of_forall fun x => ⟨_, rfl⟩)
  obtain ⟨A, hA, hA'⟩ := eventually_gen.1 hδ₀
  refine Ioo_infinite (pos_iff_ne_zero.2 hη) (((hA.image fun a => v (h a - z₀)).insert δ₀).subset
    fun δ hδ => ?_)
  obtain ⟨z, hz'⟩ := exists_v_sub_eq z₀ δ
  obtain ⟨x, hx, hc, rfl⟩ := hz z (hz' ▸ hδ.2)
  by_cases hxA : ∀ a ∈ A, γ ≤ v (x - a)
  · exact .inl (hz' ▸ hA' x hx hxA)
  · push Not at hxA
    obtain ⟨a, ha, hxa⟩ := hxA
    exact .inr ⟨a, ha, by simp only [← hz', hc a (v_sub_comm x a ▸ hxa)]⟩

/-- **Uniform choice of a radius.** Let the definable relation `R x δ` between the points of a
closed ball of radius `γ` and the values `δ > ρ` depend only on the open ball of radius `γ` that
contains `x`, and suppose that it passes to smaller values. If for every `x` there is a value
`δ > ρ` with `R x δ`, then there is one value for all `x`. -/
theorem exists_gt_forall_ball {R : K → Γ K → Prop} (hR : Def[L, K] fun z : K × Γ K => R z.1 z.2)
    {ρ : Γ K} (hinv : ∀ x y δ, v (x - p) ≤ γ → v (y - x) < γ → R x δ → R y δ)
    (hanti : ∀ x δ δ', ρ < δ' → δ' ≤ δ → R x δ → R x δ')
    (h : ∀ x, v (x - p) ≤ γ → ∃ δ, ρ < δ ∧ R x δ) :
    ∃ δ, ρ < δ ∧ ∀ x, v (x - p) ≤ γ → R x δ := by
  obtain ⟨δ₀, hδ₀⟩ := exists_eventually (L := L) (P := fun x δ => ρ < δ ∧ R x δ) (p := p) (γ := γ)
    (by fun_prop) (eventually_gen_le.mono h)
  have h₀ : ρ < δ₀ := hδ₀.exists.elim fun _ h => h.1
  obtain ⟨A, hA, hA'⟩ := eventually_gen.1 hδ₀
  choose! δ hδ hδR using h
  obtain ⟨δ₁, h₁, h₂⟩ := exists_gt_forall ((hA.image δ).insert δ₀) ρ
  refine ⟨δ₁, h₁, fun x hx => ?_⟩
  by_cases hxA : ∀ a ∈ A, γ ≤ v (x - a)
  · exact hanti x _ _ h₁ ((h₂ _ (.inl rfl)).resolve_left h₀.not_ge) (hA' x hx hxA).2
  · push Not at hxA
    obtain ⟨a, ha, hxa⟩ := hxA
    have ha' : v (a - p) ≤ γ := v_sub_le (v_sub_comm x a ▸ hxa.le) hx
    exact hanti x _ _ h₁ ((h₂ _ (.inr ⟨a, ha, rfl⟩)).resolve_left (hδ a ha').not_ge)
      (hinv a x _ ha' hxa (hδR a ha'))

end P0070
