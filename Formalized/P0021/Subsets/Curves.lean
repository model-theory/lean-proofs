module

public import Formalized.P0021.Subsets.DimensionOne
public import Formalized.P0021.Subsets.Lift
import Formalized.Common.Trichotomy.ExcellentRelations
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-!
# Curves near a generic point

Let `M` be a strongly minimal structure on a set of points of a power of the saturated valued field
`K`, with an excellent family of plane curves. A quadruple `(x, y, s₁, s₂)` of elements of `M` such
that the point `(x, y)` lies on the curve with the parameter `(s₁, s₂)` is *generic*
(`P0021.BigPair.Gen`) if it has rank three, the largest possible rank.

If three entries of a generic quadruple are replaced by infinitely near elements, then there is
exactly one element that is infinitely near to the remaining entry and completes the three elements
to a quadruple of the family (`P0021.BigPair.Gen.exists_near`, `P0021.BigPair.Gen.eq_of_near`). So
near a generic quadruple each entry is a function of the other three.
-/

@[expose] public section

open Set Cardinal FirstOrder FirstOrder.Language FieldClosure TauCeti Trichotomy
open ClosureOperator (mem_closure_trans)

universe u u' v' w'

namespace P0021

namespace BigPair

variable {K : Type u} [Field K] [ValuedField K] [IsAlgClosed K] {κ : Cardinal.{u}}
  {L' : Language.{u', v'}} {M : Type u} [L'.Structure M] {n : ℕ} {BP : BigPair K κ L' M n}
  {E₀ E' : Subfield K} {F : ExcellentFamily L' M}

/-! ### Tuples of elements near a given tuple -/

omit [ValuedField K] [IsAlgClosed K] in
/-- Points with the same polynomial relations over `E` have the same rank over `E`. -/
theorem rk_eq_of_ideal_eq {E : Subfield K} {σ : Type*} [Finite σ] {a a' : σ → K}
    (h : ideal E a = ideal E a') : (fcl K).rk E (range a) = (fcl K).rk E (range a') := by
  have h₁ := height_ideal_add_rk E a
  have h₂ := height_ideal_add_rk E a'
  rw [h] at h₁
  lift (ideal E a').height to ℕ using
    Ideal.height_ne_top (Ideal.IsPrime.ne_top inferInstance) with c
  norm_cast at h₁ h₂
  omega

variable (BP) in
/-- The dimension of `M` is one. -/
theorem dim_eq_one : BP.dim = 1 := le_antisymm BP.dim_le_one dim_pos

/-- **Lifting along a projection, for elements of `M`.** Let `t'` be infinitely near to the tuple
`t`, and let it satisfy the polynomial relations over `E₀` that hold for `t`. Then for every tuple
`s` there is an infinitely near tuple `s'` such that `(t', s')` satisfies the polynomial relations
over `E₀` that hold for `(t, s)`. -/
theorem exists_near_tup (h₀ : BP.E ≤ E₀) (hE : E₀ ≤ E') (hE' : coarse E' ≠ ⊤) {α β : Type}
    [Finite α] [Finite β] {t t' : α → M} {s : β → M} (ht : ∀ i, t i ∈ BP.pts E')
    (hs : ∀ i, s i ∈ BP.pts E') (h : ∀ i, BP.NearM E' (t' i) (t i))
    (hid : ideal E₀ (BP.tup t) ≤ ideal E₀ (BP.tup t')) :
    ∃ s' : β → M, (∀ i, BP.NearM E' (s' i) (s i)) ∧
      ideal E₀ (BP.tup (Sum.elim t s)) ≤ ideal E₀ (BP.tup (Sum.elim t' s')) := by
  obtain ⟨b, hb, hid'⟩ := exists_near_lift hE hE' (tup_mem ht) (tup_mem hs)
    (fun p => h p.1 p.2) hid
  let j (p : (α ⊕ β) × Fin n) : (α × Fin n) ⊕ (β × Fin n) :=
    Sum.elim (fun i => .inl (i, p.2)) (fun i => .inr (i, p.2)) p.1
  have h₁ : ideal E₀ (BP.tup (Sum.elim t s)) ≤ ideal E₀ (Sum.elim (BP.tup t') b ∘ j) := by
    rw [tup_sumElim]
    exact ideal_comp_le hid' j
  obtain ⟨r, hr, -⟩ := exists_tup_eq_of_near h₀ hE (t := Sum.elim t s)
    (z := Sum.elim (BP.tup t') b ∘ j)
    (by rintro (i | i); exacts [ht i, hs i])
    (by rintro ⟨i | i, l⟩; exacts [h i l, hb (i, l)]) h₁
  have h₂ : r = Sum.elim t' (r ∘ .inr) := by
    funext i
    rcases i with i | i
    · exact BP.injective (funext fun l => congrFun hr (.inl i, l))
    · rfl
  refine ⟨r ∘ .inr, fun i l => ?_, ?_⟩
  · have h₃ : BP.emb (r (.inr i)) l = b (i, l) := congrFun hr (.inr i, l)
    rw [Function.comp_apply, h₃]
    exact hb (i, l)
  · rw [← h₂, hr]
    exact h₁

omit [IsAlgClosed K] in
/-- **Uniqueness of near algebraic elements of `M`.** Let `t'` be infinitely near to the tuple `t`
over `E'`, with a rank over `E₀` that is not larger than the rank of `t`. Two elements of `M` that
are infinitely near to the same element and have coordinates that are algebraic over `E₀` and the
coordinates of `t'` are equal. -/
theorem NearM.eq_of_subset (hE : E₀ ≤ E') {α : Type} [Finite α] {t t' : α → M}
    (ht : ∀ i, t i ∈ BP.pts E') (h : ∀ i, BP.NearM E' (t' i) (t i))
    (hr : (fcl K).rk E₀ (BP.crds (range t')) ≤ (fcl K).rk E₀ (BP.crds (range t))) {m m' m₀ : M}
    (hm₀ : m₀ ∈ BP.pts E') (hm : BP.NearM E' m m₀) (hm' : BP.NearM E' m' m₀)
    (h₁ : BP.crds {m} ⊆ fcl K (E₀ ∪ BP.crds (range t')))
    (h₂ : BP.crds {m'} ⊆ fcl K (E₀ ∪ BP.crds (range t'))) : m = m' := by
  rw [← range_tup] at h₁ h₂
  rw [← range_tup, ← range_tup] at hr
  rw [crds_singleton] at h₁ h₂
  exact BP.injective (funext fun l => eq_of_near hE (tup_mem ht) (fun p => h p.1 p.2) hr (hm₀ l)
    (hm l) (hm' l) (h₁ (mem_range_self l)) (h₂ (mem_range_self l)))

omit [IsAlgClosed K] in
/-- The coordinates of a member of a tuple are algebraic over the coordinates of the tuple. -/
theorem crds_member_subset {α : Type*} (t : α → M) (i : α) (D : Set K) :
    BP.crds {t i} ⊆ fcl K (D ∪ BP.crds (range t)) :=
  ((crds_mono (singleton_subset_iff.2 (mem_range_self i))).trans subset_union_right).trans
    ((fcl K).le_closure _)

/-! ### Generic quadruples -/

variable (BP F) in
/-- The quadruple `τ` consists of a point and a parameter such that the point lies on the curve with
this parameter, and it has rank three over `E`. -/
def Gen (τ : Fin 4 → M) : Prop :=
  ((τ 0, τ 1), (τ 2, τ 3)) ∈ F.I ∧ 3 ≤ (fcl K).rk BP.E (BP.crds (range τ))

omit [Field K] [ValuedField K] [IsAlgClosed K] in
/-- Each entry of a quadruple of the family is algebraic over the other three. -/
theorem quad_mem_acl {τ : Fin 4 → M} (h : ((τ 0, τ 1), (τ 2, τ 3)) ∈ F.I) (i : Fin 4) :
    τ i ∈ L'.acl M (range fun j : {j // j ≠ i} => τ j) := by
  fin_cases i
  · refine (L'.acl M).monotone ?_ (F.x_mem_acl h)
    rintro z (rfl | rfl | rfl)
    exacts [⟨⟨1, by decide⟩, rfl⟩, ⟨⟨2, by decide⟩, rfl⟩, ⟨⟨3, by decide⟩, rfl⟩]
  · refine (L'.acl M).monotone ?_ (F.y_mem_acl h)
    rintro z (rfl | rfl | rfl)
    exacts [⟨⟨0, by decide⟩, rfl⟩, ⟨⟨2, by decide⟩, rfl⟩, ⟨⟨3, by decide⟩, rfl⟩]
  · refine (L'.acl M).monotone ?_ (F.fst_mem_acl h)
    rintro z (rfl | rfl | rfl)
    exacts [⟨⟨0, by decide⟩, rfl⟩, ⟨⟨1, by decide⟩, rfl⟩, ⟨⟨3, by decide⟩, rfl⟩]
  · refine (L'.acl M).monotone ?_ (F.snd_mem_acl h)
    rintro z (rfl | rfl | rfl)
    exacts [⟨⟨0, by decide⟩, rfl⟩, ⟨⟨1, by decide⟩, rfl⟩, ⟨⟨2, by decide⟩, rfl⟩]

/-- The coordinates of each entry of a quadruple of the family are algebraic over the coordinates of
the other three. -/
theorem crds_quad_subset {τ : Fin 4 → M} (h : ((τ 0, τ 1), (τ 2, τ 3)) ∈ F.I) (i : Fin 4)
    {D : Set K} (hD : (BP.E : Set K) ⊆ fcl K D) (h₁ : ∀ j ≠ i, BP.crds {τ j} ⊆ fcl K D) :
    BP.crds {τ i} ⊆ fcl K D := by
  refine crds_subset_of_subset_acl hD (A := range fun j : {j // j ≠ i} => τ j) ?_
    (singleton_subset_iff.2 (quad_mem_acl h i))
  refine iUnion₂_subset fun m hm => ?_
  obtain ⟨j, rfl⟩ := hm
  rw [← crds_singleton]
  exact h₁ j j.2

/-- Three entries of a generic quadruple have rank three. -/
theorem Gen.rk_ne {τ : Fin 4 → M} (h : BP.Gen F τ) (i : Fin 4) :
    3 ≤ (fcl K).rk BP.E (BP.crds (range fun j : {j // j ≠ i} => τ j)) := by
  refine h.2.trans ((isPregeometry_fcl K).rk_mono (finite_crds (finite_range _)) ?_)
  have h₁ (j) (hj : j ≠ i) : BP.crds {τ j} ⊆
      fcl K (BP.E ∪ BP.crds (range fun j : {j // j ≠ i} => τ j)) :=
    crds_member_subset (fun j : {j // j ≠ i} => τ j) ⟨j, hj⟩ _
  refine iUnion₂_subset fun m hm => ?_
  obtain ⟨j, rfl⟩ := hm
  rw [← crds_singleton]
  by_cases hj : j = i
  · subst hj
    exact crds_quad_subset h.1 j (subset_union_left.trans ((fcl K).le_closure _)) h₁
  · exact h₁ j hj

/-- A quadruple of the family has rank at most three. -/
theorem rk_quad_le {τ : Fin 4 → M} (h : ((τ 0, τ 1), (τ 2, τ 3)) ∈ F.I) :
    (fcl K).rk BP.E (BP.crds (range τ)) ≤ 3 := by
  have h₁ (j) (hj : j ≠ 3) : BP.crds {τ j} ⊆
      fcl K (BP.E ∪ BP.crds (range fun j : {j : Fin 4 // j ≠ 3} => τ j)) :=
    crds_member_subset (fun j : {j : Fin 4 // j ≠ 3} => τ j) ⟨j, hj⟩ _
  have h₂ : BP.crds (range τ) ⊆
      fcl K (BP.E ∪ BP.crds (range fun j : {j : Fin 4 // j ≠ 3} => τ j)) := by
    refine iUnion₂_subset fun m hm => ?_
    obtain ⟨j, rfl⟩ := hm
    rw [← crds_singleton]
    by_cases hj : j = 3
    · subst hj
      exact crds_quad_subset h 3 (subset_union_left.trans ((fcl K).le_closure _)) h₁
    · exact h₁ j hj
  refine ((isPregeometry_fcl K).rk_mono (finite_crds (finite_range _)) h₂).trans ?_
  refine (rk_crds_le_ncard le_rfl (finite_range _)).trans ?_
  rw [dim_eq_one, one_mul, ← image_univ]
  refine (ncard_image_le finite_univ).trans ?_
  rw [ncard_univ, Nat.card_eq_fintype_card]
  decide

/-- Each entry of a generic quadruple has rank one. -/
theorem Gen.one_le_rk {τ : Fin 4 → M} (h : BP.Gen F τ) (i : Fin 4) :
    1 ≤ (fcl K).rk BP.E (BP.crds {τ i}) := by
  have hK := isPregeometry_fcl K
  refine hK.one_le_rk (finite_crds (finite_singleton _)) fun h₀ => ?_
  -- otherwise three of the entries would have rank two
  obtain ⟨i', hi'⟩ : ∃ i' : Fin 4, i' ≠ i := exists_ne i
  let S : Set M := range fun j : {j : Fin 4 // j ≠ i ∧ j ≠ i'} => τ j
  have h₁ : BP.crds (range fun j : {j // j ≠ i'} => τ j) ⊆ fcl K (BP.E ∪ BP.crds S) := by
    refine iUnion₂_subset fun m hm => ?_
    obtain ⟨j, rfl⟩ := hm
    rw [← crds_singleton]
    by_cases hj : (j : Fin 4) = i
    · dsimp only
      rw [hj]
      exact h₀.trans ((fcl K).monotone subset_union_left)
    · exact crds_member_subset (fun j : {j : Fin 4 // j ≠ i ∧ j ≠ i'} => τ j) ⟨j, hj, j.2⟩ _
  have h₂ := (h.rk_ne i').trans ((hK.rk_mono (finite_crds (finite_range _)) h₁).trans
    (rk_crds_le_ncard le_rfl (finite_range _)))
  have h₃ : S.ncard ≤ 2 := by
    refine (image_univ (f := fun j : {j : Fin 4 // j ≠ i ∧ j ≠ i'} => τ j) ▸
      ncard_image_le finite_univ).trans ?_
    rw [ncard_univ, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have h₄ : ∀ i i' : Fin 4, i' ≠ i →
        (Finset.univ.filter fun x : Fin 4 => x ≠ i ∧ x ≠ i').card ≤ 2 := by decide
    exact h₄ i i' hi'
  rw [dim_eq_one, one_mul] at h₂
  exact absurd (h₂.trans h₃) (by norm_num)

/-- If three entries of a generic quadruple are replaced by infinitely near elements, then an
element infinitely near to the fourth entry completes them to a quadruple of the family. -/
theorem Gen.exists_near {τ : Fin 4 → M} (h : BP.Gen F τ) (hE : BP.E ≤ E') (hE' : coarse E' ≠ ⊤)
    (hτ : ∀ j, τ j ∈ BP.pts E') (i : Fin 4) {τ' : Fin 4 → M}
    (hnear : ∀ j ≠ i, BP.NearM E' (τ' j) (τ j)) :
    ∃ m, BP.NearM E' m (τ i) ∧ ∀ σ : Fin 4 → M, σ i = m → (∀ j ≠ i, σ j = τ' j) →
      ((σ 0, σ 1), (σ 2, σ 3)) ∈ F.I := by
  have hid := ideal_tup_eq_of_near le_rfl hE (t := fun j : {j // j ≠ i} => τ j)
    (t' := fun j => τ' j) (fun j => hτ j) (fun j => hnear j j.2) (by
      rw [dim_eq_one, one_mul, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
        Fintype.card_fin, Fintype.card_subtype_eq]
      exact h.rk_ne i)
  obtain ⟨s, hs, hsid⟩ := exists_near_tup le_rfl hE hE' (t := fun j : {j // j ≠ i} => τ j)
    (t' := fun j => τ' j) (s := fun _ : Unit => τ i) (fun j => hτ j) (fun _ => hτ i)
    (fun j => hnear j j.2) hid.ge
  refine ⟨s (), hs (), fun σ hσ hσ' => ?_⟩
  let e (j : Fin 4) : {j // j ≠ i} ⊕ Unit := if h : j = i then .inr () else .inl ⟨j, h⟩
  have he₁ : e i = .inr () := dite_eq_left rfl
  have he₂ (j) (hj : j ≠ i) : e j = .inl ⟨j, hj⟩ := dite_eq_right hj
  have h₁ (j) : Sum.elim (fun j : {j // j ≠ i} => τ j) (fun _ : Unit => τ i) (e j) = τ j := by
    by_cases hj : j = i
    · subst hj
      rw [he₁]
      rfl
    · rw [he₂ j hj]
      rfl
  have h₂ (j) : Sum.elim (fun j : {j // j ≠ i} => τ' j) s (e j) = σ j := by
    by_cases hj : j = i
    · subst hj
      rw [he₁, hσ]
      rfl
    · rw [he₂ j hj, hσ' j hj]
      rfl
  have hS : L'.IsDefinableSetOver (∅ : Set M) {ω : {j // j ≠ i} ⊕ Unit → M |
      ((ω (e 0), ω (e 1)), (ω (e 2), ω (e 3))) ∈ F.I} := F.definableOver_mem (by fun_prop)
  have h₃ := (mem_iff_of_tup_near le_rfl hE (t := Sum.elim (fun j : {j // j ≠ i} => τ j)
    fun _ : Unit => τ i) (t' := Sum.elim (fun j : {j // j ≠ i} => τ' j) s) (by
    rintro (j | j)
    exacts [hτ j, hτ i]) (by
    rintro (j | j)
    exacts [hnear j j.2, hs j]) hsid (empty_subset _) hS).2 (by
      change ((_, _), (_, _)) ∈ F.I
      rw [h₁, h₁, h₁, h₁]
      exact h.1)
  change ((_, _), (_, _)) ∈ F.I at h₃
  rwa [h₂, h₂, h₂, h₂] at h₃

/-- The near element in `Gen.exists_near` is unique. -/
theorem Gen.eq_of_near {τ : Fin 4 → M} (h : BP.Gen F τ) (hE : BP.E ≤ E')
    (hτ : ∀ j, τ j ∈ BP.pts E') (i : Fin 4) {σ σ' : Fin 4 → M}
    (hσ : ∀ j, BP.NearM E' (σ j) (τ j)) (hσ' : BP.NearM E' (σ' i) (τ i))
    (hσσ' : ∀ j ≠ i, σ j = σ' j) (h₁ : ((σ 0, σ 1), (σ 2, σ 3)) ∈ F.I)
    (h₂ : ((σ' 0, σ' 1), (σ' 2, σ' 3)) ∈ F.I) : σ i = σ' i := by
  have hD : (BP.E : Set K) ⊆ fcl K (BP.E ∪ BP.crds (range fun j : {j // j ≠ i} => σ j)) :=
    subset_union_left.trans ((fcl K).le_closure _)
  have h₃ (j) (hj : j ≠ i) : BP.crds {σ j} ⊆
      fcl K (BP.E ∪ BP.crds (range fun j : {j // j ≠ i} => σ j)) :=
    crds_member_subset (fun j : {j // j ≠ i} => σ j) ⟨j, hj⟩ _
  refine NearM.eq_of_subset hE (t := fun j : {j // j ≠ i} => τ j) (fun j => hτ j)
    (fun j => hσ j) ?_ (hτ i) (hσ i) hσ' (crds_quad_subset h₁ i hD h₃)
    (crds_quad_subset h₂ i hD fun j hj => ?_)
  · refine le_trans ?_ (h.rk_ne i)
    refine (rk_crds_le_ncard le_rfl (finite_range _)).trans ?_
    rw [dim_eq_one, one_mul, ← image_univ]
    refine (ncard_image_le finite_univ).trans ?_
    rw [ncard_univ, Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_subtype_eq]
  · rw [← hσσ' j hj]
    exact h₃ j hj

omit [IsAlgClosed K] in
/-- A quadruple of the family that is infinitely near to a generic quadruple is generic. -/
theorem Gen.of_near {τ τ' : Fin 4 → M} (h : BP.Gen F τ) (hE : BP.E ≤ E')
    (hτ : ∀ j, τ j ∈ BP.pts E') (hnear : ∀ j, BP.NearM E' (τ' j) (τ j))
    (h' : ((τ' 0, τ' 1), (τ' 2, τ' 3)) ∈ F.I) : BP.Gen F τ' :=
  ⟨h', h.2.trans (rk_le_of_near hE hτ hnear)⟩

section Entries

variable {p q s₁ s₂ x y y' r l l' : M} (h : BP.Gen F ![p, q, s₁, s₂]) (hE : BP.E ≤ E')
  (hp : p ∈ BP.pts E') (hq : q ∈ BP.pts E') (hs₁ : s₁ ∈ BP.pts E') (hs₂ : s₂ ∈ BP.pts E')

include h hE hp hq hs₁ hs₂

/-- For a point `x` near `p` and a parameter `(r, l)` near `(s₁, s₂)` there is a point with the
first coordinate `x` near `(p, q)` on the curve with this parameter. -/
theorem Gen.exists_near_y (hE' : coarse E' ≠ ⊤) (hx : BP.NearM E' x p) (hr : BP.NearM E' r s₁)
    (hl : BP.NearM E' l s₂) : ∃ y, BP.NearM E' y q ∧ ((x, y), (r, l)) ∈ F.I := by
  obtain ⟨y, hy, h₁⟩ := h.exists_near hE hE' (by intro j; fin_cases j <;> assumption) 1
    (τ' := ![x, q, r, l]) (by
      intro j hj
      fin_cases j
      exacts [hx, absurd rfl hj, hr, hl])
  exact ⟨y, hy, h₁ ![x, y, r, l] rfl (by
    intro j hj
    fin_cases j <;> first | rfl | exact absurd rfl hj)⟩

/-- For a point `(x, y)` near `(p, q)` and `l` near `s₂` there is an element `r` near `s₁` such that
the point lies on the curve with the parameter `(r, l)`. -/
theorem Gen.exists_near_fst (hE' : coarse E' ≠ ⊤) (hx : BP.NearM E' x p) (hy : BP.NearM E' y q)
    (hl : BP.NearM E' l s₂) : ∃ r, BP.NearM E' r s₁ ∧ ((x, y), (r, l)) ∈ F.I := by
  obtain ⟨r, hr, h₁⟩ := h.exists_near hE hE' (by intro j; fin_cases j <;> assumption) 2
    (τ' := ![x, y, s₁, l]) (by
      intro j hj
      fin_cases j
      exacts [hx, hy, absurd rfl hj, hl])
  exact ⟨r, hr, h₁ ![x, y, r, l] rfl (by
    intro j hj
    fin_cases j <;> first | rfl | exact absurd rfl hj)⟩

/-- For a point `(x, y)` near `(p, q)` and `r` near `s₁` there is an element `l` near `s₂` such that
the point lies on the curve with the parameter `(r, l)`. -/
theorem Gen.exists_near_snd (hE' : coarse E' ≠ ⊤) (hx : BP.NearM E' x p) (hy : BP.NearM E' y q)
    (hr : BP.NearM E' r s₁) : ∃ l, BP.NearM E' l s₂ ∧ ((x, y), (r, l)) ∈ F.I := by
  obtain ⟨l, hl, h₁⟩ := h.exists_near hE hE' (by intro j; fin_cases j <;> assumption) 3
    (τ' := ![x, y, r, s₂]) (by
      intro j hj
      fin_cases j
      exacts [hx, hy, hr, absurd rfl hj])
  exact ⟨l, hl, h₁ ![x, y, r, l] rfl (by
    intro j hj
    fin_cases j <;> first | rfl | exact absurd rfl hj)⟩

/-- The point near `(p, q)` with a given first coordinate on a curve is unique. -/
theorem Gen.y_eq (hx : BP.NearM E' x p) (hy : BP.NearM E' y q) (hy' : BP.NearM E' y' q)
    (hr : BP.NearM E' r s₁) (hl : BP.NearM E' l s₂) (h₁ : ((x, y), (r, l)) ∈ F.I)
    (h₂ : ((x, y'), (r, l)) ∈ F.I) : y = y' :=
  h.eq_of_near hE (by intro j; fin_cases j <;> assumption) 1 (σ := ![x, y, r, l])
    (σ' := ![x, y', r, l]) (by intro j; fin_cases j <;> assumption) hy'
    (by intro j hj; fin_cases j <;> first | rfl | exact absurd rfl hj) h₁ h₂

/-- The parameter near `(s₁, s₂)` with a given first entry of a curve through a point is unique. -/
theorem Gen.snd_eq (hx : BP.NearM E' x p) (hy : BP.NearM E' y q) (hr : BP.NearM E' r s₁)
    (hl : BP.NearM E' l s₂) (hl' : BP.NearM E' l' s₂) (h₁ : ((x, y), (r, l)) ∈ F.I)
    (h₂ : ((x, y), (r, l')) ∈ F.I) : l = l' :=
  h.eq_of_near hE (by intro j; fin_cases j <;> assumption) 3 (σ := ![x, y, r, l])
    (σ' := ![x, y, r, l']) (by intro j; fin_cases j <;> assumption) hl'
    (by intro j hj; fin_cases j <;> first | rfl | exact absurd rfl hj) h₁ h₂

end Entries

/-! ### One coordinate determines a near element -/

/-- If one coordinate of an element `m` of `M` is transcendental over `E`, then the other
coordinates are algebraic over it. -/
theorem crds_subset_coord {m : M} {i : Fin n} (h : BP.emb m i ∉ fcl K BP.E) :
    BP.crds {m} ⊆ fcl K (BP.E ∪ {BP.emb m i}) := by
  have hK := isPregeometry_fcl K
  have hfin := finite_crds (BP := BP) (finite_singleton m)
  have h₁ := hK.rk_union (A := BP.E) (finite_singleton (BP.emb m i)) hfin
  have h₂ : {BP.emb m i} ∪ BP.crds {m} = BP.crds {m} := by
    rw [crds_singleton]
    exact union_eq_self_of_subset_left (singleton_subset_iff.2 (mem_range_self i))
  have h₃ : (fcl K).rk BP.E (BP.crds {m}) ≤ 1 := by
    rw [crds_singleton, ← dim_eq_one BP]
    exact rk_emb_le le_rfl m
  have h₄ : 1 ≤ (fcl K).rk BP.E {BP.emb m i} :=
    hK.one_le_rk (finite_singleton _) fun h₅ => h (h₅ rfl)
  rw [h₂] at h₁
  exact (hK.rk_eq_zero_iff hfin).1 (by omega)

omit [IsAlgClosed K] in
/-- A coordinate that is transcendental over `E` is transcendental over `E` for the near elements as
well. -/
theorem NearM.coord_notMem (hE : BP.E ≤ E') {m m₀ : M} (hm₀ : m₀ ∈ BP.pts E')
    (hm : BP.NearM E' m m₀) {i : Fin n} (h : BP.emb m₀ i ∉ fcl K BP.E) :
    BP.emb m i ∉ fcl K BP.E := by
  have := BP.isAlgClosed_E
  rw [fcl_eq_self] at h ⊢
  intro h₁
  exact h ((hm i).eq (hE h₁) (hm₀ i) ▸ h₁)

/-- Two elements that are infinitely near to `m₀` are equal if they have the same `i`-th coordinate,
where the `i`-th coordinate of `m₀` is transcendental over `E`. -/
theorem NearM.eq_of_coord (hE : BP.E ≤ E') {m m' m₀ : M} (hm₀ : m₀ ∈ BP.pts E')
    (hm : BP.NearM E' m m₀) (hm' : BP.NearM E' m' m₀) {i : Fin n}
    (h : BP.emb m₀ i ∉ fcl K BP.E) (hi : BP.emb m i = BP.emb m' i) : m = m' := by
  have hK := isPregeometry_fcl K
  have h₁ := crds_subset_coord (hm.coord_notMem hE hm₀ h)
  have h₂ := crds_subset_coord (hm'.coord_notMem hE hm₀ h)
  rw [← hi] at h₂
  rw [crds_singleton] at h₁ h₂
  refine BP.injective (funext fun l => ?_)
  refine P0021.eq_of_near hE (α := Unit) (a := fun _ => BP.emb m₀ i) (a' := fun _ => BP.emb m i)
    (fun _ => hm₀ i) (fun _ => hm i) ?_ (hm₀ l) (hm l) (hm' l) ?_ ?_
  · rw [range_const, range_const]
    refine (ClosureOperator.rk_le_ncard (finite_singleton _)).trans ?_
    rw [ncard_singleton]
    exact hK.one_le_rk (finite_singleton _) fun h₅ => h (h₅ rfl)
  · rw [range_const]
    exact h₁ (mem_range_self l)
  · rw [range_const]
    exact h₂ (mem_range_self l)

end BigPair

end P0021
