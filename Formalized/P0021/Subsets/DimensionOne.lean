module

public import Formalized.P0021.Subsets.CountLemma
import Formalized.Common.CompleteIntersection
import Formalized.Common.Trichotomy.ExcellentRelations
import Formalized.P0021.Subsets.Openness
import Mathlib.RingTheory.RegularLocalRing.Polynomial

/-!
# The dimension of the strongly minimal structure is one

Let `M` be a strongly minimal structure on a set of points of `K ^ n` as in `P0021.BigPair`, with an
excellent family of plane curves. The theorem `P0021.BigPair.dim_le_one` says that the coordinates
of an element of `M` have transcendence degree at most one over the field of definition.

Let `d` be the dimension of `M`, let `P` be a generic point and `b` the parameter of a generic curve
through `P`. We consider the variety `V` of all triples `(Q, t, t')` near `(P, b, b)` such that `P`
and `Q` lie on the curves with the parameters `t` and `t'`. It is given by `6 * n - 2 * d` equations
in `6 * n` unknowns (`P0021.BigPair.exists_equations_of_meet`), and it has dimension `2 * d`, so it
is a complete intersection. The components on which `Q = P` and the other components form two closed
sets. By Hartshorne's connectedness theorem they meet in a set of dimension at least `2 * d - 1`
(`Ideal.exists_height_le_of_minimalPrimes`). A generic point `(P, t, t')` of this intersection is a
limit of curves that meet in a second point near `P`. So `t'` is algebraic in `M` over `P` and `t`
by the counting lemma (`P0021.BigPair.mem_acl_of_meet`), and `2 * d - 1 ≤ d`.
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

omit [ValuedField K] [IsAlgClosed K] in
/-- Relations over a larger subfield contain the relations over a smaller one. -/
theorem ideal_le_of_le {E₁ E₂ : Subfield K} (h : E₁ ≤ E₂) {σ : Type*} {a a' : σ → K}
    (h' : ideal E₂ a ≤ ideal E₂ a') : ideal E₁ a ≤ ideal E₁ a' := fun H hH => by
  have h₁ : MvPolynomial.map (Subfield.inclusion h) H ∈ ideal E₂ a := by
    rw [mem_ideal, aeval_map_inclusion]
    exact hH
  have h₂ := h' h₁
  rwa [mem_ideal, aeval_map_inclusion] at h₂

/-! ### The equations for two curves through a point that meet in a second point -/

/-- Let `(P, b)` be a generic point of the family of curves. There are `6 n - 2 d` equations over
`E₀`, where `E₀` is a field that contains the coordinates of `P`, for the six elements of `M` that
form a point `Q` and two parameters `t` and `t'` near `(P, b, b)` such that `P` and `Q` lie on the
curves with the parameters `t` and `t'`. -/
theorem exists_equations_of_meet (hE₀ : BP.E ≤ E₀) (hE : E₀ ≤ E') (hE' : #E' < κ) {x y b₁ b₂ : M}
    (hx : x ∈ BP.pts E₀) (hy : y ∈ BP.pts E₀) (hb₁ : b₁ ∈ BP.pts E') (hb₂ : b₂ ∈ BP.pts E')
    (hI : ((x, y), (b₁, b₂)) ∈ F.I) (hr₁ : BP.dim * 2 ≤ (fcl K).rk BP.E (BP.crds {x, y}))
    (hr₂ : BP.dim ≤ (fcl K).rk E₀ (BP.crds {b₁, b₂}))
    (hr₃ : BP.dim * 3 ≤ (fcl K).rk BP.E (BP.crds {x, y, b₁, b₂})) :
    ∃ f : Fin (6 * n - BP.dim * 2) → MvPolynomial (Fin 6 × Fin n) E₀,
      (∀ t : Fin 6 → M, ideal BP.E (BP.tup ![x, y]) ≤ ideal BP.E (BP.tup (t ∘ ![0, 1])) →
        ideal E₀ (BP.tup ![b₁, b₂]) ≤ ideal E₀ (BP.tup (t ∘ ![2, 3])) →
        ideal E₀ (BP.tup ![b₁, b₂]) ≤ ideal E₀ (BP.tup (t ∘ ![4, 5])) →
        ideal BP.E (BP.tup (Sum.elim ![x, y] ![b₁, b₂])) ≤
          ideal BP.E (BP.tup (Sum.elim (t ∘ ![0, 1]) (t ∘ ![2, 3]))) →
        ideal BP.E (BP.tup (Sum.elim ![x, y] ![b₁, b₂])) ≤
          ideal BP.E (BP.tup (Sum.elim (t ∘ ![0, 1]) (t ∘ ![4, 5]))) →
        ∀ i, MvPolynomial.aeval (BP.tup t) (f i) = 0) ∧
      ∀ z : Fin 6 × Fin n → K, (∀ p, Near E' (z p) (BP.tup ![x, y, b₁, b₂, b₁, b₂] p)) →
        (∀ i, MvPolynomial.aeval z (f i) = 0) → ∃ t : Fin 6 → M, BP.tup t = z ∧
          ((x, y), (t 2, t 3)) ∈ F.I ∧ ((x, y), (t 4, t 5)) ∈ F.I ∧
          ((t 0, t 1), (t 2, t 3)) ∈ F.I ∧ ((t 0, t 1), (t 4, t 5)) ∈ F.I := by
  have hE₁ := hE₀.trans hE
  have hK := isPregeometry_fcl K
  have hself := (fcl K).le_closure (E₀ : Set K)
  have hcard : Nat.card (Fin 2 × Fin n) = 2 * n := by simp
  have hrange (a b : M) : range ![a, b] = {a, b} := by
    rw [Matrix.range_cons_cons_empty]
  have hle : BP.dim ≤ n := by
    have h := hr₁.trans (ClosureOperator.rk_le_ncard (finite_crds (toFinite _)))
    rw [← hrange, ← range_tup, ← image_univ] at h
    have := h.trans (ncard_image_le finite_univ)
    rw [ncard_univ, hcard] at this
    omega
  have hxy (i) : (![x, y] : Fin 2 → M) i ∈ BP.pts E₀ := by
    fin_cases i
    exacts [hx, hy]
  have hxy' (i) : (![x, y] : Fin 2 → M) i ∈ BP.pts E' := fun l => hE (hxy i l)
  have hb (i) : (![b₁, b₂] : Fin 2 → M) i ∈ BP.pts E' := by
    fin_cases i
    exacts [hb₁, hb₂]
  -- the equations for a point near `(x, y)`, for a parameter near `b`, and for the curves
  obtain ⟨G, hG, hG'⟩ := exists_equations_of_point hE₁ (a := BP.tup ![x, y]) (tup_mem hxy')
    (c := 2 * n - BP.dim * 2) (by rw [range_tup, hrange, hcard]; omega)
  obtain ⟨B, hB, hB'⟩ := exists_equations_of_point hE (a := BP.tup ![b₁, b₂]) (tup_mem hb)
    (c := 2 * n - BP.dim) (by rw [range_tup, hrange, hcard]; omega)
  obtain ⟨Φ, hΦ, hΦ'⟩ := exists_equations hE₁ hE' (t₁ := ![x, y]) (t₂ := ![b₁, b₂]) hxy' hb
    (c := BP.dim) (by
      rw [Sum.elim_range, hrange, hrange, insert_union, singleton_union]
      simp only [Nat.card_fin]
      omega)
  -- the coordinates of two or four of the six elements
  let k (a : Fin 2 → Fin 6) (p : Fin 2 × Fin n) : Fin 6 × Fin n := (a p.1, p.2)
  let k' (a b : Fin 2 → Fin 6) (p : (Fin 2 ⊕ Fin 2) × Fin n) : Fin 6 × Fin n :=
    (Sum.elim a b p.1, p.2)
  have hk (a) (t : Fin 6 → M) : BP.tup t ∘ k a = BP.tup (t ∘ a) := rfl
  have hk' (a b) (t : Fin 6 → M) : BP.tup t ∘ k' a b = BP.tup (Sum.elim (t ∘ a) (t ∘ b)) := by
    funext p
    obtain ⟨i | i, l⟩ := p <;> rfl
  let e : Fin (6 * n - BP.dim * 2) ≃ Fin (2 * n - BP.dim * 2) ⊕
      ((Fin (2 * n - BP.dim) ⊕ Fin (2 * n - BP.dim)) ⊕ (Fin BP.dim ⊕ Fin BP.dim)) :=
    Fintype.equivOfCardEq (by
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega)
  let f (i : Fin (6 * n - BP.dim * 2)) : MvPolynomial (Fin 6 × Fin n) E₀ :=
    Sum.elim (fun j => MvPolynomial.rename (k ![0, 1])
        (MvPolynomial.map (Subfield.inclusion hE₀) (G j)))
      (Sum.elim (Sum.elim (fun j => MvPolynomial.rename (k ![2, 3]) (B j))
          fun j => MvPolynomial.rename (k ![4, 5]) (B j))
        (Sum.elim (fun j => MvPolynomial.rename (k' ![0, 1] ![2, 3])
            (MvPolynomial.map (Subfield.inclusion hE₀) (Φ j)))
          fun j => MvPolynomial.rename (k' ![0, 1] ![4, 5])
            (MvPolynomial.map (Subfield.inclusion hE₀) (Φ j)))) (e i)
  have hf (z : Fin 6 × Fin n → K) : (∀ i, MvPolynomial.aeval z (f i) = 0) ↔
      (∀ j, MvPolynomial.aeval (z ∘ k ![0, 1]) (G j) = 0) ∧
      ((∀ j, MvPolynomial.aeval (z ∘ k ![2, 3]) (B j) = 0) ∧
        ∀ j, MvPolynomial.aeval (z ∘ k ![4, 5]) (B j) = 0) ∧
      (∀ j, MvPolynomial.aeval (z ∘ k' ![0, 1] ![2, 3]) (Φ j) = 0) ∧
        ∀ j, MvPolynomial.aeval (z ∘ k' ![0, 1] ![4, 5]) (Φ j) = 0 := by
    rw [← e.symm.forall_congr_right]
    simp only [f, Equiv.apply_symm_apply, Sum.forall, Sum.elim_inl, Sum.elim_inr,
      MvPolynomial.aeval_rename, aeval_map_inclusion]
  refine ⟨f, fun t h₁ h₂ h₃ h₄ h₅ => (hf _).2 ⟨fun j => h₁ (hG j), ⟨fun j => h₂ (hB j),
    fun j => h₃ (hB j)⟩, fun j => ?_, fun j => ?_⟩, fun z hz h => ?_⟩
  · rw [hk']
    exact h₄ (hΦ j)
  · rw [hk']
    exact h₅ (hΦ j)
  -- a solution near `(x, y, b, b)` is given by elements of `M`
  obtain ⟨h₁, ⟨h₂, h₃⟩, h₄, h₅⟩ := (hf z).1 h
  have hz₁ (p) : Near E' ((z ∘ k ![0, 1]) p) (BP.tup ![x, y] p) := by
    obtain ⟨i, l⟩ := p
    fin_cases i
    exacts [hz (0, l), hz (1, l)]
  have hz₂ (p) : Near E' ((z ∘ k ![2, 3]) p) (BP.tup ![b₁, b₂] p) := by
    obtain ⟨i, l⟩ := p
    fin_cases i
    exacts [hz (2, l), hz (3, l)]
  have hz₃ (p) : Near E' ((z ∘ k ![4, 5]) p) (BP.tup ![b₁, b₂] p) := by
    obtain ⟨i, l⟩ := p
    fin_cases i
    exacts [hz (4, l), hz (5, l)]
  have hS : L'.IsDefinableSetOver {x, y} {t : Fin 2 → M | ((x, y), (t 0, t 1)) ∈ F.I} := by
    have hx' : x ∈ L'.dcl M {x, y} := (L'.dcl M).le_closure _ (by simp)
    have hy' : y ∈ L'.dcl M {x, y} := (L'.dcl M).le_closure _ (by simp)
    exact F.definableOver_mem (by fun_prop (disch := assumption))
  have hA : {x, y} ⊆ BP.pts E₀ := by
    rintro z (rfl | rfl) <;> assumption
  obtain ⟨s₁, hs₁, -⟩ := exists_tup_eq_of_near le_rfl hE₁ hxy' hz₁ (hG' _ hz₁ h₁)
  obtain ⟨s₂, hs₂, hs₂'⟩ := exists_tup_eq_of_near hE₀ hE hb hz₂ (hB' _ hz₂ h₂)
  obtain ⟨s₃, hs₃, hs₃'⟩ := exists_tup_eq_of_near hE₀ hE hb hz₃ (hB' _ hz₃ h₃)
  have hF : L'.IsDefinableSetOver (∅ : Set M) {t : Fin 2 ⊕ Fin 2 → M |
      ((t (.inl 0), t (.inl 1)), (t (.inr 0), t (.inr 1))) ∈ F.I} :=
    F.definableOver_mem (by fun_prop)
  -- the point `s₁` lies on the curve with the parameter `s`, for `s = s₂` and `s = s₃`
  have hcurve (s : Fin 2 → M) (a : Fin 2 → Fin 6) (hs : BP.tup s = z ∘ k a)
      (ha : ∀ p, Near E' ((z ∘ k a) p) (BP.tup ![b₁, b₂] p))
      (haB : ∀ j, MvPolynomial.aeval (z ∘ k a) (B j) = 0)
      (haΦ : ∀ j, MvPolynomial.aeval (z ∘ k' ![0, 1] a) (Φ j) = 0) :
      ((s₁ 0, s₁ 1), (s 0, s 1)) ∈ F.I := by
    have h₆ : z ∘ k' ![0, 1] a = BP.tup (Sum.elim s₁ s) := by
      funext p
      obtain ⟨i | i, l⟩ := p
      exacts [(congrFun hs₁ (i, l)).symm, (congrFun hs (i, l)).symm]
    have h₇ := hΦ' s₁ s (by rwa [hs₁]) (by rwa [hs]) (hs₁ ▸ hG' _ hz₁ h₁)
      (hs ▸ ideal_le_of_le hE₀ (hB' _ ha haB)) (h₆ ▸ haΦ)
    refine (mem_iff_of_tup_near le_rfl hE₁ (t := Sum.elim ![x, y] ![b₁, b₂]) ?_ ?_ h₇
      (empty_subset _) hF).2 hI
    · rintro (i | i)
      exacts [hxy' i, hb i]
    · rintro (i | i) l
      · have h₈ := hz₁ (i, l)
        rwa [← hs₁] at h₈
      · have h₈ := ha (i, l)
        rwa [← hs] at h₈
  refine ⟨![s₁ 0, s₁ 1, s₂ 0, s₂ 1, s₃ 0, s₃ 1], ?_, (hs₂' _ _ hA hS).2 hI, (hs₃' _ _ hA hS).2 hI,
    hcurve s₂ _ hs₂ hz₂ h₂ h₄, hcurve s₃ _ hs₃ hz₃ h₃ h₅⟩
  funext p
  obtain ⟨i, l⟩ := p
  fin_cases i
  exacts [congrFun hs₁ (0, l), congrFun hs₁ (1, l), congrFun hs₂ (0, l), congrFun hs₂ (1, l),
    congrFun hs₃ (0, l), congrFun hs₃ (1, l)]

omit [ValuedField K] [IsAlgClosed K] in
/-- Let `a` be a point with coordinates in `E₂`. If `b'` satisfies all polynomial relations over
`E₂` that hold for `b`, then `(a, b')` satisfies all relations over a subfield of `E₂` that hold
for `(a, b)`. -/
theorem ideal_sumElim_le {E₁ E₂ : Subfield K} (hE : E₁ ≤ E₂) {α β : Type*} {a : α → K}
    (ha : ∀ i, a i ∈ E₂) {b b' : β → K} (h : ideal E₂ b ≤ ideal E₂ b') :
    ideal E₁ (Sum.elim a b) ≤ ideal E₁ (Sum.elim a b') := by
  -- substitute the coordinates of `a`
  let ι : MvPolynomial (α ⊕ β) E₁ →+* MvPolynomial β E₂ :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Subfield.inclusion hE))
      (Sum.elim (fun i => MvPolynomial.C ⟨a i, ha i⟩) MvPolynomial.X)
  have hι (z : β → K) (H) :
      MvPolynomial.aeval z (ι H) = MvPolynomial.aeval (Sum.elim a z) H := by
    have h₁ : (MvPolynomial.aeval (R := E₂) z).toRingHom.comp ι =
        (MvPolynomial.aeval (R := E₁) (Sum.elim a z)).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun x => by simp [ι]; rfl) ?_
      rintro (i | i)
      · simp [ι]; rfl
      · simp [ι]
    exact DFunLike.congr_fun h₁ H
  intro H hH
  rw [mem_ideal, ← hι]
  exact h ((hι b H).trans hH)

omit [ValuedField K] [IsAlgClosed K] in
/-- The theorem `ideal_sumElim_le` with the fixed point in the second place. -/
theorem ideal_sumElim_le' {E₁ E₂ : Subfield K} (hE : E₁ ≤ E₂) {α β : Type*} {a : α → K}
    (ha : ∀ i, a i ∈ E₂) {b b' : β → K} (h : ideal E₂ b ≤ ideal E₂ b') :
    ideal E₁ (Sum.elim b a) ≤ ideal E₁ (Sum.elim b' a) := by
  have h₁ := ideal_comp_le (ideal_sumElim_le hE ha h) Sum.swap
  have h₂ (c : β → K) : Sum.elim a c ∘ Sum.swap = Sum.elim c a := by
    funext i
    rcases i with i | i <;> rfl
  rwa [h₂, h₂] at h₁

omit [IsAlgClosed K] in
/-- The coordinates of a pair of tuples of elements of `M`, as a pair of points. -/
theorem tup_sumElim {α β : Type*} (t₁ : α → M) (t₂ : β → M) :
    BP.tup (Sum.elim t₁ t₂) = Sum.elim (BP.tup t₁) (BP.tup t₂) ∘
      fun p => Sum.elim (fun i => .inl (i, p.2)) (fun i => .inr (i, p.2)) p.1 := by
  funext p
  obtain ⟨i | i, l⟩ := p <;> rfl

omit [Field K] [ValuedField K] [IsAlgClosed K] in
/-- If the points `(x, y)` and `(t 0, t 1)` lie on the curves with the parameters `(t 2, t 3)` and
`(t 4, t 5)`, then the rank of `t` over `x` and `y` is at most two. -/
theorem rk_meet_le (hM : L'.IsStronglyMinimal M) {A : Set M} {x y : M} (hx : x ∈ A) (hy : y ∈ A)
    {t : Fin 6 → M} (h₁ : ((x, y), (t 2, t 3)) ∈ F.I) (h₂ : ((x, y), (t 4, t 5)) ∈ F.I)
    (h₃ : ((t 0, t 1), (t 2, t 3)) ∈ F.I) (h₄ : ((t 0, t 1), (t 4, t 5)) ∈ F.I) :
    (L'.acl M).rk A (range t) ≤ 2 := by
  have hc := hM.isPregeometry_acl
  have hle := fun S : Set M => (L'.acl M).le_closure S
  by_cases h : {t 0, t 1} ⊆ L'.acl M {x, y}
  · refine (hc.rk_mono (T := {t 2, t 4}) (toFinite _) ?_).trans ((L'.acl M).rk_pair_le_two _ _ _)
    have h₅ : ({x, y} : Set M) ⊆ A ∪ {t 2, t 4} := by
      rintro z (rfl | rfl)
      exacts [.inl hx, .inl hy]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact (L'.acl M).monotone h₅ (h (.inl rfl))
    · exact (L'.acl M).monotone h₅ (h (.inr rfl))
    · exact hle _ (by simp)
    · refine (L'.acl M).monotone ?_ (F.snd_mem_acl h₁)
      rintro z (rfl | rfl | rfl)
      exacts [.inl hx, .inl hy, by simp]
    · exact hle _ (by simp)
    · refine (L'.acl M).monotone ?_ (F.snd_mem_acl h₂)
      rintro z (rfl | rfl | rfl)
      exacts [.inl hx, .inl hy, by simp]
  · refine (hc.rk_mono (T := {t 0, t 1}) (toFinite _) ?_).trans ((L'.acl M).rk_pair_le_two _ _ _)
    have h₅ : ({x, y} ∪ {t 0, t 1} : Set M) ⊆ A ∪ {t 0, t 1} := by
      refine union_subset_union_left _ ?_
      rintro z (rfl | rfl) <;> assumption
    have h₆ := (F.params_subset_acl hM h₁ h₃ h).trans ((L'.acl M).monotone h₅)
    have h₇ := (F.params_subset_acl hM h₂ h₄ h).trans ((L'.acl M).monotone h₅)
    rintro _ ⟨i, rfl⟩
    fin_cases i
    exacts [hle _ (by simp), hle _ (by simp), h₆ (.inl rfl), h₆ (.inr rfl), h₇ (.inl rfl),
      h₇ (.inr rfl)]

/-! ### Near tuples and their ranks -/

omit [IsAlgClosed K] in
/-- If the tuple `t'` is infinitely near to `t`, then its rank over a smaller field is not smaller
than the rank of `t`. -/
theorem rk_le_of_near (hE : E₀ ≤ E') {α : Type} [Finite α] {t t' : α → M}
    (ht : ∀ i, t i ∈ BP.pts E') (h : ∀ i, BP.NearM E' (t' i) (t i)) :
    (fcl K).rk E₀ (BP.crds (range t)) ≤ (fcl K).rk E₀ (BP.crds (range t')) := by
  have h₁ := height_ideal_add_rk E₀ (BP.tup t)
  have h₂ := height_ideal_add_rk E₀ (BP.tup t')
  have h₃ : (ideal E₀ (BP.tup t')).height ≤ (ideal E₀ (BP.tup t)).height :=
    Ideal.height_mono (ideal_le_of_near hE (tup_mem ht) fun p => h p.1 p.2)
  rw [range_tup] at h₁ h₂
  lift (ideal E₀ (BP.tup t)).height to ℕ using
    Ideal.height_ne_top (Ideal.IsPrime.ne_top inferInstance) with a
  lift (ideal E₀ (BP.tup t')).height to ℕ using
    Ideal.height_ne_top (Ideal.IsPrime.ne_top inferInstance) with b
  norm_cast at h₁ h₂ h₃
  omega

/-- For every tuple `t` there is an infinitely near tuple that satisfies the same polynomial
relations over the algebraically closed field `E₀` and whose rank over the larger field `E'` is the
rank of `t` over `E₀`. -/
theorem exists_near_indep [IsAlgClosed E₀] (hE₀ : BP.E ≤ E₀) (hE : E₀ ≤ E') (hE' : #E' < κ)
    {α : Type} [Finite α] {t : α → M} (ht : ∀ i, t i ∈ BP.pts E') :
    ∃ t' : α → M, (∀ i, BP.NearM E' (t' i) (t i)) ∧
      ideal E₀ (BP.tup t') = ideal E₀ (BP.tup t) ∧
      (fcl K).rk E' (BP.crds (range t')) = (fcl K).rk E₀ (BP.crds (range t)) := by
  obtain ⟨z, hz, hid, hr⟩ := exists_near_generic BP.isMonster.isSaturated BP.aleph0_lt.le hE hE'
    (tup_mem ht) (c := ideal E₀ (BP.tup t)) le_rfl
  obtain ⟨t', rfl, -⟩ := exists_tup_eq_of_near hE₀ hE ht hz hid.ge
  refine ⟨t', fun i l => hz (i, l), hid, ?_⟩
  have h₁ := height_ideal_add_rk E₀ (BP.tup t)
  rw [range_tup] at h₁ hr
  rw [← hr] at h₁
  lift (ideal E₀ (BP.tup t)).height to ℕ using
    Ideal.height_ne_top (Ideal.IsPrime.ne_top inferInstance) with a
  norm_cast at h₁
  omega

variable (BP) in
/-- The dimension of `M` is at most the number of the coordinates. -/
theorem dim_le : BP.dim ≤ n := by
  obtain ⟨x, hx⟩ := exists_rk_emb_eq (BP := BP) le_rfl BP.mk_E_lt
  rw [← hx, ← image_univ]
  refine (ClosureOperator.rk_le_ncard (toFinite _)).trans ((ncard_image_le finite_univ).trans ?_)
  rw [ncard_univ, Nat.card_fin]

/-! ### Two curves through a point that meet again near this point -/

/-- Let the curves with the parameters `(t₁, t₂)` and `(t₁', t₂')` contain the generic point
`(x, y)`. Suppose that for every small field `E''` there are infinitely near curves through `(x, y)`
that meet in a second point near `(x, y)`, such that the configuration has rank at least two times
the dimension over `E''`. Then `t₁'` is algebraic over `x`, `y` and `t₁`. -/
theorem mem_acl_of_meet (F : ExcellentFamily L' M) {x y t₁ t₂ t₁' t₂' : M}
    (h₁ : ((x, y), (t₁, t₂)) ∈ F.I) (h₁' : ((x, y), (t₁', t₂')) ∈ F.I)
    (hr : BP.dim * 2 ≤ (fcl K).rk BP.E (BP.crds {x, t₁}))
    (hr' : BP.dim * 2 ≤ (fcl K).rk BP.E (BP.crds {x, t₁'})) (h₂ : t₁ ∉ L'.acl M {x, y})
    (h₃ : ∀ E'' : Subfield K, BP.E ≤ E'' → #E'' < κ → IsAlgClosed E'' →
      (∀ i, (![x, y, t₁, t₂, t₁', t₂'] : Fin 6 → M) i ∈ BP.pts E'') → ∃ u : Fin 6 → M,
        ((x, y), (u 2, u 3)) ∈ F.I ∧ ((x, y), (u 4, u 5)) ∈ F.I ∧
        ((u 0, u 1), (u 2, u 3)) ∈ F.I ∧ ((u 0, u 1), (u 4, u 5)) ∈ F.I ∧ (u 0, u 1) ≠ (x, y) ∧
        (∀ i, BP.NearM E'' (u i) ((![x, y, t₁, t₂, t₁', t₂'] : Fin 6 → M) i)) ∧
        BP.dim * 2 ≤ (fcl K).rk E'' (BP.crds (range u))) :
    t₁' ∈ L'.acl M (insert t₁ {x, y}) := by
  have hM := BP.sm
  have hK := isPregeometry_fcl K
  have hκ := BP.aleph0_lt
  have hA : #({x, y} : Set M) < κ := (toFinite _).mk_lt_aleph0.trans hκ
  have hJ : L'.IsDefinableSetOver ({x, y} : Set M) {z : M × (M × M) | z.2.1 = z.2.2} := by
    change L'.DefinableOver _ fun z : M × (M × M) => z.2.1 = z.2.2
    fun_prop (disch := assumption)
  have hxA : x ∈ ({x, y} : Set M) := .inl rfl
  have hyA : y ∈ ({x, y} : Set M) := .inr rfl
  refine mem_acl_of_count F (p := x) hA hxA (X := F.calculation (x, y)
    {z : M × (M × M) | z.2.1 = z.2.2}) ?_ ?_ ?_ hr hr' h₂
  · exact ExcellentFamily.isDefinableSetOver_calculation hM hxA hyA hJ
  · refine fun y₀ y₁ y₂ => ExcellentFamily.mem_acl_of_mem_calculation hxA hyA ?_
    intro a b c h
    obtain rfl : b = c := h
    exact ⟨(L'.acl M).le_closure _ (by simp), (L'.acl M).le_closure _ (by simp)⟩
  · intro E'' hE hE' hac hA' ht₁ ht₁'
    have hx : x ∈ BP.pts E'' := hA' (.inl rfl)
    have hy : y ∈ BP.pts E'' := hA' (.inr rfl)
    have hsnd {t s : M} (h : ((x, y), (t, s)) ∈ F.I) (ht : t ∈ BP.pts E'') : s ∈ BP.pts E'' := by
      refine mem_pts_of_mem_acl hE (A := {x, y, t}) ?_ (F.snd_mem_acl h)
      rintro z (rfl | rfl | rfl) <;> assumption
    have ht₂ := hsnd h₁ ht₁
    have ht₂' := hsnd h₁' ht₁'
    obtain ⟨u, hu₁, hu₂, hu₃, hu₄, hne, hnear, hrk⟩ := h₃ E'' hE hE' hac (by
      intro i
      fin_cases i <;> assumption)
    -- only finitely many curves contain `(x, y)` and the second point
    have hfin : {r | ((x, y), r) ∈ F.I ∧ ((u 0, u 1), r) ∈ F.I}.Finite := by
      by_contra hinf
      have h₄ := F.subset_acl_of_infinite hM hinf
      have h₅ (z) (hz : z ∈ ({u 0, u 1} : Set M)) : z ∈ BP.pts E'' :=
        mem_pts_of_mem_acl hE hA' (h₄ hz)
      exact hne (Prod.ext ((hnear 0).eq (h₅ _ (.inl rfl)) hx) ((hnear 1).eq (h₅ _ (.inr rfl)) hy))
    refine ⟨u 0, u 2, u 4, ⟨u 3, u 5, u 1, u 1, hu₁, hu₂, hu₃, hu₄, rfl, hfin, hfin⟩, hnear 0,
      hnear 2, hnear 4, hrk.trans (hK.rk_mono (finite_crds (toFinite _)) ?_)⟩
    -- the whole configuration is algebraic over two of its elements
    have hle := fun S : Set M => (L'.acl M).le_closure S
    have h₆ : u 3 ∈ L'.acl M ({x, y} ∪ {u 0, u 2}) := by
      refine (L'.acl M).monotone ?_ (F.snd_mem_acl hu₁)
      rintro z (rfl | rfl | rfl) <;> simp
    have h₇ : u 1 ∈ L'.acl M ({x, y} ∪ {u 0, u 2}) := by
      refine mem_closure_trans ?_ (F.y_mem_acl hu₃)
      rintro z (rfl | rfl | rfl)
      exacts [hle _ (by simp), hle _ (by simp), h₆]
    have h₈ : {u 4, u 5} ⊆ L'.acl M ({x, y} ∪ {u 0, u 2}) := fun w hw => by
      refine mem_closure_trans ?_ (F.params_subset_acl_of_finite hu₂ hu₄ hfin hw)
      rintro z (hz | rfl | rfl)
      exacts [hle _ (.inl hz), hle _ (by simp), h₇]
    refine crds_subset_of_subset_acl (A := {x, y} ∪ {u 0, u 2}) ?_ ?_ ?_
    · exact Subset.trans hE (subset_union_left.trans ((fcl K).le_closure _))
    · rw [crds_union]
      exact Subset.trans (union_subset_union_left _ (crds_subset_iff.2 hA'))
        ((fcl K).le_closure _)
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      exacts [hle _ (by simp), h₇, hle _ (by simp), h₆, h₈ (.inl rfl), h₈ (.inr rfl)]

/-! ### The dimension is one -/

variable (BP) in
/-- **The dimension of `M` is one.** Let `M` be a strongly minimal structure with an excellent
family of plane curves whose universe is a subset of a power of the valued field `K`, with relations
that are definable in `K`. Then the coordinates of an element of `M` have rank at most one. -/
theorem dim_le_one : BP.dim ≤ 1 := by
  have hM := BP.sm
  have hK := isPregeometry_fcl K
  have hκ := BP.aleph0_lt
  obtain ⟨F⟩ := BP.excellent
  -- a small algebraically closed field `C D` that contains `E` and a given small set `D`
  let C (D : Set K) : Subfield K := fclSubfield K (BP.E ∪ D)
  have hC₁ (D : Set K) : BP.E ≤ C D := subset_union_left.trans ((fcl K).le_closure (BP.E ∪ D))
  have hC₂ (D : Set K) : D ⊆ (C D : Set K) :=
    subset_union_right.trans ((fcl K).le_closure (BP.E ∪ D))
  have hC₃ (D : Set K) (hD : #D < κ) : #(C D) < κ :=
    mk_fclSubfield_lt hκ ((mk_union_le _ _).trans_lt (add_lt_of_lt hκ.le BP.mk_E_lt hD))
  have hself (D : Subfield K) : (D : Set K) ⊆ fcl K D := (fcl K).le_closure _
  have hfin (T : Set M) (hT : T.Finite) : #(BP.crds T) < κ :=
    (finite_crds hT).mk_lt_aleph0.trans hκ
  -- a generic point `(x, y)` and a generic curve through it, with the parameter `(b₁, b₂)`
  obtain ⟨x, hx⟩ := exists_rk_emb_eq (BP := BP) le_rfl BP.mk_E_lt
  obtain ⟨y, hy⟩ := exists_rk_emb_eq (hC₁ (BP.crds {x})) (hC₃ _ (hfin _ (toFinite _)))
  obtain ⟨b₁, hb₁⟩ := exists_rk_emb_eq (hC₁ (BP.crds {x, y})) (hC₃ _ (hfin _ (toFinite _)))
  have hxy : BP.dim * 2 ≤ (fcl K).rk BP.E (BP.crds {x, y}) := by
    rw [crds_insert, crds_singleton, hK.rk_union (finite_range _) (finite_range _)]
    have h := hK.rk_anti (finite_range (BP.emb y)) (A := BP.E ∪ range (BP.emb x))
      (B := C (BP.crds {x})) (union_subset (Subset.trans (hC₁ _) (hself _))
        (Subset.trans ((crds_singleton (BP := BP) (m := x)).ge.trans (hC₂ _)) (hself _)))
    omega
  have hxyb : BP.dim * 3 ≤ (fcl K).rk BP.E (BP.crds {x, y, b₁}) :=
    rk_triple (D := (C (BP.crds {x, y}) : Set K)) (Subset.trans (hC₁ _) (hself _))
      ((hC₂ _).trans (hself _)) hxy hb₁.ge
  obtain ⟨b₂, hI⟩ : ∃ b₂, ((x, y), (b₁, b₂)) ∈ F.I := by
    refine F.exists_mem hM (le_antisymm ?_ ?_)
    · refine (ClosureOperator.rk_le_ncard (toFinite _)).trans ?_
      exact (ncard_insert_le _ _).trans (Nat.succ_le_succ ((ncard_insert_le _ _).trans (by simp)))
    · exact Nat.le_of_mul_le_mul_left (hxyb.trans (rk_crds_le le_rfl (empty_subset _) (toFinite _)))
        (dim_pos (BP := BP))
  -- the field of the coordinates of the point, and the field of all coordinates
  set E₀ : Subfield K := C (BP.crds {x, y}) with hE₀def
  set E' : Subfield K := C (BP.crds {x, y, b₁, b₂}) with hE'def
  have hE₀ : BP.E ≤ E₀ := hC₁ _
  have hE : E₀ ≤ E' := (fcl K).monotone (union_subset_union_right _ (crds_mono (by
    rintro z (rfl | rfl) <;> simp)))
  have hE' : #E' < κ := hC₃ _ (hfin _ (toFinite _))
  have hE₀pts : {x, y} ⊆ BP.pts E₀ := crds_subset_iff.1 (hC₂ _)
  have hE'pts : {x, y, b₁, b₂} ⊆ BP.pts E' := crds_subset_iff.1 (hC₂ _)
  have hxE₀ : x ∈ BP.pts E₀ := hE₀pts (.inl rfl)
  have hyE₀ : y ∈ BP.pts E₀ := hE₀pts (.inr rfl)
  have hxE' : x ∈ BP.pts E' := hE'pts (by simp)
  have hyE' : y ∈ BP.pts E' := hE'pts (by simp)
  have hb₁E' : b₁ ∈ BP.pts E' := hE'pts (by simp)
  have hb₂E' : b₂ ∈ BP.pts E' := hE'pts (by simp)
  have hbE' (i) : (![b₁, b₂] : Fin 2 → M) i ∈ BP.pts E' := by
    fin_cases i <;> assumption
  have hrange (a b : M) : range ![a, b] = {a, b} := by
    rw [Matrix.range_cons_cons_empty]
  have hrb : BP.dim ≤ (fcl K).rk E₀ (BP.crds {b₁, b₂}) := by
    refine hb₁.ge.trans (hK.rk_mono (finite_crds (toFinite _)) (Subset.trans ?_
      (subset_union_right.trans ((fcl K).le_closure _))))
    rw [← crds_singleton]
    exact crds_mono (by simp)
  have hxyb' : BP.dim * 3 ≤ (fcl K).rk BP.E (BP.crds {x, y, b₁, b₂}) := by
    refine hxyb.trans (hK.rk_mono (finite_crds (toFinite _)) (Subset.trans ?_
      (subset_union_right.trans ((fcl K).le_closure _))))
    exact crds_mono (by rintro z (rfl | rfl | rfl) <;> simp)
  obtain ⟨f, hf, hf'⟩ := exists_equations_of_meet hE₀ hE hE' hxE₀ hyE₀ hb₁E' hb₂E' hI hxy hrb hxyb'
  let w : Fin 6 → M := ![x, y, b₁, b₂, b₁, b₂]
  have hw (i) : w i ∈ BP.pts E' := by
    fin_cases i <;> assumption
  have hcard : Nat.card (Fin 6 × Fin n) = 6 * n := by simp
  -- the minimal primes at the point `(x, y, b, b)`, in two classes
  let m : Ideal (MvPolynomial (Fin 6 × Fin n) E₀) := ideal E₀ (BP.tup w)
  let pr (q : Ideal (MvPolynomial (Fin 6 × Fin n) E₀)) : Prop := ∀ l,
    MvPolynomial.X (0, l) - MvPolynomial.C ⟨BP.emb x l, hxE₀ l⟩ ∈ q ∧
      MvPolynomial.X (1, l) - MvPolynomial.C ⟨BP.emb y l, hyE₀ l⟩ ∈ q
  have hpr (t : Fin 6 → M) : pr (ideal E₀ (BP.tup t)) ↔ t 0 = x ∧ t 1 = y := by
    have h (i : Fin 6) (l : Fin n) {c : M} (hc : BP.emb c l ∈ E₀) :
        MvPolynomial.X (i, l) - MvPolynomial.C ⟨BP.emb c l, hc⟩ ∈ ideal E₀ (BP.tup t) ↔
          BP.emb (t i) l = BP.emb c l := by
      rw [mem_ideal, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, sub_eq_zero]
      rfl
    simp only [pr, h, forall_and, ← funext_iff, BP.injective.eq_iff]
  have hheight (q) (hq : q ∈ (Ideal.span (range f)).minimalPrimes) (hqm : q ≤ m) :
      ((6 * n - BP.dim * 2 : ℕ) : ℕ∞) ≤ q.height := by
    have : q.IsPrime := hq.1.1
    obtain ⟨z, hz, rfl, hzr⟩ := exists_near_generic BP.isMonster.isSaturated hκ.le hE hE'
      (tup_mem hw) hqm
    obtain ⟨t, rfl, h₁, h₂, h₃, h₄⟩ := hf' z hz fun i => hq.1.2 (Ideal.subset_span ⟨i, rfl⟩)
    have h₅ : (fcl K).rk E' (BP.crds (range t)) ≤ BP.dim * 2 :=
      (rk_crds_le (hE₀.trans hE) (A := {x, y}) (by rintro z (rfl | rfl) <;> assumption)
        (finite_range _)).trans (Nat.mul_le_mul_left _
          (rk_meet_le hM (A := {x, y}) (.inl rfl) (.inr rfl) h₁ h₂ h₃ h₄))
    rw [range_tup, hcard] at hzr
    lift (ideal E₀ (BP.tup t)).height to ℕ using
      Ideal.height_ne_top (Ideal.IsPrime.ne_top inferInstance) with a
    norm_cast at hzr ⊢
    omega
  have hclass (t : Fin 6 → M) (ht : ∀ i, BP.NearM E' (t i) (w i))
      (hft : ∀ i, MvPolynomial.aeval (BP.tup t) (f i) = 0) :
      ∃ q ∈ (Ideal.span (range f)).minimalPrimes, q ≤ m ∧ q ≤ ideal E₀ (BP.tup t) := by
    have h₁ : Ideal.span (range f) ≤ ideal E₀ (BP.tup t) := by
      refine Ideal.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      exact hft i
    obtain ⟨q, hq, hqt⟩ := Ideal.exists_minimalPrimes_le h₁
    exact ⟨q, hq, hqt.trans (ideal_le_of_near hE (tup_mem hw) fun p => ht p.1 p.2), hqt⟩
  -- the equations hold for `(x, y, s, s')` if `s` and `s'` satisfy the same relations as `b`
  have hzero (P s s' : Fin 2 → M) (h₁ : ideal BP.E (BP.tup ![x, y]) ≤ ideal BP.E (BP.tup P))
      (h₂ : ideal E₀ (BP.tup ![b₁, b₂]) ≤ ideal E₀ (BP.tup s))
      (h₃ : ideal E₀ (BP.tup ![b₁, b₂]) ≤ ideal E₀ (BP.tup s'))
      (h₄ : ideal BP.E (BP.tup (Sum.elim ![x, y] ![b₁, b₂])) ≤ ideal BP.E (BP.tup (Sum.elim P s)))
      (h₅ : ideal BP.E (BP.tup (Sum.elim ![x, y] ![b₁, b₂])) ≤
        ideal BP.E (BP.tup (Sum.elim P s'))) (i) :
      MvPolynomial.aeval (BP.tup ![P 0, P 1, s 0, s 1, s' 0, s' 1]) (f i) = 0 := by
    have h₆ : (![P 0, P 1, s 0, s 1, s' 0, s' 1] : Fin 6 → M) ∘ ![0, 1] = P := by
      funext i; fin_cases i <;> rfl
    have h₇ : (![P 0, P 1, s 0, s 1, s' 0, s' 1] : Fin 6 → M) ∘ ![2, 3] = s := by
      funext i; fin_cases i <;> rfl
    have h₈ : (![P 0, P 1, s 0, s 1, s' 0, s' 1] : Fin 6 → M) ∘ ![4, 5] = s' := by
      funext i; fin_cases i <;> rfl
    exact hf _ (by rwa [h₆]) (by rwa [h₇]) (by rwa [h₈]) (by rwa [h₆, h₇]) (by rwa [h₆, h₈]) i
  have hsum (a a' b b' : Fin 2 → M) (h : ideal BP.E (Sum.elim (BP.tup a) (BP.tup b)) ≤
      ideal BP.E (Sum.elim (BP.tup a') (BP.tup b'))) :
      ideal BP.E (BP.tup (Sum.elim a b)) ≤ ideal BP.E (BP.tup (Sum.elim a' b')) := by
    rw [tup_sumElim, tup_sumElim]
    exact ideal_comp_le h _
  have hxyE₀ (i) : (![x, y] : Fin 2 → M) i ∈ BP.pts E₀ := by
    fin_cases i <;> assumption
  have hcl₁ : ∃ q ∈ (Ideal.span (range f)).minimalPrimes, q ≤ m ∧ pr q := by
    -- two generic parameters near `b` that are independent over the point `(x, y)`
    obtain ⟨s, hs, hsid, hsr⟩ := exists_near_indep hE₀ hE hE' hbE'
    set E₁ : Subfield K := C (BP.crds ({x, y, b₁, b₂} ∪ range s)) with hE₁def
    have hE₁ : E' ≤ E₁ := (fcl K).monotone (union_subset_union_right _
      (crds_mono subset_union_left))
    have hs₁ : BP.crds (range s) ⊆ E₁ := (crds_mono subset_union_right).trans (hC₂ _)
    obtain ⟨s', hs', hs'id, hs'r⟩ := exists_near_indep (E' := E₁) hE₀ (hE.trans hE₁)
      (hC₃ _ (hfin _ (toFinite _))) (t := ![b₁, b₂]) fun i l => hE₁ (hbE' i l)
    let t : Fin 6 → M := ![x, y, s 0, s 1, s' 0, s' 1]
    have ht (i) : BP.NearM E' (t i) (w i) := by
      fin_cases i
      exacts [NearM.refl _, NearM.refl _, hs 0, hs 1, (hs' 0).mono hE₁, (hs' 1).mono hE₁]
    obtain ⟨q, hq, hqm, hqt⟩ := hclass t ht (hzero ![x, y] s s' le_rfl hsid.ge hs'id.ge
      (hsum _ _ _ _ (ideal_sumElim_le hE₀ (tup_mem hxyE₀) hsid.ge))
      (hsum _ _ _ _ (ideal_sumElim_le hE₀ (tup_mem hxyE₀) hs'id.ge)))
    refine ⟨q, hq, hqm, ?_⟩
    -- the ideal of this point is a minimal prime
    have hrk : BP.dim * 2 ≤ (fcl K).rk E₀ (BP.crds (range t)) := by
      have h₁ : BP.crds (range s) ∪ BP.crds (range s') ⊆ BP.crds (range t) := by
        rw [← crds_union]
        refine crds_mono (union_subset ?_ ?_)
        · rintro _ ⟨i, rfl⟩
          fin_cases i
          exacts [⟨2, rfl⟩, ⟨3, rfl⟩]
        · rintro _ ⟨i, rfl⟩
          fin_cases i
          exacts [⟨4, rfl⟩, ⟨5, rfl⟩]
      refine le_trans ?_ (hK.rk_mono (finite_crds (finite_range _))
        (h₁.trans (subset_union_right.trans ((fcl K).le_closure _))))
      rw [hK.rk_union (finite_crds (finite_range _)) (finite_crds (finite_range _))]
      have h₂ := hK.rk_anti (finite_crds (BP := BP) (finite_range s))
        (Subset.trans hE (hself E'))
      have h₃ := hK.rk_anti (finite_crds (BP := BP) (finite_range s'))
        (A := E₀ ∪ BP.crds (range s)) (B := E₁)
        (union_subset (Subset.trans (hE.trans hE₁) (hself _)) (hs₁.trans (hself _)))
      rw [hrange] at hsr hs'r
      omega
    have hle : (ideal E₀ (BP.tup t)).height ≤ q.height := by
      refine le_trans ?_ (hheight q hq hqm)
      have h₁ := height_ideal_add_rk E₀ (BP.tup t)
      rw [range_tup, hcard] at h₁
      lift (ideal E₀ (BP.tup t)).height to ℕ using
        Ideal.height_ne_top (Ideal.IsPrime.ne_top inferInstance) with a
      norm_cast at h₁ ⊢
      omega
    have : q.IsPrime := hq.1.1
    rw [Ideal.eq_of_le_of_height_le (I := q) hqt hle, hpr]
    exact ⟨rfl, rfl⟩
  have hcl₂ : ∃ q ∈ (Ideal.span (range f)).minimalPrimes, q ≤ m ∧ ¬ pr q := by
    -- a generic point of the curve with the parameter `b` near `(x, y)`
    set E₂ : Subfield K := C (BP.crds {b₁, b₂}) with hE₂def
    have hE₂ : E₂ ≤ E' := (fcl K).monotone (union_subset_union_right _ (crds_mono (by
      rintro z (rfl | rfl) <;> simp)))
    have hbE₂ (i) : (![b₁, b₂] : Fin 2 → M) i ∈ BP.pts E₂ := by
      have h := crds_subset_iff.1 (hC₂ (BP.crds {b₁, b₂}))
      fin_cases i
      exacts [h (.inl rfl), h (.inr rfl)]
    have hxyE' (i) : (![x, y] : Fin 2 → M) i ∈ BP.pts E' := fun l => hE (hxyE₀ i l)
    obtain ⟨P, hP, hPid, hPr⟩ := exists_near_indep (E₀ := E₂) (hC₁ _) hE₂ hE' hxyE'
    let t : Fin 6 → M := ![P 0, P 1, b₁, b₂, b₁, b₂]
    have ht (i) : BP.NearM E' (t i) (w i) := by
      fin_cases i
      exacts [hP 0, hP 1, NearM.refl _, NearM.refl _, NearM.refl _, NearM.refl _]
    have h₁ := hsum _ _ _ _ (ideal_sumElim_le' (hC₁ _) (tup_mem hbE₂) hPid.ge)
    obtain ⟨q, hq, hqm, hqt⟩ := hclass t ht (hzero P ![b₁, b₂] ![b₁, b₂]
      (ideal_le_of_le (hC₁ _) hPid.ge) le_rfl le_rfl h₁ h₁)
    refine ⟨q, hq, hqm, fun hqpr => ?_⟩
    obtain ⟨h₂, h₃⟩ : P 0 = x ∧ P 1 = y := (hpr t).1 fun l => ⟨hqt (hqpr l).1, hqt (hqpr l).2⟩
    -- the point `P` has positive rank, so that it is not `(x, y)`
    have h₄ : (fcl K).rk E' (BP.crds (range P)) = 0 := by
      refine (hK.rk_eq_zero_iff (finite_crds (finite_range _))).2 (Subset.trans ?_ (hself _))
      rw [crds_subset_iff]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      exacts [h₂.symm ▸ hxE', h₃.symm ▸ hyE']
    have h₅ : (fcl K).rk BP.E (BP.crds {x, y, b₁, b₂}) ≤
        BP.dim * 2 + (fcl K).rk E₂ (BP.crds {x, y}) := by
      have h₆ : ({x, y, b₁, b₂} : Set M) = {b₁, b₂} ∪ {x, y} := by
        ext z
        simp only [mem_insert_iff, mem_singleton_iff, mem_union]
        tauto
      rw [h₆, crds_union, hK.rk_union (finite_crds (toFinite _)) (finite_crds (toFinite _))]
      refine add_le_add ?_ ?_
      · exact (rk_crds_le_ncard le_rfl (toFinite _)).trans (Nat.mul_le_mul_left _
          ((ncard_insert_le _ _).trans (by simp)))
      · exact (rk_fclSubfield (finite_crds (toFinite _))).ge
    have := dim_pos (BP := BP)
    rw [h₄, hrange] at hPr
    omega
  -- two components of different classes meet in codimension one
  obtain ⟨q, hq, hqpr, q', hq', hq'pr, r, hr, hrm, hqr, hq'r, hrh⟩ :=
    Ideal.exists_height_le_of_minimalPrimes f m hheight pr hcl₁ hcl₂
  -- a generic point of their intersection
  obtain ⟨z, hz, hzid, hzr⟩ := exists_near_generic BP.isMonster.isSaturated hκ.le hE hE'
    (tup_mem hw) hrm
  obtain ⟨t, rfl, ht₁, ht₂, -, -⟩ := hf' z hz fun i =>
    hzid.ge (hqr (hq.1.2 (Ideal.subset_span ⟨i, rfl⟩)))
  have htw (i) : BP.NearM E' (t i) (w i) := fun l => hz (i, l)
  obtain ⟨ht0, ht1⟩ : t 0 = x ∧ t 1 = y :=
    (hpr t).1 fun l => ⟨hzid.ge (hqr (hqpr l).1), hzid.ge (hqr (hqpr l).2)⟩
  have htr : 2 * BP.dim ≤ (fcl K).rk E' (BP.crds (range t)) + 1 := by
    rw [range_tup, hcard] at hzr
    lift r.height to ℕ using Ideal.height_ne_top hr.ne_top with a
    norm_cast at hzr hrh
    have := BP.dim_le
    omega
  -- the counting lemma: the two parameters are algebraic over each other
  have hgen {b c : M} (hb : b ∈ BP.pts E') (hc : BP.NearM E' c b)
      (hr : BP.dim * 2 ≤ (fcl K).rk BP.E (BP.crds {x, b})) :
      BP.dim * 2 ≤ (fcl K).rk BP.E (BP.crds {x, c}) := by
    have h := rk_le_of_near (hE₀.trans hE) (t := ![x, b]) (t' := ![x, c])
      (by intro i; fin_cases i <;> assumption)
      (by intro i; fin_cases i; exacts [NearM.refl _, hc])
    rw [hrange, hrange] at h
    exact hr.trans h
  have hxb : BP.dim * 2 ≤ (fcl K).rk BP.E (BP.crds {x, b₁}) := by
    have h₁ : ({x, y, b₁} : Set M) = {x, b₁} ∪ {y} := by
      ext z
      simp only [mem_insert_iff, mem_singleton_iff, mem_union]
      tauto
    rw [h₁, crds_union, hK.rk_union (finite_crds (toFinite _)) (finite_crds (toFinite _)),
      crds_singleton] at hxyb
    have h₂ := (hK.rk_anti (finite_range (BP.emb y)) (A := BP.E)
      (B := BP.E ∪ BP.crds {x, b₁}) (subset_union_left.trans ((fcl K).le_closure _))).trans
        (rk_emb_le le_rfl y)
    omega
  have hacl : t 4 ∈ L'.acl M (insert (t 2) {x, y}) := by
    refine mem_acl_of_meet F ht₁ ht₂ (hgen hb₁E' (htw 2) hxb) (hgen hb₁E' (htw 4) hxb) ?_ ?_
    · refine notMem_acl (D := E₀) (Subset.trans hE₀ (hself _)) ((hC₂ _).trans (hself _)) ?_
      have h := rk_le_of_near hE (t := fun _ : Fin 1 => b₁) (t' := fun _ => t 2)
        (fun _ => hb₁E') (fun _ => htw 2)
      rw [range_const, range_const, crds_singleton, crds_singleton] at h
      exact hb₁.ge.trans h
    · intro E'' hE'' hE''κ hac hpts
      -- we may enlarge the given field such that it contains `E'`
      set E₃ : Subfield K := C (E'' ∪ E') with hE₃def
      have h₁ : E'' ≤ E₃ := subset_union_left.trans (hC₂ _)
      have h₂ : E' ≤ E₃ := subset_union_right.trans (hC₂ _)
      have hE₃ : #E₃ < κ :=
        hC₃ _ ((mk_union_le _ _).trans_lt (add_lt_of_lt hκ.le hE''κ hE'))
      have htE₃ (i) : t i ∈ BP.pts E₃ := fun l => h₁ (by
        have h := hpts i l
        fin_cases i
        exacts [ht0 ▸ h, ht1 ▸ h, h, h, h, h])
      have : q'.IsPrime := hq'.1.1
      -- a generic point of the component `q'` near `t`
      obtain ⟨z, hz, hzq, hzr'⟩ := exists_near_generic BP.isMonster.isSaturated hκ.le
        (hE.trans h₂) hE₃ (tup_mem htE₃) (hq'r.trans hzid.ge)
      obtain ⟨u, rfl, hu₁, hu₂, hu₃, hu₄⟩ := hf' z
        (fun p => ((hz p).mono h₂).trans (htw p.1 p.2))
        fun i => hzq.ge (hq'.1.2 (Ideal.subset_span ⟨i, rfl⟩))
      refine ⟨u, hu₁, hu₂, hu₃, hu₄, fun h => hq'pr ?_, fun i => ?_, ?_⟩
      · rw [← hzq, hpr]
        exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
      · have h : BP.NearM E'' (u i) (t i) := fun l => (hz (i, l)).mono h₁
        fin_cases i
        exacts [ht0 ▸ h, ht1 ▸ h, h, h, h, h]
      · refine le_trans ?_ (hK.rk_anti (finite_crds (finite_range _)) (Subset.trans h₁ (hself _)))
        have h₃ := Ideal.height_le_of_mem_minimalPrimes_span_range hq'
        rw [range_tup, hcard] at hzr'
        lift q'.height to ℕ using Ideal.height_ne_top this.ne_top with a
        norm_cast at hzr' h₃
        have := BP.dim_le
        omega
  have hle := fun S : Set M => (L'.acl M).le_closure S
  have h₁ : (fcl K).rk E' (BP.crds (range t)) ≤ BP.dim * 1 := by
    refine (rk_crds_le (hE₀.trans hE) (A := {x, y}) (by rintro z (rfl | rfl) <;> assumption)
      (finite_range _)).trans (Nat.mul_le_mul_left _ ?_)
    refine (hM.isPregeometry_acl.rk_mono (T := {t 2}) (toFinite _) ?_).trans
      ((ClosureOperator.rk_le_ncard (toFinite _)).trans (ncard_singleton _).le)
    have h₂ : t 4 ∈ L'.acl M ({x, y} ∪ {t 2}) := by
      rwa [union_singleton]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hle _ (.inl (.inl ht0))
    · exact hle _ (.inl (.inr ht1))
    · exact hle _ (.inr rfl)
    · refine (L'.acl M).monotone ?_ (F.snd_mem_acl ht₁)
      rintro z (rfl | rfl | rfl) <;> simp
    · exact h₂
    · refine mem_closure_trans ?_ (F.snd_mem_acl ht₂)
      rintro z (rfl | rfl | rfl)
      exacts [hle _ (by simp), hle _ (by simp), h₂]
  omega

end BigPair

end P0021
