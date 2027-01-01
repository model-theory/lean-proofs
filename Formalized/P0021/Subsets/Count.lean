module

public import Formalized.Common.Trichotomy.ExcellentRelations
public import Formalized.P0021.Subsets.MPoints
import Formalized.P0021.Subsets.Openness

/-!
# The points on two curves persist

Let `M` be a strongly minimal structure on a set of points of `K ^ n` as in `P0021.BigPair`, with an
excellent family of plane curves, and let `X` be a relation of three elements of `M`. We consider
the points `(y₀, y₁, y₂)` of `X` such that `(y₀, y₁)` and `(y₀, y₂)` lie on two given curves.
Suppose that all of them have coordinates in a small field `E'`. This is the case if there are only
finitely many of them and if `E'` is algebraically closed and contains the coordinates of the
parameters. Then each point that is sufficiently generic persists if the parameters of the two
curves are replaced by infinitely near ones (`P0021.BigPair.exists_mem_meet_near`).

If `d` is the dimension of `M`, then the unknown point has `3 * n` coordinates. The relation `X` is
given by `3 * n - 2 * d` equations near the point, and each of the two incidences by `d` equations
(`P0021.BigPair.exists_equations`). So this is a system with as many equations as unknowns, and the
theorem on isolated solutions (`P0021.exists_near_solution`) can be applied.
-/

@[expose] public section

open Set Cardinal FirstOrder FirstOrder.Language FieldClosure TauCeti Trichotomy

universe u u' v' w'

namespace P0021

namespace BigPair

variable {K : Type u} [Field K] [ValuedField K] [IsAlgClosed K] {κ : Cardinal.{u}}
  {L' : Language.{u', v'}} {M : Type u} [L'.Structure M] {n : ℕ} {BP : BigPair K κ L' M n}
  {E' : Subfield K}

/-! ### Equations for a relation near a generic point -/

/-- Let `t₁` and `t₂` be tuples of elements of `M` such that the rank of `(t₁, t₂)` over `E` is at
least the number of the elements times the dimension of `M`, minus `c`. Then there are `c`
polynomials over `E` that vanish at `(t₁, t₂)` and describe the relations of `t₁` and `t₂` near this
point: if `t₁'` and `t₂'` are infinitely near to `t₁` and `t₂`, if each of them satisfies the same
polynomial relations over `E`, and if the `c` polynomials vanish at `(t₁', t₂')`, then `(t₁', t₂')`
satisfies all polynomial relations over `E` that hold for `(t₁, t₂)`. -/
theorem exists_equations (hE : BP.E ≤ E') (hE' : #E' < κ) {α₁ α₂ : Type} [Finite α₁] [Finite α₂]
    {t₁ : α₁ → M} {t₂ : α₂ → M} (ht₁ : ∀ i, t₁ i ∈ BP.pts E') (ht₂ : ∀ i, t₂ i ∈ BP.pts E') {c : ℕ}
    (hc : BP.dim * (Nat.card α₁ + Nat.card α₂) ≤
      (fcl K).rk BP.E (BP.crds (range (Sum.elim t₁ t₂))) + c) :
    ∃ Φ : Fin c → MvPolynomial ((α₁ ⊕ α₂) × Fin n) BP.E,
      (∀ i, MvPolynomial.aeval (BP.tup (Sum.elim t₁ t₂)) (Φ i) = 0) ∧
      ∀ (t₁' : α₁ → M) (t₂' : α₂ → M), (∀ p, Near E' (BP.tup t₁' p) (BP.tup t₁ p)) →
        (∀ p, Near E' (BP.tup t₂' p) (BP.tup t₂ p)) →
        ideal BP.E (BP.tup t₁) ≤ ideal BP.E (BP.tup t₁') →
        ideal BP.E (BP.tup t₂) ≤ ideal BP.E (BP.tup t₂') →
        (∀ i, MvPolynomial.aeval (BP.tup (Sum.elim t₁' t₂')) (Φ i) = 0) →
        ideal BP.E (BP.tup (Sum.elim t₁ t₂)) ≤ ideal BP.E (BP.tup (Sum.elim t₁' t₂')) := by
  have := BP.isAlgClosed_E
  let j₁ (p : α₁ × Fin n) : (α₁ ⊕ α₂) × Fin n := (.inl p.1, p.2)
  let j₂ (p : α₂ × Fin n) : (α₁ ⊕ α₂) × Fin n := (.inr p.1, p.2)
  let ren {β : Type} (j : β → (α₁ ⊕ α₂) × Fin n) :
      MvPolynomial β BP.E →+* MvPolynomial ((α₁ ⊕ α₂) × Fin n) BP.E :=
    (MvPolynomial.rename j).toRingHom
  -- the ideal of the relations of `t₁` and of the relations of `t₂`
  let J : Ideal (MvPolynomial ((α₁ ⊕ α₂) × Fin n) BP.E) :=
    Ideal.map (ren j₁) (ideal BP.E (BP.tup t₁)) ⊔ Ideal.map (ren j₂) (ideal BP.E (BP.tup t₂))
  have hJ (z : (α₁ ⊕ α₂) × Fin n → K) : J ≤ ideal BP.E z ↔
      ideal BP.E (BP.tup t₁) ≤ ideal BP.E (z ∘ j₁) ∧
        ideal BP.E (BP.tup t₂) ≤ ideal BP.E (z ∘ j₂) := by
    have h {β : Type} (j : β → (α₁ ⊕ α₂) × Fin n) :
        Ideal.comap (ren j) (ideal BP.E z) = ideal BP.E (z ∘ j) := by
      ext H
      rw [Ideal.mem_comap, mem_ideal, mem_ideal, ← MvPolynomial.aeval_rename]
      rfl
    rw [sup_le_iff, Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap, h, h]
  have ht (i) : Sum.elim t₁ t₂ i ∈ BP.pts E' := by
    rcases i with i | i
    exacts [ht₁ i, ht₂ i]
  have hJt : J ≤ ideal BP.E (BP.tup (Sum.elim t₁ t₂)) := (hJ _).2 ⟨le_rfl, le_rfl⟩
  have hr (Q : Ideal (MvPolynomial ((α₁ ⊕ α₂) × Fin n) BP.E)) (hQ : Q.IsPrime) (hJQ : J ≤ Q)
      (hQt : Q ≤ ideal BP.E (BP.tup (Sum.elim t₁ t₂))) :
      (Nat.card ((α₁ ⊕ α₂) × Fin n) : ℕ∞) ≤
        Q.height + (BP.dim * (Nat.card α₁ + Nat.card α₂) : ℕ) := by
    -- a generic point of `Q` near `(t₁, t₂)` is given by elements of `M`
    obtain ⟨z, hz, rfl, hzr⟩ := exists_near_generic BP.isMonster.isSaturated BP.aleph0_lt.le hE hE'
      (tup_mem ht) hQt
    obtain ⟨h₁, h₂⟩ := (hJ z).1 hJQ
    obtain ⟨t₁', h₁', -⟩ := exists_tup_eq_of_near le_rfl hE ht₁ (fun p => hz (j₁ p)) h₁
    obtain ⟨t₂', h₂', -⟩ := exists_tup_eq_of_near le_rfl hE ht₂ (fun p => hz (j₂ p)) h₂
    obtain rfl : BP.tup (Sum.elim t₁' t₂') = z := by
      funext p
      obtain ⟨i | i, l⟩ := p
      · exact congrFun h₁' (i, l)
      · exact congrFun h₂' (i, l)
    rw [← hzr, range_tup]
    gcongr
    refine (rk_crds_le_ncard hE (finite_range _)).trans (Nat.mul_le_mul_left _ ?_)
    rw [← Nat.card_sum, ← image_univ, ← ncard_univ]
    exact ncard_image_le finite_univ
  obtain ⟨Φ, hΦ, hmin⟩ := exists_mem_minimalPrimes_sup (BP.tup (Sum.elim t₁ t₂)) hJt
    (r := BP.dim * (Nat.card α₁ + Nat.card α₂)) (c := c) hr (by rwa [range_tup])
  refine ⟨Φ, hΦ, fun t₁' t₂' h₁ h₂ h₃ h₄ h₅ => ?_⟩
  refine ideal_le_of_minimalPrimes hE (tup_mem ht) (fun p => ?_) hmin
    (sup_le ((hJ _).2 ⟨h₃, h₄⟩) (Ideal.span_le.2 ?_))
  · obtain ⟨i | i, l⟩ := p
    exacts [h₁ (i, l), h₂ (i, l)]
  · rintro _ ⟨i, rfl⟩
    exact h₅ i

omit [IsAlgClosed K] in
/-- Let the rank of the tuple `t` over `E₀` be the largest possible one. Then every tuple that is
infinitely near to `t` satisfies the same polynomial relations over `E₀`. -/
theorem ideal_tup_eq_of_near {E₀ : Subfield K} (h₀ : BP.E ≤ E₀) (hE : E₀ ≤ E') {α : Type}
    [Finite α] {t t' : α → M} (ht : ∀ i, t i ∈ BP.pts E') (h : ∀ i, BP.NearM E' (t' i) (t i))
    (hr : BP.dim * Nat.card α ≤ (fcl K).rk E₀ (BP.crds (range t))) :
    ideal E₀ (BP.tup t') = ideal E₀ (BP.tup t) := by
  refine ideal_eq_of_near hE (tup_mem ht) (fun p => h p.1 p.2) ?_
  rw [range_tup, range_tup]
  refine le_trans ((rk_crds_le_ncard h₀ (finite_range _)).trans (Nat.mul_le_mul_left _ ?_)) hr
  rw [← image_univ, ← ncard_univ]
  exact ncard_image_le finite_univ

/-- Let the tuple `t'` be infinitely near to `t`, and let it satisfy all polynomial relations over
`E₀` that hold for `t`. Then `t` and `t'` satisfy the same relations that are definable in `M` over
elements with coordinates in `E₀`. -/
theorem mem_iff_of_tup_near {E₀ : Subfield K} (h₀ : BP.E ≤ E₀) (hE : E₀ ≤ E') {α : Type}
    [Finite α] {t t' : α → M} (ht : ∀ i, t i ∈ BP.pts E') (h : ∀ i, BP.NearM E' (t' i) (t i))
    (hid : ideal E₀ (BP.tup t) ≤ ideal E₀ (BP.tup t')) {A : Set M} {S : Set (α → M)}
    (hA : A ⊆ BP.pts E₀) (hS : L'.IsDefinableSetOver A S) : t' ∈ S ↔ t ∈ S := by
  obtain ⟨t'', h₁, h₂⟩ := exists_tup_eq_of_near h₀ hE ht (fun p => h p.1 p.2) hid
  obtain rfl := tup_injective h₁
  exact h₂ A S hA hS

/-! ### The points on two curves persist -/

omit [IsAlgClosed K] [Field K] [ValuedField K] [L'.Structure M] in
theorem range_comp_pair {α : Type} (f : α → M) (i j : α) : range (f ∘ ![i, j]) = {f i, f j} := by
  ext x
  simp [Fin.exists_fin_two, eq_comm]

section Persist

variable {F : ExcellentFamily L' M} {A : Set M} {X : Set (M × (M × M))} {E₀ : Subfield K}

/-- **The points of `X` on two curves persist.** Let `w` be a point of `X` such that `(w 0, w 1)`
and `(w 0, w 2)` lie on the curves with the parameters `(u 0, u 1)` and `(u 2, u 3)`. Suppose that
all points of `X` on these curves have coordinates in the small field `E'`. Under conditions on
ranks, which say that `w` is sufficiently generic, for all parameters `u'` that are infinitely near
to `u` there is a point of `X` on the two curves with these parameters that is infinitely near to
`w`. -/
theorem exists_mem_meet_near (h₀ : BP.E ≤ E₀) (hE : E₀ ≤ E') (hE' : #E' < κ)
    (hX : L'.IsDefinableSetOver A X) (hA : A ⊆ BP.pts E₀) {w : Fin 3 → M} {u u' : Fin 4 → M}
    (hw : ∀ i, w i ∈ BP.pts E') (hu : ∀ i, u i ∈ BP.pts E')
    (hmem : (w 0, (w 1, w 2)) ∈ F.meet X ((u 0, u 1), (u 2, u 3)))
    (hmeet : ∀ y ∈ F.meet X ((u 0, u 1), (u 2, u 3)),
      y.1 ∈ BP.pts E' ∧ y.2.1 ∈ BP.pts E' ∧ y.2.2 ∈ BP.pts E')
    (hr : BP.dim * 2 ≤ (fcl K).rk E₀ (BP.crds {w 0, w 1, w 2}))
    (hr₁ : BP.dim * 3 ≤ (fcl K).rk BP.E (BP.crds {w 0, w 1, u 0, u 1}))
    (hr₂ : BP.dim * 3 ≤ (fcl K).rk BP.E (BP.crds {w 0, w 2, u 2, u 3}))
    (hr₃ : BP.dim * 2 ≤ (fcl K).rk BP.E (BP.crds {w 0, w 1}))
    (hr₄ : BP.dim * 2 ≤ (fcl K).rk BP.E (BP.crds {w 0, w 2}))
    (hr₅ : BP.dim * 2 ≤ (fcl K).rk BP.E (BP.crds {u 0, u 1}))
    (hr₆ : BP.dim * 2 ≤ (fcl K).rk BP.E (BP.crds {u 2, u 3}))
    (hu' : ∀ i, BP.NearM E' (u' i) (u i)) :
    ∃ w' : Fin 3 → M, (∀ i, BP.NearM E' (w' i) (w i)) ∧
      (w' 0, (w' 1, w' 2)) ∈ F.meet X ((u' 0, u' 1), (u' 2, u' 3)) := by
  have hE₁ := h₀.trans hE
  have hI : L'.IsDefinableSetOver (∅ : Set M) {t : Fin 2 ⊕ Fin 2 → M |
      ((t (.inl 0), t (.inl 1)), (t (.inr 0), t (.inr 1))) ∈ F.I} :=
    F.definableOver_mem (by fun_prop)
  -- the equations for `X` near `w`, and for the two curves
  have hrw : range w = {w 0, w 1, w 2} := by
    ext x
    simp [Fin.exists_fin_succ, eq_comm]
  have hcard : Nat.card (Fin 3 × Fin n) = 3 * n := by simp
  have hle : BP.dim * 2 ≤ 3 * n := by
    refine hr.trans ((ClosureOperator.rk_le_ncard (finite_crds (toFinite _))).trans ?_)
    rw [← hrw, ← range_tup, ← hcard, ← image_univ, ← ncard_univ]
    exact ncard_image_le finite_univ
  obtain ⟨Ψ, hΨ, hΨ'⟩ := exists_equations_of_point hE (a := BP.tup w) (tup_mem hw)
    (c := 3 * n - BP.dim * 2) (by rw [range_tup, hrw, hcard]; omega)
  have hpair (a : Fin 2 → Fin 3) (b : Fin 2 → Fin 4) :
      range (Sum.elim (w ∘ a) (u ∘ b)) = range (w ∘ a) ∪ range (u ∘ b) := Sum.elim_range _ _
  obtain ⟨Φ₁, hΦ₁, hΦ₁'⟩ := exists_equations hE₁ hE' (t₁ := w ∘ ![0, 1]) (t₂ := u ∘ ![0, 1])
    (fun i => hw _) (fun i => hu _) (c := BP.dim) (by
      rw [hpair, range_comp_pair, range_comp_pair, insert_union, singleton_union]
      simp only [Nat.card_fin]
      omega)
  obtain ⟨Φ₂, hΦ₂, hΦ₂'⟩ := exists_equations hE₁ hE' (t₁ := w ∘ ![0, 2]) (t₂ := u ∘ ![2, 3])
    (fun i => hw _) (fun i => hu _) (c := BP.dim) (by
      rw [hpair, range_comp_pair, range_comp_pair, insert_union, singleton_union]
      simp only [Nat.card_fin]
      omega)
  -- the coordinates of a pair of elements of `w` and a pair of elements of `u`
  let k (a : Fin 2 → Fin 3) (b : Fin 2 → Fin 4) (p : (Fin 2 ⊕ Fin 2) × Fin n) :
      (Fin 3 × Fin n) ⊕ (Fin 4 × Fin n) :=
    Sum.elim (fun i => .inl (a i, p.2)) (fun i => .inr (b i, p.2)) p.1
  have hk (a b) (w' : Fin 3 → M) (u' : Fin 4 → M) : Sum.elim (BP.tup w') (BP.tup u') ∘ k a b =
      BP.tup (Sum.elim (w' ∘ a) (u' ∘ b)) := by
    funext p
    obtain ⟨i | i, l⟩ := p <;> rfl
  -- a solution of the equations near `w` is a point of `X` on the curves
  have key (u' : Fin 4 → M) (hu' : ∀ i, BP.NearM E' (u' i) (u i)) (z : Fin 3 × Fin n → K)
      (hz : ∀ p, Near E' (z p) (BP.tup w p)) (h₁ : ∀ i, MvPolynomial.aeval z (Ψ i) = 0)
      (h₂ : ∀ i, MvPolynomial.aeval (Sum.elim z (BP.tup u') ∘ k ![0, 1] ![0, 1]) (Φ₁ i) = 0)
      (h₃ : ∀ i, MvPolynomial.aeval (Sum.elim z (BP.tup u') ∘ k ![0, 2] ![2, 3]) (Φ₂ i) = 0) :
      ∃ w' : Fin 3 → M, BP.tup w' = z ∧
        (w' 0, (w' 1, w' 2)) ∈ F.meet X ((u' 0, u' 1), (u' 2, u' 3)) := by
    obtain ⟨w', rfl, hw'⟩ := exists_tup_eq_of_near h₀ hE hw hz (hΨ' z hz h₁)
    have hw'' (i) : BP.NearM E' (w' i) (w i) := fun l => hz (i, l)
    refine ⟨w', rfl, ?_, ?_, ?_⟩
    · refine (hw' A {t | (t 0, (t 1, t 2)) ∈ X} hA ?_).2 hmem.1
      change L'.DefinableOver A fun t : Fin 3 → M => (t 0, (t 1, t 2)) ∈ X
      fun_prop (disch := assumption)
    · rw [hk] at h₂
      refine (mem_iff_of_tup_near le_rfl hE₁ (t := Sum.elim (w ∘ ![0, 1]) (u ∘ ![0, 1]))
        (t' := Sum.elim (w' ∘ ![0, 1]) (u' ∘ ![0, 1])) ?_ ?_ (hΦ₁' _ _ (fun p => hw'' _ _)
          (fun p => hu' _ _) ?_ ?_ h₂) (empty_subset _) hI).2 hmem.2.1
      · rintro (i | i)
        exacts [hw _, hu _]
      · rintro (i | i)
        exacts [hw'' _, hu' _]
      · exact (ideal_tup_eq_of_near le_rfl hE₁ (t := w ∘ ![0, 1]) (fun i => hw _) (fun i => hw'' _)
          (by rw [range_comp_pair]; simpa using hr₃)).ge
      · exact (ideal_tup_eq_of_near le_rfl hE₁ (t := u ∘ ![0, 1]) (fun i => hu _) (fun i => hu' _)
          (by rw [range_comp_pair]; simpa using hr₅)).ge
    · rw [hk] at h₃
      refine (mem_iff_of_tup_near le_rfl hE₁ (t := Sum.elim (w ∘ ![0, 2]) (u ∘ ![2, 3]))
        (t' := Sum.elim (w' ∘ ![0, 2]) (u' ∘ ![2, 3])) ?_ ?_ (hΦ₂' _ _ (fun p => hw'' _ _)
          (fun p => hu' _ _) ?_ ?_ h₃) (empty_subset _) hI).2 hmem.2.2
      · rintro (i | i)
        exacts [hw _, hu _]
      · rintro (i | i)
        exacts [hw'' _, hu' _]
      · exact (ideal_tup_eq_of_near le_rfl hE₁ (t := w ∘ ![0, 2]) (fun i => hw _) (fun i => hw'' _)
          (by rw [range_comp_pair]; simpa using hr₄)).ge
      · exact (ideal_tup_eq_of_near le_rfl hE₁ (t := u ∘ ![2, 3]) (fun i => hu _) (fun i => hu' _)
          (by rw [range_comp_pair]; simpa using hr₆)).ge
  -- the equations as a system with as many equations as unknowns
  let e : Fin 3 × Fin n ≃ Fin (3 * n - BP.dim * 2) ⊕ (Fin BP.dim ⊕ Fin BP.dim) :=
    Fintype.equivOfCardEq (by
      simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
      omega)
  let f (p : Fin 3 × Fin n) : MvPolynomial ((Fin 3 × Fin n) ⊕ (Fin 4 × Fin n)) E' :=
    Sum.elim (fun i => MvPolynomial.rename .inl (MvPolynomial.map (Subfield.inclusion hE) (Ψ i)))
      (Sum.elim (fun i => MvPolynomial.rename (k ![0, 1] ![0, 1])
          (MvPolynomial.map (Subfield.inclusion hE₁) (Φ₁ i)))
        fun i => MvPolynomial.rename (k ![0, 2] ![2, 3])
          (MvPolynomial.map (Subfield.inclusion hE₁) (Φ₂ i))) (e p)
  have hf (z : Fin 3 × Fin n → K) (y : Fin 4 × Fin n → K) :
      (∀ p, MvPolynomial.aeval (Sum.elim z y) (f p) = 0) ↔
        (∀ i, MvPolynomial.aeval z (Ψ i) = 0) ∧
        (∀ i, MvPolynomial.aeval (Sum.elim z y ∘ k ![0, 1] ![0, 1]) (Φ₁ i) = 0) ∧
        ∀ i, MvPolynomial.aeval (Sum.elim z y ∘ k ![0, 2] ![2, 3]) (Φ₂ i) = 0 := by
    rw [← e.symm.forall_congr_right]
    simp only [f, Equiv.apply_symm_apply, Sum.forall, Sum.elim_inl, Sum.elim_inr,
      MvPolynomial.aeval_rename, aeval_map_inclusion, Sum.elim_comp_inl]
  have hsol : ∀ p, MvPolynomial.aeval (Sum.elim (BP.tup w) (BP.tup u)) (f p) = 0 :=
    (hf _ _).2 ⟨hΨ, fun i => by rw [hk]; exact hΦ₁ i, fun i => by rw [hk]; exact hΦ₂ i⟩
  have hiso (z : Fin 3 × Fin n → K) (hz : ∀ p, Near E' (z p) (BP.tup w p))
      (h : ∀ p, MvPolynomial.aeval (Sum.elim z (BP.tup u)) (f p) = 0) : z = BP.tup w := by
    -- there are only finitely many points of `X` on the curves with the parameters `u`
    obtain ⟨h₁, h₂, h₃⟩ := (hf _ _).1 h
    obtain ⟨w', rfl, hw'⟩ := key u (fun i => NearM.refl _) z hz h₁ h₂ h₃
    obtain ⟨h₄, h₅, h₆⟩ := hmeet _ hw'
    refine congrArg BP.tup (funext fun i => NearM.eq (fun l => hz (i, l)) ?_ (hw i))
    fin_cases i
    exacts [h₄, h₅, h₆]
  obtain ⟨z, hz, hzf⟩ := exists_near_solution BP.isMonster.isSaturated BP.aleph0_lt.le hE' f
    (tup_mem hw) (tup_mem hu) (fun p => hu' p.1 p.2) hsol hiso
  obtain ⟨h₁, h₂, h₃⟩ := (hf _ _).1 hzf
  obtain ⟨w', rfl, hw'⟩ := key u' hu' z hz h₁ h₂ h₃
  exact ⟨w', fun i l => hz (i, l), hw'⟩

end Persist

end BigPair

end P0021
