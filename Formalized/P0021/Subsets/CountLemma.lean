module

public import Formalized.P0021.Subsets.Count
import Formalized.Common.Trichotomy.ExcellentRelations

/-!
# The counting lemma

Let `M` be a strongly minimal structure on a set of points of `K ^ n` as in `P0021.BigPair`. Let `X`
be a relation of three elements that is definable in `M` over a small set `A`, such that each of the
last two entries is algebraic over `A`, the first entry and the other one. Suppose that the triple
`(p, x₁, x₂)`, where `p` belongs to `A`, is a limit of generic points of `X`. If `(p, x₁)` and
`(p, x₂)` are generic and `x₁` is not algebraic over `A`, then `x₂` is algebraic in `M` over `A` and
`x₁` (`P0021.BigPair.mem_acl_of_count`).

For the proof take two generic curves of the excellent family through `(p, x₁)` and `(p, x₂)`. If
the lemma were false, then the set `S` of the points of `X` on these curves would be finite and
would not contain `(p, x₁, x₂)`. Now move the curves such that they contain the projections of a
generic point `y` of `X` near `(p, x₁, x₂)`. All points of `S` persist
(`P0021.BigPair.exists_mem_meet_near`), and `y` is an additional point. But the number of the points
is determined by the type of the parameters, so it cannot become larger.
-/

@[expose] public section

open Set Cardinal FirstOrder FirstOrder.Language FieldClosure TauCeti Trichotomy
open ClosureOperator (mem_closure_trans)

universe u u' v' w'

namespace P0021

namespace BigPair

variable {K : Type u} [Field K] [ValuedField K] [IsAlgClosed K] {κ : Cardinal.{u}}
  {L' : Language.{u', v'}} {M : Type u} [L'.Structure M] {n : ℕ} {BP : BigPair K κ L' M n}
  {E' : Subfield K} {F : ExcellentFamily L' M}

omit [ValuedField K] [IsAlgClosed K] in
/-- If a point `z'` satisfies all polynomial relations that hold for `z`, then the same is true for
the points that consist of some of the coordinates of `z'` and `z`. -/
theorem ideal_comp_le {E : Subfield K} {σ τ : Type*} {z z' : σ → K} (h : ideal E z ≤ ideal E z')
    (j : τ → σ) : ideal E (z ∘ j) ≤ ideal E (z' ∘ j) := fun H hH => by
  rw [mem_ideal, ← MvPolynomial.aeval_rename] at hH ⊢
  exact h hH

/-- Let the curve with the parameter `(r, s)` contain the point `(p, x)`, where `p`, `x` and `r` are
generic and independent. For every point `(y₀, y₁)` that is infinitely near to `(p, x)` there is a
curve through this point with a parameter `(r', s')` that is infinitely near to `(r, s)`. Moreover,
some coordinates of `r` over which the others are algebraic are not changed. -/
theorem exists_param_near (hE : BP.E ≤ E') (hE' : coarse E' ≠ ⊤) {p x r s y₀ y₁ : M}
    (hI : ((p, x), (r, s)) ∈ F.I) (hp : p ∈ BP.pts E') (hx : x ∈ BP.pts E') (hr : r ∈ BP.pts E')
    (hs : s ∈ BP.pts E') (hrk : BP.dim * 3 ≤ (fcl K).rk BP.E (BP.crds {p, x, r}))
    (hy₀ : BP.NearM E' y₀ p) (hy₁ : BP.NearM E' y₁ x) :
    ∃ r' s', BP.NearM E' r' r ∧ BP.NearM E' s' s ∧ ((y₀, y₁), (r', s')) ∈ F.I ∧
      ∃ I, I ⊆ range (BP.emb r) ∧ I ⊆ range (BP.emb r') ∧
        range (BP.emb r) ⊆ fcl K (BP.E ∪ I) := by
  have hc := isPregeometry_fcl K
  obtain ⟨I, hI₀⟩ := hc.exists_isBasisOver BP.E (range (BP.emb r))
  -- the coordinates of `r` that belong to the basis `I`
  let b (l : {l // BP.emb r l ∈ I}) : K := BP.emb r l
  have hb : range b = I := by
    ext z
    constructor
    · rintro ⟨l, rfl⟩
      exact l.2
    · intro hz
      obtain ⟨l, rfl⟩ := hI₀.subset hz
      exact ⟨⟨l, hz⟩, rfl⟩
  let a : (Fin 2 × Fin n) ⊕ {l // BP.emb r l ∈ I} → K := Sum.elim (BP.tup ![p, x]) b
  let a' : (Fin 2 × Fin n) ⊕ {l // BP.emb r l ∈ I} → K := Sum.elim (BP.tup ![y₀, y₁]) b
  have hra : range a = BP.crds {p, x} ∪ I := by
    rw [Sum.elim_range, range_tup, hb, Matrix.range_cons_cons_empty]
  have hra' : range a' = BP.crds {y₀, y₁} ∪ I := by
    rw [Sum.elim_range, range_tup, hb, Matrix.range_cons_cons_empty]
  have hIf : I.Finite := (finite_range _).subset hI₀.subset
  have ha (i) : a i ∈ E' := by
    rcases i with ⟨i, l⟩ | l
    · fin_cases i
      exacts [hp l, hx l]
    · exact hr l
  have ha' (i) : Near E' (a' i) (a i) := by
    rcases i with ⟨i, l⟩ | l
    · fin_cases i
      exacts [hy₀ l, hy₁ l]
    · exact Near.refl _
  have hid : ideal BP.E a' = ideal BP.E a := by
    refine ideal_eq_of_near hE ha ha' ?_
    have h₁ : (fcl K).rk BP.E (range a') ≤ BP.dim * 3 := by
      rw [hra', hc.rk_union (finite_crds (toFinite _)) hIf]
      have h₂ := (rk_crds_le_ncard (BP := BP) (E' := BP.E) le_rfl (toFinite {y₀, y₁})).trans
        (Nat.mul_le_mul_left _ ((ncard_insert_le y₀ {y₁}).trans (by simp) : _ ≤ 2))
      have h₃ : (fcl K).rk (BP.E ∪ BP.crds {y₀, y₁}) I ≤ BP.dim :=
        (hc.rk_anti hIf (subset_union_left.trans ((fcl K).le_closure _))).trans
          ((hc.rk_mono (finite_range _) ((hI₀.subset.trans subset_union_right).trans
            ((fcl K).le_closure _))).trans (rk_emb_le le_rfl r))
      omega
    refine h₁.trans (hrk.trans (hc.rk_mono (finite_range a) ?_))
    have h₄ : BP.crds {p, x, r} = BP.crds {p, x} ∪ range (BP.emb r) := by
      rw [← crds_singleton, ← crds_union, insert_union, singleton_union]
    rw [h₄, hra]
    refine union_subset ?_ (hI₀.subset_closure.trans ((fcl K).monotone ?_))
    · exact (subset_union_left.trans subset_union_right).trans ((fcl K).le_closure _)
    · exact union_subset_union_right _ subset_union_right
  have hrs (i) : BP.tup ![r, s] i ∈ E' := by
    obtain ⟨i, l⟩ := i
    fin_cases i
    exacts [hr l, hs l]
  obtain ⟨c, hc', hcid⟩ := exists_near_lift hE hE' ha hrs ha' hid.ge
  -- the new point is given by elements of `M`
  let j (q : (Fin 2 ⊕ Fin 2) × Fin n) :
      ((Fin 2 × Fin n) ⊕ {l // BP.emb r l ∈ I}) ⊕ (Fin 2 × Fin n) :=
    Sum.elim (fun i => .inl (.inl (i, q.2))) (fun i => .inr (i, q.2)) q.1
  have hj : Sum.elim a (BP.tup ![r, s]) ∘ j = BP.tup (Sum.elim ![p, x] ![r, s]) := by
    funext q
    obtain ⟨i | i, l⟩ := q <;> rfl
  have ht (i) : (Sum.elim ![p, x] ![r, s] : Fin 2 ⊕ Fin 2 → M) i ∈ BP.pts E' := by
    rcases i with i | i <;> fin_cases i
    exacts [hp, hx, hr, hs]
  obtain ⟨t, ht₁, ht₂⟩ := exists_tup_eq_of_near le_rfl hE ht (z := Sum.elim a' c ∘ j) (fun q => by
      rw [← hj]
      obtain ⟨i | i, l⟩ := q
      exacts [ha' (.inl (i, l)), hc' (i, l)]) (hj ▸ ideal_comp_le hcid j)
  have h₀ : t (.inl 0) = y₀ := BP.injective (funext fun l => congrFun ht₁ (.inl 0, l))
  have h₁ : t (.inl 1) = y₁ := BP.injective (funext fun l => congrFun ht₁ (.inl 1, l))
  have h₂ (l) : BP.emb (t (.inr 0)) l = c (0, l) := congrFun ht₁ (.inr 0, l)
  have h₃ (l) : BP.emb (t (.inr 1)) l = c (1, l) := congrFun ht₁ (.inr 1, l)
  refine ⟨t (.inr 0), t (.inr 1), fun l => h₂ l ▸ hc' (0, l), fun l => h₃ l ▸ hc' (1, l), ?_, I,
    hI₀.subset, fun z hz => ?_, hI₀.subset_closure⟩
  · have h := (ht₂ ∅ {t | ((t (.inl 0), t (.inl 1)), (t (.inr 0), t (.inr 1))) ∈ F.I}
      (empty_subset _) (F.definableOver_mem (by fun_prop))).2 hI
    rw [← h₀, ← h₁]
    exact h
  · -- the coordinates in `I` are not changed
    obtain ⟨l, rfl⟩ := hI₀.subset hz
    refine ⟨l, (h₂ l).trans ?_⟩
    have h := hcid (show MvPolynomial.X (.inr (0, l)) - MvPolynomial.X (.inl (.inr ⟨l, hz⟩)) ∈
      ideal BP.E (Sum.elim a (BP.tup ![r, s])) by
        rw [mem_ideal, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
        exact sub_self _)
    rw [mem_ideal, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_X] at h
    exact sub_eq_zero.1 h

/-! ### Rank in `K` and independence in `M` -/

/-- If the coordinates of `m` have the largest possible rank over `D`, then `m` is not algebraic in
`M` over elements whose coordinates are algebraic over `D`. -/
theorem notMem_acl {D : Set K} (hD : (BP.E : Set K) ⊆ fcl K D) {A : Set M}
    (hA : BP.crds A ⊆ fcl K D) {m : M} (hm : BP.dim ≤ (fcl K).rk D (range (BP.emb m))) :
    m ∉ L'.acl M A := fun h => by
  have h₁ := crds_subset_of_subset_acl hD hA (singleton_subset_iff.2 h)
  rw [crds_singleton] at h₁
  rw [((isPregeometry_fcl K).rk_eq_zero_iff (finite_range _)).2 h₁] at hm
  exact hm.not_gt dim_pos

omit [IsAlgClosed K] in
/-- The rank of three elements of `M` of which the first two are generic, and the third one is
generic over them. -/
theorem rk_triple {D : Set K} (hD : (BP.E : Set K) ⊆ fcl K D) {x y r : M}
    (hxy : BP.crds {x, y} ⊆ fcl K D) (h : BP.dim * 2 ≤ (fcl K).rk BP.E (BP.crds {x, y}))
    (hr : BP.dim ≤ (fcl K).rk D (range (BP.emb r))) :
    BP.dim * 3 ≤ (fcl K).rk BP.E (BP.crds {x, y, r}) := by
  have hc := isPregeometry_fcl K
  have h₁ : BP.crds {x, y, r} = BP.crds {x, y} ∪ range (BP.emb r) := by
    rw [← crds_singleton, ← crds_union, insert_union, singleton_union]
  rw [h₁, hc.rk_union (finite_crds (toFinite _)) (finite_range _)]
  have h₂ := hc.rk_anti (finite_range (BP.emb r)) (union_subset hD hxy)
  omega

/-- Let the curve with the parameter `(r, s)` contain the point `(p, x)`, where `p`, `x` and `r` are
generic and independent. Let `a` and `b` be generic and independent over `p` and `x`. Then `(r, s)`
is generic, and the rank of `(a, b, r, s)` is at least three times the dimension of `M`. -/
theorem rk_curve_point (hE : BP.E ≤ E') {p x r s a b : M} (hp : p ∈ BP.pts E')
    (hx : x ∈ BP.pts E') (hI : ((p, x), (r, s)) ∈ F.I)
    (h : BP.dim * 3 ≤ (fcl K).rk BP.E (BP.crds {p, x, r}))
    (hab : BP.dim * 2 ≤ (fcl K).rk E' (BP.crds {a, b})) :
    BP.dim * 2 ≤ (fcl K).rk BP.E (BP.crds {r, s}) ∧
      BP.dim * 3 ≤ (fcl K).rk BP.E (BP.crds {a, b, r, s}) := by
  have hK := isPregeometry_fcl K
  have hc := BP.sm.isPregeometry_acl
  have hself := (fcl K).le_closure (E' : Set K)
  have hfin (T : Set M) (hT : T.Finite) := finite_crds (BP := BP) hT
  have h₁ : BP.dim * 2 ≤ (fcl K).rk BP.E (BP.crds {r, s}) := by
    have h₂ : (fcl K).rk BP.E (BP.crds {p, x, r}) ≤ (fcl K).rk BP.E (BP.crds ({r, s} ∪ {p})) := by
      refine hK.rk_mono (hfin _ (toFinite _)) ?_
      refine crds_subset_of_subset_acl (A := {r, s} ∪ {p})
        (subset_union_left.trans ((fcl K).le_closure _))
        (subset_union_right.trans ((fcl K).le_closure _)) ?_
      rintro z (rfl | rfl | rfl)
      · exact (L'.acl M).le_closure _ (by simp)
      · refine (L'.acl M).monotone ?_ (F.y_mem_acl hI)
        rintro z (rfl | rfl | rfl) <;> simp
      · exact (L'.acl M).le_closure _ (by simp)
    rw [crds_union, hK.rk_union (hfin _ (toFinite _)) (hfin _ (toFinite _))] at h₂
    have h₃ : (fcl K).rk (BP.E ∪ BP.crds {r, s}) (BP.crds {p}) ≤ BP.dim := by
      rw [crds_singleton]
      exact (hK.rk_anti (finite_range _) (subset_union_left.trans ((fcl K).le_closure _))).trans
        (rk_emb_le le_rfl p)
    omega
  refine ⟨h₁, ?_⟩
  have h₂ := hK.rk_add_rk_comm (A := (E' : Set K)) (hfin {a, b} (toFinite _))
    (hfin {r, s} (toFinite _))
  have h₃ : (fcl K).rk E' (BP.crds {r, s}) ≤ BP.dim := by
    refine (rk_crds_le hE (A := {p, x}) ?_ (toFinite _)).trans ?_
    · rintro z (rfl | rfl) <;> assumption
    · refine (Nat.mul_le_mul_left _ (hc.rk_pair_le_one ?_)).trans (mul_one _).le
      refine (L'.acl M).monotone ?_ (F.snd_mem_acl hI)
      rintro z (rfl | rfl | rfl) <;> simp
  have h₄ : (fcl K).rk (E' ∪ BP.crds {r, s}) (BP.crds {a, b}) ≤
      (fcl K).rk (BP.E ∪ BP.crds {r, s}) (BP.crds {a, b}) :=
    hK.rk_anti (hfin _ (toFinite _)) ((union_subset_union_left _ hE).trans ((fcl K).le_closure _))
  have h₅ : ({a, b, r, s} : Set M) = {r, s} ∪ {a, b} := by
    ext z
    simp only [mem_insert_iff, mem_singleton_iff, mem_union]
    tauto
  rw [h₅, crds_union, hK.rk_union (hfin _ (toFinite _)) (hfin _ (toFinite _))]
  omega

/-! ### The counting lemma -/

/-- **The counting lemma.** Let `F` be an excellent family in `M`, let `A` be a small subset of `M`
with `p ∈ A`, and let `X` be a set of triples that is definable over `A` in `M` such that for
`(y₀, y₁, y₂) ∈ X` each of `y₁` and `y₂` is algebraic over `A`, `y₀` and the other one. Suppose that
for every small field `E'` there are points `(y₀, y₁, y₂) ∈ X` infinitely near to `(p, x₁, x₂)` over
`E'` such that `(y₀, y₁)` is generic over `E'`, that `(p, x₁)` and `(p, x₂)` are generic, and that
`x₁` is not algebraic over `A`. Then `x₂` is algebraic over `A` and `x₁`. -/
theorem mem_acl_of_count (F : ExcellentFamily L' M) {A : Set M} (hA : #A < κ) {p x₁ x₂ : M}
    (hp : p ∈ A) {X : Set (M × (M × M))} (hX : L'.IsDefinableSetOver A X)
    (h₁ : ∀ y₀ y₁ y₂, (y₀, (y₁, y₂)) ∈ X →
      y₂ ∈ L'.acl M (A ∪ {y₀, y₁}) ∧ y₁ ∈ L'.acl M (A ∪ {y₀, y₂}))
    (h₂ : ∀ E' : Subfield K, BP.E ≤ E' → #E' < κ → IsAlgClosed E' → A ⊆ BP.pts E' →
      x₁ ∈ BP.pts E' → x₂ ∈ BP.pts E' → ∃ y₀ y₁ y₂, (y₀, (y₁, y₂)) ∈ X ∧ BP.NearM E' y₀ p ∧
        BP.NearM E' y₁ x₁ ∧ BP.NearM E' y₂ x₂ ∧ BP.dim * 2 ≤ (fcl K).rk E' (BP.crds {y₀, y₁}))
    (h₃ : BP.dim * 2 ≤ (fcl K).rk BP.E (BP.crds {p, x₁}))
    (h₃' : BP.dim * 2 ≤ (fcl K).rk BP.E (BP.crds {p, x₂})) (h₄ : x₁ ∉ L'.acl M A) :
    x₂ ∈ L'.acl M (insert x₁ A) := by
  by_contra h₅
  have hM := BP.sm
  have hc := hM.isPregeometry_acl
  have hK := isPregeometry_fcl K
  have hκ := BP.aleph0_lt
  have hle := fun S : Set M => (L'.acl M).le_closure S
  have hsmall : ∀ F : Set M, F.Finite → #(A ∪ F : Set M) < κ := fun F hF =>
    (mk_union_le _ _).trans_lt (add_lt_of_lt hκ.le hA (hF.mk_lt_aleph0.trans hκ))
  have hA' : ∀ F : Set M, F.Finite → L'.acl M (A ∪ F) ≠ Set.univ := fun F hF =>
    BP.acl_ne_univ _ (hsmall F hF)
  -- a small algebraically closed field `C D` that contains `E` and a given small set `D`
  let C (D : Set K) : Subfield K := fclSubfield K (BP.E ∪ D)
  have hC₁ (D : Set K) : (BP.E : Set K) ⊆ (C D : Set K) :=
    subset_union_left.trans ((fcl K).le_closure (BP.E ∪ D))
  have hC₂ (D : Set K) : D ⊆ (C D : Set K) :=
    subset_union_right.trans ((fcl K).le_closure (BP.E ∪ D))
  have hC₃ (D : Set K) (hD : #D < κ) : #(C D) < κ :=
    mk_fclSubfield_lt hκ ((mk_union_le _ _).trans_lt (add_lt_of_lt hκ.le BP.mk_E_lt hD))
  have hC₄ {S T : Set M} (h : S ⊆ T) : BP.crds S ⊆ (C (BP.crds T) : Set K) :=
    (crds_mono h).trans (hC₂ _)
  have hC₆ {S T : Set M} (h : S ⊆ T) : (C (BP.crds S) : Set K) ⊆ (C (BP.crds T) : Set K) :=
    (fcl K).monotone (union_subset_union_right _ (crds_mono h))
  have hC₅ {S T : Set M} (h : S ⊆ T) : S ⊆ BP.pts (C (BP.crds T)) := crds_subset_iff.1 (hC₄ h)
  have hself (D : Subfield K) : (D : Set K) ⊆ fcl K D := (fcl K).le_closure _
  -- two generic elements `r₁`, `r₂`, and curves with parameters `(r₁, s₁)`, `(r₂, s₂)` that contain
  -- `(p, x₁)` and `(p, x₂)`
  set B : Set M := A ∪ {x₁, x₂} with hB
  have hAB : A ⊆ B := subset_union_left
  have hpB : p ∈ B := hAB hp
  have hx₁B : x₁ ∈ B := .inr (.inl rfl)
  have hx₂B : x₂ ∈ B := .inr (.inr rfl)
  have hBκ : #B < κ := hsmall _ (toFinite _)
  have hBκ' (T : Set M) (hT : T.Finite) : #(B ∪ T : Set M) < κ :=
    (mk_union_le _ _).trans_lt (add_lt_of_lt hκ.le hBκ (hT.mk_lt_aleph0.trans hκ))
  obtain ⟨r₁, hr₁⟩ := exists_rk_emb_eq (hC₁ (BP.crds B)) (hC₃ _ (mk_crds_lt hBκ))
  obtain ⟨r₂, hr₂⟩ := exists_rk_emb_eq (hC₁ (BP.crds (B ∪ {r₁})))
    (hC₃ _ (mk_crds_lt (hBκ' _ (toFinite _))))
  have hr₁B : r₁ ∉ L'.acl M B :=
    notMem_acl ((hC₁ _).trans (hself _)) ((hC₄ le_rfl).trans (hself _)) hr₁.ge
  have hr₂B : r₂ ∉ L'.acl M (B ∪ {r₁}) :=
    notMem_acl ((hC₁ _).trans (hself _)) ((hC₄ le_rfl).trans (hself _)) hr₂.ge
  have hr₂' : BP.dim ≤ (fcl K).rk (C (BP.crds B)) (range (BP.emb r₂)) := by
    exact hr₂.ge.trans (hK.rk_anti (finite_range _) ((hC₆ subset_union_left).trans (hself _)))
  have hrk₃ {x r : M} (hx : x ∈ B) (h : BP.dim * 2 ≤ (fcl K).rk BP.E (BP.crds {p, x}))
      (hr : BP.dim ≤ (fcl K).rk (C (BP.crds B)) (range (BP.emb r))) :
      BP.dim * 3 ≤ (fcl K).rk BP.E (BP.crds {p, x, r}) :=
    rk_triple ((hC₁ _).trans (hself _)) ((hC₄ (by rintro z (rfl | rfl) <;> assumption)).trans
      (hself _)) h hr
  have hparam {x r : M} (hx : x ∈ B) (h : BP.dim * 2 ≤ (fcl K).rk BP.E (BP.crds {p, x}))
      (hr : BP.dim ≤ (fcl K).rk (C (BP.crds B)) (range (BP.emb r))) :
      ∃ s, ((p, x), (r, s)) ∈ F.I := by
    refine F.exists_mem hM (le_antisymm ?_ ?_)
    · refine (ClosureOperator.rk_le_ncard (toFinite _)).trans ?_
      exact (ncard_insert_le _ _).trans (Nat.succ_le_succ ((ncard_insert_le _ _).trans (by simp)))
    · refine Nat.le_of_mul_le_mul_left ((hrk₃ hx h hr).trans ?_) (dim_pos (BP := BP))
      exact rk_crds_le le_rfl (empty_subset _) (toFinite _)
  obtain ⟨s₁, hs₁⟩ := hparam hx₁B h₃ hr₁.ge
  obtain ⟨s₂, hs₂⟩ := hparam hx₂B h₃' hr₂'
  -- the pair of the parameters has rank four over `A`
  have hABp : A ∪ {p, x₁, x₂} ⊆ B := by
    rintro x (hx | rfl | rfl | rfl)
    exacts [.inl hx, hpB, hx₁B, hx₂B]
  have hx₂u : x₂ ∉ L'.acl M (A ∪ {r₁, s₁}) := by
    intro h
    have h₆ : x₂ ∈ L'.acl M (insert x₁ A ∪ {r₁}) := by
      refine mem_closure_trans ?_ h
      rintro x (hx | rfl | rfl)
      · exact hle _ (by simp [hx])
      · exact hle _ (by simp)
      · refine (L'.acl M).monotone ?_ (F.snd_mem_acl hs₁)
        rintro x (rfl | rfl | rfl) <;> simp [*]
    refine hr₁B ((L'.acl M).monotone ?_ (hc.hasSteinitzExchange _ ⟨h₆, h₅⟩))
    rintro x ((rfl | hx) | rfl)
    exacts [hx₁B, .inl hx, hx₂B]
  obtain ⟨hrk₁, hrk₂⟩ := ExcellentFamily.rk_params (u := ((r₁, s₁), (r₂, s₂)))
    (y := (p, (x₁, x₂))) hM hA' hs₁ hs₂ (hc.one_le_rk (toFinite _) fun h => h₄ (h (.inr rfl)))
    (fun h => hr₁B ((L'.acl M).monotone hABp h))
    (fun h => hr₂B ((L'.acl M).monotone (union_subset_union_left _ hABp) h))
    (hc.one_le_rk (toFinite _) fun h => hx₂u (h (.inr rfl)))
  -- the rank of `(r₁, r₂)` over the coordinates of the elements of `B`
  set EB : Subfield K := C (BP.crds B) with hEB
  have hr₁₂ : BP.dim * 2 ≤ (fcl K).rk EB (range (BP.emb r₁) ∪ range (BP.emb r₂)) := by
    rw [hK.rk_union (finite_range _) (finite_range _)]
    have h : (fcl K).rk (C (BP.crds (B ∪ {r₁}))) (range (BP.emb r₂)) ≤
        (fcl K).rk (EB ∪ range (BP.emb r₁)) (range (BP.emb r₂)) := by
      refine hK.rk_anti (finite_range _) (Subset.trans (union_subset (hC₆ subset_union_left) ?_)
        (hself _))
      rw [← crds_singleton]
      exact hC₄ subset_union_right
    omega
  -- the finite set `S` of the points of `X` on the two curves does not contain `(p, x₁, x₂)`
  set S := F.meet X ((r₁, s₁), (r₂, s₂)) with hSdef
  have hS : S.Finite := ExcellentFamily.finite_meet hM hA' hX h₁ hrk₁ hrk₂
  have hpA : ∀ x, (L'.acl M).rk A {p, x} ≤ 1 := fun x => by
    rw [pair_comm]
    exact hc.rk_pair_le_one (hle _ (by simp [hp]))
  have hxS : (p, (x₁, x₂)) ∉ S := fun h => by
    have := (ExcellentFamily.of_mem_meet hM h₁ hrk₁ hrk₂ h).2.1
    have := hpA x₁
    dsimp only at *
    omega
  -- a small field `E'` that contains all coordinates
  set E' : Subfield K := C (BP.crds (B ∪ {r₁, r₂})) with hE'def
  have hE'κ : #E' < κ := hC₃ _ (mk_crds_lt (hBκ' _ (toFinite _)))
  have hEE' : BP.E ≤ E' := hC₁ _
  have hpts {x : M} (hx : x ∈ L'.acl M (B ∪ {r₁, r₂})) : x ∈ BP.pts E' :=
    mem_pts_of_mem_acl hEE' (hC₅ le_rfl) hx
  have hBE' : B ⊆ BP.pts E' := fun x hx => hpts (hle _ (.inl hx))
  have hr₁E' : r₁ ∈ BP.pts E' := hpts (hle _ (by simp))
  have hr₂E' : r₂ ∈ BP.pts E' := hpts (hle _ (by simp))
  have hs₁E' : s₁ ∈ BP.pts E' := by
    refine hpts ((L'.acl M).monotone ?_ (F.snd_mem_acl hs₁))
    rintro x (rfl | rfl | rfl)
    exacts [.inl hpB, .inl hx₁B, by simp]
  have hs₂E' : s₂ ∈ BP.pts E' := by
    refine hpts ((L'.acl M).monotone ?_ (F.snd_mem_acl hs₂))
    rintro x (rfl | rfl | rfl)
    exacts [.inl hpB, .inl hx₂B, by simp]
  have hSE' (w) (hw : w ∈ S) : w.1 ∈ BP.pts E' ∧ w.2.1 ∈ BP.pts E' ∧ w.2.2 ∈ BP.pts E' := by
    have h₆ := (ExcellentFamily.of_mem_meet hM h₁ hrk₁ hrk₂ hw).1
    have h₇ : A ∪ ({r₁, s₁} ∪ {r₂, s₂}) ⊆ BP.pts E' := by
      rintro x (hx | (rfl | rfl) | rfl | rfl)
      exacts [hBE' (hAB hx), hr₁E', hs₁E', hr₂E', hs₂E']
    exact ⟨mem_pts_of_mem_acl hEE' h₇ (h₆ (by simp)), mem_pts_of_mem_acl hEE' h₇ (h₆ (by simp)),
      mem_pts_of_mem_acl hEE' h₇ (h₆ (by simp))⟩
  -- a generic point `y` of `X` near `(p, x₁, x₂)`, and curves through its projections
  obtain ⟨y₀, y₁, y₂, hyX, hy₀, hy₁, hy₂, hyr⟩ := h₂ E' hEE' hE'κ inferInstance (hAB.trans hBE')
    (hBE' hx₁B) (hBE' hx₂B)
  have htop := coarse_ne_top BP.isMonster.isSaturated hκ.le hE'κ
  obtain ⟨r₁', s₁', hr₁', hs₁', hI₁, I₁, hI₁r, hI₁r', hI₁c⟩ := exists_param_near hEE' htop hs₁
    (hBE' hpB) (hBE' hx₁B) hr₁E' hs₁E' (hrk₃ hx₁B h₃ hr₁.ge) hy₀ hy₁
  obtain ⟨r₂', s₂', hr₂'', hs₂', hI₂, I₂, hI₂r, hI₂r', hI₂c⟩ := exists_param_near hEE' htop hs₂
    (hBE' hpB) (hBE' hx₂B) hr₂E' hs₂E' (hrk₃ hx₂B h₃' hr₂') hy₀ hy₂
  -- the pair of these parameters has rank four over `A` as well
  have hI₁f : I₁.Finite := (finite_range _).subset hI₁r
  have hI₂f : I₂.Finite := (finite_range _).subset hI₂r
  have hyf : ({y₀, y₁, y₂} : Set M).Finite := toFinite _
  set EA : Subfield K := C (BP.crds A) with hEA
  have hEAE' : (EA : Set K) ⊆ E' := hC₆ (hAB.trans subset_union_left)
  have hyA : (L'.acl M).rk A {y₀, y₁} = 2 := by
    refine le_antisymm ((L'.acl M).rk_pair_le_two A _ _) ?_
    refine Nat.le_of_mul_le_mul_left ((hyr.trans ?_).trans (rk_crds_le (E' := EA) (hC₁ _)
      (hC₅ le_rfl) (toFinite _))) (dim_pos (BP := BP))
    exact hK.rk_anti (finite_crds (toFinite _)) (hEAE'.trans (hself _))
  have hyI : BP.dim * 2 ≤ (fcl K).rk (EA ∪ BP.crds {y₀, y₁, y₂}) (I₁ ∪ I₂) := by
    have h₆ := hK.rk_add_rk_comm (A := (EA : Set K)) (hI₁f.union hI₂f) (finite_crds (BP := BP) hyf)
    have h₇ : BP.dim * 2 ≤ (fcl K).rk EA (I₁ ∪ I₂) := by
      refine (hr₁₂.trans (hK.rk_mono (hI₁f.union hI₂f) (union_subset ?_ ?_))).trans
        (hK.rk_anti (hI₁f.union hI₂f) ((hC₆ hAB).trans (hself _)))
      · exact hI₁c.trans ((fcl K).monotone (union_subset_union (hC₁ _) subset_union_left))
      · exact hI₂c.trans ((fcl K).monotone (union_subset_union (hC₁ _) subset_union_right))
    have h₈ : BP.dim * 2 ≤ (fcl K).rk (EA ∪ (I₁ ∪ I₂)) (BP.crds {y₀, y₁, y₂}) := by
      refine (hyr.trans (hK.rk_anti (finite_crds (toFinite _)) (Subset.trans (union_subset hEAE'
        (union_subset (hI₁r.trans ?_) (hI₂r.trans ?_))) (hself _)))).trans
          (hK.rk_mono (finite_crds hyf) ((crds_mono ?_).trans (subset_union_right.trans
            ((fcl K).le_closure _))))
      · rintro _ ⟨l, rfl⟩
        exact hr₁E' l
      · rintro _ ⟨l, rfl⟩
        exact hr₂E' l
      · rintro x (rfl | rfl) <;> simp
    have h₉ : (fcl K).rk EA (BP.crds {y₀, y₁, y₂}) ≤ BP.dim * 2 := by
      refine (rk_crds_le (E' := EA) (hC₁ _) (hC₅ le_rfl) hyf).trans (Nat.mul_le_mul_left _ ?_)
      rw [← hyA]
      refine hc.rk_mono (toFinite _) ?_
      rintro x (rfl | rfl | rfl)
      exacts [hle _ (by simp), hle _ (by simp), (h₁ _ _ _ hyX).1]
    omega
  have hyr' : 2 ≤ (L'.acl M).rk (A ∪ {y₀, y₁, y₂}) {r₁', r₂'} := by
    refine Nat.le_of_mul_le_mul_left (hyI.trans (le_trans ?_ (rk_crds_le'
      (D := EA ∪ BP.crds {y₀, y₁, y₂}) ?_ ?_ (toFinite _)))) (dim_pos (BP := BP))
    · refine hK.rk_mono (finite_crds (toFinite _)) (Subset.trans ?_
        (subset_union_right.trans ((fcl K).le_closure _)))
      rw [crds_insert, crds_singleton]
      exact union_subset_union hI₁r' hI₂r'
    · exact (hC₁ _).trans (subset_union_left.trans ((fcl K).le_closure _))
    · rw [crds_union]
      exact Subset.trans (union_subset_union_left _ (hC₄ le_rfl)) ((fcl K).le_closure _)
  have hr₁y : r₁' ∉ L'.acl M (A ∪ {y₀, y₁, y₂}) := fun h => by
    rw [pair_comm r₁' r₂'] at hyr'
    exact absurd (hyr'.trans (hc.rk_pair_le_one
      ((L'.acl M).monotone (subset_union_left (t := {r₂'})) h))) (by norm_num)
  have hr₂y : r₂' ∉ L'.acl M (A ∪ {y₀, y₁, y₂} ∪ {r₁'}) := fun h =>
    absurd (hyr'.trans (hc.rk_pair_le_one h)) (by norm_num)
  have hyu : 1 ≤ (L'.acl M).rk (A ∪ {r₁', s₁'}) {y₀, y₂} := by
    have h₆ := hc.rk_add_rk_comm (A := A) (S := {y₀, y₁}) (T := {r₁', s₁'}) (toFinite _)
      (toFinite _)
    have h₇ : 1 ≤ (L'.acl M).rk (A ∪ {y₀, y₁}) {r₁', s₁'} :=
      hc.one_le_rk (toFinite _) fun h => hr₁y ((L'.acl M).monotone
        (union_subset_union_right _ (by rintro x (rfl | rfl) <;> simp)) (h (.inl rfl)))
    have h₈ := (L'.acl M).rk_pair_le_two A r₁' s₁'
    have h₉ : (L'.acl M).rk (A ∪ {r₁', s₁'}) {y₀, y₁} ≤
        (L'.acl M).rk (A ∪ {r₁', s₁'}) {y₀, y₂} := by
      refine hc.rk_mono (toFinite _) ?_
      rintro x (rfl | rfl)
      · exact hle _ (by simp)
      · exact (L'.acl M).monotone (union_subset_union_left _ subset_union_left) (h₁ _ _ _ hyX).2
    omega
  obtain ⟨hrk₃', hrk₄'⟩ := ExcellentFamily.rk_params (u := ((r₁', s₁'), (r₂', s₂')))
    (y := (y₀, (y₁, y₂))) hM hA' hI₁ hI₂ (by dsimp only; omega) hr₁y hr₂y hyu
  -- so there are not more points of `X` on these curves than elements of `S`
  have hle₁ : (F.meet X ((r₁', s₁'), (r₂', s₂'))).encard ≤ (S.ncard : ℕ) :=
    ExcellentFamily.encard_meet_le hM hX hrk₁ hrk₂ hrk₃' hrk₄' hS.cast_ncard_eq.symm.le
  -- but there is one point near every element of `S`, and the point `y`
  have hf : ∀ t ∈ insert (p, (x₁, x₂)) S, ∃ y ∈ F.meet X ((r₁', s₁'), (r₂', s₂')),
      BP.NearM E' y.1 t.1 ∧ BP.NearM E' y.2.1 t.2.1 ∧ BP.NearM E' y.2.2 t.2.2 := by
    rintro t (rfl | ht)
    · exact ⟨(y₀, (y₁, y₂)), ⟨hyX, hI₁, hI₂⟩, hy₀, hy₁, hy₂⟩
    · -- the point `t` is generic over the coordinates of the elements of `B`
      obtain ⟨ht₁, ht₂, ht₃⟩ := ExcellentFamily.of_mem_meet hM h₁ hrk₁ hrk₂ ht
      have hacl {x a r s : M} (hI : ((p, x), (r, s)) ∈ F.I) (hI' : ((t.1, a), (r, s)) ∈ F.I)
          (hr : (L'.acl M).rk A {t.1, a} = 2) (hx : x ∈ B) : r ∈ L'.acl M (B ∪ {t.1, a}) := by
        refine (L'.acl M).monotone (union_subset_union_left _ ?_)
          (F.params_subset_acl hM hI hI' (fun h₆ => ?_) (.inl rfl))
        · rintro z (rfl | rfl) <;> assumption
        · have := hc.rk_mono (A := A) (T := {p, x}) (toFinite _)
            (h₆.trans ((L'.acl M).monotone subset_union_right))
          have := hpA x
          dsimp only at *
          omega
      have hgen {a : M} (h₆ : r₁ ∈ L'.acl M (B ∪ {t.1, a})) (h₇ : r₂ ∈ L'.acl M (B ∪ {t.1, a})) :
          BP.dim * 2 ≤ (fcl K).rk EB (BP.crds {t.1, a}) := by
        refine hr₁₂.trans (hK.rk_mono (finite_crds (toFinite _)) ?_)
        rw [← crds_singleton, ← crds_singleton, ← crds_union]
        refine crds_subset_of_subset_acl (A := B ∪ {t.1, a}) ((hC₁ _).trans
          (subset_union_left.trans ((fcl K).le_closure _))) ?_ ?_
        · rw [crds_union]
          exact Subset.trans (union_subset_union_left _ (hC₄ le_rfl)) ((fcl K).le_closure _)
        · rintro z (rfl | rfl) <;> assumption
      have h₆ := hacl hs₁ ht.2.1 ht₂ hx₁B
      have h₇ := hacl hs₂ ht.2.2 ht₃ hx₂B
      obtain ⟨h₈, h₉⟩ := h₁ _ _ _ ht.1
      have h₁₀ : BP.dim * 2 ≤ (fcl K).rk EB (BP.crds {t.1, t.2.1}) := by
        refine hgen h₆ (mem_closure_trans ?_ h₇)
        rintro z (hz | rfl | rfl)
        exacts [hle _ (.inl hz), hle _ (by simp),
          (L'.acl M).monotone (union_subset_union_left _ hAB) h₈]
      have h₁₁ : BP.dim * 2 ≤ (fcl K).rk EB (BP.crds {t.1, t.2.2}) := by
        refine hgen (mem_closure_trans ?_ h₆) h₇
        rintro z (hz | rfl | rfl)
        exacts [hle _ (.inl hz), hle _ (by simp),
          (L'.acl M).monotone (union_subset_union_left _ hAB) h₉]
      obtain ⟨h₁₂, h₁₃⟩ := rk_curve_point (hC₁ (BP.crds B)) (hC₅ le_rfl hpB) (hC₅ le_rfl hx₁B) hs₁
        (hrk₃ hx₁B h₃ hr₁.ge) h₁₀
      obtain ⟨h₁₄, h₁₅⟩ := rk_curve_point (hC₁ (BP.crds B)) (hC₅ le_rfl hpB) (hC₅ le_rfl hx₂B) hs₂
        (hrk₃ hx₂B h₃' hr₂') h₁₁
      obtain ⟨a₁, a₂, a₃⟩ := hSE' t ht
      have hanti {T : Set M} (hT : T.Finite) (D : Set K) (hD : D ⊆ EB) :
          (fcl K).rk EB (BP.crds T) ≤ (fcl K).rk D (BP.crds T) :=
        hK.rk_anti (finite_crds hT) (hD.trans (hself _))
      obtain ⟨w, hw, hw'⟩ := exists_mem_meet_near (F := F) (E₀ := EA) (w := ![t.1, t.2.1, t.2.2])
        (u := ![r₁, s₁, r₂, s₂]) (u' := ![r₁', s₁', r₂', s₂']) (hC₁ _) hEAE' hE'κ hX (hC₅ le_rfl)
        (by intro i; fin_cases i; exacts [a₁, a₂, a₃])
        (by intro i; fin_cases i; exacts [hr₁E', hs₁E', hr₂E', hs₂E']) ht hSE'
        (h₁₀.trans ((hanti (toFinite _) _ (hC₆ hAB)).trans (hK.rk_mono (finite_crds (toFinite _))
          ((crds_mono (by rintro z (rfl | rfl) <;> simp)).trans (subset_union_right.trans
            ((fcl K).le_closure _))))))
        h₁₃ h₁₅ (h₁₀.trans (hanti (toFinite _) _ (hC₁ _)))
        (h₁₁.trans (hanti (toFinite _) _ (hC₁ _))) h₁₂ h₁₄
        (by intro i; fin_cases i; exacts [hr₁', hs₁', hr₂'', hs₂'])
      exact ⟨_, hw', hw 0, hw 1, hw 2⟩
  choose! f hf hfU using hf
  have hle₂ : (insert (p, (x₁, x₂)) S).encard ≤
      (F.meet X ((r₁', s₁'), (r₂', s₂'))).encard := by
    refine encard_le_encard_of_injOn (f := f) (fun t ht => hf t ht) fun t ht t' ht' h => ?_
    have hE'' : ∀ t ∈ insert (p, (x₁, x₂)) S,
        t.1 ∈ BP.pts E' ∧ t.2.1 ∈ BP.pts E' ∧ t.2.2 ∈ BP.pts E' := by
      rintro t (rfl | ht)
      exacts [⟨hBE' hpB, hBE' hx₁B, hBE' hx₂B⟩, hSE' t ht]
    obtain ⟨a₁, a₂, a₃⟩ := hfU t ht
    obtain ⟨b₁, b₂, b₃⟩ := hfU t' ht'
    obtain ⟨c₁, c₂, c₃⟩ := hE'' t ht
    obtain ⟨d₁, d₂, d₃⟩ := hE'' t' ht'
    rw [← h] at b₁ b₂ b₃
    exact Prod.ext ((a₁.symm.trans b₁).eq c₁ d₁)
      (Prod.ext ((a₂.symm.trans b₂).eq c₂ d₂) ((a₃.symm.trans b₃).eq c₃ d₃))
  rw [encard_insert_of_notMem hxS, ← hS.cast_ncard_eq] at hle₂
  have h₆ : ((S.ncard + 1 : ℕ) : ℕ∞) ≤ (S.ncard : ℕ) := by
    exact_mod_cast hle₂.trans hle₁
  exact absurd (by exact_mod_cast h₆) (Nat.not_succ_le_self S.ncard)

end BigPair

end P0021
