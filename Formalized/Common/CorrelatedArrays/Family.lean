module

public import Formalized.Common.CorrelatedArrays.Expr
public import Formalized.Common.CorrelatedArrays.Meagre
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.Topology.Baire.BaireMeasurableMap
public import TauCeti.Topology.Baire.KuratowskiUlam
public import TauCeti.Topology.Baire.Mycielski

/-!
# A Cantor set of points, and the values of expressions

Let countably many binary Borel operations on sets of natural numbers be given. We choose a sequence
of rows `t 0, t 1, …` and a Cantor set of points, in the sense of
`Formalized.Common.CorrelatedArrays.Meagre`. Then we consider the values of all expressions that are
built by the given operations from the codes of the arrays of these points. In every expression only
finitely many of the points occur.

The points can be chosen such that the following is true (`CorrelatedArrays.exists_points`).

* Let `i ≠ j` be two of the points, and let `c` and `d` be expressions such that the sum of the
  characteristic functions of their values, modulo two, has in every common row `s` of the arrays of
  `i` and `j` the value that the sum of these two rows has from some place on. Then `j` occurs in
  `c`, or `i` occurs in `d`.
* The set of the values of all expressions is a countable union of closed subsets of the Cantor
  space.

**The proof.** Consider two expressions in finitely many variables, such that the second variable
does not occur in the first expression, and the first variable does not occur in the second one. By
the main lemma, the relation that the values of these two expressions have a sum of this kind is
meagre. There are only countably many pairs of such expressions. Moreover, the value of an
expression is a Borel function of `t` and of the points, and so it is continuous on a comeagre set.
These are countably many conditions on `t` and on finitely many points, and each of them is true for
almost all `t` and points, in the sense of Baire category. By the theorem of Kuratowski and Ulam
there is one `t` such that all these conditions are true for almost all points. By Mycielski's
theorem there is a Cantor set of points such that all sequences of different points of this set
satisfy all these conditions (`CorrelatedArrays.exists_forall_of_eventually`).

Now the values of an expression in `n` variables, for all sequences of `n` different points of this
Cantor set, form a countable union of compact sets, because the value is a continuous function of
the sequence, and the set of these sequences is a countable union of compact sets.

The use of Mycielski's theorem in the place of a large generic extension and the argument on unions
of compact sets are also in E. Glazer, *PA standard systems from finite Cohen coordinates*, research
note (2026), for other sets of natural numbers.
-/

@[expose] public section

open Set Filter Topology

namespace CorrelatedArrays

/-! ### Sets of natural numbers as sequences of zeros and ones -/

open Classical in
/-- The sequence of zeros and ones that belongs to the set `A`: its entry at the place `n` is `1` if
and only if `n ∈ A`. -/
noncomputable def seq (A : Set ℕ) : ℕ → Bool := fun n => decide (n ∈ A)

@[simp]
theorem seq_eq_true {A : Set ℕ} {n : ℕ} : seq A n = true ↔ n ∈ A := by simp [seq]

@[simp]
theorem setOf_seq (A : Set ℕ) : {n | seq A n = true} = A := by simp

@[simp]
theorem seq_setOf (f : ℕ → Bool) : seq {n | f n = true} = f := by
  funext n
  simp [seq]

theorem seq_injective : Function.Injective seq := fun A B h => by rw [← setOf_seq A, h, setOf_seq]

theorem measurable_seq : Measurable seq := by
  classical
  refine measurable_pi_iff.2 fun n => ?_
  exact (measurable_from_top (f := fun p : Prop => decide p)).comp (measurable_set_mem n)

/-! ### The space of points is perfect -/

theorem shift_ne (m : ℕ) (x : ℕ → Bool) : shift m x ≠ x := by
  intro h
  have := congrFun h m
  simp [shift] at this

instance : PerfectSpace Point := by
  refine perfectSpace_iff_forall_not_isolated.2 fun x => ?_
  have h : Tendsto (fun m => ((shift m x.1, x.2) : Point)) atTop (𝓝[≠] x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun m h => shift_ne m x.1 (congrArg Prod.fst h)⟩
    exact (tendsto_shift x.1).prodMk_nhds tendsto_const_nhds
  exact h.neBot

theorem isMeagre_setOf_fst_eq : IsMeagre {y : Fin 2 → Point | (y 0).1 = (y 1).1} := by
  have hc : IsClosed {y : Fin 2 → Point | (y 0).1 = (y 1).1} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  refine IsNowhereDense.isMeagre (hc.isNowhereDense_iff.2 ?_)
  refine eq_empty_iff_forall_notMem.2 fun y hy => ?_
  have h : Tendsto (fun m => Function.update y 0 (shift m (y 0).1, (y 0).2)) atTop (𝓝 y) := by
    have h1 : Continuous fun x : ℕ → Bool => Function.update y 0 (x, (y 0).2) :=
      continuous_const.update 0 (continuous_id.prodMk continuous_const)
    have h2 := (h1.tendsto (y 0).1).comp (tendsto_shift (y 0).1)
    rwa [Prod.mk.eta, Function.update_eq_self] at h2
  obtain ⟨m, hm⟩ := (h.eventually (isOpen_interior.mem_nhds hy)).exists
  have h1 : (y 0).1 = (y 1).1 := interior_subset hy
  have h2 : shift m (y 0).1 = (y 1).1 := by simpa using interior_subset hm
  exact shift_ne m (y 0).1 (h2.trans h1.symm)

/-! ### Points that satisfy countably many generic conditions -/

/-- **Generic points.** Let countably many conditions `P j` on a sequence `t` of rows and on `n j`
points be given, and suppose that almost all `t` and points satisfy `P j`, in the sense of Baire
category. Then there is one sequence `t` and a Cantor set of points such that all sequences of
different points of this set satisfy all these conditions. The Cantor set is given by a continuous
function `g`, and its points have different first coordinates. -/
theorem exists_forall_of_eventually {J : Type} [Countable J] (n : J → ℕ)
    {P : ∀ j, (ℕ → ℕ → Bool) × (Fin (n j) → Point) → Prop}
    (hP : ∀ j, ∀ᶠ p in residual ((ℕ → ℕ → Bool) × (Fin (n j) → Point)), P j p) :
    ∃ (t : ℕ → ℕ → Bool) (g : (ℕ → Bool) → Point), Continuous g ∧
      (Function.Injective fun i => (g i).1) ∧
      ∀ j (a : Fin (n j) → ℕ → Bool), Function.Injective a → P j (t, g ∘ a) := by
  have h0 (j : J) : IsMeagre {p | ¬ P j p} := by
    have h : {p | P j p} ∈ residual ((ℕ → ℕ → Bool) × (Fin (n j) → Point)) := hP j
    simpa only [IsMeagre, compl_ofPred, not_not] using h
  have h1 := eventually_countable_forall.2 fun j => (h0 j).eventually_isMeagre_curry_left
  obtain ⟨t, ht⟩ := (dense_of_mem_residual h1).nonempty
  let dim : Option J → ℕ := fun o => o.elim 2 n
  let rel : ∀ o : Option J, {R : Set (Fin (dim o) → Point) // IsMeagre R} := fun o =>
    match o with
    | none => ⟨_, isMeagre_setOf_fst_eq⟩
    | some j => ⟨_, ht j⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (Option J)
  obtain ⟨g, hgc, hg, hgR⟩ := TauCeti.mycielski (X := Point) (fun m => dim (e m))
    (fun m => (rel (e m)).1) fun m => (rel (e m)).2
  have hgR (o : Option J) (a : Fin (dim o) → ℕ → Bool) (ha : Function.Injective a) :
      g ∘ a ∉ (rel o).1 := by
    obtain ⟨m, rfl⟩ := he o
    exact hgR m a ha
  refine ⟨t, g, hgc, fun i i' hii' => ?_, fun j a ha => not_not.1 (hgR (some j) a ha)⟩
  by_contra hne
  have hp : Function.Injective (![i, i'] : Fin 2 → ℕ → Bool) := fun k k' hk => by
    match k, k' with
    | 0, 0 => rfl
    | 1, 1 => rfl
    | 0, 1 => exact absurd hk hne
    | 1, 0 => exact absurd hk.symm hne
  exact hgR none ![i, i'] hp hii'

/-! ### The values of all expressions -/

variable {C : ℕ → Set (ℕ → Bool)}

/-- A finite set that contains two different elements `i` and `j` has an enumeration without
repetitions that begins with `i`, `j`. -/
theorem exists_enum {I : Type} [DecidableEq I] (S : Finset I) {i j : I} (hij : i ≠ j) :
    ∃ (n : ℕ) (a : Fin (n + 2) → I), Function.Injective a ∧ a 0 = i ∧ a 1 = j ∧
      ∀ x ∈ S, ∃ k, a k = x := by
  let S' := S \ {i, j}
  let e := S'.equivFin.symm
  have hmem (k : Fin S'.card) : (e k : I) ≠ i ∧ (e k : I) ≠ j := by
    have := (e k).2
    simp only [S', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at this
    exact this.2
  refine ⟨S'.card, Fin.cons i (Fin.cons j fun k => (e k : I)), ?_, rfl, rfl, fun x hx => ?_⟩
  · refine Fin.cons_injective_iff.2 ⟨?_, Fin.cons_injective_iff.2 ⟨?_, ?_⟩⟩
    · rintro ⟨k, hk⟩
      induction k using Fin.cases with
      | zero => exact hij hk.symm
      | succ k => exact (hmem k).1 hk
    · rintro ⟨k, hk⟩
      exact (hmem k).2 hk
    · exact Subtype.val_injective.comp e.injective
  · by_cases hxi : x = i
    · exact ⟨0, hxi.symm⟩
    by_cases hxj : x = j
    · exact ⟨1, hxj.symm⟩
    · have hx' : x ∈ S' := by simp [S', hx, hxi, hxj]
      exact ⟨(e.symm ⟨x, hx'⟩).succ.succ, by simp⟩

/-- In a row that two arrays have in common, the entries agree from some place on if the masks have
the same limit, and they are different from some place on otherwise. -/
theorem eventually_row_iff_row {t : ℕ → ℕ → Bool} {y y' : Point} {s : ℕ} (h : y.1 ∈ C s)
    (h' : y'.1 ∈ C s) : ∀ᶠ k in atTop,
      ((row C t y s k ↔ row C t y' s k) ↔ (y.2 s).lim = (y'.2 s).lim) := by
  filter_upwards [(y.2 s).eventually_val_eq, (y'.2 s).eventually_val_eq] with k hk hk'
  simp only [row, h, h', hk, hk', true_and]
  generalize t s k = a
  generalize (y.2 s).lim = b
  generalize (y'.2 s).lim = d
  cases a <;> cases b <;> cases d <;> simp

/-- The set of all sequences of `n` different elements of the Cantor space is a countable union of
closed sets. -/
theorem exists_iUnion_eq_setOf_injective (n : ℕ) : ∃ F : ℕ → Set (Fin n → ℕ → Bool),
    (∀ l, IsClosed (F l)) ∧ ⋃ l, F l = {a | Function.Injective a} := by
  have h : IsOpen {a : Fin n → ℕ → Bool | Function.Injective a} := by
    have h1 (i j : Fin n) : IsOpen {a : Fin n → ℕ → Bool | a i = a j → i = j} := by
      by_cases hij : i = j
      · simp [hij]
      · simpa [hij] using isOpen_ne_fun (continuous_apply i) (continuous_apply j)
    have h2 := isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => h1 i j
    refine (congrArg IsOpen (Set.ext fun a => ?_)).mp h2
    simp [Function.Injective]
  let := TopologicalSpace.metrizableSpaceMetric (Fin n → ℕ → Bool)
  obtain ⟨F, hF, -, hFU, -⟩ := h.exists_iUnion_isClosed
  exact ⟨F, hF, hFU⟩

open Classical in
/-- **A Cantor set of points.** Let countably many Borel functions of two sets of natural numbers be
given. Then there are rows `t`, and a Cantor set of points that is given by a continuous function
`g`, with the following properties. They are about the values of expressions, in which the values of
the variables are the codes of the arrays of these points.

* Let `i ≠ j`. If the values of two expressions `c` and `d` are correlated along the common rows of
  the arrays `i` and `j`, then `j` occurs in `c`, or `i` occurs in `d`.
* The values of all expressions form a countable union of closed subsets of the Cantor space. -/
theorem exists_points {K : Type} [Countable K] {Φ : K → Set ℕ → Set ℕ → Set ℕ}
    (hΦ : ∀ k, Measurable fun p : Set ℕ × Set ℕ => Φ k p.1 p.2) :
    ∃ (C : ℕ → Set (ℕ → Bool)) (t : ℕ → ℕ → Bool) (g : (ℕ → Bool) → Point),
      IsRich C ∧ Continuous g ∧
      (∀ i j, i ≠ j → ∀ c d : Expr K (ℕ → Bool),
        (∀ s, (g i).1 ∈ C s → (g j).1 ∈ C s →
          ((s ∈ c.eval Φ (fun l => code C t (g l)) ↔ s ∈ d.eval Φ fun l => code C t (g l)) ↔
            ((g i).2 s).lim = ((g j).2 s).lim)) → j ∈ c.supp ∨ i ∈ d.supp) ∧
      ∃ T : ℕ → Set (ℕ → Bool), (∀ l, IsClosed (T l)) ∧
        ⋃ l, T l = range fun c : Expr K (ℕ → Bool) => seq (c.eval Φ fun l => code C t (g l)) := by
  obtain ⟨C, hC⟩ := exists_isRich
  let J₁ : Type := Σ n : ℕ, {c : Expr K (Fin (n + 2)) // 1 ∉ c.supp} ×
    {c : Expr K (Fin (n + 2)) // 0 ∉ c.supp}
  let J₂ : Type := Σ n : ℕ, Expr K (Fin n)
  -- the value of an expression is a continuous function on a comeagre set
  have hval (j : J₂) : ∃ G ∈ residual ((ℕ → ℕ → Bool) × (Fin j.1 → Point)),
      ContinuousOn (fun p => seq (j.2.eval Φ fun k => code C p.1 (p.2 k))) G := by
    borelize ((ℕ → ℕ → Bool) × (Fin j.1 → Point))
    have h1 : Measurable fun p : (ℕ → ℕ → Bool) × (Fin j.1 → Point) =>
        j.2.eval Φ fun k => code C p.1 (p.2 k) :=
      (j.2.measurable_eval hΦ).comp (measurable_pi_iff.2 fun k =>
        measurable_code hC continuous_fst ((continuous_apply k).comp continuous_snd))
    obtain ⟨G, -, hG, hcont⟩ := (measurable_seq.comp h1).exists_isGδ_mem_residual_continuousOn
    exact ⟨G, hG, hcont⟩
  choose G hG hcont using hval
  -- the generic points
  let P₁ (j : J₁) (p : (ℕ → ℕ → Bool) × (Fin (j.1 + 2) → Point)) : Prop :=
    ¬ (Function.Injective (fun k => (p.2 k).1) ∧ ∀ s, (p.2 0).1 ∈ C s → (p.2 1).1 ∈ C s →
      ((s ∈ j.2.1.1.eval Φ (fun k => code C p.1 (p.2 k)) ↔
        s ∈ j.2.2.1.eval Φ fun k => code C p.1 (p.2 k)) ↔
          ((p.2 0).2 s).lim = ((p.2 1).2 s).lim))
  obtain ⟨t, g, hg, hinj, hP⟩ := exists_forall_of_eventually (J := J₁ ⊕ J₂)
    (Sum.elim (fun j => j.1 + 2) fun j => j.1)
    (P := fun j => match j with
      | .inl j => P₁ j
      | .inr j => fun p => p ∈ G j) (by
    rintro (j | j)
    · exact isMeagre_setOf_forall hC (j.2.1.1.measurable_eval hΦ) (j.2.2.1.measurable_eval hΦ)
        (fun W W' h => Expr.eval_congr Φ fun k hk => h k fun hk1 => j.2.1.2 (hk1 ▸ hk))
        fun W W' h => Expr.eval_congr Φ fun k hk => h k fun hk1 => j.2.2.2 (hk1 ▸ hk)
    · exact hG j)
  refine ⟨C, t, g, hC, hg, fun i j hij c d h => ?_, ?_⟩
  · by_contra! hcon
    obtain ⟨n, a, ha, rfl, rfl, haS⟩ := exists_enum (c.supp ∪ d.supp) hij
    obtain ⟨c, rfl⟩ := Expr.exists_map_eq a fun x hx => haS x (Finset.mem_union_left _ hx)
    obtain ⟨d, rfl⟩ := Expr.exists_map_eq a fun x hx => haS x (Finset.mem_union_right _ hx)
    rw [Expr.supp_map, Expr.supp_map] at hcon
    refine hP (.inl ⟨n, ⟨c, fun h1 => hcon.1 (Finset.mem_image_of_mem a h1)⟩,
      ⟨d, fun h0 => hcon.2 (Finset.mem_image_of_mem a h0)⟩⟩) a ha ⟨hinj.comp ha, ?_⟩
    simp only [Expr.eval_map] at h
    exact h
  · -- the value of an expression is a continuous function of sequences of different points
    have hcont' (j : J₂) : ContinuousOn (fun a : Fin j.1 → ℕ → Bool =>
        seq (j.2.eval Φ fun k => code C t (g (a k)))) {a | Function.Injective a} :=
      (hcont j).comp (f := fun a : Fin j.1 → ℕ → Bool => (t, g ∘ a))
        (continuous_const.prodMk (continuous_pi fun k =>
          hg.comp (continuous_apply k))).continuousOn fun a ha => hP (.inr j) a ha
    choose F hF hFU using exists_iUnion_eq_setOf_injective
    let T (q : J₂ × ℕ) : Set (ℕ → Bool) :=
      (fun a => seq (q.1.2.eval Φ fun k => code C t (g (a k)))) '' F q.1.1 q.2
    have hT (q : J₂ × ℕ) : IsClosed (T q) :=
      ((hF q.1.1 q.2).isCompact.image_of_continuousOn ((hcont' q.1).mono
        ((subset_iUnion (F q.1.1) q.2).trans (hFU q.1.1).subset))).isClosed
    have : Nonempty (J₂ × ℕ) := ⟨⟨1, .var 0⟩, 0⟩
    obtain ⟨e, he⟩ := exists_surjective_nat (J₂ × ℕ)
    refine ⟨fun l => T (e l), fun l => hT _, Subset.antisymm (iUnion_subset fun l => ?_) ?_⟩
    · rintro _ ⟨a, -, rfl⟩
      exact ⟨(e l).1.2.map a, congrArg seq (Expr.eval_map Φ _ a _)⟩
    · rintro _ ⟨c, rfl⟩
      let a : Fin c.supp.card → ℕ → Bool := fun k => (c.supp.equivFin.symm k : ℕ → Bool)
      have ha : Function.Injective a :=
        Subtype.val_injective.comp c.supp.equivFin.symm.injective
      obtain ⟨c', hc'⟩ := Expr.exists_map_eq a (c := c) fun i hi =>
        ⟨c.supp.equivFin ⟨i, hi⟩, by simp [a]⟩
      obtain ⟨l', hl'⟩ := mem_iUnion.1 ((hFU _).symm.subset ha)
      obtain ⟨l, hl⟩ := he (⟨_, c'⟩, l')
      refine mem_iUnion.2 ⟨l, ?_⟩
      rw [hl]
      refine ⟨a, hl', congrArg seq ?_⟩
      have h1 := Expr.eval_map Φ (fun l => code C t (g l)) a c'
      rw [hc'] at h1
      exact h1.symm

end CorrelatedArrays
