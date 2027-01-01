module

public import Formalized.Common.DefinableOver
public import Formalized.Common.PregeometryRank
public import Formalized.Common.Trichotomy.Defs
import Formalized.Common.SortOver

/-!
# Algebraic closure and definable sets in a strongly minimal structure

Let `M` be a strongly minimal structure. The algebraic closure in `M` is a pregeometry, and
`(L.acl M).rk A S` is the rank of a finite set `S` over a set `A` of parameters. This file has the
elementary facts on ranks and definable sets that are used for the family of plane curves and for
the group.

* `exists_definable_of_mem_acl`: algebraic elements belong to a definable set with finite fibres of
  bounded size.
* `infinite_of_not_subset_acl`, `IsStronglyMinimal.exists_not_subset_acl`: a definable set is
  infinite if and only if it has a point that is not algebraic over a given small set.
* `IsStronglyMinimal.exists_encard_le`, `IsStronglyMinimal.definableOver_infinite`: in a definable
  family of sets, the size of the finite sets is bounded. So the condition that a member of the
  family is infinite is definable.
* `IsStronglyMinimal.mem_iff_iteratedInfinite`, `IsStronglyMinimal.mem_iff_mem`: whether an
  independent tuple belongs to a definable set can be decided by counting. So two independent tuples
  of the same length belong to the same definable sets.
* `IsStronglyMinimal.exists_mem_of_acl_eq`: an infinite algebraically closed set `A` contains a
  point of every nonempty set that is definable over `A`.
* `IsStronglyMinimal.exists_bound_almost_disjoint`: in a definable subset of the plane without
  infinitely many vertical lines, the number of infinite definable subsets with pairwise finite
  intersections is bounded.
* `IsStronglyMinimal.exists_minimal`: over an infinite algebraically closed set, a generic point of
  a plane curve belongs to a minimal definable subset of this curve.
* `IsStronglyMinimal.exists_formula_infinite`, `IsStronglyMinimal.exists_formula_rankGE`: the
  conditions that a definable set is infinite or has rank at least `m` are expressed by formulas,
  which are the same for all structures that are elementarily equivalent to `M`.
* `IsStronglyMinimal.rankGE_iff`: a definable set has rank at least `m` if and only if it has a
  point of rank at least `m`.

A set `A` of parameters is *small* here if the algebraic closure of `A` together with any finite set
is not the whole structure.
-/

@[expose] public section

open Set Filter FirstOrder FirstOrder.Language

universe u v w w'

namespace Trichotomy

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {A : Set M} {k : ℕ}

/-- If `y` is algebraic over `A` and the tuple `x`, then `(x, y)` belongs to a set that is definable
over `A` and whose fibres have at most `N` elements, for some number `N`. -/
theorem exists_definable_of_mem_acl {x : Fin k → M} {y : M} (hy : y ∈ L.acl M (A ∪ range x)) :
    ∃ (S : Set ((Fin k → M) × M)) (N : ℕ),
      L.IsDefinableSetOver A S ∧ (x, y) ∈ S ∧ ∀ x', {y' | (x', y') ∈ S}.encard ≤ N := by
  obtain ⟨D, hD, hfin, hyD⟩ := hy
  obtain ⟨F, hF, hFx⟩ := (isDefinableSetOver_iff_definable.2 hD).exists_family_range
  obtain ⟨N, hN⟩ := hfin.exists_encard_eq_coe
  -- the member of the family that belongs to `x'`, if it has at most `N` elements
  have hdef : ∀ x', {y' | (fun _ : Fin 1 => y') ∈ F x'}.encard ≤ N ↔ ¬ ∃ g : Fin (N + 1) → M,
      (∀ i j, i ≠ j → g i ≠ g j) ∧ ∀ i, (fun _ : Fin 1 => g i) ∈ F x' := fun x' =>
    not_iff_not.1 (encard_gt_iff_exists_fin.trans not_not.symm)
  have hx : {y' | (fun _ : Fin 1 => y') ∈ F x} = D := by
    rw [hFx]; rfl
  refine ⟨{p | (fun _ : Fin 1 => p.2) ∈ F p.1 ∧ {y' | (fun _ : Fin 1 => y') ∈ F p.1}.encard ≤ N},
    N, ?_, ⟨?_, ?_⟩, fun x' => ?_⟩
  · change L.DefinableOver A fun p : (Fin k → M) × M => (fun _ : Fin 1 => p.2) ∈ F p.1 ∧
      {y' | (fun _ : Fin 1 => y') ∈ F p.1}.encard ≤ N
    simp only [hdef]
    fun_prop
  · exact (Set.ext_iff.1 hx y).2 hyD
  · rw [hx, hN]
  · by_cases h : {y' | (fun _ : Fin 1 => y') ∈ F x'}.encard ≤ N
    · refine le_trans (encard_le_encard fun y' hy' => ?_) h
      exact hy'.1
    · refine le_of_eq_of_le (encard_eq_zero.2 (eq_empty_of_forall_notMem fun y' hy' => ?_)) zero_le
      exact h hy'.2

/-- A set of tuples that is definable over `A` and has a point that is not algebraic over `A` is
infinite. -/
theorem infinite_of_not_subset_acl {S : Set (Fin k → M)} (hS : L.IsDefinableSetOver A S)
    {s : Fin k → M} (hs : s ∈ S) (h : ¬ range s ⊆ L.acl M A) : S.Infinite := by
  intro hfin
  refine h (range_subset_iff.2 fun i => ?_)
  refine ⟨{y | ∃ s', s' ∈ S ∧ s' i = y}, ?_, hfin.image fun s' => s' i, s, hs, rfl⟩
  refine isDefinableSetOver_iff_definable₁.1 ?_
  change L.DefinableOver A fun y => ∃ s', s' ∈ S ∧ s' i = y
  fun_prop (disch := assumption)

/-- A formula for the condition on `v` that more than `n` tuples `x` satisfy `φ (v, x)`. -/
noncomputable def encardGtFormula {α : Type*} (φ : L.Formula (α ⊕ Fin k)) (n : ℕ) : L.Formula α :=
  Formula.iExs (Fin (n + 1) × Fin k)
    ((Formula.iInf fun p : {p : Fin (n + 1) × Fin (n + 1) // p.1 ≠ p.2} =>
      Formula.iSup fun l : Fin k =>
        ((Term.var (Sum.inr (p.1.1, l))).equal (Term.var (Sum.inr (p.1.2, l)))).not) ⊓
      Formula.iInf fun i : Fin (n + 1) => φ.relabel (Sum.map id fun l => (i, l)))

/-- The formula `encardGtFormula φ n` says that more than `n` tuples `x` satisfy `φ (v, x)`. -/
theorem realize_encardGtFormula {α : Type*} {N : Type*} [L.Structure N] (φ : L.Formula (α ⊕ Fin k))
    (n : ℕ) (v : α → N) : (encardGtFormula φ n).Realize v ↔
      ¬ {x : Fin k → N | φ.Realize (Sum.elim v x)}.encard ≤ n := by
  have h₁ : ∀ (g : Fin (n + 1) × Fin k → N) (i : Fin (n + 1)),
      (φ.relabel (Sum.map id fun l => (i, l)) : L.Formula (α ⊕ Fin (n + 1) × Fin k)).Realize
        (Sum.elim v g) ↔ φ.Realize (Sum.elim v fun l => g (i, l)) := by
    intro g i
    rw [Formula.realize_relabel, Sum.elim_comp_map]
    rfl
  rw [encard_gt_iff_exists_fin, encardGtFormula, Formula.realize_iExs]
  simp only [Formula.realize_inf, Formula.realize_iInf, Formula.realize_iSup, Formula.realize_not,
    Formula.realize_equal, Term.realize_var, Sum.elim_inr, h₁, Subtype.forall, Prod.forall]
  constructor
  · rintro ⟨g, h₂, h₃⟩
    refine ⟨fun i l => g (i, l), fun i j hij h => ?_, h₃⟩
    obtain ⟨l, hl⟩ := h₂ i j hij
    exact hl (congrFun h l)
  · rintro ⟨g, h₂, h₃⟩
    refine ⟨fun p => g p.1 p.2, fun i j hij => ?_, h₃⟩
    by_contra h
    push Not at h
    exact h₂ i j hij (funext h)

/-- The first of the `m + 1` variables of a tuple is separated from the others. -/
def splitFirst {α : Type*} {m : ℕ} : α ⊕ Fin (m + 1) → (α ⊕ Fin 1) ⊕ Fin m :=
  Sum.elim (fun a => Sum.inl (Sum.inl a)) (Fin.cons (Sum.inl (Sum.inr 0)) Sum.inr)

/-- If `ψ (v, a)` says that `IteratedInfinite` holds for the set of the tuples `y` such that
`(a, y)` satisfies `φ (v, ·)`, then infinitely many `a` satisfy `ψ (v, a)` if and only if
`IteratedInfinite` holds for the set of the tuples that satisfy `φ (v, ·)`. -/
theorem infinite_iff_iteratedInfinite {α : Type*} {N : Type*} [L.Structure N] {m : ℕ}
    (φ : L.Formula (α ⊕ Fin (m + 1))) {ψ : L.Formula (α ⊕ Fin 1)}
    (hψ : ∀ v : α ⊕ Fin 1 → N, ψ.Realize v ↔
      IteratedInfinite {y : Fin m → N | (φ.relabel splitFirst).Realize (Sum.elim v y)})
    (v : α → N) : {x : Fin 1 → N | ψ.Realize (Sum.elim v x)}.Infinite ↔
      IteratedInfinite {x : Fin (m + 1) → N | φ.Realize (Sum.elim v x)} := by
  have h₁ : ∀ (x : Fin 1 → N) (y : Fin m → N), (φ.relabel splitFirst).Realize
      (Sum.elim (Sum.elim v x) y) ↔ φ.Realize (Sum.elim v (Fin.cons (x 0) y)) := by
    intro x y
    rw [Formula.realize_relabel]
    refine iff_of_eq (congrArg _ (funext ?_))
    rintro (a | i)
    · rfl
    · exact Fin.cases rfl (fun i => rfl) i
  have h₂ : {x : Fin 1 → N | ψ.Realize (Sum.elim v x)} = (fun x => x 0) ⁻¹'
      {a | IteratedInfinite {y : Fin m → N | φ.Realize (Sum.elim v (Fin.cons a y))}} := by
    ext x
    rw [mem_ofPred_eq, hψ]
    simp only [h₁]
    rfl
  rw [h₂]
  constructor
  · intro h hfin
    refine h ((hfin.image fun a _ => a).subset fun x hx => ⟨x 0, hx, funext fun i => ?_⟩)
    rw [Subsingleton.elim i 0]
  · intro h hfin
    exact h ((hfin.image fun x => x 0).subset fun a ha => ⟨fun _ => a, ha, rfl⟩)

/-- A formula for the image of the set that is defined by `φ (v, x)` under the map
`x ↦ x ∘ σ`. -/
noncomputable def imageFormula {α : Type*} {m : ℕ} (φ : L.Formula (α ⊕ Fin k)) (σ : Fin m → Fin k) :
    L.Formula (α ⊕ Fin m) :=
  Formula.iExs (Fin k) (φ.relabel (Sum.map Sum.inl id) ⊓ Formula.iInf fun i : Fin m =>
    (Term.var (Sum.inr (σ i))).equal (Term.var (Sum.inl (Sum.inr i))))

/-- The formula `imageFormula φ σ` defines the image of the set that is defined by `φ (v, x)` under
the map `x ↦ x ∘ σ`. -/
theorem realize_imageFormula {α : Type*} {N : Type*} [L.Structure N] {m : ℕ}
    (φ : L.Formula (α ⊕ Fin k)) (σ : Fin m → Fin k) (v : α → N) :
    {y : Fin m → N | (imageFormula φ σ).Realize (Sum.elim v y)} =
      (fun x : Fin k → N => x ∘ σ) '' {x | φ.Realize (Sum.elim v x)} := by
  ext y
  rw [mem_ofPred_eq, imageFormula, Formula.realize_iExs]
  refine exists_congr fun x => ?_
  rw [Formula.realize_inf, Formula.realize_relabel, Sum.elim_comp_map, Formula.realize_iInf]
  simp only [Formula.realize_equal, Term.realize_var, Sum.elim_inr, Sum.elim_inl, Sum.elim_comp_inl,
    Function.comp_id, mem_ofPred_eq, funext_iff, Function.comp_apply]

section

variable (hM : L.IsStronglyMinimal M)

include hM

/-- In a definable family of sets of tuples, the number of elements of the finite sets is
bounded. -/
theorem _root_.FirstOrder.Language.IsStronglyMinimal.exists_encard_le {m : ℕ}
    {S : (Fin m → M) → Set (Fin k → M)} (hS : L.DefinableOver (univ : Set M) S) :
    ∃ N : ℕ, ∀ c, (S c).Infinite ∨ (S c).encard ≤ N :=
  hM.exists_infinite_or_encard_le hS

/-- An infinite definable set of tuples has a point that is not algebraic over a given small set. -/
theorem _root_.FirstOrder.Language.IsStronglyMinimal.exists_not_subset_acl
    (hA : ∀ F : Set M, F.Finite → L.acl M (A ∪ F) ≠ Set.univ) {S : Set (Fin k → M)}
    (hS : L.IsDefinableSetOver (univ : Set M) S) (hinf : S.Infinite) :
    ∃ s ∈ S, ¬ range s ⊆ L.acl M A := by
  -- the projection to one of the coordinates is infinite, hence cofinite
  obtain ⟨i, hi⟩ : ∃ i, ((fun s : Fin k → M => s i) '' S).Infinite := by
    by_contra h
    push Not at h
    exact hinf ((Finite.pi' h).subset fun s hs i => ⟨s, hs, rfl⟩)
  have h₁ : L.DefinableOver (univ : Set M) fun y => ∃ s, s ∈ S ∧ s i = y := by
    fun_prop (disch := assumption)
  have h₂ : {y | ¬ ∃ s, s ∈ S ∧ s i = y}.Finite := by
    refine (hM.eventually_or h₁).resolve_right fun h => hi ?_
    have h' : {y | ¬ ¬ ∃ s, s ∈ S ∧ s i = y}.Finite := h
    simp only [not_not] at h'
    exact h'
  obtain ⟨y, hy⟩ := (ne_univ_iff_exists_notMem _).1 (hA _ h₂)
  have hy' : ∃ s, s ∈ S ∧ s i = y := by
    by_contra h
    exact hy ((L.acl M).le_closure _ (.inr h))
  obtain ⟨s, hs, rfl⟩ := hy'
  exact ⟨s, hs, fun h => hy ((L.acl M).monotone subset_union_left (h (mem_range_self i)))⟩

/-- If the set `S x` of tuples depends definably on `x`, then the condition that `S x` is infinite
is definable, without new parameters. -/
theorem _root_.FirstOrder.Language.IsStronglyMinimal.definableOver_infinite {X : Type*}
    [PlotSpace L M X] {S : X → Set (Fin k → M)} (hS : L.DefinableOver A S) :
    L.DefinableOver A fun x => (S x).Infinite := by
  intro B hB ι _ p hp
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  have hp' : L.DefinableOver B p := fun C hC _ _ _ hq =>
    PlotSpace.isPlot_comp (PlotSpace.mono hC hp) hq
  have hT : L.DefinableOver B fun v => S (p v) := (hS.mono hB).comp hp'
  -- the finite sets among the `S (p v)` have at most `N` elements
  obtain ⟨N, hN⟩ := hM.exists_encard_le (m := m) (S := fun c => S (p fun i => c (e i)))
    ((hT.comp (g := fun (c : Fin m → M) i => c (e i)) (by fun_prop)).mono (subset_univ _))
  have h₁ : ∀ v, (S (p v)).Infinite ↔ ∃ g : Fin (N + 1) × Fin k → M,
      (∀ i j, i ≠ j → ∃ l, g (i, l) ≠ g (j, l)) ∧ ∀ i, (fun l => g (i, l)) ∈ S (p v) := by
    intro v
    constructor
    · intro h
      obtain ⟨t, ht, hc⟩ := h.exists_subset_card_eq (N + 1)
      let f := (Finset.equivFinOfCardEq hc).symm
      refine ⟨fun z => (f z.1 : Fin k → M) z.2, fun i j hij => ?_, fun i => ht (f i).2⟩
      by_contra h₂
      push Not at h₂
      exact hij (f.injective (Subtype.ext (funext h₂)))
    · rintro ⟨g, hg, hgS⟩ hfin
      have h₂ : ((S (p v)).encard : ℕ∞) ≤ N := by
        have h₃ := hN fun i => v (e.symm i)
        simp only [e.symm_apply_apply] at h₃
        exact h₃.resolve_left (not_infinite.2 hfin)
      have h₃ : Function.Injective fun i : Fin (N + 1) => fun l => g (i, l) := by
        intro i j hij
        by_contra h₄
        obtain ⟨l, hl⟩ := hg i j h₄
        exact hl (congrFun hij l)
      have h₄ : (range fun i : Fin (N + 1) => fun l => g (i, l)).encard ≤ N :=
        (encard_le_encard (range_subset_iff.2 hgS)).trans h₂
      rw [← image_univ, h₃.encard_image, encard_univ] at h₄
      simp at h₄
      exact absurd h₄ (by exact_mod_cast Nat.not_succ_le_self N)
  have h₂ : ∀ T : (ι → M) → Set (Fin k → M), L.DefinableOver B T →
      L.DefinableOver B fun v : ι → M => ∃ g : Fin (N + 1) × Fin k → M,
        (∀ i j, i ≠ j → ∃ l, g (i, l) ≠ g (j, l)) ∧ ∀ i, (fun l => g (i, l)) ∈ T v := by
    intro T hT
    fun_prop
  exact definableOver_iff_definable.1 (by simpa only [h₁] using h₂ _ hT)

/-- If a condition `P x y` on `x` and elements `y` of `M` is definable, then the condition on `x`
that `P x y` holds for infinitely many `y` is definable, without new parameters. -/
theorem _root_.FirstOrder.Language.IsStronglyMinimal.definableOver_infinite_elem {X : Type*}
    [PlotSpace L M X] {P : X → M → Prop} (hP : L.DefinableOver A fun x : X × M => P x.1 x.2) :
    L.DefinableOver A fun x => {y | P x y}.Infinite := by
  have h := (hM.definableOver_eventually (P := fun x y => ¬ P x y) hP.not).not
  refine (congrArg (L.DefinableOver A) (funext fun x => propext ?_)).mp h
  exact frequently_cofinite_iff_infinite

/-- If the set `Y x` of tuples depends definably on `x`, then the condition that there are
infinitely many `y₀` such that there are infinitely many `y₁` such that … such that
`(y₀, …, y_{m-1}) ∈ Y x` is definable, without new parameters. -/
theorem _root_.FirstOrder.Language.IsStronglyMinimal.definableOver_iteratedInfinite {X : Type*}
    [PlotSpace L M X] {m : ℕ} {Y : X → Set (Fin m → M)} (hY : L.DefinableOver A Y) :
    L.DefinableOver A fun x => IteratedInfinite (Y x) := by
  -- the induction needs a type `X` in the universe of `M`; this is enough because of the plots
  have key : ∀ (m : ℕ) (X : Type w) [PlotSpace L M X] (A : Set M) (Y : X → Set (Fin m → M)),
      L.DefinableOver A Y → L.DefinableOver A fun x => IteratedInfinite (Y x) := by
    intro m
    induction m with
    | zero =>
      intro X _ A Y hY
      change L.DefinableOver A fun x => ∃ y, y ∈ Y x
      fun_prop
    | succ m ih =>
      intro X _ A Y hY
      exact hM.definableOver_infinite_elem (P := fun x a => IteratedInfinite
        {y : Fin m → M | (Fin.cons a y : Fin (m + 1) → M) ∈ Y x})
        (ih (X × M) A (fun p => {y | (Fin.cons p.2 y : Fin (m + 1) → M) ∈ Y p.1}) (by fun_prop))
  intro B hB ι _ p hp
  have hp' : L.DefinableOver B p := fun C hC _ _ _ hq =>
    PlotSpace.isPlot_comp (PlotSpace.mono hC hp) hq
  exact definableOver_iff_definable.1 (key m (ι → M) B (fun v => Y (p v)) ((hY.mono hB).comp hp'))

/-- An element that is not algebraic over `A` satisfies a condition that is definable over `A` if
and only if infinitely many elements satisfy it. -/
theorem _root_.FirstOrder.Language.IsStronglyMinimal.iff_infinite {P : M → Prop}
    (hP : L.DefinableOver A P) {t : M} (ht : t ∉ L.acl M A) : P t ↔ {t | P t}.Infinite := by
  have _ : Infinite M := hM.1
  constructor
  · exact fun h hfin => ht ⟨_, definableOver_iff_definable₁.1 hP, hfin, h⟩
  · intro h
    by_contra h'
    rcases hM.eventually_or (hP.mono (subset_univ A)) with h₁ | h₁
    · exact ht ⟨_, definableOver_iff_definable₁.1 hP.not, h₁, h'⟩
    · refine h ?_
      have h₂ : {y | ¬ ¬ P y}.Finite := h₁
      simpa only [not_not] using h₂

/-- A tuple of length `m` that has rank `m` over `A` belongs to a set `Y` that is definable over `A`
if and only if there are infinitely many `y₀` such that there are infinitely many `y₁` such that …
such that `(y₀, …, y_{m-1}) ∈ Y`. -/
theorem _root_.FirstOrder.Language.IsStronglyMinimal.mem_iff_iteratedInfinite {m : ℕ}
    {Y : Set (Fin m → M)} (hY : L.IsDefinableSetOver A Y) {a : Fin m → M}
    (ha : (L.acl M).rk A (range a) = m) : a ∈ Y ↔ IteratedInfinite Y := by
  induction m generalizing A with
  | zero =>
    refine ⟨fun h => ⟨a, h⟩, ?_⟩
    rintro ⟨b, hb⟩
    rwa [Subsingleton.elim a b]
  | succ m ih =>
    have hc := hM.isPregeometry_acl
    -- the first element of `a` is not algebraic over `A`, and the others are independent over it
    have h₁ : range a = {a 0} ∪ range (Fin.tail a) := by
      rw [Fin.range_fin_succ, insert_eq]
    rw [h₁, hc.rk_union (finite_singleton _) (finite_range _)] at ha
    have h₂ : (L.acl M).rk A {a 0} ≤ 1 :=
      (ClosureOperator.rk_le_ncard (finite_singleton _)).trans (ncard_singleton _).le
    have h₃ : (L.acl M).rk (A ∪ {a 0}) (range (Fin.tail a)) ≤ m := by
      refine (ClosureOperator.rk_le_ncard (finite_range _)).trans ?_
      rw [← image_univ]
      exact (ncard_image_le).trans (by simp)
    have h₄ : a 0 ∉ L.acl M A := fun h => by
      have := (hc.rk_eq_zero_iff (A := A) (finite_singleton (a 0))).2 (singleton_subset_iff.2 h)
      omega
    have ha₀ : a 0 ∈ L.dcl M (A ∪ {a 0}) := (L.dcl M).le_closure _ (.inr rfl)
    have hY' := hY.mono (subset_union_left (t := {a 0}))
    have h₅ := ih (A := A ∪ {a 0}) (Y := {y | (Fin.cons (a 0) y : Fin (m + 1) → M) ∈ Y})
      (a := Fin.tail a) (by
        change L.DefinableOver _ fun y : Fin m → M => (Fin.cons (a 0) y : Fin (m + 1) → M) ∈ Y
        fun_prop (disch := assumption)) (by omega)
    have h₆ : Fin.tail a ∈ {y | (Fin.cons (a 0) y : Fin (m + 1) → M) ∈ Y} ↔ a ∈ Y := by
      change (Fin.cons (a 0) (Fin.tail a) : Fin (m + 1) → M) ∈ Y ↔ a ∈ Y
      rw [Fin.cons_self_tail]
    rw [← h₆, h₅]
    refine hM.iff_infinite (P := fun t => IteratedInfinite
      {y : Fin m → M | (Fin.cons t y : Fin (m + 1) → M) ∈ Y})
      (hM.definableOver_iteratedInfinite ?_) h₄
    fun_prop (disch := assumption)

/-- Two tuples of length `k` that have rank `k` over `A` belong to the same sets that are definable
over `A`. -/
theorem _root_.FirstOrder.Language.IsStronglyMinimal.mem_iff_mem {S : Set (Fin k → M)}
    (hS : L.IsDefinableSetOver A S) {a a' : Fin k → M} (ha : (L.acl M).rk A (range a) = k)
    (ha' : (L.acl M).rk A (range a') = k) : a ∈ S ↔ a' ∈ S :=
  (hM.mem_iff_iteratedInfinite hS ha).trans (hM.mem_iff_iteratedInfinite hS ha').symm

/-- If `A` is infinite and algebraically closed in `M`, then every nonempty set of tuples that is
definable over `A` has a point with coordinates in `A`. -/
theorem _root_.FirstOrder.Language.IsStronglyMinimal.exists_mem_of_acl_eq (hA : L.acl M A = A)
    (hA' : A.Infinite) {S : Set (Fin k → M)} (hS : L.IsDefinableSetOver A S) (hne : S.Nonempty) :
    ∃ s ∈ S, range s ⊆ A := by
  induction k with
  | zero =>
    obtain ⟨s, hs⟩ := hne
    exact ⟨s, hs, range_subset_iff.2 fun i => i.elim0⟩
  | succ k ih =>
    -- the projection to the first coordinate has a point in `A`
    have hT : L.DefinableOver A fun t => ∃ y : Fin k → M, (Fin.cons t y : Fin (k + 1) → M) ∈ S := by
      fun_prop (disch := assumption)
    obtain ⟨t, ht, y, hy⟩ :
        ∃ t ∈ A, ∃ y : Fin k → M, (Fin.cons t y : Fin (k + 1) → M) ∈ S := by
      rcases hM.eventually_or (hT.mono (subset_univ A)) with h | h
      · obtain ⟨t, ht, ht'⟩ := (hA'.sdiff h).nonempty
        exact ⟨t, ht, not_not.1 ht'⟩
      · obtain ⟨s, hs⟩ := hne
        have hs' : ∃ y : Fin k → M, (Fin.cons (s 0) y : Fin (k + 1) → M) ∈ S :=
          ⟨Fin.tail s, by rwa [Fin.cons_self_tail]⟩
        refine ⟨s 0, ?_, hs'⟩
        rw [← hA]
        refine ⟨_, definableOver_iff_definable₁.1 hT, ?_, hs'⟩
        have h₂ : {t | ¬ ¬ ∃ y : Fin k → M, (Fin.cons t y : Fin (k + 1) → M) ∈ S}.Finite := h
        simpa only [not_not] using h₂
    -- and so has the fibre over this point
    have ht' : t ∈ L.dcl M A := (L.dcl M).le_closure A ht
    obtain ⟨y', hy', hy''⟩ := ih (S := {y | (Fin.cons t y : Fin (k + 1) → M) ∈ S}) (by
      change L.DefinableOver _ fun y : Fin k → M => (Fin.cons t y : Fin (k + 1) → M) ∈ S
      fun_prop (disch := assumption)) ⟨y, hy⟩
    refine ⟨Fin.cons t y', hy', ?_⟩
    rw [Fin.range_cons]
    exact insert_subset ht hy''

/-- Let `E` be a definable subset of the plane such that only finitely many of the fibres
`{y | (x, y) ∈ E}` are infinite. Then there is a bound for the number of infinite definable subsets
of `E` with pairwise finite intersections. -/
theorem _root_.FirstOrder.Language.IsStronglyMinimal.exists_bound_almost_disjoint
    {E : Set (M × M)} (hE : L.IsDefinableSetOver (univ : Set M) E)
    (h : {x | {y | (x, y) ∈ E}.Infinite}.Finite) :
    ∃ m : ℕ, ¬ ∃ W : Fin (m + 1) → Set (M × M),
      (∀ i, L.IsDefinableSetOver (univ : Set M) (W i) ∧ W i ⊆ E ∧ (W i).Infinite) ∧
      Pairwise fun i j => (W i ∩ W j).Finite := by
  classical
  have _ : Infinite M := hM.1
  -- `N` is a bound for the finite fibres of `E`; `X₀` is the set of the `x` with an infinite fibre
  obtain ⟨N, hN⟩ := hM.exists_encard_le_or (m := 1) (S := fun c => {y | (c 0, y) ∈ E}) (by
    fun_prop (disch := assumption))
  set X₀ : Set M := {x | {y | (x, y) ∈ E}.Infinite} with hX₀
  have hN' : ∀ x ∉ X₀, {y | (x, y) ∈ E}.encard ≤ N := by
    intro x hx
    refine (hN fun _ => x).resolve_right fun h' => ?_
    have h₁ := (not_infinite.1 hx).union (finite_of_encard_le_coe h')
    rw [union_compl_self] at h₁
    exact infinite_univ h₁
  have hX₀d : L.DefinableOver (univ : Set M) fun x => x ∈ X₀ :=
    hM.definableOver_infinite_elem (P := fun x y => (x, y) ∈ E) hE
  refine ⟨X₀.ncard + N, ?_⟩
  rintro ⟨W, hW, hd⟩
  -- at most `X₀.ncard` of the sets have an infinite intersection with a line over `X₀`
  set J : Set (Fin (X₀.ncard + N + 1)) := {j | ∃ x ∈ X₀, {y | (x, y) ∈ W j}.Infinite} with hJ
  have hJ₁ : J.ncard ≤ X₀.ncard := by
    choose! f hf hf' using fun j (hj : j ∈ J) => hj
    refine ncard_le_ncard_of_injOn f hf (fun j hj j' hj' hjj' => ?_) h
    by_contra hne
    have h₁ : ∀ i ∈ J, {y | ¬ (f i, y) ∈ W i}.Finite := by
      intro i hi
      have h₂ : L.DefinableOver (univ : Set M) fun y => (f i, y) ∈ W i := by
        have h₃ : L.DefinableOver (univ : Set M) fun p : M × M => p ∈ W i := (hW i).1
        have h₄ : f i ∈ L.dcl M univ := (L.dcl M).le_closure univ (mem_univ _)
        exact h₃.comp (g := fun y => (f i, y)) (by fun_prop (disch := assumption))
      refine (hM.eventually_or h₂).resolve_right fun h₃ => hf' i hi ?_
      have h₄ : {y | ¬ ¬ (f i, y) ∈ W i}.Finite := h₃
      simpa only [not_not] using h₄
    have h₂ := (h₁ j hj).union (h₁ j' hj')
    refine h₂.infinite_compl (Finite.subset ((hd hne).preimage
      (Prod.mk_right_injective (f j)).injOn) fun y hy => ?_)
    simp only [mem_compl_iff, mem_union, mem_ofPred_eq, not_or, not_not] at hy
    exact ⟨hy.1, by rw [hjj']; exact hy.2⟩
  -- so there are `N + 1` others
  have hJ₂ : ((N + 1 : ℕ) : ℕ∞) ≤ Jᶜ.encard := by
    have h₁ := ncard_add_ncard_compl J
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h₁
    rw [← (toFinite Jᶜ).cast_ncard_eq]
    exact_mod_cast (by omega : N + 1 ≤ Jᶜ.ncard)
  obtain ⟨e, he, he'⟩ := (le_encard_iff_exists_fin_injective _ _).1 hJ₂
  -- remove from them the lines over `X₀` and the intersections with all other sets
  have h₁ := (hM.self (A := (∅ : Set M))).not_exists_disjoint (N := N)
    (E := {p | p ∈ E ∧ p.1 ∉ X₀}) (fun x => by
      by_cases hx : x ∈ X₀
      · refine le_of_eq_of_le (encard_eq_zero.2 (eq_empty_of_forall_notMem fun y hy => ?_)) zero_le
        exact hy.2 hx
      · refine le_trans (encard_le_encard fun y hy => ?_) (hN' x hx)
        exact hy.1)
  rw [SortOver.plotSpace_self] at h₁
  refine h₁ ⟨fun i => {p | p ∈ W (e i) ∧ p.1 ∉ X₀ ∧ ∀ j, j ≠ e i → p ∉ W j},
    fun i => ⟨?_, fun p hp => ⟨(hW _).2.1 hp.1, hp.2.1⟩, fun hfin => ?_⟩, fun i i' hii' => ?_⟩
  · have h₂ : ∀ j, L.DefinableOver (univ : Set M) fun p : M × M => p ∈ W j := fun j => (hW j).1
    exact (h₂ _).and ((hX₀d.comp DefinableOver.fst).not.and (DefinableOver.forall_finite fun j =>
      (DefinableOver.const_prop _).imp (h₂ j).not))
  · refine (hW (e i)).2.2 (((hfin.union (h.biUnion
      (t := fun x => Prod.mk x '' {y | (x, y) ∈ W (e i)}) fun x hx => ?_)).union
        (finite_iUnion (f := fun j : {j // j ≠ e i} => W (e i) ∩ W j)
          fun j => hd j.2.symm)).subset fun p hp => ?_)
    · refine Finite.image _ (not_infinite.1 fun h₂ => he i ⟨x, hx, h₂⟩)
    · by_cases h₂ : p.1 ∈ X₀
      · exact .inl (.inr (mem_biUnion h₂ ⟨p.2, hp, rfl⟩))
      · by_cases h₃ : ∀ j, j ≠ e i → p ∉ W j
        · exact .inl (.inl ⟨hp, h₂, h₃⟩)
        · push Not at h₃
          obtain ⟨j, hj, hpj⟩ := h₃
          exact .inr (mem_iUnion.2 ⟨⟨j, hj⟩, hp, hpj⟩)
  · exact disjoint_left.2 fun p hp hp' => hp.2.2 _ (fun h₂ => hii' (he' h₂).symm) hp'.1

/-- Let `A` be infinite and algebraically closed in `M`, let `E` be a subset of the plane that is
definable over `A` and has at most `N` points on every vertical line, and let `e` be a point of `E`
that does not have both coordinates in `A`. Then `e` belongs to an infinite subset `X` of `E` that
is definable over `A` and *minimal*: every definable subset of `X` is finite or has a finite
complement in `X`. -/
theorem _root_.FirstOrder.Language.IsStronglyMinimal.exists_minimal (hA : L.acl M A = A)
    (hA' : A.Infinite) {E : Set (Fin 2 → M)} (hE : L.IsDefinableSetOver A E) {N : ℕ}
    (h : ∀ x, {u ∈ E | u 0 = x}.encard ≤ N) {e : Fin 2 → M} (he : e ∈ E) (he' : ¬ range e ⊆ A) :
    ∃ X ⊆ E, L.IsDefinableSetOver A X ∧ e ∈ X ∧ X.Infinite ∧
      ∀ S ⊆ X, L.IsDefinableSetOver (univ : Set M) S → S.Finite ∨ (X \ S).Finite := by
  have hinf : E.Infinite := infinite_of_not_subset_acl hE he (by rwa [hA])
  -- `E` does not contain `N + 1` pairwise disjoint infinite definable sets
  have h₁ : ¬ ∃ F : Fin (N + 1) → Set (Fin 2 → M),
      (∀ i, L.IsDefinableSetOver (univ : Set M) (F i) ∧ F i ⊆ E ∧ (F i).Infinite) ∧
        Pairwise fun i j => Disjoint (F i) (F j) := by
    rintro ⟨F, hF, hd⟩
    have h₂ := (hM.self (A := (∅ : Set M))).not_exists_disjoint (N := N)
      (E := {p | ![p.1, p.2] ∈ E}) (fun x => by
        refine (encard_le_encard_of_injOn (t := {u | u ∈ E ∧ u 0 = x}) (f := fun y => ![x, y])
          (fun y hy => ⟨hy, rfl⟩) fun y _ y' _ hyy' => ?_).trans (h x)
        simpa using congrFun hyy' 1)
    rw [SortOver.plotSpace_self] at h₂
    refine h₂ ⟨fun i => {p | ![p.1, p.2] ∈ F i}, fun i => ⟨?_, fun p hp => (hF i).2.1 hp,
      fun hfin => ?_⟩, fun i j hij => ?_⟩
    · have h₃ : L.DefinableOver (univ : Set M) fun u => u ∈ F i := (hF i).1
      exact h₃.comp (g := fun p : M × M => ![p.1, p.2]) (by fun_prop)
    · refine (hF i).2.2 ((hfin.image fun p => ![p.1, p.2]).subset fun u hu => ?_)
      have h₃ : ![u 0, u 1] = u := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
      refine ⟨(u 0, u 1), ?_, h₃⟩
      change ![u 0, u 1] ∈ F i
      rwa [h₃]
    · exact disjoint_left.2 fun p hp hp' => disjoint_left.1 (hd hij) hp hp'
  obtain ⟨r, -, ⟨F, hF, hd⟩, hr⟩ := exists_max_disjoint (hE.mono (subset_univ A)) hinf h₁
  -- the largest number of such sets is attained with sets that are definable over `A`
  obtain ⟨F', hF', hd'⟩ : ∃ F' : Fin (r + 1) → Set (Fin 2 → M),
      (∀ i, L.IsDefinableSetOver A (F' i) ∧ F' i ⊆ E ∧ (F' i).Infinite) ∧
        Pairwise fun i j => Disjoint (F' i) (F' j) := by
    choose n c G hc hG hGc using fun i => (hF i).1.exists_family
    obtain ⟨K, ⟨e⟩⟩ := Finite.exists_equiv_fin (Σ i, Fin (n i))
    let H : Fin (r + 1) → (Fin K → M) → Set (Fin 2 → M) := fun i c' => G i fun l => c' (e ⟨i, l⟩)
    have hH : ∀ i, L.DefinableOver A (H i) := fun i =>
      ((hG i).mono (empty_subset A)).comp (DefinableOver.pi fun l => DefinableOver.apply _)
    let c₀ : Fin K → M := fun l => c (e.symm l).1 (e.symm l).2
    have hHc : ∀ i, H i c₀ = F i := fun i => by
      have h₂ : ∀ (l : Fin (n i)) (z : Σ i, Fin (n i)), z = ⟨i, l⟩ → c z.1 z.2 = c i l := by
        rintro l _ rfl
        rfl
      rw [← hGc i]
      exact congrArg (G i) (funext fun l => h₂ l _ (e.symm_apply_apply ⟨i, l⟩))
    have hP : L.IsDefinableSetOver A {c' : Fin K → M |
        (∀ i, (∀ u, u ∈ H i c' → u ∈ E) ∧ (H i c').Infinite) ∧
          ∀ i j, i ≠ j → ∀ u, u ∈ H i c' → u ∉ H j c'} := by
      refine DefinableOver.and (DefinableOver.forall_finite fun i => DefinableOver.and ?_
        (hM.definableOver_infinite (hH i))) ?_
      · fun_prop (disch := assumption)
      · fun_prop
    obtain ⟨c', ⟨h₂, h₃⟩, hc'⟩ := hM.exists_mem_of_acl_eq hA hA' hP ⟨c₀, by
      refine ⟨fun i => ?_, fun i j hij u hu hu' => ?_⟩
      · rw [hHc]; exact ⟨fun u hu => (hF i).2.1 hu, (hF i).2.2⟩
      · rw [hHc] at hu hu'; exact disjoint_left.1 (hd hij) hu hu'⟩
    exact ⟨fun i => H i c', fun i => ⟨(hH i).isDefinableSetOver (DefinableOver.const_tuple fun l =>
      (L.dcl M).le_closure A (hc' (mem_range_self l))), (h₂ i).1, (h₂ i).2⟩,
      fun i j hij => disjoint_left.2 (h₃ i j hij)⟩
  -- so the sets of a partition of `E` into minimal sets can be defined over `A`
  obtain ⟨X, h₂, -, h₃⟩ := exists_minimal_partition_of_max hE hF' hd' hr
  obtain ⟨i, hi⟩ := mem_iUnion.1 (h₂.symm ▸ he : e ∈ ⋃ i, X i)
  exact ⟨X i, h₂ ▸ subset_iUnion X i, (h₃ i).1, hi, (h₃ i).2.1, (h₃ i).2.2⟩

/-- If the family of sets of tuples is given by a formula, then the size of the finite sets in the
family is bounded. -/
theorem _root_.FirstOrder.Language.IsStronglyMinimal.exists_encard_le_of_formula {α : Type*}
    [Finite α] (φ : L.Formula (α ⊕ Fin k)) :
    ∃ n : ℕ, ∀ v : α → M, {x : Fin k → M | φ.Realize (Sum.elim v x)}.Infinite ∨
      {x : Fin k → M | φ.Realize (Sum.elim v x)}.encard ≤ n := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  have h₁ : L.DefinableOver (∅ : Set M) fun z : Fin m ⊕ Fin k → M =>
      (φ.relabel (Sum.map e id)).Realize z :=
    definableOver_iff_definable.2 (empty_definable_iff.2 ⟨_, rfl⟩)
  obtain ⟨n, hn⟩ := hM.exists_encard_le (m := m)
    (S := fun c => {x : Fin k → M | (φ.relabel (Sum.map e id)).Realize (Sum.elim c x)})
    ((DefinableOver.ofPred (h₁.comp
      (g := fun p : (Fin m → M) × (Fin k → M) => Sum.elim p.1 p.2) (by fun_prop))).mono
        (empty_subset _))
  refine ⟨n, fun v => ?_⟩
  have h₂ := hn (v ∘ e.symm)
  simpa only [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_assoc,
    Equiv.symm_comp_self, Function.comp_id] using h₂

/-- Let `N` be elementarily equivalent to the strongly minimal structure `M`. For a family of sets
of tuples that is given by a formula, the condition that the member of the family is infinite is
expressed by the same formula in `M` and in `N`. -/
theorem _root_.FirstOrder.Language.IsStronglyMinimal.exists_formula_infinite {N : Type w'}
    [L.Structure N] (h : L.ElementarilyEquivalent M N) {α : Type*} [Finite α]
    (φ : L.Formula (α ⊕ Fin k)) :
    ∃ ψ : L.Formula α,
      (∀ v : α → M, ψ.Realize v ↔ {x : Fin k → M | φ.Realize (Sum.elim v x)}.Infinite) ∧
      ∀ v : α → N, ψ.Realize v ↔ {x : Fin k → N | φ.Realize (Sum.elim v x)}.Infinite := by
  -- a common bound for the size of the finite sets in both structures
  obtain ⟨n₁, h₁⟩ := hM.exists_encard_le_of_formula φ
  obtain ⟨n₂, h₂⟩ := (h.isStronglyMinimal_iff.1 hM).exists_encard_le_of_formula φ
  refine ⟨encardGtFormula φ (max n₁ n₂), fun v => ?_, fun v => ?_⟩
  · rw [realize_encardGtFormula]
    refine ⟨fun h' => (h₁ v).resolve_right fun h₃ => h' (h₃.trans ?_), fun h' h₃ => ?_⟩
    · exact_mod_cast le_max_left n₁ n₂
    · exact h' (finite_of_encard_le_coe h₃)
  · rw [realize_encardGtFormula]
    refine ⟨fun h' => (h₂ v).resolve_right fun h₃ => h' (h₃.trans ?_), fun h' h₃ => ?_⟩
    · exact_mod_cast le_max_right n₁ n₂
    · exact h' (finite_of_encard_le_coe h₃)

/-- Let `N` be elementarily equivalent to the strongly minimal structure `M`. For a family of sets
of tuples that is given by a formula, the condition `IteratedInfinite` on the members of the family
is expressed by the same formula in `M` and in `N`. -/
theorem _root_.FirstOrder.Language.IsStronglyMinimal.exists_formula_iteratedInfinite {N : Type w'}
    [L.Structure N] (h : L.ElementarilyEquivalent M N) {m : ℕ} {α : Type*} [Finite α]
    (φ : L.Formula (α ⊕ Fin m)) :
    ∃ ψ : L.Formula α,
      (∀ v : α → M, ψ.Realize v ↔ IteratedInfinite {x : Fin m → M | φ.Realize (Sum.elim v x)}) ∧
      ∀ v : α → N, ψ.Realize v ↔ IteratedInfinite {x : Fin m → N | φ.Realize (Sum.elim v x)} := by
  induction m generalizing α with
  | zero => exact ⟨φ.iExs (Fin 0), fun v => Formula.realize_iExs, fun v => Formula.realize_iExs⟩
  | succ m ih =>
    obtain ⟨ψ, hψ, hψ'⟩ := ih (φ.relabel splitFirst)
    obtain ⟨θ, hθ, hθ'⟩ := hM.exists_formula_infinite h ψ
    exact ⟨θ, fun v => (hθ v).trans (infinite_iff_iteratedInfinite φ hψ v),
      fun v => (hθ' v).trans (infinite_iff_iteratedInfinite φ hψ' v)⟩

/-- Let `N` be elementarily equivalent to the strongly minimal structure `M`. For a family of sets
of tuples that is given by a formula, the condition that the member of the family has rank at least
`m` is expressed by the same formula in `M` and in `N`. -/
theorem _root_.FirstOrder.Language.IsStronglyMinimal.exists_formula_rankGE {N : Type w'}
    [L.Structure N] (h : L.ElementarilyEquivalent M N) {α : Type*} [Finite α]
    (φ : L.Formula (α ⊕ Fin k)) (m : ℕ) :
    ∃ ψ : L.Formula α,
      (∀ v : α → M, ψ.Realize v ↔ RankGE m {x : Fin k → M | φ.Realize (Sum.elim v x)}) ∧
      ∀ v : α → N, ψ.Realize v ↔ RankGE m {x : Fin k → N | φ.Realize (Sum.elim v x)} := by
  choose ψ hψ hψ' using fun σ : Fin m → Fin k =>
    hM.exists_formula_iteratedInfinite h (imageFormula φ σ)
  refine ⟨Formula.iSup ψ, fun v => ?_, fun v => ?_⟩
  · rw [Formula.realize_iSup]
    exact exists_congr fun σ => (hψ σ v).trans (by rw [realize_imageFormula])
  · rw [Formula.realize_iSup]
    exact exists_congr fun σ => (hψ' σ v).trans (by rw [realize_imageFormula])

/-- Over a small set `A` there are tuples of length `m` and rank `m`, for every `m`. -/
theorem _root_.FirstOrder.Language.IsStronglyMinimal.exists_rk_range_eq
    (hA : ∀ F : Set M, F.Finite → L.acl M (A ∪ F) ≠ Set.univ) (m : ℕ) :
    ∃ a : Fin m → M, (L.acl M).rk A (range a) = m := by
  have hc := hM.isPregeometry_acl
  induction m with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    rw [hc.rk_eq_zero_iff (finite_range _)]
    exact range_subset_iff.2 fun i => i.elim0
  | succ m ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨t, ht⟩ := (ne_univ_iff_exists_notMem _).1 (hA _ (finite_range a))
    refine ⟨Fin.cons t a, ?_⟩
    rw [Fin.range_cons, insert_eq, union_comm, hc.rk_union (finite_range a) (finite_singleton t),
      ha, hc.rk_singleton_of_notMem ht]

/-- A set that is definable over a small set `A` has rank at least `m` if and only if it has a point
of rank at least `m` over `A`. -/
theorem _root_.FirstOrder.Language.IsStronglyMinimal.rankGE_iff
    (hA : ∀ F : Set M, F.Finite → L.acl M (A ∪ F) ≠ Set.univ) {S : Set (Fin k → M)}
    (hS : L.IsDefinableSetOver A S) (m : ℕ) :
    RankGE m S ↔ ∃ s ∈ S, m ≤ (L.acl M).rk A (range s) := by
  have hc := hM.isPregeometry_acl
  have hS' : ∀ σ : Fin m → Fin k, L.IsDefinableSetOver A ((fun x : Fin k → M => x ∘ σ) '' S) := by
    intro σ
    change L.DefinableOver A fun y : Fin m → M => ∃ x, x ∈ S ∧ (fun i => x (σ i)) = y
    fun_prop (disch := assumption)
  constructor
  · rintro ⟨σ, hσ⟩
    obtain ⟨a, ha⟩ := hM.exists_rk_range_eq hA m
    obtain ⟨s, hs, rfl⟩ := (hM.mem_iff_iteratedInfinite (hS' σ) ha).2 hσ
    refine ⟨s, hs, ha.symm.le.trans (hc.rk_mono (finite_range s) ?_)⟩
    exact (range_comp_subset_range σ s).trans (subset_union_right.trans ((L.acl M).le_closure _))
  · rintro ⟨s, hs, hm⟩
    -- choose `m` coordinates of `s` that are independent over `A`
    obtain ⟨I, hI⟩ := hc.exists_isBasisOver A (range s)
    have hIf : I.Finite := (finite_range s).subset hI.subset
    rw [hc.rk_eq_ncard hIf hI] at hm
    obtain ⟨f, hf, hf'⟩ := (le_encard_iff_exists_fin_injective I m).1 (by
      rw [← hIf.cast_ncard_eq]; exact_mod_cast hm)
    choose σ hσ using fun i => hI.subset (hf i)
    have h₁ : s ∘ σ = f := funext hσ
    refine ⟨σ, (hM.mem_iff_iteratedInfinite (hS' σ) (a := s ∘ σ) ?_).1 ⟨s, hs, rfl⟩⟩
    rw [h₁, (hc.isIndependentOver_iff_rk (finite_range f)).1
      (hI.isIndependentOver.mono (range_subset_iff.2 hf)), ncard_range_of_injective hf']
    simp

end

end Trichotomy
