module

public import Formalized.P0086.Tame.Closer
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Order.Interval.Set.Infinite

/-!
# P0086: patterns with an immediate extension

Let `(U, W)` be a tame field with Skolem functions that is a monster model, and suppose that the
theory of the residue field is NTP₂. Let `c` be a regular array with rows `c i`, for `i ∈ ℚ`, and
let `a` satisfy the formulas `φ(x; c i (0, ·))`. We show that there are a small substructure `N` and
an element `a`, such that the row `c 0` is indiscernible over `N`, the formula `φ(a; c 0 (0, ·))` is
true, and every element of the closure of `N` and the row `c 0` is a worse approximation of `a` than
some element of `N` (`P0086.Tame.exists_immediate_pattern`).

We construct an increasing sequence of substructures `N n`, elements `a n`, and numbers `r n > 0`
with the limit `0`, such that the array of the rows with `|i| < r n` is regular over `N n`, and such
that `N (n + 1)` contains the rows with `r (n + 1) ≤ |i| < r n` and better approximations of
`a (n + 1)` than all elements of `N n`.
-/

@[expose] public section

open Cardinal FirstOrder FirstOrder.Language IsLocalRing Set TauCeti ValuationSubring

namespace P0086.Tame

attribute [local instance] orderedGroupStructure Ring.compatibleRingOfRing

variable {L : Language.{0, 0}} {U : Type} [Field U] [L.Structure U] {f : valLang →ᴸ L}
  {W : ValuationSubring U} {β : Type}

/-- The rows `c i` with `|i| < r`. -/
def middleRows (c : ℚ → ℤ × β → U) (r : ℚ) (i : Ioo (-r) r) : ℤ × β → U := c i

/-- The entries of the rows `c i` with `r' ≤ |i| < r`. -/
def outerEntries (c : ℚ → ℤ × β → U) (r r' : ℚ) : Set U := entries c (Ioo (-r) r \ Ioo (-r') r')

omit [Field U] in
/-- If the sequence of the middle rows is indiscernible, then a shorter middle part is
indiscernible over the outer rows. -/
theorem isIndiscernibleSeq_outerEntries {A : Set U} {c : ℚ → ℤ × β → U} {r r' : ℚ} (hr : r' ≤ r)
    (hc : L.IsIndiscernibleSeq A (middleRows c r)) :
    L.IsIndiscernibleSeq (A ∪ outerEntries c r r') (middleRows c r') := by
  have h1 := isIndiscernibleSeq_union_entries hc
    (f := inclusion (Ioo_subset_Ioo (neg_le_neg hr) hr)) (fun i i' h => h)
    (Q := {i | (i : ℚ) ∉ Ioo (-r') r'}) fun i hi => by
      rcases le_or_gt (i : ℚ) (-r') with h | h
      · exact Or.inl fun t => h.trans_lt t.2.1
      · exact Or.inr fun t => t.2.2.trans_le (not_lt.1 fun h' => hi ⟨h, h'⟩)
  refine h1.mono (union_subset_union_right _ ?_)
  rintro _ ⟨i, hi, k, rfl⟩
  exact ⟨⟨i, hi.1⟩, hi.2, k, rfl⟩

omit [Field U] in
/-- The middle rows of a regular array are regular over the outer rows. -/
theorem isRegularArray_outerEntries {N : Set U} {c : ℚ → ℤ × β → U} {r r' : ℚ} (hr : r' ≤ r)
    (hc : IsRegularArray L N (middleRows c r)) :
    IsRegularArray L (N ∪ outerEntries c r r') (middleRows c r') := by
  let ι : Ioo (-r') r' → Ioo (-r) r := inclusion (Ioo_subset_Ioo (neg_le_neg hr) hr)
  refine ⟨fun i => (hc.row (ι i)).mono ?_, isIndiscernibleSeq_outerEntries hr hc.rows⟩
  rintro _ ((h | ⟨i', hi', k, rfl⟩) | ⟨i', hi', k, rfl⟩)
  · exact Or.inl h
  · exact Or.inr ⟨⟨i', hi'.1⟩, fun h => hi'.2 (by
      rw [show i' = i from congrArg Subtype.val h]
      exact i.2), k, rfl⟩
  · refine Or.inr ⟨ι i', fun h => hi' ?_, k, rfl⟩
    have h1 : ι i' = ι i := h
    have h2 : ((ι i' : Ioo (-r) r) : ℚ) = ι i := by rw [h1]
    exact Subtype.ext h2

/-! ### The iteration -/

variable {κ : Cardinal.{0}} [BigMonster L κ U] [RegularUncountable κ]

variable (L W κ) in
/-- A stage of the construction. -/
structure PatternStage (c : ℚ → ℤ × β → U) where
  /-- The substructure. -/
  N : L.Substructure U
  /-- The bound for the numbers of the rows. -/
  r : ℚ
  /-- The element. -/
  a : U
  small : SmallerThan κ (N : Set U)
  pos : 0 < r
  isRegularArray : IsRegularArray L (N : Set U) (middleRows c r)
  rows : L.IsIndiscernibleSeq ((N : Set U) ∪ {a}) (middleRows c r)

namespace PatternStage

variable {c : ℚ → ℤ × β → U}

/-- The relation between a stage and the next stage. -/
structure IsNext (W : ValuationSubring U) (x x' : PatternStage L κ c) : Prop where
  le : x.N ≤ x'.N
  r_eq : x'.r = x.r / 2
  outer : outerEntries c x.r x'.r ⊆ x'.N
  sameValuedType : SameValuedType W (columnClosure L (x.N : Set U) (middleRows c x.r)) x.a x'.a
  exists_closer (d : U) : d ∈ x.N → ∃ d' ∈ x'.N, W.valuation (x'.a - d') < W.valuation (x'.a - d)

variable [SmallerThan κ β]

/-- **The next stage.** -/
theorem exists_isNext (hW : IsSkolemExpansion f W) (hT : W.IsTame)
    (hres : (Language.ring.completeTheory (ResidueField W)).IsNTP2) (x : PatternStage L κ c)
    (hx : x.a ∉ x.N) : ∃ x' : PatternStage L κ c, x.IsNext W x' := by
  have := x.small
  have : Nonempty (Ioo (-x.r) x.r) := ⟨⟨0, neg_lt_zero.2 x.pos, x.pos⟩⟩
  obtain ⟨N₁, a₁, hN₁, hκ₁, hc₁, ha₁, haa₁, h₁⟩ := exists_closer (κ := κ) hW hT hres
    x.isRegularArray x.rows hx
  have hr : x.r / 2 ≤ x.r := (half_lt_self x.pos).le
  let N' := Substructure.closure L ((N₁ : Set U) ∪ outerEntries c x.r (x.r / 2))
  have hN' : (N₁ : Set U) ∪ outerEntries c x.r (x.r / 2) ⊆ N' := Substructure.subset_closure
  have : SmallerThan κ (outerEntries c x.r (x.r / 2)) := SmallerThan.entries
  refine ⟨⟨N', x.r / 2, a₁, smallerThan_closure (κ := κ) _, half_pos x.pos,
    (isRegularArray_outerEntries hr hc₁).closure, ?_⟩, hN₁.trans fun y hy => hN' (Or.inl hy), rfl,
      fun y hy => hN' (Or.inr hy), haa₁, fun d hd => ?_⟩
  · refine (isIndiscernibleSeq_closure (isIndiscernibleSeq_outerEntries hr ha₁)).mono
      (union_subset ?_ ?_)
    · refine Substructure.closure_mono (union_subset_union_left _ subset_union_left)
    · exact fun y hy => Substructure.subset_closure (Or.inl (Or.inr hy))
  · obtain ⟨d', hd', h⟩ := h₁ d hd
    exact ⟨d', hN' (Or.inl hd'), h⟩

/-- Suppose that `a` satisfies the formula `φ(x; c 0 (0, ·))`, and that no element satisfies `k` of
the formulas `φ(x; c 0 (j, ·))`. Then `a` does not lie in `N`. -/
theorem notMem (hW : IsSkolemExpansion f W) (x : PatternStage L κ c)
    {φ : valLang.Formula (Unit ⊕ β)} {k : ℕ}
    (hk : ∀ s : Finset ℤ, s.card = k →
      ¬ ∃ y : U, ∀ j ∈ s, W.Realize φ (Sum.elim (fun _ => y) fun b => c 0 (j, b)))
    (hx : W.Realize φ (Sum.elim (fun _ => x.a) fun b => c 0 (0, b))) : x.a ∉ x.N := by
  intro ha
  have := x.small
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq ℤ k
  refine hk s hs ⟨x.a, fun j _ => ?_⟩
  -- an automorphism that moves the columns and fixes `N`
  have h0 : (0 : ℚ) ∈ Ioo (-x.r) x.r := ⟨neg_lt_zero.2 x.pos, x.pos⟩
  obtain ⟨σ, hσ, hσc⟩ := ((x.isRegularArray.row ⟨0, h0⟩).mono subset_union_left).conjOver
    (κ := κ) 0 j
  have h1 := (σ.toElementaryEmbedding.map_formula (f.onFormula φ) _).2
    ((hW.realize_onFormula φ _).2 hx)
  refine (hW.realize_onFormula φ _).1 ?_
  convert h1 using 1
  funext z
  rcases z with z | b
  · exact (hσ _ ha).symm
  · exact (congrFun hσc b).symm

/-- **The sequence of the stages.** -/
theorem exists_seq (hW : IsSkolemExpansion f W) (hT : W.IsTame)
    (hres : (Language.ring.completeTheory (ResidueField W)).IsNTP2)
    {φ : valLang.Formula (Unit ⊕ β)} {k : ℕ}
    (hk : ∀ s : Finset ℤ, s.card = k →
      ¬ ∃ y : U, ∀ j ∈ s, W.Realize φ (Sum.elim (fun _ => y) fun b => c 0 (j, b)))
    (x₀ : PatternStage L κ c)
    (hx₀ : W.Realize φ (Sum.elim (fun _ => x₀.a) fun b => c 0 (0, b))) :
    ∃ x : ℕ → PatternStage L κ c, x 0 = x₀ ∧ ∀ n, (x n).IsNext W (x (n + 1)) ∧
      W.Realize φ (Sum.elim (fun _ => (x n).a) fun b => c 0 (0, b)) := by
  have hstep (x : {x : PatternStage L κ c //
      W.Realize φ (Sum.elim (fun _ => x.a) fun b => c 0 (0, b))}) :
      ∃ x' : {x : PatternStage L κ c //
        W.Realize φ (Sum.elim (fun _ => x.a) fun b => c 0 (0, b))}, x.1.IsNext W x'.1 := by
    obtain ⟨x', hx'⟩ := x.1.exists_isNext hW hT hres (x.1.notMem hW hk x.2)
    have h0 : (0 : ℚ) ∈ Ioo (-x.1.r) x.1.r := ⟨neg_lt_zero.2 x.1.pos, x.1.pos⟩
    exact ⟨⟨x', (hx'.sameValuedType.realize_iff φ fun b =>
      Substructure.subset_closure (Or.inr ⟨(⟨0, h0⟩, b), rfl⟩)).1 x.2⟩, hx'⟩
  choose g hg using hstep
  let x (n : ℕ) := g^[n] ⟨x₀, hx₀⟩
  refine ⟨fun n => (x n).1, rfl, fun n => ⟨?_, (x n).2⟩⟩
  have h1 : x (n + 1) = g (x n) := Function.iterate_succ_apply' g n _
  change (x n).1.IsNext W (x (n + 1)).1
  rw [h1]
  exact hg _

end PatternStage

/-! ### The limit -/

/-- The type of `a` over `C` determines which element of `C` is closer to `a`. -/
theorem SameValuedType.valuation_sub_lt_iff {C : Set U} {a b : U} (h : SameValuedType W C a b)
    {d d' : U} (hd : d ∈ C) (hd' : d' ∈ C) :
    W.valuation (a - d) < W.valuation (a - d') ↔ W.valuation (b - d) < W.valuation (b - d') := by
  obtain ⟨θ, -, hθ⟩ := ValuationSubring.exists_isQF_realize_iff_valuation_le.{_, 0}
    (MvPolynomial.X (Sum.inl ()) - MvPolynomial.X (Sum.inr 1) : MvPolynomial (Unit ⊕ Fin 2) ℤ)
    (MvPolynomial.X (Sum.inl ()) - MvPolynomial.X (Sum.inr 0))
  have key (x : U) : W.Realize θ (Sum.elim (fun _ => x) ![d, d']) ↔
      W.valuation (x - d') ≤ W.valuation (x - d) := by
    refine (hθ U W _).trans ?_
    simp only [map_sub, MvPolynomial.aeval_X]
    rfl
  have h1 := h.realize_iff θ (d := ![d, d']) fun k => by
    fin_cases k
    exacts [hd, hd']
  rw [← not_le, ← not_le, ← key, ← key, h1]

variable [SmallerThan κ β] {c : ℚ → ℤ × β → U}

include κ in
/-- **Patterns with an immediate extension.** Let `c` be an array of which some middle part is
regular over the small substructure `N₀`, let the sequence of the middle rows be indiscernible over
`N₀` and `a₀`, and let `a₀` satisfy the formula `φ(x; c 0 (0, ·))`. Suppose that no element
satisfies `k` of the formulas `φ(x; c 0 (j, ·))`. Then there are a small substructure `N` and an
element `a` that satisfies `φ(x; c 0 (0, ·))`, such that the row `c 0` is indiscernible over `N`,
and such that for every element `m` of the closure of `N` and the row `c 0` there is an element of
`N` that is closer to `a` than `m`. -/
theorem exists_immediate_pattern (hW : IsSkolemExpansion f W) (hT : W.IsTame)
    (hres : (Language.ring.completeTheory (ResidueField W)).IsNTP2)
    {φ : valLang.Formula (Unit ⊕ β)} {k : ℕ}
    (hk : ∀ s : Finset ℤ, s.card = k →
      ¬ ∃ y : U, ∀ j ∈ s, W.Realize φ (Sum.elim (fun _ => y) fun b => c 0 (j, b)))
    (x₀ : PatternStage L κ c)
    (hx₀ : W.Realize φ (Sum.elim (fun _ => x₀.a) fun b => c 0 (0, b))) :
    ∃ (N : L.Substructure U) (a : U), SmallerThan κ (N : Set U) ∧
      L.IsIndiscernibleSeq (N : Set U) (fun (j : ℤ) (b : β) => c 0 (j, b)) ∧
        W.Realize φ (Sum.elim (fun _ => a) fun b => c 0 (0, b)) ∧
          ∀ m ∈ Substructure.closure L ((N : Set U) ∪ range (c 0)),
            ∃ d ∈ N, W.valuation (a - d) < W.valuation (a - m) := by
  obtain ⟨x, -, hx⟩ := PatternStage.exists_seq hW hT hres hk x₀ hx₀
  have hsmall (n : ℕ) : SmallerThan κ ((x n).N : Set U) := (x n).small
  have hmono : Monotone fun n => (x n).N := monotone_nat_of_le_succ fun n => (hx n).1.le
  have hr (n : ℕ) : (x (n + 1)).r = (x n).r / 2 := (hx n).1.r_eq
  have hanti : Antitone fun n => (x n).r := antitone_nat_of_succ_le fun n => by
    rw [hr]
    exact (half_lt_self (x n).pos).le
  -- the closures of the columns form an increasing sequence
  let C (n : ℕ) := columnClosure L ((x n).N : Set U) (middleRows c (x n).r)
  have hC : Monotone C := monotone_nat_of_le_succ fun n => by
    refine Substructure.closure_le.2 (union_subset (fun y hy => Substructure.subset_closure
      (Or.inl ((hx n).1.le hy))) ?_)
    rintro _ ⟨⟨i, b⟩, rfl⟩
    by_cases hi : (i : ℚ) ∈ Ioo (-(x (n + 1)).r) (x (n + 1)).r
    · exact Substructure.subset_closure (Or.inr ⟨(⟨i, hi⟩, b), rfl⟩)
    · exact Substructure.subset_closure (Or.inl ((hx n).1.outer ⟨i, ⟨i.2, hi⟩, _, rfl⟩))
  have hCtype (n l : ℕ) (hnl : n ≤ l) : SameValuedType W (C n) (x n).a (x l).a := by
    induction l, hnl using Nat.le_induction with
    | base => exact .refl _
    | succ l hnl ih => exact ih.trans ((hx l).1.sameValuedType.mono (hC hnl))
  -- the limit of the elements
  have hCsmall (n : ℕ) : SmallerThan κ (C n) := smallerThan_closure (κ := κ)
    (((x n).N : Set U) ∪ range fun p : Ioo (-(x n).r) (x n).r × β => middleRows c (x n).r p.1
      (0, p.2))
  obtain ⟨a, ha⟩ : ∃ a : U, ∀ n, SameValuedType W (C n) (x n).a a := by
    classical
    let Λ := Σ n : ℕ, {ψ : valLang.Formula (Unit ⊕ C n) //
      W.Realize ψ (Sum.elim (fun _ => (x n).a) fun m => (m : U))}
    let d (p : Σ n, C n) : U := p.2
    let θ (p : Λ) : L.Formula (Unit ⊕ Σ n, C n) :=
      (f.onFormula p.2.1).relabel (Sum.map id fun m => ⟨p.1, m⟩)
    have hθ (p : Λ) (a : Unit → U) : (θ p).Realize (Sum.elim a d) ↔
        W.Realize p.2.1 (Sum.elim a fun m => (m : U)) := by
      rw [Formula.realize_relabel, Sum.elim_comp_map]
      exact hW.realize_onFormula p.2.1 _
    obtain ⟨a, ha⟩ := exists_forall_realize_of_finset (κ := κ) (d := d) (φ := θ) fun s => by
      refine ⟨fun _ => (x (s.sup Sigma.fst)).a, fun p hp => (hθ p _).2 ?_⟩
      exact (hCtype p.1 _ (Finset.le_sup (f := Sigma.fst) hp) p.2.1).1 p.2.2
    let := W.valStructure
    exact ⟨a (), fun n => .of_forall_imp fun ψ hψ => (hθ ⟨n, ψ, hψ⟩ a).1 (ha ⟨n, ψ, hψ⟩)⟩
  let N : L.Substructure U := ⨆ n, (x n).N
  have hN {y : U} : y ∈ N ↔ ∃ n, y ∈ (x n).N := Substructure.mem_iSup_of_directed hmono.directed_le
  have hNcoe : (N : Set U) = ⋃ n, ((x n).N : Set U) := by
    ext y
    rw [SetLike.mem_coe, hN, mem_iUnion]
    rfl
  have h0 (n : ℕ) : (0 : ℚ) ∈ Ioo (-(x n).r) (x n).r := ⟨neg_lt_zero.2 (x n).pos, (x n).pos⟩
  -- no element of `N` is a best approximation
  have hbest (d : U) (hd : d ∈ N) : ∃ d' ∈ N, W.valuation (a - d') < W.valuation (a - d) := by
    obtain ⟨n, hn⟩ := hN.1 hd
    obtain ⟨d', hd', h⟩ := (hx n).1.exists_closer d hn
    refine ⟨d', hN.2 ⟨n + 1, hd'⟩, ((ha (n + 1)).valuation_sub_lt_iff ?_ ?_).1 h⟩
    · exact Substructure.subset_closure (Or.inl hd')
    · exact Substructure.subset_closure (Or.inl ((hx n).1.le hn))
  refine ⟨N, a, ?_, ?_, ?_, fun m hm => ?_⟩
  · rw [hNcoe]
    infer_instance
  · rw [hNcoe]
    exact IsIndiscernibleSeq.iUnion_of_monotone hmono fun n =>
      ((x n).isRegularArray.row ⟨0, h0 n⟩).mono subset_union_left
  · exact ((ha 0).realize_iff φ fun b =>
      Substructure.subset_closure (Or.inr ⟨(⟨0, h0 0⟩, b), rfl⟩)).1 (hx 0).2
  by_contra! hbad
  have hlt (d : U) (hd : d ∈ N) : W.valuation (a - m) < W.valuation (a - d) := by
    obtain ⟨d', hd', h⟩ := hbest d hd
    exact (hbad d' hd').trans_lt h
  -- the elements `M i` that are given by the rows `c i` and the term for `m`
  obtain ⟨t₀, ht₀⟩ := Substructure.mem_closure_iff_exists_term.1 hm
  choose z hz using fun y : ↥((N : Set U) ∪ range (c 0)) =>
    show ∃ z : N ⊕ (ℤ × β), Sum.elim (fun y : N => (y : U)) (c 0) z = y by
      rcases y with ⟨y, hy | ⟨p, rfl⟩⟩
      exacts [⟨Sum.inl ⟨y, hy⟩, rfl⟩, ⟨Sum.inr p, rfl⟩]
  obtain ⟨p, w, t, ht⟩ := exists_terms_fin (M := U) fun _ : Fin 1 => t₀.relabel z
  let M (i : ℚ) : U := (t 0).realize (Sum.elim (fun y : N => (y : U)) (c i) ∘ w)
  have hM0 : M 0 = m := by
    refine (ht 0 _).trans ?_
    rw [Term.realize_relabel, show Sum.elim (fun y : N => (y : U)) (c 0) ∘ z = _ from funext hz]
    exact ht₀
  -- the elements of `N` that occur in the term
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, ∀ l (y : N), w l = Sum.inl y → (y : U) ∈ (x n₀).N := by
    choose n hn using fun y : N => hN.1 y.2
    refine ⟨Finset.univ.sup fun l => Sum.elim n (fun _ => 0) (w l), fun l y hy => ?_⟩
    refine hmono (Finset.le_sup_of_le (f := fun l => Sum.elim n (fun _ => 0) (w l))
      (Finset.mem_univ l) ?_) (hn y)
    simp only [hy, Sum.elim_inl, le_refl]
  have hMmem {n : ℕ} (hn : n₀ ≤ n) {i : ℚ} (hi : ∀ k, c i k ∈ (x n).N) : M i ∈ (x n).N := by
    refine (t 0).realize_mem _ fun l => ?_
    rcases h : w l with y | k
    · simp only [Function.comp_apply, h]
      exact hmono hn (hn₀ l y h)
    · simp only [Function.comp_apply, h]
      exact hi k
  -- automorphisms that move the rows
  have hauto {n : ℕ} (hn : n₀ ≤ n) {J : Type} [Countable J] {e e' : J → Ioo (-(x n).r) (x n).r}
      (he : ∀ j j', e j < e j' ↔ e' j < e' j') : ∃ τ : U ≃+* U,
        (∀ y z, W.valuation (τ y) < W.valuation (τ z) ↔ W.valuation y < W.valuation z) ∧
          (∀ y ∈ (x n).N, τ y = y) ∧ ∀ j, τ (M (e j)) = M (e' j) := by
    obtain ⟨σ, hσ, hσc⟩ := (x n).isRegularArray.rows.exists_fixes (κ := κ) he
    obtain ⟨τ, hτ, hτW⟩ := hW.exists_ringEquiv σ
    refine ⟨τ, fun y z => ?_, fun y hy => (hτ y).trans (hσ y hy), fun j => ?_⟩
    · have h1 := W.valuation_comap_lt_iff (τ : U →+* U) (x := y) (y := z)
      rw [hτW] at h1
      exact h1.symm
    · rw [hτ]
      refine (HomClass.realize_term σ (t := t 0)).symm.trans ?_
      refine congrArg (fun v => (t 0).realize v) (funext fun l => ?_)
      change σ (Sum.elim _ _ (w l)) = Sum.elim _ _ (w l)
      rcases h : w l with y | k
      · exact hσ _ (hmono hn (hn₀ l y h))
      · exact congrFun (hσc j) k
  -- two rows on both sides of the row `c 0` that have been added to `N`
  let r := (x (n₀ + 1)).r
  have hr0 : 0 < r := (x (n₀ + 1)).pos
  have hrr : r < (x n₀).r := by
    rw [show r = _ from hr n₀]
    exact half_lt_self (x n₀).pos
  have hi₁ : -r ∈ Ioo (-(x n₀).r) (x n₀).r :=
    ⟨neg_lt_neg hrr, (neg_lt_zero.2 hr0).trans (hr0.trans hrr)⟩
  have hi₂ : r ∈ Ioo (-(x n₀).r) (x n₀).r := ⟨(neg_lt_zero.2 (hr0.trans hrr)).trans hr0, hrr⟩
  have hM₁ : M (-r) ∈ (x (n₀ + 1)).N := hMmem n₀.le_succ fun k =>
    (hx n₀).1.outer ⟨-r, ⟨hi₁, fun h => lt_irrefl _ h.1⟩, k, rfl⟩
  have hM₂ : M r ∈ (x (n₀ + 1)).N := hMmem n₀.le_succ fun k =>
    (hx n₀).1.outer ⟨r, ⟨hi₂, fun h => lt_irrefl _ h.2⟩, k, rfl⟩
  -- an element `d` of `N` that is closer to `a` than the elements of these two rows
  obtain ⟨d, hd, hd₁, hd₂⟩ : ∃ d ∈ N, W.valuation (a - d) < W.valuation (a - M (-r)) ∧
      W.valuation (a - d) < W.valuation (a - M r) := by
    obtain ⟨d₁, hd₁, h₁⟩ := hbest _ (hN.2 ⟨_, hM₁⟩)
    obtain ⟨d₂, hd₂, h₂⟩ := hbest _ (hN.2 ⟨_, hM₂⟩)
    rcases le_total (W.valuation (a - d₁)) (W.valuation (a - d₂)) with h | h
    exacts [⟨d₁, hd₁, h₁, h.trans_lt h₂⟩, ⟨d₂, hd₂, h.trans_lt h₁, h₂⟩]
  have hmv (d : U) (hd : d ∈ N) : W.valuation (m - d) = W.valuation (a - d) := by
    rw [show m - d = (a - d) - (a - m) by ring]
    exact Valuation.map_sub_eq_of_lt_left _ (hlt d hd)
  have hd₁' : W.valuation (M 0 - d) < W.valuation (M 0 - M (-r)) := by
    rwa [hM0, hmv d hd, hmv _ (hN.2 ⟨_, hM₁⟩)]
  have hd₂' : W.valuation (M 0 - d) < W.valuation (M 0 - M r) := by
    rwa [hM0, hmv d hd, hmv _ (hN.2 ⟨_, hM₂⟩)]
  obtain ⟨n₁, hn₁⟩ := hN.1 hd
  let n := max n₁ (n₀ + 1)
  have hdn : d ∈ (x n).N := hmono (le_max_left _ _) hn₁
  have hM₁n : M (-r) ∈ (x n).N := hmono (le_max_right n₁ (n₀ + 1)) hM₁
  have hM₂n : M r ∈ (x n).N := hmono (le_max_right n₁ (n₀ + 1)) hM₂
  have hn₀n : n₀ ≤ n := n₀.le_succ.trans (le_max_right _ _)
  -- a row between `c 0` and `c r`
  let s := (x n).r / 2
  have hs0 : 0 < s := half_pos (x n).pos
  have hsn : s < (x n).r := half_lt_self (x n).pos
  have hsr : s < r := hsn.trans_le (hanti (le_max_right n₁ (n₀ + 1)))
  obtain ⟨τ, hτ, hτN, hτM⟩ := hauto hn₀n (J := Unit) (e := fun _ => ⟨0, h0 n⟩)
    (e' := fun _ => ⟨s, (neg_lt_zero.2 (x n).pos).trans hs0, hsn⟩) fun _ _ => by simp
  have hτ0 : τ (M 0) = M s := hτM ()
  have hs₁ : W.valuation (M s - d) < W.valuation (M s - M (-r)) := by
    have h1 := (hτ _ _).2 hd₁'
    rwa [map_sub τ, map_sub τ, hτ0, hτN d hdn, hτN _ hM₁n] at h1
  have hs₂ : W.valuation (M s - d) < W.valuation (M s - M r) := by
    have h1 := (hτ _ _).2 hd₂'
    rwa [map_sub τ, map_sub τ, hτ0, hτN d hdn, hτN _ hM₂n] at h1
  -- the distance of the two rows in the middle is smaller than the distances to the outer rows
  have hdist {y z e : U} (h1 : W.valuation (y - d) < W.valuation (y - e))
      (h2 : W.valuation (z - d) < W.valuation (z - e)) :
      W.valuation (y - z) < W.valuation (y - e) := by
    have h3 {y : U} (h : W.valuation (y - d) < W.valuation (y - e)) :
        W.valuation (d - e) = W.valuation (y - e) := by
      rw [show d - e = (y - e) - (y - d) by ring]
      exact Valuation.map_sub_eq_of_lt_left _ h
    rw [show y - z = (y - d) - (z - d) by ring]
    refine Valuation.map_sub_lt _ h1 ?_
    rwa [← h3 h1, h3 h2]
  have hA := hdist hd₁' hs₁
  have hB := hdist hs₂ hd₂'
  -- the rows `-r < 0 < s` and `0 < s < r` have the same type
  have hmono₃ {a b c : Ioo (-(x n₀).r) (x n₀).r} (h1 : a < b) (h2 : b < c) :
      StrictMono ![a, b, c] := by
    intro j j' hj
    fin_cases j <;> fin_cases j' <;>
      first
      | exact absurd hj (by decide)
      | exact h1
      | exact h2
      | exact h1.trans h2
  obtain ⟨τ', hτ', -, hτM'⟩ := hauto le_rfl (J := Fin 3)
    (e := ![⟨-r, hi₁⟩, ⟨0, h0 n₀⟩, ⟨s, (neg_lt_zero.2 (x n₀).pos).trans hs0, hsr.trans hrr⟩])
    (e' := ![⟨0, h0 n₀⟩, ⟨s, (neg_lt_zero.2 (x n₀).pos).trans hs0, hsr.trans hrr⟩, ⟨r, hi₂⟩])
    fun j j' => (hmono₃ (show (⟨-r, hi₁⟩ : Ioo _ _) < ⟨0, h0 n₀⟩ from neg_lt_zero.2 hr0)
      (show (⟨0, h0 n₀⟩ : Ioo _ _) < ⟨s, _⟩ from hs0)).lt_iff_lt.trans
        (hmono₃ (show (⟨0, h0 n₀⟩ : Ioo _ _) < ⟨s, _⟩ from hs0)
          (show (⟨s, _⟩ : Ioo _ _) < ⟨r, hi₂⟩ from hsr)).lt_iff_lt.symm
  have h1 := (hτ' _ _).2 hA
  rw [map_sub τ', map_sub τ', show τ' (M 0) = M s from hτM' 1, show τ' (M s) = M r from hτM' 2,
    show τ' (M (-r)) = M 0 from hτM' 0] at h1
  exact lt_asymm h1 hB

end P0086.Tame
