module

public import Formalized.P0086.Tame.SortFormula
import Mathlib.Data.Finset.Max
import Mathlib.Order.CountableDenseLinearOrder

/-!
# P0086: solutions for all paths through an array

Let `(c i)`, for `i` in a dense linear order `I`, be an array of tuples in a monster model `M` of
the language `L`. The row `c i` consists of the tuples `c i (j, ·)`, for `j ∈ ℤ`. The array is
*regular* over the set `N` if every row is indiscernible over `N` and all other rows, and if the
sequence of the rows is indiscernible over `N` (`P0086.Tame.IsRegularArray`).

Let `δ : M → D` be a definable quotient whose theory is NTP₂, and let `y` be a tuple such that the
sequence of the rows is indiscernible over `N` and `y`. We show that there is a tuple `g` such that
`δ g` has the same type over every path through the array as `δ y` has over the column with the
number `0` (`P0086.Tame.exists_forall_path`).
-/

@[expose] public section

open Cardinal FirstOrder FirstOrder.Language Set

universe u v u' v' w w' u₁ u₂ u₃

namespace P0086.Tame

/-! ### Sequences in dense orders -/

/-- In a dense linear order there is an increasing sequence `(f t)`, for `t ∈ ℤ`, with `f 0 = q`
between two given elements `l < q` and `r > q`. -/
theorem exists_strictMono_int {I : Type*} [LinearOrder I] [DenselyOrdered I] {l q r : I}
    (hl : l < q) (hr : q < r) :
    ∃ f : ℤ → I, StrictMono f ∧ f 0 = q ∧ ∀ t, l < f t ∧ f t < r := by
  have : Nontrivial (Ioo l q) := by
    obtain ⟨a, ha, ha'⟩ := exists_between hl
    obtain ⟨b, hb, hb'⟩ := exists_between ha'
    exact ⟨⟨a, ha, ha'⟩, ⟨b, ha.trans hb, hb'⟩, fun h => hb.ne (congrArg Subtype.val h)⟩
  have : Nontrivial (Ioo q r) := by
    obtain ⟨a, ha, ha'⟩ := exists_between hr
    obtain ⟨b, hb, hb'⟩ := exists_between ha'
    exact ⟨⟨a, ha, ha'⟩, ⟨b, ha.trans hb, hb'⟩, fun h => hb.ne (congrArg Subtype.val h)⟩
  obtain ⟨f₁⟩ := Order.embedding_from_countable_to_dense ℤ (Ioo l q)
  obtain ⟨f₂⟩ := Order.embedding_from_countable_to_dense ℤ (Ioo q r)
  let f (t : ℤ) : I := if t < 0 then f₁ t else if t = 0 then q else f₂ t
  have h1 {t : ℤ} (ht : t < 0) : f t = f₁ t := ite_eq_left ht
  have h0 : f 0 = q := by simp [f]
  have h2 {t : ℤ} (ht : 0 < t) : f t = f₂ t := by simp [f, ht.not_gt, ht.ne']
  refine ⟨f, fun s t hst => ?_, h0, fun t => ?_⟩
  · rcases lt_trichotomy s 0 with hs | rfl | hs
    · rcases lt_trichotomy t 0 with ht | rfl | ht
      · rw [h1 hs, h1 ht]
        exact f₁.strictMono hst
      · rw [h1 hs, h0]
        exact (f₁ s).2.2
      · rw [h1 hs, h2 ht]
        exact (f₁ s).2.2.trans (f₂ t).2.1
    · rw [h0, h2 hst]
      exact (f₂ t).2.1
    · rw [h2 hs, h2 (hs.trans hst)]
      exact f₂.strictMono hst
  · rcases lt_trichotomy t 0 with ht | rfl | ht
    · rw [h1 ht]
      exact ⟨(f₁ t).2.1, (f₁ t).2.2.trans hr⟩
    · rw [h0]
      exact ⟨hl, hr⟩
    · rw [h2 ht]
      exact ⟨hl.trans (f₂ t).2.1, (f₂ t).2.2⟩

/-- An element of a dense linear order without endpoints lies in an open interval that contains no
other element of a given finite set. -/
theorem exists_lt_lt_forall_mem {I : Type*} [LinearOrder I] [NoMinOrder I] [NoMaxOrder I]
    (Q : Finset I) (q : I) :
    ∃ l r, l < q ∧ q < r ∧ ∀ i ∈ Q, (i < q → i ≤ l) ∧ (q < i → r ≤ i) := by
  obtain ⟨l₀, hl₀⟩ := exists_lt q
  obtain ⟨r₀, hr₀⟩ := exists_gt q
  refine ⟨(insert l₀ {i ∈ Q | i < q}).max' (Finset.insert_nonempty _ _),
    (insert r₀ {i ∈ Q | q < i}).min' (Finset.insert_nonempty _ _), ?_, ?_, fun i hi => ⟨?_, ?_⟩⟩
  · refine (Finset.max'_lt_iff _ _).2 fun i hi => ?_
    rcases Finset.mem_insert.1 hi with rfl | hi
    exacts [hl₀, (Finset.mem_filter.1 hi).2]
  · refine (Finset.lt_min'_iff _ _).2 fun i hi => ?_
    rcases Finset.mem_insert.1 hi with rfl | hi
    exacts [hr₀, (Finset.mem_filter.1 hi).2]
  · exact fun h => Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hi, h⟩))
  · exact fun h => Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hi, h⟩))

/-- An increasing subsequence of an indiscernible sequence is indiscernible over the members of the
sequence that lie before or after the subsequence. -/
theorem isIndiscernibleSeq_union_entries {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {I : Type u₁} [LinearOrder I] {J : Type u₂} [LinearOrder J] {γ : Type u₃} {N : Set M}
    {c : I → γ → M} (hc : L.IsIndiscernibleSeq N c) {f : J → I} (hf : StrictMono f) {Q : Set I}
    (hQ : ∀ i ∈ Q, (∀ t, i < f t) ∨ ∀ t, f t < i) :
    L.IsIndiscernibleSeq (N ∪ entries c Q) fun t => c (f t) := by
  refine isIndiscernibleSeq_iff_sameTypeOver.2 fun n k k' hk hk' => ?_
  have h1 := hc.sameTypeOver (e := Sum.elim (fun x : Fin n => f (k x)) ((↑) : Q → I))
    (e' := Sum.elim (fun x : Fin n => f (k' x)) ((↑) : Q → I)) fun j j' => by
      rcases j with j | j <;> rcases j' with j' | j'
      · exact (hf.comp hk).lt_iff_lt.trans (hf.comp hk').lt_iff_lt.symm
      · rcases hQ j' j'.2 with h | h
        · exact iff_of_false (h _).not_gt (h _).not_gt
        · exact iff_of_true (h _) (h _)
      · rcases hQ j j.2 with h | h
        · exact iff_of_true (h _) (h _)
        · exact iff_of_false (h _).not_gt (h _).not_gt
      · exact Iff.rfl
  refine SameTypeOver.of_forall_exists h1 (fun x => Or.inl ⟨(Sum.inl x.1, x.2), rfl, rfl⟩) ?_
  rintro d (hd | ⟨i, hi, k, rfl⟩)
  · exact Or.inr hd
  · exact Or.inl ⟨(Sum.inr ⟨i, hi⟩, k), rfl, rfl⟩

/-! ### Regular arrays -/

variable {L : Language.{u, v}} {L' : Language.{u', v'}} {M : Type w} {D : Type w'} [L.Structure M]
  [L'.Structure D] {I : Type u₁} [LinearOrder I] {β : Type u₂} {Δ : Type u₃}

variable (L) in
/-- The array `c` is **regular** over the set `N`: every row is indiscernible over `N` and all other
rows, and the sequence of the rows is indiscernible over `N`. -/
structure IsRegularArray (N : Set M) (c : I → ℤ × β → M) : Prop where
  row (i : I) : L.IsIndiscernibleSeq (N ∪ entries c {i}ᶜ) fun (j : ℤ) (b : β) => c i (j, b)
  rows : L.IsIndiscernibleSeq N c

/-- The entries of an array at the columns with the numbers `ζ i`, and the elements of the set `N`.
-/
def pathValue {N : Set M} (c : I → ℤ × β → M) (ζ : I → ℤ) : N ⊕ (I × β) → M :=
  Sum.elim (↑) fun p => c p.1 (ζ p.1, p.2)

/-- The change of the rows by a map `κ`. -/
def shiftRow {N : Set M} (κ : I → I) : N ⊕ (I × β) → N ⊕ (I × β) :=
  Sum.map id fun p => (κ p.1, p.2)

/-- The rows that occur in a variable. -/
def rowsOf {N : Set M} : N ⊕ (I × β) → Finset I :=
  Sum.elim (fun _ => ∅) fun p => {p.1}

/-- Let the sequence of the rows be indiscernible over `N` and `y`. Then the truth of a formula
about `y` and a column does not change if the rows are moved by an increasing map. -/
theorem realize_shiftRow_iff {N : Set M} {c : I → ℤ × β → M} {y : Δ → M}
    (hy : L.IsIndiscernibleSeq (N ∪ range y) c) {α ρ : Type*} (Φ : L.Formula (α ⊕ ρ)) (u : α → Δ)
    (w : ρ → N ⊕ (I × β)) (j : ℤ) {Q : Set I} (hQ : ∀ l, ∀ i ∈ rowsOf (w l), i ∈ Q) {κ : I → I}
    (hκ : StrictMonoOn κ Q) :
    Φ.Realize (Sum.elim (y ∘ u) (pathValue c (fun _ => j) ∘ shiftRow κ ∘ w)) ↔
      Φ.Realize (Sum.elim (y ∘ u) (pathValue c (fun _ => j) ∘ w)) := by
  have h1 := hy.sameTypeOver (e := fun i : Q => κ i) (e' := fun i : Q => (i : I)) fun i i' =>
    hκ.lt_iff_lt i.2 i'.2
  have key (l : ρ) : ∃ z : (Q × (ℤ × β)) ⊕ ↥(N ∪ range y),
      Sum.elim (fun x : Q × (ℤ × β) => c (κ x.1) x.2) (fun m : ↥(N ∪ range y) => (m : M)) z =
          pathValue c (fun _ => j) (shiftRow κ (w l)) ∧
        Sum.elim (fun x : Q × (ℤ × β) => c x.1 x.2) (fun m : ↥(N ∪ range y) => (m : M)) z =
          pathValue c (fun _ => j) (w l) := by
    rcases h : w l with m | ⟨i, b⟩
    · exact ⟨Sum.inr ⟨m, Or.inl m.2⟩, rfl, rfl⟩
    · exact ⟨Sum.inl (⟨i, hQ l i (by rw [h]; exact Finset.mem_singleton_self i)⟩, (j, b)), rfl, rfl⟩
  choose z hz hz' using key
  have h2 := h1 (Φ.relabel (Sum.elim (fun k => Sum.inr ⟨y (u k), Or.inr ⟨u k, rfl⟩⟩) z))
  rw [Formula.realize_relabel, Formula.realize_relabel, Sum.comp_elim, Sum.comp_elim] at h2
  rw [show pathValue c (fun _ => j) ∘ shiftRow κ ∘ w = _ from (funext hz).symm,
    show pathValue c (fun _ => j) ∘ w = _ from (funext hz').symm]
  exact h2

/-! ### Solutions for all paths -/

section Paths

variable {N : Set M} {c : I → ℤ × β → M} {y : Δ → M} {δ : M → D}

variable (L L') in
/-- A condition on tuples `g`: a sort formula that is true for `y` and the column with the number
`0`, and a path `ζ` that has the value `0` outside of the set `R` of rows. -/
structure PathCondition (δ : M → D) (c : I → ℤ × β → M) (N : Set M) (y : Δ → M) (R : Set I) where
  (n p : ℕ)
  Φ : L.Formula (Fin n ⊕ Fin p)
  u : Fin n → Δ
  w : Fin p → N ⊕ (I × β)
  ζ : I → ℕ
  isSortFormula : IsSortFormula L' δ Φ
  realize : Φ.Realize (Sum.elim (y ∘ u) (pathValue c (fun _ => 0) ∘ w))
  eq_zero : ∀ i ∉ R, ζ i = 0

/-- The tuple `g` satisfies the condition. -/
def PathCondition.Holds {R : Set I} (x : PathCondition L L' δ c N y R) (g : Δ → M) : Prop :=
  x.Φ.Realize (Sum.elim (g ∘ x.u) (pathValue c (fun i => x.ζ i) ∘ x.w))

variable {κ : Cardinal.{w}} [BigMonster L κ M] [RegularUncountable κ] [SmallerThan κ N]
  [SmallerThan κ I] [SmallerThan κ β] [SmallerThan κ Δ]

omit [LinearOrder I] in
include κ in
/-- Conditions are consistent if any finitely many of them are consistent. -/
theorem PathCondition.exists_forall_holds {ι : Type*} {R : Set I}
    (x : ι → PathCondition L L' δ c N y R) (h : ∀ s : Finset ι, ∃ g, ∀ k ∈ s, (x k).Holds g) :
    ∃ g, ∀ k, (x k).Holds g := by
  let d : N ⊕ (I × (ℤ × β)) → M := Sum.elim (↑) fun p => c p.1 p.2
  let φ (k : ι) : L.Formula (Δ ⊕ (N ⊕ (I × (ℤ × β)))) := (x k).Φ.relabel
    (Sum.map (x k).u (Sum.map id (fun p => (p.1, (((x k).ζ p.1 : ℤ), p.2))) ∘ (x k).w))
  have key (k : ι) (g : Δ → M) : (φ k).Realize (Sum.elim g d) ↔ (x k).Holds g := by
    rw [Formula.realize_relabel, Sum.elim_comp_map, ← Function.comp_assoc]
    refine iff_of_eq (congrArg (fun f => Formula.Realize _ (Sum.elim _ (f ∘ _))) (funext ?_))
    rintro (m | p) <;> rfl
  obtain ⟨g, hg⟩ := exists_forall_realize_of_finset (κ := κ) (d := d) (φ := φ) fun s => by
    obtain ⟨g, hg⟩ := h s
    exact ⟨g, fun k hk => (key k g).2 (hg k hk)⟩
  exact ⟨g, fun k => (key k g).1 (hg k)⟩

variable [DenselyOrdered I] [NoMinOrder I] [NoMaxOrder I] [Nonempty D]

include κ in
/-- **Adding one row.** If the conditions with paths that are supported on `R` are consistent, then
this is also true for the set of rows `insert q R`. -/
theorem PathCondition.exists_forall_holds_insert (hδ : IsSortProjection L L' δ)
    (hD : (L'.completeTheory D).IsNTP2) (hc : IsRegularArray L N c)
    (hy : L.IsIndiscernibleSeq (N ∪ range y) c) {R : Finset I} {q : I}
    (hR : ∃ g, ∀ x : PathCondition L L' δ c N y R, x.Holds g) :
    ∃ g, ∀ x : PathCondition L L' δ c N y (insert q R : Set I), x.Holds g := by
  classical
  obtain ⟨g₁, hg₁⟩ := hR
  refine exists_forall_holds (κ := κ) id fun s => ?_
  -- the rows that occur, and a sequence of rows around `q`
  let Q : Finset I := insert q (R ∪ s.biUnion fun x => Finset.univ.biUnion fun l => rowsOf (x.w l))
  have hQ {x} (hx : x ∈ s) (l : Fin x.p) {i : I} (hi : i ∈ rowsOf (x.w l)) : i ∈ Q :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_biUnion.2
      ⟨x, hx, Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, hi⟩⟩))
  obtain ⟨a, b, ha, hb, hab⟩ := exists_lt_lt_forall_mem Q q
  obtain ⟨r, hr, hr0, hrab⟩ := exists_strictMono_int ha hb
  have hgap (i : I) (hi : i ∈ Q) (hiq : i ≠ q) : (∀ t, i < r t) ∨ ∀ t, r t < i := by
    rcases lt_or_gt_of_ne hiq with h | h
    · exact Or.inl fun t => ((hab i hi).1 h).trans_lt (hrab t).1
    · exact Or.inr fun t => (hrab t).2.trans_le ((hab i hi).2 h)
  have hrQ (t : ℤ) (ht : t ≠ 0) : r t ∉ Q := by
    intro h
    have h1 : r t ≠ q := fun h1 => ht (hr.injective (h1.trans hr0.symm))
    rcases hgap _ h h1 with h2 | h2
    exacts [lt_irrefl _ (h2 t), lt_irrefl _ (h2 t)]
  let μ (t : ℤ) : I → I := Function.update id q (r t)
  have hμ (t : ℤ) : StrictMonoOn (μ t) (Q : Set I) := by
    intro i hi i' hi' hii'
    rcases eq_or_ne i q with rfl | hiq
    · have h1 : μ t i = r t := Function.update_self _ _ _
      have h2 : μ t i' = i' := Function.update_of_ne hii'.ne' _ _
      rw [h1, h2]
      rcases hgap i' hi' hii'.ne' with h | h
      · exact absurd (hr0 ▸ h 0) hii'.not_gt
      · exact h t
    · have h1 : μ t i = i := Function.update_of_ne hiq _ _
      rw [h1]
      rcases eq_or_ne i' q with rfl | hiq'
      · rw [show μ t i' = r t from Function.update_self _ _ _]
        rcases hgap i hi hiq with h | h
        · exact h t
        · exact absurd (hr0 ▸ h 0) hii'.not_gt
      · rwa [show μ t i' = i' from Function.update_of_ne hiq' _ _]
  -- the combination of the conditions in `s`
  let col (x : PathCondition L L' δ c N y (insert q R : Set I)) (j : ℤ) : I → ℤ :=
    Function.update (fun i => (x.ζ i : ℤ)) q j
  let e (t : ℤ) (z : Σ x : s, Fin x.1.p) : M :=
    pathValue c (col z.1 0) (shiftRow (μ t) (z.1.1.w z.2))
  let f (j : ℕ) (z : Σ x : s, Fin x.1.p) : M := pathValue c (col z.1 j) (z.1.1.w z.2)
  let Θ : L.Formula (Δ ⊕ (Σ x : s, Fin x.1.p)) :=
    Formula.iInf fun x : s => x.1.Φ.relabel (Sum.map x.1.u fun l => ⟨x, l⟩)
  have hΘ (g : Δ → M) (v : (Σ x : s, Fin x.1.p) → M) : Θ.Realize (Sum.elim g v) ↔
      ∀ x : s, x.1.Φ.Realize (Sum.elim (g ∘ x.1.u) fun l => v ⟨x, l⟩) := by
    rw [Formula.realize_iInf]
    exact forall_congr' fun x => by
      rw [Formula.realize_relabel, Sum.elim_comp_map]
      rfl
  -- every member is constant, or it belongs to the row `q`
  let A₀ : Set M := N ∪ entries c ((Q : Set I) \ {q})
  have hcase (z : Σ x : s, Fin x.1.p) : ∃ h : A₀ ⊕ β,
      (∀ t, e t z = Sum.elim (↑) (fun b => c (r t) (0, b)) h) ∧
        ∀ j : ℕ, f j z = Sum.elim (↑) (fun b => c q ((j : ℤ), b)) h := by
    obtain ⟨x, l⟩ := z
    rcases h : x.1.w l with m | ⟨i, b⟩
    · exact ⟨Sum.inl ⟨m, Or.inl m.2⟩, fun t => by simp only [e, h]; rfl,
        fun j => by simp only [f, h]; rfl⟩
    · rcases eq_or_ne i q with rfl | hiq
      · refine ⟨Sum.inr b, fun t => ?_, fun j => ?_⟩
        · have h1 : col x 0 (r t) = 0 := by
            rcases eq_or_ne t 0 with rfl | ht
            · rw [hr0]
              exact Function.update_self _ _ _
            · have h2 := hrQ t ht
              have h3 : r t ∉ (insert i R : Set I) := fun h => h2 (by
                rcases h with h | h
                exacts [Finset.mem_insert.2 (Or.inl h),
                  Finset.mem_insert_of_mem (Finset.mem_union_left _ h)])
              exact (Function.update_of_ne (fun h => h3 (Or.inl h)) _ _).trans
                (by rw [x.1.eq_zero _ h3]; rfl)
          simp only [e, h]
          change c (μ t i) (col x 0 (μ t i), b) = _
          rw [show μ t i = r t from Function.update_self _ _ _, h1]
          rfl
        · simp only [f, h]
          change c i (col x j i, b) = _
          rw [show col x j i = j from Function.update_self _ _ _]
          rfl
      · have h1 (j : ℤ) : col x j i = x.1.ζ i := Function.update_of_ne hiq _ _
        have hiQ : i ∈ Q := hQ x.2 l (by rw [h]; exact Finset.mem_singleton_self i)
        refine ⟨Sum.inl ⟨c i (x.1.ζ i, b), Or.inr ⟨i, ⟨hiQ, hiq⟩, _, rfl⟩⟩, fun t => ?_,
          fun j => ?_⟩
        · simp only [e, h]
          change c (μ t i) (col x 0 (μ t i), b) = _
          rw [show μ t i = i from Function.update_of_ne hiq _ _, h1]
          rfl
        · simp only [f, h]
          change c i (col x j i, b) = _
          rw [h1]
          rfl
  choose h he hf using hcase
  -- the two sequences are indiscernible
  have hA₀ : A₀ ⊆ N ∪ entries c {q}ᶜ := union_subset_union_right _ (entries_mono fun i hi => hi.2)
  have he' : L.IsIndiscernibleSeq ∅ e := by
    have h1 := (isIndiscernibleSeq_union_entries hc.rows hr (Q := (Q : Set I) \ {q})
      fun i hi => hgap i hi.1 hi.2).comp_right fun b : β => ((0 : ℤ), b)
    have h2 := (IsIndiscernibleSeq.sumElim_const (c := ((↑) : A₀ → M)) (C := A₀) (by
      rwa [Subtype.range_coe, union_self])).comp_right h
    refine IsIndiscernibleSeq.mono (D := A₀) ?_ (empty_subset _)
    convert h2 using 1
    exact funext fun t => funext fun z => he z t
  have hf' : L.IsIndiscernibleSeq (entries e {0}ᶜ) f := by
    have h1 := isIndiscernibleSeq_union_entries (hc.row q) (f := ((↑) : ℕ → ℤ))
      (fun a b h => Int.ofNat_lt.2 h) (Q := ∅) fun i hi => hi.elim
    have h2 := (IsIndiscernibleSeq.sumElim_const (c := ((↑) : A₀ → M))
      (C := N ∪ entries c {q}ᶜ) (h1.mono (by
        rw [Subtype.range_coe]
        exact union_subset subset_union_left (hA₀.trans subset_union_left)))).comp_right h
    refine IsIndiscernibleSeq.mono (D := N ∪ entries c {q}ᶜ) ?_ ?_
    · convert h2 using 1
      exact funext fun j => funext fun z => hf z j
    · rintro _ ⟨t, ht, z, rfl⟩
      rw [he z t]
      rcases h z with a | b
      · exact hA₀ a.2
      · exact Or.inr ⟨r t, fun h1 => hrQ t ht (h1 ▸ Finset.mem_insert_self _ _), _, rfl⟩
  have h₀ : f 0 = e 0 := by
    funext z
    rw [hf z 0, he z 0, hr0]
    rfl
  obtain ⟨g, hg⟩ := IsSortFormula.exists_forall_realize hδ hD (Φ := Θ)
    (.iInf fun x => x.1.isSortFormula.relabel _ _) h₀ he' hf' (fun s' => ⟨g₁, fun t _ => by
      refine (hΘ _ _).2 fun x => ?_
      -- the condition with the moved rows
      have h1 := hg₁ ⟨x.1.n, x.1.p, x.1.Φ, x.1.u, shiftRow (μ t) ∘ x.1.w,
        Function.update x.1.ζ q 0, x.1.isSortFormula, (realize_shiftRow_iff hy x.1.Φ x.1.u x.1.w 0
          (fun l i hi => hQ x.2 l hi) (hμ t)).2 x.1.realize, fun i hi => by
            rcases eq_or_ne i q with rfl | hiq
            · exact Function.update_self _ _ _
            · exact (Function.update_of_ne hiq _ _).trans (x.1.eq_zero i fun h => by
                rcases h with h | h
                exacts [hiq h, hi h])⟩
      have h2 : (fun i => ((Function.update x.1.ζ q 0 i : ℕ) : ℤ)) = col x 0 := by
        funext i
        rcases eq_or_ne i q with rfl | hiq
        · simp [col]
        · simp [col, Function.update_of_ne hiq]
      rw [Holds, h2] at h1
      exact h1⟩) (s.image fun x => x.ζ q)
  refine ⟨g, fun x hx => ?_⟩
  have h1 := (hΘ _ _).1 (hg (x.ζ q) (Finset.mem_image_of_mem _ hx)) ⟨x, hx⟩
  have h2 : col x (x.ζ q) = fun i => (x.ζ i : ℤ) := Function.update_eq_self q _
  simp only [f, h2] at h1
  exact h1

include κ in
/-- **Solutions for all paths.** Let `c` be an array that is regular over `N`, and let `y` be a
tuple such that the sequence of the rows is indiscernible over `N` and `y`. If the theory of the
definable quotient `D` is NTP₂, then there is a tuple `g` that satisfies on every path through the
array the sort formulas that `y` satisfies on the column with the number `0`. -/
theorem exists_forall_path (hδ : IsSortProjection L L' δ) (hD : (L'.completeTheory D).IsNTP2)
    (hc : IsRegularArray L N c) (hy : L.IsIndiscernibleSeq (N ∪ range y) c) :
    ∃ g, ∀ x : PathCondition L L' δ c N y univ, x.Holds g := by
  classical
  -- finitely many rows
  have key (R : Finset I) : ∃ g, ∀ x : PathCondition L L' δ c N y R, x.Holds g := by
    induction R using Finset.induction_on with
    | empty =>
      refine ⟨y, fun x => ?_⟩
      have h1 : (fun i => (x.ζ i : ℤ)) = fun _ => 0 :=
        funext fun i => by rw [x.eq_zero i (Finset.notMem_empty i)]; rfl
      rw [PathCondition.Holds, h1]
      exact x.realize
    | insert q R _ ih =>
      obtain ⟨g, hg⟩ := PathCondition.exists_forall_holds_insert (κ := κ) hδ hD hc hy (q := q) ih
      rw [← Finset.coe_insert] at hg
      exact ⟨g, hg⟩
  refine PathCondition.exists_forall_holds (κ := κ) id fun s => ?_
  let R : Finset I := s.biUnion fun x => Finset.univ.biUnion fun l => rowsOf (x.w l)
  obtain ⟨g, hg⟩ := key R
  refine ⟨g, fun x hx => ?_⟩
  -- a path only matters at the rows that occur in the condition
  have h1 := hg ⟨x.n, x.p, x.Φ, x.u, x.w, fun i => if i ∈ R then x.ζ i else 0, x.isSortFormula,
    x.realize, fun i hi => ite_eq_right hi⟩
  have h2 : pathValue c (fun i => ((if i ∈ R then x.ζ i else 0 : ℕ) : ℤ)) ∘ x.w =
      pathValue c (fun i => (x.ζ i : ℤ)) ∘ x.w := by
    refine funext fun l => ?_
    rcases h : x.w l with m | ⟨i, b⟩
    · simp only [Function.comp_apply, h]
      rfl
    have hi : i ∈ R := Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_biUnion.2
      ⟨l, Finset.mem_univ _, by rw [h]; exact Finset.mem_singleton_self i⟩⟩
    simp only [Function.comp_apply, h]
    change c i (((if i ∈ R then x.ζ i else 0 : ℕ) : ℤ), b) = c i (x.ζ i, b)
    rw [ite_eq_left hi]
  rw [PathCondition.Holds, h2] at h1
  exact h1

end Paths

end P0086.Tame
