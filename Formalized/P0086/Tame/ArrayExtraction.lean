module

public import Formalized.P0086.Tame.Arrays
import Formalized.Common.FormulaWithParams
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range

/-!
# P0086: regular arrays over larger sets

Let `c` be an array in a monster model `M` that is regular over the small set `N`. We show that a
tuple `g₀` can be replaced by a tuple `g` such that `c` is regular over `N` and `g`, if we only want
to keep properties of `g₀` that hold for all paths through the array
(`P0086.Tame.exists_isRegularArray`). Similarly, a tuple `a` can be replaced by a tuple `a'` such
that the sequence of the rows is indiscernible over `N` and `a'`, if we only want to keep properties
that hold for all choices of the rows (`P0086.Tame.exists_isIndiscernibleSeq_rows`).
-/

@[expose] public section

open Cardinal FirstOrder FirstOrder.Language Set

universe u v u' v' w w' u₁ u₂ u₃

namespace P0086.Tame

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {I : Type u₁} [LinearOrder I]
  {β : Type u₂}

/-! ### Extraction of rows and of columns -/

section Extraction

variable {κ : Cardinal.{w}} [BigMonster L κ M] [RegularUncountable κ] [SmallerThan κ I]

include κ in
/-- **Extraction of rows.** Every array can be replaced by an array whose sequence of rows is
indiscernible over a given small set `A`, such that all properties of the new array are properties
of the old array for some choice of the rows. -/
theorem exists_isIndiscernibleSeq_of_rows [Nonempty I] [NoMaxOrder I] {γ : Type u₃}
    [SmallerThan κ γ] (c : I → γ → M) (A : Set M) [SmallerThan κ A] :
    ∃ a : I → γ → M, L.IsIndiscernibleSeq A a ∧
      ∀ (ψ : L.Formula (A ⊕ (I × γ))) (F : Finset I),
        ψ.Realize (Sum.elim (↑) fun p => a p.1 p.2) →
          ∃ ρ : I → I, StrictMonoOn ρ F ∧ ψ.Realize (Sum.elim (↑) fun p => c (ρ p.1) p.2) := by
  obtain ⟨ι, hι⟩ := Nat.exists_strictMono I
  obtain ⟨a, ha, h, -⟩ := (BigMonster.isSaturated (L := L) (𝕄 := M)
    (κ := κ)).exists_isIndiscernibleSeq (RegularUncountable.aleph0_lt (κ := κ)).le
      (SmallerThan.mk_lt κ A) (SmallerThan.lift_mk_lt κ γ) (fun j => c (ι j))
        (SmallerThan.lift_mk_lt κ I)
  refine ⟨a, ha, fun ψ F hψ => ?_⟩
  obtain ⟨r, hr, hr'⟩ := h (ψ.withParams id) F ((Formula.realize_withParams _ _ _).2 hψ)
  exact ⟨ι ∘ r, hι.comp_strictMonoOn hr, (Formula.realize_withParams _ _ _).1 hr'⟩

include κ in
/-- **Extraction of columns.** Every array can be replaced by an array whose rows are mutually
indiscernible over a given small set `A`, such that all properties of the new array are properties
of the old array for some choice of the columns in each row. -/
theorem exists_isIndiscernibleSeq_of_columns [SmallerThan κ β] (c : I → ℤ × β → M) (A : Set M)
    [SmallerThan κ A] :
    ∃ a : I → ℤ × β → M,
      (∀ i, L.IsIndiscernibleSeq (A ∪ entries a {i}ᶜ) fun (j : ℤ) (b : β) => a i (j, b)) ∧
      ∀ (ψ : L.Formula (A ⊕ (I × (ℤ × β)))) (F : Finset (I × ℤ)),
        ψ.Realize (Sum.elim (↑) fun p => a p.1 p.2) →
          ∃ k : I → ℤ → ℕ, (∀ i j j', (i, j) ∈ F → (i, j') ∈ F → j < j' → k i j < k i j') ∧
            ψ.Realize (Sum.elim (↑) fun p => c p.1 (k p.1 p.2.1, p.2.2)) := by
  have : SmallerThan κ (I ×ₗ ℤ) := inferInstanceAs (SmallerThan κ (I × ℤ))
  obtain ⟨a, ha, h, -⟩ := (BigMonster.isSaturated (L := L) (𝕄 := M)
    (κ := κ)).exists_isIndiscernibleSeq (RegularUncountable.aleph0_lt (κ := κ)).le
      (SmallerThan.mk_lt κ A) (SmallerThan.lift_mk_lt κ (I × β))
        (fun j p => c p.1 ((j : ℤ), p.2)) (I := I ×ₗ ℤ) (SmallerThan.lift_mk_lt κ (I ×ₗ ℤ))
  refine ⟨fun i p => a (toLex (i, p.1)) (i, p.2), fun i => ?_, fun ψ F hψ => ?_⟩
  · refine (ha.mutuallyIndiscernible i).mono (union_subset_union_right _ ?_)
    rintro _ ⟨i', hi', p, rfl⟩
    exact ⟨i', hi', p.1, p.2, rfl⟩
  · obtain ⟨r, hr, hr'⟩ := h ((ψ.relabel (Sum.map id fun p : I × (ℤ × β) =>
      ((toLex (p.1, p.2.1) : I ×ₗ ℤ), (p.1, p.2.2)))).withParams id) (F.map toLex.toEmbedding) (by
        rw [Formula.realize_withParams, Formula.realize_relabel, Sum.elim_comp_map]
        exact hψ)
    rw [Formula.realize_withParams, Formula.realize_relabel, Sum.elim_comp_map] at hr'
    refine ⟨fun i j => r (toLex (i, j)), fun i j j' hj hj' hjj' => ?_, hr'⟩
    exact hr (Finset.mem_map_of_mem _ hj) (Finset.mem_map_of_mem _ hj')
      (Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, hjj'⟩))

include κ in
/-- If the rows of an array are mutually indiscernible over the small set `A`, then this is also
true for an array that is obtained by extraction of rows. -/
theorem isIndiscernibleSeq_row_of_rows [SmallerThan κ β] {A : Set M} [SmallerThan κ A]
    {c₁ c₂ : I → ℤ × β → M}
    (hc₁ : ∀ i, L.IsIndiscernibleSeq (A ∪ entries c₁ {i}ᶜ) fun (j : ℤ) (b : β) => c₁ i (j, b))
    (h₂ : ∀ (ψ : L.Formula (A ⊕ (I × (ℤ × β)))) (F : Finset I),
      ψ.Realize (Sum.elim (↑) fun p => c₂ p.1 p.2) →
        ∃ ρ : I → I, StrictMonoOn ρ F ∧ ψ.Realize (Sum.elim (↑) fun p => c₁ (ρ p.1) p.2)) (i : I) :
    L.IsIndiscernibleSeq (A ∪ entries c₂ {i}ᶜ) fun (j : ℤ) (b : β) => c₂ i (j, b) := by
  classical
  refine isIndiscernibleSeq_iff_sameTypeOver.2 fun n k k' hk hk' =>
    (conjOver_of_forall_realize (κ := κ) fun n' m φ f d hd hφ => ?_).sameTypeOver
  by_contra hn
  have hz (l : Fin m) : ∃ z : A ⊕ (I × (ℤ × β)),
      Sum.elim (↑) (fun p : I × (ℤ × β) => c₂ p.1 p.2) z = d l ∧
        ∀ i' x, z = Sum.inr (i', x) → i' ≠ i := by
    rcases hd l with h | ⟨i', hi', x, h⟩
    · exact ⟨Sum.inl ⟨d l, h⟩, rfl, fun i' x h => (Sum.inl_ne_inr h).elim⟩
    · exact ⟨Sum.inr (i', x), h, fun i'' x' h' h5 =>
        hi' ((Prod.ext_iff.1 (Sum.inr_injective h')).1.trans h5)⟩
  choose z hz hzi using hz
  let v (k : Fin n → ℤ) : Fin n' → A ⊕ (I × (ℤ × β)) :=
    fun a => Sum.inr (i, (k (f a).1, (f a).2))
  obtain ⟨ρ, hρ, h3⟩ := h₂ (φ.relabel (Sum.elim (v k) z) ⊓ ∼(φ.relabel (Sum.elim (v k') z)))
    (insert i (Finset.univ.biUnion fun l => Sum.elim (fun _ => ∅) (fun x => {x.1}) (z l))) (by
      rw [Formula.realize_inf, Formula.realize_not, Formula.realize_relabel,
        Formula.realize_relabel, Sum.comp_elim, Sum.comp_elim,
        show Sum.elim (↑) (fun p : I × (ℤ × β) => c₂ p.1 p.2) ∘ z = d from funext hz]
      exact ⟨hφ, hn⟩)
  rw [Formula.realize_inf, Formula.realize_not, Formula.realize_relabel,
    Formula.realize_relabel, Sum.comp_elim, Sum.comp_elim] at h3
  refine h3.2 (((SameTypeOver.of_forall_exists (isIndiscernibleSeq_iff_sameTypeOver.1
    (hc₁ (ρ i)) n k k' hk hk') (y := fun a => c₁ (ρ i) (k (f a).1, (f a).2))
      (y' := fun a => c₁ (ρ i) (k' (f a).1, (f a).2)) (fun a => Or.inl ⟨f a, rfl, rfl⟩)
        fun d hd => Or.inr hd).realize_iff φ _ fun l => ?_).1 h3.1)
  rcases h : z l with m | ⟨i', x⟩
  · simp only [Function.comp_apply, h]
    exact Or.inl m.2
  · simp only [Function.comp_apply, h]
    refine Or.inr ⟨ρ i', fun h4 => hzi l i' x h (hρ.injOn ?_ ?_ h4), x, rfl⟩
    · exact Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_biUnion.2
        ⟨l, Finset.mem_univ _, by rw [h]; exact Finset.mem_singleton_self i'⟩))
    · exact Finset.mem_coe.2 (Finset.mem_insert_self _ _)

end Extraction

/-! ### Change of rows and columns in regular arrays -/

section Move

variable {N : Set M} {c : I → ℤ × β → M}

/-- The type of finitely many entries of a regular array does not change if the rows and the columns
are moved by increasing maps. -/
theorem IsRegularArray.sameTypeOver (hc : IsRegularArray L N c) {ι : Type*} [Finite ι]
    (f : ι → I × (ℤ × β)) {ρ : I → I} (hρ : StrictMonoOn ρ (range fun a => (f a).1)) {k : I → ℤ → ℤ}
    (hk : ∀ a a', (f a).1 = (f a').1 → (f a).2.1 < (f a').2.1 →
      k (f a).1 (f a).2.1 < k (f a).1 (f a').2.1) :
    L.SameTypeOver N (fun a => c (ρ (f a).1) (k (f a).1 (f a).2.1, (f a).2.2))
      fun a => c (f a).1 (f a).2 := by
  -- the change of the rows
  have h1 := hc.rows.sameTypeOver (e := fun i : range fun a => (f a).1 => ρ i)
    (e' := fun i : range fun a => (f a).1 => (i : I)) fun i i' => hρ.lt_iff_lt i.2 i'.2
  have h2 : L.SameTypeOver N (fun a => c (ρ (f a).1) (k (f a).1 (f a).2.1, (f a).2.2))
      fun a => c (f a).1 (k (f a).1 (f a).2.1, (f a).2.2) :=
    .of_forall_exists h1 (fun a => Or.inl ⟨(⟨(f a).1, a, rfl⟩, _), rfl, rfl⟩) fun d hd => Or.inr hd
  refine h2.trans ?_
  -- the change of the columns
  classical
  obtain ⟨B, hB⟩ := (Set.finite_range fun a => (f a).2.1).bddAbove
  obtain ⟨B', hB'⟩ := (Set.finite_range fun a => k (f a).1 (f a).2.1).bddAbove
  let e (i : I) (a : ι) : ℤ := if (f a).1 = i then k i (f a).2.1 else B' + 1
  let e' (i : I) (a : ι) : ℤ := if (f a).1 = i then (f a).2.1 else B + 1
  have hmut : L.MutuallyIndiscernible N fun i (j : ℤ) (b : β) => c i (j, b) := fun i =>
    (hc.row i).mono (union_subset_union_right _ (by
      rintro _ ⟨i', hi', j, b, rfl⟩
      exact ⟨i', hi', (j, b), rfl⟩))
  have h3 := hmut.sameTypeOver (e := e) (e' := e') fun i a a' => by
    by_cases ha : (f a).1 = i <;> by_cases ha' : (f a').1 = i
    · simp only [e, e', ite_eq_left ha, ite_eq_left ha']
      subst ha
      refine ⟨fun h => ?_, hk a a' ha'.symm⟩
      by_contra hn
      rcases (not_lt.1 hn).eq_or_lt with h' | h'
      · exact absurd h (by rw [h']; exact lt_irrefl _)
      · have h4 := hk a' a ha' h'
        rw [ha'] at h4
        exact lt_asymm h h4
    · simp only [e, e', ite_eq_left ha, ite_eq_right ha']
      subst ha
      exact iff_of_true (Int.lt_add_one_iff.2 (hB' ⟨a, rfl⟩)) (Int.lt_add_one_iff.2 (hB ⟨a, rfl⟩))
    · simp only [e, e', ite_eq_right ha, ite_eq_left ha']
      subst ha'
      exact iff_of_false (Int.lt_add_one_iff.2 (hB' ⟨a', rfl⟩)).not_gt
        (Int.lt_add_one_iff.2 (hB ⟨a', rfl⟩)).not_gt
    · simp only [e, e', ite_eq_right ha, ite_eq_right ha', lt_irrefl]
  refine .of_forall_exists h3 (fun a => Or.inl ⟨((f a).1, a, (f a).2.2), ?_, ?_⟩)
    fun d hd => Or.inr hd
  · simp only [e, ite_true]
  · simp only [e', ite_true]

end Move

/-! ### Regular arrays over larger sets -/

section Regular

variable {κ : Cardinal.{w}} [BigMonster L κ M] [RegularUncountable κ] [SmallerThan κ I]
  {N : Set M} [SmallerThan κ N]

include κ in
/-- **Rows that are indiscernible over a new tuple.** Let the sequence of the rows of `c` be
indiscernible over the small set `N`, and let `a` be a small tuple. Then there is a tuple `a'` such
that the sequence of the rows is indiscernible over `N` and `a'`, and such that `a'` satisfies all
formulas that `a` satisfies for all increasing choices of the rows. -/
theorem exists_isIndiscernibleSeq_rows [Nonempty I] [NoMaxOrder I] {γ : Type u₃} [SmallerThan κ γ]
    {c : I → γ → M} (hc : L.IsIndiscernibleSeq N c) {Δ : Type*} [SmallerThan κ Δ] (a : Δ → M) :
    ∃ a' : Δ → M, L.IsIndiscernibleSeq (N ∪ range a') c ∧
      ∀ (n p : ℕ) (Φ : L.Formula (Fin n ⊕ Fin p)) (u : Fin n → Δ) (w : Fin p → N ⊕ (I × γ)),
        (∀ ρ : I → I, StrictMonoOn ρ {i | ∃ l x, w l = Sum.inr (i, x)} →
          Φ.Realize (Sum.elim (a ∘ u)
            (Sum.elim (↑) (fun p => c p.1 p.2) ∘ Sum.map id (Prod.map ρ id) ∘ w))) →
        Φ.Realize (Sum.elim (a' ∘ u) (Sum.elim (↑) (fun p => c p.1 p.2) ∘ w)) := by
  classical
  obtain ⟨c', hc', h⟩ := exists_isIndiscernibleSeq_of_rows (L := L) (κ := κ) c (N ∪ range a)
  -- the new rows have the same type over `N`
  have hconj : L.ConjOver N (fun x : I × γ => c' x.1 x.2) fun x => c x.1 x.2 := by
    refine conjOver_of_forall_realize fun n m φ f d hd hφ => ?_
    obtain ⟨ρ, hρ, hφ'⟩ := h (φ.relabel (Sum.elim (Sum.inr ∘ f)
      fun l => Sum.inl ⟨d l, Or.inl (hd l)⟩)) (Finset.univ.image fun l => (f l).1) (by
        rw [Formula.realize_relabel, Sum.comp_elim]
        exact hφ)
    rw [Formula.realize_relabel, Sum.comp_elim] at hφ'
    have h1 := hc.sameTypeOver (e := fun i : range fun l => (f l).1 => ρ i)
      (e' := fun i : range fun l => (f l).1 => (i : I)) fun i i' => by
        refine hρ.lt_iff_lt ?_ ?_
        · obtain ⟨l, hl⟩ := i.2
          exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨l, Finset.mem_univ _, hl⟩)
        · obtain ⟨l, hl⟩ := i'.2
          exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨l, Finset.mem_univ _, hl⟩)
    have h2 : L.SameTypeOver N (fun l => c (ρ (f l).1) (f l).2) fun l => c (f l).1 (f l).2 :=
      .of_forall_exists h1 (fun l => Or.inl ⟨(⟨(f l).1, l, rfl⟩, (f l).2), rfl, rfl⟩)
        fun d hd => Or.inr hd
    exact (h2.realize_iff φ d hd).1 hφ'
  obtain ⟨σ, hσ, hσc⟩ := hconj
  have hσc' (i : I) (x : γ) : σ (c' i x) = c i x := congrFun hσc (i, x)
  refine ⟨σ ∘ a, ?_, fun n p Φ u w hΦ => ?_⟩
  · have h1 := hc'.image σ
    rwa [image_union, hσ.image_eq, ← range_comp, show (fun i => σ ∘ c' i) = c from
      funext fun i => funext fun x => hσc' i x] at h1
  · by_contra hn
    -- the negation of the formula holds for some choice of the rows
    let ν (m : N) : ↥(N ∪ range a) := ⟨m, Or.inl m.2⟩
    let w' : Fin p → ↥(N ∪ range a) ⊕ (I × γ) := Sum.map ν id ∘ w
    let u' (l : Fin n) : ↥(N ∪ range a) := ⟨a (u l), Or.inr ⟨u l, rfl⟩⟩
    obtain ⟨ρ, hρ, h1⟩ := h (∼(Φ.relabel (Sum.elim (Sum.inl ∘ u') w')))
      (Finset.univ.biUnion fun l => Sum.elim (fun _ => ∅) (fun x => {x.1}) (w l)) (by
        rw [Formula.realize_not, Formula.realize_relabel]
        intro h1
        refine hn ?_
        have h2 := (σ.toElementaryEmbedding.map_formula Φ _).2 h1
        convert h2 using 1
        rw [Sum.comp_elim, Sum.comp_elim]
        refine congrArg (Sum.elim _) (funext fun l => ?_)
        change Sum.elim _ _ (w l) = σ (Sum.elim _ _ (Sum.map _ _ (w l)))
        rcases w l with m | x
        · exact (hσ m m.2).symm
        · exact (hσc' _ _).symm)
    rw [Formula.realize_not, Formula.realize_relabel] at h1
    refine h1 ?_
    convert hΦ ρ (hρ.mono ?_) using 1
    · rw [Sum.comp_elim]
      refine congrArg (Sum.elim _) (funext fun l => ?_)
      change Sum.elim _ _ (Sum.map _ _ (w l)) = Sum.elim _ _ (Sum.map _ _ (w l))
      rcases w l with m | x <;> rfl
    · rintro i ⟨l, x, hl⟩
      exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, by
        rw [hl]
        exact Finset.mem_singleton_self i⟩)

variable {L' : Language.{u', v'}} {D : Type w'} [L'.Structure D] {δ : M → D}

include κ in
/-- **Regular arrays over a new tuple.** Let the array `c` be regular over the small set `N`, and
let `g₀` be a small tuple that satisfies on every path the sort formulas that `y` satisfies on the
column with the number `0`. Then there is a tuple `g` such that `c` is regular over `N` and `g`, and
such that `g` satisfies on the column with the number `0` the sort formulas that `y` satisfies. -/
theorem exists_isRegularArray [SmallerThan κ β] [Nonempty I] [NoMaxOrder I] {c : I → ℤ × β → M}
    (hc : IsRegularArray L N c) {Δ : Type*} [SmallerThan κ Δ] {y : Δ → M}
    (hy : L.IsIndiscernibleSeq (N ∪ range y) c) {g₀ : Δ → M}
    (hg₀ : ∀ x : PathCondition L L' δ c N y univ, x.Holds g₀) :
    ∃ g : Δ → M, IsRegularArray L (N ∪ range g) c ∧
      ∀ (n p : ℕ) (Φ : L.Formula (Fin n ⊕ Fin p)), IsSortFormula L' δ Φ →
        ∀ (u : Fin n → Δ) (w : Fin p → N ⊕ (I × β)),
          Φ.Realize (Sum.elim (y ∘ u) (pathValue c (fun _ => 0) ∘ w)) →
            Φ.Realize (Sum.elim (g ∘ u) (pathValue c (fun _ => 0) ∘ w)) := by
  classical
  -- the extraction of the columns and of the rows
  obtain ⟨c₁, hc₁, h₁⟩ := exists_isIndiscernibleSeq_of_columns (L := L) (κ := κ) c (N ∪ range g₀)
  obtain ⟨c₂, hc₂, h₂⟩ := exists_isIndiscernibleSeq_of_rows (L := L) (κ := κ) c₁ (N ∪ range g₀)
  have h₁₂ (ψ : L.Formula (↥(N ∪ range g₀) ⊕ (I × (ℤ × β)))) (F : Finset (I × ℤ))
      (hψ : ψ.Realize (Sum.elim (↑) fun p => c₂ p.1 p.2)) :
      ∃ (ρ : I → I) (k : I → ℤ → ℕ), StrictMonoOn ρ (F.image Prod.fst) ∧
        (∀ i j j', (i, j) ∈ F → (i, j') ∈ F → j < j' → k (ρ i) j < k (ρ i) j') ∧
          ψ.Realize (Sum.elim (↑) fun p => c (ρ p.1) (k (ρ p.1) p.2.1, p.2.2)) := by
    obtain ⟨ρ, hρ, h3⟩ := h₂ ψ (F.image Prod.fst) hψ
    obtain ⟨k, hk, h4⟩ := h₁ (ψ.relabel (Sum.map id (Prod.map ρ id))) (F.image (Prod.map ρ id)) (by
      rw [Formula.realize_relabel, Sum.elim_comp_map]
      exact h3)
    rw [Formula.realize_relabel, Sum.elim_comp_map] at h4
    exact ⟨ρ, k, hρ, fun i j j' hj hj' h => hk _ j j' (Finset.mem_image_of_mem (Prod.map ρ id) hj)
      (Finset.mem_image_of_mem (Prod.map ρ id) hj') h, h4⟩
  -- the rows of the new array are mutually indiscernible
  have hmut (i : I) : L.IsIndiscernibleSeq ((N ∪ range g₀) ∪ entries c₂ {i}ᶜ)
      fun (j : ℤ) (b : β) => c₂ i (j, b) :=
    isIndiscernibleSeq_row_of_rows (κ := κ) hc₁ h₂ i
  -- the new array has the same type over `N`
  have hconj : L.ConjOver N (fun x : I × (ℤ × β) => c₂ x.1 x.2) fun x => c x.1 x.2 := by
    refine conjOver_of_forall_realize fun n m φ f d hd hφ => ?_
    obtain ⟨ρ, k, hρ, hk, hφ'⟩ := h₁₂ (φ.relabel (Sum.elim (Sum.inr ∘ f)
      fun l => Sum.inl ⟨d l, Or.inl (hd l)⟩)) (Finset.univ.image fun l => ((f l).1, (f l).2.1)) (by
        rw [Formula.realize_relabel, Sum.comp_elim]
        exact hφ)
    rw [Formula.realize_relabel, Sum.comp_elim] at hφ'
    refine ((hc.sameTypeOver f (ρ := ρ) (k := fun i j => k (ρ i) j) (hρ.mono ?_) ?_).realize_iff φ d
      hd).1 hφ'
    · rintro _ ⟨l, rfl⟩
      exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ l),
        rfl⟩)
    · intro l l' hl hl'
      exact Int.ofNat_lt.2 (hk _ _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ l))
        (Finset.mem_image.2 ⟨l', Finset.mem_univ _, by rw [hl]⟩) hl')
  obtain ⟨σ, hσ, hσc⟩ := hconj
  have hσc' (i : I) (x : ℤ × β) : σ (c₂ i x) = c i x := congrFun hσc (i, x)
  have hσA : σ '' (N ∪ range g₀) = N ∪ range (σ ∘ g₀) := by
    rw [image_union, hσ.image_eq, ← range_comp]
  have hσc₂ : (fun i => σ ∘ c₂ i) = c := funext fun i => funext fun x => hσc' i x
  refine ⟨σ ∘ g₀, ⟨fun i => ?_, ?_⟩, fun n p Φ hΦ u w hy' => ?_⟩
  · have h3 := (hmut i).image σ
    rw [image_union, hσA, image_entries, hσc₂] at h3
    convert h3 using 1
    exact funext fun j => funext fun b => (hσc' i (j, b)).symm
  · have h3 := hc₂.image σ
    rwa [hσA, hσc₂] at h3
  · by_contra hn
    let ν (m : N) : ↥(N ∪ range g₀) := ⟨m, Or.inl m.2⟩
    let w' : Fin p → ↥(N ∪ range g₀) ⊕ (I × (ℤ × β)) :=
      Sum.map ν (fun x => (x.1, ((0 : ℤ), x.2))) ∘ w
    let u' (l : Fin n) : ↥(N ∪ range g₀) := ⟨g₀ (u l), Or.inr ⟨u l, rfl⟩⟩
    obtain ⟨ρ, k, hρ, -, h3⟩ := h₁₂ (∼(Φ.relabel (Sum.elim (Sum.inl ∘ u') w')))
      (Finset.univ.biUnion fun l => (rowsOf (w l)).image fun i => (i, 0)) (by
        rw [Formula.realize_not, Formula.realize_relabel]
        intro h1
        refine hn ?_
        have h2 := (σ.toElementaryEmbedding.map_formula Φ _).2 h1
        convert h2 using 1
        rw [Sum.comp_elim, Sum.comp_elim]
        refine congrArg (Sum.elim _) (funext fun l => ?_)
        change pathValue c _ (w l) = σ (Sum.elim _ _ (Sum.map _ _ (w l)))
        rcases w l with m | x
        · exact (hσ m m.2).symm
        · exact (hσc' _ _).symm)
    rw [Formula.realize_not, Formula.realize_relabel] at h3
    refine h3 ?_
    -- the condition for the path that is given by the choice of the rows and columns
    have h4 := hg₀ ⟨n, p, Φ, u, shiftRow ρ ∘ w, fun i => k i 0, hΦ, (realize_shiftRow_iff hy Φ u w 0
      (Q := {i | ∃ l, i ∈ rowsOf (w l)}) (fun l i hi => ⟨l, hi⟩) (hρ.mono ?_)).2 hy',
        fun i hi => (hi (mem_univ i)).elim⟩
    · rw [PathCondition.Holds] at h4
      convert h4 using 1
      rw [Sum.comp_elim]
      refine congrArg (Sum.elim _) (funext fun l => ?_)
      change Sum.elim _ _ (Sum.map _ _ (w l)) = pathValue c _ (shiftRow ρ (w l))
      rcases w l with m | x <;> rfl
    · rintro i ⟨l, hl⟩
      exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨(i, 0), Finset.mem_biUnion.2
        ⟨l, Finset.mem_univ _, Finset.mem_image_of_mem _ hl⟩, rfl⟩)

end Regular

end P0086.Tame
