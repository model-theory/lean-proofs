module

public import Formalized.Common.StrictOrder
public import Mathlib.ModelTheory.Definability
import Formalized.Common.FiniteBlock
import Formalized.Common.FinitelyManyFormulas
import Mathlib.Data.Fintype.Order
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Order.OrderIsoNat

/-!
# Simple theories do not have the strict order property

A formula `φ(x; y)` has the strict order property if there are tuples `b₀, b₁, …` in a model `M`
such that the sets `φ(M; b₀) ⊂ φ(M; b₁) ⊂ …` are strictly increasing. This file proves the
well-known fact that this does not happen in a simple theory.

By compactness there is a chain that is indexed by the rational numbers instead of the natural
numbers. To every finite sequence `s` of natural numbers we assign an interval `[qₛ, rₛ]` of
rational numbers in such a way that the intervals of the successors of `s` are contained in
`[qₛ, rₛ]` and have at most endpoints in common. Then the differences `φ(M; b_rₛ) \ φ(M; b_qₛ)`
show that the formula `φ(x; y') ∧ ¬ φ(x; y)` has the tree property.

* `FirstOrder.Language.Formula.HasStrictOrderPropertyIn.exists_chain`: a chain that is indexed by an
  arbitrary linear order.
* `FirstOrder.Language.Theory.IsSimple.not_hasStrictOrderPropertyIn`,
  `FirstOrder.Language.Theory.IsSimple.isNSOP`: simple theories do not have the strict order
  property.
* `FirstOrder.Language.exists_hasStrictOrderPropertyIn_of_isChain`,
  `FirstOrder.Language.Theory.IsSimple.finite_of_isChain`: the strict order property is also defined
  as the existence of a definable partial order on `r`-tuples with an infinite chain. In a model of
  a simple theory there is no such order.
-/

@[expose] public section

universe u v w u₁ u₂ u₃

open scoped Finset

namespace FirstOrder.Language

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

/-- If a formula has the strict order property in a model of `T`, then it has chains of the order
type of an arbitrary linear order `I` in models of `T`. -/
theorem Formula.HasStrictOrderPropertyIn.exists_chain [Finite α] {T : L.Theory}
    {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T]
    (h : φ.HasStrictOrderPropertyIn M) (I : Type u₃) [LinearOrder I] :
    ∃ (N : Type (max u v u₂ u₃)) (_ : L.Structure N) (_ : Nonempty N) (_ : N ⊨ T) (b : I → β → N),
      ∀ i j, i < j → {a : α → N | φ.Realize (Sum.elim a (b i))} ⊂
        {a : α → N | φ.Realize (Sum.elim a (b j))} := by
  classical
  obtain ⟨c, hc⟩ := h
  by_contra! hne
  -- otherwise finitely many of the inclusions are impossible in all models of `T`
  obtain ⟨s, hs⟩ := Theory.exists_finset_forall_exists_realize.{u, v, max u₂ u₃, w} (T := T)
    (fun q : {q : I × I // q.1 < q.2} => (φ.ssubset.relabel
      (Sum.elim (fun y => (q.1.1, y)) fun y => (q.1.2, y)) : L.Formula (I × β)).not) fun N x => by
        obtain ⟨i, j, hij, h⟩ := hne N inferInstance inferInstance inferInstance fun i y => x (i, y)
        refine ⟨⟨(i, j), hij⟩, ?_⟩
        rw [Formula.realize_not, Formula.realize_relabel]
        refine fun h' => h (Formula.realize_ssubset.1 ?_)
        convert h' using 1
        ext (y | y) <;> rfl
  -- the finitely many indices that occur are numbered in increasing order
  let t : Finset I := s.image fun q => q.1.1
  obtain ⟨q, hq, h⟩ := hs (.of T M) fun p => c (#{i ∈ t | i < p.1}) p.2
  refine (Formula.realize_not (M := M)).1 h (Formula.realize_relabel.2 ?_)
  have hlt : #{i ∈ t | i < q.1.1} < #{i ∈ t | i < q.1.2} := by
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun i hi => ?_) |>.2
      ⟨q.1.1, ?_, ?_⟩)
    · rw [Finset.mem_filter] at hi ⊢
      exact ⟨hi.1, hi.2.trans q.2⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hq, q.2⟩
    · simp
  have he : (fun p : I × β => c #{i ∈ t | i < p.1} p.2) ∘
      (Sum.elim (fun y => (q.1.1, y)) fun y => (q.1.2, y)) =
        Sum.elim (c #{i ∈ t | i < q.1.1}) (c #{i ∈ t | i < q.1.2}) := by
    ext (y | y) <;> rfl
  exact (congrArg (Formula.Realize (M := M) φ.ssubset) he).mpr
    (Formula.realize_ssubset.2 (hc _ _ hlt))

namespace Theory

variable {T : L.Theory}

/-- **In a model of a simple theory no formula has the strict order property.** The model can be in
any universe. -/
theorem IsSimple.not_hasStrictOrderPropertyIn (hT : T.IsSimple) {M : Type w} [L.Structure M]
    [Nonempty M] [M ⊨ T] {m n : ℕ} (φ : L.Formula (Fin m ⊕ Fin n)) :
    ¬ φ.HasStrictOrderPropertyIn M := by
  intro h
  obtain ⟨N, _, _, _, b, hb⟩ := h.exists_chain (T := T) ℚ
  have hmono : ∀ q r : ℚ, q ≤ r → ∀ a : Fin m → N, φ.Realize (Sum.elim a (b q)) →
      φ.Realize (Sum.elim a (b r)) := fun q r hqr a ha => by
    rcases hqr.eq_or_lt with rfl | hqr
    exacts [ha, (hb q r hqr).subset ha]
  -- in every interval there is an increasing sequence
  have hu : ∀ I : ℚ × ℚ, ∃ u : ℕ → ℚ, I.1 < I.2 → StrictMono u ∧ ∀ i, I.1 ≤ u i ∧ u i ≤ I.2 := by
    intro I
    by_cases hI : I.1 < I.2
    · have : Nontrivial (Set.Icc I.1 I.2) :=
        ⟨⟨I.1, Set.left_mem_Icc.2 hI.le⟩, ⟨I.2, Set.right_mem_Icc.2 hI.le⟩,
          fun h => hI.ne (congrArg Subtype.val h)⟩
      obtain ⟨e⟩ := Order.embedding_from_countable_to_dense ℕ (Set.Icc I.1 I.2)
      exact ⟨fun i => e i, fun _ => ⟨fun i j hij => e.strictMono hij, fun i => (e i).2⟩⟩
    · exact ⟨0, fun h => (hI h).elim⟩
  choose u hu using hu
  -- the intervals that belong to the finite sequences
  let J : List ℕ → ℚ × ℚ := List.foldl (fun I i => (u I i, u I (i + 1))) (0, 1)
  have hJ (s : List ℕ) (i : ℕ) : J (s ++ [i]) = (u (J s) i, u (J s) (i + 1)) := by simp [J]
  have hlt (s : List ℕ) : (J s).1 < (J s).2 := by
    induction s using List.reverseRecOn with
    | nil => exact zero_lt_one
    | append_singleton s i ih =>
      rw [hJ]
      exact (hu _ ih).1 (Nat.lt_succ_self i)
  have hsub (t r : List ℕ) : (J t).1 ≤ (J (t ++ r)).1 ∧ (J (t ++ r)).2 ≤ (J t).2 := by
    induction r using List.reverseRecOn with
    | nil => simp
    | append_singleton r i ih =>
      rw [← List.append_assoc, hJ]
      exact ⟨ih.1.trans ((hu _ (hlt _)).2 _).1, ((hu _ (hlt _)).2 _).2.trans ih.2⟩
  -- the formula `φ(x; y') ∧ ¬ φ(x; y)`
  let χ : L.Formula (Fin m ⊕ Fin (n + n)) :=
    φ.relabel (Sum.map id (Fin.natAdd n)) ⊓ (φ.relabel (Sum.map id (Fin.castAdd n))).not
  have hχ (a : Fin m → N) (c d : Fin n → N) : χ.Realize (Sum.elim a (Fin.append c d)) ↔
      φ.Realize (Sum.elim a d) ∧ ¬ φ.Realize (Sum.elim a c) := by
    rw [Formula.realize_inf, Formula.realize_not, Formula.realize_relabel, Formula.realize_relabel,
      Sum.elim_comp_map, Sum.elim_comp_map, Function.comp_id,
      show Fin.append c d ∘ Fin.natAdd n = d from funext (Fin.append_right c d),
      show Fin.append c d ∘ Fin.castAdd n = c from funext (Fin.append_left c d)]
  refine hT m (n + n) χ ⟨N, inferInstance, inferInstance, inferInstance, 2,
    fun s => Fin.append (b (J s).1) (b (J s).2), fun s I hI => ?_, fun s => ?_⟩
  · -- the differences that belong to two successors of `s` are disjoint
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 hI
    rintro ⟨a, ha⟩
    have hi := (hχ _ _ _).1 (ha i (by simp))
    have hj := (hχ _ _ _).1 (ha j (by simp))
    rw [hJ] at hi hj
    rcases hij.lt_or_gt with h | h
    · exact hj.2 (hmono _ _ ((hu _ (hlt s)).1.monotone h) a hi.1)
    · exact hi.2 (hmono _ _ ((hu _ (hlt s)).1.monotone h) a hj.1)
  · obtain ⟨a, ha, ha'⟩ := Set.exists_of_ssubset (hb _ _ (hlt s))
    refine ⟨a, fun t ht _ => (hχ _ _ _).2 ?_⟩
    obtain ⟨r, rfl⟩ := ht
    exact ⟨hmono _ _ (hsub t r).2 a ha, fun h => ha' (hmono _ _ (hsub t r).1 a h)⟩

/-- **A simple theory does not have the strict order property.** -/
theorem IsSimple.isNSOP (hT : T.IsSimple) : T.IsNSOP :=
  fun _ _ φ ⟨_, _, _, _, h⟩ => hT.not_hasStrictOrderPropertyIn φ h

end Theory

/-! ### Definable partial orders -/

/-- Let `R` be a partial order on the set of all `r`-tuples of a structure `M` that is definable,
possibly with parameters. If `R` has an infinite chain, then some formula has the strict order
property in `M`. -/
theorem exists_hasStrictOrderPropertyIn_of_isChain {M : Type w} [L.Structure M] {r : ℕ}
    {R : (Fin r → M) → (Fin r → M) → Prop} (hrefl : ∀ x, R x x)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hanti : ∀ x y, R x y → R y x → x = y)
    (hR : (Set.univ : Set M).Definable L {x : Fin r ⊕ Fin r → M | R (x ∘ Sum.inl) (x ∘ Sum.inr)})
    {C : Set (Fin r → M)} (hC : IsChain R C) (hC' : C.Infinite) :
    ∃ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), φ.HasStrictOrderPropertyIn M := by
  -- the relation is given by a formula `ψ(x, y; c)` with a finite tuple `c` of parameters
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.1 hR
  obtain ⟨n, ρ, ψ, -, hψ⟩ := (φ.relabel Sum.swap).exists_fin_realize_iff
  let c : Fin n → M := fun i => ρ i
  have key (x y : Fin r → M) : R x y ↔ ψ.Realize (Sum.elim (Sum.elim x y) c) := by
    refine Iff.trans (Set.ext_iff.1 hφ (Sum.elim x y)) ?_
    refine Iff.trans ?_ (hψ M (Sum.elim x y) fun i => i)
    rw [Formula.realize_relabel, Sum.elim_swap]
    rfl
  -- the formulas for `R x y` and `R y x` in the variables `x` and `(y, z)`
  let χ : L.Formula (Fin r ⊕ Fin (r + n)) := ψ.relabel
    (Sum.elim (Sum.elim Sum.inl (Sum.inr ∘ Fin.castAdd n)) (Sum.inr ∘ Fin.natAdd r))
  let χ' : L.Formula (Fin r ⊕ Fin (r + n)) := ψ.relabel
    (Sum.elim (Sum.elim (Sum.inr ∘ Fin.castAdd n) Sum.inl) (Sum.inr ∘ Fin.natAdd r))
  have hχ (x y : Fin r → M) : χ.Realize (Sum.elim x (Fin.append y c)) ↔ R x y := by
    rw [key, Formula.realize_relabel]
    refine iff_of_eq (congrArg _ ?_)
    ext ((i | i) | i) <;> simp [Fin.append_left, Fin.append_right]
  have hχ' (x y : Fin r → M) : χ'.Realize (Sum.elim x (Fin.append y c)) ↔ R y x := by
    rw [key, Formula.realize_relabel]
    refine iff_of_eq (congrArg _ ?_)
    ext ((i | i) | i) <;> simp [Fin.append_left, Fin.append_right]
  -- an infinite chain contains an increasing or a decreasing sequence
  have : Infinite C := hC'.to_subtype
  let f := Infinite.natEmbedding C
  have : IsTrans (Fin r → M) R := ⟨htrans⟩
  obtain ⟨g, hg⟩ := exists_increasing_or_nonincreasing_subseq R fun i => (f i : Fin r → M)
  have hne {i j : ℕ} (hij : i < j) : (f (g i) : Fin r → M) ≠ f (g j) := fun h =>
    hij.ne (g.injective (f.injective (Subtype.ext h)))
  rcases hg with hg | hg
  · refine ⟨r, r + n, χ, fun i => Fin.append (f (g i)) c, fun i j hij => ?_⟩
    simp only [hχ, Set.ssubset_def, Set.subset_def, Set.mem_ofPred_eq]
    exact ⟨fun x hx => htrans _ _ _ hx (hg i j hij),
      fun h => hne hij (hanti _ _ (hg i j hij) (h _ (hrefl _)))⟩
  · have hg' (i j : ℕ) (hij : i < j) : R (f (g j)) (f (g i)) :=
      (hC (f (g i)).2 (f (g j)).2 (hne hij)).resolve_left (hg i j hij)
    refine ⟨r, r + n, χ', fun i => Fin.append (f (g i)) c, fun i j hij => ?_⟩
    simp only [hχ', Set.ssubset_def, Set.subset_def, Set.mem_ofPred_eq]
    exact ⟨fun x hx => htrans _ _ _ (hg' i j hij) hx,
      fun h => hne hij (hanti _ _ (h _ (hrefl _)) (hg' i j hij))⟩

/-- **Definable partial orders in models of simple theories.** Let `M` be a model of a simple
theory, and let `R` be a partial order on the set of all `r`-tuples of `M` that is definable,
possibly with parameters. Then every chain of `R` is finite. -/
theorem Theory.IsSimple.finite_of_isChain {T : L.Theory} (hT : T.IsSimple) {M : Type w}
    [L.Structure M] [Nonempty M] [M ⊨ T] {r : ℕ} {R : (Fin r → M) → (Fin r → M) → Prop}
    (hrefl : ∀ x, R x x) (htrans : ∀ x y z, R x y → R y z → R x z)
    (hanti : ∀ x y, R x y → R y x → x = y)
    (hR : (Set.univ : Set M).Definable L {x : Fin r ⊕ Fin r → M | R (x ∘ Sum.inl) (x ∘ Sum.inr)})
    {C : Set (Fin r → M)} (hC : IsChain R C) : C.Finite := by
  by_contra hC'
  obtain ⟨m, n, φ, hφ⟩ :=
    exists_hasStrictOrderPropertyIn_of_isChain hrefl htrans hanti hR hC hC'
  exact hT.not_hasStrictOrderPropertyIn φ hφ

end FirstOrder.Language
