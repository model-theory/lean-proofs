module

public import Formalized.P0103.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import Formalized.Common.ElementarilyEquivalentTuples
import Formalized.Common.NTP2
import Formalized.P0103.Compactness
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset

/-!
# One model is enough, and sets of elements in place of sets of tuples

In the definitions of ULCFS and strong ULCFS all models of the theory are considered, with the same
finite set `Δ` of formulas and the same number `n`. If the theory is complete, then it is enough to
consider one model, for example a monster model.

* `FirstOrder.Language.Theory.hasULCFSFor_iff_of_model`,
  `FirstOrder.Language.Theory.hasStrongULCFSFor_iff_of_model`

In these definitions the sets `B` and `C` are sets of tuples. In the literature they are sometimes
sets of elements, and then the types over `B` consist of formulas `φ(x; b)` for all tuples `b` with
entries in `B`. This gives the same notions.

* `FirstOrder.Language.Theory.hasULCFSFor_iff_elements`,
  `FirstOrder.Language.Theory.hasStrongULCFSFor_iff_elements`
-/

@[expose] public section

universe u v w w' u₁ u₂

open Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {α β : Type} [Finite α] [Finite β] {φ : L.Formula (α ⊕ β)}

/-! ### One model -/

/-- Let `M` and `N` be elementarily equivalent, and let `a` and `u i`, for finitely many `i`, be
tuples in `N`. Then there are tuples `a'` and `u' i` in `M` with the following properties. The
formula `φ(a'; u' i)` is true if and only if `φ(a; u i)` is true, the tuples `u' i` and `u' j` are
equal if and only if `u i` and `u j` are equal, and the sequence of the tuples with the indices
`g 0, …, g (n - 1)` shows for `u'` that a formula `φ(x; y)` divides if it shows this for `u`. -/
theorem ElementarilyEquivalent.exists_transfer {M : Type w} {N : Type w'} [L.Structure M]
    [L.Structure N] (h : M ≅[L] N) (Δ : Finset (SequenceFormula L β)) (n k : ℕ) {ι : Type}
    [Finite ι] (a : α → N) (u : ι → β → N) :
    ∃ (a' : α → M) (u' : ι → β → M),
      (∀ i, φ.Realize (Sum.elim a' (u' i)) ↔ φ.Realize (Sum.elim a (u i))) ∧
      (∀ i j, u' i = u' j ↔ u i = u j) ∧
      ∀ (g : Fin n → ι) (I : Set ι), IsIndiscernibleFor Δ (entries u I) (fun l => u (g l)) →
        (∀ s : Finset (Fin n), s.card = k →
          ¬ ∃ x : α → N, ∀ l ∈ s, φ.Realize (Sum.elim x (u (g l)))) →
          IsIndiscernibleFor Δ (entries u' I) (fun l => u' (g l)) ∧
          ∀ s : Finset (Fin n), s.card = k →
            ¬ ∃ x : α → M, ∀ l ∈ s, φ.Realize (Sum.elim x (u' (g l))) := by
  classical
  -- the formulas whose truth values we keep
  let K := ι ⊕ (ι × ι) ⊕ (Finset (Fin n) × (Fin n → ι)) ⊕
    (Σ θ : Δ, (Fin θ.1.1 → ι) × (Fin θ.1.2.1 → ι × β))
  let ψ : K → L.Formula (α ⊕ (ι × β)) := Sum.elim
    (fun i => φ.relabel (Sum.map id fun l => (i, l))) (Sum.elim
      (fun p => Formula.iInf fun l : β =>
        (Term.var (.inr (p.1, l))).equal (Term.var (.inr (p.2, l)))) (Sum.elim
          (fun p => (φ.commonSolution p.1).relabel fun q => .inr (p.2 q.1, q.2))
          fun p => p.1.1.2.2.relabel (Sum.elim (fun q => .inr (p.2.1 q.1, q.2))
            fun l => .inr (p.2.2 l))))
  obtain ⟨d, hd⟩ := h.exists_forall_realize_iff ψ (Sum.elim a fun p => u p.1 p.2)
  obtain ⟨a', u', rfl⟩ : ∃ (a' : α → M) (u' : ι → β → M), d = Sum.elim a' fun p => u' p.1 p.2 :=
    ⟨d ∘ Sum.inl, fun i l => d (.inr (i, l)), (Sum.elim_comp_inl_inr d).symm⟩
  refine ⟨a', u', fun i => ?_, fun i j => ?_, fun g I hg hk => ⟨?_, fun s hs => ?_⟩⟩
  · have := hd (.inl i)
    simp only [ψ, Sum.elim_inl, Formula.realize_relabel, Sum.elim_comp_map,
      Function.comp_id] at this
    exact this
  · have := hd (.inr (.inl (i, j)))
    simp only [ψ, Sum.elim_inl, Sum.elim_inr, Formula.realize_iInf, Formula.realize_equal,
      Term.realize_var] at this
    rwa [funext_iff, funext_iff]
  · intro θ hθ c hc f f' hf hf'
    choose i hi l hl using hc
    obtain rfl : (fun m => u' (i m) (l m)) = c := funext hl
    have key (f : Fin θ.1 → Fin n) := hd (.inr (.inr (.inr
      ⟨⟨θ, hθ⟩, fun m => g (f m), fun m => (i m, l m)⟩)))
    simp only [ψ, Sum.elim_inr, Formula.realize_relabel, Sum.comp_elim] at key
    exact (key f).trans ((hg θ hθ (fun m => u (i m) (l m)) (fun m => ⟨i m, hi m, l m, rfl⟩)
      f f' hf hf').trans (key f').symm)
  · have := hd (.inr (.inr (.inl (s, g))))
    simp only [ψ, Sum.elim_inl, Sum.elim_inr, Formula.realize_relabel,
      Formula.realize_commonSolution] at this
    rintro ⟨x, hx⟩
    obtain ⟨y, hy⟩ := this.1 ⟨x, fun l => hx l l.2⟩
    exact hk s hs ⟨y, fun l hl => hy ⟨l, hl⟩⟩

/-- **Passage to another model.** Suppose that in `M` for every finite set `B` of tuples and every
tuple `a` there is a set `C ⊆ B` as in the definition of ULCFS for given `Δ` and `n`. Then this is
true in every structure `N` that is elementarily equivalent to `M`. If `s` is false, then the
sequences that show that a formula divides must lie in `B`, as in the definition of ULCFS. If `s` is
true, then they are arbitrary, as in the definition of strong ULCFS. -/
theorem ElementarilyEquivalent.exists_subset_not_dividesInside {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (h : M ≅[L] N) {Δ : Finset (SequenceFormula L β)} {n k : ℕ}
    (s : Prop) (hM : ∀ (B : Finset (β → M)) (a : α → M), ∃ C ⊆ B, C.card ≤ n ∧
      ∀ b ∈ B, φ.Realize (Sum.elim a b) →
        ¬ φ.DividesInside Δ n k b (tupleEntries (C : Set (β → M))) {c | s ∨ c ∈ B})
    (B : Finset (β → N)) (a : α → N) : ∃ C ⊆ B, C.card ≤ n ∧
      ∀ b ∈ B, φ.Realize (Sum.elim a b) →
        ¬ φ.DividesInside Δ n k b (tupleEntries (C : Set (β → N))) {c | s ∨ c ∈ B} := by
  classical
  by_contra! H
  -- the elements of `B`, and for every small set `I` of indices a formula that divides
  let y (i : Fin B.card) : β → N := (B.equivFin.symm i).1
  have hyB (i) : y i ∈ B := (B.equivFin.symm i).2
  have hy {b : β → N} (hb : b ∈ B) : ∃ i, y i = b := ⟨B.equivFin ⟨b, hb⟩, by simp [y]⟩
  have hI (I : {I : Finset (Fin B.card) // I.card ≤ n}) : ∃ (j : Fin B.card) (c : Fin n → β → N),
      φ.Realize (Sum.elim a (y j)) ∧ IsIndiscernibleFor Δ (entries y I) c ∧
      (∀ l, s ∨ ∃ i, c l = y i) ∧ (∀ h : 0 < n, c ⟨0, h⟩ = y j) ∧
        ∀ t : Finset (Fin n), t.card = k →
          ¬ ∃ x : α → N, ∀ l ∈ t, φ.Realize (Sum.elim x (c l)) := by
    obtain ⟨b, hb, hφ, c, hc, hcB, h₀, hk⟩ := H (I.1.image y)
      (Finset.image_subset_iff.2 fun i _ => hyB i) (Finset.card_image_le.trans I.2)
    obtain ⟨j, rfl⟩ := hy hb
    refine ⟨j, c, hφ, ?_, fun l => (hcB l).imp_right fun hl => ?_, h₀, hk⟩
    · rwa [Finset.coe_image, tupleEntries_image] at hc
    · obtain ⟨i, hi⟩ := hy hl
      exact ⟨i, hi.symm⟩
  choose j c hφ hc hcB h₀ hk using hI
  -- the same configuration in `M`
  obtain ⟨a', u', h₁, h₂, h₃⟩ := h.exists_transfer (φ := φ) Δ n k a
    (Sum.elim y fun p : {I : Finset (Fin B.card) // I.card ≤ n} × Fin n => c p.1 p.2)
  obtain ⟨C, hCB, hCn, hC⟩ := hM (Finset.univ.image fun i => u' (.inl i)) a'
  -- the set `C` belongs to a small set `I` of indices
  have hCi (b : C) : ∃ i, u' (.inl i) = b.1 := by simpa using hCB b.2
  choose f hf using hCi
  let I : {I : Finset (Fin B.card) // I.card ≤ n} :=
    ⟨Finset.univ.image f, Finset.card_image_le.trans (by simpa using hCn)⟩
  obtain ⟨h₄, h₅⟩ := h₃ (fun l => .inr (I, l)) (Sum.inl '' (I.1 : Set (Fin B.card))) (by
    have : entries (Sum.elim y fun p : {I : Finset (Fin B.card) // I.card ≤ n} × Fin n =>
        c p.1 p.2) (Sum.inl '' (I.1 : Set (Fin B.card))) = entries y I.1 := by
      rw [← entries_comp]
      rfl
    rw [this]
    exact hc I) (hk I)
  refine hC (u' (.inl (j I))) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    ((h₁ (.inl (j I))).2 (hφ I)) ⟨fun l => u' (.inr (I, l)), h₄.mono Finset.Subset.rfl ?_,
      fun l => (hcB I l).imp_right ?_, fun h => (h₂ _ _).2 (h₀ I h), h₅⟩
  · rintro _ ⟨b, hb, l, rfl⟩
    exact ⟨.inl (f ⟨b, hb⟩), ⟨_, Finset.mem_coe.2
      (Finset.mem_image_of_mem _ (Finset.mem_univ _)), rfl⟩, l, congr_fun (hf ⟨b, hb⟩) l⟩
  · rintro ⟨i, hi⟩
    exact Finset.mem_image.2 ⟨i, Finset.mem_univ i, ((h₂ (.inr (I, l)) (.inl i)).2 hi).symm⟩

omit [Finite β] in
theorem setOf_false_or {M : Type w} (B : Finset (β → M)) :
    {c | False ∨ c ∈ B} = (B : Set (β → M)) := by
  ext
  simp

omit [Finite β] in
theorem setOf_true_or {M : Type w} (B : Finset (β → M)) :
    {c | True ∨ c ∈ B} = (univ : Set (β → M)) := by
  ext
  simp

namespace Theory

variable {T : L.Theory} {k : ℕ}

/-- **One model is enough for ULCFS.** Let `T` be a complete theory and `M` a model of `T` in any
universe. The formula `φ(x; y)` has ULCFS for `k` in `T` if and only if there are `Δ` and `n` as in
the definition for the finite sets of tuples in `M`. -/
theorem hasULCFSFor_iff_of_model (hT : T.IsComplete) (M : Type w) [L.Structure M] [Nonempty M]
    [M ⊨ T] : T.HasULCFSFor φ k ↔ ∃ (Δ : Finset (SequenceFormula L β)) (n : ℕ), 1 ≤ n ∧
      ∀ (B : Finset (β → M)) (a : α → M), ∃ C ⊆ B, C.card ≤ n ∧
        ∀ b ∈ B, φ.Realize (Sum.elim a b) →
          ¬ φ.DividesInside Δ n k b (tupleEntries (C : Set (β → M))) B := by
  constructor
  · rintro ⟨Δ, n, hn, h⟩
    obtain ⟨N⟩ := hT.1
    have := (hT.elementarilyEquivalent N M).exists_subset_not_dividesInside (φ := φ) (Δ := Δ)
      (n := n) (k := k) False fun B a => by simpa only [setOf_false_or] using h N B a
    exact ⟨Δ, n, hn, fun B a => by simpa only [setOf_false_or] using this B a⟩
  · rintro ⟨Δ, n, hn, h⟩
    refine ⟨Δ, n, hn, fun N _ _ _ B a => ?_⟩
    have := (hT.elementarilyEquivalent M N).exists_subset_not_dividesInside (φ := φ) (Δ := Δ)
      (n := n) (k := k) False fun B a => by simpa only [setOf_false_or] using h B a
    simpa only [setOf_false_or] using this B a

/-- **One model is enough for strong ULCFS.** Let `T` be a complete theory and `M` a model of `T` in
any universe. The formula `φ(x; y)` has strong ULCFS for `k` in `T` if and only if there are `Δ` and
`n` as in the definition for the finite sets of tuples in `M`. -/
theorem hasStrongULCFSFor_iff_of_model (hT : T.IsComplete) (M : Type w) [L.Structure M] [Nonempty M]
    [M ⊨ T] : T.HasStrongULCFSFor φ k ↔ ∃ (Δ : Finset (SequenceFormula L β)) (n : ℕ), 1 ≤ n ∧
      ∀ (B : Finset (β → M)) (a : α → M), ∃ C ⊆ B, C.card ≤ n ∧
        ∀ b ∈ B, φ.Realize (Sum.elim a b) →
          ¬ φ.DividesInside Δ n k b (tupleEntries (C : Set (β → M))) univ := by
  constructor
  · rintro ⟨Δ, n, hn, h⟩
    obtain ⟨N⟩ := hT.1
    have := (hT.elementarilyEquivalent N M).exists_subset_not_dividesInside (φ := φ) (Δ := Δ)
      (n := n) (k := k) True fun B a => by simpa only [setOf_true_or] using h N B a
    exact ⟨Δ, n, hn, fun B a => by simpa only [setOf_true_or] using this B a⟩
  · rintro ⟨Δ, n, hn, h⟩
    refine ⟨Δ, n, hn, fun N _ _ _ B a => ?_⟩
    have := (hT.elementarilyEquivalent M N).exists_subset_not_dividesInside (φ := φ) (Δ := Δ)
      (n := n) (k := k) True fun B a => by simpa only [setOf_true_or] using h B a
    simpa only [setOf_true_or] using this B a

/-! ### Sets of elements -/

/-- The set of the entries of finitely many tuples is a finite set. -/
theorem exists_finset_eq_tupleEntries {M : Type w} (C : Finset (β → M)) :
    ∃ C₀ : Finset M, (C₀ : Set M) = tupleEntries (C : Set (β → M)) ∧
      C₀.card ≤ C.card * Nat.card β := by
  classical
  cases nonempty_fintype β
  refine ⟨C.biUnion fun c => Finset.univ.image c, ?_, ?_⟩
  · ext x
    simp [tupleEntries]
  · rw [Nat.card_eq_fintype_card]
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ (Fintype.card β)
      fun c _ => Finset.card_image_le.trans (by simp)).trans (by simp))

omit [Finite β] in
/-- A finite set of entries of tuples in `B` is contained in the set of the entries of a subset of
`B` that is not larger. -/
theorem exists_subset_tupleEntries {M : Type w} {B : Finset (β → M)} {C₀ : Finset M}
    (h : (C₀ : Set M) ⊆ tupleEntries (B : Set (β → M))) :
    ∃ C ⊆ B, C.card ≤ C₀.card ∧ (C₀ : Set M) ⊆ tupleEntries (C : Set (β → M)) := by
  classical
  choose f hf l hl using fun x : C₀ => h (Finset.mem_coe.2 x.2)
  refine ⟨Finset.univ.image f, ?_, Finset.card_image_le.trans (by simp), fun x hx => ?_⟩
  · intro c hc
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hc
    exact hf x
  · exact ⟨f ⟨x, hx⟩, Finset.mem_coe.2 (Finset.mem_image_of_mem f (Finset.mem_univ _)), l ⟨x, hx⟩,
      hl ⟨x, hx⟩⟩

omit [Finite α] in
/-- **Sets of elements, for ULCFS.** The formula `φ(x; y)` has ULCFS for `k` in `T` if and only if
there are `Δ` and `n` such that for every finite set `B` of elements of a model of `T` and every
complete `φ`-type over `B`, given by a realization `a`, there is a subset `C` of `B` with at most
`n` elements such that no formula `φ(x; b)` in the type, where the entries of `b` belong to `B`,
`(Δ, n, k)`-divides over `C` inside the set of all tuples with entries in `B`. -/
theorem hasULCFSFor_iff_elements : T.HasULCFSFor φ k ↔
    ∃ (Δ : Finset (SequenceFormula L β)) (n : ℕ), 1 ≤ n ∧
      ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T] (B : Finset M) (a : α → M),
        ∃ C ⊆ B, C.card ≤ n ∧ ∀ b : β → M, (∀ l, b l ∈ B) → φ.Realize (Sum.elim a b) →
          ¬ φ.DividesInside Δ n k b C {c | ∀ l, c l ∈ B} := by
  classical
  cases nonempty_fintype β
  constructor
  · rintro ⟨Δ, n, hn, h⟩
    refine ⟨Δ, max n (n * Nat.card β), hn.trans (le_max_left _ _), fun M _ _ _ B a => ?_⟩
    obtain ⟨C, hCB, hC, h⟩ := h M (Fintype.piFinset fun _ => B) a
    obtain ⟨C₀, hC₀, hC₀n⟩ := exists_finset_eq_tupleEntries C
    refine ⟨C₀, fun x hx => ?_, (hC₀n.trans (Nat.mul_le_mul_right _ hC)).trans (le_max_right _ _),
      fun b hb hφ hd => h b (Fintype.mem_piFinset.2 hb) hφ
        (hd.mono Finset.Subset.rfl (le_max_left _ _) hC₀.ge fun c hc => ?_)⟩
    · obtain ⟨c, hc, l, rfl⟩ := hC₀.le (Finset.mem_coe.2 hx)
      exact Fintype.mem_piFinset.1 (hCB hc) l
    · exact Finset.mem_coe.2 (Fintype.mem_piFinset.2 hc)
  · rintro ⟨Δ, n, hn, h⟩
    refine ⟨Δ, n, hn, fun M _ _ _ B a => ?_⟩
    obtain ⟨B₀, hB₀, -⟩ := exists_finset_eq_tupleEntries B
    have hmem {b : β → M} (hb : b ∈ B) (l : β) : b l ∈ B₀ :=
      Finset.mem_coe.1 (hB₀.ge ⟨b, Finset.mem_coe.2 hb, l, rfl⟩)
    obtain ⟨C₀, hC₀B, hC₀, h⟩ := h M B₀ a
    obtain ⟨C, hCB, hC, hC₀C⟩ := exists_subset_tupleEntries (B := B) (C₀ := C₀)
      fun x hx => hB₀.le (Finset.mem_coe.2 (hC₀B hx))
    exact ⟨C, hCB, hC.trans hC₀, fun b hb hφ hd => h b (hmem hb) hφ
      (hd.mono Finset.Subset.rfl le_rfl hC₀C fun c hc => hmem hc)⟩

omit [Finite α] in
/-- **Sets of elements, for strong ULCFS.** The formula `φ(x; y)` has strong ULCFS for `k` in `T` if
and only if there are `Δ` and `n` such that for every finite set `B` of elements of a model of `T`
and every complete `φ`-type over `B`, given by a realization `a`, there is a subset `C` of `B` with
at most `n` elements such that no formula `φ(x; b)` in the type, where the entries of `b` belong to
`B`, `(Δ, n, k)`-divides over `C`. -/
theorem hasStrongULCFSFor_iff_elements : T.HasStrongULCFSFor φ k ↔
    ∃ (Δ : Finset (SequenceFormula L β)) (n : ℕ), 1 ≤ n ∧
      ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T] (B : Finset M) (a : α → M),
        ∃ C ⊆ B, C.card ≤ n ∧ ∀ b : β → M, (∀ l, b l ∈ B) → φ.Realize (Sum.elim a b) →
          ¬ φ.DividesInside Δ n k b C univ := by
  classical
  cases nonempty_fintype β
  constructor
  · rintro ⟨Δ, n, hn, h⟩
    refine ⟨Δ, max n (n * Nat.card β), hn.trans (le_max_left _ _), fun M _ _ _ B a => ?_⟩
    obtain ⟨C, hCB, hC, h⟩ := h M (Fintype.piFinset fun _ => B) a
    obtain ⟨C₀, hC₀, hC₀n⟩ := exists_finset_eq_tupleEntries C
    refine ⟨C₀, fun x hx => ?_, (hC₀n.trans (Nat.mul_le_mul_right _ hC)).trans (le_max_right _ _),
      fun b hb hφ hd => h b (Fintype.mem_piFinset.2 hb) hφ
        (hd.mono Finset.Subset.rfl (le_max_left _ _) hC₀.ge Subset.rfl)⟩
    obtain ⟨c, hc, l, rfl⟩ := hC₀.le (Finset.mem_coe.2 hx)
    exact Fintype.mem_piFinset.1 (hCB hc) l
  · rintro ⟨Δ, n, hn, h⟩
    refine ⟨Δ, n, hn, fun M _ _ _ B a => ?_⟩
    obtain ⟨B₀, hB₀, -⟩ := exists_finset_eq_tupleEntries B
    obtain ⟨C₀, hC₀B, hC₀, h⟩ := h M B₀ a
    obtain ⟨C, hCB, hC, hC₀C⟩ := exists_subset_tupleEntries (B := B) (C₀ := C₀)
      fun x hx => hB₀.le (Finset.mem_coe.2 (hC₀B hx))
    exact ⟨C, hCB, hC.trans hC₀, fun b hb hφ hd =>
      h b (fun l => Finset.mem_coe.1 (hB₀.ge ⟨b, Finset.mem_coe.2 hb, l, rfl⟩)) hφ
        (hd.mono Finset.Subset.rfl le_rfl hC₀C Subset.rfl)⟩

end Theory

end FirstOrder.Language
