module

public import Formalized.P0158.Grid
public import Formalized.Common.GenericallyStable.Mutual

/-!
# A realization of a type of dp-rank one cannot depend on two independent elements

Let `p` be a partial type of dp-rank at most one in a theory without the independence property,
and let `𝕄` be a saturated model.

* `P0158.sameTypeOver_or_of_indiscernible`: the statement of `P0158.sameTypeOver_or` for two
  sequences of tuples of different lengths.
* `P0158.realizes_or_realizes`: let `r` be a global type that is invariant over `A` and `q` a
  global type that is generically stable over `A`. Let `a` realize `r` over `A`, let `b` realize
  `q` over `A` and `a`, and let `c` realize `p`. Then `a` realizes `r` over `A` and `c`, or `b`
  realizes `q` over `A` and `c`.
* `P0158.realizes_or_realizes_of_realizes`: the same for two generically stable types, in the
  symmetric form.
* `P0158.exists_finset_not_realize`: for a formula `D` a finite part of `p` is enough to see that
  two independent realizations of generically stable types are not both related by `D` to the
  same realization of `p`.
-/

@[expose] public section

universe u v w

open Cardinal FirstOrder FirstOrder.Language

namespace P0158

section General

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {C : Set M}

/-- A tuple with the same type over `C` as a realization of the restriction of a global type to
`C` realizes this restriction. -/
theorem realizes_of_sameTypeOver {β : Type*} {r : L.GlobalType M β} {x y : β → M}
    (hx : r.Realizes C x) (h : L.SameTypeOver C x y) : r.Realizes C y :=
  fun φ hφ => (h φ).1 (hx φ hφ)

/-- Two sequences that are chosen alternately: every member realizes its type over `D` and all
members that are chosen before it. -/
theorem exists_alternating {α β : Type} [Finite α] [Finite β] {U : Type w} [L.Structure U]
    {κ : Cardinal.{w}} (hU : L.IsSaturated κ U) (hκ : ℵ₀ < κ) {D : Set U} (hD : #D < κ)
    (r : L.GlobalType U β) (q : L.GlobalType U α) :
    ∃ (s : ℕ → β → U) (t : ℕ → α → U),
      (∀ n, r.Realizes (D ∪ ({x | ∃ j < n, ∃ k, x = s j k} ∪ {x | ∃ j < n, ∃ k, x = t j k}))
        (s n)) ∧
      ∀ n, q.Realizes (D ∪ ({x | ∃ j ≤ n, ∃ k, x = s j k} ∪ {x | ∃ j < n, ∃ k, x = t j k}))
        (t n) := by
  classical
  have hH (H : Finset U) : #(D ∪ (H : Set U) : Set U) < κ :=
    (mk_union_le _ _).trans_lt (add_lt_of_lt hκ.le hD (H.finite_toSet.mk_lt_aleph0.trans hκ))
  have keyr (H : Finset U) : ∃ x, r.Realizes (D ∪ (H : Set U)) x :=
    GlobalType.exists_realizes hU hκ.le (lift_mk_lt_of_finite hκ.le) (hH H) r
  have keyq (H : Finset U) : ∃ x, q.Realizes (D ∪ (H : Set U)) x :=
    GlobalType.exists_realizes hU hκ.le (lift_mk_lt_of_finite hκ.le) (hH H) q
  choose gr hgr using keyr
  choose gq hgq using keyq
  have : Fintype α := Fintype.ofFinite α
  have : Fintype β := Fintype.ofFinite β
  let mid : Finset U → Finset U := fun H => H ∪ Finset.univ.image (gr H)
  let next : Finset U → Finset U := fun H => mid H ∪ Finset.univ.image (gq (mid H))
  let H : ℕ → Finset U := fun n => Nat.rec ∅ (fun _ K => next K) n
  have hmono : ∀ n j, j ≤ n → H j ⊆ H n := by
    intro n
    induction n with
    | zero => intro j hj; rw [Nat.le_zero.1 hj]
    | succ n ih =>
      intro j hj
      rcases Nat.of_le_succ hj with h | rfl
      · exact (ih j h).trans (Finset.subset_union_left.trans Finset.subset_union_left)
      · exact subset_rfl
  have hs : ∀ n k, gr (H n) k ∈ mid (H n) := fun n k =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  have ht : ∀ n k, gq (mid (H n)) k ∈ H (n + 1) := fun n k =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  have hmid : ∀ n, mid (H n) ⊆ H (n + 1) := fun n => Finset.subset_union_left
  refine ⟨fun n => gr (H n), fun n => gq (mid (H n)), fun n => ?_, fun n => ?_⟩
  · refine (hgr (H n)).mono (Set.union_subset_union_right _ ?_)
    rintro x (⟨j, hj, k, rfl⟩ | ⟨j, hj, k, rfl⟩)
    · exact hmono n (j + 1) hj (hmid j (hs j k))
    · exact hmono n (j + 1) hj (ht j k)
  · refine (hgq (mid (H n))).mono (Set.union_subset_union_right _ ?_)
    rintro x (⟨j, hj, k, rfl⟩ | ⟨j, hj, k, rfl⟩)
    · rcases Nat.lt_or_eq_of_le hj with h | rfl
      · exact Finset.subset_union_left (hmono n (j + 1) h (hmid j (hs j k)))
      · exact hs j k
    · exact Finset.subset_union_left (hmono n (j + 1) hj (ht j k))

/-- Two sequences that begin with given tuples `a` and `b` and are Morley sequences over `A` and
each other; their second members realize the two types over `A` and a given set `C`. -/
theorem exists_morley_pair {α β : Type} [Finite α] [Finite β] {U : Type w} [L.Structure U]
    {κ : Cardinal.{w}} (hU : L.IsSaturated κ U) (hκ : ℵ₀ < κ) {A C : Set U} (hA : #A < κ)
    (hC : #C < κ) {r : L.GlobalType U β} {q : L.GlobalType U α} (hr : r.IsInvariant A)
    (hq : q.IsGenericallyStableOver A)
    (hNIP : ∀ (γ : Type) [Finite γ] (θ : L.Formula (γ ⊕ α)),
      ∃ n, ¬ θ.HasIndependencePropertyAt U n)
    {a : β → U} {b : α → U} (ha : r.Realizes A a) (hb : q.Realizes (A ∪ Set.range a) b) :
    ∃ (s : ℕ → β → U) (t : ℕ → α → U), s 0 = a ∧ t 0 = b ∧
      r.IsMorleySequence (A ∪ Set.range (Function.uncurry t)) s ∧
      q.IsMorleySequence (A ∪ Set.range (Function.uncurry s)) t ∧
      r.Realizes (A ∪ C) (s 1) ∧ q.Realizes (A ∪ C) (t 1) := by
  have hfin : ∀ {γ : Type} [Finite γ] (x : γ → U), #(Set.range x) < κ := fun x =>
    (Set.finite_range x).mk_lt_aleph0.trans hκ
  have hD : #(A ∪ C ∪ Set.range a ∪ Set.range b : Set U) < κ := by
    refine (mk_union_le _ _).trans_lt (add_lt_of_lt hκ.le ?_ (hfin b))
    refine (mk_union_le _ _).trans_lt (add_lt_of_lt hκ.le ?_ (hfin a))
    exact (mk_union_le _ _).trans_lt (add_lt_of_lt hκ.le hA hC)
  obtain ⟨s', t', hs', ht'⟩ := exists_alternating hU hκ hD r q
  let s : ℕ → β → U := fun n => Nat.casesOn n a s'
  let t : ℕ → α → U := fun n => Nat.casesOn n b t'
  have hs : ∀ n, r.Realizes (A ∪ ({x | ∃ j < n, ∃ k, x = s j k} ∪
      {x | ∃ j < n, ∃ k, x = t j k})) (s n) := by
    intro n
    cases n with
    | zero =>
      refine ha.mono ?_
      rintro x (hx | ⟨j, hj, -⟩ | ⟨j, hj, -⟩)
      · exact hx
      · exact absurd hj (Nat.not_lt_zero j)
      · exact absurd hj (Nat.not_lt_zero j)
    | succ n =>
      refine (hs' n).mono ?_
      rintro x (hx | ⟨j, hj, k, rfl⟩ | ⟨j, hj, k, rfl⟩)
      · exact Or.inl (Or.inl (Or.inl (Or.inl hx)))
      · cases j with
        | zero => exact Or.inl (Or.inl (Or.inr ⟨k, rfl⟩))
        | succ j => exact Or.inr (Or.inl ⟨j, Nat.lt_of_succ_lt_succ hj, k, rfl⟩)
      · cases j with
        | zero => exact Or.inl (Or.inr ⟨k, rfl⟩)
        | succ j => exact Or.inr (Or.inr ⟨j, Nat.lt_of_succ_lt_succ hj, k, rfl⟩)
  have ht : ∀ n, q.Realizes (A ∪ ({x | ∃ j ≤ n, ∃ k, x = s j k} ∪
      {x | ∃ j < n, ∃ k, x = t j k})) (t n) := by
    intro n
    cases n with
    | zero =>
      refine hb.mono ?_
      rintro x (hx | ⟨j, hj, k, rfl⟩ | ⟨j, hj, -⟩)
      · exact Or.inl hx
      · rw [Nat.le_zero.1 hj]
        exact Or.inr ⟨k, rfl⟩
      · exact absurd hj (Nat.not_lt_zero j)
    | succ n =>
      refine (ht' n).mono ?_
      rintro x (hx | ⟨j, hj, k, rfl⟩ | ⟨j, hj, k, rfl⟩)
      · exact Or.inl (Or.inl (Or.inl (Or.inl hx)))
      · cases j with
        | zero => exact Or.inl (Or.inl (Or.inr ⟨k, rfl⟩))
        | succ j => exact Or.inr (Or.inl ⟨j, Nat.le_of_succ_le_succ hj, k, rfl⟩)
      · cases j with
        | zero => exact Or.inl (Or.inr ⟨k, rfl⟩)
        | succ j => exact Or.inr (Or.inr ⟨j, Nat.lt_of_succ_lt_succ hj, k, rfl⟩)
  obtain ⟨hsM, htM⟩ := hq.isMorleySequence_of_alternating hU hκ hA hNIP hr hs ht
  exact ⟨s, t, rfl, rfl, hsM, htM, (hs' 0).mono fun x hx => Or.inl (Or.inl (Or.inl hx)),
    (ht' 0).mono fun x hx => Or.inl (Or.inl (Or.inl hx))⟩

end General

variable {L : Language.{u, v}} {T : L.Theory} {𝕄 : Type (max u v)} [L.Structure 𝕄] [Nonempty 𝕄]
  [𝕄 ⊨ T] {κ : Cardinal.{max u v}} {l : ℕ} {p : Set (L.Formula (Fin l))}

/-- **Dp-rank at most one**, for two sequences of tuples of different lengths: if each of them is
indiscernible over `B` and the other one, and `w` realizes `p`, then the first two members of one
of them have the same type over `B` and `w`. -/
theorem sameTypeOver_or_of_indiscernible (hκ : ℵ₀ < κ) (h𝕄 : L.IsSaturated κ 𝕄)
    (h : T.DpRankLE p 1) {w : Fin l → 𝕄} (hw : ∀ χ ∈ p, χ.Realize w) {β₁ β₂ : Type}
    (hβ₁ : lift.{max u v} #β₁ < lift.{0} κ) (hβ₂ : lift.{max u v} #β₂ < lift.{0} κ) {B : Set 𝕄}
    {s : ℕ → β₁ → 𝕄} {t : ℕ → β₂ → 𝕄}
    (hs : L.IsIndiscernibleSeq (B ∪ Set.range (Function.uncurry t)) s)
    (ht : L.IsIndiscernibleSeq (B ∪ Set.range (Function.uncurry s)) t) :
    L.SameTypeOver (B ∪ Set.range w) (s 0) (s 1) ∨
      L.SameTypeOver (B ∪ Set.range w) (t 0) (t 1) := by
  rcases isEmpty_or_nonempty β₁ with h1 | ⟨⟨k₁⟩⟩
  · exact Or.inl (by rw [Subsingleton.elim (s 0) (s 1)]; exact SameTypeOver.refl _ _)
  rcases isEmpty_or_nonempty β₂ with h2 | ⟨⟨k₂⟩⟩
  · exact Or.inr (by rw [Subsingleton.elim (t 0) (t 1)]; exact SameTypeOver.refl _ _)
  let π₁ : β₁ ⊕ β₂ → β₁ := Sum.elim id fun _ => k₁
  let π₂ : β₁ ⊕ β₂ → β₂ := Sum.elim (fun _ => k₂) id
  let a : Fin 2 → ℕ → (β₁ ⊕ β₂) → 𝕄 := fun i n => if i = 0 then s n ∘ π₁ else t n ∘ π₂
  have ha : L.MutuallyIndiscernible B a := by
    intro i
    by_cases hi : i = 0
    · subst hi
      refine ((isIndiscernibleSeq_comp hs π₁).mono (Set.union_subset_union_right _ ?_))
      rintro m ⟨i', hi', j, y, rfl⟩
      have : i' = 1 := by omega
      subst this
      exact ⟨(j, π₂ y), rfl⟩
    · have : i = 1 := by omega
      subst this
      refine ((isIndiscernibleSeq_comp ht π₂).mono (Set.union_subset_union_right _ ?_))
      rintro m ⟨i', hi', j, y, rfl⟩
      have : i' = 0 := by omega
      subst this
      exact ⟨(j, π₁ y), rfl⟩
  rcases sameTypeOver_or hκ h𝕄 h hw (lift_mk_sum_lt hκ.le hβ₁ hβ₂) ha with h0 | h0
  · exact Or.inl (sameTypeOver_comp h0 Sum.inl)
  · exact Or.inr (sameTypeOver_comp h0 Sum.inr)

/-- **A realization of a type of dp-rank at most one cannot depend on two independent elements.**
Let `r` be a global type that is invariant over `A` and `q` a global type that is generically
stable over `A`. Let `a` realize `r` over `A`, let `b` realize `q` over `A` and `a`, and let `c`
realize `p`. Then `a` realizes `r` over `A` and `c`, or `b` realizes `q` over `A` and `c`. -/
theorem realizes_or_realizes (hκ : ℵ₀ < κ) (h𝕄 : L.IsSaturated κ 𝕄) (h : T.DpRankLE p 1)
    {c : Fin l → 𝕄} (hc : ∀ χ ∈ p, χ.Realize c) {α β : Type} [Finite α] [Finite β] {A : Set 𝕄}
    (hA : #A < κ) {r : L.GlobalType 𝕄 β} {q : L.GlobalType 𝕄 α} (hr : r.IsInvariant A)
    (hq : q.IsGenericallyStableOver A)
    (hNIP : ∀ (γ : Type) [Finite γ] (θ : L.Formula (γ ⊕ α)),
      ∃ n, ¬ θ.HasIndependencePropertyAt 𝕄 n)
    {a : β → 𝕄} {b : α → 𝕄} (ha : r.Realizes A a) (hb : q.Realizes (A ∪ Set.range a) b) :
    r.Realizes (A ∪ Set.range c) a ∨ q.Realizes (A ∪ Set.range c) b := by
  obtain ⟨s, t, rfl, rfl, hsM, htM, hs1, ht1⟩ := exists_morley_pair h𝕄 hκ hA
    ((Set.finite_range c).mk_lt_aleph0.trans hκ) hr hq hNIP ha hb
  have hsI := (hr.mono (Set.subset_union_left (t := Set.range (Function.uncurry t)))
    ).isIndiscernibleSeq_over hsM
  have htI := (hq.1.isInvariant.mono (Set.subset_union_left (t := Set.range (Function.uncurry s)))
    ).isIndiscernibleSeq_over htM
  rcases sameTypeOver_or_of_indiscernible hκ h𝕄 h hc (lift_mk_lt_of_finite hκ.le)
    (lift_mk_lt_of_finite hκ.le) hsI htI with h0 | h0
  · exact Or.inl (realizes_of_sameTypeOver hs1 h0.symm)
  · exact Or.inr (realizes_of_sameTypeOver ht1 h0.symm)

/-- **Independent realizations of generically stable types cannot both depend on a realization of
a type of dp-rank at most one.** Let `q` and `q'` be generically stable over `A`, let `u` realize
`q` over `A` and `u'`, let `u'` realize `q'` over `A`, and let `c` realize `p`. Then `u` realizes
`q` over `A` and `c`, or `u'` realizes `q'` over `A` and `c`. -/
theorem realizes_or_realizes_of_realizes (hκ : ℵ₀ < κ) (h𝕄 : L.IsSaturated κ 𝕄)
    (h : T.DpRankLE p 1) {c : Fin l → 𝕄} (hc : ∀ χ ∈ p, χ.Realize c) {α β : Type} [Finite α]
    [Finite β] {A : Set 𝕄} (hA : #A < κ) {q : L.GlobalType 𝕄 β} {q' : L.GlobalType 𝕄 α}
    (hq : q.IsGenericallyStableOver A) (hq' : q'.IsGenericallyStableOver A)
    (hNIP : ∀ (γ : Type) [Finite γ] (θ : L.Formula (γ ⊕ α)),
      ∃ n, ¬ θ.HasIndependencePropertyAt 𝕄 n)
    {u : β → 𝕄} {u' : α → 𝕄} (hu : q.Realizes (A ∪ Set.range u') u) (hu' : q'.Realizes A u') :
    q.Realizes (A ∪ Set.range c) u ∨ q'.Realizes (A ∪ Set.range c) u' :=
  realizes_or_realizes hκ h𝕄 h hc hA hq.1.isInvariant hq' hNIP (hu.mono Set.subset_union_left)
    (hq'.realizes_of_invariant h𝕄 hκ hA hNIP hq.1.isInvariant hu' hu)

/-- **A finite part of the type is enough.** Let `D(w; v, z)` be a formula. There is a finite part
`p₀` of `p` with the following property. Let `q` and `q'` be generically stable over `A`, let `d`
be a tuple in `A`, and suppose that no formula `D(w; c, d)` belongs to `q` or to `q'`. If `u`
realizes `q` over `A` and `u'` realizes `q'` over `A` and `u`, then no realization `c` of `p₀`
satisfies both `D(u; c, d)` and `D(u'; c, d)`. -/
theorem exists_finset_not_realize (hκ : ℵ₀ < κ) (h𝕄 : L.IsSaturated κ 𝕄) (h : T.DpRankLE p 1)
    {α δ : Type} [Finite α] [Finite δ] (D : L.Formula (α ⊕ (Fin l ⊕ δ))) :
    ∃ p₀ : Finset (L.Formula (Fin l)), ↑p₀ ⊆ p ∧ ∀ A : Set 𝕄, #A < κ → ∀ d : δ → 𝕄,
      (∀ i, d i ∈ A) → ∀ q q' : L.GlobalType 𝕄 α, q.IsGenericallyStableOver A →
      q'.IsGenericallyStableOver A →
      (∀ (γ : Type) [Finite γ] (θ : L.Formula (γ ⊕ α)),
        ∃ n, ¬ θ.HasIndependencePropertyAt 𝕄 n) →
      (∀ c : Fin l → 𝕄, ¬ q.Contains D (Sum.elim c d)) →
      (∀ c : Fin l → 𝕄, ¬ q'.Contains D (Sum.elim c d)) →
      ∀ u u' : α → 𝕄, q.Realizes A u → q'.Realizes (A ∪ Set.range u) u' →
      ∀ c : Fin l → 𝕄, (∀ χ ∈ p₀, χ.Realize c) → D.Realize (Sum.elim u (Sum.elim c d)) →
        ¬ D.Realize (Sum.elim u' (Sum.elim c d)) := by
  classical
  let χ : L.Formula (Fin l ⊕ (α ⊕ δ)) :=
    D.relabel (Sum.elim (fun y => .inr (.inl y)) (Sum.elim .inl fun z => .inr (.inr z)))
  have hχ : ∀ (w : Fin l → 𝕄) (x : α → 𝕄) (d : δ → 𝕄),
      χ.Realize (Sum.elim w (Sum.elim x d)) ↔ D.Realize (Sum.elim x (Sum.elim w d)) := by
    intro w x d
    rw [Formula.realize_relabel]
    refine iff_of_eq (congrArg _ ?_)
    funext z
    rcases z with z | z | z <;> rfl
  obtain ⟨p₀, N, hp₀, hN⟩ := exists_finset_forall_exists_lt hκ h𝕄 h χ χ
  refine ⟨p₀, hp₀, fun A hA d hd q q' hq hq' hNIP hDq hDq' u u' hu hu' c hc hDu hDu' => ?_⟩
  obtain ⟨s, t, rfl, rfl, hsM, htM, hs1, ht1⟩ := exists_morley_pair h𝕄 hκ hA
    ((Set.finite_range c).mk_lt_aleph0.trans hκ) hq.1.isInvariant hq' hNIP hu hu'
  have hsI := (hq.1.isInvariant.mono (Set.subset_union_left
    (t := Set.range (Function.uncurry t)))).isIndiscernibleSeq_over hsM
  have htI := (hq'.1.isInvariant.mono (Set.subset_union_left
    (t := Set.range (Function.uncurry s)))).isIndiscernibleSeq_over htM
  obtain ⟨i, i', k, k', hi, -, hk, -, himp⟩ :=
    hN (fun n => Sum.elim (s n) d) fun n => Sum.elim (t n) d
  -- the four tuples have the same type over `A` as the first two members of both sequences
  let X : (ℕ → α → 𝕄) → ℕ → ℕ → Fin 2 × α → 𝕄 := fun s i i' x => s (![i, i'] x.1) x.2
  have hS : L.SameTypeOver (A ∪ Set.range (Function.uncurry t)) (X s 0 1) (X s i i') :=
    hsI.sameTypeOver (e := ![0, 1]) (e' := ![i, i']) (by
      intro j j'
      fin_cases j <;> fin_cases j' <;> simp <;> omega)
  have hT : L.SameTypeOver (A ∪ Set.range (Function.uncurry s)) (X t 0 1) (X t k k') :=
    htI.sameTypeOver (e := ![0, 1]) (e' := ![k, k']) (by
      intro j j'
      fin_cases j <;> fin_cases j' <;> simp <;> omega)
  have h1 : L.SameTypeOver A (Sum.elim (X s 0 1) (X t 0 1)) (Sum.elim (X s 0 1) (X t k k')) := by
    have := (hT.sumElim (d := X s 0 1) fun x => Or.inr ⟨(_, x.2), rfl⟩).mono
      (Set.subset_union_left (s := A))
    simpa only [Sum.elim_swap] using sameTypeOver_comp this Sum.swap
  have h2 : L.SameTypeOver A (Sum.elim (X s 0 1) (X t k k'))
      (Sum.elim (X s i i') (X t k k')) :=
    (hS.sumElim (d := X t k k') fun x => Or.inr ⟨(_, x.2), rfl⟩).mono
      (Set.subset_union_left (s := A))
  obtain ⟨c', hc'⟩ := h𝕄.exists_sameType_sumElim hκ.le
    (ι := (Fin 2 × α ⊕ Fin 2 × α) ⊕ A) (J := Fin l)
    (lift_mk_sum_lt hκ.le (lift_mk_lt_of_finite hκ.le) (lift_lt.2 hA))
    (lift_mk_lt_of_finite hκ.le) (h1.trans h2) c
  have key : ∀ g : α → Fin 2 × α ⊕ Fin 2 × α,
      D.Realize (Sum.elim (Sum.elim (X s 0 1) (X t 0 1) ∘ g) (Sum.elim c d)) ↔
        D.Realize (Sum.elim (Sum.elim (X s i i') (X t k k') ∘ g) (Sum.elim c' d)) := by
    intro g
    have := hc' (D.relabel (Sum.elim (fun y => .inl (.inl (g y)))
      (Sum.elim .inr fun z => .inl (.inr ⟨d z, hd z⟩))))
    rw [Formula.realize_relabel, Formula.realize_relabel] at this
    convert this using 2 <;> (funext z; rcases z with z | z | z <;> rfl)
  have hp₀c' : ∀ χ' ∈ p₀, χ'.Realize c' := by
    intro χ' hχ'
    have := hc' (χ'.relabel Sum.inr)
    rw [Formula.realize_relabel, Formula.realize_relabel, Sum.elim_comp_inr,
      Sum.elim_comp_inr] at this
    exact this.1 (hc χ' hχ')
  have hmem : ∀ j, Sum.elim c d j ∈ A ∪ Set.range c := by
    rintro (j | j)
    · exact Or.inr ⟨j, rfl⟩
    · exact Or.inl (hd j)
  have F2 : ¬ D.Realize (Sum.elim (s 1) (Sum.elim c d)) := fun hR =>
    hDq c ((hs1.realize_iff D (Sum.elim c d) hmem).2 hR)
  have F4 : ¬ D.Realize (Sum.elim (t 1) (Sum.elim c d)) := fun hR =>
    hDq' c ((ht1.realize_iff D (Sum.elim c d) hmem).2 hR)
  have h4 := himp c' hp₀c' ((hχ _ _ _).2 ((key fun y => .inl (0, y)).1 hDu))
    (fun hR => F2 ((key fun y => .inl (1, y)).2 ((hχ _ _ _).1 hR)))
    ((hχ _ _ _).2 ((key fun y => .inr (0, y)).1 hDu'))
  exact F4 ((key fun y => .inr (1, y)).2 ((hχ _ _ _).1 h4))

end P0158
