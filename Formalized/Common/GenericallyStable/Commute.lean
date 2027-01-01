module

public import Formalized.Common.GenericallyStable.Average

/-!
# Generically stable types commute with invariant types

Let `p` be a global type that is generically stable over a small set `A`, in a saturated structure
without the independence property.

* `FirstOrder.Language.GlobalType.IsGenericallyStableOver.realizes_of_invariant`: let `r` be a
  global type that is invariant over `A`. If `a` realizes `p` over `A` and `b` realizes `r` over
  `A` and `a`, then `a` realizes `p` over `A` and `b` (P. Simon, *A guide to NIP theories*,
  Proposition 2.33).
* `FirstOrder.Language.GlobalType.IsGenericallyStableOver.contains_iff_of_invariant`: a global
  type that is invariant over `A` and extends the restriction of `p` to `A` contains the same
  formulas as `p` (Simon, Proposition 2.35).
-/

@[expose] public section

universe u v w

open Cardinal

namespace FirstOrder.Language

variable {L : Language.{u, v}} {U : Type w} [L.Structure U] {A : Set U}

/-- Tuples with the same type over `A` still have the same type over `A` if a tuple from `A` is
added to both. -/
theorem SameTypeOver.sumElim {β δ : Type*} {b b' : β → U} (h : L.SameTypeOver A b b')
    {d : δ → U} (hd : ∀ i, d i ∈ A) : L.SameTypeOver A (Sum.elim b d) (Sum.elim b' d) := by
  intro χ
  have key := h (χ.relabel (Sum.elim (Sum.elim (fun y => .inl y) fun i => .inr ⟨d i, hd i⟩)
    fun c => .inr c))
  have e : ∀ b₀ : β → U, (Sum.elim b₀ (fun c : A => (c : U)) ∘
      Sum.elim (Sum.elim (fun y => Sum.inl y) fun i => Sum.inr ⟨d i, hd i⟩) fun c => Sum.inr c) =
      Sum.elim (Sum.elim b₀ d) fun c : A => (c : U) := by
    intro b₀
    funext x
    rcases x with (y | i) | c <;> rfl
  rwa [Formula.realize_relabel, Formula.realize_relabel, e, e] at key

namespace GlobalType

variable {α β : Type} {p : L.GlobalType U α}

/-- To realize a type over `A` and a finite tuple `b` it is enough to satisfy the formulas whose
parameters are `b` and a finite tuple from `A`. -/
theorem realizes_union_range_of_forall {a : α → U} {b : β → U}
    (h : ∀ (δ : Type) [Finite δ] (θ : L.Formula (α ⊕ (β ⊕ δ))) (d : δ → U), (∀ i, d i ∈ A) →
      p.Contains θ (Sum.elim b d) → θ.Realize (Sum.elim a (Sum.elim b d))) :
    p.Realizes (A ∪ Set.range b) a := by
  classical
  rw [realizes_iff_forall_fin]
  intro n φ c hc hφ
  let I := {i : Fin n // c i ∈ A}
  have hk : ∀ i : Fin n, c i ∉ A → ∃ k, b k = c i := fun i hi => (hc i).resolve_left hi
  choose k hk using hk
  let θ : L.Formula (α ⊕ (β ⊕ I)) := φ.relabel (Sum.elim (fun x => .inl x) fun i =>
    if h : c i ∈ A then .inr (.inr ⟨i, h⟩) else .inr (.inl (k i h)))
  let cI : I → U := fun i => c i.1
  have hθ : ∀ a' : α → U, θ.Realize (Sum.elim a' (Sum.elim b cI)) ↔
      φ.Realize (Sum.elim a' c) := by
    intro a'
    rw [Formula.realize_relabel]
    refine iff_of_eq (congrArg _ ?_)
    funext x
    rcases x with x | i
    · rfl
    · by_cases h : c i ∈ A <;> simp [h, cI, hk]
  exact (hθ a).1 (h I θ cI (fun i => i.2) ((contains_congr hθ).2 hφ))

/-- A Morley sequence of `p` over `A` can begin with any realization of `p` over `A`. -/
theorem exists_isMorleySequence_zero [Finite α] {κ : Cardinal.{w}} (hU : L.IsSaturated κ U)
    (hκ : ℵ₀ < κ) (hA : #A < κ) {a : α → U} (ha : p.Realizes A a) :
    ∃ s : ℕ → α → U, p.IsMorleySequence A s ∧ s 0 = a := by
  have hA' : #(A ∪ Set.range a : Set U) < κ :=
    (mk_union_le _ _).trans_lt (add_lt_of_lt hκ.le hA ((Set.finite_range a).mk_lt_aleph0.trans hκ))
  obtain ⟨t, ht⟩ := exists_isMorleySequence hU hκ hA' p
  refine ⟨fun i => Nat.casesOn i a t, fun i => ?_, rfl⟩
  cases i with
  | zero =>
    refine ha.mono ?_
    rintro x (hx | ⟨j, hj, -⟩)
    · exact hx
    · exact absurd hj (Nat.not_lt_zero j)
  | succ i =>
    refine (ht i).mono ?_
    rintro x (hx | ⟨j, hj, k, rfl⟩)
    · exact Or.inl (Or.inl hx)
    · cases j with
      | zero => exact Or.inl (Or.inr ⟨k, rfl⟩)
      | succ j => exact Or.inr ⟨j, Nat.lt_of_succ_lt_succ hj, k, rfl⟩

/-- **A generically stable type commutes with every invariant type** (Simon, Proposition 2.33).
Let `p` be generically stable over `A` and `r` invariant over `A`. If `a` realizes `p` over `A`
and `b` realizes `r` over `A` and `a`, then `a` realizes `p` over `A` and `b`. -/
theorem IsGenericallyStableOver.realizes_of_invariant [Finite α] [Finite β] {κ : Cardinal.{w}}
    (hU : L.IsSaturated κ U) (hκ : ℵ₀ < κ) (hA : #A < κ) (hp : p.IsGenericallyStableOver A)
    (hNIP : ∀ (γ : Type) [Finite γ] (θ : L.Formula (γ ⊕ α)),
      ∃ n, ¬ θ.HasIndependencePropertyAt U n)
    {r : L.GlobalType U β} (hr : r.IsInvariant A) {a : α → U} {b : β → U}
    (ha : p.Realizes A a) (hb : r.Realizes (A ∪ Set.range a) b) :
    p.Realizes (A ∪ Set.range b) a := by
  classical
  obtain ⟨s, hs, hs0⟩ := exists_isMorleySequence_zero hU hκ hA ha
  have hS : #(A ∪ Set.range (Function.uncurry s) : Set U) < κ :=
    (mk_union_le _ _).trans_lt (add_lt_of_lt hκ.le hA
      ((Set.countable_range _).le_aleph0.trans_lt hκ))
  obtain ⟨b', hb'⟩ := exists_realizes hU hκ.le (lift_mk_lt_of_finite hκ.le) hS r
  have hbb' : L.SameTypeOver A b b' := fun φ =>
    ((hb.mono Set.subset_union_left).realize_iff φ _ fun c => c.2).symm.trans
      ((hb'.mono Set.subset_union_left).realize_iff φ _ fun c => c.2)
  have hsa : ∀ i, L.SameTypeOver A (s i) a := fun i φ =>
    (((hs i).mono Set.subset_union_left).realize_iff φ _ fun c => c.2).symm.trans
      (ha.realize_iff φ _ fun c => c.2)
  refine realizes_union_range_of_forall fun δ _ θ d hd hθ => ?_
  -- the formula `θ` with the roles of the two tuples exchanged
  let θ' : L.Formula (β ⊕ (α ⊕ δ)) := θ.relabel
    (Sum.elim (fun x => .inr (.inl x)) (Sum.elim (fun y => .inl y) fun z => .inr (.inr z)))
  have hθ' : ∀ (x : α → U) (y : β → U), θ'.Realize (Sum.elim y (Sum.elim x d)) ↔
      θ.Realize (Sum.elim x (Sum.elim y d)) := by
    intro x y
    rw [Formula.realize_relabel]
    refine iff_of_eq (congrArg _ ?_)
    funext z
    rcases z with z | z | z <;> rfl
  have hstep : ∀ i, θ.Realize (Sum.elim (s i) (Sum.elim b' d)) ↔
      θ.Realize (Sum.elim a (Sum.elim b d)) := by
    intro i
    rw [← hθ', ← hθ', ← hb'.realize_iff θ' (Sum.elim (s i) d) fun z => by
        rcases z with z | z
        · exact Or.inr ⟨(i, z), rfl⟩
        · exact Or.inl (hd z),
      ← hb.realize_iff θ' (Sum.elim a d) fun z => by
        rcases z with z | z
        · exact Or.inr ⟨z, rfl⟩
        · exact Or.inl (hd z)]
    exact hr.contains_iff θ' ((hsa i).sumElim hd)
  have h1 : p.Contains θ (Sum.elim b' d) :=
    (hp.1.isInvariant.contains_iff θ (hbb'.sumElim hd)).1 hθ
  have h2 := (hp.contains_iff_eventually hU hκ hA hNIP hs θ (Sum.elim b' d)).1 h1
  obtain ⟨i, hi⟩ := h2.exists
  exact (hstep i).1 hi

theorem IsInvariant.mono {r : L.GlobalType U β} {B : Set U} (hr : r.IsInvariant A)
    (hAB : A ⊆ B) : r.IsInvariant B := fun n φ b c hbc => hr n φ b c (hbc.mono hAB)

/-- **Uniqueness of the invariant extension** (Simon, Proposition 2.35). Let `p` be generically
stable over `A`, and let `r` be a global type that is invariant over `A` and extends the
restriction of `p` to `A`. Then `r` and `p` contain the same formulas. -/
theorem IsGenericallyStableOver.contains_iff_of_invariant [Finite α] {κ : Cardinal.{w}}
    (hU : L.IsSaturated κ U) (hκ : ℵ₀ < κ) (hA : #A < κ) (hp : p.IsGenericallyStableOver A)
    (hNIP : ∀ (γ : Type) [Finite γ] (θ : L.Formula (γ ⊕ α)),
      ∃ n, ¬ θ.HasIndependencePropertyAt U n)
    {r : L.GlobalType U α} (hr : r.IsInvariant A)
    (hrp : ∀ a, r.Realizes A a → p.Realizes A a) {γ : Type} [Finite γ]
    (θ : L.Formula (α ⊕ γ)) (c : γ → U) : r.Contains θ c ↔ p.Contains θ c := by
  classical
  have hB : #(A ∪ Set.range c : Set U) < κ :=
    (mk_union_le _ _).trans_lt (add_lt_of_lt hκ.le hA ((Set.finite_range c).mk_lt_aleph0.trans hκ))
  obtain ⟨t, ht⟩ := exists_isMorleySequence hU hκ hB r
  -- `t` is a Morley sequence of `p` over `A`
  have key : ∀ i, p.Realizes (A ∪ {x | ∃ j < i, ∃ k, x = t j k}) (t i) := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      have hM : p.IsMorleyOn A fun j : Fin i => t j := by
        intro j
        refine (ih j j.2).mono (Set.union_subset_union_right _ ?_)
        rintro x ⟨j', hj', k, rfl⟩
        exact ⟨j', hj', k, rfl⟩
      have hfin : ∀ F : Finset (Fin i),
          p.Realizes (A ∪ {x | ∃ j ∈ F, ∃ k, x = t j k}) (t i) := by
        intro F
        induction F using Finset.induction_on with
        | empty =>
          refine (hrp _ ((ht i).mono fun x hx => Or.inl (Or.inl hx))).mono ?_
          rintro x (hx | ⟨j, hj, -⟩)
          · exact hx
          · exact absurd hj (Finset.notMem_empty j)
        | insert j F hj ihF =>
          have hA'sub : A ⊆ A ∪ {x | ∃ j ∈ F, ∃ k, x = t j k} := Set.subset_union_left
          have hfinF : {x : U | ∃ j ∈ F, ∃ k, x = t j k}.Finite := by
            refine ((F.finite_toSet.prod (Set.finite_univ (α := α))).image
              fun z => t z.1 z.2).subset ?_
            rintro _ ⟨j, hj, k, rfl⟩
            exact ⟨(j, k), ⟨hj, trivial⟩, rfl⟩
          have hA' : #(A ∪ {x | ∃ j ∈ F, ∃ k, x = t j k} : Set U) < κ :=
            (mk_union_le _ _).trans_lt (add_lt_of_lt hκ.le hA (hfinF.mk_lt_aleph0.trans hκ))
          have h1 : p.Realizes (A ∪ {x | ∃ j ∈ F, ∃ k, x = t j k}) (t j) :=
            hM.realizes_finset hp F j hj
          have h2 : r.Realizes ((A ∪ {x | ∃ j ∈ F, ∃ k, x = t j k}) ∪ Set.range (t j)) (t i) := by
            refine (ht i).mono ?_
            rintro x ((hx | ⟨j', -, k, rfl⟩) | ⟨k, rfl⟩)
            · exact Or.inl (Or.inl hx)
            · exact Or.inr ⟨j', j'.2, k, rfl⟩
            · exact Or.inr ⟨j, j.2, k, rfl⟩
          have h3 := (hp.mono hA'sub).realizes_of_invariant hU hκ hA' hNIP (hr.mono hA'sub) h1 h2
          have h4 := (hp.1.mono hA'sub).realizes_union_range (hp.2.mono hA'sub) ihF h3
          refine h4.mono ?_
          rintro x (hx | ⟨j', hj', k, rfl⟩)
          · exact Or.inl (Or.inl hx)
          · rcases Finset.mem_insert.1 hj' with rfl | hj'
            · exact Or.inr ⟨k, rfl⟩
            · exact Or.inl (Or.inr ⟨j', hj', k, rfl⟩)
      refine (hfin Finset.univ).mono (Set.union_subset_union_right _ ?_)
      rintro x ⟨j, hj, k, rfl⟩
      exact ⟨⟨j, hj⟩, Finset.mem_univ _, k, rfl⟩
  have h1 := hp.contains_iff_eventually hU hκ hA hNIP (a := t) key θ c
  have h2 : ∀ i, r.Contains θ c ↔ θ.Realize (Sum.elim (t i) c) := fun i =>
    (ht i).realize_iff θ c fun z => Or.inl (Or.inr ⟨z, rfl⟩)
  rw [h1]
  constructor
  · intro h
    exact Filter.Eventually.of_forall fun i => (h2 i).1 h
  · intro h
    obtain ⟨i, hi⟩ := h.exists
    exact (h2 i).2 hi

end GlobalType

end FirstOrder.Language
