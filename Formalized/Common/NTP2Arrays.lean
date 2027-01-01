module

public import Formalized.Common.IndependenceSentence
public import Formalized.Common.NTP2MutuallyIndiscernible
import Formalized.Common.Skolem
import Mathlib.Data.Finset.Sort
import Mathlib.SetTheory.Cardinal.Pigeonhole

/-!
# Indiscernible arrays for the tree property of the second kind

Let the formula `φ(x; y)` have the tree property of the second kind (TP₂). Then this is witnessed by
arrays with mutually indiscernible rows (`Formalized.Common.NTP2MutuallyIndiscernible`), and one can
choose a row that is also indiscernible over a solution, as far as formulas without the independence
property are concerned.

* `FirstOrder.Language.Formula.HasTreePropertyTwoIn.exists_isIndiscernibleSeq`: **the choice of a
  row**.
* `FirstOrder.Language.Theory.HasTreePropertyTwo.exists_elementarySubstructure`: **an elementary
  submodel with automorphisms**. There are a model `U`, an elementary submodel `N`, tuples `c j` in
  `N` such that `k` of the formulas `φ(x; c j)` have no common solution, and a solution `a` of one
  of these formulas, such that every automorphism of the linear order of the indices `j` induces an
  automorphism `σ` of `N`. If `ψ(x; z)` is a formula without the independence property, then the
  tuples `e` and `σ e` in `N` give the same truth value of `ψ(a; z)`.
* `FirstOrder.Language.Theory.HasTreePropertyTwo.exists_shift`: the same for the automorphism
  `j ↦ j + 1` of the linear order `ℤ`.
* `FirstOrder.Language.Theory.IsNIP.isNTP2`: NIP theories are NTP₂.

To prove that a theory is NTP₂, one can take the tuples `c j` and `a` and the automorphism `σ` from
`FirstOrder.Language.Theory.HasTreePropertyTwo.exists_shift` and look for a common solution of `k`
of the formulas `φ(x; c j)` among the conjugates of `a`. The proof for NIP theories is the simplest
example.
-/

@[expose] public section

universe u v w u₁ u₂ u₃ u₄

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

/-- Let the families `c` and `d` have the same type, and let `S` be a set of indices. If some tuple
satisfies `ψ(x; cᵢ)` for the indices `i` in `S` and for no others, then this is also true for the
formulas `ψ(x; dᵢ)`. -/
theorem SameType.exists_forall_realize_iff [Finite α] {ι : Type*} [Finite ι] {M N : Type*}
    [L.Structure M] [L.Structure N] {c : ι × β → M} {d : ι × β → N} (h : L.SameType c d)
    (ψ : L.Formula (α ⊕ β)) (S : Set ι) {a : α → M}
    (ha : ∀ i, ψ.Realize (Sum.elim a fun y => c (i, y)) ↔ i ∈ S) :
    ∃ a : α → N, ∀ i, ψ.Realize (Sum.elim a fun y => d (i, y)) ↔ i ∈ S := by
  classical
  cases nonempty_fintype ι
  let χ (i : ι) : L.Formula ((ι × β) ⊕ α) := ψ.relabel (Sum.elim .inr fun y => .inl (i, y))
  obtain ⟨a', ha'⟩ := h.exists_forall_realize_sumElim
    (Finset.univ.image fun i => if i ∈ S then χ i else (χ i).not) (x := a) fun θ hθ => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hθ
      by_cases hi : i ∈ S
      · simpa only [hi, ite_true, χ, Formula.realize_relabel_row] using (ha i).2 hi
      · simpa only [hi, ite_false, χ, Formula.realize_not, Formula.realize_relabel_row] using
          mt (ha i).1 hi
  refine ⟨a', fun i => ?_⟩
  have := ha' _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  by_cases hi : i ∈ S
  · simpa only [hi, ite_true, χ, Formula.realize_relabel_row, iff_true] using this
  · simpa only [hi, ite_false, χ, Formula.realize_not, Formula.realize_relabel_row, iff_false]
      using this

/-- **The choice of a row.** Let `φ(x; y)` have the tree property of the second kind in `M`, and let
`J` be a linear order with an element `j₀`. Then there are an elementary extension `N` of `M`, a
sequence `b` of tuples in `N`, indexed by `J`, a tuple `a` in `N` and a number `k` such that
* the sequence `b` is indiscernible;
* no tuple of `N` satisfies `k` of the formulas `φ(x; b j)`;
* the tuple `a` satisfies `φ(x; b j₀)`;
* if the formula `ψ(x; z)` does not have the independence property in `M`, then the truth value of
  `ψ(a; t(b))` does not change when the sequence `b` is moved: for every tuple `t` of terms and
  every strictly increasing map `π : J → J`, the formula `ψ(a; t(b))` is true if and only if
  `ψ(a; t(b ∘ π))` is true. Here `t(b)` is the tuple of the values of the terms `t` at `b`.

Take an array with mutually indiscernible rows and a tuple `a` that satisfies the formula in the
column `j₀` in every row. If the last property fails for all rows, and the number of rows is large,
then it fails for infinitely many rows with the same `ψ`, `t` and `π`. We can move any subset of
these rows by `π`, so `ψ` has the independence property. -/
theorem Formula.HasTreePropertyTwoIn.exists_isIndiscernibleSeq [Finite α] {φ : L.Formula (α ⊕ β)}
    {M : Type w} [L.Structure M] [Nonempty M] (h : φ.HasTreePropertyTwoIn M) (J : Type u₃)
    [LinearOrder J] (j₀ : J) :
    ∃ (N : Type (max u v w u₁ u₂ u₃)) (_ : L.Structure N) (_ : M ↪ₑ[L] N) (k : ℕ)
      (b : J → β → N) (a : α → N), L.IsIndiscernibleSeq ∅ b ∧
      (∀ s : Finset J, s.card = k → ¬ ∃ x : α → N, ∀ j ∈ s, φ.Realize (Sum.elim x (b j))) ∧
      φ.Realize (Sum.elim a (b j₀)) ∧
      ∀ (r : ℕ) (ψ : L.Formula (α ⊕ Fin r)), (∃ p, ¬ ψ.HasIndependencePropertyAt M p) →
        ∀ (t : Fin r → L.Term (J × β)) (π : J → J), StrictMono π →
          (ψ.Realize (Sum.elim a fun z => (t z).realize fun x => b x.1 x.2) ↔
            ψ.Realize (Sum.elim a fun z => (t z).realize fun x => b (π x.1) x.2)) := by
  classical
  -- the data of a failure in some row; the last component is a truth value
  let D : Type (max u v u₁ u₂ u₃) :=
    Σ r : ℕ, L.Formula (α ⊕ Fin r) × (Fin r → L.Term (J × β)) × (J → J) × Prop
  let I : Type (max u v u₁ u₂ u₃) := (Order.succ (max ℵ₀ #D)).out
  have hI : #I = Order.succ (max ℵ₀ #D) := mk_out _
  have hIinf : Infinite I :=
    infinite_iff.2 (((le_max_left _ _).trans (Order.lt_succ _).le).trans hI.ge)
  have hDI : #D < #I := ((le_max_right _ _).trans_lt (Order.lt_succ _)).trans_eq hI.symm
  obtain ⟨N, _, e, k, b, hb, hk, hpath⟩ := h.exists_mutuallyIndiscernible I J
  obtain ⟨a, ha⟩ := hpath fun _ => j₀
  by_contra H
  have hfail (i : I) : ∃ d : D, (∃ p, ¬ d.2.1.HasIndependencePropertyAt M p) ∧
      StrictMono d.2.2.2.1 ∧
      (d.2.1.Realize (Sum.elim a fun z => (d.2.2.1 z).realize fun x => b i x.1 x.2) ↔
        d.2.2.2.2) ∧
      ¬ (d.2.1.Realize (Sum.elim a fun z =>
        (d.2.2.1 z).realize fun x => b i (d.2.2.2.1 x.1) x.2) ↔ d.2.2.2.2) := by
    by_contra Hi
    refine H ⟨N, inferInstance, e, k, b i, a, (hb i).mono_params (Set.empty_subset _), hk i, ha i,
      fun r ψ hψ t π hπ => ?_⟩
    by_contra hne
    exact Hi ⟨⟨r, ψ, t, π, _⟩, hψ, hπ, Iff.rfl, fun h => hne h.symm⟩
  choose d hd using hfail
  -- infinitely many rows fail with the same data
  obtain ⟨⟨r, ψ, t, π, v⟩, hfib⟩ := Cardinal.exists_infinite_fiber d hDI
  let g := Infinite.natEmbedding (d ⁻¹' {⟨r, ψ, t, π, v⟩})
  have hg (l : ℕ) : (∃ p, ¬ ψ.HasIndependencePropertyAt M p) ∧ StrictMono π ∧
      (ψ.Realize (Sum.elim a fun z => (t z).realize fun x => b (g l) x.1 x.2) ↔ v) ∧
      ¬ (ψ.Realize (Sum.elim a fun z => (t z).realize fun x => b (g l) (π x.1) x.2) ↔ v) := by
    have := hd (g l)
    rwa [show d (g l) = ⟨r, ψ, t, π, v⟩ from (g l).2] at this
  -- so `ψ` has the independence property
  obtain ⟨p, hp⟩ := (hg 0).1
  refine hp ((ψ.realize_independenceSentence p M).1 ((e.elementarilyEquivalent.realize_sentence _).2
    ((ψ.realize_independenceSentence p N).2
      ⟨fun l z => (t z).realize fun x => b (g l) x.1 x.2, fun S => ?_⟩)))
  -- The rows whose truth value is wrong for the set `S` are moved.
  let π' (i : I) : J → J := if ∃ l : Fin p, (g l : I) = i ∧ ¬ (v ↔ l ∈ S) then π else id
  have hπ' : ∀ i j j', j < j' ↔ π' i j < π' i j' := fun i j j' => by
    by_cases hi : ∃ l : Fin p, (g l : I) = i ∧ ¬ (v ↔ l ∈ S)
    · simp only [π', hi, ite_true, (hg 0).2.1.lt_iff_lt]
    · simp only [π', hi, ite_false, id]
  have key := (sameTypeOver_empty_iff.1 (hb.sameTypeOver (e := fun _ => id) hπ')).term_realize.comp
    fun x : Fin p × Fin r => (t x.2).relabel fun y => (((g x.1 : I), y) : I × J × β)
  simp only [Function.comp_def, Term.realize_relabel] at key
  refine key.symm.exists_forall_realize_iff ψ S (a := a) fun l => ?_
  by_cases hl : v ↔ l ∈ S
  · have : π' (g l) = id := by
      refine ite_eq_right ?_
      rintro ⟨l', hl', h'⟩
      rw [Fin.ext (g.injective (Subtype.ext hl'))] at h'
      exact h' hl
    simp only [this, id]
    exact (hg l).2.2.1.trans hl
  · have : π' (g l) = π := ite_eq_left ⟨l, rfl, hl⟩
    simp only [this]
    have := (hg l).2.2.2
    tauto

/-! ### An elementary submodel with automorphisms -/

/-- **An elementary submodel with automorphisms.** Let `φ(x; y)` have the tree property of the
second kind in the theory `T`, and let `J` be a linear order with an element `j₀`. Then there are a
model `U` of `T`, an elementary submodel `N` of `U`, tuples `c j` in `N` for `j ∈ J`, a tuple `a` in
`U` and a number `k` such that
* the tuple `a` satisfies `φ(x; c j₀)`;
* no tuple of `U` satisfies `k` of the formulas `φ(x; c j)`;
* for every automorphism `π` of `J` there is an automorphism `σ` of `N` that maps `c j` to `c (π j)`
  for all `j` and keeps the type of `a` over `N` as far as the formulas without the independence
  property are concerned: if `ψ(x; z)` is such a formula, then `ψ(a; e)` is true if and only if
  `ψ(a; σ e)` is true, for all tuples `e` in `N`.

This follows from the choice of a row in the language with Skolem functions; `N` is the substructure
that is generated by the row. -/
theorem Theory.HasTreePropertyTwo.exists_elementarySubstructure {α β : Type} [Finite α]
    {T : L.Theory} {φ : L.Formula (α ⊕ β)} (h : T.HasTreePropertyTwo φ) (J : Type) [LinearOrder J]
    (j₀ : J) :
    ∃ (U : Type (max u v)) (_ : L.Structure U) (_ : Nonempty U) (_ : U ⊨ T)
      (N : L.ElementarySubstructure U) (c : J → β → N) (a : α → U) (k : ℕ),
      φ.Realize (Sum.elim a fun y => c j₀ y) ∧
      (∀ s : Finset J, s.card = k →
        ¬ ∃ x : α → U, ∀ j ∈ s, φ.Realize (Sum.elim x fun y => c j y)) ∧
      ∀ π : J ≃o J, ∃ σ : N ≃[L] N, (∀ j y, σ (c j y) = c (π j) y) ∧
        ∀ (r : ℕ) (ψ : L.Formula (α ⊕ Fin r)), ¬ T.HasIndependenceProperty ψ → ∀ e : Fin r → N,
          (ψ.Realize (Sum.elim a fun z => e z) ↔ ψ.Realize (Sum.elim a fun z => σ (e z))) := by
  obtain ⟨M, _, _, _, hM⟩ := h
  -- the language with Skolem functions
  let ι : L →ᴸ L.sum L.skolem₁ := LHom.sumInl
  have hM' : (ι.onFormula φ).HasTreePropertyTwoIn M := by
    simpa only [Formula.HasTreePropertyTwoIn, LHom.realize_onFormula] using hM
  obtain ⟨U, _, e, k, b, a, hb, hk, ha, hψ⟩ := hM'.exists_isIndiscernibleSeq J j₀
  let : L.Structure U := ι.reduct U
  have : ι.IsExpansionOn U := LHom.isExpansionOn_reduct ι U
  have hUM := e.elementarilyEquivalent
  have hU : U ⊨ T := (ι.onTheory_model T).1
    ((hUM.theory_model_iff (T := ι.onTheory T)).1 ((ι.onTheory_model T).2 inferInstance))
  obtain ⟨N, c, hc, hN⟩ := hb.exists_elementarySubstructure hUM
  have hφ (x : α → U) (j : J) : φ.Realize (Sum.elim x fun y => c j y) ↔
      (ι.onFormula φ).Realize (Sum.elim x (b j)) := by
    rw [ι.realize_onFormula]
    simp only [hc]
  refine ⟨U, _, Nonempty.map e inferInstance, hU, N, c, a, k, (hφ a j₀).2 ha,
    fun s hs ⟨x, hx⟩ => hk s hs ⟨x, fun j hj => (hφ x j).1 (hx j hj)⟩, fun π => ?_⟩
  obtain ⟨σ, hσ, hσt⟩ := hN π
  refine ⟨σ, hσ, fun r ψ hψT x => ?_⟩
  choose t ht htσ using fun z => hσt (x z)
  have := hψ r (ι.onFormula ψ) ?_ t π π.strictMono
  · rw [ι.realize_onFormula, ι.realize_onFormula] at this
    simpa only [ht, htσ] using this
  · by_contra! H
    refine hψT fun p => ⟨M, inferInstance, inferInstance, inferInstance, ?_⟩
    simpa only [Formula.HasIndependencePropertyAt, LHom.realize_onFormula] using H p

/-- **The shift.** This is
`FirstOrder.Language.Theory.HasTreePropertyTwo.exists_elementarySubstructure` for the order `ℤ` and
the automorphism `j ↦ j + 1`. Let `φ(x; y)` have the tree property of the second kind in the theory
`T`. Then there are a model `U` of `T`, an elementary submodel `N` of `U` with an automorphism `σ`,
tuples `c j` in `N` for `j ∈ ℤ` with `σ (c j) = c (j + 1)`, a tuple `a` in `U` and a number `k` such
that
* the tuple `a` satisfies `φ(x; c 0)`;
* no tuple of `U` satisfies `k` of the formulas `φ(x; c j)`;
* if the formula `ψ(x; z)` does not have the independence property in `T`, then `ψ(a; e)` is true if
  and only if `ψ(a; σ e)` is true, for all tuples `e` in `N`. -/
theorem Theory.HasTreePropertyTwo.exists_shift {α β : Type} [Finite α] {T : L.Theory}
    {φ : L.Formula (α ⊕ β)} (h : T.HasTreePropertyTwo φ) :
    ∃ (U : Type (max u v)) (_ : L.Structure U) (_ : Nonempty U) (_ : U ⊨ T)
      (N : L.ElementarySubstructure U) (σ : N ≃[L] N) (c : ℤ → β → N) (a : α → U) (k : ℕ),
      (∀ j y, σ (c j y) = c (j + 1) y) ∧
      φ.Realize (Sum.elim a fun y => c 0 y) ∧
      (∀ s : Finset ℤ, s.card = k →
        ¬ ∃ x : α → U, ∀ j ∈ s, φ.Realize (Sum.elim x fun y => c j y)) ∧
      ∀ (r : ℕ) (ψ : L.Formula (α ⊕ Fin r)), ¬ T.HasIndependenceProperty ψ → ∀ e : Fin r → N,
        (ψ.Realize (Sum.elim a fun z => e z) ↔ ψ.Realize (Sum.elim a fun z => σ (e z))) := by
  obtain ⟨U, _, _, _, N, c, a, k, ha, hk, hN⟩ := h.exists_elementarySubstructure ℤ 0
  obtain ⟨σ, hσ, hψ⟩ := hN (OrderIso.addRight 1)
  exact ⟨U, inferInstance, inferInstance, inferInstance, N, σ, c, a, k, hσ, ha, hk, hψ⟩

/-- A theory without the independence property does not have the tree property of the second kind:
with the notation of `FirstOrder.Language.Theory.HasTreePropertyTwo.exists_shift`, the tuple `a`
would satisfy all the formulas `φ(x; c j)`. -/
theorem Theory.IsNIP.isNTP2 {T : L.Theory} (h : T.IsNIP) : T.IsNTP2 := by
  intro m n φ hφ
  obtain ⟨U, _, _, _, N, σ, c, a, k, hσ, ha, hk, hψ⟩ := hφ.exists_shift
  have step (j : ℤ) : φ.Realize (Sum.elim a fun y => c j y) ↔
      φ.Realize (Sum.elim a fun y => c (j + 1) y) := by
    simpa only [hσ] using hψ n φ (h m n φ) (c j)
  have key (j : ℤ) : φ.Realize (Sum.elim a fun y => c j y) := by
    induction j using Int.induction_on with
    | zero => exact ha
    | succ j ih => exact (step _).1 ih
    | pred j ih => exact (step _).2 (by rwa [sub_add_cancel])
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq ℤ k
  exact hk s hs ⟨a, fun j _ => key j⟩

end FirstOrder.Language
