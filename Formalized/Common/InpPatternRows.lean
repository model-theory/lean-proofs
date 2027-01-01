module

public import Formalized.Common.Burden
public import Formalized.Common.Indiscernible
public import Mathlib.ModelTheory.Skolem
import Formalized.Common.Skolem
import Mathlib.Data.Fintype.Sort
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Inp-patterns with mutually indiscernible rows

Let a structure contain an inp-pattern with finitely many rows. Then there is an inp-pattern for the
same formulas and numbers whose rows are mutually indiscernible. We show that one can choose a row
that is also indiscernible over a common solution `a` of the formulas in one column, as far as
formulas from a given class are concerned. The class has to satisfy a condition that bounds the
number of the rows that can depend on a single tuple; for all formulas this would be a bound for the
dp-rank.

* `FirstOrder.Language.IsInpPattern.exists_mutuallyIndiscernible`: an inp-pattern with mutually
  indiscernible rows, for any linear order of the columns.
* `FirstOrder.Language.HasIndependentRowsAt`: the condition on the class of formulas.
* `FirstOrder.Language.MutuallyIndiscernible.hasIndependentRowsAt`: **the choice of a row**.
* `FirstOrder.Language.IsInpPattern.exists_shift`: **the shift in a row of an inp-pattern**.

To prove that the burden of a theory is less than the number of rows, one can take the data from
`FirstOrder.Language.IsInpPattern.exists_shift` and look for a common solution of `k i` of the
formulas `φ i (x; d j)` in the row `i`.

For mutually indiscernible rows see A. Chernikov, *Theories without the tree property of the second
kind*, Ann. Pure Appl. Logic 165 (2014), 695–723, Section 1. The choice of a row by means of a bound
for the dp-rank is used in W. Johnson, *Forking and dividing in fields with several orderings and
valuations*, J. Math. Log. 22 (2022), 2150025, Theorem 6.7.
-/

@[expose] public section

universe u v w u₁ u₂ u₃ u₄

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {α : Type u₁}

/-! ### Mutually indiscernible rows -/

section Arrays

/-- **An inp-pattern with mutually indiscernible rows.** Let `M` contain an inp-pattern with
finitely many rows. Then for every linear order `J` there are an elementary extension `N` of `M`
and an array of tuples `b i j` in `N`, for `i ∈ ι` and `j ∈ J`, such that
* the rows of the array are mutually indiscernible;
* no tuple of `N` satisfies `k i` of the formulas `φ i (x; b i j)` that belong to one row `i`;
* for every choice of one formula in each row some tuple of `N` satisfies all chosen formulas.

Every member `b i j` of the array is a family of elements of `N` that is indexed by the pairs of a
row `i'` and a variable of `φ i'`; in the formula `φ i` only the part for `i' = i` is used. -/
theorem IsInpPattern.exists_mutuallyIndiscernible [Finite α] {ι : Type u₂} [Finite ι]
    {β : ι → Type u₃} {M : Type w} [L.Structure M] [Nonempty M] {φ : ∀ i, L.Formula (α ⊕ β i)}
    {k : ι → ℕ} {c : ∀ i, ℕ → β i → M} (h : IsInpPattern φ k c) (J : Type u₄) [LinearOrder J] :
    ∃ (N : Type (max u v w u₂ u₃ u₄)) (_ : L.Structure N) (_ : M ↪ₑ[L] N)
      (b : ι → J → (Σ i, β i) → N), L.MutuallyIndiscernible ∅ b ∧
      (∀ i (s : Finset J), s.card = k i →
        ¬ ∃ a : α → N, ∀ j ∈ s, (φ i).Realize (Sum.elim a fun y => b i j ⟨i, y⟩)) ∧
      ∀ f : ι → J, ∃ a : α → N, ∀ i, (φ i).Realize (Sum.elim a fun y => b i (f i) ⟨i, y⟩) := by
  classical
  let μ : Cardinal.{max u v w u₂ u₃ u₄} :=
    max ℵ₀ (max (lift.{max u v w u₂ u₃} #J) (lift.{max u v w u₄} #(Σ i, β i)))
  obtain ⟨N, _, ⟨e⟩, hN⟩ := exists_isMonster.{u, v, w, max u₂ u₃ u₄} (L := L) M (Order.succ μ)
  have : Nonempty N := Nonempty.map e inferInstance
  have hμ : μ < Order.succ μ := Order.lt_succ μ
  have hκ : ℵ₀ ≤ Order.succ μ := (le_max_left _ _).trans hμ.le
  have hI : lift.{max u v w u₂ u₃ u₄} #ι < lift.{u₂} (Order.succ μ) := lift_mk_lt_of_finite hκ
  have hJ : lift.{max u v w u₂ u₃ u₄} #J < lift.{u₄} (Order.succ μ) := by
    simp [μ]
  have hβ : lift.{max u v w u₂ u₃ u₄} #(Σ i, β i) < lift.{max u₂ u₃} (Order.succ μ) := by
    simp [μ]
  let : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  -- the sequence of the columns, indexed by the lexicographic product
  obtain ⟨d, hd, -, hd'⟩ := hN.isSaturated.exists_isIndiscernibleSeq' hκ e.elementarilyEquivalent
    (fun j (x : ι × Σ i, β i) => c x.2.1 j x.2.2) (I := ι ×ₗ J)
    (lift_mk_prod_lt hκ (lift_mk_prod_lt hκ hI hJ) (lift_mk_prod_lt hκ hI hβ))
  refine ⟨N, inferInstance, e, fun i j y => d (toLex (i, j)) (i, y),
    hd.mutuallyIndiscernible, fun i s hs ⟨a, ha⟩ => ?_, fun f => ?_⟩
  · have key := hd' (k i) ((Formula.commonSolutionOf fun _ : Fin (k i) => φ i).not.relabel
      fun x => (x.1, i, ⟨i, x.2⟩)) (fun f hf => by
        rw [Formula.realize_relabel, Formula.realize_not, Formula.realize_commonSolutionOf]
        rintro ⟨a, ha⟩
        refine h.1 i (Finset.univ.image f) (by simp [Finset.card_image_of_injective _ hf.injective])
          ⟨a, fun j hj => ?_⟩
        obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hj
        exact ha l) (fun l => toLex (i, s.orderEmbOfFin hs l)) fun l l' hl =>
          Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, (s.orderEmbOfFin hs).strictMono hl⟩)
    rw [Formula.realize_relabel, Formula.realize_not, Formula.realize_commonSolutionOf] at key
    exact key ⟨a, fun l => ha _ (s.orderEmbOfFin_mem hs l)⟩
  · have := Fintype.ofFinite ι
    let o : Fin (Fintype.card ι) ≃o ι := monoEquivOfFin ι rfl
    have key := hd' _ ((Formula.commonSolutionOf φ).relabel fun x => (o.symm x.1, x.1, x))
      (fun g _ => by
        rw [Formula.realize_relabel, Formula.realize_commonSolutionOf]
        exact h.exists_forall_realize fun i => g (o.symm i)) (fun l => toLex (o l, f (o l)))
      fun l l' hl => Prod.Lex.toLex_lt_toLex.2 (Or.inl (o.strictMono hl))
    rw [Formula.realize_relabel, Formula.realize_commonSolutionOf] at key
    simpa only [Function.comp_def, OrderIso.apply_symm_apply] using key

/-- If the families `c` and `d` have the same type, then for every tuple `a` and finitely many
formulas `θ j` there is a tuple `a'` such that the formulas `θ j (c, x)` have the same truth values
at `a` as the formulas `θ j (d, x)` at `a'`. -/
theorem SameType.exists_forall_realize_iff_realize [Finite α] {ι κ : Type*} [Finite κ]
    {M N : Type*} [L.Structure M] [L.Structure N] {c : ι → M} {d : ι → N} (h : L.SameType c d)
    (θ : κ → L.Formula (ι ⊕ α)) (a : α → M) :
    ∃ a' : α → N, ∀ j, (θ j).Realize (Sum.elim c a) ↔ (θ j).Realize (Sum.elim d a') := by
  classical
  cases nonempty_fintype κ
  obtain ⟨a', ha'⟩ := h.exists_forall_realize_sumElim (Finset.univ.image fun j =>
    if (θ j).Realize (Sum.elim c a) then θ j else (θ j).not) (x := a) fun χ hχ => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hχ
      split_ifs with hj
      exacts [hj, Formula.realize_not.2 hj]
  refine ⟨a', fun j => ?_⟩
  have := ha' _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  split_ifs at this with hj
  exacts [iff_of_true hj this, iff_of_false hj (Formula.realize_not.1 this)]

/-- The formulas `ψ i (x; zᵢ)`, for `i ∈ ι`, have **independent rows of length `m`** in the
structure `M`. That is, there are truth values `s i` and rows `e i 0, …, e i (m - 1)` of parameters
such that for every choice of one place `f i` in each row some tuple `a` in `M` has the following
property: in the row `i` the truth value of `ψ i (a; e i l)` is `s i` at the place `l = f i`, and it
is the opposite one at all later places. -/
def HasIndependentRowsAt {ι : Type u₂} {γ : ι → Type u₃} (ψ : ∀ i, L.Formula (α ⊕ γ i))
    (M : Type w) [L.Structure M] (m : ℕ) : Prop :=
  ∃ (s : ι → Prop) (e : ∀ i, Fin m → γ i → M), ∀ f : ι → Fin m, ∃ a : α → M, ∀ i,
    ((ψ i).Realize (Sum.elim a (e i (f i))) ↔ s i) ∧
      ∀ l, f i < l → ((ψ i).Realize (Sum.elim a (e i l)) ↔ ¬ s i)

/-- **The choice of a row.** Consider an array with finitely many mutually indiscernible rows
`b i`, whose columns are indexed by the lexicographic product of `ℤ` and a linear order `J`. Let `a`
be a tuple. Suppose that for every `i` there are a formula `ψ i (x; z)`, terms `t i` and a strictly
increasing map `π i : J → J` such that the truth value of `ψ i (a; t i (b i (0, j)))` changes when
the part `b i (0, j)`, `j ∈ J`, of the row is replaced by `b i (0, π i j)`, `j ∈ J`. Then the
formulas `ψ i` have independent rows of every length.

The rows of parameters are `t i (b i (l, j))` for `l ∈ ℤ`. For infinitely many `l > 0` the truth
values of `ψ i (a; t i (b i (l, j)))` are the same, and it differs from the truth value for one of
the two sequences `b i (0, j)` and `b i (0, π i j)`. The indiscernibility allows us to move the
exceptional place to any place. -/
theorem MutuallyIndiscernible.hasIndependentRowsAt [Finite α] {ι : Type u₂} [Finite ι] {β : Type u₃}
    {J : Type u₄} [LinearOrder J] {N : Type w} [L.Structure N] {b : ι → ℤ ×ₗ J → β → N}
    (hb : L.MutuallyIndiscernible ∅ b) (a : α → N) {r : ι → ℕ} {ψ : ∀ i, L.Formula (α ⊕ Fin (r i))}
    (t : ∀ i, Fin (r i) → L.Term (J × β)) {π : ι → J → J} (hπ : ∀ i, StrictMono (π i))
    (h : ∀ i, ¬ ((ψ i).Realize
        (Sum.elim a fun z => (t i z).realize fun x => b i (toLex (0, x.1)) x.2) ↔
      (ψ i).Realize
        (Sum.elim a fun z => (t i z).realize fun x => b i (toLex (0, π i x.1)) x.2))) (m : ℕ) :
    HasIndependentRowsAt ψ N m := by
  classical
  -- infinitely many truth values are the same
  have h₁ (i : ι) : ∃ (w : Prop) (g : ℕ → ℕ), StrictMono g ∧ ∀ n, ((ψ i).Realize (Sum.elim a
      fun z => (t i z).realize fun x => b i (toLex ((g n : ℤ) + 1, x.1)) x.2) ↔ w) := by
    by_cases hi : ∃ᶠ (n : ℕ) in Filter.atTop, (ψ i).Realize (Sum.elim a
      fun z => (t i z).realize fun x => b i (toLex ((n : ℤ) + 1, x.1)) x.2)
    · obtain ⟨g, hg, hg'⟩ := Filter.extraction_of_frequently_atTop hi
      exact ⟨True, g, hg, fun n => iff_true_intro (hg' n)⟩
    · obtain ⟨g, hg, hg'⟩ :=
        Filter.extraction_of_frequently_atTop (Filter.not_frequently.1 hi).frequently
      exact ⟨False, g, hg, fun n => iff_false_intro (hg' n)⟩
  choose w g hg hgw using h₁
  -- one of the two sequences has the other truth value
  have h₂ (i : ι) : ∃ ρ : J → J, StrictMono ρ ∧ ((ψ i).Realize (Sum.elim a
      fun z => (t i z).realize fun x => b i (toLex (0, ρ x.1)) x.2) ↔ ¬ w i) := by
    by_cases hi : (ψ i).Realize
        (Sum.elim a fun z => (t i z).realize fun x => b i (toLex (0, x.1)) x.2) ↔ w i
    · refine ⟨π i, hπ i, ?_⟩
      have := h i
      tauto
    · exact ⟨id, strictMono_id, by simp only [id]; tauto⟩
  choose ρ hρ hρw using h₂
  refine ⟨fun i => ¬ w i, fun i l z => (t i z).realize fun x => b i (toLex ((l : ℤ), x.1)) x.2,
    fun f => ?_⟩
  -- In the row `i` we move the member at the place `f i` to the exceptional place, and the later
  -- ones to places with the usual truth value.
  let τ (i : ι) (l : Fin m) : ℤ := if l < f i then (l : ℤ) - m else if l = f i then 0 else g i l + 1
  let δ (i : ι) (l : Fin m) : J → J := if l = f i then ρ i else id
  have hτ (i : ι) : StrictMono (τ i) := fun l l' hl => by
    have h₁ := l.2
    have h₂ := (hg i).lt_iff_lt.2 (Fin.lt_def.1 hl)
    simp only [τ, Fin.lt_def, Fin.ext_iff] at hl ⊢
    split_ifs <;> omega
  have hδ (i : ι) (l : Fin m) : StrictMono (δ i l) := by
    simp only [δ]
    split_ifs
    exacts [hρ i, strictMono_id]
  have hE (i : ι) (p p' : Fin m × J) :
      (toLex ((p.1 : ℤ), p.2) : ℤ ×ₗ J) < toLex ((p'.1 : ℤ), p'.2) ↔
        (toLex (τ i p.1, δ i p.1 p.2) : ℤ ×ₗ J) < toLex (τ i p'.1, δ i p'.1 p'.2) := by
    rw [Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_lt_toLex, (hτ i).lt_iff_lt, (hτ i).injective.eq_iff]
    refine or_congr (by simp) ?_
    simp only [Nat.cast_inj, Fin.val_inj]
    exact and_congr_right fun hl => by rw [hl, (hδ i p'.1).lt_iff_lt]
  have key := (sameTypeOver_empty_iff.1 (hb.sameTypeOver hE)).term_realize.comp
    fun x : Σ i, Fin m × Fin (r i) => (t x.1 x.2.2).relabel fun y => (x.1, (x.2.1, y.1), y.2)
  simp only [Function.comp_def, Term.realize_relabel] at key
  obtain ⟨a', ha'⟩ := key.symm.exists_forall_realize_iff_realize
    (fun x : ι × Fin m => (ψ x.1).relabel (Sum.elim .inr fun z => .inl ⟨x.1, x.2, z⟩)) a
  have h₃ (i : ι) (l : Fin m) : (ψ i).Realize (Sum.elim a' fun z => (t i z).realize
      fun x => b i (toLex ((l : ℤ), x.1)) x.2) ↔ (ψ i).Realize (Sum.elim a fun z =>
        (t i z).realize fun x => b i (toLex (τ i l, δ i l x.1)) x.2) := by
    have := ha' (i, l)
    rw [Formula.realize_relabel, Formula.realize_relabel, Sum.comp_elim, Sum.comp_elim] at this
    exact this.symm
  refine ⟨a', fun i => ⟨(h₃ i (f i)).trans ?_, fun l hl => (h₃ i l).trans ?_⟩⟩
  · simpa [τ, δ] using hρw i
  · simpa [τ, δ, hl.not_gt, hl.ne'] using hgw i l

end Arrays

/-! ### The shift -/

/-- **The shift in a row of an inp-pattern.** Let `M` contain an inp-pattern with finitely many rows
for the formulas `φ i (x; yᵢ)` and the numbers `k i`. Let `Δ` be a class of formulas `ψ(x; z)` such
that no family `ψ i`, `i ∈ ι`, of formulas in `Δ` has long independent rows in the structures that
are elementarily equivalent to `M`. Then there are a row `i`, a structure `U` that is elementarily
equivalent to `M`, an elementary substructure `N` of `U` with an automorphism `σ`, tuples `d j` in
`N` for `j ∈ ℤ` with `σ (d j) = d (j + 1)`, and a tuple `a` in `U` such that
* the tuple `a` satisfies `φ i (x; d 0)`;
* no tuple of `U` satisfies `k i` of the formulas `φ i (x; d j)`;
* if the formula `ψ(x; z)` belongs to `Δ`, then `ψ(a; e)` is true if and only if `ψ(a; σ e)` is
  true, for all tuples `e` in `N`. -/
theorem IsInpPattern.exists_shift [Finite α] {ι : Type u₂} [Finite ι] {β : ι → Type u₃}
    {M : Type w} [L.Structure M] [Nonempty M] {φ : ∀ i, L.Formula (α ⊕ β i)} {k : ι → ℕ}
    {c : ∀ i, ℕ → β i → M} (h : IsInpPattern φ k c)
    (Δ : ∀ r : ℕ, L.Formula (α ⊕ Fin r) → Prop)
    (hΔ : ∀ (r : ι → ℕ) (ψ : ∀ i, L.Formula (α ⊕ Fin (r i))), (∀ i, Δ (r i) (ψ i)) →
      ∃ m, ∀ (U : Type (max u v w u₂ u₃)) [L.Structure U], (M ≅[L] U) →
        ¬ HasIndependentRowsAt ψ U m) :
    ∃ (i : ι) (U : Type (max u v w u₂ u₃)) (_ : L.Structure U) (_ : M ≅[L] U)
      (N : L.ElementarySubstructure U) (σ : N ≃[L] N) (d : ℤ → β i → N) (a : α → U),
      (∀ j y, σ (d j y) = d (j + 1) y) ∧ (φ i).Realize (Sum.elim a fun y => d 0 y) ∧
      (∀ s : Finset ℤ, s.card = k i →
        ¬ ∃ x : α → U, ∀ j ∈ s, (φ i).Realize (Sum.elim x fun y => d j y)) ∧
      ∀ (r : ℕ) (ψ : L.Formula (α ⊕ Fin r)), Δ r ψ → ∀ e : Fin r → N,
        (ψ.Realize (Sum.elim a fun z => e z) ↔ ψ.Realize (Sum.elim a fun z => σ (e z))) := by
  classical
  -- the language with Skolem functions
  let ι₀ : L →ᴸ L.sum L.skolem₁ := LHom.sumInl
  have h' : IsInpPattern (fun i => ι₀.onFormula (φ i)) k c := by
    simpa only [IsInpPattern, LHom.realize_onFormula] using h
  obtain ⟨U, _, e, b, hb, hrow, hpath⟩ := h'.exists_mutuallyIndiscernible (ℤ ×ₗ ℤ)
  obtain ⟨a, ha⟩ := hpath fun _ => toLex (0, 0)
  let : L.Structure U := ι₀.reduct U
  have : ι₀.IsExpansionOn U := LHom.isExpansionOn_reduct ι₀ U
  have hMU : M ≅[L] U := elementarilyEquivalent_iff.2 fun θ => by
    rw [← ι₀.realize_onSentence M θ, ← ι₀.realize_onSentence U θ]
    exact e.elementarilyEquivalent.realize_sentence _
  have hd (i : ι) : (L.sum L.skolem₁).IsIndiscernibleSeq ∅ fun (j : ℤ) => b i (toLex (0, j)) := by
    have hmono : StrictMono fun j : ℤ => (toLex (0, j) : ℤ ×ₗ ℤ) := fun j j' hj =>
      Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, hj⟩)
    intro n f f' hf hf'
    exact (hb i).mono_params (Set.empty_subset _) n _ _ (hmono.comp hf) (hmono.comp hf')
  choose N d hd' hN using fun i => (hd i).exists_elementarySubstructure e.elementarilyEquivalent
  choose σ hσd hσ using fun i => hN i (OrderIso.addRight 1)
  by_contra H
  have hfail (i : ι) : ∃ (r : ℕ) (ψ : L.Formula (α ⊕ Fin r)) (e : Fin r → N i), Δ r ψ ∧
      ¬ (ψ.Realize (Sum.elim a fun z => e z) ↔ ψ.Realize (Sum.elim a fun z => σ i (e z))) := by
    by_contra! Hi
    have hinj : Function.Injective fun j : ℤ => (toLex (0, j) : ℤ ×ₗ ℤ) := fun j j' hj =>
      congrArg (fun x : ℤ ×ₗ ℤ => (ofLex x).2) hj
    have hφ (x : α → U) (j : ℤ) : (φ i).Realize (Sum.elim x fun y => d i j ⟨i, y⟩) ↔
        (ι₀.onFormula (φ i)).Realize (Sum.elim x fun y => b i (toLex (0, j)) ⟨i, y⟩) := by
      rw [ι₀.realize_onFormula]
      simp only [hd']
    refine H ⟨i, U, inferInstance, hMU, N i, σ i, fun j y => d i j ⟨i, y⟩, a, fun j y => hσd i j _,
      (hφ a 0).2 (ha i), fun s hs ⟨x, hx⟩ => hrow i (s.image fun j => toLex (0, j))
        ((Finset.card_image_of_injective _ hinj).trans hs) ⟨x, fun j' hj' => ?_⟩,
      fun r ψ hψ e => Hi r ψ e hψ⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hj'
    exact (hφ x j).1 (hx j hj)
  choose r ψ x hψ hx using hfail
  obtain ⟨m, hm⟩ := hΔ r ψ hψ
  refine hm U hMU ?_
  choose t ht htσ using fun i z => hσ i (x i z)
  have key := hb.hasIndependentRowsAt a (ψ := fun i => ι₀.onFormula (ψ i)) t
    (π := fun _ => OrderIso.addRight 1) (fun _ => (OrderIso.addRight (1 : ℤ)).strictMono)
    (fun i => by
      have := hx i
      simp only [ht, htσ] at this
      simpa only [LHom.realize_onFormula] using this) m
  simpa only [HasIndependentRowsAt, LHom.realize_onFormula] using key

end FirstOrder.Language
