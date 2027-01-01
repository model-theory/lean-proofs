module

public import Formalized.Common.IndependenceProperty
public import Formalized.Common.Indiscernible
public import Formalized.Common.NTP2Models
import Formalized.Common.FormulaWithParams
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

/-!
# Indiscernible sequences of pairs from the independence property

Let the formula `φ(x; y)` have the independence property in a saturated structure `M`. Then there
are a tuple `b` and an indiscernible sequence of tuples `c s` in `M`, where the index `s = (i, j)`
runs through the lexicographic product of `ℚ` and `{false, true}`, such that

* the sequence of the pairs `(c (i, false), c (i, true))`, `i ∈ ℚ`, is indiscernible over `b`;
* for all `i ∈ ℚ` the formula `φ(b; c (i, false))` is true and `φ(b; c (i, true))` is false.

This is `FirstOrder.Language.Formula.exists_isIndiscernibleSeq_pairs`. So one can show that a theory
is NIP by showing that the two members of a pair have the same type over `b`.

The proof uses compactness and Ramsey's theorem three times: first we get an infinite sequence such
that every pattern of truth values of `φ` occurs, then an indiscernible sequence with this property
together with a tuple `b` for the alternating pattern, and then we make the sequence of the pairs
indiscernible over `b`.
-/

@[expose] public section

universe u v w u₁ u₂

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

open Classical in
/-- The formula `∃ x, ⋀ i, ±φ(x; yᵢ)`, where the sign is positive for the indices `i` in the set `I`
and negative for the others. -/
noncomputable def Formula.pattern [Finite α] (φ : L.Formula (α ⊕ β)) {ι : Type*} [Finite ι]
    (I : Set ι) : L.Formula (ι × β) :=
  Formula.iExs α (Formula.iInf fun i : ι =>
    (if i ∈ I then φ else φ.not).relabel (Sum.elim .inr fun y => .inl (i, y)))

theorem Formula.realize_pattern [Finite α] {φ : L.Formula (α ⊕ β)} {ι : Type*} [Finite ι]
    {I : Set ι} {M : Type*} [L.Structure M] {b : ι × β → M} : (φ.pattern I).Realize b ↔
      ∃ a : α → M, ∀ i, φ.Realize (Sum.elim a fun y => b (i, y)) ↔ i ∈ I := by
  simp only [pattern, Formula.realize_iExs, Formula.realize_iInf, realize_relabel_row]
  refine exists_congr fun a => forall_congr' fun i => ?_
  by_cases hi : i ∈ I <;> simp [hi]

variable [Finite α] [Countable β] {κ : Cardinal.{w}} {M : Type w} [L.Structure M]
  {φ : L.Formula (α ⊕ β)}

/-- In a saturated structure the independence property of a formula is witnessed by one infinite
sequence. -/
theorem Formula.exists_seq_of_hasIndependencePropertyAt (h : L.IsSaturated κ M) (hκ : ℵ₀ < κ)
    (hφ : ∀ n, φ.HasIndependencePropertyAt M n) :
    ∃ d : ℕ → β → M, ∀ (t : Finset ℕ) (I : Set ℕ), ∃ a : α → M,
      ∀ i ∈ t, φ.Realize (Sum.elim a (d i)) ↔ i ∈ I := by
  classical
  obtain ⟨d, hd⟩ := h.exists_realize_of_small hκ.le (ι := Empty) (J := ℕ × β)
    (lift_mk_lt_of_finite hκ.le) (lift_mk_lt_of_countable hκ) Empty.elim
    (Set.range fun p : Finset ℕ × Set ℕ => (φ.pattern {i : p.1 | (i : ℕ) ∈ p.2}).relabel
      fun x : p.1 × β => (.inr ((x.1 : ℕ), x.2) : Empty ⊕ ℕ × β)) fun s hs => by
    obtain ⟨t, -, rfl⟩ := Finset.subset_set_image_iff.1 (Set.image_univ ▸ hs)
    obtain ⟨b, hb⟩ := hφ (t.sup (fun p => p.1.sup id) + 1)
    refine ⟨fun x => b (Fin.ofNat _ x.1) x.2, fun ψ hψ => ?_⟩
    obtain ⟨⟨F, I⟩, hp, rfl⟩ := Finset.mem_image.1 hψ
    obtain ⟨a, ha⟩ := hb {i | (i : ℕ) ∈ I}
    rw [Formula.realize_relabel]
    refine Formula.realize_pattern.2 ⟨a, fun i => ?_⟩
    have hi : (i : ℕ) < t.sup (fun p => p.1.sup id) + 1 := Nat.lt_succ_of_le
      ((Finset.le_sup (f := id) i.2).trans (Finset.le_sup (f := fun p => p.1.sup id) hp))
    have := ha (Fin.ofNat _ i)
    rw [Set.mem_ofPred_eq, Fin.val_ofNat, Nat.mod_eq_of_lt hi] at this
    exact this
  refine ⟨fun n y => d (n, y), fun t I => ?_⟩
  have := hd _ ⟨(t, I), rfl⟩
  rw [Formula.realize_relabel, Formula.realize_pattern] at this
  obtain ⟨a, ha⟩ := this
  exact ⟨a, fun i hi => ha ⟨i, hi⟩⟩

/-- **An indiscernible sequence of pairs.** If the formula `φ(x; y)` has the independence property
in the saturated structure `M`, then there are a tuple `b` and an indiscernible sequence of tuples
`c s` in `M`, indexed by the lexicographic product of `ℚ` and `{false, true}`, such that the
sequence of the pairs `(c (i, false), c (i, true))` is indiscernible over `b` and `φ(b; y)` is true
for the first and false for the second member of every pair. -/
theorem Formula.exists_isIndiscernibleSeq_pairs [Nonempty M] (h : L.IsSaturated κ M) (hκ : ℵ₀ < κ)
    (hφ : ∀ n, φ.HasIndependencePropertyAt M n) :
    ∃ (c : ℚ ×ₗ Bool → β → M) (b : α → M), L.IsIndiscernibleSeq ∅ c ∧
      L.IsIndiscernibleSeq (Set.range b)
        (fun (i : ℚ) (x : Bool × β) => c (toLex (i, x.1)) x.2) ∧
      ∀ i : ℚ, φ.Realize (Sum.elim b (c (toLex (i, false)))) ∧
        ¬ φ.Realize (Sum.elim b (c (toLex (i, true)))) := by
  classical
  have : Countable (ℚ ×ₗ Bool) := inferInstanceAs (Countable (ℚ × Bool))
  obtain ⟨d, hd⟩ := Formula.exists_seq_of_hasIndependencePropertyAt h hκ hφ
  -- an indiscernible sequence such that every pattern occurs
  obtain ⟨c, hc, -, hcd⟩ := h.exists_isIndiscernibleSeq' hκ.le
    (ElementaryEmbedding.refl L M).elementarilyEquivalent d (I := ℚ ×ₗ Bool)
    (lift_mk_lt_of_countable hκ)
  have hpat (n : ℕ) (I : Set (Fin n)) (f : Fin n → ℚ ×ₗ Bool) (hf : StrictMono f) :
      ∃ a : α → M, ∀ i, φ.Realize (Sum.elim a (c (f i))) ↔ i ∈ I := by
    refine Formula.realize_pattern.1 (hcd n (φ.pattern I) (fun g hg => ?_) f hf)
    obtain ⟨a, ha⟩ := hd (Finset.univ.image g) (g '' I)
    refine Formula.realize_pattern.2 ⟨a, fun i => ?_⟩
    rw [ha (g i) (Finset.mem_image_of_mem g (Finset.mem_univ i)), hg.injective.mem_set_image]
  -- a tuple for the alternating pattern
  obtain ⟨b, hb⟩ := h.exists_realize_of_small hκ.le (ι := (ℚ ×ₗ Bool) × β) (J := α)
    (lift_mk_lt_of_countable hκ) (lift_mk_lt_of_finite hκ.le) (fun x => c x.1 x.2)
    (Set.range fun s : ℚ ×ₗ Bool => (if (ofLex s).2 = false then φ else φ.not).relabel
      (Sum.elim .inr fun y => .inl (s, y))) fun s hs => by
    obtain ⟨t, -, rfl⟩ := Finset.subset_set_image_iff.1 (Set.image_univ ▸ hs)
    obtain ⟨a, ha⟩ := hpat _ {l | (ofLex (t.orderEmbOfFin rfl l)).2 = false}
      (t.orderEmbOfFin rfl) (t.orderEmbOfFin rfl).strictMono
    refine ⟨a, fun ψ hψ => ?_⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hψ
    obtain ⟨l, rfl⟩ : i ∈ Set.range (t.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hi
    refine Formula.realize_relabel_row.2 ?_
    have := ha l
    rw [Set.mem_ofPred_eq] at this
    by_cases hl : (ofLex (t.orderEmbOfFin rfl l)).2 = false
    · simpa [hl] using this.2 hl
    · simpa [hl] using mt this.1 hl
  have hb' (s : ℚ ×ₗ Bool) : φ.Realize (Sum.elim b (c s)) ↔ (ofLex s).2 = false := by
    have := (Formula.realize_relabel_row (b := fun x : (ℚ ×ₗ Bool) × β => c x.1 x.2)).1
      (hb _ ⟨s, rfl⟩)
    by_cases hs : (ofLex s).2 = false
    · simpa [hs] using this
    · simpa [hs] using this
  -- the sequence of the pairs, made indiscernible over `b`
  have hA : #(Set.range b) < κ := (mk_lt_aleph0 _).trans hκ
  obtain ⟨a, ha, had, had'⟩ := h.exists_isIndiscernibleSeq hκ.le hA (γ := Bool × β)
    (lift_mk_lt_of_countable hκ) (fun (n : ℕ) (x : Bool × β) => c (toLex ((n : ℚ), x.1)) x.2)
    (I := ℚ) (lift_mk_lt_of_countable hκ)
  refine ⟨fun s y => a (ofLex s).1 ((ofLex s).2, y), b, ?_, ha, fun i => ⟨?_, ?_⟩⟩
  · -- The new sequence of the tuples is indiscernible: every formula that is true for it is true
    -- for the old sequence, after an order preserving change of the indices.
    refine isIndiscernibleSeq_empty_iff.2 fun n f f' hf hf' => ?_
    by_contra hne
    obtain ⟨θ, hθ⟩ := not_forall.1 hne
    let F : Finset ℚ := Finset.univ.image (fun l => (ofLex (f l)).1) ∪
      Finset.univ.image fun l => (ofLex (f' l)).1
    let ρ (g : Fin n → ℚ ×ₗ Bool) (x : Fin n × β) : ℚ × Bool × β :=
      ((ofLex (g x.1)).1, (ofLex (g x.1)).2, x.2)
    obtain ⟨g, hg, hg'⟩ := had
      ((L.lhomWithConstants (Set.range b)).onFormula ((θ.relabel (ρ f)).iff (θ.relabel (ρ f'))).not)
      F (by
        rw [LHom.realize_onFormula, Formula.realize_not, Formula.realize_iff,
          Formula.realize_relabel, Formula.realize_relabel]
        exact hθ)
    rw [LHom.realize_onFormula, Formula.realize_not, Formula.realize_iff, Formula.realize_relabel,
      Formula.realize_relabel] at hg'
    have hmono {k : Fin n → ℚ ×ₗ Bool} (hk : StrictMono k) (hkF : ∀ l, (ofLex (k l)).1 ∈ F) :
        StrictMono fun l => toLex ((g (ofLex (k l)).1 : ℚ), (ofLex (k l)).2) := by
      intro l l' hl
      rcases Prod.Lex.lt_iff.1 (hk hl) with h' | ⟨h', h''⟩
      · exact Prod.Lex.toLex_lt_toLex.2 (.inl (Nat.cast_lt.2 (hg (hkF l) (hkF l') h')))
      · exact Prod.Lex.toLex_lt_toLex.2 (.inr ⟨by rw [h'], h''⟩)
    exact hg' (isIndiscernibleSeq_empty_iff.1 hc n _ _ (hmono hf fun l => by simp [F])
      (hmono hf' fun l => by simp [F]) θ)
  · have := had' 1 ((φ.relabel (Sum.map id fun y => ((0 : Fin 1), false, y))).withParams
      fun x => ⟨b x, mem_range_self x⟩) (fun f _ => by
        rw [Formula.realize_withParams, Formula.realize_relabel, Sum.elim_comp_map]
        exact (hb' (toLex ((f 0 : ℚ), false))).2 rfl) (fun _ => i) (Subsingleton.strictMono _)
    rw [Formula.realize_withParams, Formula.realize_relabel, Sum.elim_comp_map] at this
    exact this
  · have := had' 1 ((φ.relabel (Sum.map id fun y => ((0 : Fin 1), true, y))).not.withParams
      fun x => ⟨b x, mem_range_self x⟩) (fun f _ => by
        rw [Formula.realize_withParams, Formula.realize_not, Formula.realize_relabel,
          Sum.elim_comp_map]
        exact mt (hb' (toLex ((f 0 : ℚ), true))).1 (by simp)) (fun _ => i)
        (Subsingleton.strictMono _)
    rw [Formula.realize_withParams, Formula.realize_not, Formula.realize_relabel,
      Sum.elim_comp_map] at this
    exact this

end FirstOrder.Language
