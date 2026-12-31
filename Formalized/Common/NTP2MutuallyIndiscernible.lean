module

public import Formalized.Common.Indiscernible
public import Formalized.Common.NTP2Models
import Mathlib.Data.Finset.Sort
import Mathlib.SetTheory.Cardinal.Pigeonhole

/-!
# Arrays with mutually indiscernible rows for the tree property of the second kind

* `FirstOrder.Language.Formula.HasTreePropertyTwoIn.exists_mutuallyIndiscernible`: if a formula has
  the tree property of the second kind (TP₂), then this is witnessed by an array with mutually
  indiscernible rows, with as many rows as wanted and with any linear order of the columns.

See A. Chernikov, *Theories without the tree property of the second kind*, Ann. Pure Appl. Logic 165
(2014), 695–723, Lemma 1.2 and Lemma 2.2.
-/

@[expose] public section

universe u v w u₁ u₂ u₃ u₄

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

/-- An array for TP₂, described by formulas: for every choice of `k` formulas in one row there is no
common solution, and for every choice of one formula in each of finitely many rows there is one. -/
theorem Formula.HasTreePropertyTwoIn.exists_commonSolution [Finite α] {φ : L.Formula (α ⊕ β)}
    {M : Type*} [L.Structure M] (h : φ.HasTreePropertyTwoIn M) : ∃ (k : ℕ) (b : ℕ → ℕ → β → M),
      (∀ i (g : Fin k → ℕ), StrictMono g →
        ¬ (φ.commonSolution (Fin k)).Realize fun x => b i (g x.1) x.2) ∧
      ∀ (m : ℕ) (g : Fin m → ℕ), StrictMono g → ∀ f : Fin m → ℕ,
        (φ.commonSolution (Fin m)).Realize fun x => b (g x.1) (f x.1) x.2 := by
  classical
  obtain ⟨k, b, hrow, hpath⟩ := h
  refine ⟨k, b, fun i g hg => ?_, fun m g hg f => ?_⟩
  · rw [realize_commonSolution]
    rintro ⟨a, ha⟩
    refine hrow i (Finset.univ.image g) (by simp [Finset.card_image_of_injective _ hg.injective])
      ⟨a, fun j hj => ?_⟩
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hj
    exact ha l
  · obtain ⟨a, ha⟩ := hpath (Function.extend g f 0) (Finset.univ.sup g + 1)
    refine realize_commonSolution.2 ⟨a, fun l => ?_⟩
    have := ha (g l) (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ l)))
    rwa [hg.injective.extend_apply] at this

/-- **An array with mutually indiscernible rows.** Let `φ(x; y)` have the tree property of the
second kind in `M`. Then for all types `I` and all linear orders `J` there are an elementary
extension `N` of `M`, an array of tuples `b i j` in `N`, for `i ∈ I` and `j ∈ J`, and a number `k`
such that
* the rows of the array are mutually indiscernible;
* no tuple of `N` satisfies `k` of the formulas `φ(x; b i j)` that belong to one row;
* for every choice of one formula in each row some tuple of `N` satisfies all chosen formulas. -/
theorem Formula.HasTreePropertyTwoIn.exists_mutuallyIndiscernible [Finite α]
    {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M] [Nonempty M]
    (h : φ.HasTreePropertyTwoIn M) (I : Type u₃) (J : Type u₄) [LinearOrder J] :
    ∃ (N : Type (max u v w u₂ u₃ u₄)) (_ : L.Structure N) (_ : M ↪ₑ[L] N) (k : ℕ)
      (b : I → J → β → N),
      L.MutuallyIndiscernible ∅ b ∧
      (∀ i (s : Finset J), s.card = k →
        ¬ ∃ a : α → N, ∀ j ∈ s, φ.Realize (Sum.elim a (b i j))) ∧
      ∀ f : I → J, ∃ a : α → N, ∀ i, φ.Realize (Sum.elim a (b i (f i))) := by
  classical
  obtain ⟨k, c, hrow, hpath⟩ := h.exists_commonSolution
  -- a saturated elementary extension
  let μ : Cardinal.{max u v w u₂ u₃ u₄} :=
    max ℵ₀ (max (lift.{max u v w u₂ u₄} #I)
      (max (lift.{max u v w u₂ u₃} #J) (lift.{max u v w u₃ u₄} #β)))
  obtain ⟨N, _, ⟨e⟩, hN⟩ := exists_isMonster.{u, v, w, max u₂ u₃ u₄} (L := L) M (Order.succ μ)
  have : Nonempty N := Nonempty.map e inferInstance
  have hμ : μ < Order.succ μ := Order.lt_succ μ
  have hκ : ℵ₀ ≤ Order.succ μ := (le_max_left _ _).trans hμ.le
  have hI : lift.{max u v w u₂ u₃ u₄} #I < lift.{u₃} (Order.succ μ) := by
    simp [μ]
  have hJ : lift.{max u v w u₂ u₃ u₄} #J < lift.{u₄} (Order.succ μ) := by
    simp [μ]
  have hβ : lift.{max u v w u₂ u₃ u₄} #β < lift.{u₂} (Order.succ μ) := by
    simp [μ]
  have hℕ : lift.{max u v w u₂ u₃ u₄} #ℕ < lift.{0} (Order.succ μ) := by
    simp [μ]
  -- First we get as many rows as we want: we consider the sequence of the rows.
  let : LinearOrder I := linearOrderOfSTO WellOrderingRel
  obtain ⟨b, -, -, hb⟩ := hN.isSaturated.exists_isIndiscernibleSeq' hκ e.elementarilyEquivalent
    (fun i (x : ℕ × β) => c i x.1 x.2) (I := I)
    (lift_mk_prod_lt hκ hI (lift_mk_prod_lt hκ hℕ hβ))
  have hrow' : ∀ i (g : Fin k → ℕ), StrictMono g →
      ¬ (φ.commonSolution (Fin k)).Realize fun x => b i (g x.1, x.2) := by
    intro i g hg
    have := hb 1 ((φ.commonSolution (Fin k)).not.relabel fun x => (0, g x.1, x.2))
      (fun f _ => by
        rw [Formula.realize_relabel, Formula.realize_not]
        exact hrow (f 0) g hg) (fun _ => i) (Subsingleton.strictMono _)
    rwa [Formula.realize_relabel, Formula.realize_not] at this
  have hpath' : ∀ (m : ℕ) (g : Fin m → I), StrictMono g → ∀ f : Fin m → ℕ,
      (φ.commonSolution (Fin m)).Realize fun x => b (g x.1) (f x.1, x.2) := by
    intro m g hg f
    have := hb m ((φ.commonSolution (Fin m)).relabel fun x => (x.1, f x.1, x.2))
      (fun g hg => by
        rw [Formula.realize_relabel]
        exact hpath m g hg f) g hg
    rwa [Formula.realize_relabel] at this
  -- Then we consider the sequence of the columns, and index it by the lexicographic product.
  obtain ⟨d, hd, -, hd'⟩ := hN.isSaturated.exists_isIndiscernibleSeq' hκ
    (ElementaryEmbedding.refl L N).elementarilyEquivalent
    (fun j (x : I × β) => b x.1 (j, x.2)) (I := I ×ₗ J)
    (lift_mk_prod_lt hκ (lift_mk_prod_lt hκ hI hJ) (lift_mk_prod_lt hκ hI hβ))
  have hrow'' : ∀ i (g : Fin k → J), StrictMono g →
      ¬ (φ.commonSolution (Fin k)).Realize fun x => d (toLex (i, g x.1)) (i, x.2) := by
    intro i g hg
    have := hd' k ((φ.commonSolution (Fin k)).not.relabel fun x => (x.1, i, x.2))
      (fun f hf => by
        rw [Formula.realize_relabel, Formula.realize_not]
        exact hrow' i f hf) (fun l => toLex (i, g l))
        fun l l' hl => Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, hg hl⟩)
    rwa [Formula.realize_relabel, Formula.realize_not] at this
  have hpath'' : ∀ (m : ℕ) (g : Fin m → I), StrictMono g → ∀ f : I → J,
      (φ.commonSolution (Fin m)).Realize fun x => d (toLex (g x.1, f (g x.1))) (g x.1, x.2) := by
    intro m g hg f
    have := hd' m ((φ.commonSolution (Fin m)).relabel fun x => (x.1, g x.1, x.2))
      (fun f hf => by
        rw [Formula.realize_relabel]
        exact hpath' m g hg f) (fun l => toLex (g l, f (g l)))
        fun l l' hl => Prod.Lex.toLex_lt_toLex.2 (Or.inl (hg hl))
    rwa [Formula.realize_relabel] at this
  refine ⟨N, inferInstance, e, k, fun i j y => d (toLex (i, j)) (i, y),
    hd.mutuallyIndiscernible, fun i s hs => ?_, fun f => ?_⟩
  · rintro ⟨a, ha⟩
    exact hrow'' i (s.orderEmbOfFin hs) (s.orderEmbOfFin hs).strictMono
      (Formula.realize_commonSolution.2 ⟨a, fun l => ha _ (s.orderEmbOfFin_mem hs l)⟩)
  · -- by saturation, one tuple satisfies the chosen formulas of all rows
    obtain ⟨a, ha⟩ := hN.isSaturated.exists_realize_of_small hκ (lift_mk_prod_lt hκ hI hβ)
      (lift_mk_lt_of_finite (ι := α) hκ) (fun x : I × β => d (toLex (x.1, f x.1)) (x.1, x.2))
      (Set.range fun i => φ.relabel (Sum.elim .inr fun y => .inl (i, y))) fun s hs => by
        obtain ⟨t, -, rfl⟩ := Finset.subset_set_image_iff.1 (Set.image_univ ▸ hs)
        obtain ⟨a, ha⟩ := Formula.realize_commonSolution.1
          (hpath'' _ (t.orderEmbOfFin rfl) (t.orderEmbOfFin rfl).strictMono f)
        refine ⟨a, fun ψ hψ => ?_⟩
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hψ
        obtain ⟨l, rfl⟩ : i ∈ Set.range (t.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]
          exact hi
        exact Formula.realize_relabel_row.2 (ha l)
    exact ⟨a, fun i => (Formula.realize_relabel_row
      (b := fun x : I × β => d (toLex (x.1, f x.1)) (x.1, x.2))).1 (ha _ ⟨i, rfl⟩)⟩

/-! ### The choice of a row -/

end FirstOrder.Language
