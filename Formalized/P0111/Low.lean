module

public import Formalized.Common.Forking
import Formalized.Common.Indiscernible
public import PaperLib.ModelTheory.Classification.Basic
import Formalized.Common.NTP2Models
import Mathlib.Order.Filter.Ultrafilter.Basic
import TauCeti.ModelTheory.Ultrapower

/-!
# P0111: low theories

A formula `φ(x; y)` is *low* in a theory `T` if there is a number `k` such that the following holds
for every infinite indiscernible sequence `b 0, b 1, …` in a model of `T`: if the set of the
formulas `φ(x; b i)` is inconsistent, then it is `k`-inconsistent, that is, any `k` of the formulas
are inconsistent. The theory is *low* if all formulas are low. This is Definition 2.1 of
I. Ben-Yaacov, A. Pillay and E. Vassiliev, *Lovely pairs of models*, Ann. Pure Appl. Logic 122
(2003); the notion is due to S. Buechler.

An infinite set of formulas over a model is consistent if and only if it is realized in an
elementary extension; finitely many formulas over a model are consistent if and only if they are
realized in the model itself. By compactness, an infinite set of formulas is consistent if and only
if all its finite subsets are (`FirstOrder.Language.Formula.isConsistentAlong_iff`).
-/

@[expose] public section

universe u v w u₁ u₂

namespace FirstOrder.Language

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

/-- The set of the formulas `φ(x; b i)` is **consistent**: it is realized by one tuple in an
elementary extension. -/
def Formula.IsConsistentAlong (φ : L.Formula (α ⊕ β)) {M : Type w} [L.Structure M]
    (b : ℕ → β → M) : Prop :=
  ∃ (N : Type w) (_ : L.Structure N) (g : M ↪ₑ[L] N) (a : α → N),
    ∀ i, φ.Realize (Sum.elim a (g ∘ b i))

/-- The set of the formulas `φ(x; b i)` is **`k`-inconsistent**: no `k` of them are realized by one
tuple. -/
def Formula.IsInconsistentAlong (φ : L.Formula (α ⊕ β)) {M : Type w} [L.Structure M]
    (b : ℕ → β → M) (k : ℕ) : Prop :=
  ∀ s : Finset ℕ, s.card = k → ¬ ∃ a : α → M, ∀ i ∈ s, φ.Realize (Sum.elim a (b i))

/-- The formula `φ(x; y)` is **low** in the theory `T`. -/
def Theory.IsLowFormula (T : L.Theory) (φ : L.Formula (α ⊕ β)) : Prop :=
  ∃ k : ℕ, ∀ (M : Type (max u v u₁ u₂)) [L.Structure M] [Nonempty M] [M ⊨ T] (b : ℕ → β → M),
    L.IsIndiscernibleSeq ∅ b → ¬ φ.IsConsistentAlong b → φ.IsInconsistentAlong b k

/-- The theory `T` is **low** if all formulas `φ(x; y)` in finite tuples of variables are low. -/
def Theory.IsLow (T : L.Theory) : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), T.IsLowFormula φ

/-- If the set of the formulas is consistent, then every finite part of it is realized in the
model. -/
theorem Formula.IsConsistentAlong.exists_realize [Finite α] {φ : L.Formula (α ⊕ β)} {M : Type w}
    [L.Structure M] {b : ℕ → β → M} (h : φ.IsConsistentAlong b) (s : Finset ℕ) :
    ∃ a : α → M, ∀ i ∈ s, φ.Realize (Sum.elim a (b i)) := by
  obtain ⟨N, _, g, a, ha⟩ := h
  have key := (g.map_formula (φ.commonSolution s) fun x => b x.1 x.2).1
    (Formula.realize_commonSolution.2 ⟨a, fun i => ha i⟩)
  obtain ⟨a', ha'⟩ := Formula.realize_commonSolution.1 key
  exact ⟨a', fun i hi => ha' ⟨i, hi⟩⟩

/-- If some `n` of the formulas are inconsistent, then the whole set is inconsistent. -/
theorem Formula.IsInconsistentAlong.not_isConsistentAlong {φ : L.Formula (α ⊕ β)} {M : Type w}
    [L.Structure M] {b : ℕ → β → M} [Finite α] {n : ℕ} (h : φ.IsInconsistentAlong b n) :
    ¬ φ.IsConsistentAlong b :=
  fun hb => h (Finset.range n) (Finset.card_range n) (hb.exists_realize _)

open Filter in
/-- By compactness, the set of the formulas is consistent if and only if every finite part of it is
realized in the model. -/
theorem Formula.isConsistentAlong_iff [Finite α] {φ : L.Formula (α ⊕ β)} {M : Type w}
    [L.Structure M] [Nonempty M] {b : ℕ → β → M} :
    φ.IsConsistentAlong b ↔
      ∀ s : Finset ℕ, ∃ a : α → M, ∀ i ∈ s, φ.Realize (Sum.elim a (b i)) := by
  refine ⟨fun h => h.exists_realize, fun h => ?_⟩
  -- let `a n` satisfy the first `n` formulas; the class of this sequence in an ultrapower of `M`
  -- satisfies all of them
  choose a ha using fun n => h (Finset.range n)
  refine ⟨_, _, Ultraproduct.diagonal L (hyperfilter ℕ) M,
    fun x => ((fun n => a n x : ℕ → M) : Product (hyperfilter ℕ : Filter ℕ) _), fun i => ?_⟩
  have key := (Ultraproduct.realize_formula_cast (u := hyperfilter ℕ) φ
    (Sum.elim (fun x n => a n x) fun y _ => b i y)).2 <| by
      refine Filter.Eventually.filter_mono Nat.hyperfilter_le_atTop ?_
      filter_upwards [eventually_gt_atTop i] with n hn
      convert ha n i (Finset.mem_range.2 hn) using 1
      exact funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  exact (congrArg φ.Realize (funext (Sum.rec (fun _ => rfl) fun y =>
    (Ultraproduct.diagonal_apply (b i y)).symm))).mp key

/-- An example: the formula `x = y` is low in every theory. If the members of an indiscernible
sequence are not all equal, then they are pairwise different, and so any two of the formulas
`x = b i` are inconsistent. -/
theorem Theory.isLowFormula_equal (T : L.Theory) :
    T.IsLowFormula ((Term.var (Sum.inl 0)).equal (Term.var (Sum.inr 0)) :
      L.Formula (Fin 1 ⊕ Fin 1)) := by
  refine ⟨2, fun M _ _ _ b hb h s hs => ?_⟩
  rintro ⟨a, ha⟩
  have hr : ∀ i ∈ s, a 0 = b i 0 := fun i hi => by simpa using ha i hi
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 hs
  -- two members of the sequence are equal, so all of them are
  have key : ∀ i j i' j' : ℕ, i < j → i' < j' → b i 0 = b j 0 → b i' 0 = b j' 0 := by
    intro i j i' j' h₁ h₂ e
    have := isIndiscernibleSeq_empty_iff.1 hb 2 ![i, j] ![i', j']
      (by simpa [Fin.strictMono_iff_lt_succ] using h₁)
      (by simpa [Fin.strictMono_iff_lt_succ] using h₂)
    exact (this.eq_iff (i := (0, 0)) (j := (1, 0))).1 e
  have heq : b i 0 = b j 0 := (hr i (by simp)).symm.trans (hr j (by simp))
  have hall : ∀ n, b 0 0 = b n 0 := by
    intro n
    rcases n.eq_zero_or_pos with rfl | hn
    · rfl
    rcases hij.lt_or_gt with h₁ | h₁
    exacts [key i j 0 n h₁ hn heq, key j i 0 n h₁ hn heq.symm]
  exact h ⟨M, _, ElementaryEmbedding.refl L M, fun _ => b 0 0, fun n => by simpa using hall n⟩

end FirstOrder.Language
