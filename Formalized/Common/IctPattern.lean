module

public import Formalized.Common.SameType
public import Mathlib.ModelTheory.Satisfiability
public import TauCeti.ModelTheory.Saturation.Basic
import Formalized.Common.Monster.Saturated

/-!
# The dp-rank of a theory

Let `T` be a complete theory and `k` a natural number. The theory `T` has *dp-rank at least `k`* if
there are formulas `φ₁(x; y₁), …, φₖ(x; yₖ)`, where `x` is a single variable, and tuples `b i j` in
a monster model of `T`, for `i ≤ k` and `j < ω`, with the following property: for every function
`η : {1, …, k} → ω` there is an element `a` such that, for all `i` and `j`, the formula
`φᵢ(a; b i j)` is true if and only if `j = η i`. Such formulas and tuples are called an
*ICT-pattern* of depth `k`. The theory has dp-rank `k` if it has dp-rank at least `k`, but not at
least `k + 1`. See I. Kaplan, A. Onshuus and A. Usvyatsov, *Additivity of the dp-rank*, Trans. Amer.
Math. Soc. 365 (2013), 5783–5804, arXiv:1109.1601v2, Definition 2.4, Lemma 2.5 and the text before
Proposition 2.6.

* `FirstOrder.Language.HasIctPattern`: a structure contains an ICT-pattern of depth `k`.
* `FirstOrder.Language.Theory.DpRankGE`, `FirstOrder.Language.Theory.HasDpRank`: the theory has
  dp-rank at least `k`, and it has dp-rank `k`. In these definitions the pattern is in some model of
  the theory. By `FirstOrder.Language.Theory.dpRankGE_iff` this is the same as a pattern in a
  monster model, or in any `κ`-saturated model for an uncountable `κ`.
* `FirstOrder.Language.Theory.DpRankGE.mono`: if the dp-rank is at least `k`, then it is at least
  `l` for all `l ≤ k`.
* `FirstOrder.Language.Theory.dpRankGE_one_iff`: the dp-rank is at least `1` if and only if the
  theory has an infinite model. So complete theories of finite structures have dp-rank `0`. This is
  Remark 2.3 of the paper, and it is a test of the definition.
-/

@[expose] public section

universe u v w

open Cardinal

namespace FirstOrder.Language

variable (L : Language.{u, v})

/-- The structure `M` contains an **ICT-pattern of depth `k`** in one variable: there are formulas
`φ₁(x; y₁), …, φₖ(x; yₖ)`, where `x` is a single variable, and tuples `b i j` in `M`, for `i ≤ k`
and `j < ω`, such that for every function `η` from `{1, …, k}` to `ω` there is an element `a` with
the following property: `φᵢ(a; b i j)` is true if and only if `j = η i`. -/
def HasIctPattern (M : Type w) [L.Structure M] (k : ℕ) : Prop :=
  ∃ (m : Fin k → ℕ) (φ : ∀ i, L.Formula (Fin 1 ⊕ Fin (m i))) (b : ∀ i, ℕ → Fin (m i) → M),
    ∀ η : Fin k → ℕ, ∃ a : Fin 1 → M, ∀ i j, (φ i).Realize (Sum.elim a (b i j)) ↔ j = η i

variable {L}

/-- If a structure contains an ICT-pattern of depth `k`, then it contains one of every smaller
depth. -/
theorem HasIctPattern.mono {M : Type w} [L.Structure M] {k l : ℕ} (h : L.HasIctPattern M k)
    (hl : l ≤ k) : L.HasIctPattern M l := by
  obtain ⟨m, φ, b, h⟩ := h
  refine ⟨fun i => m (i.castLE hl), fun i => φ (i.castLE hl), fun i => b (i.castLE hl),
    fun η => ?_⟩
  obtain ⟨a, ha⟩ := h fun i => if hi : (i : ℕ) < l then η ⟨i, hi⟩ else 0
  exact ⟨a, fun i j => (ha (i.castLE hl) j).trans (by simp)⟩

/-- Let `N` and `M` be elementarily equivalent, and let `M` be `κ`-saturated for an uncountable
cardinal `κ`. If `N` contains an ICT-pattern of depth `k`, then so does `M`. -/
theorem HasIctPattern.of_isSaturated {M : Type w} [L.Structure M] {N : Type*} [L.Structure N]
    {κ : Cardinal.{w}} (hκ : ℵ₀ < κ) (hM : L.IsSaturated κ M) (hNM : N ≅[L] M) {k : ℕ}
    (h : L.HasIctPattern N k) : L.HasIctPattern M k := by
  obtain ⟨m, φ, b, h⟩ := h
  choose a ha using h
  have hempty : L.SameType (Empty.elim : Empty → N) (Empty.elim : Empty → M) := fun φ => by
    have := hNM.realize_sentence φ
    rwa [Sentence.Realize, Sentence.Realize, Subsingleton.elim (default : Empty → N) Empty.elim,
      Subsingleton.elim (default : Empty → M) Empty.elim] at this
  -- the parameters and the elements `a` form one countable family
  obtain ⟨d, hd⟩ := hM.exists_sameType_sumElim hκ.le (lift_mk_lt_of_countable hκ)
    (lift_mk_lt_of_countable hκ) hempty
    (Sum.elim (fun p : Σ i, ℕ × Fin (m i) => b p.1 p.2.1 p.2.2)
      fun p : (Fin k → ℕ) × Fin 1 => a p.1 p.2)
  refine ⟨m, φ, fun i j l => d (.inl ⟨i, j, l⟩), fun η => ⟨fun l => d (.inr (η, l)), fun i j => ?_⟩⟩
  rw [← ha η i j]
  have := hd ((φ i).relabel (Sum.elim (fun l => .inr (.inr (η, l))) fun l => .inr (.inl ⟨i, j, l⟩)))
  simp only [Formula.realize_relabel, Sum.comp_elim] at this
  exact this.symm

namespace Theory

variable (T : L.Theory)

/-- The theory `T` has **dp-rank at least `k`**: some model of `T` contains an ICT-pattern of depth
`k`. -/
def DpRankGE (k : ℕ) : Prop :=
  ∃ (M : Type (max u v)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T), L.HasIctPattern M k

/-- The theory `T` has **dp-rank `k`**: it has dp-rank at least `k`, but not at least `k + 1`. -/
def HasDpRank (k : ℕ) : Prop := T.DpRankGE k ∧ ¬ T.DpRankGE (k + 1)

variable {T}

theorem DpRankGE.mono {k l : ℕ} (h : T.DpRankGE k) (hl : l ≤ k) : T.DpRankGE l :=
  let ⟨M, _, hM, hT, h⟩ := h
  ⟨M, _, hM, hT, HasIctPattern.mono h hl⟩

/-- Let `U` be a `κ`-saturated model of the complete theory `T` for an uncountable cardinal `κ`, for
example a monster model. Then `T` has dp-rank at least `k` if and only if `U` contains an
ICT-pattern of depth `k`. -/
theorem dpRankGE_iff (hT : T.IsComplete) {κ : Cardinal.{max u v}} (hκ : ℵ₀ < κ)
    {U : Type (max u v)} [L.Structure U] [Nonempty U] [U ⊨ T] (hU : L.IsSaturated κ U) {k : ℕ} :
    T.DpRankGE k ↔ L.HasIctPattern U k :=
  ⟨fun ⟨M, _, _, _, h⟩ => h.of_isSaturated hκ hU (hT.models_elementarily_equivalent M U),
    fun h => ⟨U, _, ‹_›, ‹_›, h⟩⟩

/-- A theory has dp-rank at least `1` if and only if it has an infinite model. -/
theorem dpRankGE_one_iff : T.DpRankGE 1 ↔
    ∃ (M : Type (max u v)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T), Infinite M := by
  constructor
  · rintro ⟨M, _, hM, hT, m, φ, b, h⟩
    refine ⟨M, _, hM, hT, ?_⟩
    choose a ha using fun k : ℕ => h fun _ => k
    refine Infinite.of_injective (fun k => a k 0) fun k l hkl => ?_
    have hkl : a k = a l := funext fun i => by rw [Subsingleton.elim i 0]; exact hkl
    exact (ha l 0 k).1 (hkl ▸ (ha k 0 k).2 rfl)
  · rintro ⟨M, _, hM, hT, _⟩
    let b := Infinite.natEmbedding M
    refine ⟨M, _, hM, hT, fun _ => 1, fun _ => (Term.var (.inl 0)).equal (Term.var (.inr 0)),
      fun _ j _ => b j, fun η => ⟨fun _ => b (η 0), fun i j => ?_⟩⟩
    rw [Subsingleton.elim i 0, Formula.realize_equal]
    exact b.injective.eq_iff.trans eq_comm

end Theory

end FirstOrder.Language
