module

public import Formalized.P0158.TwoSequences
public import Formalized.Common.NSOP1.Sequences

/-!
# Dp-rank at most one: a finite form

Let `p(w)` be a partial type of dp-rank at most one, and let `χ₁(w; y₁)` and `χ₂(w; y₂)` be
formulas. Then there are a finite part `p₀` of `p` and a number `N` such that there are no
sequences `a₀, …, a_{N-1}` and `b₀, …, b_{N-1}` with the following property: for all `i < i'` and
`k < k'` some realization `w` of `p₀` satisfies `χ₁(w; aᵢ)`, `¬χ₁(w; aᵢ')`, `χ₂(w; b_k)` and
`¬χ₂(w; b_k')` (`P0158.exists_finset_forall_exists_lt`).

This form needs no indiscernible sequences in its statement. It follows from the definition by
compactness and Ramsey's theorem.
-/

@[expose] public section

universe u v w

open Cardinal FirstOrder FirstOrder.Language

namespace P0158

section General

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {C : Set M}

theorem sameTypeOver_comp {β γ : Type*} {x y : β → M} (h : L.SameTypeOver C x y) (f : γ → β) :
    L.SameTypeOver C (x ∘ f) (y ∘ f) := by
  have := SameType.comp h (Sum.map f id)
  rwa [Sum.elim_comp_map, Sum.elim_comp_map] at this

/-- An indiscernible sequence stays indiscernible if the entries of its members are rearranged. -/
theorem isIndiscernibleSeq_comp {I : Type*} [LinearOrder I] {β γ : Type*} {s : I → β → M}
    (hs : L.IsIndiscernibleSeq C s) (π : γ → β) : L.IsIndiscernibleSeq C fun n => s n ∘ π := by
  rw [isIndiscernibleSeq_iff_sameTypeOver] at hs ⊢
  intro n f f' hf hf'
  exact sameTypeOver_comp (hs n f f' hf hf') fun x : Fin n × γ => (x.1, π x.2)

/-- The formula inside `gridFormula`: the tuple `w` satisfies the formulas in `p₀`, and it
satisfies `χ₁` with the first of four tuples but not with the second one, and `χ₂` with the third
one but not with the fourth one. -/
noncomputable def gridMatrix {l : ℕ} {β₁ β₂ : Type} (χ₁ : L.Formula (Fin l ⊕ β₁))
    (χ₂ : L.Formula (Fin l ⊕ β₂)) (p₀ : Finset (L.Formula (Fin l))) :
    L.Formula ((Fin 4 × (β₁ ⊕ β₂)) ⊕ Fin l) :=
  (Formula.iInf fun χ : p₀ => (χ : L.Formula (Fin l)).relabel Sum.inr) ⊓
    (χ₁.relabel (Sum.elim Sum.inr fun y => Sum.inl (0, Sum.inl y)) ⊓
    ((χ₁.relabel (Sum.elim Sum.inr fun y => Sum.inl (1, Sum.inl y))).not ⊓
    (χ₂.relabel (Sum.elim Sum.inr fun y => Sum.inl (2, Sum.inr y)) ⊓
    (χ₂.relabel (Sum.elim Sum.inr fun y => Sum.inl (3, Sum.inr y))).not)))

theorem realize_gridMatrix {l : ℕ} {β₁ β₂ : Type} {χ₁ : L.Formula (Fin l ⊕ β₁)}
    {χ₂ : L.Formula (Fin l ⊕ β₂)} {p₀ : Finset (L.Formula (Fin l))}
    {v : Fin 4 × (β₁ ⊕ β₂) → M} {w : Fin l → M} :
    (gridMatrix χ₁ χ₂ p₀).Realize (Sum.elim v w) ↔ (∀ χ ∈ p₀, χ.Realize w) ∧
      χ₁.Realize (Sum.elim w fun y => v (0, .inl y)) ∧
      ¬ χ₁.Realize (Sum.elim w fun y => v (1, .inl y)) ∧
      χ₂.Realize (Sum.elim w fun y => v (2, .inr y)) ∧
      ¬ χ₂.Realize (Sum.elim w fun y => v (3, .inr y)) := by
  have h1 (k : Fin 4) : Sum.elim v w ∘ Sum.elim Sum.inr (fun y : β₁ => Sum.inl (k, Sum.inl y)) =
      Sum.elim w fun y => v (k, .inl y) := by ext (i | i) <;> rfl
  have h2 (k : Fin 4) : Sum.elim v w ∘ Sum.elim Sum.inr (fun y : β₂ => Sum.inl (k, Sum.inr y)) =
      Sum.elim w fun y => v (k, .inr y) := by ext (i | i) <;> rfl
  simp only [gridMatrix, Formula.realize_inf, Formula.realize_iInf, Formula.realize_not,
    Formula.realize_relabel, Sum.elim_comp_inr, h1, h2, Subtype.forall]

/-- The formula about four tuples that says that `gridMatrix` has a solution. -/
noncomputable def gridFormula {l : ℕ} {β₁ β₂ : Type} (χ₁ : L.Formula (Fin l ⊕ β₁))
    (χ₂ : L.Formula (Fin l ⊕ β₂)) (p₀ : Finset (L.Formula (Fin l))) :
    L.Formula (Fin 4 × (β₁ ⊕ β₂)) :=
  Formula.iExs (Fin l) (gridMatrix χ₁ χ₂ p₀)

theorem realize_gridFormula {l : ℕ} {β₁ β₂ : Type} {χ₁ : L.Formula (Fin l ⊕ β₁)}
    {χ₂ : L.Formula (Fin l ⊕ β₂)} {p₀ : Finset (L.Formula (Fin l))}
    {v : Fin 4 × (β₁ ⊕ β₂) → M} :
    (gridFormula χ₁ χ₂ p₀).Realize v ↔ ∃ w : Fin l → M, (∀ χ ∈ p₀, χ.Realize w) ∧
      χ₁.Realize (Sum.elim w fun y => v (0, .inl y)) ∧
      ¬ χ₁.Realize (Sum.elim w fun y => v (1, .inl y)) ∧
      χ₂.Realize (Sum.elim w fun y => v (2, .inr y)) ∧
      ¬ χ₂.Realize (Sum.elim w fun y => v (3, .inr y)) := by
  simp only [gridFormula, Formula.realize_iExs, realize_gridMatrix]

/-- The formula inside `neFormula`: the tuple `w` satisfies the formulas in `p₀`, it satisfies `χ₁`
with exactly one of the first two of four tuples, and `χ₂` with exactly one of the last two. -/
noncomputable def neMatrix {l : ℕ} {β₁ β₂ : Type} (χ₁ : L.Formula (Fin l ⊕ β₁))
    (χ₂ : L.Formula (Fin l ⊕ β₂)) (p₀ : Finset (L.Formula (Fin l))) :
    L.Formula ((Fin 4 × (β₁ ⊕ β₂)) ⊕ Fin l) :=
  (Formula.iInf fun χ : p₀ => (χ : L.Formula (Fin l)).relabel Sum.inr) ⊓
    ((χ₁.relabel (Sum.elim Sum.inr fun y => Sum.inl (0, Sum.inl y))).iff
      (χ₁.relabel (Sum.elim Sum.inr fun y => Sum.inl (1, Sum.inl y))).not ⊓
    (χ₂.relabel (Sum.elim Sum.inr fun y => Sum.inl (2, Sum.inr y))).iff
      (χ₂.relabel (Sum.elim Sum.inr fun y => Sum.inl (3, Sum.inr y))).not)

theorem realize_neMatrix {l : ℕ} {β₁ β₂ : Type} {χ₁ : L.Formula (Fin l ⊕ β₁)}
    {χ₂ : L.Formula (Fin l ⊕ β₂)} {p₀ : Finset (L.Formula (Fin l))}
    {v : Fin 4 × (β₁ ⊕ β₂) → M} {w : Fin l → M} :
    (neMatrix χ₁ χ₂ p₀).Realize (Sum.elim v w) ↔ (∀ χ ∈ p₀, χ.Realize w) ∧
      (χ₁.Realize (Sum.elim w fun y => v (0, .inl y)) ↔
        ¬ χ₁.Realize (Sum.elim w fun y => v (1, .inl y))) ∧
      (χ₂.Realize (Sum.elim w fun y => v (2, .inr y)) ↔
        ¬ χ₂.Realize (Sum.elim w fun y => v (3, .inr y))) := by
  have h1 (k : Fin 4) : Sum.elim v w ∘ Sum.elim Sum.inr (fun y : β₁ => Sum.inl (k, Sum.inl y)) =
      Sum.elim w fun y => v (k, .inl y) := by ext (i | i) <;> rfl
  have h2 (k : Fin 4) : Sum.elim v w ∘ Sum.elim Sum.inr (fun y : β₂ => Sum.inl (k, Sum.inr y)) =
      Sum.elim w fun y => v (k, .inr y) := by ext (i | i) <;> rfl
  simp only [neMatrix, Formula.realize_inf, Formula.realize_iInf, Formula.realize_not,
    Formula.realize_iff, Formula.realize_relabel, Sum.elim_comp_inr, h1, h2, Subtype.forall]

/-- The formula about four tuples that says that `neMatrix` has a solution. -/
noncomputable def neFormula {l : ℕ} {β₁ β₂ : Type} (χ₁ : L.Formula (Fin l ⊕ β₁))
    (χ₂ : L.Formula (Fin l ⊕ β₂)) (p₀ : Finset (L.Formula (Fin l))) :
    L.Formula (Fin 4 × (β₁ ⊕ β₂)) :=
  Formula.iExs (Fin l) (neMatrix χ₁ χ₂ p₀)

theorem realize_neFormula {l : ℕ} {β₁ β₂ : Type} {χ₁ : L.Formula (Fin l ⊕ β₁)}
    {χ₂ : L.Formula (Fin l ⊕ β₂)} {p₀ : Finset (L.Formula (Fin l))}
    {v : Fin 4 × (β₁ ⊕ β₂) → M} :
    (neFormula χ₁ χ₂ p₀).Realize v ↔ ∃ w : Fin l → M, (∀ χ ∈ p₀, χ.Realize w) ∧
      (χ₁.Realize (Sum.elim w fun y => v (0, .inl y)) ↔
        ¬ χ₁.Realize (Sum.elim w fun y => v (1, .inl y))) ∧
      (χ₂.Realize (Sum.elim w fun y => v (2, .inr y)) ↔
        ¬ χ₂.Realize (Sum.elim w fun y => v (3, .inr y))) := by
  simp only [neFormula, Formula.realize_iExs, realize_neMatrix]

end General

variable {L : Language.{u, v}} {T : L.Theory} {𝕄 : Type (max u v)} [L.Structure 𝕄] [Nonempty 𝕄]
  [𝕄 ⊨ T] {κ : Cardinal.{max u v}} {l : ℕ} {p : Set (L.Formula (Fin l))}

/-- **Dp-rank at most one, finite form.** For formulas `χ₁(w; y₁)` and `χ₂(w; y₂)` there are a
finite part `p₀` of `p` and a number `N` such that for all sequences `a` and `b` there are
`i < i' < N` and `k < k' < N` for which no realization `w` of `p₀` satisfies `χ₁(w; aᵢ)`,
`¬χ₁(w; aᵢ')`, `χ₂(w; b_k)` and `¬χ₂(w; b_k')`. -/
theorem exists_finset_forall_exists_lt (hκ : ℵ₀ < κ) (h𝕄 : L.IsSaturated κ 𝕄)
    (h : T.DpRankLE p 1) {β₁ β₂ : Type} [Finite β₁] [Finite β₂] (χ₁ : L.Formula (Fin l ⊕ β₁))
    (χ₂ : L.Formula (Fin l ⊕ β₂)) :
    ∃ (p₀ : Finset (L.Formula (Fin l))) (N : ℕ), ↑p₀ ⊆ p ∧
      ∀ (a : ℕ → β₁ → 𝕄) (b : ℕ → β₂ → 𝕄), ∃ i i' k k', i < i' ∧ i' < N ∧ k < k' ∧ k' < N ∧
        ∀ w : Fin l → 𝕄, (∀ χ ∈ p₀, χ.Realize w) → χ₁.Realize (Sum.elim w (a i)) →
          ¬ χ₁.Realize (Sum.elim w (a i')) → χ₂.Realize (Sum.elim w (b k)) →
          χ₂.Realize (Sum.elim w (b k')) := by
  classical
  by_contra hcon
  have hcon' : ∀ (p₀ : Finset (L.Formula (Fin l))) (N : ℕ), ↑p₀ ⊆ p →
      ∃ (a : ℕ → β₁ → 𝕄) (b : ℕ → β₂ → 𝕄), ∀ i i' k k', i < i' → i' < N → k < k' → k' < N →
        ∃ w : Fin l → 𝕄, (∀ χ ∈ p₀, χ.Realize w) ∧ χ₁.Realize (Sum.elim w (a i)) ∧
          ¬ χ₁.Realize (Sum.elim w (a i')) ∧ χ₂.Realize (Sum.elim w (b k)) ∧
          ¬ χ₂.Realize (Sum.elim w (b k')) := by
    intro p₀ N hp₀
    by_contra hno
    refine hcon ⟨p₀, N, hp₀, fun a b => ?_⟩
    by_contra hab
    refine hno ⟨a, b, fun i i' k k' hi hi' hk hk' => ?_⟩
    by_contra hw
    refine hab ⟨i, i', k, k', hi, hi', hk, hk', fun w h0 h1 h2 h3 => ?_⟩
    by_contra h4
    exact hw ⟨w, h0, h1, h2, h3, h4⟩
  have hmono : ∀ {P Q : Finset (L.Formula (Fin l))}, P ⊆ Q → ∀ {v : Fin 4 × (β₁ ⊕ β₂) → 𝕄},
      (gridFormula χ₁ χ₂ Q).Realize v → (gridFormula χ₁ χ₂ P).Realize v := by
    intro P Q hPQ v hv
    obtain ⟨w, h0, h1⟩ := realize_gridFormula.1 hv
    exact realize_gridFormula.2 ⟨w, fun χ hχ => h0 χ (hPQ hχ), h1⟩
  -- an infinite sequence of pairs of tuples, by compactness
  obtain ⟨c, hc⟩ : ∃ c : ℕ → (β₁ ⊕ β₂) → 𝕄, ∀ p₀ : Finset (L.Formula (Fin l)), ↑p₀ ⊆ p →
      ∀ f : Fin 4 → ℕ, StrictMono f →
        (gridFormula χ₁ χ₂ p₀).Realize fun x => c (f x.1) x.2 := by
    obtain ⟨x, hx⟩ := h𝕄.exists_realize_of_small hκ.le (ι := Empty) (J := ℕ × (β₁ ⊕ β₂))
      (lift_mk_lt_of_finite hκ.le) (lift_mk_lt_of_countable hκ) Empty.elim
      {φ | ∃ (p₀ : Finset (L.Formula (Fin l))) (f : Fin 4 → ℕ), ↑p₀ ⊆ p ∧ StrictMono f ∧
        φ = (gridFormula χ₁ χ₂ p₀).relabel fun x => Sum.inr (f x.1, x.2)} (by
      intro s hs
      have hs' : ∀ φ ∈ s, ∃ (p₀ : Finset (L.Formula (Fin l))) (f : Fin 4 → ℕ), ↑p₀ ⊆ p ∧
          StrictMono f ∧ φ = (gridFormula χ₁ χ₂ p₀).relabel fun x => Sum.inr (f x.1, x.2) :=
        fun φ hφ => hs hφ
      choose! P f hP hf hφ using hs'
      obtain ⟨a, b, hab⟩ := hcon' (s.biUnion P)
        (s.sup (fun φ => (Finset.univ : Finset (Fin 4)).sup (f φ)) + 1) (by
          intro χ hχ
          obtain ⟨φ, hφs, hχφ⟩ := Finset.mem_biUnion.1 hχ
          exact hP φ hφs hχφ)
      refine ⟨fun z => Sum.elim (a z.1) (b z.1) z.2, fun φ hφs => ?_⟩
      rw [hφ φ hφs, Formula.realize_relabel]
      refine hmono (Finset.subset_biUnion_of_mem P hφs) (realize_gridFormula.2 ?_)
      have hlt : ∀ k, f φ k < s.sup (fun φ => (Finset.univ : Finset (Fin 4)).sup (f φ)) + 1 :=
        fun k => Nat.lt_succ_of_le ((Finset.le_sup (f := f φ) (Finset.mem_univ k)).trans
          (Finset.le_sup (f := fun φ => (Finset.univ : Finset (Fin 4)).sup (f φ)) hφs))
      exact hab (f φ 0) (f φ 1) (f φ 2) (f φ 3) (hf φ hφs (by decide)) (hlt 1)
        (hf φ hφs (by decide)) (hlt 3))
    refine ⟨fun n y => x (n, y), fun p₀ hp₀ f hf => ?_⟩
    have := hx _ ⟨p₀, f, hp₀, hf, rfl⟩
    rw [Formula.realize_relabel] at this
    exact this
  -- an indiscernible sequence of order type `ω + ω` with the same property
  have : Countable (Fin 2 ×ₗ ℕ) := inferInstanceAs (Countable (Fin 2 × ℕ))
  have hI : lift.{max u v} #((Fin 2 ×ₗ ℕ) × (β₁ ⊕ β₂)) < lift.{0} κ :=
    lift_mk_prod_lt hκ.le (lift_mk_lt_of_countable hκ) (lift_mk_lt_of_finite hκ.le)
  obtain ⟨c', hc', -, hEM⟩ := h𝕄.exists_isIndiscernibleSeq' hκ.le (N := 𝕄) rfl c hI
  let f₄ : Fin 4 → Fin 2 ×ₗ ℕ := ![toLex (0, 0), toLex (0, 1), toLex (1, 0), toLex (1, 1)]
  have hf₄ : StrictMono f₄ := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> simp [f₄, Prod.Lex.toLex_lt_toLex]
  have hw₀ : ∀ p₀ : Finset (L.Formula (Fin l)), ↑p₀ ⊆ p →
      (gridFormula χ₁ χ₂ p₀).Realize fun x => c' (f₄ x.1) x.2 :=
    fun p₀ hp₀ => hEM 4 _ (hc p₀ hp₀) f₄ hf₄
  -- a realization of `p` for the first two members of both halves
  obtain ⟨w, hw⟩ := h𝕄.exists_realize_of_small hκ.le (ι := Fin 4 × (β₁ ⊕ β₂)) (J := Fin l)
    (lift_mk_lt_of_finite hκ.le) (lift_mk_lt_of_finite hκ.le) (fun x => c' (f₄ x.1) x.2)
    {φ | ∃ p₀ : Finset (L.Formula (Fin l)), ↑p₀ ⊆ p ∧ φ = gridMatrix χ₁ χ₂ p₀} (by
      intro s hs
      have hs' : ∀ φ ∈ s, ∃ p₀ : Finset (L.Formula (Fin l)), ↑p₀ ⊆ p ∧
          φ = gridMatrix χ₁ χ₂ p₀ := fun φ hφ => hs hφ
      choose! P hP hφ using hs'
      obtain ⟨w, hw⟩ := realize_gridFormula.1 (hw₀ (s.biUnion P) (by
        intro χ hχ
        obtain ⟨φ, hφs, hχφ⟩ := Finset.mem_biUnion.1 hχ
        exact hP φ hφs hχφ))
      refine ⟨w, fun φ hφs => ?_⟩
      rw [hφ φ hφs, realize_gridMatrix]
      exact ⟨fun χ hχ => hw.1 χ (Finset.mem_biUnion.2 ⟨φ, hφs, hχ⟩), hw.2⟩)
  have hwp : ∀ χ ∈ p, χ.Realize w := fun χ hχ =>
    (realize_gridMatrix.1 (hw _ ⟨{χ}, by simpa using hχ, rfl⟩)).1 χ (Finset.mem_singleton_self χ)
  obtain ⟨-, h1, h2, h3, h4⟩ := realize_gridMatrix.1 (hw _ ⟨∅, by simp, rfl⟩)
  -- the two halves are mutually indiscernible
  let rows : Fin 2 → ℕ → (β₁ ⊕ β₂) → 𝕄 := fun i j y => c' (toLex (i, j)) y
  have hrows : L.MutuallyIndiscernible ∅ rows :=
    IsIndiscernibleSeq.mutuallyIndiscernible (d := fun s x => c' s x.2)
      (isIndiscernibleSeq_comp hc' Prod.snd)
  rcases sameTypeOver_or hκ h𝕄 h hwp (lift_mk_lt_of_finite hκ.le) hrows with h0 | h0
  · have := (sameTypeOver_comp h0 Sum.inl).realize_iff (χ₁.relabel Sum.swap) w
      fun i => Or.inr ⟨i, rfl⟩
    rw [Formula.realize_relabel, Formula.realize_relabel, Sum.elim_swap, Sum.elim_swap] at this
    exact h2 (this.1 h1)
  · have := (sameTypeOver_comp h0 Sum.inr).realize_iff (χ₂.relabel Sum.swap) w
      fun i => Or.inr ⟨i, rfl⟩
    rw [Formula.realize_relabel, Formula.realize_relabel, Sum.elim_swap, Sum.elim_swap] at this
    exact h4 (this.1 h3)

/-- **Dp-rank at most one, finite form with different truth values.** For formulas `χ₁(w; y₁)`
and `χ₂(w; y₂)` there are a finite part `p₀` of `p` and a number `N` such that for all sequences
`a` and `b` there are `i < i' < N` and `k < k' < N` with the following property: if a realization
`w` of `p₀` gives different truth values to `χ₁(w; aᵢ)` and `χ₁(w; aᵢ')`, then it gives the same
truth value to `χ₂(w; b_k)` and `χ₂(w; b_k')`. -/
theorem exists_finset_forall_exists_lt_of_iff (hκ : ℵ₀ < κ) (h𝕄 : L.IsSaturated κ 𝕄)
    (h : T.DpRankLE p 1) {β₁ β₂ : Type} [Finite β₁] [Finite β₂] (χ₁ : L.Formula (Fin l ⊕ β₁))
    (χ₂ : L.Formula (Fin l ⊕ β₂)) :
    ∃ (p₀ : Finset (L.Formula (Fin l))) (N : ℕ), ↑p₀ ⊆ p ∧
      ∀ (a : ℕ → β₁ → 𝕄) (b : ℕ → β₂ → 𝕄), ∃ i i' k k', i < i' ∧ i' < N ∧ k < k' ∧ k' < N ∧
        ∀ w : Fin l → 𝕄, (∀ χ ∈ p₀, χ.Realize w) →
          (χ₁.Realize (Sum.elim w (a i)) ↔ ¬ χ₁.Realize (Sum.elim w (a i'))) →
          (χ₂.Realize (Sum.elim w (b k)) ↔ χ₂.Realize (Sum.elim w (b k'))) := by
  classical
  by_contra hcon
  have hcon' : ∀ (p₀ : Finset (L.Formula (Fin l))) (N : ℕ), ↑p₀ ⊆ p →
      ∃ (a : ℕ → β₁ → 𝕄) (b : ℕ → β₂ → 𝕄), ∀ i i' k k', i < i' → i' < N → k < k' → k' < N →
        ∃ w : Fin l → 𝕄, (∀ χ ∈ p₀, χ.Realize w) ∧
          (χ₁.Realize (Sum.elim w (a i)) ↔ ¬ χ₁.Realize (Sum.elim w (a i'))) ∧
          (χ₂.Realize (Sum.elim w (b k)) ↔ ¬ χ₂.Realize (Sum.elim w (b k'))) := by
    intro p₀ N hp₀
    by_contra hno
    refine hcon ⟨p₀, N, hp₀, fun a b => ?_⟩
    by_contra hab
    refine hno ⟨a, b, fun i i' k k' hi hi' hk hk' => ?_⟩
    by_contra hw
    refine hab ⟨i, i', k, k', hi, hi', hk, hk', fun w h0 h1 => ?_⟩
    by_contra h4
    exact hw ⟨w, h0, h1, by tauto⟩
  have hmono : ∀ {P Q : Finset (L.Formula (Fin l))}, P ⊆ Q → ∀ {v : Fin 4 × (β₁ ⊕ β₂) → 𝕄},
      (neFormula χ₁ χ₂ Q).Realize v → (neFormula χ₁ χ₂ P).Realize v := by
    intro P Q hPQ v hv
    obtain ⟨w, h0, h1⟩ := realize_neFormula.1 hv
    exact realize_neFormula.2 ⟨w, fun χ hχ => h0 χ (hPQ hχ), h1⟩
  -- an infinite sequence of pairs of tuples, by compactness
  obtain ⟨c, hc⟩ : ∃ c : ℕ → (β₁ ⊕ β₂) → 𝕄, ∀ p₀ : Finset (L.Formula (Fin l)), ↑p₀ ⊆ p →
      ∀ f : Fin 4 → ℕ, StrictMono f →
        (neFormula χ₁ χ₂ p₀).Realize fun x => c (f x.1) x.2 := by
    obtain ⟨x, hx⟩ := h𝕄.exists_realize_of_small hκ.le (ι := Empty) (J := ℕ × (β₁ ⊕ β₂))
      (lift_mk_lt_of_finite hκ.le) (lift_mk_lt_of_countable hκ) Empty.elim
      {φ | ∃ (p₀ : Finset (L.Formula (Fin l))) (f : Fin 4 → ℕ), ↑p₀ ⊆ p ∧ StrictMono f ∧
        φ = (neFormula χ₁ χ₂ p₀).relabel fun x => Sum.inr (f x.1, x.2)} (by
      intro s hs
      have hs' : ∀ φ ∈ s, ∃ (p₀ : Finset (L.Formula (Fin l))) (f : Fin 4 → ℕ), ↑p₀ ⊆ p ∧
          StrictMono f ∧ φ = (neFormula χ₁ χ₂ p₀).relabel fun x => Sum.inr (f x.1, x.2) :=
        fun φ hφ => hs hφ
      choose! P f hP hf hφ using hs'
      obtain ⟨a, b, hab⟩ := hcon' (s.biUnion P)
        (s.sup (fun φ => (Finset.univ : Finset (Fin 4)).sup (f φ)) + 1) (by
          intro χ hχ
          obtain ⟨φ, hφs, hχφ⟩ := Finset.mem_biUnion.1 hχ
          exact hP φ hφs hχφ)
      refine ⟨fun z => Sum.elim (a z.1) (b z.1) z.2, fun φ hφs => ?_⟩
      rw [hφ φ hφs, Formula.realize_relabel]
      refine hmono (Finset.subset_biUnion_of_mem P hφs) (realize_neFormula.2 ?_)
      have hlt : ∀ k, f φ k < s.sup (fun φ => (Finset.univ : Finset (Fin 4)).sup (f φ)) + 1 :=
        fun k => Nat.lt_succ_of_le ((Finset.le_sup (f := f φ) (Finset.mem_univ k)).trans
          (Finset.le_sup (f := fun φ => (Finset.univ : Finset (Fin 4)).sup (f φ)) hφs))
      exact hab (f φ 0) (f φ 1) (f φ 2) (f φ 3) (hf φ hφs (by decide)) (hlt 1)
        (hf φ hφs (by decide)) (hlt 3))
    refine ⟨fun n y => x (n, y), fun p₀ hp₀ f hf => ?_⟩
    have := hx _ ⟨p₀, f, hp₀, hf, rfl⟩
    rw [Formula.realize_relabel] at this
    exact this
  -- an indiscernible sequence of order type `ω + ω` with the same property
  have : Countable (Fin 2 ×ₗ ℕ) := inferInstanceAs (Countable (Fin 2 × ℕ))
  have hI : lift.{max u v} #((Fin 2 ×ₗ ℕ) × (β₁ ⊕ β₂)) < lift.{0} κ :=
    lift_mk_prod_lt hκ.le (lift_mk_lt_of_countable hκ) (lift_mk_lt_of_finite hκ.le)
  obtain ⟨c', hc', -, hEM⟩ := h𝕄.exists_isIndiscernibleSeq' hκ.le (N := 𝕄) rfl c hI
  let f₄ : Fin 4 → Fin 2 ×ₗ ℕ := ![toLex (0, 0), toLex (0, 1), toLex (1, 0), toLex (1, 1)]
  have hf₄ : StrictMono f₄ := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> simp [f₄, Prod.Lex.toLex_lt_toLex]
  have hw₀ : ∀ p₀ : Finset (L.Formula (Fin l)), ↑p₀ ⊆ p →
      (neFormula χ₁ χ₂ p₀).Realize fun x => c' (f₄ x.1) x.2 :=
    fun p₀ hp₀ => hEM 4 _ (hc p₀ hp₀) f₄ hf₄
  -- a realization of `p` for the first two members of both halves
  obtain ⟨w, hw⟩ := h𝕄.exists_realize_of_small hκ.le (ι := Fin 4 × (β₁ ⊕ β₂)) (J := Fin l)
    (lift_mk_lt_of_finite hκ.le) (lift_mk_lt_of_finite hκ.le) (fun x => c' (f₄ x.1) x.2)
    {φ | ∃ p₀ : Finset (L.Formula (Fin l)), ↑p₀ ⊆ p ∧ φ = neMatrix χ₁ χ₂ p₀} (by
      intro s hs
      have hs' : ∀ φ ∈ s, ∃ p₀ : Finset (L.Formula (Fin l)), ↑p₀ ⊆ p ∧
          φ = neMatrix χ₁ χ₂ p₀ := fun φ hφ => hs hφ
      choose! P hP hφ using hs'
      obtain ⟨w, hw⟩ := realize_neFormula.1 (hw₀ (s.biUnion P) (by
        intro χ hχ
        obtain ⟨φ, hφs, hχφ⟩ := Finset.mem_biUnion.1 hχ
        exact hP φ hφs hχφ))
      refine ⟨w, fun φ hφs => ?_⟩
      rw [hφ φ hφs, realize_neMatrix]
      exact ⟨fun χ hχ => hw.1 χ (Finset.mem_biUnion.2 ⟨φ, hφs, hχ⟩), hw.2⟩)
  have hwp : ∀ χ ∈ p, χ.Realize w := fun χ hχ =>
    (realize_neMatrix.1 (hw _ ⟨{χ}, by simpa using hχ, rfl⟩)).1 χ (Finset.mem_singleton_self χ)
  obtain ⟨-, h1, h3⟩ := realize_neMatrix.1 (hw _ ⟨∅, by simp, rfl⟩)
  -- the two halves are mutually indiscernible
  let rows : Fin 2 → ℕ → (β₁ ⊕ β₂) → 𝕄 := fun i j y => c' (toLex (i, j)) y
  have hrows : L.MutuallyIndiscernible ∅ rows :=
    IsIndiscernibleSeq.mutuallyIndiscernible (d := fun s x => c' s x.2)
      (isIndiscernibleSeq_comp hc' Prod.snd)
  rcases sameTypeOver_or hκ h𝕄 h hwp (lift_mk_lt_of_finite hκ.le) hrows with h0 | h0
  · have := (sameTypeOver_comp h0 Sum.inl).realize_iff (χ₁.relabel Sum.swap) w
      fun i => Or.inr ⟨i, rfl⟩
    rw [Formula.realize_relabel, Formula.realize_relabel, Sum.elim_swap, Sum.elim_swap] at this
    tauto
  · have := (sameTypeOver_comp h0 Sum.inr).realize_iff (χ₂.relabel Sum.swap) w
      fun i => Or.inr ⟨i, rfl⟩
    rw [Formula.realize_relabel, Formula.realize_relabel, Sum.elim_swap, Sum.elim_swap] at this
    tauto

end P0158
