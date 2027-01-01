module

public import Formalized.P0158.FourSequences
public import Formalized.P0158.CountUniform
public import Formalized.P0158.RichSubset

/-!
# A weak bound for the number of traces on realizations of the type

Let `p(w)` be a partial type of dp-rank at most one, and let `χ(w; v, z)` be a formula without the
independence property, where `v` has the same length as `w`.

`P0158.exists_card_le_pow_four`: there are a finite part `p₀` of `p` and a constant `C` such that
for every tuple `c` and every nonempty finite set `V` of realizations of `p₀` there are at most
`C * |V| ^ 4` sets of the form `{v ∈ V | χ(w; v, c)}` with `w` a realization of `p₀`.

The exponent `4` does not depend on the formula. This is what is needed later; in general the
exponent depends on the formula.

By `P0158.exists_card_le_rpow_uniform` it is enough to bound the number of pairs in the families
`P0158.members` by `C₀ * |V| ^ (7 / 4)`. If this fails, there is a set all of whose four-element
subsets have many common neighbours (`P0158.exists_rich_subset`). By compactness and Ramsey's
theorem we get four mutually indiscernible sequences and a sequence of common neighbours of their
second members. One of the four sequences is indiscernible over two of the common neighbours
(`P0158.exists_isIndiscernibleSeq_of_four`), and this contradicts the finite form of dp-rank at
most one.
-/

@[expose] public section

universe u v w

open Cardinal FirstOrder FirstOrder.Language

namespace P0158

section General

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {l : ℕ} {δ : Type}

/-- The places of the tuples of `neFormula` in the formula `richMatrix`: the first two tuples are
the tuples with indices `2 * j` and `2 * j + 1` of nine given tuples, and the last two consist of
the new tuples with indices `a` and `b` and of the second part of the ninth given tuple. -/
def richMap {ι : Type} (j : Fin 4) (a b : ι) :
    Fin 4 × ((Fin l ⊕ δ) ⊕ (Fin l ⊕ δ)) → (Fin 9 × (Fin l ⊕ δ)) ⊕ (ι × Fin l) :=
  fun x => match x with
    | (k, .inl z) => .inl ((if k = 0 then ⟨2 * j, by omega⟩ else ⟨2 * j + 1, by omega⟩), z)
    | (k, .inr (.inl i)) => .inr ((if k = 2 then a else b), i)
    | (_, .inr (.inr d)) => .inl (8, .inr d)

/-- The formula about nine tuples `x₀, …, x₈` and a family `v` of tuples that says: the tuples
`v (e t)` for `t < n` realize `p₀`, and for each `j < 4` and all `a < b < n` some realization `w`
of `p₀` gives different truth values to `χ(w; x_{2j})` and `χ(w; x_{2j+1})`, and to
`χ(w; v (e a), c)` and `χ(w; v (e b), c)`, where `c` is the second part of `x₈`. -/
noncomputable def richMatrix {ι : Type} (χ : L.Formula (Fin l ⊕ (Fin l ⊕ δ)))
    (p₀ : Finset (L.Formula (Fin l))) (n : ℕ) (e : Fin n → ι) :
    L.Formula ((Fin 9 × (Fin l ⊕ δ)) ⊕ (ι × Fin l)) :=
  (Formula.iInf fun x : Fin n × p₀ =>
      (x.2 : L.Formula (Fin l)).relabel fun k => Sum.inr (e x.1, k)) ⊓
    Formula.iInf fun y : Fin 4 × {q : Fin n × Fin n // q.1 < q.2} =>
      (neFormula χ χ p₀).relabel (richMap y.1 (e y.2.1.1) (e y.2.1.2))

theorem realize_richMatrix {ι : Type} {χ : L.Formula (Fin l ⊕ (Fin l ⊕ δ))}
    {p₀ : Finset (L.Formula (Fin l))} {n : ℕ} {e : Fin n → ι} {x : Fin 9 × (Fin l ⊕ δ) → M}
    {v : ι × Fin l → M} :
    (richMatrix χ p₀ n e).Realize (Sum.elim x v) ↔
      (∀ t, ∀ ψ ∈ p₀, ψ.Realize fun k => v (e t, k)) ∧
      ∀ (j : Fin 4) (a b : Fin n), a < b → ∃ w : Fin l → M, (∀ ψ ∈ p₀, ψ.Realize w) ∧
        (χ.Realize (Sum.elim w fun z => x (⟨2 * j, by omega⟩, z)) ↔
          ¬ χ.Realize (Sum.elim w fun z => x (⟨2 * j + 1, by omega⟩, z))) ∧
        (χ.Realize (Sum.elim w (Sum.elim (fun k => v (e a, k)) fun d => x (8, .inr d))) ↔
          ¬ χ.Realize (Sum.elim w (Sum.elim (fun k => v (e b, k)) fun d => x (8, .inr d)))) := by
  have e0 : ∀ (j : Fin 4) (a b : ι),
      (fun y => (Sum.elim x v ∘ richMap j a b) (0, Sum.inl y)) =
        fun z => x (⟨2 * j, by omega⟩, z) := fun j a b => rfl
  have e1 : ∀ (j : Fin 4) (a b : ι),
      (fun y => (Sum.elim x v ∘ richMap j a b) (1, Sum.inl y)) =
        fun z => x (⟨2 * j + 1, by omega⟩, z) := fun j a b => rfl
  have e2 : ∀ (j : Fin 4) (a b : ι),
      (fun y => (Sum.elim x v ∘ richMap j a b) (2, Sum.inr y)) =
        Sum.elim (fun k => v (a, k)) fun d => x (8, .inr d) := by
    intro j a b
    funext y
    rcases y with y | y <;> rfl
  have e3 : ∀ (j : Fin 4) (a b : ι),
      (fun y => (Sum.elim x v ∘ richMap j a b) (3, Sum.inr y)) =
        Sum.elim (fun k => v (b, k)) fun d => x (8, .inr d) := by
    intro j a b
    funext y
    rcases y with y | y <;> rfl
  simp only [richMatrix, Formula.realize_inf, Formula.realize_iInf,
    Formula.realize_relabel, realize_neFormula, Prod.forall, Subtype.forall, e0, e1, e2, e3]
  exact and_congr ⟨fun h t ψ hψ => h t ψ hψ, fun h t ψ hψ => h t ψ hψ⟩ Iff.rfl

/-- The formula about nine tuples that says that `richMatrix` has a solution. -/
noncomputable def richFormula (χ : L.Formula (Fin l ⊕ (Fin l ⊕ δ)))
    (p₀ : Finset (L.Formula (Fin l))) (n : ℕ) : L.Formula (Fin 9 × (Fin l ⊕ δ)) :=
  Formula.iExs (Fin n × Fin l) (richMatrix χ p₀ n id)

/-- A solution of `richMatrix` gives solutions for smaller parts of the type and fewer tuples. -/
theorem realize_richMatrix_mono {ι : Type} {χ : L.Formula (Fin l ⊕ (Fin l ⊕ δ))}
    {p₀ q₀ : Finset (L.Formula (Fin l))} (hpq : p₀ ⊆ q₀) {n n' : ℕ} (hn : n ≤ n')
    {e : Fin n → ι} {e' : Fin n' → ι} (he : ∀ t : Fin n, e' (Fin.castLE hn t) = e t)
    {x : Fin 9 × (Fin l ⊕ δ) → M} {v : ι × Fin l → M}
    (h : (richMatrix χ q₀ n' e').Realize (Sum.elim x v)) :
    (richMatrix χ p₀ n e).Realize (Sum.elim x v) := by
  rw [realize_richMatrix] at h ⊢
  refine ⟨fun t ψ hψ => ?_, fun j a b hab => ?_⟩
  · rw [← he t]
    exact h.1 _ ψ (hpq hψ)
  · obtain ⟨w, h1, h2, h3⟩ := h.2 j (Fin.castLE hn a) (Fin.castLE hn b) (by simpa using hab)
    refine ⟨w, fun ψ hψ => h1 ψ (hpq hψ), h2, ?_⟩
    rwa [he a, he b] at h3

end General

variable {L : Language.{u, v}} {T : L.Theory} {𝕄 : Type (max u v)} [L.Structure 𝕄] [Nonempty 𝕄]
  [𝕄 ⊨ T] {κ : Cardinal.{max u v}} {l : ℕ} {p : Set (L.Formula (Fin l))}

/-- **No rich configurations.** It is not possible to find, for every finite part `p₀` of `p` and
all numbers `n` and `N₁`, a sequence of tuples such that `richFormula χ p₀ n` is true for all
increasing tuples of nine of its first `N₁` members. -/
theorem not_forall_exists_rich (hκ : ℵ₀ < κ) (h𝕄 : L.IsSaturated κ 𝕄) (h : T.DpRankLE p 1)
    {δ : Type} [Finite δ] (χ : L.Formula (Fin l ⊕ (Fin l ⊕ δ))) :
    ¬ ∀ (p₀ : Finset (L.Formula (Fin l))) (n N₁ : ℕ), ↑p₀ ⊆ p →
      ∃ x : ℕ → (Fin l ⊕ δ) → 𝕄, ∀ f : Fin 9 → ℕ, StrictMono f → (∀ i, f i < N₁) →
        (richFormula χ p₀ n).Realize fun z => x (f z.1) z.2 := by
  classical
  intro H
  obtain ⟨p₁, N, hp₁, hgrid⟩ := exists_finset_forall_exists_lt_of_iff hκ h𝕄 h χ χ
  have hmono : ∀ {P Q : Finset (L.Formula (Fin l))} {n n' : ℕ}, P ⊆ Q → n ≤ n' →
      ∀ {x : Fin 9 × (Fin l ⊕ δ) → 𝕄}, (richFormula χ Q n').Realize x →
        (richFormula χ P n).Realize x := by
    intro P Q n n' hPQ hn x hx
    obtain ⟨v, hv⟩ := Formula.realize_iExs.1 hx
    refine Formula.realize_iExs.2 ⟨fun z => v (Fin.castLE hn z.1, z.2), ?_⟩
    rw [realize_richMatrix] at hv ⊢
    refine ⟨fun t ψ hψ => hv.1 (Fin.castLE hn t) ψ (hPQ hψ), fun j a b hab => ?_⟩
    obtain ⟨w, h1, h2, h3⟩ := hv.2 j (Fin.castLE hn a) (Fin.castLE hn b) (by simpa using hab)
    exact ⟨w, fun ψ hψ => h1 ψ (hPQ hψ), h2, h3⟩
  -- an infinite sequence, by compactness
  obtain ⟨x, hx⟩ : ∃ x : ℕ → (Fin l ⊕ δ) → 𝕄, ∀ (p₀ : Finset (L.Formula (Fin l))) (n : ℕ),
      ↑p₀ ⊆ p → ∀ f : Fin 9 → ℕ, StrictMono f →
        (richFormula χ p₀ n).Realize fun z => x (f z.1) z.2 := by
    obtain ⟨x, hx⟩ := h𝕄.exists_realize_of_small hκ.le (ι := Empty) (J := ℕ × (Fin l ⊕ δ))
      (lift_mk_lt_of_finite hκ.le) (lift_mk_lt_of_countable hκ) Empty.elim
      {φ | ∃ (p₀ : Finset (L.Formula (Fin l))) (n : ℕ) (f : Fin 9 → ℕ), ↑p₀ ⊆ p ∧
        StrictMono f ∧ φ = (richFormula χ p₀ n).relabel fun z => Sum.inr (f z.1, z.2)} (by
        intro s hs
        have hs' : ∀ φ ∈ s, ∃ (p₀ : Finset (L.Formula (Fin l))) (n : ℕ) (f : Fin 9 → ℕ),
            ↑p₀ ⊆ p ∧ StrictMono f ∧
            φ = (richFormula χ p₀ n).relabel fun z => Sum.inr (f z.1, z.2) := fun φ hφ => hs hφ
        choose! P n f hP hf hφ using hs'
        obtain ⟨x, hx⟩ := H (s.biUnion P) (s.sup n)
          (s.sup (fun φ => (Finset.univ : Finset (Fin 9)).sup (f φ)) + 1) (by
            intro ψ hψ
            obtain ⟨φ, hφs, hψφ⟩ := Finset.mem_biUnion.1 hψ
            exact hP φ hφs hψφ)
        refine ⟨fun z => x z.1 z.2, fun φ hφs => ?_⟩
        rw [hφ φ hφs, Formula.realize_relabel]
        refine hmono (Finset.subset_biUnion_of_mem P hφs) (Finset.le_sup (f := n) hφs)
          (hx (f φ) (hf φ hφs) fun i => ?_)
        exact Nat.lt_succ_of_le ((Finset.le_sup (f := f φ) (Finset.mem_univ i)).trans
          (Finset.le_sup (f := fun φ => (Finset.univ : Finset (Fin 9)).sup (f φ)) hφs)))
    refine ⟨fun n y => x (n, y), fun p₀ n hp₀ f hf => ?_⟩
    have := hx _ ⟨p₀, n, f, hp₀, hf, rfl⟩
    rw [Formula.realize_relabel] at this
    exact this
  -- five mutually indiscernible sequences
  have : Countable (Fin 5 ×ₗ ℕ) := inferInstanceAs (Countable (Fin 5 × ℕ))
  obtain ⟨c', hc', -, hEM⟩ := h𝕄.exists_isIndiscernibleSeq' hκ.le (N := 𝕄) rfl x
    (I := Fin 5 ×ₗ ℕ)
    (lift_mk_prod_lt hκ.le (lift_mk_lt_of_countable hκ) (lift_mk_lt_of_finite hκ.le))
  let f₉ : Fin 9 → Fin 5 ×ₗ ℕ := ![toLex (0, 0), toLex (0, 1), toLex (1, 0), toLex (1, 1),
    toLex (2, 0), toLex (2, 1), toLex (3, 0), toLex (3, 1), toLex (4, 0)]
  have hf₉ : StrictMono f₉ := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> simp [f₉, Prod.Lex.toLex_lt_toLex]
  let X : Fin 9 × (Fin l ⊕ δ) → 𝕄 := fun z => c' (f₉ z.1) z.2
  have hR : ∀ (p₀ : Finset (L.Formula (Fin l))) (n : ℕ), ↑p₀ ⊆ p →
      (richFormula χ p₀ n).Realize X := fun p₀ n hp₀ => hEM 9 _ (hx p₀ n hp₀) f₉ hf₉
  let rows : Fin 5 → ℕ → (Fin l ⊕ δ) → 𝕄 := fun i j y => c' (toLex (i, j)) y
  have hrows : L.MutuallyIndiscernible ∅ rows :=
    IsIndiscernibleSeq.mutuallyIndiscernible (d := fun s x => c' s x.2)
      (hc'.comp_right Prod.snd)
  have hX0 : ∀ j : Fin 4, (fun z => X (⟨2 * j, by omega⟩, z)) = rows j.castSucc 0 := by
    intro j
    fin_cases j <;> rfl
  have hX1 : ∀ j : Fin 4, (fun z => X (⟨2 * j + 1, by omega⟩, z)) = rows j.castSucc 1 := by
    intro j
    fin_cases j <;> rfl
  let c₀ : δ → 𝕄 := fun d => X (8, .inr d)
  -- an infinite sequence of common neighbours, by compactness
  obtain ⟨v, hv⟩ := h𝕄.exists_realize_of_small hκ.le (ι := Fin 9 × (Fin l ⊕ δ)) (J := ℕ × Fin l)
    (lift_mk_lt_of_finite hκ.le) (lift_mk_lt_of_countable hκ) X
    {φ | ∃ (p₀ : Finset (L.Formula (Fin l))) (n : ℕ), ↑p₀ ⊆ p ∧
      φ = richMatrix χ p₀ n fun t : Fin n => (t : ℕ)} (by
      intro s hs
      have hs' : ∀ φ ∈ s, ∃ (p₀ : Finset (L.Formula (Fin l))) (n : ℕ), ↑p₀ ⊆ p ∧
          φ = richMatrix χ p₀ n fun t : Fin n => (t : ℕ) := fun φ hφ => hs hφ
      choose! P n hP hφ using hs'
      obtain ⟨v', hv'⟩ := Formula.realize_iExs.1 (hR (s.biUnion P) (s.sup n) (by
        intro ψ hψ
        obtain ⟨φ, hφs, hψφ⟩ := Finset.mem_biUnion.1 hψ
        exact hP φ hφs hψφ))
      obtain ⟨vv, hvv⟩ : ∃ vv : ℕ × Fin l → 𝕄, ∀ (t : Fin (s.sup n)) (k : Fin l),
          vv ((t : ℕ), k) = v' (t, k) :=
        ⟨fun z => if hz : z.1 < s.sup n then v' (⟨z.1, hz⟩, z.2) else Classical.arbitrary 𝕄,
          fun t k => by simp only [Fin.is_lt, dite_true, Fin.eta]⟩
      refine ⟨vv, fun φ hφs => ?_⟩
      rw [hφ φ hφs]
      have hle : n φ ≤ s.sup n := Finset.le_sup (f := n) hφs
      refine realize_richMatrix_mono (Finset.subset_biUnion_of_mem P hφs) hle
        (e' := fun t : Fin (s.sup n) => (t : ℕ)) (fun t => rfl) ?_
      rw [realize_richMatrix] at hv' ⊢
      refine ⟨fun t ψ hψ => ?_, fun j a b hab => ?_⟩
      · simp only [hvv]
        exact hv'.1 t ψ hψ
      · obtain ⟨w, h1, h2, h3⟩ := hv'.2 j a b hab
        refine ⟨w, h1, h2, ?_⟩
        simp only [hvv]
        exact h3)
  have hvp : ∀ t : ℕ, ∀ ψ ∈ p, ψ.Realize fun k => v (t, k) := fun t ψ hψ =>
    (realize_richMatrix.1 (hv _ ⟨{ψ}, t + 1, by simpa using hψ, rfl⟩)).1
      ⟨t, Nat.lt_succ_self t⟩ ψ (Finset.mem_singleton_self ψ)
  have hvE : ∀ (j : Fin 4) (a b : ℕ), a < b → ∃ w : Fin l → 𝕄, (∀ ψ ∈ p₁, ψ.Realize w) ∧
      (χ.Realize (Sum.elim w (rows j.castSucc 0)) ↔
        ¬ χ.Realize (Sum.elim w (rows j.castSucc 1))) ∧
      (χ.Realize (Sum.elim w (Sum.elim (fun k => v (a, k)) c₀)) ↔
        ¬ χ.Realize (Sum.elim w (Sum.elim (fun k => v (b, k)) c₀))) := by
    intro j a b hab
    have := (realize_richMatrix.1 (hv _ ⟨p₁, b + 1, hp₁, rfl⟩)).2 j ⟨a, by omega⟩
      ⟨b, Nat.lt_succ_self b⟩ hab
    simp only [hX0 j, hX1 j] at this
    exact this
  -- four of the sequences are mutually indiscernible over the parameter of the fifth one
  let rows' : Fin 4 → ℕ → (Fin l ⊕ δ) → 𝕄 := fun j => rows j.castSucc
  have hrows' : L.MutuallyIndiscernible (Set.range c₀) rows' := by
    intro i
    refine (hrows i.castSucc).mono ?_
    rintro m (⟨d, rfl⟩ | ⟨i', hi', j, y, rfl⟩)
    · exact Or.inr ⟨Fin.last 4, (Fin.castSucc_lt_last i).ne', 0, .inr d, rfl⟩
    · exact Or.inr ⟨i'.castSucc, fun h' => hi' (Fin.castSucc_injective _ h'), j, y, rfl⟩
  -- the formula about two tuples, with two of the new tuples as parameters
  obtain ⟨NE₂, hNE₂⟩ : ∃ NE₂ : L.Formula ((Fin 2 × (Fin l ⊕ δ)) ⊕ ((Fin l ⊕ Fin l) ⊕ δ)),
      ∀ (P : Fin 2 × (Fin l ⊕ δ) → 𝕄) (va vb : Fin l → 𝕄) (c : δ → 𝕄),
        NE₂.Realize (Sum.elim P (Sum.elim (Sum.elim va vb) c)) ↔
          ∃ w : Fin l → 𝕄, (∀ ψ ∈ p₁, ψ.Realize w) ∧
            (χ.Realize (Sum.elim w fun z => P (0, z)) ↔
              ¬ χ.Realize (Sum.elim w fun z => P (1, z))) ∧
            (χ.Realize (Sum.elim w (Sum.elim va c)) ↔
              ¬ χ.Realize (Sum.elim w (Sum.elim vb c))) := by
    let σ : Fin 4 × ((Fin l ⊕ δ) ⊕ (Fin l ⊕ δ)) →
        (Fin 2 × (Fin l ⊕ δ)) ⊕ ((Fin l ⊕ Fin l) ⊕ δ) := fun x => match x with
      | (k, .inl z) => .inl ((if k = 0 then 0 else 1), z)
      | (k, .inr (.inl i)) => .inr (.inl (if k = 2 then .inl i else .inr i))
      | (_, .inr (.inr d)) => .inr (.inr d)
    refine ⟨(neFormula χ χ p₁).relabel σ, fun P va vb c => ?_⟩
    have e0 : (fun y => (Sum.elim P (Sum.elim (Sum.elim va vb) c) ∘ σ) (0, Sum.inl y)) =
        fun z => P (0, z) := rfl
    have e1 : (fun y => (Sum.elim P (Sum.elim (Sum.elim va vb) c) ∘ σ) (1, Sum.inl y)) =
        fun z => P (1, z) := rfl
    have e2 : (fun y => (Sum.elim P (Sum.elim (Sum.elim va vb) c) ∘ σ) (2, Sum.inr y)) =
        Sum.elim va c := by
      funext y
      rcases y with y | y <;> rfl
    have e3 : (fun y => (Sum.elim P (Sum.elim (Sum.elim va vb) c) ∘ σ) (3, Sum.inr y)) =
        Sum.elim vb c := by
      funext y
      rcases y with y | y <;> rfl
    rw [Formula.realize_relabel, realize_neFormula, e0, e1, e2, e3]
  -- for any two of the new tuples one of the four sequences is indiscernible over them
  have key : ∀ a b : ℕ, a < b → ∃ j : Fin 4, ∀ i i' : ℕ, i < i' → ∃ w : Fin l → 𝕄,
      (∀ ψ ∈ p₁, ψ.Realize w) ∧
      (χ.Realize (Sum.elim w (rows' j i)) ↔ ¬ χ.Realize (Sum.elim w (rows' j i'))) ∧
      (χ.Realize (Sum.elim w (Sum.elim (fun k => v (a, k)) c₀)) ↔
        ¬ χ.Realize (Sum.elim w (Sum.elim (fun k => v (b, k)) c₀))) := by
    intro a b hab
    obtain ⟨j, hj⟩ := exists_isIndiscernibleSeq_of_four hκ h𝕄 h (hvp a) (hvp b) hrows'
    refine ⟨j, fun i i' hii' => ?_⟩
    have hst := hj.sameTypeOver (e := ![0, 1]) (e' := ![i, i']) (γ := Fin l ⊕ δ) (by
      intro q q'
      fin_cases q <;> fin_cases q' <;> simp <;> omega)
    have := hst.realize_iff NE₂
      (Sum.elim (Sum.elim (fun k => v (a, k)) fun k => v (b, k)) c₀) (by
        rintro ((k | k) | d)
        · exact Or.inl (Or.inr ⟨k, rfl⟩)
        · exact Or.inr ⟨k, rfl⟩
        · exact Or.inl (Or.inl ⟨d, rfl⟩))
    rw [hNE₂, hNE₂] at this
    exact this.1 (hvE j a b hab)
  -- Ramsey's theorem for the new tuples
  let par : (Fin 4 × Fin N × (Fin l ⊕ δ)) ⊕ δ → 𝕄 :=
    Sum.elim (fun z => rows' z.1 z.2.1 z.2.2) c₀
  let d : ℕ → (Fin l ⊕ ((Fin 4 × Fin N × (Fin l ⊕ δ)) ⊕ δ)) → 𝕄 := fun t =>
    Sum.elim (fun k => v (t, k)) par
  let τ : Fin 4 → Fin N → Fin N → Fin 4 × ((Fin l ⊕ δ) ⊕ (Fin l ⊕ δ)) →
      Fin 2 × (Fin l ⊕ ((Fin 4 × Fin N × (Fin l ⊕ δ)) ⊕ δ)) := fun j i i' x => match x with
    | (k, .inl z) => (0, .inr (.inl (j, (if k = 0 then i else i'), z)))
    | (k, .inr (.inl q)) => ((if k = 2 then 0 else 1), .inl q)
    | (_, .inr (.inr e)) => (0, .inr (.inr e))
  let Γ : Fin 4 → L.Formula (Fin 2 × (Fin l ⊕ ((Fin 4 × Fin N × (Fin l ⊕ δ)) ⊕ δ))) := fun j =>
    Formula.iInf fun y : {q : Fin N × Fin N // q.1 < q.2} =>
      (neFormula χ χ p₁).relabel (τ j y.1.1 y.1.2)
  have hΓ : ∀ (j : Fin 4) (g : Fin 2 → ℕ), (Γ j).Realize (fun x => d (g x.1) x.2) ↔
      ∀ i i' : Fin N, i < i' → ∃ w : Fin l → 𝕄, (∀ ψ ∈ p₁, ψ.Realize w) ∧
        (χ.Realize (Sum.elim w (rows' j i)) ↔ ¬ χ.Realize (Sum.elim w (rows' j i'))) ∧
        (χ.Realize (Sum.elim w (Sum.elim (fun k => v (g 0, k)) c₀)) ↔
          ¬ χ.Realize (Sum.elim w (Sum.elim (fun k => v (g 1, k)) c₀))) := by
    intro j g
    have e0 : ∀ i i' : Fin N, (fun y => ((fun x : Fin 2 × (Fin l ⊕ ((Fin 4 × Fin N ×
        (Fin l ⊕ δ)) ⊕ δ)) => d (g x.1) x.2) ∘ τ j i i') (0, Sum.inl y)) = rows' j i :=
      fun i i' => rfl
    have e1 : ∀ i i' : Fin N, (fun y => ((fun x : Fin 2 × (Fin l ⊕ ((Fin 4 × Fin N ×
        (Fin l ⊕ δ)) ⊕ δ)) => d (g x.1) x.2) ∘ τ j i i') (1, Sum.inl y)) = rows' j i' :=
      fun i i' => rfl
    have e2 : ∀ i i' : Fin N, (fun y => ((fun x : Fin 2 × (Fin l ⊕ ((Fin 4 × Fin N ×
        (Fin l ⊕ δ)) ⊕ δ)) => d (g x.1) x.2) ∘ τ j i i') (2, Sum.inr y)) =
        Sum.elim (fun k => v (g 0, k)) c₀ := by
      intro i i'
      funext y
      rcases y with y | y <;> rfl
    have e3 : ∀ i i' : Fin N, (fun y => ((fun x : Fin 2 × (Fin l ⊕ ((Fin 4 × Fin N ×
        (Fin l ⊕ δ)) ⊕ δ)) => d (g x.1) x.2) ∘ τ j i i') (3, Sum.inr y)) =
        Sum.elim (fun k => v (g 1, k)) c₀ := by
      intro i i'
      funext y
      rcases y with y | y <;> rfl
    simp only [Γ, Formula.realize_iInf, Formula.realize_relabel, realize_neFormula,
      Subtype.forall, Prod.forall, e0, e1, e2, e3]
  obtain ⟨g, hg, hhom⟩ := exists_strictMono_realize_iff d (Finset.univ.image fun j : Fin 4 =>
    (⟨2, Γ j⟩ : Σ n : ℕ, L.Formula (Fin n × (Fin l ⊕ ((Fin 4 × Fin N × (Fin l ⊕ δ)) ⊕ δ)))))
  obtain ⟨j, hj⟩ := key (g 0) (g 1) (hg Nat.zero_lt_one)
  have h01 : (Γ j).Realize (fun x => d (g ((![0, 1] : Fin 2 → ℕ) x.1)) x.2) :=
    (hΓ j fun q => g ((![0, 1] : Fin 2 → ℕ) q)).2 fun i i' hii' => hj i i' hii'
  obtain ⟨i, i', k, k', hi, hi', hk, hk', himp⟩ := hgrid (fun i => rows' j i)
    fun k => Sum.elim (fun q => v (g k, q)) c₀
  have hm01 : StrictMono (![0, 1] : Fin 2 → ℕ) := by
    rw [Fin.strictMono_iff_lt_succ]
    intro q
    fin_cases q
    simp
  have hmkk : StrictMono (![k, k'] : Fin 2 → ℕ) := by
    rw [Fin.strictMono_iff_lt_succ]
    intro q
    fin_cases q
    simpa using hk
  have hkk : (Γ j).Realize (fun x => d (g ((![k, k'] : Fin 2 → ℕ) x.1)) x.2) :=
    (hhom ⟨2, Γ j⟩ (Finset.mem_image_of_mem _ (Finset.mem_univ j)) ![0, 1] ![k, k']
      hm01 hmkk).1 h01
  obtain ⟨w, hw1, hw2, hw3⟩ := (hΓ j fun q => g ((![k, k'] : Fin 2 → ℕ) q)).1 hkk
    ⟨i, hi.trans hi'⟩ ⟨i', hi'⟩ hi
  exact iff_not_self ((himp w hw1 hw2).symm.trans hw3)

omit [𝕄 ⊨ T] in
/-- **From many pairs to a rich configuration.** Let `S` and `T` be finite sets of realizations
of `p₀`. If the family `members` for the relation `χ(w; v, c)` contains many pairs, then there is
a sequence of tuples such that `richFormula χ p₀ n` is true for all increasing tuples of nine of
its first `N₁` members. -/
theorem exists_rich_of_cnt {δ : Type} (χ : L.Formula (Fin l ⊕ (Fin l ⊕ δ)))
    (p₀ : Finset (L.Formula (Fin l))) (c : δ → 𝕄)
    [LinearOrder {v : Fin l → 𝕄 // ∀ ψ ∈ p₀, ψ.Realize v}]
    (S T : Finset {v : Fin l → 𝕄 // ∀ ψ ∈ p₀, ψ.Realize v}) (n N₁ : ℕ)
    (hcnt : 16 * (n + N₁ + 1) ^ 4 * S.card ^ 7 ≤
      (cnt (fun v w : {v : Fin l → 𝕄 // ∀ ψ ∈ p₀, ψ.Realize v} =>
        χ.Realize (Sum.elim w.1 (Sum.elim v.1 c))) 2 S T) ^ 4)
    (hpos : 0 < cnt (fun v w : {v : Fin l → 𝕄 // ∀ ψ ∈ p₀, ψ.Realize v} =>
        χ.Realize (Sum.elim w.1 (Sum.elim v.1 c))) 2 S T) :
    ∃ x : ℕ → (Fin l ⊕ δ) → 𝕄, ∀ f : Fin 9 → ℕ, StrictMono f → (∀ i, f i < N₁) →
      (richFormula χ p₀ n).Realize fun z => x (f z.1) z.2 := by
  let R : {v : Fin l → 𝕄 // ∀ ψ ∈ p₀, ψ.Realize v} → {v : Fin l → 𝕄 // ∀ ψ ∈ p₀, ψ.Realize v} →
      Prop := fun v w => χ.Realize (Sum.elim w.1 (Sum.elim v.1 c))
  have hpos' : 0 < cnt R 2 S T := hpos
  have hcnt' : 16 * (n + N₁ + 1) ^ 4 * S.card ^ 7 ≤ (cnt R 2 S T) ^ 4 := hcnt
  have hS : S.Nonempty := by
    by_contra hS
    rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    have : cnt R 2 ∅ T = 0 := cnt_succ_empty 1 T
    omega
  let adj : {v : Fin l → 𝕄 // ∀ ψ ∈ p₀, ψ.Realize v} →
      {v : Fin l → 𝕄 // ∀ ψ ∈ p₀, ψ.Realize v} → Prop :=
    fun a b => a ≠ b ∧ {a, b} ∈ members R S T
  have hsymm : ∀ a b, adj a b → adj b a := fun a b hab =>
    ⟨hab.1.symm, by rw [Finset.pair_comm]; exact hab.2⟩
  have hdec : DecidableRel adj := Classical.decRel adj
  -- the number of pairs is at most the sum of the degrees
  have hdeg : cnt R 2 S T ≤ ∑ v ∈ S, (S.filter fun a => adj a v).card := by
    rw [← Finset.card_sigma, cnt]
    refine Finset.card_le_card_of_injOn (fun B => if hB : B.Nonempty then
      (⟨B.max' hB, B.min' hB⟩ : Σ _ : {v : Fin l → 𝕄 // ∀ ψ ∈ p₀, ψ.Realize v},
        {v : Fin l → 𝕄 // ∀ ψ ∈ p₀, ψ.Realize v}) else ⟨hS.choose, hS.choose⟩) ?_ ?_
    · intro B hB
      obtain ⟨hB1, hB2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hB)
      have hne : B.Nonempty := Finset.card_pos.1 (by omega)
      have hsub := subset_of_mem_members hB1
      have hlt : B.min' hne < B.max' hne :=
        Finset.min'_lt_max'_of_card B (by omega)
      have hpair : ({B.min' hne, B.max' hne} : Finset _) = B := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro y hy
          rcases Finset.mem_insert.1 hy with rfl | hy
          · exact Finset.min'_mem B hne
          · rw [Finset.mem_singleton.1 hy]
            exact Finset.max'_mem B hne
        · rw [hB2, Finset.card_pair hlt.ne]
      simp only [hne, dite_true, Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe,
        Finset.mem_filter]
      exact ⟨hsub (Finset.max'_mem B hne), hsub (Finset.min'_mem B hne), hlt.ne,
        by rw [hpair]; exact hB1⟩
    · intro B hB B' hB' hBB'
      obtain ⟨-, hB2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hB)
      obtain ⟨-, hB2'⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hB')
      have hne : B.Nonempty := Finset.card_pos.1 (by omega)
      have hne' : B'.Nonempty := Finset.card_pos.1 (by omega)
      simp only [hne, hne', dite_true, Sigma.mk.injEq, heq_eq_eq] at hBB'
      have key : ∀ (B : Finset {v : Fin l → 𝕄 // ∀ ψ ∈ p₀, ψ.Realize v}) (hne : B.Nonempty),
          B.card = 2 → B = {B.min' hne, B.max' hne} := by
        intro B hne hcard
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro y hy
          rcases Finset.mem_insert.1 hy with rfl | hy
          · exact Finset.min'_mem B hne
          · rw [Finset.mem_singleton.1 hy]
            exact Finset.max'_mem B hne
        · rw [hcard, Finset.card_pair (Finset.min'_lt_max'_of_card B (by omega)).ne]
      rw [key B hne hB2, key B' hne' hB2', hBB'.1, hBB'.2]
  have hD : 16 * (n + N₁ + 1) ^ 4 * S.card ^ 7 ≤
      (∑ v ∈ S, (S.filter fun a => adj a v).card) ^ 4 :=
    hcnt'.trans (Nat.pow_le_pow_left hdeg 4)
  obtain ⟨U, hUS, hUcard, hU⟩ := exists_rich_subset S hS adj hsymm (n + N₁ + 1) hD
  have hUN : N₁ ≤ U.card := by
    have : n + N₁ + 1 ≤ (n + N₁ + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
    omega
  -- the elements of `U` in increasing order
  obtain ⟨x, hx⟩ : ∃ x : ℕ → (Fin l ⊕ δ) → 𝕄, ∀ (i : ℕ) (hi : i < U.card),
      x i = Sum.elim (U.orderEmbOfFin rfl ⟨i, hi⟩).1 c :=
    ⟨fun i => if hi : i < U.card then Sum.elim (U.orderEmbOfFin rfl ⟨i, hi⟩).1 c
      else fun _ => Classical.arbitrary 𝕄, fun i hi => by simp only [hi, dite_true]⟩
  refine ⟨x, fun f hf hfN => ?_⟩
  have hfU : ∀ i, f i < U.card := fun i => (hfN i).trans_le hUN
  let e : Fin 9 → {v : Fin l → 𝕄 // ∀ ψ ∈ p₀, ψ.Realize v} := fun i =>
    U.orderEmbOfFin rfl ⟨f i, hfU i⟩
  have he : StrictMono e := fun i j hij =>
    (U.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.2 (hf hij))
  have heU : ∀ i, e i ∈ U := fun i => Finset.orderEmbOfFin_mem U rfl _
  have hxe : ∀ i : Fin 9, x (f i) = Sum.elim (e i).1 c := fun i => hx (f i) (hfU i)
  -- the second members of the four pairs and their common neighbours
  let odd : Fin 4 → Fin 9 := fun j => ⟨2 * j + 1, by omega⟩
  let evn : Fin 4 → Fin 9 := fun j => ⟨2 * j, by omega⟩
  have hodd : Function.Injective odd := fun j j' hjj' => by
    have := Fin.mk.inj hjj'
    exact Fin.ext (by omega)
  let Q : Finset {v : Fin l → 𝕄 // ∀ ψ ∈ p₀, ψ.Realize v} := Finset.univ.image fun j => e (odd j)
  have hQ4 : Q.card = 4 := by
    have : (Finset.univ.image fun j => e (odd j)).card = 4 := by
      rw [Finset.card_image_of_injective _ fun j j' h' => hodd (he.injective h')]
      simp
    exact this
  have hQU : Q ⊆ U := fun y hy => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    exact heU _
  have hCN := hU Q hQU hQ4
  obtain ⟨CN', hCN', hCN'card⟩ := Finset.exists_subset_card_eq
    (show n ≤ (S.filter fun v => ∀ a ∈ Q, adj a v).card by omega)
  have hvs : ∀ t : Fin n, CN'.orderEmbOfFin hCN'card t ∈ S ∧
      ∀ j : Fin 4, adj (e (odd j)) (CN'.orderEmbOfFin hCN'card t) := fun t => by
    have := Finset.mem_filter.1 (hCN' (Finset.orderEmbOfFin_mem CN' hCN'card t))
    exact ⟨this.1, fun j => this.2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩
  refine Formula.realize_iExs.2 ⟨fun z => (CN'.orderEmbOfFin hCN'card z.1).1 z.2,
    realize_richMatrix.2 ⟨fun t ψ hψ => (CN'.orderEmbOfFin hCN'card t).2 ψ hψ,
      fun j a b hab => ?_⟩⟩
  obtain ⟨w, hw1, hw2⟩ := exists_distinguish (R := fun (a : {v : Fin l → 𝕄 //
      ∀ ψ ∈ p₀, ψ.Realize v}) (w : T) => R a w.1) ((hvs b).2 j).2 ((hvs b).2 j).1
    (hUS (heU (evn j))) (hvs a).1
    (he (show evn j < odd j from Fin.mk_lt_mk.2 (by omega)))
    ((CN'.orderEmbOfFin hCN'card).strictMono hab)
  refine ⟨w.1.1, w.1.2, ?_, ?_⟩
  · have h1 : (fun z => x (f (⟨2 * j, by omega⟩ : Fin 9)) z) = Sum.elim (e (evn j)).1 c :=
      hxe (evn j)
    have h2 : (fun z => x (f (⟨2 * j + 1, by omega⟩ : Fin 9)) z) = Sum.elim (e (odd j)).1 c :=
      hxe (odd j)
    rw [h1, h2]
    have : ¬ (χ.Realize (Sum.elim w.1.1 (Sum.elim (e (odd j)).1 c)) ↔
        χ.Realize (Sum.elim w.1.1 (Sum.elim (e (evn j)).1 c))) := hw1
    exact (not_iff.1 this).symm
  · have h8 : (fun d => x (f 8) (Sum.inr d)) = c := by
      funext d
      rw [hxe 8]
      rfl
    rw [h8]
    have : ¬ (χ.Realize (Sum.elim w.1.1 (Sum.elim (CN'.orderEmbOfFin hCN'card b).1 c)) ↔
        χ.Realize (Sum.elim w.1.1 (Sum.elim (CN'.orderEmbOfFin hCN'card a).1 c))) := hw2
    exact (not_iff.1 this).symm

/-- **Few pairs.** There are a finite part `p₀` of `p` and a constant `C₀` such that for all
finite sets `S` and `T` of realizations of `p₀` and every tuple `c` the family `members` for the
relation `χ(w; v, c)` contains at most `C₀ * |S| ^ (7 / 4)` pairs. -/
theorem exists_cnt_two_le (hκ : ℵ₀ < κ) (h𝕄 : L.IsSaturated κ 𝕄) (h : T.DpRankLE p 1)
    {δ : Type} [Finite δ] (χ : L.Formula (Fin l ⊕ (Fin l ⊕ δ))) :
    ∃ (p₀ : Finset (L.Formula (Fin l))) (C₀ : ℝ), ↑p₀ ⊆ p ∧ 0 ≤ C₀ ∧ ∀ (c : δ → 𝕄)
      [LinearOrder {v : Fin l → 𝕄 // ∀ ψ ∈ p₀, ψ.Realize v}]
      (S T : Finset {v : Fin l → 𝕄 // ∀ ψ ∈ p₀, ψ.Realize v}),
      (cnt (fun v w : {v : Fin l → 𝕄 // ∀ ψ ∈ p₀, ψ.Realize v} =>
        χ.Realize (Sum.elim w.1 (Sum.elim v.1 c))) 2 S T : ℝ) ≤
          C₀ * (S.card : ℝ) ^ ((2 : ℝ) - 1 / 4) := by
  by_contra hcon
  refine not_forall_exists_rich hκ h𝕄 h χ fun p₀ n N₁ hp₀ => ?_
  have hex : ∃ (c : δ → 𝕄) (_ : LinearOrder {v : Fin l → 𝕄 // ∀ ψ ∈ p₀, ψ.Realize v})
      (S T : Finset {v : Fin l → 𝕄 // ∀ ψ ∈ p₀, ψ.Realize v}),
      2 * ((n + N₁ + 1 : ℕ) : ℝ) * (S.card : ℝ) ^ ((2 : ℝ) - 1 / 4) <
        (cnt (fun v w : {v : Fin l → 𝕄 // ∀ ψ ∈ p₀, ψ.Realize v} =>
          χ.Realize (Sum.elim w.1 (Sum.elim v.1 c))) 2 S T : ℝ) := by
    by_contra hno
    refine hcon ⟨p₀, 2 * ((n + N₁ + 1 : ℕ) : ℝ), hp₀, by positivity, fun c inst S T => ?_⟩
    by_contra hlt
    exact hno ⟨c, inst, S, T, lt_of_not_ge hlt⟩
  obtain ⟨c, inst, S, T, hlt⟩ := hex
  have h1 : (0 : ℝ) ≤ 2 * ((n + N₁ + 1 : ℕ) : ℝ) * (S.card : ℝ) ^ ((2 : ℝ) - 1 / 4) := by
    positivity
  refine exists_rich_of_cnt χ p₀ c S T n N₁ ?_ ?_
  · have h2 := pow_le_pow_left₀ h1 hlt.le 4
    have e : ((S.card : ℝ) ^ ((2 : ℝ) - 1 / 4)) ^ 4 = (S.card : ℝ) ^ 7 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_natCast]
      norm_num
    have h3 : (2 * ((n + N₁ + 1 : ℕ) : ℝ) * (S.card : ℝ) ^ ((2 : ℝ) - 1 / 4)) ^ 4 =
        ((16 * (n + N₁ + 1) ^ 4 * S.card ^ 7 : ℕ) : ℝ) := by
      rw [mul_pow, mul_pow, e]
      push_cast
      ring
    rw [h3] at h2
    exact_mod_cast h2
  · have : (0 : ℝ) < (cnt (fun v w : {v : Fin l → 𝕄 // ∀ ψ ∈ p₀, ψ.Realize v} =>
        χ.Realize (Sum.elim w.1 (Sum.elim v.1 c))) 2 S T : ℝ) := lt_of_le_of_lt h1 hlt
    exact_mod_cast this

/-- **A weak bound with an exponent that does not depend on the formula.** Let `χ(w; v, z)` be a
formula without the independence property, where `v` has the length of `w`. There are a finite
part `p₀` of `p` and a constant `C` such that for every tuple `c` and all finite sets `V ≠ ∅` and
`T` of realizations of `p₀`: if the tuples in `T` define different subsets `{v ∈ V | χ(w; v, c)}`
of `V`, then `|T| ≤ C * |V| ^ 4`. -/
theorem exists_card_le_pow_four (hκ : ℵ₀ < κ) (h𝕄 : L.IsSaturated κ 𝕄) (h : T.DpRankLE p 1)
    {δ : Type} [Finite δ] (χ : L.Formula (Fin l ⊕ (Fin l ⊕ δ)))
    (hχ : ∃ n, ¬ χ.HasIndependencePropertyAt 𝕄 n) :
    ∃ (p₀ : Finset (L.Formula (Fin l))) (C : ℝ), ↑p₀ ⊆ p ∧
      ∀ (c : δ → 𝕄) (V T : Finset (Fin l → 𝕄)), V.Nonempty →
      (∀ v ∈ V, ∀ ψ ∈ p₀, ψ.Realize v) → (∀ w ∈ T, ∀ ψ ∈ p₀, ψ.Realize w) →
      (∀ w ∈ T, ∀ w' ∈ T, (∀ v ∈ V, χ.Realize (Sum.elim w (Sum.elim v c)) ↔
        χ.Realize (Sum.elim w' (Sum.elim v c))) → w = w') →
      (T.card : ℝ) ≤ C * (V.card : ℝ) ^ 4 := by
  classical
  obtain ⟨p₀, C₀, hp₀, hC₀, hpairs⟩ := exists_cnt_two_le hκ h𝕄 h χ
  obtain ⟨n, hn⟩ := hχ
  obtain ⟨C', hC'⟩ := exists_card_le_rpow_uniform.{max u v, max u v} (ξ := 1 / 4) (C := C₀)
    (by norm_num) (by norm_num) hC₀ n
  refine ⟨p₀, C', hp₀, fun c V T hV hVp hTp hdist => ?_⟩
  let inst : LinearOrder {v : Fin l → 𝕄 // ∀ ψ ∈ p₀, ψ.Realize v} :=
    linearOrderOfSTO WellOrderingRel
  let R : {v : Fin l → 𝕄 // ∀ ψ ∈ p₀, ψ.Realize v} → {v : Fin l → 𝕄 // ∀ ψ ∈ p₀, ψ.Realize v} →
      Prop := fun v w => χ.Realize (Sum.elim w.1 (Sum.elim v.1 c))
  have hVcard : (V.subtype fun v => ∀ ψ ∈ p₀, ψ.Realize v).card = V.card := by
    rw [Finset.card_subtype, Finset.filter_true_of_mem hVp]
  have hTcard : (T.subtype fun v => ∀ ψ ∈ p₀, ψ.Realize v).card = T.card := by
    rw [Finset.card_subtype, Finset.filter_true_of_mem hTp]
  have hd : ∀ B : Finset {v : Fin l → 𝕄 // ∀ ψ ∈ p₀, ψ.Realize v},
      (∀ D ⊆ B, ∃ w, ∀ a ∈ B, R a w ↔ a ∈ D) → B.card ≤ n := by
    intro B hB
    by_contra hlt
    push Not at hlt
    obtain ⟨B', hB', hB'card⟩ := Finset.exists_subset_card_eq hlt.le
    refine hn ⟨fun i => Sum.elim (B'.orderEmbOfFin hB'card i).1 c, fun I => ?_⟩
    obtain ⟨w, hw⟩ := hB ((Finset.univ.filter (· ∈ I)).image (B'.orderEmbOfFin hB'card)) (by
      intro y hy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
      exact hB' (Finset.orderEmbOfFin_mem B' hB'card i))
    refine ⟨w.1, fun i => ?_⟩
    refine (hw _ (hB' (Finset.orderEmbOfFin_mem B' hB'card i))).trans ⟨fun hmem => ?_, fun hi =>
      Finset.mem_image_of_mem _ (by simpa using hi)⟩
    obtain ⟨i', hi', hii'⟩ := Finset.mem_image.1 hmem
    rw [(B'.orderEmbOfFin hB'card).injective hii'] at hi'
    simpa using hi'
  have hdistinct : DistinctOn R (V.subtype fun v => ∀ ψ ∈ p₀, ψ.Realize v)
      (T.subtype fun v => ∀ ψ ∈ p₀, ψ.Realize v) := by
    intro w hw w' hw' hall
    exact Subtype.ext (hdist w.1 (Finset.mem_subtype.1 hw) w'.1 (Finset.mem_subtype.1 hw')
      fun v hv => hall ⟨v, hVp v hv⟩ (Finset.mem_subtype.2 hv))
  have := hC' _ _ R hd (fun S T _ => hpairs c S T) _ _ (by
    obtain ⟨v, hv⟩ := hV
    exact ⟨⟨v, hVp v hv⟩, Finset.mem_subtype.2 hv⟩) hdistinct
  rw [hVcard, hTcard] at this
  have e : (V.card : ℝ) ^ ((1 : ℝ) / (1 / 4)) = (V.card : ℝ) ^ 4 := by
    rw [show (1 : ℝ) / (1 / 4) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rwa [e] at this

end P0158
