module

public import Formalized.P0009.Defs
import Formalized.P0009.Blocks
import Formalized.P0009.Triangles

/-!
# SOP₂ implies SOP₃

This is Theorem 1.1 of A. Chernikov, *SOP₂ = SOP₃*, arXiv:2608.13291.

* `FirstOrder.Language.Theory.HasSOPTwo.hasStrongOrderProperty_three`: the theorem.

Let `φ(x; y)` have the property SOP₂, with the tuples `bₛ`, and choose tuples `cₛ` that satisfy
`φ(x; bₜ)` for all initial segments `t` of `s`. Two tuples `y` and `y'` are called *incompatible* if
the formulas `φ(x; y)` and `φ(x; y')` do not have a common solution. Consider a chain
`h 0, h 1, …, h (n - 1)` of nodes, each of them above the earlier ones, and write `bᵢ` and `cᵢ` for
the tuples that belong to the node `h i`. There are two cases, as in the source.

* For every `n` there is a chain of length `n` with tuples `v₀, …, vₙ₋₁` such that `φ(cₜ; vᵢ)` is
  true for all `t ≤ i`, and `vᵢ` is incompatible with `bₗ` for all `l > i`. Then the criterion of
  `Formalized.P0009.Triangles` gives SOP₃: for `pᵢ = (bᵢ, cᵢ)` let `A(v; pᵢ)` say that `v` and `bᵢ`
  are incompatible, and let `B(v; pᵢ)` be `φ(cᵢ; v)`.
* For some `n`, every chain of length `n` has a *cut* `i`: there is no `v` such that `φ(cₜ; v)` is
  true for all `t ≤ i` and `v` is incompatible with `bₗ` for all `l > i`. Then the blocks of
  `Formalized.P0009.Blocks` satisfy the criterion. Here `p` consists of tuples `x₀, …, xᵢ` and
  `uᵢ₊₁, …, uₙ₋₁`, `A(v; p)` says that all `φ(xₜ; v)` are true, and `B(v; p)` says that `v` is
  incompatible with all `uₗ`. The number `i` may depend on the number of blocks, but one of the
  finitely many numbers `i < n` occurs for arbitrarily many blocks.

In the source, the tree is first replaced by a tree of indiscernibles that has leaves, and then one
chain is enough to decide between the two cases. Here the blocks take the place of indiscernibility.
-/

@[expose] public section

universe u v

open Set

namespace FirstOrder.Language.Theory

variable {L : Language.{u, v}} {T : L.Theory}

/-- **SOP₂ implies SOP₃.** If some formula has the property SOP₂ in a model of `T`, then some other
formula has the property SOP₃ in a model of `T`. -/
theorem HasSOPTwo.hasStrongOrderProperty_three {α β : Type} [Finite α] [Finite β]
    {φ : L.Formula (α ⊕ β)} (h : T.HasSOPTwo φ) : T.HasStrongOrderProperty 3 := by
  obtain ⟨M, _, _, _, b, hb, hb'⟩ := h
  choose c hc using hb
  -- the formula which says that two tuples are incompatible
  let χ : L.Formula (β ⊕ β) := ((φ.relabel (Sum.elim .inr fun y => .inl (.inl y)) ⊓
    φ.relabel (Sum.elim .inr fun y => .inl (.inr y))).iExs α).not
  have hχ (y y' : β → M) : χ.Realize (Sum.elim y y') ↔
      ¬ ∃ x : α → M, φ.Realize (Sum.elim x y) ∧ φ.Realize (Sum.elim x y') := by
    simp only [χ, Formula.realize_not, Formula.realize_iExs, Formula.realize_inf,
      Formula.realize_relabel, Sum.comp_elim]
    rfl
  -- `F C S`: no `v` satisfies `φ(cₛ; v)` for all `s ∈ C` and is incompatible with `bₛ` for `s ∈ S`
  let F (C S : Set (List Bool)) : Prop := ¬ ∃ v : β → M,
    (∀ s ∈ C, φ.Realize (Sum.elim (c s) v)) ∧ ∀ s ∈ S, χ.Realize (Sum.elim (b s) v)
  by_cases H : ∀ n : ℕ, ∃ h : ℕ → List Bool, (∀ i j, i ≤ j → h i <+: h j) ∧
      ∀ i < n, ¬ F (h '' Iic i) (h '' Ioo i n)
  · -- the first case: `p = (y₀, y₁)`, and `A` is `χ(y₀; v)` and `B` is `φ(y₁; v)`
    refine HasStrongOrderProperty.three_of_finite (M := M) (V := β) (P := β ⊕ α)
      (χ.relabel (Sum.elim (fun y => .inr (.inl y)) .inl))
      (φ.relabel (Sum.elim (fun x => .inr (.inr x)) .inl)) fun n => ?_
    obtain ⟨h, hh, hF⟩ := H n
    have (i : ℕ) : ∃ v : β → M, i < n → (∀ t ≤ i, φ.Realize (Sum.elim (c (h t)) v)) ∧
        ∀ l, i < l → l < n → χ.Realize (Sum.elim (b (h l)) v) := by
      by_cases hi : i < n
      · obtain ⟨v, hv, hv'⟩ := not_not.1 (hF i hi)
        exact ⟨v, fun _ => ⟨fun t ht => hv _ ⟨t, ht, rfl⟩,
          fun l hl hl' => hv' _ ⟨l, ⟨hl, hl'⟩, rfl⟩⟩⟩
      · exact ⟨b [], fun hi' => absurd hi' hi⟩
    choose v hv using this
    refine ⟨v, fun i => Sum.elim (b (h i)) (c (h i)), fun i j hij hj => ?_⟩
    simp only [Formula.realize_relabel, Sum.comp_elim]
    refine ⟨(hv i (hij.trans hj)).2 j hij hj, (hv j hj).1 i hij.le, fun ⟨w, hw, hw'⟩ => ?_⟩
    exact (hχ _ _).1 hw ⟨c (h j), hc _ _ (hh i j hij.le), hw'⟩
  · -- the second case
    push Not at H
    obtain ⟨n, hn⟩ := H
    by_contra hT
    let A (i : ℕ) : L.Formula (β ⊕ ((Fin n × α) ⊕ (Fin n × β))) :=
      Formula.iInf fun t : {t : Fin n // (t : ℕ) ≤ i} =>
        φ.relabel (Sum.elim (fun x => .inr (.inl (t.1, x))) .inl)
    let B (i : ℕ) : L.Formula (β ⊕ ((Fin n × α) ⊕ (Fin n × β))) :=
      Formula.iInf fun l : {l : Fin n // i < (l : ℕ)} =>
        χ.relabel (Sum.elim (fun y => .inr (.inr (l.1, y))) .inl)
    have hA (i : ℕ) (v : β → M) (x : Fin n × α → M) (u : Fin n × β → M) :
        (A i).Realize (Sum.elim v (Sum.elim x u)) ↔
          ∀ t : Fin n, (t : ℕ) ≤ i → φ.Realize (Sum.elim (fun z => x (t, z)) v) := by
      simp only [A, Formula.realize_iInf, Formula.realize_relabel, Sum.comp_elim, Subtype.forall]
      rfl
    have hB (i : ℕ) (v : β → M) (x : Fin n × α → M) (u : Fin n × β → M) :
        (B i).Realize (Sum.elim v (Sum.elim x u)) ↔
          ∀ l : Fin n, i < (l : ℕ) → χ.Realize (Sum.elim (fun z => u (l, z)) v) := by
      simp only [B, Formula.realize_iInf, Formula.realize_relabel, Sum.comp_elim, Subtype.forall]
      rfl
    -- for every `i` the length of the sequences as in the criterion is bounded
    have hK (i : ℕ) : ∃ k : ℕ, ¬ ∃ (v : ℕ → β → M) (p : ℕ → (Fin n × α) ⊕ (Fin n × β) → M),
        ∀ q q', q < q' → q' < k →
          (A i).Realize (Sum.elim (v q) (p q')) ∧ (B i).Realize (Sum.elim (v q') (p q)) ∧
            ¬ ∃ w : β → M, (A i).Realize (Sum.elim w (p q)) ∧
              (B i).Realize (Sum.elim w (p q')) := by
      by_contra hk
      exact hT (HasStrongOrderProperty.three_of_finite (M := M) (A i) (B i) fun k =>
        not_not.1 fun h => hk ⟨k, h⟩)
    choose K hK using hK
    obtain ⟨i, hi, m, c', r, hq⟩ := P0009.exists_blocks F n hn ((Finset.range n).sup K)
    refine hK i ⟨fun q => b (m q), fun q => Sum.elim (fun x => c (c' q x.1) x.2)
      fun x => b (r q x.1) x.2, fun q q' hqq' hq' => ?_⟩
    obtain ⟨h₁, h₂, h₃⟩ := hq q q' hqq' (hq'.trans_le (Finset.le_sup (Finset.mem_range.2 hi)))
    simp only [hA, hB]
    refine ⟨fun t ht => hc _ _ (h₁ t ht), fun l hl => ?_, fun ⟨w, hw, hw'⟩ => h₃ ⟨w, ?_, ?_⟩⟩
    · exact (hχ _ _).2 (hb' _ _ (h₂ l ⟨hl, l.2⟩).1 (h₂ l ⟨hl, l.2⟩).2)
    · rintro _ ⟨t, ht, rfl⟩
      exact hw ⟨t, lt_of_le_of_lt ht hi⟩ ht
    · rintro _ ⟨l, hl, rfl⟩
      exact hw' ⟨l, hl.2⟩ hl.1

end FirstOrder.Language.Theory
