module

public import Formalized.Common.DividesWith
import Formalized.Common.NTP2Models
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Finset.Sort

/-!
# Thick formulas

Let `φ(x; y)` be a formula, `k` a number and `M` a structure. We call a formula `θ(y; z)` *thick* if
there is a number `N` such that the following holds for all tuples `z`. If `N` tuples `y₀, …, y_N₋₁`
satisfy `θ(y; z)`, then `k` of the formulas `φ(x; yₗ)` have a common solution. The formula `φ(x; b)`
*avoids* a set `S` if no thick formula `θ(b; s)` with a tuple `s` from `S` is true. In a monster
model this means that `φ(x; b)` `k`-divides over `S`. But it is visibly a condition on the formulas
that are true for `b` and the finite tuples from `S`, and so it is easy to see that it passes to
limits.

* `FirstOrder.Language.Formula.IsThick`: thick formulas.
* `FirstOrder.Language.Formula.exists_isThick_of_finset`: finitely many thick formulas imply a
  common thick formula.
* `FirstOrder.Language.Formula.Avoids`: `φ(x; b)` avoids a set.
* `FirstOrder.Language.Formula.Avoids.dividesWith`: if `φ(x; b)` avoids a small set, then it
  `k`-divides over it.
* `FirstOrder.Language.Formula.DividesWith.of_isThick`: if `φ(x; b)` `k`-divides over a set that
  contains the tuple `c`, and if `θ(y; w, z)` is thick, then `θ(b; c, z)`, as a formula in the
  variables `z`, divides over this set.
-/

@[expose] public section

universe u v w u₁ u₂ u₃ u₄

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {α : Type u₁} {β : Type u₂}
  {δ : Type u₃} {δ' : Type u₄}

namespace Formula

variable (M) in
/-- The formula `θ(y; z)` is **thick** with the number `N`, for the formula `φ(x; y)` and the number
`k`: if `N` tuples `y₀, …, y_N₋₁` satisfy `θ(y; z)` for the same tuple `z`, then `k` of the formulas
`φ(x; yₗ)` have a common solution. -/
def IsThick (φ : L.Formula (α ⊕ β)) (k : ℕ) (θ : L.Formula (β ⊕ δ)) (N : ℕ) : Prop :=
  ∀ (z : δ → M) (y : Fin N → β → M), (∀ l, θ.Realize (Sum.elim (y l) z)) →
    ∃ s : Finset (Fin N), s.card = k ∧ ∃ x : α → M, ∀ l ∈ s, φ.Realize (Sum.elim x (y l))

variable {φ : L.Formula (α ⊕ β)} {k N : ℕ} {θ : L.Formula (β ⊕ δ)}

namespace IsThick

/-- The tuples that satisfy a thick formula may be indexed by any set. -/
theorem exists_finset (h : φ.IsThick M k θ N) {ι : Type*} (f : Fin N ↪ ι) {z : δ → M}
    {y : ι → β → M} (hy : ∀ l, θ.Realize (Sum.elim (y (f l)) z)) :
    ∃ s : Finset ι, s.card = k ∧ (∀ i ∈ s, i ∈ range f) ∧
      ∃ x : α → M, ∀ i ∈ s, φ.Realize (Sum.elim x (y i)) := by
  obtain ⟨s, hs, x, hx⟩ := h z (fun l => y (f l)) hy
  refine ⟨s.map f, by rw [Finset.card_map, hs], fun i hi => ?_, x, fun i hi => ?_⟩
  all_goals obtain ⟨l, hl, rfl⟩ := Finset.mem_map.1 hi
  exacts [⟨l, rfl⟩, hx l hl]

/-- A change of the variables `z` does not matter. -/
theorem relabel (h : φ.IsThick M k θ N) (f : δ → δ') :
    φ.IsThick M k (θ.relabel (Sum.map id f)) N := fun z y hy =>
  h (z ∘ f) y fun l => by
    have := hy l
    rwa [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id] at this

theorem mono (h : φ.IsThick M k θ N) {θ' : L.Formula (β ⊕ δ)}
    (h' : ∀ v : β ⊕ δ → M, θ'.Realize v → θ.Realize v) : φ.IsThick M k θ' N :=
  fun z y hy => h z y fun l => h' _ (hy l)

/-- The disjunction of two thick formulas is thick. -/
theorem sup (h : φ.IsThick M k θ N) {θ' : L.Formula (β ⊕ δ)} {N' : ℕ}
    (h' : φ.IsThick M k θ' N') : φ.IsThick M k (θ ⊔ θ') (N + N') := by
  classical
  intro z y hy
  let A : Finset (Fin (N + N')) := {l | θ.Realize (Sum.elim (y l) z)}
  have hA : A.card + Aᶜ.card = N + N' := by rw [Finset.card_add_card_compl, Fintype.card_fin]
  rcases le_or_gt N A.card with hN | hN
  · obtain ⟨s, hs, -, hx⟩ := h.exists_finset (A.orderEmbOfCardLe hN).toEmbedding fun l =>
      (Finset.mem_filter.1 (A.orderEmbOfCardLe_mem hN l)).2
    exact ⟨s, hs, hx⟩
  · have hN' : N' ≤ Aᶜ.card := by omega
    obtain ⟨s, hs, -, hx⟩ := h'.exists_finset (Aᶜ.orderEmbOfCardLe hN').toEmbedding fun l => by
      have := Finset.mem_compl.1 (Aᶜ.orderEmbOfCardLe_mem hN' l)
      exact (Formula.realize_sup.1 (hy _)).resolve_left fun h =>
        this (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    exact ⟨s, hs, hx⟩

end IsThick

/-- Finitely many thick formulas imply a common thick formula. -/
theorem exists_isThick_of_finset {ι : Type*} (F : Finset ι) {θ : ι → L.Formula (β ⊕ δ)}
    (h : ∀ i ∈ F, ∃ N, φ.IsThick M k (θ i) N) : ∃ (θ' : L.Formula (β ⊕ δ)) (N : ℕ),
      φ.IsThick M k θ' N ∧ ∀ i ∈ F, ∀ v : β ⊕ δ → M, (θ i).Realize v → θ'.Realize v := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨⊥, 1, fun z y hy => (hy 0).elim, by simp⟩
  | insert i F _ ih =>
    obtain ⟨θ₁, N₁, h₁, h₁'⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    obtain ⟨N₂, h₂⟩ := h i (Finset.mem_insert_self i F)
    refine ⟨θ i ⊔ θ₁, N₂ + N₁, h₂.sup h₁, fun j hj v hv => Formula.realize_sup.2 ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    exacts [.inl hv, .inr (h₁' j hj v hv)]

/-! ### Avoiding a set -/

variable (φ k) in
/-- The formula `φ(x; b)` **avoids** the set `S`, for the number `k`: no thick formula `θ(b; s)`
with a finite tuple `s` from `S` is true. -/
def Avoids (b : β → M) (S : Set M) : Prop :=
  ∀ (p : ℕ) (θ : L.Formula (β ⊕ Fin p)) (N : ℕ), φ.IsThick M k θ N →
    ∀ s : Fin p → M, (∀ i, s i ∈ S) → ¬ θ.Realize (Sum.elim b s)

namespace Avoids

variable {b : β → M} {S S' : Set M}

theorem mono (h : φ.Avoids k b S) (hS : S' ⊆ S) : φ.Avoids k b S' :=
  fun p θ N hθ s hs => h p θ N hθ s fun i => hS (hs i)

/-- In the definition also infinite tuples `s` from `S` are allowed. -/
theorem not_realize_of_isThick (h : φ.Avoids k b S) (hθ : φ.IsThick M k θ N) {s : δ → M}
    (hs : ∀ i, s i ∈ S) : ¬ θ.Realize (Sum.elim b s) := by
  obtain ⟨n, m, f, g, θ', -, hg, hθ'⟩ := θ.exists_fin_sum
  intro hb
  refine h m (θ'.relabel (Sum.map f id)) N (fun z y hy => ?_) (s ∘ g) (fun i => hs _) ?_
  · refine hθ (Function.extend g z s) y fun l => ?_
    have := hy l
    rw [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id] at this
    rwa [hθ', Function.extend_comp hg]
  · rw [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id]
    exact (hθ' M b s).1 hb

/-- If `φ(x; b)` avoids `S`, then it has no solution in `S`. -/
theorem not_realize (h : φ.Avoids k b S) {a : α → M} (ha : ∀ i, a i ∈ S) :
    ¬ φ.Realize (Sum.elim a b) := by
  have hφ : φ.IsThick M k (φ.relabel Sum.swap) k := fun z y hy =>
    ⟨Finset.univ, by simp, z, fun l _ => by
      have := hy l
      rwa [Formula.realize_relabel, Sum.elim_swap] at this⟩
  have := h.not_realize_of_isThick hφ ha
  rwa [Formula.realize_relabel, Sum.elim_swap] at this

end Avoids

/-- Let `χ(y; z)` be a formula. There is a thick formula `θ(y; z)` that is true for `b` and `z`
whenever `χ(b; z)` is true and there are no `N` solutions `y₀, …, y_N₋₁` of `χ(y; z)` such that no
`k` of the formulas `φ(x; yₗ)` have a common solution. -/
theorem exists_isThick [Finite α] [Nonempty M] (φ : L.Formula (α ⊕ β)) (k : ℕ) {N : ℕ}
    (hN : 0 < N) (χ : L.Formula (β ⊕ δ)) : ∃ θ : L.Formula (β ⊕ δ), φ.IsThick M k θ N ∧
      ∀ (b : β → M) (z : δ → M), χ.Realize (Sum.elim b z) →
        (¬ ∃ y : Fin N → β → M, (∀ l, χ.Realize (Sum.elim (y l) z)) ∧
          ∀ s : Finset (Fin N), s.card = k → ¬ ∃ x : α → M, ∀ l ∈ s, φ.Realize (Sum.elim x (y l))) →
        θ.Realize (Sum.elim b z) := by
  -- the formula that says that there are such solutions
  obtain ⟨ν, hν⟩ := Formula.exists_realize_iff_exists (𝕄 := M) (α := Fin N × β) (β := δ)
    (Formula.iInf (fun l : Fin N => χ.relabel (Sum.map (Prod.mk l) id)) ⊓
      Formula.iInf fun s : {s : Finset (Fin N) // s.card = k} =>
        ((φ.commonSolution s.1).relabel fun p => Sum.inl ((p.1 : Fin N), p.2)).not)
  replace hν (z : δ → M) : ν.Realize z ↔ ∃ y : Fin N → β → M,
      (∀ l, χ.Realize (Sum.elim (y l) z)) ∧
        ∀ s : Finset (Fin N), s.card = k →
          ¬ ∃ x : α → M, ∀ l ∈ s, φ.Realize (Sum.elim x (y l)) := by
    refine (hν z).trans ⟨fun ⟨y, hy⟩ => ⟨fun l i => y (l, i), ?_⟩,
      fun ⟨y, hy, hy'⟩ => ⟨fun p => y p.1 p.2, ?_⟩⟩
    · simp only [Formula.realize_inf, Formula.realize_iInf, Formula.realize_relabel,
        Formula.realize_not, Sum.elim_comp_map, Function.comp_id,
        Formula.realize_commonSolution] at hy
      exact ⟨hy.1, fun s hs ⟨x, hx⟩ => hy.2 ⟨s, hs⟩ ⟨x, fun i => hx i i.2⟩⟩
    · simp only [Formula.realize_inf, Formula.realize_iInf, Formula.realize_relabel,
        Formula.realize_not, Sum.elim_comp_map, Function.comp_id, Formula.realize_commonSolution]
      exact ⟨hy, fun s ⟨x, hx⟩ => hy' s.1 s.2 ⟨x, fun l hl => hx ⟨l, hl⟩⟩⟩
  refine ⟨χ ⊓ (ν.relabel Sum.inr).not, fun z y hy => ?_, fun b z hb h => ?_⟩
  · simp only [Formula.realize_inf, Formula.realize_not, Formula.realize_relabel,
      Sum.elim_comp_inr, hν] at hy
    by_contra! h
    exact (hy ⟨0, hN⟩).2 ⟨y, fun l => (hy l).1, fun s hs ⟨x, hx⟩ => by
      obtain ⟨l, hl, hl'⟩ := h s hs x
      exact hl' (hx l hl)⟩
  · simp only [Formula.realize_inf, Formula.realize_not, Formula.realize_relabel,
      Sum.elim_comp_inr, hν]
    exact ⟨hb, h⟩

end Formula

/-! ### Dividing -/

variable {𝕄 : Type w} [L.Structure 𝕄] {n m k : ℕ} {φ : L.Formula (Fin n ⊕ Fin m)}
  {b : Fin m → 𝕄} {S : Set 𝕄}

/-- If `φ(x; b)` avoids the small set `S` for the number `k`, then it `k`-divides over `S`. -/
theorem Formula.Avoids.dividesWith {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ]
    [SmallerThan κ S] [Nonempty 𝕄] (h : φ.Avoids k b S) : φ.DividesWith k b S := by
  classical
  -- the conditions on the sequence: the type over `S`, and the inconsistency of `k` formulas
  let P := {χ : L.Formula (Fin m ⊕ S) // χ.Realize (Sum.elim b (↑))}
  let ψ : (ℕ × P) ⊕ {s : Finset ℕ // s.card = k} → L.Formula ((ℕ × Fin m) ⊕ S) :=
    Sum.elim (fun p => p.2.1.relabel (Sum.map (Prod.mk p.1) id))
      fun s => ((φ.commonSolution s.1).relabel fun p => Sum.inl ((p.1 : ℕ), p.2)).not
  have hψ₁ (c : ℕ × Fin m → 𝕄) (i : ℕ) (p : P) :
      (ψ (.inl (i, p))).Realize (Sum.elim c ((↑) : S → 𝕄)) ↔
        p.1.Realize (Sum.elim (fun j => c (i, j)) (↑)) := by
    simp only [ψ, Sum.elim_inl, Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id]
    rfl
  have hψ₂ (c : ℕ × Fin m → 𝕄) (s : {s : Finset ℕ // s.card = k}) :
      (ψ (.inr s)).Realize (Sum.elim c ((↑) : S → 𝕄)) ↔
        ¬ ∃ a : Fin n → 𝕄, ∀ i ∈ s.1, φ.Realize (Sum.elim a fun j => c (i, j)) := by
    simp only [ψ, Sum.elim_inr, Formula.realize_not, Formula.realize_relabel,
      Formula.realize_commonSolution]
    exact not_congr ⟨fun ⟨a, ha⟩ => ⟨a, fun i hi => ha ⟨i, hi⟩⟩,
      fun ⟨a, ha⟩ => ⟨a, fun i => ha i i.2⟩⟩
  obtain ⟨c, hc⟩ := exists_forall_realize_of_finset (φ := ψ) (d := ((↑) : S → 𝕄)) fun t => by
    -- finitely many formulas `χ`, and a bound `N` for the indices
    let χ : L.Formula (Fin m ⊕ S) := Formula.iInf fun p : t.preimage (Sum.inl : ℕ × P → _)
      Sum.inl_injective.injOn => p.1.2.1
    have hχ : χ.Realize (Sum.elim b (↑)) := Formula.realize_iInf.2 fun p => p.1.2.2
    obtain ⟨N, hN⟩ : ∃ N : ℕ, 0 < N ∧ (∀ i p, .inl (i, p) ∈ t → i < N) ∧
        ∀ s, .inr s ∈ t → ∀ i ∈ s.1, i < N := by
      refine ⟨(t.biUnion (Sum.elim (fun p => {p.1}) fun s => s.1)).sup id + 1, Nat.succ_pos _,
        fun i p hi => ?_, fun s hs i hi => ?_⟩
      · exact Nat.lt_succ_of_le (Finset.le_sup (f := id)
          (Finset.mem_biUnion.2 ⟨_, hi, Finset.mem_singleton_self i⟩))
      · exact Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_biUnion.2 ⟨_, hs, hi⟩))
    obtain ⟨θ, hθ, hθ'⟩ := φ.exists_isThick (M := 𝕄) k hN.1 χ
    obtain ⟨y, hy, hy'⟩ : ∃ y : Fin N → Fin m → 𝕄, (∀ l, χ.Realize (Sum.elim (y l) (↑))) ∧
        ∀ s : Finset (Fin N), s.card = k →
          ¬ ∃ x : Fin n → 𝕄, ∀ l ∈ s, φ.Realize (Sum.elim x (y l)) := by
      by_contra hy
      exact h.not_realize_of_isThick hθ (s := ((↑) : S → 𝕄)) (fun i => i.2) (hθ' b _ hχ hy)
    refine ⟨fun p => if hp : p.1 < N then y ⟨p.1, hp⟩ p.2 else b p.2, fun i hi => ?_⟩
    rcases i with ⟨i, p⟩ | s
    · rw [hψ₁]
      have hiN := hN.2.1 i p hi
      simp only [hiN, ↓reduceDIte]
      exact Formula.realize_iInf.1 (hy ⟨i, hiN⟩) ⟨(i, p), Finset.mem_preimage.2 hi⟩
    · rw [hψ₂]
      rintro ⟨a, ha⟩
      have hsN := hN.2.2 s hi
      let f : s.1 ↪ Fin N := ⟨fun i => ⟨i.1, hsN i i.2⟩, fun i j hij => Subtype.ext
        (Fin.mk.inj hij)⟩
      refine hy' (s.1.attach.map f) (by rw [Finset.card_map, Finset.card_attach, s.2])
        ⟨a, fun l hl => ?_⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hl
      have := ha i i.2
      simp only [hsN i i.2, ↓reduceDIte] at this
      exact this
  refine ⟨fun i j => c (i, j), fun i => conjOver_iff_sameTypeOver.2 (.of_forall_imp fun χ hχ => ?_),
    fun s hs => (hψ₂ c ⟨s, hs⟩).1 (hc _)⟩
  exact (hψ₁ c i ⟨χ, hχ⟩).1 (hc _)

/-- Suppose that `φ(x; b)` `k`-divides over the set `S`, and let `c` be a tuple from `S`. Let
`θ(y; w, z)` be a thick formula with the number `N`. Then the formula `θ(b; c, z)` in the variables
`z` `N`-divides over `S`. Here `θ` is given as a formula `θ'` in finitely many variables. -/
theorem Formula.DividesWith.of_isThick (h : φ.DividesWith k b S) {ρ : Type u₁} {ζ : Type u₂}
    {θ : L.Formula (Fin m ⊕ (ρ ⊕ ζ))} {N : ℕ} (hθ : φ.IsThick 𝕄 k θ N) {c : ρ → 𝕄}
    (hc : ∀ i, c i ∈ S) {n' m' : ℕ} {f : Fin n' → ζ} (hf : Function.Injective f)
    {g : Fin m' → Fin m ⊕ ρ} {θ' : L.Formula (Fin n' ⊕ Fin m')}
    (hθ' : ∀ (y : Fin m → 𝕄) (w : ρ → 𝕄) (z : ζ → 𝕄),
      θ'.Realize (Sum.elim (z ∘ f) (Sum.elim y w ∘ g)) → θ.Realize (Sum.elim y (Sum.elim w z)))
    (z₀ : ζ → 𝕄) : θ'.DividesWith N (Sum.elim b c ∘ g) S := by
  obtain ⟨d, hd, hk⟩ := h
  refine ⟨fun i => Sum.elim (d i) c ∘ g, fun i => ?_, fun s hs => ?_⟩
  · obtain ⟨σ, hσ, hb⟩ := hd i
    exact ⟨σ, hσ, by rw [← Function.comp_assoc, Sum.comp_elim, hb, hσ.comp_eq hc]⟩
  · rintro ⟨a, ha⟩
    obtain ⟨s', hs', -, x, hx⟩ := hθ.exists_finset (s.orderEmbOfFin hs).toEmbedding
      (z := Sum.elim c (Function.extend f a z₀)) (y := d) fun l => hθ' _ _ _ (by
        rw [Function.extend_comp hf]
        exact ha _ (s.orderEmbOfFin_mem hs l))
    exact hk s' hs' ⟨x, hx⟩

end FirstOrder.Language
