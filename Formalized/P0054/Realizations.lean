module

public import Formalized.Common.GenericallyStable.Basic

/-!
# Realizations of invariant types

Some simple facts on the realizations and the Morley sequences of a global type `p` that is
invariant over a set `A`. They are true for all global types of any structure.

* `P0054.realizes_union_range`: to realize `p` over `A` and a tuple `b`, it is enough to satisfy the
  formulas whose parameters are `b` and a finite tuple from `A`.
* `P0054.realizes_of_sameTypeOver`: whether `a` realizes `p` over `A` and `b` depends only on the
  type of the pair `(a, b)` over `A`.
* `P0054.isMorleySequence_of_sameTypeOver`: a sequence that has the same type over `A` as a Morley
  sequence of `p` over `A` is a Morley sequence of `p` over `A`.
-/

public section

universe u v w

open FirstOrder FirstOrder.Language FirstOrder.Language.GlobalType

namespace P0054

variable {L : Language.{u, v}} {U : Type w} [L.Structure U] {A B : Set U} {α β : Type}
  {p : L.GlobalType U α}

/-- Tuples with the same type over `A` still have the same type over `A` if a tuple from `A` is
added to both. -/
theorem sameTypeOver_sumElim {β δ : Type*} {b b' : β → U} (h : L.SameTypeOver A b b') {d : δ → U}
    (hd : ∀ i, d i ∈ A) : L.SameTypeOver A (Sum.elim b d) (Sum.elim b' d) := by
  intro χ
  have key := h (χ.relabel (Sum.elim (Sum.map id fun i => ⟨d i, hd i⟩) .inr))
  have e (b : β → U) : (Sum.elim b (fun c : A => (c : U)) ∘
      Sum.elim (Sum.map id fun i => ⟨d i, hd i⟩) Sum.inr) =
      Sum.elim (Sum.elim b d) fun c : A => (c : U) := by
    funext x
    rcases x with (y | i) | c <;> rfl
  rwa [Formula.realize_relabel, Formula.realize_relabel, e, e] at key

theorem isInvariant_mono (hp : p.IsInvariant A) (hAB : A ⊆ B) : p.IsInvariant B :=
  fun n φ b c hbc => hp n φ b c (hbc.mono hAB)

/-- To realize a type over `A` and a tuple `b` it is enough to satisfy the formulas whose parameters
are `b` and a finite tuple from `A`. -/
theorem realizes_union_range {a : α → U} {b : β → U}
    (h : ∀ (δ : Type) [Finite δ] (θ : L.Formula (α ⊕ (β ⊕ δ))) (d : δ → U), (∀ i, d i ∈ A) →
      p.Contains θ (Sum.elim b d) → θ.Realize (Sum.elim a (Sum.elim b d))) :
    p.Realizes (A ∪ Set.range b) a := by
  classical
  rw [realizes_iff_forall_fin]
  intro n φ c hc hφ
  let I := {i : Fin n // c i ∈ A}
  have hk (i : Fin n) (hi : c i ∉ A) : ∃ k, b k = c i := (hc i).resolve_left hi
  choose k hk using hk
  let θ : L.Formula (α ⊕ (β ⊕ I)) := φ.relabel (Sum.elim .inl fun i =>
    if h : c i ∈ A then .inr (.inr ⟨i, h⟩) else .inr (.inl (k i h)))
  have hθ (a' : α → U) : θ.Realize (Sum.elim a' (Sum.elim b fun i : I => c i)) ↔
      φ.Realize (Sum.elim a' c) := by
    rw [Formula.realize_relabel]
    refine iff_of_eq (congrArg _ ?_)
    funext x
    rcases x with x | i
    · rfl
    · by_cases h : c i ∈ A <;> simp [h, hk]
  exact (hθ a).1 (h I θ _ (fun i => i.2) ((contains_congr hθ).2 hφ))

/-- For an invariant type, whether `a` realizes it over `A` and `b` depends only on the type of
`(a, b)` over `A`. -/
theorem realizes_of_sameTypeOver (hp : p.IsInvariant A) {a a' : α → U} {b b' : β → U}
    (h : L.SameTypeOver A (Sum.elim a b) (Sum.elim a' b')) (ha : p.Realizes (A ∪ Set.range b) a) :
    p.Realizes (A ∪ Set.range b') a' := by
  refine realizes_union_range fun δ _ θ d hd hθ => ?_
  have hb : L.SameTypeOver A b b' := by
    have := SameType.comp h (Sum.map Sum.inr id)
    rwa [Sum.elim_comp_map, Sum.elim_comp_map] at this
  have h1 := (ha.realize_iff θ (Sum.elim b d) (by
    rintro (i | i)
    · exact Or.inr ⟨i, rfl⟩
    · exact Or.inl (hd i))).1 ((hp.contains_iff θ (sameTypeOver_sumElim hb hd)).2 hθ)
  have h2 := (sameTypeOver_sumElim h hd).realize_formula_iff
    (θ.relabel (Equiv.sumAssoc α β δ).symm)
  have e (a : α → U) (b : β → U) : Sum.elim (Sum.elim a b) d ∘ (Equiv.sumAssoc α β δ).symm =
      Sum.elim a (Sum.elim b d) := by
    funext x
    rcases x with x | x | x <;> rfl
  rw [Formula.realize_relabel, Formula.realize_relabel, e, e] at h2
  exact h2.1 h1

/-! ### Morley sequences -/

variable {a : ℕ → α → U}

theorem isMorleySequence_mono (ha : p.IsMorleySequence B a) (hAB : A ⊆ B) :
    p.IsMorleySequence A a := fun i => (ha i).mono (Set.union_subset_union_left _ hAB)

/-- A subsequence of a Morley sequence is a Morley sequence. -/
theorem isMorleySequence_comp (ha : p.IsMorleySequence A a) {g : ℕ → ℕ} (hg : StrictMono g) :
    p.IsMorleySequence A (a ∘ g) := fun i =>
  (ha (g i)).mono (Set.union_subset_union_right _ fun _ ⟨j, hj, k, hx⟩ => ⟨g j, hg hj, k, hx⟩)

/-- A sequence with the same type over `A` as a Morley sequence of an invariant type is a Morley
sequence. -/
theorem isMorleySequence_of_sameTypeOver (hp : p.IsInvariant A) {a b : ℕ → α → U}
    (h : L.SameTypeOver A (Function.uncurry a) (Function.uncurry b)) (ha : p.IsMorleySequence A a) :
    p.IsMorleySequence A b := by
  intro i
  have e (a : ℕ → α → U) : {x | ∃ j < i, ∃ k, x = a j k} =
      Set.range fun z : {j // j < i} × α => a z.1 z.2 := by
    ext x
    constructor
    · rintro ⟨j, hj, k, rfl⟩
      exact ⟨(⟨j, hj⟩, k), rfl⟩
    · rintro ⟨⟨⟨j, hj⟩, k⟩, rfl⟩
      exact ⟨j, hj, k, rfl⟩
  have h1 := ha i
  rw [e] at h1 ⊢
  refine realizes_of_sameTypeOver hp ?_ h1
  have h2 := SameType.comp h (Sum.map (Sum.elim (fun k : α => (i, k))
    fun z : {j // j < i} × α => ((z.1 : ℕ), z.2)) id)
  have e' (a : ℕ → α → U) : Function.uncurry a ∘ Sum.elim (fun k : α => (i, k))
      (fun z : {j // j < i} × α => ((z.1 : ℕ), z.2)) = Sum.elim (a i) fun z => a z.1 z.2 := by
    funext x
    rcases x with x | x <;> rfl
  rwa [Sum.elim_comp_map, Sum.elim_comp_map, e', e'] at h2

end P0054
