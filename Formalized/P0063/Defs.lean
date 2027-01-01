module

public import Formalized.Common.KimIndependence
public import Formalized.Common.NSOP1.Basic

/-!
# Kim-forking over arbitrary sets

The definitions of B. Kim, J. Kim and H. Lee, *Existence in NSOP₁ theories*, J. Symb. Log. (2025),
arXiv:2405.13741v2, Definition 1.4, in a monster model `M`. Kim-dividing over a set `C`, by Morley
sequences over `C` in the sense of nonforking, is defined in `Formalized.Common.KimIndependence`.
The set `C` is arbitrary, and the existence axiom for forking is not assumed here. If the type of
`b` over `C` forks over `C`, then there is no Morley sequence over `C` that starts with `b`, and so
no formula `φ(x; b)` Kim-divides over `C`.

* `FirstOrder.Language.Formula.KimForksOver`: a formula Kim-forks over `C`.
* `FirstOrder.Language.TypeKimForksOver`: the type of a tuple over a set Kim-forks over `C`.
* `FirstOrder.Language.IsKimMorleySequenceOver`: Morley sequences over `C` in the sense of
  Kim-forking.
* `FirstOrder.Language.typeKimForksOver_iff`: if the set `B` is small, then the type of `a` over `B`
  Kim-forks over `C` if and only if it implies a disjunction of finitely many formulas that
  Kim-divide over `C`.
-/

@[expose] public section

universe u v w u₁ u₂

open Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂} {M : Type w} [L.Structure M]

/-- The formula `φ(x; b)` **Kim-forks** over the set `C`: it implies a disjunction of finitely many
formulas `ψ₁(x; d₁), …, ψᵣ(x; dᵣ)` each of which Kim-divides over `C`. -/
def Formula.KimForksOver (φ : L.Formula (α ⊕ β)) (b : β → M) (C : Set M) : Prop :=
  ∃ (r : ℕ) (n : Fin r → ℕ) (ψ : ∀ l, L.Formula (α ⊕ Fin (n l))) (d : ∀ l, Fin (n l) → M),
    (∀ l, (ψ l).KimDividesOver (d l) C) ∧
    ∀ a : α → M, φ.Realize (Sum.elim a b) → ∃ l, (ψ l).Realize (Sum.elim a (d l))

variable (L) in
/-- The type of the tuple `a` over the set `B` **Kim-forks** over the set `C`: it contains a formula
`φ(x; b)`, where `b` is a finite tuple from `B`, that Kim-forks over `C`. -/
def TypeKimForksOver (a : α → M) (B C : Set M) : Prop :=
  ∃ (n : ℕ) (φ : L.Formula (α ⊕ Fin n)) (b : Fin n → M),
    (∀ i, b i ∈ B) ∧ φ.Realize (Sum.elim a b) ∧ φ.KimForksOver b C

variable (L) in
/-- The sequence `c₀, c₁, …` of tuples is a **Morley sequence over the set `C` in the sense of
Kim-forking**: it is indiscernible over `C`, and for every `i` the type of `cᵢ` over `C` and the
entries of the `cⱼ` for `j < i` does not Kim-fork over `C`. -/
def IsKimMorleySequenceOver (C : Set M) (c : ℕ → β → M) : Prop :=
  L.IsIndiscernibleSeq C c ∧
    ∀ i, ¬ L.TypeKimForksOver (c i) (C ∪ {x | ∃ j < i, ∃ k, x = c j k}) C

/-- **Another form of the definition.** Let `M` be a monster model, and let `B` be a small set. The
type of the small tuple `a` over `B` Kim-forks over `C` if and only if it implies a disjunction of
finitely many formulas `ψ₁(x; d₁), …, ψᵣ(x; dᵣ)` each of which Kim-divides over `C`. This is the
form of the definition in the article of B. Kim, J. Kim and H. Lee, Remark 1.5(1). -/
theorem typeKimForksOver_iff {κ : Cardinal.{w}} [BigMonster L κ M] [RegularUncountable κ]
    {B C : Set M} [SmallerThan κ B] [SmallerThan κ α] {a : α → M} :
    L.TypeKimForksOver a B C ↔
      ∃ (r : ℕ) (n : Fin r → ℕ) (ψ : ∀ l, L.Formula (α ⊕ Fin (n l))) (d : ∀ l, Fin (n l) → M),
        (∀ l, (ψ l).KimDividesOver (d l) C) ∧
        ∀ a' : α → M, L.SameTypeOver B a a' → ∃ l, (ψ l).Realize (Sum.elim a' (d l)) := by
  classical
  constructor
  · rintro ⟨m, φ, b, hb, hab, r, n, ψ, d, hd, h⟩
    exact ⟨r, n, ψ, d, hd, fun a' ha' => h a' ((ha'.realize_iff φ b hb).1 hab)⟩
  rintro ⟨r, n, ψ, d, hd, h⟩
  by_contra hno
  -- otherwise the type of `a` is consistent with the negations of the formulas
  let I := {φ : L.Formula (α ⊕ B) // φ.Realize (Sum.elim a (↑))}
  let χ (i : I) : L.Formula (α ⊕ (B ⊕ Σ l, Fin (n l))) := i.1.relabel (Sum.map id Sum.inl) ⊓
    Formula.iInf fun l => ((ψ l).relabel (Sum.map id fun k => Sum.inr ⟨l, k⟩)).not
  let D : B ⊕ (Σ l, Fin (n l)) → M := Sum.elim (↑) fun p => d p.1 p.2
  have hχ (i : I) (x : α → M) : (χ i).Realize (Sum.elim x D) ↔
      i.1.Realize (Sum.elim x (↑)) ∧ ∀ l, ¬ (ψ l).Realize (Sum.elim x (d l)) := by
    simp only [χ, D, Formula.realize_inf, Formula.realize_iInf, Formula.realize_not,
      Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id, Sum.elim_comp_inl]
    exact Iff.rfl
  obtain ⟨a', ha'⟩ := exists_forall_realize_of_finset (L := L) (φ := χ) (d := D) fun s => by
    by_contra! hs
    let φ : L.Formula (α ⊕ B) := Formula.iInf fun i : s => i.1.1
    have hφ (x : α → M) : φ.Realize (Sum.elim x (↑)) ↔
        ∀ i : s, i.1.1.Realize (Sum.elim x (↑)) := Formula.realize_iInf
    obtain ⟨m₁, m, f, g, φ', -, -, hφ'⟩ := φ.exists_fin_sum
    have key (x : α → M) : (φ'.relabel (Sum.map f id)).Realize (Sum.elim x ((↑) ∘ g)) ↔
        φ.Realize (Sum.elim x (↑)) := by
      rw [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id, hφ' M]
    refine hno ⟨m, φ'.relabel (Sum.map f id), ((↑) : B → M) ∘ g, fun i => (g i).2,
      (key a).2 ((hφ a).2 fun i => i.1.2), r, n, ψ, d, hd, fun x hx => ?_⟩
    by_contra! hx'
    obtain ⟨i, hi, hix⟩ := hs x
    exact hix ((hχ i x).2 ⟨(hφ x).1 ((key x).1 hx) ⟨i, hi⟩, hx'⟩)
  obtain ⟨l, hl⟩ := h a' (SameType.of_forall_imp fun φ hφ => ((hχ ⟨φ, hφ⟩ a').1 (ha' _)).1)
  exact ((hχ ⟨⊤, Formula.realize_top.2 trivial⟩ a').1 (ha' _)).2 l hl

end FirstOrder.Language
