module

public import Formalized.Common.Forking
import Mathlib.Basic.Finite.Sigma
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Finite.List
import PaperLib.SetTheory.Cardinal.PartitionCalculus
import TauCeti.ModelTheory.Satisfiability

/-!
# Rows of a tree for SOP₁

Suppose that a formula `φ(x; y)` has the property SOP₁ in a theory `T`. This file extracts from the
tree, in a model of `T`, a tuple `a` and rows `(a'ᵢ, cᵢ, dᵢ)`, `i < ω`, of tuples such that
* `a` satisfies all formulas `φ(x; cᵢ)`, but `φ(x; dᵢ)` and `φ(x; cⱼ)` have no common solution if
  `i < j`;
* `(a'ᵢ, dᵢ)` and `(a, cᵢ)` have the same type over the earlier tuples `cₗ` and `dₗ`, `l < i`;
* the sequence of the pairs `(cᵢ, dᵢ)` is indiscernible over `a`.

This is a convenient tool to show that a given theory is NSOP₁: one only has to find a common
solution of `φ(x; dᵢ)` and `φ(x; cⱼ)` for some `i < j`. Compare the arrays in A. Chernikov and
N. Ramsey, *On model-theoretic tree properties*, J. Math. Log. 16 (2016), and in I. Kaplan and
N. Ramsey, *On Kim-independence*, J. Eur. Math. Soc. 22 (2020), 1423–1474.

* `FirstOrder.Language.exists_strictMono_realize_sumElim_iff`: Ramsey's theorem for finitely many
  formulas with parameters.
* `FirstOrder.Language.Theory.exists_indiscernible`: if a sequence of tuples and all its
  subsequences satisfy a set of formulas, then so does some indiscernible sequence.
* `FirstOrder.Language.Formula.HasSOPOneIn.exists_rows_finset`: finitely many rows, where the types
  are compared with respect to finitely many formulas, inside the given model.
* `FirstOrder.Language.Theory.HasSOPOne.exists_rows`: the rows described above.

The proof uses the pigeonhole principle, Ramsey's theorem and the compactness theorem. It does not
use a monster model.
-/

@[expose] public section

universe u v w u₁ u₂

namespace FirstOrder.Language

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

/-! ### Extraction of an indiscernible sequence -/

/-- **Ramsey's theorem for finitely many formulas.** Let `e` be a tuple and `b₀, b₁, …` a sequence
of tuples. For every finite set `Δ` of formulas there is a subsequence such that every formula in
`Δ` has the same truth value at `e` and all increasing tuples of members of the subsequence. -/
theorem exists_strictMono_realize_sumElim_iff {M : Type w} [L.Structure M] (e : α → M)
    (b : ℕ → β → M) (Δ : Finset (Σ n : ℕ, L.Formula (α ⊕ Fin n × β))) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ ∀ p ∈ Δ, ∀ f f' : Fin p.1 → ℕ, StrictMono f → StrictMono f' →
      (p.2.Realize (Sum.elim e fun x => b (g (f x.1)) x.2) ↔
        p.2.Realize (Sum.elim e fun x => b (g (f' x.1)) x.2)) := by
  classical
  induction Δ using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | insert p Δ _ ih =>
    obtain ⟨g, hg, h⟩ := ih
    obtain ⟨c, g', hg', h'⟩ := Set.exists_strictMono_tuple_color
      fun f : Fin p.1 → ℕ => p.2.Realize (Sum.elim e fun x => b (g (f x.1)) x.2)
    refine ⟨g ∘ g', hg.comp hg', fun q hq f f' hf hf' => ?_⟩
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact iff_of_eq ((h' f hf).trans (h' f' hf').symm)
    · exact h q hq (g' ∘ f) (g' ∘ f') (hg'.comp hf) (hg'.comp hf')

/-- **Extraction of an indiscernible sequence.** Let `Γ` be a set of formulas in the variables
`x` and `yᵢ`, `i < ω`, of which every finite part is satisfied in a model of `T`. Suppose that, with
a sequence `bᵢ`, every subsequence satisfies `Γ`, too. Then `Γ` is satisfied by a sequence that is
indiscernible over the tuple `e` for `x`. -/
theorem Theory.exists_indiscernible (T : L.Theory) (Γ : Set (L.Formula (α ⊕ ℕ × β)))
    (hfin : ∀ s : Finset (L.Formula (α ⊕ ℕ × β)), ↑s ⊆ Γ →
      ∃ (M : Theory.ModelType.{u, v, w} T) (x : α ⊕ ℕ × β → M), ∀ ψ ∈ s, ψ.Realize x)
    (hsub : ∀ (M : Theory.ModelType.{u, v, max u v u₁ u₂} T) (e : α → M) (b : ℕ → β → M),
      (∀ ψ ∈ Γ, ψ.Realize (Sum.elim e fun x => b x.1 x.2)) → ∀ g : ℕ → ℕ, StrictMono g →
        ∀ ψ ∈ Γ, ψ.Realize (Sum.elim e fun x => b (g x.1) x.2)) :
    ∃ (N : Type (max u v u₁ u₂)) (_ : L.Structure N) (_ : Nonempty N) (_ : N ⊨ T) (e : α → N)
      (b : ℕ → β → N), (∀ ψ ∈ Γ, ψ.Realize (Sum.elim e fun x => b x.1 x.2)) ∧
        ∀ (n : ℕ) (f f' : Fin n → ℕ), StrictMono f → StrictMono f' →
          L.SameType (Sum.elim e fun x : Fin n × β => b (f x.1) x.2)
            (Sum.elim e fun x : Fin n × β => b (f' x.1) x.2) := by
  classical
  have split {M : Type (max u v u₁ u₂)} (x : α ⊕ ℕ × β → M) :
      ∃ (e : α → M) (b : ℕ → β → M), x = Sum.elim e fun y => b y.1 y.2 :=
    ⟨x ∘ .inl, fun i y => x (.inr (i, y)), funext fun z => by rcases z with z | z <;> rfl⟩
  obtain ⟨M, x, hx⟩ := exists_modelType_forall_realize_of_finset (T := T) Γ hfin
  obtain ⟨e, b, rfl⟩ := split x
  -- `P Δ y` says that `y` consists of `e` and a subsequence of `b` that is indiscernible over `e`
  -- as far as the formulas in the finite set `Δ` are concerned.
  let P (Δ : Finset (Σ n : ℕ, L.Formula (α ⊕ Fin n × β))) (y : α ⊕ ℕ × β → M) : Prop :=
    (∃ g : ℕ → ℕ, StrictMono g ∧ y = Sum.elim e fun x => b (g x.1) x.2) ∧
    ∀ p ∈ Δ, ∀ f f' : Fin p.1 → ℕ, StrictMono f → StrictMono f' →
      (p.2.Realize (y ∘ Sum.map id (Prod.map f id)) ↔
        p.2.Realize (y ∘ Sum.map id (Prod.map f' id)))
  -- The formulas that follow from these properties are finitely satisfiable.
  obtain ⟨N, y, hy⟩ := exists_modelType_forall_realize_of_finset (T := T)
    {χ | ∃ Δ, ∀ y, P Δ y → χ.Realize y} fun s hs => by
      choose! Δ hΔ using hs
      obtain ⟨g, hg, h⟩ := exists_strictMono_realize_sumElim_iff e b (s.biUnion Δ)
      refine ⟨M, _, fun χ hχ => hΔ hχ _ ⟨⟨g, hg, rfl⟩, fun p hp f f' hf hf' => ?_⟩⟩
      rw [Sum.elim_comp_map, Sum.elim_comp_map]
      exact h p (Finset.mem_biUnion.2 ⟨χ, hχ, hp⟩) f f' hf hf'
  obtain ⟨e', b', rfl⟩ := split y
  refine ⟨N, inferInstance, inferInstance, inferInstance, e', b', fun ψ hψ => hy ψ ⟨∅, ?_⟩,
    fun n f f' hf hf' θ => ?_⟩
  · rintro _ ⟨⟨g, hg, rfl⟩, -⟩
    exact hsub M e b hx g hg ψ hψ
  · have := hy ((θ.relabel (Sum.map id (Prod.map f id))).iff
      (θ.relabel (Sum.map id (Prod.map f' id)))) ⟨{⟨n, θ⟩}, fun y hy => by
        rw [Formula.realize_iff, Formula.realize_relabel, Formula.realize_relabel]
        exact hy.2 _ (Finset.mem_singleton_self _) f f' hf hf'⟩
    rwa [Formula.realize_iff, Formula.realize_relabel, Formula.realize_relabel, Sum.elim_comp_map,
      Sum.elim_comp_map] at this

/-! ### Finitely many rows of a tree -/

/-- Let `y₀, y₁, …` be tuples in `M`, and suppose that finitely many finite sets `Δ κ` of formulas
are given, each with parameters `e κ`. Then there are `m < m'` such that for every `κ` and for every
tuple `a` there is a tuple `a'` for which `a', yₘ` and `a, yₘ'` satisfy the same formulas from
`Δ κ`. -/
theorem exists_lt_forall_exists_realize_iff {M : Type w} [L.Structure M] {K : Type*} [Finite K]
    {γ : K → Type*} (y : ℕ → β → M) (e : ∀ κ, γ κ → M)
    (Δ : ∀ κ, Finset (L.Formula ((α ⊕ β) ⊕ γ κ))) :
    ∃ m m', m < m' ∧ ∀ (κ : K) (a : α → M), ∃ a' : α → M, ∀ θ ∈ Δ κ,
      (θ.Realize (Sum.elim (Sum.elim a' (y m)) (e κ)) ↔
        θ.Realize (Sum.elim (Sum.elim a (y m')) (e κ))) := by
  -- The colour of `m` consists of all distributions of truth values that occur for some `a`.
  let c (m : ℕ) (κ : K) : Set (Δ κ → Prop) :=
    Set.range fun (a : α → M) θ => θ.1.Realize (Sum.elim (Sum.elim a (y m)) (e κ))
  have key {m m' : ℕ} (h : c m = c m') (κ : K) (a : α → M) : ∃ a' : α → M, ∀ θ ∈ Δ κ,
      (θ.Realize (Sum.elim (Sum.elim a' (y m)) (e κ)) ↔
        θ.Realize (Sum.elim (Sum.elim a (y m')) (e κ))) := by
    have ha : (fun θ : Δ κ => θ.1.Realize (Sum.elim (Sum.elim a (y m')) (e κ))) ∈ c m κ :=
      h ▸ ⟨a, rfl⟩
    exact ha.imp fun a' ha' θ hθ => iff_of_eq (congrFun ha' ⟨θ, hθ⟩)
  obtain ⟨m, m', hne, h⟩ := Finite.exists_ne_map_eq_of_infinite c
  rcases hne.lt_or_gt with hlt | hlt
  exacts [⟨m, m', hlt, key h⟩, ⟨m', m, hlt, key h.symm⟩]

/-- Rows of a tree, for finitely many formulas. If `φ(x; y)` has the property SOP₁ in `M`, then for
every `n` and all finite sets `Θ i` of formulas there are in `M` a tuple `a` and rows
`(a'ᵢ, cᵢ, dᵢ)` as in `FirstOrder.Language.Theory.HasSOPOne.exists_rows`, except that only the first
`n` of the tuples `cᵢ` have to satisfy `φ(a; cᵢ)`, that the types are compared only with respect to
the formulas in `Θ i` for `i < n`, and that the sequence need not be indiscernible. -/
theorem Formula.HasSOPOneIn.exists_rows_finset {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    (h : φ.HasSOPOneIn M) (n : ℕ)
    (Θ : ∀ i : ℕ, Finset (L.Formula ((α ⊕ β) ⊕ Fin i × (β ⊕ β)))) :
    ∃ (a : α → M) (a' : ℕ → α → M) (c d : ℕ → β → M),
      (∀ i < n, φ.Realize (Sum.elim a (c i))) ∧
      (∀ i j, i < j → ¬∃ x : α → M, φ.Realize (Sum.elim x (d i)) ∧ φ.Realize (Sum.elim x (c j))) ∧
      ∀ i < n, ∀ θ ∈ Θ i, (θ.Realize (Sum.elim (Sum.elim (a' i) (d i)) fun x : Fin i × (β ⊕ β) =>
          Sum.elim (c x.1) (d x.1) x.2) ↔
        θ.Realize (Sum.elim (Sum.elim a (c i)) fun x : Fin i × (β ⊕ β) =>
          Sum.elim (c x.1) (d x.1) x.2)) := by
  obtain ⟨b, hpath, hsplit⟩ := h
  -- At a node `s` we look at the nodes `s 0ᵐ 1`. Two of them, for `m s < m' s`, look the same over
  -- all tuples that belong to nodes of length at most `length s`.
  let node (s : List Bool) (m : ℕ) : List Bool := s ++ List.replicate m false ++ [true]
  let B (s : List Bool) := {t : List Bool // t.length ≤ s.length}
  have (s : List Bool) : Finite (B s) := (List.finite_length_le Bool s.length).to_subtype
  choose m m' hm hkey using fun s : List Bool => exists_lt_forall_exists_realize_iff
    (K := Σ i : Fin n, Fin i → B s × B s) (fun m => b (node s m))
    (fun κ (x : Fin κ.1 × (β ⊕ β)) => Sum.elim (b (κ.2 x.1).1.1) (b (κ.2 x.1).2.1) x.2)
    fun κ => Θ κ.1
  -- The tuple `cᵢ` belongs to the node `s 0^(m' s) 1` and `dᵢ` to `s 0^(m s) 1`, where `s = S i`.
  let S : ℕ → List Bool := fun i => Nat.rec [] (fun _ s => node s (m' s)) i
  have hS {i j : ℕ} (hij : i ≤ j) : S i <+: S j := by
    induction hij with
    | refl => exact List.prefix_rfl
    | step _ ih => exact ih.trans ((List.prefix_append _ _).trans (List.prefix_append _ _))
  have hlen {l i : ℕ} (hl : l < i) : (node (S l) (m (S l))).length ≤ (S i).length := by
    refine le_trans ?_ (hS hl).length_le
    simpa [S, node] using (hm _).le
  obtain ⟨a, ha⟩ := hpath (S n)
  have (i : ℕ) : ∃ a' : α → M, i < n → ∀ θ ∈ Θ i,
      (θ.Realize (Sum.elim (Sum.elim a' (b (node (S i) (m (S i))))) fun x : Fin i × (β ⊕ β) =>
          Sum.elim (b (S (x.1 + 1))) (b (node (S x.1) (m (S x.1)))) x.2) ↔
        θ.Realize (Sum.elim (Sum.elim a (b (S (i + 1)))) fun x : Fin i × (β ⊕ β) =>
          Sum.elim (b (S (x.1 + 1))) (b (node (S x.1) (m (S x.1)))) x.2)) := by
    by_cases hi : i < n
    · obtain ⟨a', ha'⟩ := hkey (S i) ⟨⟨i, hi⟩, fun l => (⟨S (l + 1), (hS l.2).length_le⟩,
        ⟨node (S l) (m (S l)), hlen l.2⟩)⟩ a
      exact ⟨a', fun _ => ha'⟩
    · exact ⟨a, fun hi' => absurd hi' hi⟩
  choose a' ha' using this
  refine ⟨a, a', fun i => b (S (i + 1)), fun i => b (node (S i) (m (S i))),
    fun i hi => ha _ (hS hi), fun i j hij => ?_, ha'⟩
  -- the node of `cⱼ` extends `s 0^(m s) 0`
  rintro ⟨x, hx, hx'⟩
  refine hsplit (S i ++ List.replicate (m (S i)) false) (S (j + 1)) ?_ ⟨x, hx', hx⟩
  refine List.IsPrefix.trans ?_ (hS (Nat.succ_le_succ hij.le))
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (hm (S i))
  refine ⟨List.replicate k false ++ [true], ?_⟩
  change _ = S i ++ List.replicate (m' (S i)) false ++ [true]
  rw [hk, show m (S i) + k + 1 = m (S i) + (1 + k) by omega, List.replicate_add, List.replicate_add]
  simp

/-! ### Infinitely many rows -/

/-- **Rows of a tree for SOP₁.** Suppose that `φ(x; y)` has the property SOP₁ in `T`, where `x` is a
finite tuple. Then there are, in a model of `T`, a tuple `a` and rows `(a'ᵢ, cᵢ, dᵢ)`, `i < ω`, such
that
* `a` satisfies `φ(x; cᵢ)` for all `i`;
* no tuple satisfies both `φ(x; dᵢ)` and `φ(x; cⱼ)` if `i < j`;
* `(a'ᵢ, dᵢ)` and `(a, cᵢ)` have the same type over the earlier tuples `cₗ` and `dₗ`, `l < i`;
* the sequence of the pairs `(cᵢ, dᵢ)` is indiscernible over `a`. -/
theorem Theory.HasSOPOne.exists_rows [Finite α] {T : L.Theory} {φ : L.Formula (α ⊕ β)}
    (h : T.HasSOPOne φ) :
    ∃ (N : Type (max u v u₁ u₂)) (_ : L.Structure N) (_ : Nonempty N) (_ : N ⊨ T) (a : α → N)
      (a' : ℕ → α → N) (c d : ℕ → β → N),
      (∀ i, φ.Realize (Sum.elim a (c i))) ∧
      (∀ i j, i < j → ¬∃ x : α → N, φ.Realize (Sum.elim x (d i)) ∧ φ.Realize (Sum.elim x (c j))) ∧
      (∀ i, L.SameType (Sum.elim (Sum.elim (a' i) (d i)) fun x : Fin i × (β ⊕ β) =>
          Sum.elim (c x.1) (d x.1) x.2)
        (Sum.elim (Sum.elim a (c i)) fun x : Fin i × (β ⊕ β) => Sum.elim (c x.1) (d x.1) x.2)) ∧
      ∀ (n : ℕ) (f f' : Fin n → ℕ), StrictMono f → StrictMono f' →
        L.SameType (Sum.elim a fun x : Fin n × (β ⊕ β) => Sum.elim (c (f x.1)) (d (f x.1)) x.2)
          (Sum.elim a fun x : Fin n × (β ⊕ β) => Sum.elim (c (f' x.1)) (d (f' x.1)) x.2) := by
  classical
  obtain ⟨M, _, _, _, hM⟩ := h
  -- The variables are those of `a` and, for every `i`, those of the row `(a'ᵢ, cᵢ, dᵢ)`. The maps
  -- `r i`, `r' i` and `q i` select the variables of `(a, cᵢ)`, of `(a'ᵢ, dᵢ)` and of the pairs
  -- `(cₗ, dₗ)` for `l < i`.
  let V := α ⊕ ℕ × (α ⊕ (β ⊕ β))
  let r (i : ℕ) : α ⊕ β → V := Sum.elim .inl fun y => .inr (i, .inr (.inl y))
  let r' (i : ℕ) : α ⊕ β → V :=
    Sum.elim (fun x => .inr (i, .inl x)) fun y => .inr (i, .inr (.inr y))
  let q (i : ℕ) : Fin i × (β ⊕ β) → V := fun x => .inr (x.1, .inr x.2)
  -- the formula which says that `φ(x; y)` and `φ(x; y')` have no common solution
  let χ : L.Formula (β ⊕ β) := ((φ.relabel (Sum.elim .inr fun y => .inl (.inl y)) ⊓
    φ.relabel (Sum.elim .inr fun y => .inl (.inr y))).iExs α).not
  have hχ {N : Type (max u v u₁ u₂)} [L.Structure N] (y y' : β → N) :
      χ.Realize (Sum.elim y y') ↔
        ¬∃ x : α → N, φ.Realize (Sum.elim x y) ∧ φ.Realize (Sum.elim x y') := by
    simp only [χ, Formula.realize_not, Formula.realize_iExs, Formula.realize_inf,
      Formula.realize_relabel, Sum.comp_elim]
    rfl
  -- the first three conditions, as a set of formulas
  let Γ : Set (L.Formula V) := (Set.range fun i => φ.relabel (r i)) ∪
    {ψ | ∃ i j, i < j ∧ χ.relabel (Sum.elim (r' i ∘ .inr) (r j ∘ .inr)) = ψ} ∪
    {ψ | ∃ (i : ℕ) (θ : L.Formula ((α ⊕ β) ⊕ Fin i × (β ⊕ β))),
      (θ.relabel (Sum.elim (r' i) (q i))).iff (θ.relabel (Sum.elim (r i) (q i))) = ψ}
  have hΓ {N : Type (max u v u₁ u₂)} [L.Structure N] (z : V → N) : (∀ ψ ∈ Γ, ψ.Realize z) ↔
      (∀ i, φ.Realize (z ∘ r i)) ∧
      (∀ i j, i < j → ¬∃ x : α → N, φ.Realize (Sum.elim x (z ∘ r' i ∘ .inr)) ∧
        φ.Realize (Sum.elim x (z ∘ r j ∘ .inr))) ∧
      ∀ i, L.SameType (z ∘ Sum.elim (r' i) (q i)) (z ∘ Sum.elim (r i) (q i)) := by
    refine ⟨fun h => ⟨fun i => ?_, fun i j hij => ?_, fun i θ => ?_⟩, ?_⟩
    · exact Formula.realize_relabel.1 (h _ (.inl (.inl ⟨i, rfl⟩)))
    · have := Formula.realize_relabel.1 (h _ (.inl (.inr ⟨i, j, hij, rfl⟩)))
      rwa [Sum.comp_elim, hχ] at this
    · have := h _ (.inr ⟨i, θ, rfl⟩)
      rwa [Formula.realize_iff, Formula.realize_relabel, Formula.realize_relabel] at this
    · rintro ⟨h₁, h₂, h₃⟩ ψ ((⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩) | ⟨i, θ, rfl⟩)
      · exact Formula.realize_relabel.2 (h₁ i)
      · rw [Formula.realize_relabel, Sum.comp_elim, hχ]
        exact h₂ i j hij
      · rw [Formula.realize_iff, Formula.realize_relabel, Formula.realize_relabel]
        exact h₃ i θ
  -- a finite part of `Γ` only needs finitely many rows and finitely many of the formulas `θ`
  have hP : ∀ ψ ∈ Γ, ∃ (n : ℕ) (Θ : ∀ i, Finset (L.Formula ((α ⊕ β) ⊕ Fin i × (β ⊕ β)))),
      ∀ z : V → M, (∀ i < n, φ.Realize (z ∘ r i)) →
        (∀ i j, i < j → ¬∃ x : α → M, φ.Realize (Sum.elim x (z ∘ r' i ∘ .inr)) ∧
          φ.Realize (Sum.elim x (z ∘ r j ∘ .inr))) →
        (∀ i < n, ∀ θ ∈ Θ i,
          (θ.Realize (z ∘ Sum.elim (r' i) (q i)) ↔ θ.Realize (z ∘ Sum.elim (r i) (q i)))) →
        ψ.Realize z := by
    rintro ψ ((⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩) | ⟨i, θ, rfl⟩)
    · exact ⟨i + 1, fun _ => ∅, fun z h₁ _ _ => Formula.realize_relabel.2 (h₁ i i.lt_succ_self)⟩
    · refine ⟨0, fun _ => ∅, fun z _ h₂ _ => ?_⟩
      rw [Formula.realize_relabel, Sum.comp_elim, hχ]
      exact h₂ i j hij
    · refine ⟨i + 1, Function.update (fun _ => ∅) i {θ}, fun z _ _ h₃ => ?_⟩
      rw [Formula.realize_iff, Formula.realize_relabel, Formula.realize_relabel]
      exact h₃ i i.lt_succ_self θ (by simp)
  obtain ⟨N, _, _, _, a, w, hw, hind⟩ := T.exists_indiscernible (β := α ⊕ (β ⊕ β)) Γ
    (fun s hs => by
      choose! n Θ hnΘ using hP
      obtain ⟨a, a', c, d, h₁, h₂, h₃⟩ :=
        hM.exists_rows_finset (s.sup n) fun i => s.biUnion fun ψ => Θ ψ i
      refine ⟨.of T M, Sum.elim a fun x => Sum.elim (a' x.1) (Sum.elim (c x.1) (d x.1)) x.2,
        fun ψ hψ => hnΘ ψ (hs hψ) _ (fun i hi => ?_) h₂ fun i hi θ hθ => ?_⟩
      · convert h₁ i (hi.trans_le (Finset.le_sup hψ)) using 1
        funext x
        rcases x with x | x <;> rfl
      · convert h₃ i (hi.trans_le (Finset.le_sup hψ)) θ
          (Finset.mem_biUnion.2 ⟨ψ, hψ, hθ⟩) using 2 <;>
        (funext x; rcases x with (x | x) | ⟨x, y | y⟩ <;> rfl))
    fun N a w h g hg => by
      obtain ⟨h₁, h₂, h₃⟩ := (hΓ _).1 h
      refine (hΓ _).2 ⟨fun i => ?_, fun i j hij => h₂ (g i) (g j) (hg hij), fun i => ?_⟩
      · convert h₁ (g i) using 1
        funext x
        rcases x with x | x <;> rfl
      · convert (h₃ (g i)).comp
          (Sum.map id (Prod.map (fun l : Fin i => (⟨g l, hg l.2⟩ : Fin (g i))) id)) using 1 <;>
        (funext x; rcases x with (x | x) | x <;> rfl)
  obtain ⟨h₁, h₂, h₃⟩ := (hΓ _).1 hw
  refine ⟨N, inferInstance, inferInstance, inferInstance, a, fun i x => w i (.inl x),
    fun i y => w i (.inr (.inl y)), fun i y => w i (.inr (.inr y)), fun i => ?_, h₂, fun i => ?_,
    fun n f f' hf hf' => ?_⟩
  · convert h₁ i using 1
    funext x
    rcases x with x | x <;> rfl
  · convert h₃ i using 1 <;> (funext x; rcases x with (x | x) | ⟨x, y | y⟩ <;> rfl)
  · convert (hind n f f' hf hf').comp (Sum.map id (Prod.map id .inr)) using 1 <;>
      (funext x; rcases x with x | ⟨x, y | y⟩ <;> rfl)

end FirstOrder.Language
