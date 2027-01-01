module

public import Formalized.Common.CountablyCategorical.Reflection
public import Formalized.P0111.Copies
public import Formalized.P0111.Low
public import Formalized.P0111.Neighbours
public import Mathlib.ModelTheory.Graph
import Formalized.Common.Indiscernible
import Mathlib.Data.Finset.Sort

/-!
# P0111: the graph of the points

The points of a rich structure and the edges between them form a graph. Its complete theory in the
language of graphs is countably categorical (`P0111.Rich.categorical`) and simple
(`P0111.Rich.isSimple`), because automorphisms of the structure are automorphisms of the graph. By
`P0111.Rich.exists_indiscernible` there are, for arbitrarily large `k`, indiscernible sequences of
vertices such that any `k` of them have a common neighbour, but no `k + 1` do.
-/

@[expose] public section

namespace P0111

open Finset Str FirstOrder FirstOrder.Language

namespace Str

variable {Ω : Type*}

/-- The type of the points of a structure. -/
def Pt (S : Str Ω) : Type _ := {x : Ω // S.lev x = 0}

/-- The graph of the points of a structure. -/
def graph (S : Str Ω) : SimpleGraph S.Pt where
  Adj x y := S.R x.1 y.1
  symm := ⟨fun _ _ h => S.R_symm h⟩
  loopless := ⟨fun x h => S.R_irrefl x.1 h⟩

instance (S : Str Ω) : Language.graph.Structure S.Pt := S.graph.structure

/-- An automorphism of the structure as an automorphism of the graph of the points. -/
def equivOfMem {S : Str Ω} {D : Set Ω} {σ : Equiv.Perm Ω} (hσ : σ ∈ S.autFix D) :
    S.Pt ≃[Language.graph] S.Pt where
  toEquiv := σ.subtypeEquiv fun x => iff_of_eq (congrArg (· = 0) (hσ.1 x).symm)
  map_fun' f := f.elim
  map_rel' := by
    rintro _ ⟨⟩ x
    exact hσ.2.2.1 _ _

end Str

/-- The language of graphs has only one relation symbol. -/
instance : Countable (Σ n, Language.graph.Relations n) :=
  Function.Injective.countable (f := fun r : Σ n, Language.graph.Relations n => r.1) <| by
    rintro ⟨n, r⟩ ⟨m, s⟩ (rfl : n = m)
    rw [Subsingleton.elim r s]

variable {S : Str ℕ}

instance : Countable S.Pt := inferInstanceAs (Countable {x : ℕ // S.lev x = 0})

/-- There are infinitely many points. -/
theorem Rich.infinite_pt (hS : Rich S) : Infinite S.Pt := by
  obtain ⟨y, hy, h, -⟩ := hS.exists_sequence 0
  exact Infinite.of_injective (fun j => (⟨y j, h j⟩ : S.Pt)) fun i j e =>
    hy (congrArg Subtype.val e)

/-- The automorphism group of the graph has finitely many orbits on tuples. -/
theorem Rich.hasFinitelyManyOrbits (hS : Rich S) :
    PaperLib.ModelTheory.HasFinitelyManyOrbits Language.graph S.Pt := by
  intro n
  obtain ⟨T, hT, r, hr⟩ := hS.exists_finite_invariant (Fin n)
  refine Finite.of_injective (fun q : Quotient _ => r fun i => (q.out i).1) fun q q' h => ?_
  obtain ⟨σ, hσ, h'⟩ := hr _ _ (fun i => (q.out i).2) (fun i => (q'.out i).2) h
  rw [← q.out_eq, ← q'.out_eq]
  exact Quotient.sound ⟨equivOfMem hσ, funext fun i => Subtype.ext (h' i)⟩

/-- The complete theory of the graph of the points is countably categorical. -/
theorem Rich.categorical (hS : Rich S) :
    Cardinal.aleph0.{0}.Categorical (Language.graph.completeTheory S.Pt) :=
  have := hS.infinite_pt
  hS.hasFinitelyManyOrbits.categorical

/-- The complete theory of the graph of the points is simple. -/
theorem Rich.isSimple (hS : Rich S) : (Language.graph.completeTheory S.Pt).IsSimple := by
  have := hS.infinite_pt
  intro m n φ h
  -- the formula has the tree property in the graph itself
  obtain ⟨k, b, h₁, h₂⟩ :=
    CountablyCategorical.hasTreePropertyIn_of_hasTreeProperty hS.hasFinitelyManyOrbits h
  -- the relation that the formula defines on tuples of points of the structure
  let ψ : (Fin m → ℕ) → (Fin n → ℕ) → Prop := fun x y => ∃ (x' : Fin m → S.Pt) (y' : Fin n → S.Pt),
    (∀ i, (x' i).1 = x i) ∧ (∀ i, (y' i).1 = y i) ∧ φ.Realize (Sum.elim x' y')
  have hψ : ∀ (x : Fin m → S.Pt) (y : Fin n → S.Pt),
      ψ (fun i => (x i).1) (fun i => (y i).1) ↔ φ.Realize (Sum.elim x y) := by
    refine fun x y => ⟨?_, fun h => ⟨x, y, fun _ => rfl, fun _ => rfl, h⟩⟩
    rintro ⟨x', y', hx, hy, h⟩
    rwa [show x' = x from funext fun i => Subtype.ext (hx i),
      show y' = y from funext fun i => Subtype.ext (hy i)] at h
  refine hS.not_tree (φ := ψ) (k := k) (b := fun s i => (b s i).1) ?_ (fun s i => (b s i).2) ?_ ?_
  · rintro σ hσ x y ⟨x', y', hx, hy, h⟩
    refine ⟨equivOfMem hσ ∘ x', equivOfMem hσ ∘ y', fun i => congrArg σ (hx i),
      fun i => congrArg σ (hy i), ?_⟩
    rw [← Sum.comp_elim]
    exact ((equivOfMem hσ).sameType _ φ).1 h
  · rintro s I hI ⟨x, hx, h⟩
    exact h₁ s I hI ⟨fun i => ⟨x i, hx i⟩, fun i hi => (hψ (fun i => ⟨x i, hx i⟩) _).1 (h i hi)⟩
  · intro s
    obtain ⟨x, hx⟩ := h₂ s
    exact ⟨fun i => (x i).1, fun i => (x i).2, fun t hts ht => (hψ x _).2 (hx t hts ht)⟩

/-- For arbitrarily large `k` there is an indiscernible sequence of vertices such that any `k` of
them have a common neighbour, but no `k + 1` do. -/
theorem Rich.exists_indiscernible (hS : Rich S) (k₀ : ℕ) :
    ∃ k ≥ k₀, ∃ y : ℕ → S.Pt, Function.Injective y ∧
      Language.graph.IsIndiscernibleSeq ∅ (fun j (_ : Fin 1) => y j) ∧
      (∀ s : Finset ℕ, #s = k → ∃ x, ∀ j ∈ s, S.graph.Adj x (y j)) ∧
      ∀ s : Finset ℕ, #s = k + 1 → ¬ ∃ x, ∀ j ∈ s, S.graph.Adj x (y j) := by
  obtain ⟨y, hy, hlev, hconj, h₁, n, h₂⟩ := hS.exists_sequence k₀
  -- `P k` says that any `k` members of the sequence have a common neighbour
  let P : ℕ → Prop := fun k => ∀ s : Finset ℕ, #s = k → ∃ x, S.lev x = 0 ∧ ∀ j ∈ s, S.R x (y j)
  have hP₀ : P k₀ := by
    intro s hs
    obtain ⟨x, hx⟩ := h₁ s hs
    rcases s.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · exact ⟨y 0, hlev 0, by simp⟩
    · exact ⟨x, S.R_left (hx j hj), hx⟩
  have hP : ∀ k, P (k + 1) → P k := by
    intro k h s hs
    obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset s
    obtain ⟨x, hx, hxs⟩ := h (insert j s) (by rw [card_insert_of_notMem hj, hs])
    exact ⟨x, hx, fun i hi => hxs i (mem_insert_of_mem hi)⟩
  -- the largest `k` with this property
  obtain ⟨k, hk, hPk, hPk'⟩ : ∃ k ≥ k₀, P k ∧ ¬ P (k + 1) := by
    by_contra! h
    have h₃ : ∀ k ≥ k₀, P k := fun k hk => Nat.le_induction hP₀ h k hk
    have h₄ : ∀ m, P (n + m) → P n := fun m => Nat.rec id (fun m ih h => ih (hP _ h)) m
    obtain ⟨x, -, hx⟩ := h₄ k₀ (h₃ _ (Nat.le_add_left _ _)) (range n) (card_range n)
    exact h₂ _ (card_range n) ⟨x, hx⟩
  let y' : ℕ → S.Pt := fun j => ⟨y j, hlev j⟩
  refine ⟨k, hk, y', fun i j e => hy (congrArg Subtype.val e), ?_, fun s hs => ?_, ?_⟩
  · refine isIndiscernibleSeq_empty_iff.2 fun m f g hf hg => ?_
    obtain ⟨σ, hσ, h⟩ := hconj m f g hf hg
    have e : (fun x : Fin m × Fin 1 => y' (g x.1)) = equivOfMem hσ ∘ fun x => y' (f x.1) :=
      funext fun x => Subtype.ext (h x.1).symm
    rw [e]
    exact (equivOfMem hσ).sameType _
  · obtain ⟨x, hx, hxs⟩ := hPk s hs
    exact ⟨⟨x, hx⟩, hxs⟩
  · -- all sets with `k + 1` elements are conjugate
    rintro s hs ⟨x, hx⟩
    refine hPk' fun s' hs' => ?_
    obtain ⟨σ, hσ, h⟩ := hconj (k + 1) _ _ (s.orderEmbOfFin hs).strictMono
      (s'.orderEmbOfFin hs').strictMono
    refine ⟨σ x.1, (hσ.1 _).trans x.2, fun j hj => ?_⟩
    obtain ⟨i, rfl⟩ : j ∈ Set.range (s'.orderEmbOfFin hs') := by
      rwa [range_orderEmbOfFin]
    rw [← h i]
    exact (hσ.2.2.1 _ _).2 (hx _ (s.orderEmbOfFin_mem hs i))

end P0111
