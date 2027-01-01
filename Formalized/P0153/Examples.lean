module

public import Formalized.P0153.Uniform
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Set.Card
public import Mathlib.ModelTheory.Graph
import Mathlib.Data.Fintype.Pigeonhole

/-!
# P0153: checks of the definitions

The following three facts are not used in the proof. They test the definitions in
`Formalized.P0153.Defs`: there are monadically independent classes and monadically dependent
classes, and a type over `A` distinguishes the tuples of elements of `A`.

* The class of all finite graphs is monadically independent
  (`P0153.monadicallyIndependent_finiteGraphs`).
* The class of all sets without further structure is monadically dependent
  (`P0153.monadicallyDependent_sets`).
* Different `k`-tuples of elements of `A` have different types over `A`
  (`P0153.card_pow_le_encard_types`). So there are at least `#A ^ k` types of `k`-tuples over `A`,
  and the exponent `k` in `P0153.answer` is optimal if the structures in the class have unbounded
  size.
-/

@[expose] public section

universe u v w

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

namespace P0153

/-- The class of all finite graphs is monadically independent. -/
theorem monadicallyIndependent_finiteGraphs :
    MonadicallyIndependent {M : CategoryTheory.Bundled.{0} Language.graph.Structure |
      Finite M ∧ M ⊨ Theory.simpleGraph} := by
  obtain ⟨θ, hθ⟩ := Uniform.rel.{0, 0, 0} (L := Language.graph) (κ := Fin 0) Language.adj
    (id : Fin 2 → Fin 2)
  refine ⟨0, θ, fun m H => ?_⟩
  refine ⟨⟨Fin m, H.structure⟩, ⟨inferInstanceAs (Finite (Fin m)), ?_⟩, Fin.elim0,
    Function.Embedding.refl _, fun i j _ => ?_⟩
  · exact Language.simpleGraph_model H
  · rw [hθ, hθ]
    exact ⟨Or.inl, fun h => h.elim id fun h : H.Adj j i => h.symm⟩

/-- In a path with at least four vertices any two vertices have different neighbours among the other
vertices. -/
theorem exists_adj_not_iff {m : ℕ} (hm : 4 ≤ m) {i j : Fin m} (hij : i < j) :
    ∃ k, k ≠ i ∧ k ≠ j ∧
      ¬ ((SimpleGraph.pathGraph m).Adj i k ↔ (SimpleGraph.pathGraph m).Adj j k) := by
  have hij' : (i : ℕ) < j := hij
  by_cases hj : (j : ℕ) + 1 < m
  · refine ⟨⟨j + 1, hj⟩, ?_, ?_, ?_⟩ <;> simp [SimpleGraph.pathGraph_adj, Fin.ext_iff] <;> omega
  · by_cases hi : (i : ℕ) = 0
    · refine ⟨⟨1, by omega⟩, ?_, ?_, ?_⟩ <;> simp [SimpleGraph.pathGraph_adj, Fin.ext_iff] <;> omega
    · refine ⟨⟨i - 1, by omega⟩, ?_, ?_, ?_⟩ <;> simp [SimpleGraph.pathGraph_adj, Fin.ext_iff] <;>
        omega

/-- The class of all sets, that is, of all structures in the empty language, is monadically
dependent. Indeed, two elements with the same colours can be exchanged by an automorphism. So they
have the same neighbours among the other elements in every graph that a formula defines. This is not
true for any two vertices of a long path. -/
theorem monadicallyDependent_sets : MonadicallyDependent
    (Set.univ : Set (CategoryTheory.Bundled.{w} Language.empty.Structure)) := by
  classical
  rintro ⟨n, θ, h⟩
  obtain ⟨M, -, σ, f, hf⟩ := h (2 ^ n + 4) (SimpleGraph.pathGraph _)
  obtain ⟨i, j, hij, hσ⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun (i : Fin (2 ^ n + 4)) (c : Fin n) => f i ∈ σ c) (by simp)
  -- The transposition of `f i` and `f j` is an automorphism that respects the colours.
  have hmem (c : Fin n) (x : M) : Equiv.swap (f i) (f j) x ∈ σ c ↔ x ∈ σ c := by
    have hc : f i ∈ σ c ↔ f j ∈ σ c := iff_of_eq (congrFun hσ c)
    rw [Equiv.swap_apply_def]
    split_ifs with h₁ h₂
    · rw [h₁, hc]
    · rw [h₂, hc]
    · rfl
  have hswap (x : Fin 2 → M) : Evaluates θ σ (Equiv.swap (f i) (f j) ∘ x) ↔ Evaluates θ σ x := by
    let := coloursStructure σ
    let e : M ≃[Language.empty.sum (colours (Fin n))] M :=
      { Equiv.swap (f i) (f j) with
        map_fun' := by rintro _ (g | g) <;> exact isEmptyElim g
        map_rel' := by
          rintro _ (r | r) x
          · exact isEmptyElim r
          · cases r with
            | colour c => exact hmem c (x 0) }
    exact StrongHomClass.realize_formula e θ
  -- So `i` and `j` have the same neighbours among the other vertices.
  have key (k) (hki : k ≠ i) (hkj : k ≠ j) :
      (SimpleGraph.pathGraph (2 ^ n + 4)).Adj i k ↔ (SimpleGraph.pathGraph _).Adj j k := by
    have hk : Equiv.swap (f i) (f j) (f k) = f k :=
      Equiv.swap_apply_of_ne_of_ne (f.injective.ne hki) (f.injective.ne hkj)
    have h₁ : Equiv.swap (f i) (f j) ∘ ![f i, f k] = ![f j, f k] :=
      funext <| Fin.forall_fin_two.2 ⟨Equiv.swap_apply_left _ _, hk⟩
    have h₂ : Equiv.swap (f i) (f j) ∘ ![f k, f i] = ![f k, f j] :=
      funext <| Fin.forall_fin_two.2 ⟨hk, Equiv.swap_apply_left _ _⟩
    rw [hf i k hki.symm, hf j k hkj.symm, ← hswap ![f i, f k], ← hswap ![f k, f i], h₁, h₂]
  rcases lt_or_gt_of_ne hij with hij | hij
  · obtain ⟨k, hki, hkj, hk⟩ := exists_adj_not_iff (Nat.le_add_left 4 _) hij
    exact hk (key k hki hkj)
  · obtain ⟨k, hkj, hki, hk⟩ := exists_adj_not_iff (Nat.le_add_left 4 _) hij
    exact hk (key k hki hkj).symm

/-- Different `k`-tuples of elements of `A` have different types over `A`. So at least `#A ^ k`
types are realized by `k`-tuples. -/
theorem card_pow_le_encard_types {L : Language.{u, v}} {M : Type w} [L.Structure M] (k q : ℕ)
    (A : Finset M) :
    ((A.card ^ k : ℕ) : ℕ∞) ≤ (Set.range (typeOver (L := L) q A : (Fin k → M) → _)).encard := by
  classical
  have h : Set.InjOn (typeOver (L := L) q A : (Fin k → M) → _)
      (Fintype.piFinset fun _ : Fin k => A : Finset (Fin k → M)) := by
    intro b hb b' _ h
    funext i
    have hbi : b i ∈ A := Fintype.mem_piFinset.1 (Finset.mem_coe.1 hb) i
    have h1 : Term.equal (.var (.inr i)) (.var (.inl ⟨b i, hbi⟩)) ∈ typeOver (L := L) q A b :=
      ⟨by simp [Term.equal], Formula.realize_equal.2 rfl⟩
    rw [h] at h1
    exact (Formula.realize_equal.1 h1.2).symm
  calc ((A.card ^ k : ℕ) : ℕ∞)
      = ((Fintype.piFinset fun _ : Fin k => A : Finset (Fin k → M)) : Set (Fin k → M)).encard := by
        simp [Set.encard_coe_eq_coe_finsetCard]
    _ = _ := h.encard_image.symm
    _ ≤ _ := Set.encard_le_encard (Set.image_subset_range _ _)

end P0153
