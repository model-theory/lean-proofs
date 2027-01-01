module

public import Formalized.Common.DefinableOver
public import PaperLib.ModelTheory.OMinimality.Closure.Selector

/-!
# Definable choice in o-minimal expansions of ordered fields

Let `R` be an o-minimal expansion of an ordered field. We define a map `pick` that assigns to every
subset `S` of `R` an element of `R`, and a map `pickTuple` that assigns to every set `S` of tuples a
tuple, with the following two properties.

* If `S` is not empty and definable, with arbitrary parameters, then `pick S ∈ S`
  (`pick_mem`, `pickTuple_mem`).
* If `(E x)` is a family of sets that is definable over `A`, then the function that maps `x` to the
  chosen point of `E x` is definable over `A` (`definableOver_pick`, `definableOver_pickTuple`).

This is definable choice. Since the chosen point depends only on the set `E x` and not on `x`, there
is also a definable system of representatives for every definable equivalence relation: choose a
point of every equivalence class.

For subsets of `R` the map is `FirstOrder.Language.midpointEndpointSelector` of the library
PaperLib. The coordinates of a tuple are chosen one after another. See L. van den Dries, *Tame
topology and o-minimal structures*, London Mathematical Society Lecture Note Series 248, Cambridge
University Press, 1998, Chapter 6, (1.1)–(1.3).
-/

@[expose] public section

open Set

universe u v w

namespace FirstOrder.Language

variable {R : Type w} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- An element of `S`, if the subset `S` of the line is not empty and definable. -/
noncomputable def pick (S : Set R) : R :=
  midpointEndpointSelector (fun z : R => ⟨z / 2, add_halves z⟩) 1 S

/-- An element of `S`, if the set `S` of tuples is not empty and definable. -/
noncomputable def pickTuple : ∀ {n : ℕ}, Set (Fin n → R) → Fin n → R
  | 0, _ => ![]
  | _ + 1, S => Matrix.vecCons (pick {y | ∃ v, Matrix.vecCons y v ∈ S})
      (pickTuple {v | Matrix.vecCons (pick {y | ∃ v, Matrix.vecCons y v ∈ S}) v ∈ S})

variable {L : Language.{u, v}} [L.IsOrdered] [L.Structure R] [L.OrderedStructure R]

/-- The point that is chosen from a nonempty definable subset of the line belongs to this set. -/
theorem pick_mem [L.IsOMinimal R] {S : Set R} (hS : L.IsDefinableSetOver (univ : Set R) S)
    (hne : S.Nonempty) : pick S ∈ S :=
  midpointEndpointSelector_mem _ one_pos (isDefinableSetOver_iff_definable₁.1 hS) hne

/-- The point that is chosen from a nonempty definable set of tuples belongs to this set. -/
theorem pickTuple_mem [L.IsOMinimal R] : ∀ {n : ℕ} {S : Set (Fin n → R)},
    L.IsDefinableSetOver (univ : Set R) S → S.Nonempty → pickTuple S ∈ S
  | 0, _, _, ⟨v, hv⟩ => by rwa [Subsingleton.elim (pickTuple _) v]
  | n + 1, S, hS, ⟨v, hv⟩ => by
    have hS' : L.DefinableOver (univ : Set R) fun v => v ∈ S := hS
    have h₁ : pick {y | ∃ v, Matrix.vecCons y v ∈ S} ∈ {y | ∃ v, Matrix.vecCons y v ∈ S} := by
      refine pick_mem (L := L) ?_ ⟨v 0, Fin.tail v, by rwa [Matrix.vecCons, Fin.cons_self_tail]⟩
      change L.DefinableOver (univ : Set R) fun y => ∃ v, Matrix.vecCons y v ∈ S
      fun_prop
    refine pickTuple_mem (S := {v | Matrix.vecCons _ v ∈ S}) ?_ h₁
    have h₂ : pick {y | ∃ v, Matrix.vecCons y v ∈ S} ∈ L.dcl R (univ : Set R) :=
      (L.dcl R).le_closure _ (mem_univ _)
    change L.DefinableOver (univ : Set R) fun v =>
      Matrix.vecCons (pick {y | ∃ v, Matrix.vecCons y v ∈ S}) v ∈ S
    fun_prop (disch := assumption)

variable [DefinableField L R] {X : Type*} [PlotSpace L R X] {A : Set R}

/-- **Definable choice** for families of subsets of the line. -/
@[fun_prop]
theorem definableOver_pick {E : X → Set R} (hE : L.DefinableOver A E) :
    L.DefinableOver A fun x => pick (E x) := by
  intro B hB ι _ p hp
  have h : L.DefinableOver B fun v : ι → R => E (p v) := fun C hC κ _ q hq =>
    hE C (hB.trans hC) κ _ (PlotSpace.isPlot_comp (PlotSpace.mono hC hp) hq)
  have h' : L.DefinableOver B fun w : ι ⊕ Fin 1 → R => w (.inr 0) ∈ E (p fun i => w (.inl i)) :=
    (DefinableOver.set_iff.1 h).comp (g := fun w : ι ⊕ Fin 1 → R =>
      (fun i => w (.inl i), w (.inr 0))) (by fun_prop)
  exact definableFun_midpointEndpointSelector DefinableField.add _
    (DefinableOver.mem_dcl .one) (definableOver_iff_definable.1 h')

/-- **Definable choice** for families of sets of tuples. -/
@[fun_prop]
theorem definableOver_pickTuple : ∀ {n : ℕ} {E : X → Set (Fin n → R)}, L.DefinableOver A E →
    L.DefinableOver A fun x => pickTuple (E x)
  | 0, _, _ => .vecEmpty
  | n + 1, E, hE => by
    have h : L.DefinableOver A fun x => pick {y | ∃ v, Matrix.vecCons y v ∈ E x} := by fun_prop
    exact h.vecCons (definableOver_pickTuple (by fun_prop))

/-- Definable choice for relations between elements of the line: if `P` is definable, then there is
a definable function `g` such that `P s (g s)` holds for all `s` for which `P s y` holds for
some `y`. -/
theorem exists_definableOver_forall [L.IsOMinimal R] {P : R → R → Prop}
    (hP : L.DefinableOver (univ : Set R) fun p : R × R => P p.1 p.2) :
    ∃ g : R → R, L.DefinableOver (univ : Set R) g ∧ ∀ s, (∃ y, P s y) → P s (g s) := by
  refine ⟨fun s => pick {y | P s y}, by fun_prop, fun s hs => ?_⟩
  exact pick_mem (S := {y | P s y}) ((DefinableOver.ofPred hP).isDefinableSetOver
    (.const ((L.dcl R).le_closure _ (mem_univ s)))) hs

end FirstOrder.Language
