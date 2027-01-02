module

public import Formalized.P0154.Clone
public import Formalized.P0154.Color
public import Formalized.Vendor.PaperLib.ModelTheory.RyllNardzewski

/-!
# Tests on blocks of the universal coloring

Each edge (i,j) has a separate block length. A block consists of distinct vertices.
The first family of tests places an arbitrary relation on the data of a list of blocks
with equal control. The second tests the control bits on (i,i), (j,j) and (i,j).

The relation symbols include the maps specifying the positions of the blocks within a
tuple of arguments. Thus all the tests are ordinary finitary first-order relations.
-/

@[expose] public section

namespace P0154

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
open Finset Function PaperLib.ModelTheory

noncomputable section

/-- Fix the universal countable example. -/
def q : Coloring ℕ := Coloring.exists_rich.choose

theorem rich : Coloring.Rich q := Coloring.exists_rich.choose_spec

/-- Ordered pairs, including the diagonal. -/
abbrev Edge := ℕ × ℕ

/-- Distinct edges have distinct positive block lengths. -/
def arity (e : Edge) := Nat.pair e.1 e.2 + 1

/-- The edge of a nonempty finite set of size n. -/
def edge (n : ℕ) : Edge := Nat.unpair (n - 1)

@[simp] theorem edge_arity (e : Edge) : edge (arity e) = e := by
  simp [edge, arity]

/-- An indexed block, before checking distinctness. -/
abbrev Block (e : Edge) (α : Type := ℕ) := Fin (arity e) → α

/-- The color of a block. -/
def paint {e : Edge} (x : Block e) := q (univ.image x)

/-- Every prescribed color is available on an injective block of each length. -/
theorem exists_block (e : Edge) (c : Color) :
    ∃ x : Block e, Injective x ∧ paint x = c := by
  obtain ⟨x, hx⟩ := rich.universal (fun _ : Finset (Fin (arity e)) => c)
  have : NeZero (arity e) := ⟨Nat.succ_ne_zero _⟩
  exact ⟨x, hx.1, (hx.2 univ univ_nonempty).symm⟩

/-- The edge shifts induced by a sequence of bits. -/
def twist (c : ℕ → Bool) (e : Edge) : Bool :=
  if e.1 = e.2 then c e.1 else c e.1 ^^ c e.2

/-- A list of blocks, all with equal control and data in the indicated relation. -/
def Rows {e : Edge} {m : ℕ} (R : Set (Fin m → Bool)) (t : Fin m → Block e) : Prop :=
  (∀ a, Injective (t a)) ∧
  (∀ a b, (paint (t a)).1 = (paint (t b)).1) ∧
  (fun a => (paint (t a)).2) ∈ R

/-- A triangle tests if the last control is determined by the given diagonal controls. -/
def Triangle (e : Edge) (x : Block (e.1, e.1)) (y : Block (e.2, e.2)) (z : Block e) :
    Prop :=
  Injective x ∧ Injective y ∧ Injective z ∧
    (paint z).1 = if e.1 = e.2 then (paint x).1 else (paint x).1 ^^ (paint y).1

/-- Symbols for both families, with positions in the tuple of arguments. -/
def lang : Language.{0, 0} where
  Functions _ := Empty
  Relations n :=
    (Σ e : Edge, Σ m : ℕ, Set (Fin m → Bool) × (Fin m → Block e (Fin n))) ⊕
    (Σ e : Edge, Block (e.1, e.1) (Fin n) × Block (e.2, e.2) (Fin n) × Block e (Fin n))

instance : lang.IsRelational := by intro n; exact inferInstanceAs (IsEmpty Empty)

instance : Countable lang.Symbols := by unfold Language.Symbols lang; dsimp; infer_instance

instance : lang.Structure ℕ where
  funMap := fun {_} r => isEmptyElim r
  RelMap := fun {_} r x => match r with
    | .inl ⟨_, _, R, j⟩ => Rows R (fun a => x ∘ j a)
    | .inr ⟨e, i, j, k⟩ => Triangle e (x ∘ i) (x ∘ j) (x ∘ k)

variable {k m : ℕ} {e : Edge}

/-- Application of an operation down a family of blocks. -/
def act (f : Inputs k → ℕ) (x : Fin k → Block e) : Block e :=
  fun j => f (fun i => x i j)

/-- Polymorphisms preserve list tests on independently chosen blocks. -/
theorem map_rows (f : Pol lang k) {R : Set (Fin m → Bool)}
    (x : Fin k → Fin m → Block e) (h : ∀ i, Rows R (x i)) :
    Rows R (fun a => act f.val (fun i => x i a)) := by
  let d := Fintype.equivFin (Fin m × Fin (arity e))
  let r : lang.Relations _ := .inl ⟨e, m, R, fun a j => d (a, j)⟩
  let t : Fin _ → Inputs k := fun z i => x i (d.symm z).1 (d.symm z).2
  have comp (a : Fin m) (j : Fin (arity e)) (i : Fin k) : t (d (a, j)) i = x i a j := by
    simp [t]
  have hp := f.property.2 r t (by
    intro i
    change Rows R (fun a j => t (d (a, j)) i)
    simpa only [comp] using h i)
  change Rows R (fun a j => f.val (t (d (a, j)))) at hp
  have eq (a : Fin m) (j : Fin (arity e)) : t (d (a, j)) = fun i => x i a j :=
    funext (comp a j)
  simpa only [eq] using! hp

/-- Polymorphisms preserve the triangle test on independently chosen blocks. -/
theorem map_triangle (f : Pol lang k) (e : Edge)
    (x : Fin k → Block (e.1, e.1)) (y : Fin k → Block (e.2, e.2)) (z : Fin k → Block e)
    (h : ∀ i, Triangle e (x i) (y i) (z i)) :
    Triangle e (act f.val x) (act f.val y) (act f.val z) := by
  let d := Fintype.equivFin
    (Fin (arity (e.1, e.1)) ⊕ Fin (arity (e.2, e.2)) ⊕ Fin (arity e))
  let r : lang.Relations _ := .inr ⟨e, fun a => d (.inl a), fun a => d (.inr (.inl a)),
    fun a => d (.inr (.inr a))⟩
  let t : Fin _ → Inputs k :=
    fun a i => Sum.elim (x i) (Sum.elim (y i) (z i)) (d.symm a)
  have hp := f.property.2 r t (by
    intro i
    change Triangle e (fun a => t (d (.inl a)) i) (fun a => t (d (.inr (.inl a))) i)
      (fun a => t (d (.inr (.inr a))) i)
    simpa [t] using h i)
  change Triangle e (fun a => f.val (t (d (.inl a))))
    (fun a => f.val (t (d (.inr (.inl a))))) (fun a => f.val (t (d (.inr (.inr a))))) at hp
  simpa [t] using! hp

theorem paint_auto (g : ℕ ≃ ℕ) (hg : Coloring.Embeds q q g) (x : Block e) :
    paint (g ∘ x) = paint x := by
  have : NeZero (arity e) := ⟨Nat.succ_ne_zero _⟩
  simpa [paint, image_image] using (hg.2 _ (univ_nonempty.image x)).symm

/-- Every permutation preserving the coloring is an automorphism of the reduct. -/
def auto (g : ℕ ≃ ℕ) (hg : Coloring.Embeds q q g) : ℕ ≃[lang] ℕ := by
  refine ⟨g, fun {_} r => isEmptyElim r, ?_⟩
  have inj {ι : Type} (x : ι → ℕ) : Injective (g ∘ x) ↔ Injective x :=
    ⟨fun h i j hij => h (congrArg g hij), fun h => g.injective.comp h⟩
  intro n r x
  rcases r with ⟨e, m, R, j⟩ | ⟨e, i, j, k⟩
  · change Rows R (fun a => g ∘ (x ∘ j a)) ↔ Rows R (fun a => x ∘ j a)
    simp only [Rows, inj, paint_auto g hg]
  · change Triangle e (g ∘ (x ∘ i)) (g ∘ (x ∘ j)) (g ∘ (x ∘ k)) ↔
      Triangle e (x ∘ i) (x ∘ j) (x ∘ k)
    simp only [Triangle, inj, paint_auto g hg]

/-- Each tuple orbit is determined by a finite amount of discrete information. -/
theorem oligomorphic : HasFinitelyManyOrbits lang ℕ := by
  intro n
  let profile (x : Fin n → ℕ) :=
    ((fun i j => decide (x i = x j)), (fun t : Finset (Fin n) => q (t.image x)))
  refine Finite.of_injective (fun a : Quotient (autOrbitSetoid lang ℕ (Fin n)) =>
    profile a.out) ?_
  intro a b h
  have he (i : Fin n) (_ : i ∈ univ) (j : Fin n) (_ : j ∈ univ) :
      a.out i = a.out j ↔ b.out i = b.out j := by
    simpa [profile] using congrArg (fun p => p.1 i j) h
  have hc (t : Finset (Fin n)) (_ : t ⊆ univ) (_ : t.Nonempty) :
      q (t.image a.out) = q (t.image b.out) := congrArg (fun p => p.2 t) h
  obtain ⟨g, hg, eq⟩ := rich.homogeneous univ a.out b.out he hc
  have hp : (autOrbitSetoid lang ℕ (Fin n)).r a.out b.out :=
    ⟨auto g hg, funext fun i => eq i (mem_univ i)⟩
  exact a.out_eq.symm.trans ((Quotient.sound hp).trans b.out_eq)

end

end P0154
