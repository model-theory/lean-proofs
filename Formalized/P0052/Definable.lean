module

public import Formalized.Common.DefinableMap
public import Formalized.Common.Monster.Types
public import Formalized.Common.SaturatedDefinable
public import Formalized.P0052.Defs

/-!
# P0052: definable families of balls

This file prepares the model-theoretic part of the proof. It contains some more closure properties
of definable maps, a version of the compactness theorem for definable conditions, and the following
definitions.

* `P0052.balls`: the nonempty members of a family of sets.
* `P0052.familyOf`: the family of sets that is given by a condition `E` on the index `e` and a
  relation `χ`. It depends on two parameters `u` and `a`.
* `P0052.HasUniformBalls`: for every definable family `Y` of subsets of the structure `M` there are
  a definable family of balls and a number `n` such that every member of `Y` is the sum modulo two
  of at most `n` balls.
-/

@[expose] public section

open Set Cardinal

namespace FirstOrder.Language

universe u v w

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {X : Type*} [DefinableSpace L M X]

namespace DefinableMap

variable {f g : X → Set M}

@[fun_prop]
theorem subset (hf : L.DefinableMap M f) (hg : L.DefinableMap M g) :
    L.DefinableMap M fun x => f x ⊆ g x := by
  simp only [Set.subset_def]
  fun_prop

@[fun_prop]
theorem ssubset (hf : L.DefinableMap M f) (hg : L.DefinableMap M g) :
    L.DefinableMap M fun x => f x ⊂ g x := by
  simp only [ssubset_iff_subset_not_subset]
  fun_prop

@[fun_prop]
theorem set_eq (hf : L.DefinableMap M f) (hg : L.DefinableMap M g) :
    L.DefinableMap M fun x => f x = g x := by
  simp only [Set.ext_iff]
  fun_prop

@[fun_prop]
theorem set_nonempty (hf : L.DefinableMap M f) : L.DefinableMap M fun x => (f x).Nonempty := by
  simp only [Set.Nonempty]
  fun_prop

@[fun_prop]
theorem disjoint (hf : L.DefinableMap M f) (hg : L.DefinableMap M g) :
    L.DefinableMap M fun x => Disjoint (f x) (g x) := by
  simp only [Set.disjoint_left]
  fun_prop

@[fun_prop]
theorem sumElim {I J : Type*} {Y : Type*} [DefinableSpace L M Y] {f : X → I → Y} {g : X → J → Y}
    (hf : L.DefinableMap M f) (hg : L.DefinableMap M g) :
    L.DefinableMap M fun x => (Sum.elim (f x) (g x) : I ⊕ J → Y) :=
  pi (Sum.rec (fun i => (apply i).comp hf) fun j => (apply j).comp hg)

/-- The condition that a tuple satisfies a formula without parameters is definable. -/
@[fun_prop]
theorem realize {ι : Type} [Finite ι] (φ : L.Formula ι) {f : X → ι → M} (hf : L.DefinableMap M f) :
    L.DefinableMap M fun x => φ.Realize (f x) :=
  comp (f := fun v : ι → M => φ.Realize v) (definableMap_iff_definable.2
    ((empty_definable_iff.2 ⟨φ, rfl⟩).mono (empty_subset _))) hf

/-- Any truth function of finitely many definable conditions is definable. -/
theorem truthFunction {ι : Type*} [Finite ι] {P : ι → X → Prop}
    (hP : ∀ i, L.DefinableMap M (P i)) (F : (ι → Prop) → Prop) :
    L.DefinableMap M fun x => F fun i => P i x := by
  have : L.DefinableMap M
      (fun x => ∃ s : {s : ι → Prop // F s}, ∀ i, (P i x ↔ (s : ι → Prop) i)) := by
    fun_prop
  convert this using 2 with x
  refine ⟨fun h => ⟨⟨_, h⟩, fun _ => Iff.rfl⟩, fun ⟨s, hs⟩ => ?_⟩
  rw [show (fun i => P i x) = s from funext fun i => propext (hs i)]
  exact s.2

/-- A definable condition on finite tuples needs only finitely many parameters. It is preserved by
the automorphisms that fix these parameters. -/
theorem exists_finite_definable {ι : Type} [Finite ι] {P : (ι → M) → Prop}
    (hP : L.DefinableMap M P) :
    ∃ A : Set M, A.Finite ∧ A.Definable L {x | P x} := by
  obtain ⟨A, -, hA⟩ := definable_iff_finitely_definable.1 (definableMap_iff_definable.1 hP)
  exact ⟨A, A.finite_toSet, hA⟩

end DefinableMap

/-- **Compactness.** If every tuple satisfies one of fewer than `κ` definable conditions, then
finitely many of these conditions are enough. -/
theorem IsSaturated.exists_finset_forall_exists {κ : Cardinal.{w}} (hM : L.IsSaturated κ M)
    (hκ : ℵ₀ ≤ κ) {γ : Type w} (hγ : #γ < κ) {ι : Type} [Finite ι] {P : γ → (ι → M) → Prop}
    (hP : ∀ k, L.DefinableMap M (P k)) (h : ∀ x, ∃ k, P k x) :
    ∃ s : Finset γ, ∀ x, ∃ k ∈ s, P k x := by
  by_contra! hcon
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨x, hx⟩ := hM.exists_forall_mem hκ hγ (S := fun k => {x : Fin n → M | ¬ P k (x ∘ e)})
    (fun k => definableMap_iff_definable.1
      ((hP k).comp (g := fun (x : Fin n → M) => x ∘ e) (by unfold Function.comp; fun_prop)).not)
    fun s => by
      obtain ⟨x, hx⟩ := hcon s
      refine ⟨x ∘ e.symm, fun k hk => ?_⟩
      have : (x ∘ e.symm) ∘ e = x := by ext i; simp
      simpa [this] using hx k hk
  obtain ⟨k, hk⟩ := h (x ∘ e)
  exact hx k hk

end FirstOrder.Language

namespace P0052

open FirstOrder

universe u v w

/-- The set of all nonempty members of the family `δ`. -/
def balls {C X : Type*} (δ : C → Set X) : Set (Set X) := {B | B.Nonempty ∧ ∃ c, δ c = B}

/-- The family of the sets `{i | χ i e u a}` for all `e` with `E e u a`. -/
def familyOf {I V U A : Type*} (E : V → U → A → Prop) (χ : I → V → U → A → Prop) (u : U) (a : A) :
    Set (Set I) := {Z | ∃ e, E e u a ∧ {i | χ i e u a} = Z}

theorem mem_balls {C X : Type*} {δ : C → Set X} {c : C} : δ c ∈ balls δ ↔ (δ c).Nonempty :=
  ⟨fun h => h.1, fun h => ⟨h, c, rfl⟩⟩

/-- For finitely many definable families `Y i` of subsets of the structure `M` there are a definable
family `δ` whose nonempty members form a family of balls, and a number `n`, such that every set
`Y i v` is the sum modulo two of at most `n` balls. -/
def HasUniformBalls (L : FirstOrder.Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  ∀ {ι α : Type} [Finite ι] [Finite α] (Y : ι → (α → M) → Set M), (∀ i, L.DefinableMap M (Y i)) →
    ∃ (K : Type) (_ : Finite K) (δ : (K → M) → Set M) (n : ℕ), L.DefinableMap M δ ∧
      IsBallFamily (balls δ) ∧ ∀ i v, ∃ R : Finset (Set M), (R : Set (Set M)) ⊆ balls δ ∧
        oddSet R = Y i v ∧ R.card ≤ n

end P0052
