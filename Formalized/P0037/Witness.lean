module

public import Formalized.P0037.Refinement

/-!
# Longest families witnessing weight

Choose a family witnessing the weight and then enlarge the base to make the type of the
family maximal under forking extension. Throughout the enlargement the original tuple stays
independent from the base and the family remains independent.
-/

@[expose] public section

universe u v w

open FirstOrder FirstOrder.Language Cardinal Set

namespace P0037

variable {L : Language.{u, v}} {K : Type w} [L.Structure K] {κ : Cardinal.{w}}
  {A B C D E X : Set K} {m n : ℕ} {b : Fin n → Set K}

variable (L) in
/-- A family witnessing preweight at least `n`. -/
structure Witness (C X : Set K) {n : ℕ} (b : Fin n → Set K) : Prop where
  finite : ∀ i, (b i).Finite
  indep : L.IndepFam C b
  dep : ∀ i, ¬ L.ForkIndep C X (b i)

variable (L κ) in
/-- Weight at most `n`. -/
def WeightLE (C X : Set K) (n : ℕ) : Prop :=
  ∀ D : Set K, SmallerThan κ D → C ⊆ D → L.ForkIndep C X D →
    ∀ m : ℕ, ∀ b : Fin m → Set K, Witness L D X b → m ≤ n

theorem Witness.finite_union (hb : Witness L C X b) : (⋃ i, b i).Finite :=
  finite_iUnion hb.finite

variable [BigMonster L κ K] [RegularUncountable κ] [IsSimpleIn L K] [SmallerThan κ C]
  [SmallerThan κ X]

include κ

/-- Passing to a nonforking extension cannot increase the weight. -/
theorem WeightLE.extend [SmallerThan κ D] (hw : WeightLE L κ C X n) (hCD : C ⊆ D)
    (hi : L.ForkIndep C X D) : WeightLE L κ D X n := by
  intro E hE hDE h
  exact hw E hE (hCD.trans hDE) (by indep only [hi, h, hCD, hDE])

theorem Witness.extend [SmallerThan κ D] (hb : Witness L C X b) (hCD : C ⊆ D)
    (hi : L.ForkIndep C X D) (hind : L.IndepFam D b) : Witness L D X b := by
  refine ⟨hb.finite, hind, fun i h => hb.dep i ?_⟩
  have := (hb.finite i).to_subtype
  indep only [hi, h, hCD]

theorem WeightLE.bound (hw : WeightLE L κ C X n) (hb : Witness L C X b) :
    ∀ A : Set K, A.Finite → L.ForkIndep C A (⋃ i, b i) → L.ForkIndep C X A := by
  intro A hf hi
  have := hf.to_subtype
  have (i : Fin n) := (hb.finite i).to_subtype
  by_contra h
  have h' : Witness L C X (fun i : Fin (n + 1) => (finSuccEquiv n i).elim A b) := by
    refine ⟨fun i => ?_, (hb.indep.option hi).comp_injective (finSuccEquiv n).injective,
      fun i => ?_⟩
    · cases finSuccEquiv n i with
      | none => exact hf
      | some j => exact hb.finite j
    · cases finSuccEquiv n i with
      | none => exact h
      | some j => exact hb.dep j
  exact (Nat.not_succ_le_self n) (hw C inferInstance Subset.rfl
    (forkIndep_of_subset Subset.rfl X).symm (n + 1) _ h')

/-- Any longest family witnessing weight dominates the original tuple. -/
theorem WeightLE.dominates (hw : WeightLE L κ C X n) (hb : Witness L C X b) :
    L.Dominates C (⋃ i, b i) X := by
  have := hb.finite_union.to_subtype
  intro A hi
  refine .of_forall_finite_right fun A₀ hs hf => ?_
  have := hf.to_subtype
  exact hw.bound hb A₀ hf (ForkIndep.symm (hi.mono_right hs))

/-- Some nonforking extension realizes the full finite weight as preweight. -/
theorem FiniteWeight.longest (hw : FiniteWeight L κ C X) :
    ∃ (D : Set K) (n : ℕ) (b : Fin n → Set K), SmallerThan κ D ∧ C ⊆ D ∧
      L.ForkIndep C X D ∧ WeightLE L κ D X n ∧ Witness L D X b := by
  classical
  obtain ⟨d, hd⟩ := hw
  let P (n : ℕ) := ∃ (D : Set K) (b : Fin n → Set K),
    SmallerThan κ D ∧ C ⊆ D ∧ L.ForkIndep C X D ∧ Witness L D X b
  have hp : P 0 := by
    refine ⟨C, Fin.elim0, inferInstance, Subset.rfl, (forkIndep_of_subset Subset.rfl X).symm,
      (fun i => i.elim0), ?_, (fun i => i.elim0)⟩
    intro s t _
    exact forkIndep_of_subset (by simp) _
  obtain ⟨D, b, hD, hs, hi, hb⟩ := Nat.findGreatest_spec (Nat.zero_le d) hp
  refine ⟨D, _, b, hD, hs, hi, WeightLE.extend ?_ hs hi, hb⟩
  intro E hE he hj m a ha
  exact Nat.le_findGreatest (hd E hE he hj m a ha.finite ha.indep ha.dep)
    ⟨E, a, hE, he, hj, ha⟩

variable (L κ) in
/-- No admissible enlargement of the base makes the tuple of witnesses fork. -/
def Refined (C X : Set K) {n : ℕ} (b : Fin n → Set K) : Prop :=
  ∀ D : Set K, SmallerThan κ D → C ⊆ D → L.ForkIndep C X D →
    L.IndepFam D b → L.ForkIndep C (⋃ i, b i) D

/-- Make the tuple of witnesses maximal under forking extension of its type. -/
theorem Witness.refine [Nonempty K] (hb : Witness L C X b) :
    ∃ D : Set K, SmallerThan κ D ∧ C ⊆ D ∧ L.ForkIndep C X D ∧
      Witness L D X b ∧ Refined L κ D X b := by
  let P (D : Set K) :=
    SmallerThan κ D ∧ C ⊆ D ∧ L.ForkIndep C X D ∧ L.IndepFam D b
  have hp : P C :=
    ⟨inferInstance, Subset.rfl, (forkIndep_of_subset Subset.rfl X).symm, hb.indep⟩
  obtain ⟨D, ⟨hD, hs, hi, hd⟩, hm⟩ := maximal_base (L := L) hb.finite_union P ⟨C, hp⟩
    (fun _ h => h.1) fun I hI U hu hdir hsm => by
      refine ⟨hsm, ((hu (Classical.arbitrary I)).2.1).trans (subset_iUnion _ _),
        .iUnion_right hdir (fun i => (hu i).2.2.1), ?_⟩
      intro s t hst
      exact indep_iUnion_base hdir fun i => (hu i).2.2.2 s t hst
  refine ⟨D, hD, hs, hi, hb.extend hs hi hd, fun E hE he hj hind => ?_⟩
  exact hm E ⟨hE, hs.trans he, by indep only [hi, hj, hs, he], hind⟩ he

end P0037
