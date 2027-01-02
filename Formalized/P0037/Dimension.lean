module

public import Formalized.P0037.Exchange

/-!
# Dimension by domination equivalence

We only assign a dimension to sets admitting a decomposition into mutually independent tuples
of weight one. Domination between these sets respects dimension and is reversible in equal
dimension. An independent pair has dimension the sum of its two dimensions.
-/

@[expose] public section

universe u v w

open FirstOrder FirstOrder.Language Cardinal Set

namespace P0037

variable {L : Language.{u, v}} {K : Type w} [L.Structure K] {κ : Cardinal.{w}}
  {A B C D E F X Y : Set K} {k m n r : ℕ}

variable (L κ) in
/-- A set has dimension `n` if it is domination equivalent to `n` independent weight-one
tuples. -/
def Dim (C : Set K) (n : ℕ) (X : Set K) : Prop :=
  ∃ Y, Frame L κ C n Y ∧ Same L C Y X

theorem Frame.dim (hx : Frame L κ C n X) : Dim L κ C n X :=
  ⟨_, hx, Same.refl _ _ _⟩

theorem Dim.empty (L : Language.{u, v}) {K : Type w} [L.Structure K] (κ : Cardinal.{w})
    (C : Set K) : Dim L κ C 0 ∅ :=
  Frame.dim .nil

theorem Dim.image (hx : Dim L κ C n X) {σ : K ≃[L] K} (hσ : σ.Fixes C) :
    Dim L κ C n (σ '' X) := by
  obtain ⟨Y, hy, he⟩ := hx
  exact ⟨_, hy.image hσ, he.image hσ⟩

variable [BigMonster L κ K] [RegularUncountable κ] [IsSimpleIn L K] [SmallerThan κ C]

include κ

/-- Dimension is monotone under domination. -/
theorem Dim.size_le (hx : Dim L κ C n X) (hy : Dim L κ C m Y)
    (h : L.Dominates C X Y) : m ≤ n := by
  obtain ⟨_, hx, he⟩ := hx
  obtain ⟨_, hy, hf⟩ := hy
  exact hx.size_le hy (he.forward.trans (h.trans hf.backward))

theorem Dim.reverse (hx : Dim L κ C n X) (hy : Dim L κ C n Y)
    (h : L.Dominates C X Y) : L.Dominates C Y X := by
  obtain ⟨_, hx, he⟩ := hx
  obtain ⟨_, hy, hf⟩ := hy
  have h' := hx.reverse hy (he.forward.trans (h.trans hf.backward))
  exact hf.backward.trans (h'.trans he.forward)

variable [SmallerThan κ X] [SmallerThan κ Y]

/-- Independent sets with decompositions have additive dimension. -/
theorem Dim.union (hx : Dim L κ C n X) (hy : Dim L κ C m Y) (hi : L.ForkIndep C X Y) :
    Dim L κ C (n + m) (X ∪ Y) := by
  obtain ⟨_, hx, he⟩ := hx
  obtain ⟨_, hy, hf⟩ := hy
  have := hx.finite.to_subtype
  have := hy.finite.to_subtype
  have h' := he.symm.indep hf.symm hi
  rw [Nat.add_comm]
  exact ⟨_, hx.union hy h', he.union hf h'⟩

/-- A set of finite dimension which dominates each of two independent sets of finite
dimension dominates their union. -/
theorem Dim.join (he : Dim L κ C r E) (hx : Dim L κ C n X) (hy : Dim L κ C m Y)
    (h : L.Dominates C E X) (h' : L.Dominates C E Y) (hi : L.ForkIndep C X Y) :
    L.Dominates C E (X ∪ Y) := by
  obtain ⟨_, he, hu⟩ := he
  obtain ⟨_, hx, hv⟩ := hx
  obtain ⟨_, hy, hw⟩ := hy
  have := hx.finite.to_subtype
  have := hy.finite.to_subtype
  have hxy := hv.symm.indep hw.symm hi
  have hd := he.join hx hy (hu.forward.trans (h.trans hv.backward))
    (hu.forward.trans (h'.trans hw.backward)) hxy
  exact hu.backward.trans (hd.trans (hv.union hw hxy).forward)

omit [SmallerThan κ Y] in
/-- Dimension is preserved by nonforking extension. -/
theorem Dim.extend [SmallerThan κ D] (hx : Dim L κ C n X) (hCD : C ⊆ D)
    (hi : L.ForkIndep C X D) : Dim L κ D n X := by
  obtain ⟨Y, hy, he⟩ := hx
  have := hy.finite.to_subtype
  have h' := he.backward _ hi
  exact ⟨_, hy.extend hCD h', he.forward.mono_base hCD h', he.backward.mono_base hCD hi⟩

omit [SmallerThan κ X] [SmallerThan κ Y] in
/-- A shared tuple of weight one saves one place in a spanning family. -/
theorem Frame.complete_shared (he : Frame L κ C r E) (hx : Dim L κ C n X)
    (ha : One L κ C A) (hea : L.Dominates C E A) (hxa : ¬ L.ForkIndep C X A) :
    ∃ k Z, k + 1 ≤ r + n ∧ Frame L κ C k Z ∧ E ⊆ Z ∧ L.Dominates C Z X := by
  have := ha.finite.to_subtype
  obtain ⟨Y, hy, hf⟩ := hx
  have := hy.finite.to_subtype
  obtain ⟨m, W, rfl, hw, h, hg⟩ := hy.exchange ha fun h => hxa (hf.forward _ h.symm)
  have := hw.finite.to_subtype
  obtain ⟨k, Z, hk, hz, hs, hd⟩ := he.complete hw
  have ha' : Frame L κ C 1 A := by
    simpa using (Pieces.cons ha trivial
      (show Frame L κ C 0 ∅ from .nil) (forkIndep_of_subset (empty_subset _) A).symm)
  have ha'' : L.Dominates C Z A := (Dominates.of_subset hs).trans hea
  exact ⟨k, Z, Nat.succ_le_succ hk, hz, hs,
    (hz.join ha' hw ha'' hd h).trans (hg.backward.trans hf.forward)⟩

end P0037
