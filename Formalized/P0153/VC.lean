module

public import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Combinatorics.SetFamily.Shatter

/-!
# The VC-dimension of a relation

A relation `R` between a set `X` and a set `Y` is regarded as a family of subsets of `Y`: every
`x : X` gives the set `{y | R x y}`. In the applications, `R` is defined by a formula with two
tuples of variables. A sequence of points of `Y` is *shattered* if every set of its members is cut
out by one of the sets of the family, and the *VC-dimension* is the largest number of points that
are shattered. This file contains the elementary facts on this number.

* `P0153.Shatters R y`: the sequence `y` is shattered.
* `P0153.VCDimLE R d`: the VC-dimension is at most `d`. This means that no `d + 1` points are
  shattered.
* `P0153.VCDimLE.not_iff`: the VC-dimension does not grow if every set of the family is replaced by
  its symmetric difference with a fixed set.
* `P0153.VCDimLE.flip`: if the VC-dimension is at most `d`, then the VC-dimension of the dual
  family, which consists of the sets `{x | R x y}` for `y : Y`, is less than `2 ^ (d + 1)`.
* `P0153.VCDimLE.ncard_traces`: the lemma of Sauer and Shelah. If the VC-dimension is at most `d`,
  then the sets of the family have at most `(n + 1) ^ d` different traces on `n` points.

Mathlib has the VC-dimension of a finite family of finite sets, `Finset.vcDim`, and the lemma of
Sauer and Shelah for such families. Here `X` and `Y` can be infinite. For this reason the notion is
defined again, and the lemma is derived from the one in Mathlib.
-/

@[expose] public section

namespace P0153

/-- The family `y` of points is shattered by the relation `R`: every set of indices is cut out by
some `x`. -/
def Shatters {X Y ι : Type*} (R : X → Y → Prop) (y : ι → Y) : Prop :=
  ∀ s : Set ι, ∃ x, ∀ i, R x (y i) ↔ i ∈ s

/-- The VC-dimension of the sets `{y | R x y}` is at most `d`. -/
def VCDimLE {X Y : Type*} (R : X → Y → Prop) (d : ℕ) : Prop :=
  ∀ y : Fin (d + 1) → Y, ¬ Shatters R y

variable {X X' Y Y' ι κ : Type*} {R : X → Y → Prop} {d e : ℕ}

/-- A subfamily of a shattered family of points is shattered. -/
theorem Shatters.comp {y : ι → Y} (h : Shatters R y) (f : κ ↪ ι) : Shatters R (y ∘ f) := fun s => by
  obtain ⟨x, hx⟩ := h (f '' s)
  exact ⟨x, fun i => (hx (f i)).trans f.injective.mem_set_image⟩

/-- If the VC-dimension is at most `d`, then no family of more than `d` points is shattered. -/
theorem VCDimLE.not_shatters (h : VCDimLE R d) [Fintype ι] (hι : d < Fintype.card ι) (y : ι → Y) :
    ¬ Shatters R y := fun hy => by
  obtain ⟨f⟩ : Nonempty (Fin (d + 1) ↪ ι) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hι)
  exact h _ (hy.comp f)

/-- A bound of the VC-dimension can be replaced by a larger number. -/
theorem VCDimLE.mono (h : VCDimLE R d) (hde : d ≤ e) : VCDimLE R e := fun y =>
  h.not_shatters (by simpa using Nat.lt_succ_of_le hde) y

/-- The VC-dimension does not grow if we substitute functions into the relation. In particular, it
does not grow if we take fewer sets, or the traces of the sets on a subset. -/
theorem VCDimLE.comp (h : VCDimLE R d) (f : X' → X) (g : Y' → Y) :
    VCDimLE (fun x y => R (f x) (g y)) d := fun y hy =>
  h (g ∘ y) fun s => (hy s).imp' f fun _ hx => hx

/-- The symmetric differences of the sets of the family with a fixed set `S` have no larger
VC-dimension. -/
theorem VCDimLE.not_iff (h : VCDimLE R d) (S : Set Y) :
    VCDimLE (fun x y => ¬ (R x y ↔ y ∈ S)) d := fun y hy => h y fun t => by
  obtain ⟨x, hx⟩ := hy {i | ¬ (i ∈ t ↔ y i ∈ S)}
  refine ⟨x, fun i => ?_⟩
  have := hx i
  rw [Set.mem_ofPred_eq] at this
  tauto

/-- The **dual family** has VC-dimension less than `2 ^ (d + 1)`. If the elements `x p` are
shattered, where `p` runs through all functions from `Fin (d + 1)` to `Bool`, then for every `j`
there is a point `y j` that belongs exactly to the sets of the `x p` with `p j = true`, and these
`d + 1` points are shattered. -/
theorem VCDimLE.flip (h : VCDimLE R d) : VCDimLE (fun y x => R x y) (2 ^ (d + 1) - 1) := by
  classical
  intro x hx
  have f : (Fin (d + 1) → Bool) ≃ Fin (2 ^ (d + 1) - 1 + 1) :=
    Fintype.equivOfCardEq (by simp [Nat.sub_add_cancel Nat.one_le_two_pow])
  choose y hy using fun j : Fin (d + 1) => hx.comp f.toEmbedding {p | p j = true}
  exact h y fun s => ⟨x (f fun j => decide (j ∈ s)), fun j => by
    simpa using hy j fun j => decide (j ∈ s)⟩

/-- **Lemma of Sauer and Shelah.** If the VC-dimension is at most `d`, then the sets of the family
have at most `(n + 1) ^ d` different traces on `n` points. -/
theorem VCDimLE.ncard_traces (h : VCDimLE R d) [Fintype ι] (y : ι → Y) :
    (Set.range fun x => {i | R x (y i)}).ncard ≤ (Fintype.card ι + 1) ^ d := by
  classical
  let 𝒜 : Finset (Finset ι) := Finset.univ.filter fun t => ∃ x, ∀ i, i ∈ t ↔ R x (y i)
  have h𝒜 : 𝒜.vcDim ≤ d := by
    refine Finset.vcDim_le_iff.2 fun t ht => ?_
    by_contra hlt
    refine h.not_shatters (ι := t) (by simpa using hlt) (fun i => y i) fun s => ?_
    obtain ⟨u, hu, hut⟩ := @ht (s.toFinset.map (Function.Embedding.subtype _))
      (Finset.map_subtype_subset _)
    obtain ⟨x, hx⟩ := (Finset.mem_filter.1 hu).2
    refine ⟨x, fun i => ?_⟩
    have := congrArg ((i : ι) ∈ ·) hut
    simpa [← hx] using this
  calc
    _ ≤ (𝒜 : Set (Finset ι)).ncard := by
      refine Set.ncard_le_ncard_of_injOn (fun s => s.toFinset) ?_ (fun s _ t _ => by simp)
        𝒜.finite_toSet
      rintro _ ⟨x, rfl⟩
      simpa [𝒜] using ⟨x, fun _ => Iff.rfl⟩
    _ = 𝒜.card := Set.ncard_coe_finset _
    _ ≤ 𝒜.shatterer.card := Finset.card_le_card_shatterer 𝒜
    _ ≤ ∑ k ∈ Finset.Iic 𝒜.vcDim, (Fintype.card ι).choose k := Finset.card_shatterer_le_sum_vcDim
    _ ≤ ∑ k ∈ Finset.range (d + 1), (Fintype.card ι).choose k :=
      Finset.sum_le_sum_of_subset fun k hk =>
        Finset.mem_range_succ_iff.2 ((Finset.mem_Iic.1 hk).trans h𝒜)
    _ ≤ ∑ k ∈ Finset.range (d + 1), Fintype.card ι ^ k * 1 ^ (d - k) * d.choose k := by
      refine Finset.sum_le_sum fun k hk => ?_
      rw [one_pow, mul_one]
      exact (Nat.choose_le_pow _ _).trans
        (Nat.le_mul_of_pos_right _ (Nat.choose_pos (Finset.mem_range_succ_iff.1 hk)))
    _ = _ := (add_pow _ _ _).symm

end P0153
