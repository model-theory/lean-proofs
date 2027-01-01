module

public import Formalized.P0027.Calculus
public import Formalized.P0030.Comparison
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Metrizable.CompletelyMetrizable

/-!
# P0030: Scott sets that are `G_δ` sets

A family `X` of sets of natural numbers is a subset of the Cantor space, if sets are identified with
their characteristic functions. We show that the family of all sets is the only Scott set that is a
`G_δ` set, that is, an intersection of countably many open sets (`P0030.eq_univ_of_isGδ`).

Every Scott set `X` contains all finite sets, so it is dense in the Cantor space. Suppose that `X`
is a `G_δ` set and that `B` does not belong to `X`. Then the set of the symmetric differences of `B`
with the members of `X` is a dense `G_δ` set, too. By the theorem of Baire the two sets have a
common element `A`. So `A` and the symmetric difference of `A` and `B` belong to `X`, and hence so
does `B`, which is a contradiction.
-/

@[expose] public section

open Filter Topology

namespace P0030

variable {X : Set (Set ℕ)}

/-- Every Scott set contains all finite sets of natural numbers. -/
theorem IsScottSet.mem_of_finite (hX : IsScottSet X) {A : Set ℕ} (hA : A.Finite) : A ∈ X := by
  have h : PrimrecPred fun n : ℕ => n ∈ hA.toFinset.toList :=
    P0027.primrecRel_mem_list.comp Primrec.id (Primrec.const _)
  refine hX.mem_iff_compIn.2 ((hX.compIn h.decide.to_comp).of_eq fun n => ?_)
  simp

/-- As a subset of the Cantor space, every Scott set is dense. -/
theorem IsScottSet.dense (hX : IsScottSet X) : Dense (sequences X) := by
  intro f
  have h : Tendsto (fun (m k : ℕ) => f k && decide (k < m)) atTop (𝓝 f) := by
    refine tendsto_pi_nhds.2 fun k => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop k] with m hm
    simp [hm]
  refine mem_closure_of_tendsto h (.of_forall fun m => hX.mem_of_finite ?_)
  exact (Set.finite_lt_nat m).subset fun k hk => by simp at hk; exact hk.2

/-- **Scott sets that are `G_δ` sets.** If a Scott set is a `G_δ` set, as a subset of the Cantor
space, then it contains all sets of natural numbers. -/
theorem eq_univ_of_isGδ (hX : IsScottSet X) (h : IsGδ (sequences X)) : X = Set.univ := by
  obtain ⟨⟨-, hcompl, hunion⟩, -, -⟩ := isScottSet_iff.1 hX
  refine Set.eq_univ_of_forall fun B => ?_
  classical
  -- the symmetric difference with `B`
  let τ (f : ℕ → Bool) : ℕ → Bool := fun n => xor (f n) (decide (n ∈ B))
  have hτ : Continuous τ := continuous_pi fun n =>
    (continuous_of_discreteTopology (f := fun b : Bool => xor b (decide (n ∈ B)))).comp
      (continuous_apply n)
  have hτ' : Function.Involutive τ := fun f => by
    funext n
    simp [τ]
  have hdense : Dense (τ ⁻¹' sequences X) := by
    intro f
    rw [← Set.image_eq_preimage_of_inverse hτ'.leftInverse hτ'.rightInverse]
    exact image_closure_subset_closure_image hτ ⟨τ f, hX.dense _, hτ' f⟩
  obtain ⟨f, hf, hf'⟩ := (hX.dense.inter_of_Gδ h (h.preimage hτ) hdense).nonempty
  have hinter {A A' : Set ℕ} (hA : A ∈ X) (hA' : A' ∈ X) : A ∩ A' ∈ X := by
    have h1 := hcompl _ (hunion _ (hcompl _ hA) _ (hcompl _ hA'))
    rwa [Set.compl_union, compl_compl, compl_compl] at h1
  have h1 : {n | f n = true} ∈ X := hf
  have h2 : {n | τ f n = true} ∈ X := hf'
  have h3 := hunion _ (hinter h1 (hcompl _ h2)) _ (hinter h2 (hcompl _ h1))
  refine (congrArg (· ∈ X) (Set.ext fun n => ?_)).mp h3
  by_cases hn : n ∈ B <;> cases hfn : f n <;> simp [τ, hn, hfn]

end P0030
