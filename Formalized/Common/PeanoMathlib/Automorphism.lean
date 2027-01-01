module

public import Formalized.Common.PeanoMathlib.Saturation
public import Formalized.Common.PeanoSegments
public import Mathlib.Algebra.Ring.Aut

/-!
# Automorphisms of countable recursively saturated models

* `PA.exists_ringAut_ne_one`: let `M` be a countable recursively saturated model of Peano
  arithmetic. For every finite subset `A` of `M` there is an automorphism of `M` that fixes all
  elements of `A` and is not the identity. In other words, the automorphism group is not discrete
  in the topology of pointwise convergence.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace PA

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- For every element `b` of a recursively saturated model there are two different elements `u` and
`u'` such that `⟪b, u⟫` and `⟪b, u'⟫` satisfy the same formulas with parameters up to some
nonstandard element. -/
theorem exists_ne_sameOver (hM : RecursivelySaturated ℒₒᵣ M) (b : M) :
    ∃ u u' e : M, u ≠ u' ∧ (∀ m : ℕ, (m : M) < e) ∧ SameOver (Set.Iic e) ⟪b, u⟫ ⟪b, u'⟫ := by
  have : Infinite M := Infinite.of_injective _ (Nat.cast_injective (R := M))
  obtain ⟨z, hz⟩ := exists_forall_of_recPred hM (P := fun m (v : Fin 2 → M) ↦
      π₁ (π₁ (v 0)) ≠ π₂ (π₁ (v 0)) ∧ (m : M) < π₂ (v 0) ∧ ∀ i ≤ π₂ (v 0),
        (M ⊧/![⟪v 1, π₁ (π₁ (v 0))⟫, i] (nthFormula 2 m) ↔
          M ⊧/![⟪v 1, π₂ (π₁ (v 0))⟫, i] (nthFormula 2 m)))
    (by show_definable) ![b] fun m ↦ by
      -- two elements satisfy the same of the first formulas with small standard parameters
      obtain ⟨u, u', hu, h⟩ := Finite.exists_ne_map_eq_of_infinite
        fun (u : M) (k : Fin (m + 1)) (i : Fin (m + 2)) ↦
          M ⊧/![⟪b, u⟫, ((i : ℕ) : M)] (nthFormula 2 k)
      refine ⟨⟪⟪u, u'⟫, ((m + 1 : ℕ) : M)⟫, fun m' hm' ↦ ⟨by simpa using hu, ?_, fun i hi ↦ ?_⟩⟩
      · simpa using (by exact_mod_cast Nat.lt_succ_of_le hm' : (m' : M) < ((m + 1 : ℕ) : M))
      · obtain ⟨j, rfl⟩ := eq_nat_of_le_nat (by simpa using hi : i ≤ ((m + 1 : ℕ) : M))
        have hj : j ≤ m + 1 := by exact_mod_cast (by simpa using hi : (j : M) ≤ (m : M) + 1)
        have key := congrFun (congrFun h ⟨m', Nat.lt_succ_of_le hm'⟩) ⟨j, Nat.lt_succ_of_le hj⟩
        simpa using key
  refine ⟨π₁ (π₁ z), π₂ (π₁ z), π₂ z, (hz 0).1, fun m => (hz m).2.1, fun φ i hi => ?_⟩
  have h := (hz (Encodable.encode φ)).2.2 i hi
  rwa [nthFormula_encode] at h

/-- An element that is larger than all natural numbers does not belong to the smallest initial
segment that is closed under exponentiation. -/
theorem notMem_expSegment_zero {e : M} (he : ∀ m : ℕ, (m : M) < e) : e ∉ expSegment (0 : M) := by
  rintro ⟨n, hn⟩
  have h₁ (l : ℕ) : ∃ l' : ℕ, Exp.exp (l : M) = l' := by
    induction l with
    | zero => exact ⟨1, by simp⟩
    | succ l ih =>
      obtain ⟨l', hl'⟩ := ih
      exact ⟨2 * l', by push_cast; rw [exp_succ, hl']⟩
  have h (n : ℕ) : ∃ l : ℕ, Exp.exp^[n] (0 : M) = l := by
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨l, hl⟩ := ih
      obtain ⟨l', hl'⟩ := h₁ l
      exact ⟨l', by rw [Function.iterate_succ_apply', hl, hl']⟩
  obtain ⟨l, hl⟩ := h n
  exact (he l).not_ge (hl ▸ hn)

/-- **Automorphisms.** Let `M` be a countable recursively saturated model of Peano arithmetic, and
let `A` be a finite subset of `M`. Then some automorphism of `M` that is not the identity fixes all
elements of `A`. -/
theorem exists_ringAut_ne_one (M : Type) [Model M] [Countable M] (hM : IsRecursivelySaturated M)
    (A : Finset M) : ∃ g : RingAut M, (∀ a ∈ A, g a = a) ∧ g ≠ 1 := by
  have := models_peano M
  replace hM := (isRecursivelySaturated_iff M).mp hM
  obtain ⟨b, hb⟩ := exists_code_tuple fun i : Fin A.card => ((A.equivFin.symm i : A) : M)
  obtain ⟨u, u', e, hu, he, h⟩ := exists_ne_sameOver hM b
  obtain ⟨g, hg, hgu⟩ := (isExpCut_expSegment (0 : M)).exists_stab hM (notMem_expSegment_zero he) h
  rw [aut_pair hg.1, pair_ext_iff] at hgu
  refine ⟨⟨g, hg.1.2, hg.1.1⟩, fun a ha => ?_, fun h₁ => hu ?_⟩
  · have := hb g hg.1 1 (aut M).one_mem hgu.1 (A.equivFin ⟨a, ha⟩)
    simpa using this
  · exact (congrArg (fun f : RingAut M => f u) h₁).symm.trans hgu.2

end PA
