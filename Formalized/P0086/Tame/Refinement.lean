module

public import PaperLib.RingTheory.Valuation.GaloisDefect

/-!
# P0086: sums of local degrees and refinements of valuations

Let `L` be a finite extension of `K`, let `s` be a finite set of valuation rings of `L` that lie
over the same valuation ring of `K`, and assume that every element `B` of `s` is contained in a
valuation ring `c B`. Then the sum of the numbers `e(B) * f(B)` over `s` is at most the sum of these
numbers for the different rings `c B`
(`ValuationSubring.sum_le_sum_image_of_le`). So the generalized stability theorem for a valuation
follows from the theorem for a finer valuation.
-/

@[expose] public section

open IsLocalRing Module

namespace ValuationSubring

universe u v

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]

/-- The product of the ramification index and the residue degree. -/
noncomputable def localDegree (K : Type u) [Field K] {L : Type v} [Field L] [Algebra K L]
    (B : ValuationSubring L) : ℕ := B.ramificationIndexOver K * B.residueDegreeOver K

/-- **Refinements in one valuation ring.** The finite set `s` consists of valuation rings in `W`
that lie over the same valuation ring of `K`. -/
theorem sum_localDegree_le_of_forall_le [FiniteDimensional K L] {W : ValuationSubring L}
    {s : Finset (ValuationSubring L)} (hW : ∀ B ∈ s, B ≤ W)
    (hs : ∀ B ∈ s, ∀ B' ∈ s, B.comap (algebraMap K L) = B'.comap (algebraMap K L)) :
    ∑ B ∈ s, B.localDegree K ≤ W.localDegree K := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨B₀, hB₀⟩
  · rw [Finset.sum_empty]
    exact Nat.zero_le _
  let φ (B : s) : ValuationSubring (ResidueField W) := W.mapResidue B (hW B B.2)
  have hφ : Function.Injective φ := fun B B' h => by
    refine Subtype.ext ?_
    have h1 := congrArg W.comapResidue h
    rwa [comapResidue_mapResidue, comapResidue_mapResidue] at h1
  have : FiniteDimensional (ResidueField (W.comap (algebraMap K L))) (ResidueField W) :=
    finiteDimensional_residueField _ _
  have h1 := sum_ramificationIndexOver_mul_residueDegreeOver_le_finrank
    (K := ResidueField (W.comap (algebraMap K L))) (L := ResidueField W)
    ((φ ⟨B₀, hB₀⟩).comap (algebraMap _ _)) (Finset.univ.image φ) fun B hB => by
      obtain ⟨⟨B, hB'⟩, -, rfl⟩ := Finset.mem_image.1 hB
      have h2 := comap_mapResidue_eq (K := K) (hW B hB')
      have h3 := comap_mapResidue_eq (K := K) (hW B₀ hB₀)
      refine mem_extensions_iff.2 (h2.trans (Eq.trans ?_ h3.symm))
      have h4 : ∀ {A C C' : ValuationSubring K} (_ : C = C') (h : C ≤ A) (h' : C' ≤ A),
          A.mapResidue C h = A.mapResidue C' h' := by
        rintro A C _ rfl _ _
        rfl
      exact h4 (hs B hB' B₀ hB₀) _ _
  rw [Finset.sum_image fun B _ B' _ h => hφ h] at h1
  calc ∑ B ∈ s, B.localDegree K = ∑ B : s, (B : ValuationSubring L).localDegree K :=
        (Finset.sum_coe_sort s _).symm
    _ = W.ramificationIndexOver K * ∑ B : s, (φ B).ramificationIndexOver
          (ResidueField (W.comap (algebraMap K L))) * (φ B).residueDegreeOver
          (ResidueField (W.comap (algebraMap K L))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun B _ => ?_
        rw [localDegree, ramificationIndexOver_eq_mul_mapResidue (hW B B.2),
          ← residueDegreeOver_mapResidue_eq (hW B B.2), mul_assoc]
    _ ≤ W.localDegree K := by
        rw [localDegree, residueDegreeOver_def K W]
        exact Nat.mul_le_mul_left _ h1

/-- **Coarsening.** The sum of the local degrees does not decrease if the valuation rings are
replaced by bigger ones. -/
theorem sum_le_sum_image_of_le [FiniteDimensional K L] [DecidableEq (ValuationSubring L)]
    {s : Finset (ValuationSubring L)} {c : ValuationSubring L → ValuationSubring L}
    (hc : ∀ B ∈ s, B ≤ c B)
    (hs : ∀ B ∈ s, ∀ B' ∈ s, B.comap (algebraMap K L) = B'.comap (algebraMap K L)) :
    ∑ B ∈ s, B.localDegree K ≤ ∑ W ∈ s.image c, W.localDegree K := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := c) fun B hB => Finset.mem_image_of_mem c hB]
  refine Finset.sum_le_sum fun W _ => sum_localDegree_le_of_forall_le (fun B hB => ?_)
    fun B hB B' hB' => hs B (Finset.mem_filter.1 hB).1 B' (Finset.mem_filter.1 hB').1
  obtain ⟨h1, rfl⟩ := Finset.mem_filter.1 hB
  exact hc B h1

end ValuationSubring
