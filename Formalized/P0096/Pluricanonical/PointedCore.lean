module

public import Formalized.P0096.Pluricanonical.CrossRecovery
public import Formalized.Vendor.ABC.Lib.Projective.Invariants.GeneralPosition

@[expose] public section

/-!
# Marked moduli and a generically finite projection

Only two kinds of elements of the image field are needed. The
cross-ratios permit Cramer's rule, and coordinates of a transcendence
basis give a bound on the degree of the remaining choices.
-/

namespace P0096.FrameDegree
open Set IntermediateField Matrix FunctionField

variable {K R L : Type} [Field K] [Field R] [Field L] [Algebra K R] [Algebra K L]
  [CharZero K] [CharZero L] [IsIntegrallyClosedIn K R]
  {m n r : ℕ} {ε : Fin m → R →ₐ[K] L} {ξ : Fin r → R} {z : Fin n → R}

omit [CharZero L] in
/-- The ABC fibre-power predicate supplies both field-theoretic hypotheses
of the recovery lemma. -/
theorem power_data (hε : IsFibrePower K ε) :
    (⨆ i, (ε i).fieldRange) = ⊤ ∧ SmallDegree.Independent ε := by
  constructor
  · rw [iSup_eq_adjoin]
    exact hε.adjoin_eq_top
  · intro i
    let g (j : {j : Fin m // j < i}) : Fin m := j.1
    have hn : i ∉ range g := by
      rintro ⟨⟨j, hji⟩, he⟩
      exact hji.ne he
    refine (hε.isFreeFamily.linearDisjoint_adjoin hn).of_le_right ?_
    refine iSup_le fun j ↦ iSup_le fun hj ↦ ?_
    rintro _ ⟨x, rfl⟩
    exact subset_adjoin _ _ (mem_iUnion.mpr ⟨⟨j, hj⟩, x, rfl⟩)

theorem pointed_core (hε : IsFibrePower K ε) (hs : ⨆ i, (ε i).fieldRange = ⊤)
    (hd : ∀ i, (ε i).fieldRange.LinearDisjoint
      ↥(⨆ l : Fin m, ⨆ _ : l < i, (ε l).fieldRange))
    (hg : adjoin K (range ξ) = ⊤) (h1 : 1 ∈ range ξ)
    (hi : LinearIndependent K ξ) (hz : IsTranscendenceBasis K z)
    (hr : 2 * r ≤ m) (many : Module.finrank (adjoin K (range z)) R ^ (2*r) ≤ m)
    (T : Set K) :
    let M := adjoin ℚ (range (crossRatio (ε · ∘ ξ)) ∪
      (algebraMap K L '' T ∪ range (Function.uncurry (ε · ∘ z))))
    ∀ i l, ((ε i).fieldRange : Set L) ⊆ adjoin K ((M : Set L) ∪ (ε l).fieldRange) := by
  exact cross_recovery hs hd hg h1 (hε.isFreeFamily.inGeneralPosition hi) hz hr many _
    (fun _ hx ↦ subset_adjoin ℚ _ (Or.inl hx))
    (fun i j ↦ subset_adjoin ℚ _ (Or.inr (Or.inr ⟨(i, j), rfl⟩)))

end P0096.FrameDegree
