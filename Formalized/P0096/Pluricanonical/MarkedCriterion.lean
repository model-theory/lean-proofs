module

public import Formalized.P0096.Pluricanonical.PointedCore
public import Formalized.Vendor.ABC.Lib.Birational.Canonical

@[expose] public section

/-! # A uniform arity meeting the geometric and the degree thresholds -/

namespace P0096.FrameDegree
open Set IntermediateField FunctionField Matrix

/-- For a fixed fibre R/K this is the absolute image and the rational
recovery condition in one statement. The constants of the image are ℚ. -/
def HasMarkedImage (K R : Type) [Field K] [Field R] [Algebra K R] : Prop :=
  ∃ m : ℕ, 2 ≤ m ∧ ∀ (L : Type) [Field L] [CharZero L] [Algebra K L]
    (ε : Fin m → R →ₐ[K] L), IsFibrePower K ε →
    ∃ (W : IntermediateField ℚ L) (a : ℕ), 0 < a ∧
      HasBigPluricanonicalSystem ℚ W a ∧
      ∀ i l, ((ε i).fieldRange : Set L) ⊆ adjoin K ((W : Set L) ∪ (ε l).fieldRange)

/-- The degree bound for the finite projection and the threshold for the
geometric theorem both depend only on the original fibre. -/
theorem marked_image_of_big {K R : Type} [Field K] [Field R] [Algebra K R]
    [CharZero K] [IsIntegrallyClosedIn K R]
    {n r q : ℕ} {ξ : Fin r → R} {z : Fin n → R} (hq : 0 < q)
    (hg : adjoin K (range ξ) = ⊤) (h1 : 1 ∈ range ξ)
    (hi : LinearIndependent K ξ) (hz : IsTranscendenceBasis K z)
    (T : Set K) (C : ℕ)
    (big : ∀ (m : ℕ), C ≤ m → ∀ (L : Type) [Field L] [CharZero L] [Algebra K L]
      (ε : Fin m → R →ₐ[K] L), IsFibrePower K ε →
      HasBigPluricanonicalSystem ℚ (adjoin ℚ (range (crossRatio (ε · ∘ ξ)) ∪
        (algebraMap K L '' T ∪ range (Function.uncurry (ε · ∘ z))))) (m.factorial * q)) :
    HasMarkedImage K R := by
  let D := Module.finrank (adjoin K (range z)) R
  let m := max (max 2 (2*r)) (max C (D ^ (2*r)))
  have htwo : 2 ≤ m := (le_max_left _ _).trans (le_max_left _ _)
  have hr : 2*r ≤ m := (le_max_right _ _).trans (le_max_left _ _)
  have hgeom : C ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have hdeg : D ^ (2*r) ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨m, htwo, ?_⟩
  intro L _ _ _ ε hε
  obtain ⟨hs, hd⟩ := power_data hε
  exact ⟨_, m.factorial * q, Nat.mul_pos (Nat.factorial_pos m) hq, big m hgeom L ε hε,
    pointed_core hε hs hd hg h1 hi hz hr hdeg T⟩

end P0096.FrameDegree
