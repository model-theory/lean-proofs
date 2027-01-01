module

public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.RingTheory.Algebraic.Integral
import PaperLib.FieldTheory.IsRealClosed.RealClosure
import TauCeti.Algebra.Order.Ring.Ordering.RealClosure

/-!
# P0048: homomorphisms from a real closure

Let `R` be a real closed field that is algebraic over `K`, and let `f` be a homomorphism from `K` to
a real closed field `V`. If `f` respects the order that `K` has as a subfield of `R`, then `f`
extends to `R` (`P0048.exists_ringHom_of_isSquare`).
-/

@[expose] public section

universe u

namespace P0048

/-- A homomorphism to a real closed field that respects the order extends to the real closure. -/
theorem exists_ringHom_of_isSquare {K R V : Type u} [Field K] [Field R] [Field V] [Algebra K R]
    [IsRealClosed R] [IsRealClosed V] [Algebra.IsAlgebraic K R] (f : K →+* V)
    (h : ∀ x : K, IsSquare (algebraMap K R x) → IsSquare (f x)) :
    ∃ v : R →+* V, v.comp (algebraMap K R) = f := by
  let P : TauCeti.OrderingSpace K := TauCeti.OrderingSpace.comap (algebraMap K R) default
  let := P.linearOrder
  have := P.isStrictOrderedRing_linearOrder
  have hsq : ∀ x : K, 0 ≤ x → IsSquare (algebraMap K R x) := fun x hx =>
    (TauCeti.OrderingSpace.mem_cone_iff_isSquare _).1
      (TauCeti.OrderingSpace.mem_comap_cone.1 (P.linearOrder_nonneg_iff.1 hx))
  have hclos : IsRealClosure K R := ⟨inferInstance, inferInstance, hsq _⟩
  exact ⟨IsRealClosure.liftRingHom (K := K) f fun x hx => h x (hsq x hx),
    IsRealClosure.liftRingHom_comp_algebraMap _ _⟩

end P0048
