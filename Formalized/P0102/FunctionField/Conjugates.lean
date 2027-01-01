module

public import Formalized.P0102.FunctionFieldUniqueness
public import Formalized.P0102.Embedding
public import Formalized.P0102.V4.Easy

/-!
# The height of `k(t)^alg` and conjugates

The height of the field `k(t)^alg` does not change under the automorphisms of this field over
`k(t)`, because a global height on `k(t)^alg` for which the elements of `k` have the height `0` is
determined by the height of `t`. So conjugate tuples over `k(t)` have the same height
(`P0102.heightAlgFun_height_comp_algHom`).
-/

@[expose] public section

universe u

namespace P0102

variable (k : Type u) [Field k] {ι : Type*} [Finite ι]

/-- The height of `k(t)^alg` does not change under an endomorphism over `k(t)`. -/
theorem heightAlgFun_toFun_comp_algHom (σ : AlgFun k →ₐ[RatFunc k] AlgFun k) {n : ℕ}
    (x : Fin n → AlgFun k) : (heightAlgFun k).toFun (σ ∘ x) = (heightAlgFun k).toFun x := by
  have h1 (c : k) : σ (algebraMap k (AlgFun k) c) = algebraMap k (AlgFun k) c := by
    rw [IsScalarTower.algebraMap_apply k (RatFunc k) (AlgFun k), σ.commutes]
  refine GVFHeight.toFun_eq_of_ht (k := k) (algebraMap (RatFunc k) (AlgFun k) RatFunc.X)
    ((heightAlgFun k).comap σ.toRingHom) (heightAlgFun k) (fun c => ?_)
    (fun c => heightAlgFun_ht_algebraMap c) ?_ x
  · rw [GVFHeight.comap_ht]
    exact (congrArg _ (h1 c)).trans (heightAlgFun_ht_algebraMap c)
  · rw [GVFHeight.comap_ht]
    exact congrArg _ (σ.commutes _)

/-- Conjugate tuples over `k(t)` have the same height. -/
theorem heightAlgFun_height_comp_algHom (E : IntermediateField (RatFunc k) (AlgFun k))
    (σ : E →ₐ[RatFunc k] AlgFun k) (x : ι → E) :
    (heightAlgFun k).height (σ ∘ x) = (heightAlgFun k).height (fun i => (x i : AlgFun k)) := by
  have : Algebra.IsAlgebraic E (AlgFun k) := Algebra.IsAlgebraic.tower_top (K := RatFunc k) E
  obtain ⟨φ, hφ⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (K := RatFunc k) (L := E)
    (M := AlgFun k) (E := AlgFun k) σ
  have h1 : σ ∘ x = φ ∘ fun i => (x i : AlgFun k) := by
    funext i
    rw [← hφ]
    rfl
  rw [h1]
  exact GVFHeight.height_comp_ringHom (H := heightAlgFun k) (H' := heightAlgFun k)
    (f := φ.toRingHom) (fun y => heightAlgFun_toFun_comp_algHom k φ y) _

/-- The elements of `k` have the height `0` for the restriction of the height of `k(t)^alg` to
`k(t)`. -/
theorem comap_heightAlgFun_ht_algebraMap (c : k) :
    ((heightAlgFun k).comap (algebraMap (RatFunc k) (AlgFun k))).ht
      (algebraMap k (RatFunc k) c) = 0 := by
  rw [GVFHeight.comap_ht, ← IsScalarTower.algebraMap_apply]
  exact heightAlgFun_ht_algebraMap c

end P0102
