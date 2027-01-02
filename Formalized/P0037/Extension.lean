module

public import Formalized.P0037.Tuples
public import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The generic of a finite extension

After naming the multiplication table of a basis the action of automorphisms on coordinates
respects field operations. Choose a tuple of independent additive generics over a model
containing these parameters and a countably infinite set of constants.
-/

@[expose] public section

universe u v w w'

open FirstOrder FirstOrder.Language Cardinal Set Module

namespace P0037

variable {K : Type w} [Field K] {F : Type w'} [Field F] [Algebra K F] {n : ℕ}
  (b : Basis (Fin n) K F)

private theorem product_coords (x y : F) (k : Fin n) :
    b.equivFun (x*y) k =
      ∑ i, ∑ j, b.equivFun x i * b.equivFun y j * b.equivFun (b i * b j) k := by
  have h := congrArg (b.coord k)
    (show x*y = (∑ i, b.equivFun x i • b i) * ∑ j, b.equivFun y j • b j by
      rw [b.sum_equivFun, b.sum_equivFun])
  simp only [Finset.sum_mul_sum, smul_mul_smul_comm, map_sum, map_smul, smul_eq_mul,
    Basis.coord_apply] at h
  exact h

/-- An automorphism of the ground field fixing the multiplication table acts
coordinate by coordinate on the extension. -/
theorem lift_over_table (ρ : K ≃+* K)
    (hρ : ∀ i j k, ρ (b.equivFun (b i * b j) k) = b.equivFun (b i * b j) k) :
    ∃ τ : F ≃+* F, ∀ x, b.equivFun (τ x) = ρ ∘ b.equivFun x := by
  let T : F ≃ F := b.equivFun.toEquiv.trans
    ((_root_.Equiv.arrowCongr (_root_.Equiv.refl _) ρ.toEquiv).trans b.equivFun.toEquiv.symm)
  have ht (x) : b.equivFun (T x) = ρ ∘ b.equivFun x :=
    b.equivFun.apply_symm_apply _
  have hadd (x y) : T (x+y) = T x + T y := by
    apply b.equivFun.injective
    rw [ht, map_add, map_add, ht, ht]
    ext i
    simp
  have hmul (x y) : T (x*y) = T x * T y := by
    apply b.equivFun.injective
    ext k
    rw [ht, Function.comp_apply, product_coords, product_coords, ht, ht]
    simp only [map_sum, map_mul, hρ, Function.comp_apply]
  exact ⟨{ T with map_add' := hadd, map_mul' := hmul }, ht⟩

variable {L : Language.{u, v}} [L.Structure K] {κ : Cardinal.{w}}
  [BigMonster L κ K] [RegularUncountable κ] [FieldStructure L K] [Infinite K]
  {C : Set K} [SmallerThan κ C] {a : K}

include b in
/-- Every finite extension has a coordinatized generic of finite dimension. -/
theorem geometry_of_basis (ht : (L.completeTheory K).IsStable)
    (ha : Generic L C a) (hw : FiniteWeight L κ C {a}) : Nonempty (Geometry L κ K F) := by
  have : IsSimpleIn L K := ⟨ht.isSimple⟩
  have : Infinite F := Infinite.of_injective (algebraMap K F) (algebraMap K F).injective
  let f := Infinite.natEmbedding F
  let table := fun t : Fin n × Fin n × Fin n => b.equivFun (b t.1 * b t.2.1) t.2.2
  let params := range table ∪ ⋃ i : ℕ, range (b.equivFun (f i))
  obtain ⟨M, x, r, hm, hm', hs, hg, hd⟩ := ha.model hw params
  obtain ⟨v, hv, hi, hvd⟩ := hg.tuple hd n
  let y := b.equivFun.symm v
  have hy : b.equivFun y = v := b.equivFun.apply_symm_apply _
  refine ⟨⟨M, hm', n, b.equivFun.toEquiv, ?_, ?_, y, n * r, ?_, ?_⟩⟩
  · intro σ hσ
    obtain ⟨ρ, hρ⟩ := FieldStructure.equiv σ
    obtain ⟨τ, ht⟩ := lift_over_table b ρ fun i j k => by
      rw [← hρ]
      exact hσ _ (hs (.inl (mem_range_self (f := table) (i,j,k))))
    exact ⟨τ, fun t => (ht t).trans (funext fun i => (hρ _).symm)⟩
  · apply (infinite_range_of_injective f.injective).mono
    rintro _ ⟨i, rfl⟩
    exact (subset_iUnion (fun i => range (b.equivFun (f i))) i).trans
      (subset_union_right.trans hs)
  · change Dim L κ M (n * r) (range (b.equivFun y))
    rwa [hy]
  · intro z hz D hD hzd t htd
    obtain ⟨σ, hσ, he⟩ := hz
    change σ ∘ b.equivFun y = b.equivFun z at he
    rw [hy] at he
    have hz' : ∀ i, Generic L M (b.equivFun z i) := by
      rw [← he]
      exact fun i => (hv i).image hσ
    have hi' : L.IndepFam M fun i => {b.equivFun z i} := by
      rw [← he]
      simpa only [image_singleton, Function.comp_apply] using hi.image hσ
    change L.ConjOver (M ∪ D) (b.equivFun z) (b.equivFun (z + t))
    rw [map_add]
    exact shift_tuple ht hz' hi' hzd htd

/-- Put the finite-weight hypothesis only on the ground field generic. -/
theorem geometry (ht : (L.completeTheory K).IsStable) (ha : Generic L C a)
    (hw : FiniteWeight L κ C {a}) (E : Type w') [Field E] [Algebra K E] [FiniteDimensional K E] :
    Nonempty (Geometry L κ K E) :=
  geometry_of_basis (finBasis K E) ht ha hw

end P0037
