module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness
public import Mathlib.LinearAlgebra.TensorProduct.Vanishing

/-!
# Representations of a tensor with the smallest number of summands

Let `U` and `V` be vector spaces over a field `D`. Every element of `U ⊗ V` is a sum
`∑ i, f i ⊗ g i` with linearly independent `f i` and linearly independent `g i`
(`P0160.exists_linearIndependent_tmul`). If such a sum is equal to `∑ q, x q ⊗ y q`, then the `f i`
belong to the span of the `x q` (`P0160.mem_span_of_sum_tmul_eq`).
-/

@[expose] public section

open scoped TensorProduct

namespace P0160

variable {D U V : Type*} [Field D] [AddCommGroup U] [AddCommGroup V] [Module D U] [Module D V]

/-- If `∑ i, f i ⊗ g i` has the smallest possible number of summands, then the `f i` are linearly
independent. -/
theorem linearIndependent_of_minimal_tmul {n : ℕ} {f : Fin n → U} {g : Fin n → V}
    (hmin : ∀ m < n, ∀ (f' : Fin m → U) (g' : Fin m → V),
      ∑ i, f' i ⊗ₜ[D] g' i ≠ ∑ i, f i ⊗ₜ[D] g i) : LinearIndependent D f := by
  rw [Fintype.linearIndependent_iff]
  by_contra! h
  obtain ⟨c, hc, i₀, hi₀⟩ := h
  obtain _ | n := n
  · exact i₀.elim0
  refine hmin n n.lt_succ_self (fun k => f (i₀.succAbove k))
    (fun k => g (i₀.succAbove k) - (c i₀)⁻¹ • c (i₀.succAbove k) • g i₀) ?_
  rw [Fin.sum_univ_succAbove _ i₀] at hc ⊢
  have h1 : f i₀ = -((c i₀)⁻¹ • ∑ k, c (i₀.succAbove k) • f (i₀.succAbove k)) := by
    rw [← smul_neg, ← eq_neg_of_add_eq_zero_left hc, inv_smul_smul₀ hi₀]
  rw [h1, TensorProduct.neg_tmul, TensorProduct.smul_tmul, TensorProduct.sum_tmul,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [TensorProduct.tmul_sub, TensorProduct.smul_tmul, smul_comm (c i₀)⁻¹]
  abel

/-- Every tensor is a sum of products of linearly independent elements. -/
theorem exists_linearIndependent_tmul (Θ : U ⊗[D] V) : ∃ (n : ℕ) (f : Fin n → U) (g : Fin n → V),
    LinearIndependent D f ∧ LinearIndependent D g ∧ Θ = ∑ i, f i ⊗ₜ[D] g i := by
  classical
  have hex : ∃ n, ∃ (f : Fin n → U) (g : Fin n → V), Θ = ∑ i, f i ⊗ₜ[D] g i :=
    TensorProduct.exists_sum_tmul_eq Θ
  obtain ⟨f, g, hfg⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, f, g, ?_, ?_, hfg⟩
  · exact linearIndependent_of_minimal_tmul (g := g) fun m hm f' g' h =>
      Nat.find_min hex hm ⟨f', g', hfg.trans h.symm⟩
  · refine linearIndependent_of_minimal_tmul (g := f) fun m hm g' f' h =>
      Nat.find_min hex hm ⟨f', g', hfg.trans ?_⟩
    have h1 := congrArg (TensorProduct.comm D V U) h
    simpa [map_sum] using h1.symm

/-- Let `∑ i, f i ⊗ g i = ∑ q, x q ⊗ y q` with linearly independent `g i`. Then the `f i` belong to
the span of the `x q`. -/
theorem mem_span_of_sum_tmul_eq {ι κ : Type*} [Fintype ι] [Fintype κ] {f : ι → U} {g : ι → V}
    {x : κ → U} {y : κ → V} (hg : LinearIndependent D g)
    (h : ∑ i, f i ⊗ₜ[D] g i = ∑ q, x q ⊗ₜ[D] y q) (i : ι) :
    f i ∈ Submodule.span D (Set.range x) := by
  classical
  obtain ⟨γ, hγ⟩ := LinearMap.exists_extend ((Module.Basis.span hg).coord i)
  have hγ' (k : ι) : γ (g k) = if i = k then 1 else 0 := by
    have h1 := LinearMap.congr_fun hγ (Module.Basis.span hg k)
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply] at h1
    rw [← h1, LinearMap.comp_apply, Submodule.subtype_apply, Module.Basis.span_apply]
  have h1 := congrArg ((TensorProduct.rid D U).toLinearMap ∘ₗ LinearMap.lTensor U γ) h
  simp only [map_sum, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap,
    TensorProduct.rid_tmul, hγ', ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true] at h1
  rw [h1]
  exact Submodule.sum_mem _ fun q _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self q))

end P0160
