module

public import Formalized.P0109.General.Twist.Moves
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# The directions of the twist moves

Let a group `Γ` act on a finite-dimensional vector space `V` with a nondegenerate invariant bilinear
form `B`. In the application `V` is the Lie algebra of `Γ` with the adjoint action. Let
`b₁, …, b_N ∈ Γ`. We consider the map `x ↦ ∏ xᵢ bᵢ xᵢ⁻¹` near the point `x = 1`. If `xᵢ` moves in
the direction `ξᵢ ∈ V`, then the derivative of this map is

`prodDeriv ξ = ∑ⱼ b₁ ⋯ b_{j-1} (1 - bⱼ) ξⱼ`.

Let `I` be a set of indices, `p` the product of the `bᵢ` with `i ∈ I`, and let `z ∈ V` be fixed by
`p`. The derivative at `s = 0` of the twist moves `(I, exp (s z))` is the vector `twistVec` with the
components `z` for `j ∈ I` and `(1 - rⱼ) z` for `j ∉ I`; here `rⱼ` is the product of the `bᵢ` with
`i ∈ I` and `i > j`. It lies in the kernel of `prodDeriv`.

The main result `span_twistVec_eq_ker` is a criterion for the converse: such vectors span the kernel
of `prodDeriv`. A tuple `u` of vectors is regarded as a cocycle on the free group with the
generators `1, …, N`; its value at the product of the generators `i ∈ I` is `wordValue`. The tuple
is a coboundary if `uⱼ = Y - bⱼ Y` for some `Y ∈ V`. Suppose that only coboundaries satisfy the
equations `B (wordValue u) z = 0` for the given pairs `(I, z)`. Then the vectors `twistVec` for
these pairs span the kernel. The proof is a duality between linear functionals on `V ^ N` and
cocycles.
-/

@[expose] public section

namespace P0109.Twist

variable {k Γ V : Type*} [Field k] [Group Γ] [AddCommGroup V] [Module k V] {N : ℕ}
  (ρ : Representation k Γ V)

/-- The derivative of `x ↦ ∏ xᵢ bᵢ xᵢ⁻¹` at `x = 1`. -/
noncomputable def prodDeriv (b : Fin N → Γ) : (Fin N → V) →ₗ[k] V :=
  ∑ j, ρ (subProd (· < j) b) ∘ₗ (LinearMap.id - ρ (b j)) ∘ₗ LinearMap.proj j

/-- The direction of the twist moves `(I, exp (s z))`. -/
def twistVec (I : Fin N → Prop) [DecidablePred I] (b : Fin N → Γ) (z : V) (j : Fin N) : V :=
  if I j then z else z - ρ (tailProd I b j) z

/-- The value of the cocycle with the values `u j` on the generators at the product of the
generators with an index in `I`. -/
noncomputable def wordValue (I : Fin N → Prop) [DecidablePred I] (b : Fin N → Γ)
    (u : Fin N → V) : V :=
  ∑ j, if I j then ρ (subProd (fun i => I i ∧ i < j) b) (u j) else 0

/-- The cocycle that belongs to a linear functional `∑ B (η j) (ξ j)`. The vector `f` is an initial
value that is needed for inductions. -/
noncomputable def cocycleOf (b : Fin N → Γ) (f : V) (η : Fin N → V) (j : Fin N) : V :=
  ρ (b j) (f - (∑ i, if i < j then η i else 0) - η j) - (f - ∑ i, if i < j then η i else 0)

theorem prodDeriv_apply (b : Fin N → Γ) (ξ : Fin N → V) :
    prodDeriv ρ b ξ = ∑ j, ρ (subProd (· < j) b) (ξ j - ρ (b j) (ξ j)) := by
  simp [prodDeriv]

section Succ

variable (I : Fin (N + 1) → Prop) [DecidablePred I] (b : Fin (N + 1) → Γ)

theorem subProd_lt_zero : subProd (· < (0 : Fin (N + 1))) b = 1 := by
  simp [subProd]

theorem subProd_lt_succ (j : Fin N) :
    subProd (· < j.succ) b = b 0 * subProd (· < j) fun i => b i.succ := by
  rw [subProd_succ]
  simp

theorem subProd_and_lt_zero : subProd (fun i => I i ∧ i < 0) b = 1 := by
  simp [subProd]

theorem subProd_and_lt_succ (j : Fin N) :
    subProd (fun i => I i ∧ i < j.succ) b =
      (if I 0 then b 0 else 1) * subProd (fun i => I i.succ ∧ i < j) fun i => b i.succ := by
  rw [subProd_succ]
  simp

theorem prodDeriv_succ (ξ : Fin (N + 1) → V) :
    prodDeriv ρ b ξ = ξ 0 - ρ (b 0) (ξ 0) +
      ρ (b 0) (prodDeriv ρ (fun i => b i.succ) fun i => ξ i.succ) := by
  rw [prodDeriv_apply, prodDeriv_apply, Fin.sum_univ_succ, map_sum]
  simp only [subProd_lt_zero, subProd_lt_succ, map_mul, map_one, one_apply_eq_self,
    mul_apply_eq_comp]

theorem wordValue_succ (u : Fin (N + 1) → V) :
    wordValue ρ I b u = (if I 0 then u 0 else 0) +
      ρ (if I 0 then b 0 else 1)
        (wordValue ρ (fun i => I i.succ) (fun i => b i.succ) fun i => u i.succ) := by
  rw [wordValue, wordValue, Fin.sum_univ_succ, map_sum]
  congr 1
  · rw [subProd_and_lt_zero]
    simp
  · refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : I j.succ <;>
      simp only [h, ite_true, ite_false, subProd_and_lt_succ, map_mul, mul_apply_eq_comp,
        map_zero]

theorem cocycleOf_zero (f : V) (η : Fin (N + 1) → V) :
    cocycleOf ρ b f η 0 = ρ (b 0) (f - η 0) - f := by
  simp [cocycleOf]

theorem cocycleOf_succ (f : V) (η : Fin (N + 1) → V) (j : Fin N) :
    cocycleOf ρ b f η j.succ =
      cocycleOf ρ (fun i => b i.succ) (f - η 0) (fun i => η i.succ) j := by
  simp only [cocycleOf, Fin.sum_univ_succ, Fin.succ_pos, ite_true, Fin.succ_lt_succ_iff,
    sub_add_eq_sub_sub]

end Succ

/-- The twist moves `(I, exp (s z))` multiply the product by the commutator of `exp (s z)` and `p`;
the derivative is `z - p z`. -/
theorem prodDeriv_twistVec (I : Fin N → Prop) [DecidablePred I] (b : Fin N → Γ) (z : V) :
    prodDeriv ρ b (twistVec ρ I b z) = z - ρ (subProd I b) z := by
  induction N with
  | zero => simp [prodDeriv_apply, subProd]
  | succ N ih =>
    have h : (fun i => twistVec ρ I b z i.succ) =
        twistVec ρ (fun i => I i.succ) (fun i => b i.succ) z := by
      ext i
      simp only [twistVec, tailProd_succ]
    rw [prodDeriv_succ, h, ih, subProd_succ, twistVec, tailProd_zero]
    by_cases h0 : I 0 <;> simp only [h0, ite_true, ite_false, map_mul, mul_apply_eq_comp,
      map_sub, one_mul] <;> abel

theorem map_subProd_eq_self (I : Fin N → Prop) [DecidablePred I] (b : Fin N → Γ) {Y : V}
    (h : ∀ i, I i → ρ (b i) Y = Y) : ρ (subProd I b) Y = Y := by
  induction N with
  | zero => simp [subProd]
  | succ N ih =>
    rw [subProd_succ, map_mul, mul_apply_eq_comp, ih _ _ fun i hi => h i.succ hi]
    by_cases h0 : I 0
    · rw [ite_eq_left h0, h 0 h0]
    · rw [ite_eq_right h0, map_one, one_apply_eq_self]

section Comp

variable {H : Type*} [Group H] (q : H →* Γ)

theorem prodDeriv_comp (b : Fin N → H) :
    prodDeriv (ρ.comp q : Representation k H V) b = prodDeriv ρ fun i => q (b i) :=
  LinearMap.ext fun ξ => by
    rw [prodDeriv_apply, prodDeriv_apply]
    simp only [← map_subProd]
    rfl

theorem twistVec_comp (I : Fin N → Prop) [DecidablePred I] (b : Fin N → H) (z : V) :
    twistVec (ρ.comp q : Representation k H V) I b z = twistVec ρ I (fun i => q (b i)) z := by
  ext1 j
  simp only [twistVec, tailProd, ← map_subProd]
  rfl

end Comp

section Form

variable (B : LinearMap.BilinForm k V) (hB : ∀ g x y, B (ρ g x) (ρ g y) = B x y)

include hB

/-- The value of a linear functional on the direction of a twist move is, up to the sign, the value
of the corresponding cocycle on the product of the generators with an index in `I`. -/
theorem sum_apply_twistVec (I : Fin N → Prop) [DecidablePred I] (b : Fin N → Γ) (f z : V)
    (η : Fin N → V) :
    ∑ j, B (η j) (twistVec ρ I b z j) =
      B f z - B f (ρ (subProd I b) z) -
        B (wordValue ρ I b (cocycleOf ρ b f η)) (ρ (subProd I b) z) := by
  induction N generalizing f with
  | zero => simp [subProd, wordValue]
  | succ N ih =>
    have h : ∀ i, twistVec ρ I b z i.succ =
        twistVec ρ (fun i => I i.succ) (fun i => b i.succ) z i := by
      intro i
      simp only [twistVec, tailProd_succ]
    have h' : (fun i => cocycleOf ρ b f η i.succ) =
        cocycleOf ρ (fun i => b i.succ) (f - η 0) fun i => η i.succ := by
      ext i
      exact cocycleOf_succ ρ b f η i
    rw [Fin.sum_univ_succ, wordValue_succ, h', cocycleOf_zero, subProd_succ, twistVec,
      tailProd_zero]
    simp only [h]
    rw [ih (fun i => I i.succ) (fun i => b i.succ) (f - η 0) fun i => η i.succ]
    by_cases h0 : I 0
    · simp only [h0, ite_true, map_mul, mul_apply_eq_comp, map_add, map_sub,
        LinearMap.add_apply, LinearMap.sub_apply, hB]
      ring
    · simp only [h0, ite_false, one_mul, map_one, one_apply_eq_self, zero_add, map_sub,
        LinearMap.sub_apply]
      ring

/-- If the cocycle of a linear functional is a coboundary, then the functional factors through
`prodDeriv`. -/
theorem sum_apply_of_coboundary (b : Fin N → Γ) (f Y : V) (η ξ : Fin N → V)
    (h : ∀ j, cocycleOf ρ b f η j = Y - ρ (b j) Y) :
    ∑ j, B (η j) (ξ j) = B (Y + f) (prodDeriv ρ b ξ) := by
  induction N generalizing f with
  | zero => simp [prodDeriv_apply]
  | succ N ih =>
    have h0 := h 0
    rw [cocycleOf_zero] at h0
    have h1 : Y + f = ρ (b 0) (Y + (f - η 0)) := by
      rw [sub_eq_sub_iff_add_eq_add] at h0
      rw [map_add, add_comm (ρ (b 0) Y)]
      exact h0.symm
    rw [Fin.sum_univ_succ, prodDeriv_succ,
      ih (fun i => b i.succ) (f - η 0) (fun i => η i.succ) (fun i => ξ i.succ) fun j => by
        rw [← cocycleOf_succ]; exact h j.succ]
    have h2 : ∀ v, B (Y + f) (ρ (b 0) v) = B (Y + (f - η 0)) v := fun v => by rw [h1, hB]
    rw [map_add (B (Y + f)), map_sub (B (Y + f)), h2, h2]
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
    ring

variable [FiniteDimensional k V] (hB' : B.Nondegenerate)

include hB'

/-- **The directions of the twist moves span the kernel of the derivative of the product**, if every
cocycle that is orthogonal to the given vectors `z i` at the given words `I i` is a coboundary. -/
theorem span_twistVec_eq_ker {ι : Type*} (b : Fin N → Γ) (I : ι → Fin N → Prop)
    [∀ i, DecidablePred (I i)] (z : ι → V) (hz : ∀ i, ρ (subProd (I i) b) (z i) = z i)
    (h : ∀ u : Fin N → V, (∀ i, B (wordValue ρ (I i) b u) (z i) = 0) →
      ∃ Y, ∀ j, u j = Y - ρ (b j) Y) :
    Submodule.span k (Set.range fun i => twistVec ρ (I i) b (z i)) =
      LinearMap.ker (prodDeriv ρ b) := by
  classical
  refine le_antisymm (Submodule.span_le.2 ?_) fun x hx => ?_
  · rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, prodDeriv_twistVec, hz, sub_self]
  · by_contra hxA
    obtain ⟨φ, hφx, hφA⟩ := Submodule.exists_le_ker_of_notMem hxA
    -- The functional `φ` is given by a tuple `η`.
    have hη : ∀ j, ∃ η : V, ∀ v, B η v = φ (Pi.single j v) := fun j =>
      ⟨(B.toDual hB').symm (φ ∘ₗ LinearMap.single k (fun _ => V) j), fun v => by
        rw [LinearMap.BilinForm.apply_toDual_symm_apply]
        rfl⟩
    choose η hη using hη
    have hsum : ∀ ξ : Fin N → V, φ ξ = ∑ j, B (η j) (ξ j) := fun ξ => by
      conv_lhs => rw [← Finset.univ_sum_single ξ, map_sum]
      exact Finset.sum_congr rfl fun j _ => (hη j _).symm
    obtain ⟨Y, hY⟩ := h (cocycleOf ρ b 0 η) fun i => by
      have h₁ := sum_apply_twistVec ρ B hB (I i) b 0 (z i) η
      rw [← hsum, hz] at h₁
      have h₂ : φ (twistVec ρ (I i) b (z i)) = 0 := hφA (Submodule.subset_span ⟨i, rfl⟩)
      rw [h₂] at h₁
      simpa using h₁.symm
    refine hφx ?_
    rw [hsum, sum_apply_of_coboundary ρ B hB b 0 Y η x hY, LinearMap.mem_ker.1 hx, map_zero]

/-- If no nonzero vector is fixed by all `b j`, then the derivative of the product is surjective. -/
theorem range_prodDeriv (b : Fin N → Γ) (h : ∀ Y, (∀ j, ρ (b j) Y = Y) → Y = 0) :
    LinearMap.range (prodDeriv ρ b) = ⊤ := by
  classical
  by_contra hr
  obtain ⟨x, -, hx⟩ := exists_mem_notMem_of_lt (lt_top_iff_ne_top.2 hr)
  obtain ⟨φ, hφx, hφ⟩ := Submodule.exists_le_ker_of_notMem hx
  obtain ⟨Y, hY⟩ : ∃ Y : V, ∀ v, B Y v = φ v :=
    ⟨(B.toDual hB').symm φ, fun v => LinearMap.BilinForm.apply_toDual_symm_apply φ v⟩
  have h0 : ∀ ξ, B Y (prodDeriv ρ b ξ) = 0 := fun ξ => by
    rw [hY]
    exact hφ ⟨ξ, rfl⟩
  -- By induction on `j`, the vector `Y` is fixed by `b j`.
  have hfix : ∀ j, ρ (b j) Y = Y := by
    intro j
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      have hq : ρ (subProd (· < j) b) Y = Y := map_subProd_eq_self ρ _ b ih
      have h₁ : ∀ ξ, B Y ξ = B Y (ρ (b j) ξ) := fun ξ => by
        have h₂ := h0 (Pi.single j ξ)
        rw [prodDeriv_apply, Finset.sum_eq_single j (fun i _ hij => by simp [hij])
          (fun hj => absurd (Finset.mem_univ j) hj), Pi.single_eq_same] at h₂
        rw [← sub_eq_zero, ← map_sub, ← h₂]
        conv_rhs => rw [← hq]
        rw [hB]
      refine sub_eq_zero.1 (hB'.1 _ fun v => ?_)
      have h₃ : ρ (b j) (ρ (b j)⁻¹ v) = v := by
        rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
      rw [← h₃, map_sub, LinearMap.sub_apply, hB, h₁, sub_self]
  refine hφx ?_
  rw [← hY, h Y hfix]
  simp

end Form

end P0109.Twist
