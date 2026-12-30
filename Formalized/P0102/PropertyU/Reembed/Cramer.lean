module

public import Formalized.P0102.PropertyU.Reembed.Compound
public import Formalized.P0102.V4.Easy

/-!
# Cramer's rule for heights

Let `L` be an extension of `K` with a height `ℓ` that extends the height of `K`. Let `E` be a
matrix over `K` with `r` independent columns and rows in `M`, let `f` be a family of `r` elements
of `L`, and `x = E f` in `L ^ M`. For `c` in `K ^ r` the element `c · f = ∑ c_j f_j` satisfies

`det(E_I) (c · f) = ∑_k (c * adj(E_I))_k x_{I k}`

for every family `I` of `r` rows (`P0102.Reembed.minors_smul_sum_smul`). So the height of a family
of elements `μ_i (c_i · f)`, with scalars `μ_i` in `K`, is bounded by the height of `x` and by
heights over `K`.

* `P0102.Reembed.height_sumElim_prod_le`: for tuples `x ≠ 0` and `y_1, …, y_n` over `K`,
  `h(x, y_1, …, y_n) - h(x) ≤ ∑ (h(x, y_i) - h(x))`. Proof: `(x, y, z) ⊗ x` is a part of
  `(x, y) ⊗ (x, z)`, so `h(x, y, z) + h(x) ≤ h(x, y) + h(x, z)`
  (`P0102.Reembed.height_sumElim_sumElim_add_le`); then induction on `n`.
* `P0102.Reembed.height_sections_le`: the bound
  `ℓ(μ_i (c_i · f))_i + h(E) ≤ h(μ_i adjRow E c_i)_i + ℓ(E f) + ρ log r`, if the elements
  `μ_i (c_i · f)` are not all zero.
-/

@[expose] public noncomputable section

universe w

namespace P0102.Reembed

variable {e : ℝ} {K : Type w} [Field K] (H : GVFHeight e K)

/-- Two families `y` and `z` of entries are added to a tuple `x ≠ 0`: together they raise the height
at most by the sum of the amounts by which each of them raises it. -/
theorem height_sumElim_sumElim_add_le {ι κ κ' : Type*} [Finite ι] [Finite κ] [Finite κ']
    {x : ι → K} (hx : x ≠ 0) (y : κ → K) (z : κ' → K) :
    H.height (Sum.elim x (Sum.elim y z)) + H.height x ≤
      H.height (Sum.elim x y) + H.height (Sum.elim x z) := by
  rw [← H.height_prod (fun h => hx (funext fun i => congrFun h (.inl i))) hx,
    ← H.height_prod (fun h => hx (funext fun i => congrFun h (.inl i)))
      fun h => hx (funext fun i => congrFun h (.inl i))]
  refine H.height_le_of_forall fun p => .inr ?_
  obtain ⟨i | k | k, i'⟩ := p
  · exact ⟨(.inl i, .inl i'), .inl rfl⟩
  · exact ⟨(.inr k, .inl i'), .inl rfl⟩
  · exact ⟨(.inl i', .inr k), .inl (mul_comm _ _)⟩

/-- Adding several families of entries to a tuple raises the height at most by the sum of the
amounts by which each of them raises it. -/
theorem height_sumElim_prod_le {ι κ : Type*} [Finite ι] [Finite κ] {x : ι → K} (hx : x ≠ 0)
    {n : ℕ} (y : Fin n → κ → K) :
    H.height (Sum.elim x fun p : Fin n × κ => y p.1 p.2) ≤
      H.height x + ∑ i, (H.height (Sum.elim x (y i)) - H.height x) := by
  induction n with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    refine H.height_le_of_forall fun j => ?_
    obtain i | p := j
    · exact .inr ⟨i, .inl rfl⟩
    · exact p.1.elim0
  | succ n ih =>
    have h1 := ih fun i => y i.succ
    have h2 := height_sumElim_sumElim_add_le H hx (fun p : Fin n × κ => y p.1.succ p.2) (y 0)
    have h3 : H.height (Sum.elim x fun p : Fin (n + 1) × κ => y p.1 p.2) ≤
        H.height (Sum.elim x (Sum.elim (fun p : Fin n × κ => y p.1.succ p.2) (y 0))) := by
      refine H.height_le_of_forall fun j => .inr ?_
      obtain i | ⟨i, k⟩ := j
      · exact ⟨.inl i, .inl rfl⟩
      · refine Fin.cases ?_ (fun j => ?_) i
        · exact ⟨.inr (.inr k), .inl rfl⟩
        · exact ⟨.inr (.inl (j, k)), .inl rfl⟩
    rw [Fin.sum_univ_succ]
    linarith

/-- Cramer's rule: if `x = E f`, then `det(E_I) (c · f) = ∑_k (c * adj(E_I))_k x_{I k}` for every
family `I` of `r` rows. The entries of `f` are elements of a vector space over `K`. -/
theorem minors_smul_sum_smul {V : Type*} [AddCommGroup V] [Module K V] {M : Type*} {r : ℕ}
    (E : Matrix M (Fin r) K) (I : Fin r → M) (c : Fin r → K) (f : Fin r → V) :
    minors E I • ∑ j, c j • f j = ∑ k, adjRow E c (I, k) • ∑ j, E (I k) j • f j := by
  have h (v : Fin r → K) (A : Matrix (Fin r) (Fin r) K) :
      ∑ k, v k • ∑ j, A k j • f j = ∑ j, Matrix.vecMul v A j • f j := by
    simp only [Finset.smul_sum, smul_smul, Matrix.vecMul, dotProduct, Finset.sum_smul]
    exact Finset.sum_comm
  have h1 : Matrix.vecMul (Matrix.vecMul c (E.submatrix I id).adjugate) (E.submatrix I id) =
      minors E I • c := by
    rw [Matrix.vecMul_vecMul, Matrix.adjugate_mul, Matrix.vecMul_smul, Matrix.vecMul_one]
    rfl
  refine Eq.trans ?_ (h (Matrix.vecMul c (E.submatrix I id).adjugate) (E.submatrix I id)).symm
  rw [h1, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => smul_smul _ _ _

variable {L : Type*} [Field L] [Algebra K L] (ℓ : GVFHeight e L)
  (hℓ : ∀ {n : ℕ} (x : Fin n → K), ℓ.toFun (algebraMap K L ∘ x) = H.toFun x)

include hℓ in
/-- Cramer's rule for heights: elements `μ_i (c_i · f)` are small against `E f`, if the families
`μ_i adjRow E c_i` are small against the minors of `E`. -/
theorem height_sections_le {M : Type*} [Finite M] {r : ℕ} {E : Matrix M (Fin r) K}
    (hE : LinearIndependent K E.col) (f : Fin r → L) {τ : Type*} [Finite τ]
    (c : τ → Fin r → K) (μ : τ → K) (hT : ∃ i, μ i • ∑ j, c i j • f j ≠ 0) :
    ℓ.height (fun i => μ i • ∑ j, c i j • f j) + H.plucker E ≤
      H.height (fun p : τ × ((Fin r → M) × Fin r) => μ p.1 * adjRow E (c p.1) p.2) +
        ℓ.height (fun m => ∑ j, E m j • f j) + H.rho * Real.log r := by
  set T : τ → L := fun i => μ i • ∑ j, c i j • f j
  set x : M → L := fun m => ∑ j, E m j • f j
  set Z : τ × ((Fin r → M) × Fin r) → K := fun p => μ p.1 * adjRow E (c p.1) p.2
  -- Cramer's rule: the entries of `minors E ⊗ T` are sums of `r` entries of `Z ⊗ x`
  have key (I : Fin r → M) (i : τ) : algebraMap K L (minors E I) * T i =
      ∑ k, algebraMap K L (Z (i, (I, k))) * x (I k) := by
    rw [← Algebra.smul_def, show T i = μ i • ∑ j, c i j • f j from rfl, smul_comm,
      minors_smul_sum_smul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [smul_smul, Algebra.smul_def]
  have h : ℓ.height (fun p : (Fin r → M) × τ => (algebraMap K L ∘ minors E) p.1 * T p.2) ≤
      ℓ.height (fun p : (τ × ((Fin r → M) × Fin r)) × M => (algebraMap K L ∘ Z) p.1 * x p.2) +
        ℓ.rho * Real.log r :=
    ℓ.height_le_of_forall_sum_rho fun p =>
      ⟨Finset.univ.toList.map fun k => algebraMap K L (Z (p.2, (p.1, k))) * x (p.1 k), by simp,
        fun a ha => by
          obtain ⟨k, -, rfl⟩ := List.mem_map.1 ha
          exact .inr ⟨((p.2, (p.1, k)), p.1 k), .inl rfl⟩,
        by rw [Finset.sum_map_toList]; exact key p.1 p.2⟩
  -- the four tuples are not zero
  obtain ⟨i, hi⟩ := hT
  obtain ⟨I, hI⟩ := Function.ne_iff.1 (GVFHeight.minors_ne_zero hE)
  have h0 : algebraMap K L (minors E I) * T i ≠ 0 := mul_ne_zero ((map_ne_zero _).2 hI) hi
  rw [key] at h0
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
  have hm0 : algebraMap K L ∘ minors E ≠ 0 := Function.ne_iff.2 ⟨I, (map_ne_zero _).2 hI⟩
  have hT0 : T ≠ 0 := Function.ne_iff.2 ⟨i, hi⟩
  have hZ0 : algebraMap K L ∘ Z ≠ 0 :=
    Function.ne_iff.2 ⟨(i, (I, k)), left_ne_zero_of_mul hk⟩
  have hx0 : x ≠ 0 := Function.ne_iff.2 ⟨I k, right_ne_zero_of_mul hk⟩
  rw [ℓ.height_prod hm0 hT0, ℓ.height_prod hZ0 hx0, GVFHeight.height_comp_ringHom hℓ,
    GVFHeight.height_comp_ringHom hℓ, H.rho_eq_of_ringHom hℓ] at h
  rw [GVFHeight.plucker]
  linarith

end P0102.Reembed
