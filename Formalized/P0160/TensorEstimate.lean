module

public import Formalized.P0102.Extensions.Wedge
public import Formalized.P0160.DualEstimate
public import Formalized.P0160.TensorRank
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# An inequality for heights of two fields from an element of the tensor product

Let `U` and `V` be globally valued fields with a common subfield `D` on which the heights agree, and
suppose that both satisfy the lower bound `P0160.HasEstimate` for the heights of linear maps over
`D`. Let `Θ ≠ 0` be an element of `U ⊗ V`, and let `s, x` be tuples over `U` and `t, y` tuples over
`V` such that every product `(s a ⊗ t b) * Θ` is a sum of at most `M` products `x j ⊗ y k`. We show
that `h(s) + h(t) ≤ h(x) + h(y) + ρ log M`, up to an error that is a multiple of `log (m + 1)`,
where `m` is the length of `x` (`P0160.height_add_height_le_of_tensor`).

In the paper on P0160 this is the end of the proof in Section 8.3 together with Lemma 8.8. There the
norm on `D ^ r` that connects the two fields is defined place by place. Here it is given by a matrix
over `D`. We write `Θ = ∑ i, f i ⊗ g i` with the smallest number `r` of summands, and
`s a * f i = ∑ j, A a i j * x j` with coefficients in `D`. Let `W` be a matrix whose columns are a
basis of the linear relations between the `x j` over `D`. The entries of the matrix are the
determinants of the vectors `A a i` and the columns of `W`, in all choices of rows.
-/

@[expose] public section

open P0102 P0102.GVFHeight Matrix
open scoped TensorProduct

universe u w w' w''

namespace P0160

/-! ### Preparations -/

section Heights

variable {e : ℝ} {K : Type w} [Field K] (H : GVFHeight e K) {ι κ : Type*}

theorem mul_family_ne_zero {x : ι → K} {y : κ → K} (hx : x ≠ 0) (hy : y ≠ 0) :
    (fun p : ι × κ => x p.1 * y p.2) ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hy
  exact Function.ne_iff.2 ⟨(i, k), mul_ne_zero hi hk⟩

/-- The height of a tuple whose entries are sums of at most `r` entries of another tuple, up to the
sign. -/
theorem height_le_of_forall_fintype_sum [Finite ι] [Finite κ] {r : ℕ} {x : ι → K} {y : κ → K}
    (h : ∀ j, ∃ (β : Type u) (_ : Fintype β) (c : β → K), Fintype.card β ≤ r ∧
      (∀ b, c b = 0 ∨ ∃ i, c b = x i ∨ c b = -x i) ∧ y j = ∑ b, c b) :
    H.height y ≤ H.height x + H.rho * Real.log r := by
  refine H.height_le_of_forall_sum_rho fun j => ?_
  obtain ⟨β, _, c, h1, h2, h3⟩ := h j
  refine ⟨Finset.univ.toList.map c, by simpa using h1, fun a ha => ?_, ?_⟩
  · obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
    exact h2 b
  · rw [Finset.sum_map_toList, h3]

end Heights

section Minors

variable {K : Type*} [CommRing K] {J : Type*} {z : ℕ}

theorem minors_consCol_eq_sum (a : J → K) (W : Matrix J (Fin z) K) (I : Fin (z + 1) → J) :
    minors (consCol a W) I =
      ∑ k : Fin (z + 1), a (I k) * ((-1) ^ (k : ℕ) * minors W (I ∘ k.succAbove)) := by
  rw [minors, Matrix.det_succ_column_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  change (-1) ^ (k : ℕ) * a (I k) * minors W (I ∘ k.succAbove) = _
  ring

theorem minors_consCol_sum {ι : Type*} (s : Finset ι) (t : ι → K) (a : ι → J → K)
    (W : Matrix J (Fin z) K) (I : Fin (z + 1) → J) :
    minors (consCol (fun j => ∑ b ∈ s, t b * a b j) W) I =
      ∑ b ∈ s, t b * minors (consCol (a b) W) I := by
  simp only [minors_consCol_eq_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => mul_assoc _ _ _

/-- If the vector `x` is orthogonal to the columns of `W`, then the sum of the products of `x j` and
the determinants whose first row belongs to `j` has only one term. -/
theorem sum_mul_minors_consCol [Fintype J] (x a : J → K) (W : Matrix J (Fin z) K)
    (hx : ∀ l, ∑ j, x j * W j l = 0) (I : Fin z → J) :
    ∑ j, x j * minors (consCol a W) (Fin.cons j I) = (∑ j, x j * a j) * minors W I := by
  simp only [← rowDet_row, rowDet_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm, Fin.sum_univ_succ, Finset.sum_eq_zero (s := Finset.univ (α := Fin z)),
    add_zero, Finset.sum_mul]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [consCol_zero, mul_assoc]
    congr 2
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.zero_succAbove, consCol_succ]
    rfl
  · intro l _
    simp only [consCol_succ, ← mul_assoc]
    rw [← Finset.sum_mul, ← Finset.sum_mul, hx, zero_mul, zero_mul]

end Minors

theorem consCol_col {K J : Type*} {z : ℕ} (a : J → K) (W : Matrix J (Fin z) K) :
    (consCol a W).col = Fin.cons a W.col := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> rfl

section Relations

variable {K : Type*} [Field K] {J : Type*} [Finite J] {z : ℕ}

/-- A vector belongs to the span of the columns of `W` if and only if the minors of the matrix with
this additional column vanish. -/
theorem minors_consCol_eq_zero_iff {a : J → K} {W : Matrix J (Fin z) K}
    (hW : LinearIndependent K W.col) :
    minors (consCol a W) = 0 ↔ a ∈ Submodule.span K (Set.range W.col) := by
  rw [← not_iff_not, ← ne_eq, ← P0102.linearIndependent_col_iff, consCol_col,
    linearIndependent_finCons]
  exact ⟨fun h => h.2, fun h => ⟨hW, h⟩⟩

end Relations

theorem minors_map_ne_zero {K K' ι : Type*} [Field K] [Field K'] (φ : K →+* K') {r : ℕ}
    {B : Matrix ι (Fin r) K} (hB : minors B ≠ 0) : minors (B.map φ) ≠ 0 := by
  rw [minors_map]
  obtain ⟨μ, hμ⟩ := Function.ne_iff.1 hB
  exact Function.ne_iff.2 ⟨μ, (map_ne_zero φ).2 hμ⟩

/-! ### The inequality -/

section Tensor

variable {e : ℝ} {D : Type w} {U : Type w'} {V : Type w''} [Field D] [Field U] [Field V]
  [Algebra D U] [Algebra D V] {H : GVFHeight e U} {H' : GVFHeight e V} {C C' : ℝ}

/-- Two heights that agree on the tuples over `D` with the index sets `Fin n` agree on all tuples
over `D`. -/
theorem height_algebraMap_eq
    (hD : ∀ {n : ℕ} (x : Fin n → D), H.toFun (algebraMap D U ∘ x) = H'.toFun (algebraMap D V ∘ x))
    {ι : Type*} [Finite ι] (m : ι → D) :
    H.height (algebraMap D U ∘ m) = H'.height (algebraMap D V ∘ m) :=
  hD (m ∘ (Finite.equivFin ι).symm)

/-- **The inequality for an element of the tensor product.** -/
theorem height_add_height_le_of_tensor
    (hD : ∀ {n : ℕ} (x : Fin n → D), H.toFun (algebraMap D U ∘ x) = H'.toFun (algebraMap D V ∘ x))
    (hC : 0 ≤ C) (hC' : 0 ≤ C') (hU : HasEstimate (algebraMap D U) H C)
    (hV : HasEstimate (algebraMap D V) H' C') {Θ : U ⊗[D] V} (hΘ : Θ ≠ 0)
    {σ τ κ : Type*} {J : Type u} [Finite σ] [Finite τ] [Fintype J] [Finite κ] {s : σ → U}
    {t : τ → V} {x : J → U} {y : κ → V} (hs : s ≠ 0) (ht : t ≠ 0) {M : ℕ}
    (h : ∀ a b, ∃ (N : ℕ) (q : Fin N → J × κ), N ≤ M ∧
      (s a ⊗ₜ[D] t b) * Θ = ∑ k, x (q k).1 ⊗ₜ[D] y (q k).2) :
    H.height s + H'.height t ≤ H.height x + H'.height y + H'.rho * Real.log M +
      (C + C' + H.rho + 3 * H'.rho) * Real.log (Fintype.card J + 1) := by
  classical
  have hρ := H.rho_nonneg
  have hρ' := H'.rho_nonneg
  -- the representation of `Θ` with the smallest number of summands
  obtain ⟨n, f, g, hf, hg, hfg⟩ := exists_linearIndependent_tmul Θ
  obtain _ | n := n
  · exact (hΘ (by simpa using hfg)).elim
  obtain ⟨a₀, ha₀⟩ := Function.ne_iff.1 hs
  obtain ⟨b₀, hb₀⟩ := Function.ne_iff.1 ht
  have hmul (a b) : (s a ⊗ₜ[D] t b) * Θ = ∑ i, (s a * f i) ⊗ₜ[D] (t b * g i) := by
    rw [hfg, Finset.mul_sum]
    simp only [Algebra.TensorProduct.tmul_mul_tmul]
  have hf' : ∀ c : Fin (n + 1) → D, ∑ i, algebraMap D U (c i) * f i = 0 → c = 0 := fun c hc =>
    funext (Fintype.linearIndependent_iff.1 hf c (by simpa only [Algebra.smul_def] using hc))
  have hg' : ∀ c : Fin (n + 1) → D, ∑ i, algebraMap D V (c i) * g i = 0 → c = 0 := fun c hc =>
    funext (Fintype.linearIndependent_iff.1 hg c (by simpa only [Algebra.smul_def] using hc))
  have hf0 : f ≠ 0 := fun h0 => hf.ne_zero 0 (congrFun h0 0)
  have hg0 : g ≠ 0 := fun h0 => hg.ne_zero 0 (congrFun h0 0)
  -- the coefficients of `s a * f i`
  have hspan (a i) : s a * f i ∈ Submodule.span D (Set.range x) := by
    obtain ⟨N, q, -, hq⟩ := h a b₀
    have h1 : LinearIndependent D fun i => t b₀ * g i :=
      hg.map' (LinearMap.mulLeft D (t b₀)) (LinearMap.ker_eq_bot.2 (mul_right_injective₀ hb₀))
    refine Submodule.span_mono ?_ (mem_span_of_sum_tmul_eq h1 ((hmul a b₀).symm.trans hq) i)
    rintro _ ⟨k, rfl⟩
    exact ⟨(q k).1, rfl⟩
  choose A hA using fun a i => (Submodule.mem_span_range_iff_exists_fun D).1 (hspan a i)
  have hx0 : x ≠ 0 := by
    rintro rfl
    have h1 := hA a₀ 0
    simp only [Pi.zero_apply, smul_zero, Finset.sum_const_zero] at h1
    exact mul_ne_zero ha₀ (hf.ne_zero 0) h1.symm
  -- the relations between the `x j`
  let Z : Submodule D (J → D) := LinearMap.ker (Fintype.linearCombination D x)
  have hZ {a : J → D} : a ∈ Z ↔ ∑ j, a j • x j = 0 := by
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply]
  let z := Module.finrank D Z
  let ζ : Module.Basis (Fin z) D Z := Module.finBasis D Z
  let W : Matrix J (Fin z) D := Matrix.of fun j l => (ζ l : J → D) j
  have hWcol : LinearIndependent D W.col :=
    ζ.linearIndependent.map' Z.subtype (Submodule.ker_subtype Z)
  have hWZ {a : J → D} : minors (consCol a W) = 0 ↔ a ∈ Z := by
    rw [minors_consCol_eq_zero_iff hWcol]
    have h1 : Submodule.span D (Set.range W.col) = Z := by
      have h2 := congrArg (Submodule.map Z.subtype) ζ.span_eq
      rw [Submodule.map_span, ← Set.range_comp, Submodule.map_subtype_top] at h2
      exact h2
    rw [h1]
  have hz : z ≤ Fintype.card J := by
    have h1 := Submodule.finrank_le Z
    rwa [Module.finrank_fintype_fun_eq_card] at h1
  -- the matrix that gives the norm
  let Y : Matrix (σ × (Fin (z + 1) → J)) (Fin (n + 1)) D :=
    Matrix.of fun p i => minors (consCol (A p.1 i) W) p.2
  have hcomb (c : Fin (n + 1) → D) (h0 : ∑ i, c i • ∑ j, A a₀ i j • x j = 0) : c = 0 := by
    refine funext (Fintype.linearIndependent_iff.1 hf c ?_)
    simp only [hA, ← mul_smul_comm] at h0
    rw [← Finset.mul_sum] at h0
    exact (mul_eq_zero.1 h0).resolve_left ha₀
  have hYcol : LinearIndependent D Y.col := by
    refine Fintype.linearIndependent_iff.2 fun c hc => congrFun (hcomb c ?_)
    have h1 : minors (consCol (fun j => ∑ i, c i * A a₀ i j) W) = 0 := by
      ext I
      rw [minors_consCol_sum]
      have h2 := congrFun hc (a₀, I)
      simpa [Finset.sum_apply, Y] using h2
    have h2 := hZ.1 (hWZ.1 h1)
    simp only [Finset.sum_smul, mul_smul] at h2
    rw [Finset.sum_comm] at h2
    simpa only [Finset.smul_sum] using h2
  have hn : n + 1 ≤ Fintype.card J := by
    have h1 : LinearIndependent D (A a₀) := by
      refine Fintype.linearIndependent_iff.2 fun c hc => congrFun (hcomb c ?_)
      simp only [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      have h2 := congrFun hc j
      rw [Finset.sum_apply] at h2
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h2
      rw [← Finset.sum_smul, h2, zero_smul]
    have h2 := h1.fintype_card_le_finrank
    rwa [Fintype.card_fin, Module.finrank_fintype_fun_eq_card] at h2
  have hY0 : minors Y ≠ 0 := P0102.linearIndependent_col_iff.1 hYcol
  have hW0 : minors W ≠ 0 := P0102.linearIndependent_col_iff.1 hWcol
  let φ := algebraMap D U
  let ψ := algebraMap D V
  have hYU := minors_map_ne_zero φ hY0
  have hYV := minors_map_ne_zero ψ hY0
  have hWU := minors_map_ne_zero φ hW0
  have hWV := minors_map_ne_zero ψ hW0
  have hP : H.plucker (Y.map φ) = H'.plucker (Y.map ψ) := by
    rw [plucker, plucker, minors_map, minors_map]
    exact height_algebraMap_eq hD _
  have hQ : H.plucker (W.map φ) = H'.plucker (W.map ψ) := by
    rw [plucker, plucker, minors_map, minors_map]
    exact height_algebraMap_eq hD _
  -- the two estimates
  have h1 := hU.of_finite hYcol hf'
  have h2 := hV.dual hYcol hg'
  have hdet : rowDet f (Y.map φ) ≠ 0 := rowDet_ne_zero hYU hf0
  have hsum : (fun p => ∑ i, ψ (Y p i) * g i) ≠ 0 := sum_mul_ne_zero hYV hg0
  -- the bound for the height of the map that is given by the `f i`
  have h3 : H.height s + H.plucker (W.map φ) + H.height (rowDet f (Y.map φ)) ≤
      H.height x + H.plucker (Y.map φ) + H.rho * Real.log (Fintype.card J) := by
    rw [plucker, plucker, ← H.height_prod hs hWU,
      ← H.height_prod (mul_family_ne_zero hs hWU) hdet, ← H.height_prod hx0 hYU]
    refine height_le_of_forall_fintype_sum H fun p => ?_
    obtain ⟨⟨a, I⟩, ρ⟩ := p
    refine ⟨J, inferInstance, fun j => x j * minors (Y.map φ) (Fin.cons (a, Fin.cons j I) ρ),
      le_rfl, fun j => .inr ⟨(j, Fin.cons (a, Fin.cons j I) ρ), .inl rfl⟩, ?_⟩
    have h4 (i) : s a * minors (W.map φ) I * f i =
        ∑ j, x j * Y.map φ (a, Fin.cons j I) i := by
      have h5 := sum_mul_minors_consCol x (φ ∘ A a i) (W.map φ) (fun l => by
        have h6 := hZ.1 (ζ l).2
        simp only [Algebra.smul_def] at h6
        exact (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans h6) I
      rw [← consCol_map, minors_map] at h5
      refine Eq.trans ?_ h5.symm
      have h6 := hA a i
      simp only [Algebra.smul_def, mul_comm (algebraMap D U _)] at h6
      rw [show (∑ j, x j * (φ ∘ A a i) j) = s a * f i from h6]
      ring
    change s a * minors (W.map φ) I * rowDet f (Y.map φ) ρ = _
    rw [← rowDet_mul, funext h4, rowDet_sum]
    exact Finset.sum_congr rfl fun j _ => congrArg (x j * ·) (rowDet_row _ _ _)
  -- the bound for the height of the map that is given by the `g i`
  have h4 : H'.height t + H'.height (fun p => ∑ i, ψ (Y p i) * g i) ≤
      H'.height y + H'.plucker (W.map ψ) + H'.rho * Real.log ((z + 1) * M : ℕ) := by
    have hy0 : y ≠ 0 := by
      rintro rfl
      obtain ⟨N, q, -, hq⟩ := h a₀ b₀
      have h5 : (s a₀ ⊗ₜ[D] t b₀) * Θ = 0 := by simpa using hq
      refine hΘ ?_
      have h6 := congrArg (((s a₀)⁻¹ ⊗ₜ[D] (t b₀)⁻¹) * ·) h5
      simpa only [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, inv_mul_cancel₀ ha₀,
        inv_mul_cancel₀ hb₀, ← Algebra.TensorProduct.one_def, one_mul, mul_zero] using h6
    rw [plucker, ← H'.height_prod ht hsum, ← H'.height_prod hy0 hWV]
    refine height_le_of_forall_fintype_sum H' fun p => ?_
    obtain ⟨b, a, I⟩ := p
    obtain ⟨N, q, hN, hq⟩ := h a b
    let c (j : J) : V := ∑ k, if (q k).1 = j then y (q k).2 else 0
    let v (j : J) : V := ∑ i, (t b * g i) * (ψ ∘ A a i) j
    -- the vectors `c` and `v` differ by a combination of relations between the `x j`
    have hδ : ∑ j, x j ⊗ₜ[D] (c j - v j) = 0 := by
      simp only [TensorProduct.tmul_sub, Finset.sum_sub_distrib]
      have h5 : ∑ j, x j ⊗ₜ[D] c j = ∑ k, x (q k).1 ⊗ₜ[D] y (q k).2 := by
        simp only [c, TensorProduct.tmul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_eq_single (q k).1 (fun j _ hj => by
          rw [ite_eq_right (Ne.symm hj), TensorProduct.tmul_zero]) (by simp), ite_eq_left rfl]
      have h6 : ∑ j, x j ⊗ₜ[D] v j = ∑ i, (s a * f i) ⊗ₜ[D] (t b * g i) := by
        simp only [v, TensorProduct.tmul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hA a i, TensorProduct.sum_tmul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [TensorProduct.smul_tmul, Algebra.smul_def, mul_comm]
        rfl
      rw [h5, h6, ← hq, hmul, sub_self]
    obtain ⟨k, B, r, hr, hB⟩ :=
      TensorProduct.vanishesTrivially_of_sum_tmul_eq_zero_of_rTensor_injective D
        (Module.Flat.rTensor_preserves_injective_linearMap _ (Submodule.subtype_injective _)) hδ
    have h5 : minors (consCol (fun j => c j - v j) (W.map ψ)) I = 0 := by
      have h6 : (fun j => c j - v j) = fun j => ∑ l, r l * (ψ ∘ fun j => B j l) j := by
        funext j
        refine (hr j).trans (Finset.sum_congr rfl fun l _ => ?_)
        rw [Algebra.smul_def, mul_comm]
        rfl
      rw [h6, minors_consCol_sum]
      refine Finset.sum_eq_zero fun l _ => ?_
      have h7 : minors (consCol (fun j => B j l) W) = 0 := hWZ.2 (hZ.2 (hB l))
      rw [← consCol_map, minors_map, h7]
      simp
    have hcv : minors (consCol c (W.map ψ)) I = minors (consCol v (W.map ψ)) I := by
      rw [minors_consCol_eq_sum] at h5 ⊢
      rw [minors_consCol_eq_sum, ← sub_eq_zero, ← h5, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => (sub_mul _ _ _).symm
    have hv : minors (consCol v (W.map ψ)) I = t b * ∑ i, ψ (Y (a, I) i) * g i := by
      rw [minors_consCol_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← consCol_map, minors_map]
      change t b * g i * ψ (Y (a, I) i) = _
      ring
    refine ⟨Fin (z + 1) × Fin N, inferInstance, fun m =>
      (if (q m.2).1 = I m.1 then y (q m.2).2 else 0) *
        ((-1) ^ (m.1 : ℕ) * minors (W.map ψ) (I ∘ m.1.succAbove)), ?_, fun m => ?_, ?_⟩
    · simpa [Fintype.card_prod] using Nat.mul_le_mul_left (z + 1) hN
    · by_cases hm : (q m.2).1 = I m.1
      · refine .inr ⟨((q m.2).2, I ∘ m.1.succAbove), ?_⟩
        rcases neg_one_pow_eq_or V (m.1 : ℕ) with h6 | h6 <;> simp [hm, h6]
      · exact .inl (by simp [hm])
    · change t b * ∑ i, ψ (Y (a, I) i) * g i = _
      rw [← hv, ← hcv, minors_consCol_eq_sum, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_mul _ _ _
  have hJ : (0 : ℝ) < Fintype.card J := by exact_mod_cast (Nat.succ_pos n).trans_le hn
  have h5 : Real.log ((z + 1) * M : ℕ) ≤ Real.log (Fintype.card J + 1) + Real.log M := by
    have h6 : (z + 1 : ℝ) ≤ Fintype.card J + 1 := by exact_mod_cast Nat.succ_le_succ hz
    have h7 := Real.log_le_log (by positivity) h6
    obtain rfl | hM := M.eq_zero_or_pos
    · simpa using Real.log_nonneg (show (1 : ℝ) ≤ Fintype.card J + 1 by linarith)
    · push_cast
      rw [Real.log_mul (by positivity) (by positivity)]
      linarith
  have h6 : Real.log (Fintype.card J) ≤ Real.log (Fintype.card J + 1) :=
    Real.log_le_log hJ (by linarith)
  have h7 : Real.log (n + 1) ≤ Real.log (Fintype.card J + 1) := by
    refine Real.log_le_log (by positivity) ?_
    have h8 : (n + 1 : ℝ) ≤ Fintype.card J := by exact_mod_cast hn
    linarith
  have hn0 : (0 : ℝ) < n + 1 := by positivity
  rw [← hP] at h2
  rw [← hQ] at h4
  have h8 : H.plucker (Y.map φ) ≤ H.height (rowDet f (Y.map φ)) +
      H'.height (fun p => ∑ i, ψ (Y p i) * g i) + (C + C' + 2 * H'.rho) * Real.log (n + 1) := by
    refine le_of_mul_le_mul_left ?_ hn0
    change (n : ℝ) * H.plucker (Y.map φ) ≤ _ at h1
    change H.plucker (Y.map φ) ≤ _ at h2
    linarith
  have h9 := mul_le_mul_of_nonneg_left h5 hρ'
  have h10 := mul_le_mul_of_nonneg_left h6 hρ
  have h11 := mul_le_mul_of_nonneg_left h7 (show 0 ≤ C + C' + 2 * H'.rho by positivity)
  linarith

end Tensor

end P0160
