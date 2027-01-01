module

public import Formalized.P0102.FunctionField.Minors
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.BigOperators.Field

/-!
# Reduced bases of subspaces over a field of rational functions

Let `k` be a field and let `Z` be a matrix over `k(t)` with `r` linearly independent columns.
The column space of `Z` has a basis of vectors of polynomials, the columns of a matrix `U`, with
two properties (`P0102.exists_reduced`).

* No irreducible polynomial divides all minors of size `r` of `U`.
* Let `dⱼ` be the largest degree of an entry of the `j`-th column, and let the leading matrix of
  `U` consist of the coefficients of `t ^ dⱼ` in the entries of the `j`-th column. The columns of
  the leading matrix are linearly independent over `k`.

Then all minors of `U` have a degree of at most `∑ dⱼ`, and one of them has this degree
(`P0102.natDegree_minors_le`, `P0102.exists_natDegree_minors_eq`).

The proof takes a matrix `U` for which first the largest degree of a minor and then the sum of the
`dⱼ` is as small as possible. If an irreducible polynomial `π` divides all minors, then the columns
are linearly dependent modulo `π`, so some combination of the columns with a coefficient `1` is
divisible by `π`, and one replaces a column by the quotient: all minors are divided by `π`. If the
columns of the leading matrix are linearly dependent, then one subtracts from a column of the
largest degree a combination of the other columns such that the degree becomes smaller: the minors
do not change.

This is the theorem of Birkhoff and Grothendieck on vector bundles on the projective line, in the
language of matrices (column reduced matrices of polynomials).
-/

@[expose] public section

open Polynomial

universe u

namespace P0102

variable {k : Type u} [Field k] {ι : Type*} [Fintype ι] {r : ℕ}

/-- The largest degree of an entry of the `j`-th column. -/
def colDeg (U : Matrix ι (Fin r) k[X]) (j : Fin r) : ℕ :=
  Finset.univ.sup fun i => (U i j).natDegree

/-- The leading matrix: the coefficients of `t ^ dⱼ` in the `j`-th column, where `dⱼ` is the
largest degree of an entry of this column. -/
def lead (U : Matrix ι (Fin r) k[X]) : Matrix ι (Fin r) k :=
  Matrix.of fun i j => (U i j).coeff (colDeg U j)

theorem natDegree_le_colDeg (U : Matrix ι (Fin r) k[X]) (i : ι) (j : Fin r) :
    (U i j).natDegree ≤ colDeg U j :=
  Finset.le_sup (f := fun i => (U i j).natDegree) (Finset.mem_univ i)

/-- The coefficient of a product of polynomials in the sum of bounds for the degrees. -/
theorem coeff_prod_sum {κ : Type*} (s : Finset κ) (p : κ → k[X]) (n : κ → ℕ)
    (h : ∀ j ∈ s, (p j).natDegree ≤ n j) :
    (∏ j ∈ s, p j).coeff (∑ j ∈ s, n j) = ∏ j ∈ s, (p j).coeff (n j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha,
      coeff_mul_add_eq_of_natDegree_le (h a (Finset.mem_insert_self a s))
        ((natDegree_prod_le s p).trans (Finset.sum_le_sum fun j hj =>
          h j (Finset.mem_insert_of_mem hj))),
      ih fun j hj => h j (Finset.mem_insert_of_mem hj)]

/-- The minors of a matrix of polynomials have a degree of at most the sum of the degrees of the
columns. -/
theorem natDegree_minors_le (U : Matrix ι (Fin r) k[X]) (f : Fin r → ι) :
    (minors U f).natDegree ≤ ∑ j, colDeg U j := by
  rw [minors, Matrix.det_apply']
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  rw [← map_intCast (C : k →+* k[X])]
  refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  exact Finset.sum_le_sum fun j _ => natDegree_le_colDeg U _ j

/-- The coefficient of a minor in the degree `∑ dⱼ` is the minor of the leading matrix. -/
theorem coeff_minors (U : Matrix ι (Fin r) k[X]) (f : Fin r → ι) :
    (minors U f).coeff (∑ j, colDeg U j) = minors (lead U) f := by
  rw [minors, minors, Matrix.det_apply', Matrix.det_apply', finsetSum_coeff]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← map_intCast (C : k →+* k[X]), coeff_C_mul]
  congr 1
  exact coeff_prod_sum Finset.univ (fun j => U (f (σ j)) j) (colDeg U)
    fun j _ => natDegree_le_colDeg U _ j

/-- If the columns of the leading matrix are linearly independent, then some minor has the degree
`∑ dⱼ`. -/
theorem exists_natDegree_minors_eq {U : Matrix ι (Fin r) k[X]}
    (hU : LinearIndependent k (lead U).col) :
    ∃ f : Fin r → ι, (minors U f).natDegree = ∑ j, colDeg U j := by
  obtain ⟨f, hf⟩ := Function.ne_iff.1 (GVFHeight.minors_ne_zero hU)
  refine ⟨f, le_antisymm (natDegree_minors_le U f) (le_natDegree_of_ne_zero ?_)⟩
  rwa [coeff_minors]

/-- The column space of a matrix over `k(t)` has a basis of vectors of polynomials. -/
theorem exists_polynomial_matrix (Z : Matrix ι (Fin r) (RatFunc k))
    (hZ : LinearIndependent (RatFunc k) Z.col) :
    ∃ (U : Matrix ι (Fin r) k[X]) (C : Matrix (Fin r) (Fin r) (RatFunc k)),
      Z * C = U.map (algebraMap k[X] (RatFunc k)) ∧ minors U ≠ 0 := by
  classical
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors k[X])
    fun q : ι × Fin r => Z q.1 q.2
  choose U hU using fun i j => hb (i, j)
  have hb0 : algebraMap k[X] (RatFunc k) b ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective k)).2 (nonZeroDivisors.coe_ne_zero b)
  have h1 : Z * Matrix.diagonal (fun _ : Fin r => algebraMap k[X] (RatFunc k) b) =
      (Matrix.of U).map (algebraMap k[X] (RatFunc k)) := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.map_apply, Matrix.of_apply, hU, Algebra.smul_def, mul_comm]
  refine ⟨Matrix.of U, _, h1, fun h0 => ?_⟩
  have h2 := minors_mul_right Z (Matrix.diagonal fun _ : Fin r => algebraMap k[X] (RatFunc k) b)
  rw [h1, minors_map (algebraMap k[X] (RatFunc k)), h0, Matrix.det_diagonal,
    Finset.prod_const] at h2
  obtain ⟨f, hf⟩ := Function.ne_iff.1 (GVFHeight.minors_ne_zero hZ)
  have h3 := congrFun h2 f
  simp only [Function.comp_apply, Pi.zero_apply, map_zero] at h3
  exact mul_ne_zero (pow_ne_zero _ hb0) hf h3.symm

omit [Fintype ι] in
/-- If a column is multiplied with `s`, then all minors are multiplied with `s`. -/
theorem minors_updateCol_smul {A : Type*} [CommRing A] (U : Matrix ι (Fin r) A) (j : Fin r)
    (s : A) (v : ι → A) (f : Fin r → ι) :
    minors (U.updateCol j (s • v)) f = s * minors (U.updateCol j v) f := by
  have e3 : (U.updateCol j (s • v)).submatrix f id =
      (U.submatrix f id).updateCol j (s • (v ∘ f)) := by
    ext i j'
    by_cases hj : j' = j
    · subst hj
      simp
    · simp [Matrix.updateCol_ne hj]
  have e4 : (U.updateCol j v).submatrix f id = (U.submatrix f id).updateCol j (v ∘ f) := by
    ext i j'
    by_cases hj : j' = j
    · subst hj
      simp
    · simp [Matrix.updateCol_ne hj]
  rw [minors, minors, e3, e4, Matrix.det_updateCol_smul]

/-- If an irreducible polynomial `π` divides all minors of a matrix of polynomials, then a change
of the basis of the column space divides all minors by `π`. -/
theorem exists_minors_eq_mul {U : Matrix ι (Fin r) k[X]} {π : k[X]} (hπ : Irreducible π)
    (h : ∀ f, π ∣ minors U f) :
    ∃ (U' : Matrix ι (Fin r) k[X]) (A : Matrix (Fin r) (Fin r) (RatFunc k)),
      U.map (algebraMap k[X] (RatFunc k)) * A = U'.map (algebraMap k[X] (RatFunc k)) ∧
        ∀ f, minors U f = π * minors U' f := by
  classical
  have : Fact (Irreducible π) := ⟨hπ⟩
  have h1 : minors (U.map (AdjoinRoot.mk π)) = 0 := by
    rw [minors_map (AdjoinRoot.mk π) U]
    funext f
    exact AdjoinRoot.mk_eq_zero.2 (h f)
  have h2 : ¬LinearIndependent (AdjoinRoot π) (U.map (AdjoinRoot.mk π)).col := fun hli =>
    GVFHeight.minors_ne_zero hli h1
  obtain ⟨g, hg, j₀, hj₀⟩ := Fintype.not_linearIndependent_iff.1 h2
  choose a₀ ha₀ using fun j => AdjoinRoot.mk_surjective (g := π) (g j / g j₀)
  let a : Fin r → k[X] := Function.update a₀ j₀ 1
  have ha1 : a j₀ = 1 := Function.update_self ..
  have ha (j : Fin r) : AdjoinRoot.mk π (a j) = g j / g j₀ := by
    by_cases hj : j = j₀
    · subst hj
      rw [ha1, map_one, div_self hj₀]
    · rw [show a j = a₀ j from Function.update_of_ne hj _ _, ha₀]
  have hdvd (i : ι) : π ∣ U.mulVec a i := by
    rw [← AdjoinRoot.mk_eq_zero, Matrix.mulVec, dotProduct, map_sum]
    have h3 := congrFun hg i
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, Matrix.map_apply, smul_eq_mul,
      Pi.zero_apply] at h3
    calc ∑ j, AdjoinRoot.mk π (U i j * a j)
        = (∑ j, g j * AdjoinRoot.mk π (U i j)) / g j₀ := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_mul, ha]
          ring
      _ = 0 := by rw [h3, zero_div]
  choose v hv using hdvd
  have hπ0 : algebraMap k[X] (RatFunc k) π ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective k)).2 hπ.ne_zero
  refine ⟨U.updateCol j₀ v, (1 : Matrix (Fin r) (Fin r) (RatFunc k)).updateCol j₀
    (fun j => algebraMap k[X] (RatFunc k) (a j) / algebraMap k[X] (RatFunc k) π), ?_, fun f => ?_⟩
  · rw [← updateCol_mulVec]
    ext i j
    by_cases hj : j = j₀
    · subst hj
      have h4 := congrArg (algebraMap k[X] (RatFunc k)) (hv i)
      rw [Matrix.mulVec, dotProduct, map_sum] at h4
      simp only [map_mul] at h4
      simp only [Matrix.updateCol_self, Matrix.map_apply, Matrix.mulVec, dotProduct]
      rw [Finset.sum_congr rfl fun j _ => (mul_div_assoc _ _ _).symm, ← Finset.sum_div, h4,
        mul_div_cancel_left₀ _ hπ0]
    · simp [Matrix.updateCol_ne hj]
  · have e2 := congrFun (minors_updateCol_mulVec U j₀ a) f
    rw [ha1, one_mul, show U.mulVec a = π • v from funext hv, minors_updateCol_smul] at e2
    exact e2.symm

/-- If the columns of the leading matrix are linearly dependent, then a change of the basis of the
column space makes the sum of the degrees of the columns smaller and does not change the minors. -/
theorem exists_sum_colDeg_lt {U : Matrix ι (Fin r) k[X]} (hU : minors U ≠ 0)
    (h : ¬LinearIndependent k (lead U).col) :
    ∃ (U' : Matrix ι (Fin r) k[X]) (A : Matrix (Fin r) (Fin r) (RatFunc k)),
      U.map (algebraMap k[X] (RatFunc k)) * A = U'.map (algebraMap k[X] (RatFunc k)) ∧
        minors U' = minors U ∧ ∑ j, colDeg U' j < ∑ j, colDeg U j := by
  classical
  obtain ⟨g, hg, j₁, hj₁⟩ := Fintype.not_linearIndependent_iff.1 h
  obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun j => g j ≠ 0)
    (colDeg U) ⟨j₁, by simp [hj₁]⟩
  have hg0 : g j₀ ≠ 0 := (Finset.mem_filter.1 hj₀).2
  have hle (j : Fin r) (hj : g j ≠ 0) : colDeg U j ≤ colDeg U j₀ := hmax j (by simp [hj])
  let c : Fin r → k[X] := fun j => C (g j / g j₀) * X ^ (colDeg U j₀ - colDeg U j)
  have hc0 : c j₀ = 1 := by simp [c, div_self hg0]
  have hw (i : ι) : (U.mulVec c i).natDegree ≤ colDeg U j₀ := by
    refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
    by_cases hj : g j = 0
    · simp [c, hj]
    · calc natDegree (U i j * c j) ≤ natDegree (U i j) + natDegree (c j) := natDegree_mul_le
        _ ≤ colDeg U j + (colDeg U j₀ - colDeg U j) :=
          add_le_add (natDegree_le_colDeg U i j) (natDegree_C_mul_X_pow_le _ _)
        _ = colDeg U j₀ := Nat.add_sub_cancel' (hle j hj)
  have hw0 (i : ι) : (U.mulVec c i).coeff (colDeg U j₀) = 0 := by
    change (∑ j, U i j * c j).coeff _ = 0
    rw [finsetSum_coeff]
    have h1 (j : Fin r) : (U i j * c j).coeff (colDeg U j₀) = g j * lead U i j / g j₀ := by
      by_cases hj : g j = 0
      · simp [c, hj]
      · rw [show U i j * c j = C (g j / g j₀) * U i j * X ^ (colDeg U j₀ - colDeg U j) by
          simp only [c]; ring, coeff_mul_X_pow', ite_eq_left (Nat.sub_le _ _),
          Nat.sub_sub_self (hle j hj), coeff_C_mul]
        simp only [lead, Matrix.of_apply]
        ring
    rw [Finset.sum_congr rfl fun j _ => h1 j, ← Finset.sum_div]
    have h2 := congrFun hg i
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, smul_eq_mul,
      Pi.zero_apply] at h2
    rw [h2, zero_div]
  have hm : minors (U.updateCol j₀ (U.mulVec c)) = minors U := by
    rw [minors_updateCol_mulVec]
    funext f
    rw [hc0, one_mul]
  refine ⟨U.updateCol j₀ (U.mulVec c), (1 : Matrix (Fin r) (Fin r) (RatFunc k)).updateCol j₀
    (algebraMap k[X] (RatFunc k) ∘ c), ?_, hm, ?_⟩
  · rw [← updateCol_mulVec]
    ext i j
    by_cases hj : j = j₀
    · subst hj
      simp only [Matrix.updateCol_self, Matrix.map_apply]
      exact (RingHom.map_mulVec (algebraMap k[X] (RatFunc k)) U c i).symm
    · simp [Matrix.updateCol_ne hj]
  · have hpos : 0 < colDeg U j₀ := by
      by_contra h0
      have h0' : colDeg U j₀ = 0 := by omega
      have hw' (i : ι) : U.mulVec c i = 0 := by
        have h3 := hw i
        have h4 := hw0 i
        rw [h0'] at h3 h4
        rw [eq_C_of_natDegree_le_zero h3, h4, C_0]
      apply hU
      rw [← hm]
      funext f
      exact Matrix.det_eq_zero_of_column_eq_zero j₀ fun i => by simp [hw']
    have hlt : colDeg (U.updateCol j₀ (U.mulVec c)) j₀ < colDeg U j₀ := by
      rw [colDeg, Finset.sup_lt_iff (by simpa using hpos)]
      intro i _
      simp only [Matrix.updateCol_self]
      refine lt_of_le_of_ne (hw i) fun heq => ?_
      have h5 : (U.mulVec c i).leadingCoeff = 0 := by
        rw [leadingCoeff, heq]
        exact hw0 i
      rw [leadingCoeff_eq_zero] at h5
      rw [h5, natDegree_zero] at heq
      omega
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨j₀, Finset.mem_univ _, hlt⟩
    by_cases hj : j = j₀
    · subst hj
      exact hlt.le
    · simp [colDeg, Matrix.updateCol_ne hj]

/-- The column space of a matrix over `k(t)` with linearly independent columns has a basis of
vectors of polynomials such that no irreducible polynomial divides all minors and such that the
columns of the leading matrix are linearly independent. -/
theorem exists_reduced (Z : Matrix ι (Fin r) (RatFunc k))
    (hZ : LinearIndependent (RatFunc k) Z.col) :
    ∃ (U : Matrix ι (Fin r) k[X]) (C : Matrix (Fin r) (Fin r) (RatFunc k)), C.det ≠ 0 ∧
      Z * C = U.map (algebraMap k[X] (RatFunc k)) ∧
        (∀ π : k[X], Irreducible π → ∃ f, ¬π ∣ minors U f) ∧
          LinearIndependent k (lead U).col := by
  classical
  obtain ⟨U₀, C₀, h₀, hm₀⟩ := exists_polynomial_matrix Z hZ
  let P : Matrix ι (Fin r) k[X] → Prop := fun U =>
    ∃ C : Matrix (Fin r) (Fin r) (RatFunc k),
      Z * C = U.map (algebraMap k[X] (RatFunc k)) ∧ minors U ≠ 0
  let Φ : Matrix ι (Fin r) k[X] → ℕ := fun U =>
    Finset.univ.sup fun f : Fin r → ι => (minors U f).natDegree
  have hex1 : ∃ n, ∃ U, P U ∧ Φ U = n := ⟨_, U₀, ⟨C₀, h₀, hm₀⟩, rfl⟩
  obtain ⟨U₁, hP₁, hΦ₁⟩ := Nat.find_spec hex1
  have hmin1 (U : Matrix ι (Fin r) k[X]) (hU : P U) : Nat.find hex1 ≤ Φ U :=
    Nat.find_min' hex1 ⟨U, hU, rfl⟩
  have hex2 : ∃ n, ∃ U, P U ∧ Φ U = Nat.find hex1 ∧ ∑ j, colDeg U j = n :=
    ⟨_, U₁, hP₁, hΦ₁, rfl⟩
  obtain ⟨U, hP, hΦ, hS⟩ := Nat.find_spec hex2
  have hmin2 (U' : Matrix ι (Fin r) k[X]) (hU : P U') (hΦ' : Φ U' = Nat.find hex1) :
      Nat.find hex2 ≤ ∑ j, colDeg U' j := Nat.find_min' hex2 ⟨U', hU, hΦ', rfl⟩
  obtain ⟨C, hC, hm⟩ := hP
  obtain ⟨f₁, hf₁⟩ := Function.ne_iff.1 hm
  have hdet : C.det ≠ 0 := by
    intro h0
    have h1 := congrFun (minors_mul_right Z C) f₁
    rw [hC, minors_map (algebraMap k[X] (RatFunc k)) U, h0, zero_mul] at h1
    exact hf₁ (RatFunc.algebraMap_injective k (h1.trans (map_zero _).symm))
  refine ⟨U, C, hdet, hC, fun π hπ => ?_, ?_⟩
  · by_contra hall
    push Not at hall
    obtain ⟨U', A, hA, hmin⟩ := exists_minors_eq_mul hπ hall
    have hf₁' : minors U' f₁ ≠ 0 := fun h0 => hf₁ (by rw [hmin, h0, mul_zero]; rfl)
    have hP' : P U' := ⟨C * A, by rw [← Matrix.mul_assoc, hC, hA], Function.ne_iff.2 ⟨f₁, hf₁'⟩⟩
    have hdeg (f : Fin r → ι) (hf : minors U' f ≠ 0) :
        (minors U' f).natDegree + 1 ≤ Φ U := by
      have h1 : (minors U f).natDegree ≤ Φ U :=
        Finset.le_sup (f := fun f : Fin r → ι => (minors U f).natDegree) (Finset.mem_univ f)
      rw [hmin, natDegree_mul hπ.ne_zero hf] at h1
      have h2 := hπ.natDegree_pos
      omega
    have hlt : Φ U' < Φ U := by
      have hpos : 0 < Φ U := by have := hdeg f₁ hf₁'; omega
      refine (Finset.sup_lt_iff (by simpa using hpos)).2 fun f _ => ?_
      by_cases hf : minors U' f = 0
      · rw [hf, natDegree_zero]
        exact hpos
      · have := hdeg f hf
        omega
    have := hmin1 U' hP'
    omega
  · by_contra hli
    obtain ⟨U', A, hA, hmin, hlt⟩ := exists_sum_colDeg_lt hm hli
    have hP' : P U' := ⟨C * A, by rw [← Matrix.mul_assoc, hC, hA], hmin ▸ hm⟩
    have hΦ' : Φ U' = Nat.find hex1 := by
      rw [← hΦ]
      simp only [Φ, hmin]
    have := hmin2 U' hP' hΦ'
    omega

end P0102
