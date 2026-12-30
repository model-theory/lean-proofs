module

public import Formalized.P0102.ConstantField
public import Formalized.P0102.Polynomial
public import Formalized.P0102.StandardF
public import Formalized.P0102.V4.Basic
public import Formalized.Common.GaugedLogic.ModelCompanion
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# The easy implications of the linear criterion

Let `K` be a globally valued field. This file contains the implications of the linear criterion
that do not use the geometry (Lemma 2.3 and Proposition 2.11 of the paper on P0102).

* An existentially closed globally valued field is algebraically closed and contains an element of
  positive height.
* If `K` is existentially closed in an extension `L`, then the linear systems over `K` have no
  smaller solutions in `L` (`LinearEC`).
* If the linear systems over `K` have no smaller solutions in `L`, then every bound for the defect
  of `L` in a rank `r` holds for `K`. For the proof let `W` be a subspace of dimension `r` over
  `K`, the kernel of a matrix `D`. A basis of small height of the kernel of `D` over `L` is brought
  back to `K` one vector after the other: each vector is a solution of the system `D x = 0`,
  `f(x) = 1`, where `f` is a linear form over `K` that vanishes on the vectors that are already
  found.
-/

@[expose] public section

open FirstOrder GaugedLogic

universe w w'

namespace P0102.GVFHeight

variable {e : ℝ} {K : Type w} [Field K] {H : GVFHeight e K}

/-- An existentially closed globally valued field is algebraically closed and contains an element
of positive height. This is Lemma 2.3 of the paper. -/
theorem isAlgClosed_and_exists_ht_pos (h : IsExistentiallyClosedModel (GVFAx e) H.toStr) :
    IsAlgClosed K ∧ ∃ x, 0 < H.ht x := by
  constructor
  · -- the height extends to the algebraic closure
    obtain ⟨H', hH'⟩ := H.exists_algebraicClosure
    exact isAlgClosed_of_isExistentiallyClosed hH' (h.2 H'.toStr H'.models_GVFAx _)
  · -- if the height is trivial, then it extends to `K(t)^alg` with `ht t = 1`
    by_contra h1
    push Not at h1
    have h2 (z : K) : H.ht z = 0 := le_antisymm (h1 z) (H.ht_nonneg z)
    have he : 0 ≤ e := H.error_nonneg
    have h3 {n : ℕ} (x : Fin n → K) : ((heightAlgFun K).ofLE he).toFun
        (algebraMap K (AlgFun K) ∘ x) = H.toFun x := by
      by_cases hx : x = 0
      · rw [hx, H.toFun_zero]
        refine Eq.trans (congrArg _ (funext fun i => ?_)) (GVFHeight.toFun_zero _ n)
        exact map_zero _
      · exact (heightAlgFun_algebraMap K hx).trans (H.toFun_eq_zero h2 hx).symm
    have h4 := h.2 ((heightAlgFun K).ofLE he).toStr (GVFHeight.models_GVFAx _)
      (H.toEmb _ _ h3)
    obtain ⟨a, -, -, h5⟩ := exists_eval_of_isExistentiallyClosed_of_finite h3 h4
      (fun _ : Fin 1 => algebraMap (RatFunc K) (AlgFun K) RatFunc.X) ∅ 1
      (fun _ : Unit => ![MvPolynomial.X 0, 1]) (ε := 1 / 2) (by norm_num) (by simp) (by simp)
    have h6 := h5 ()
    have h7 : (fun i => MvPolynomial.eval a ((![MvPolynomial.X 0, 1] :
        Fin 2 → MvPolynomial (Fin 1) K) i)) = ![a 0, 1] := by
      funext i
      fin_cases i <;> simp
    have h8 : (fun i => MvPolynomial.eval₂ (algebraMap K (AlgFun K))
        (fun _ : Fin 1 => algebraMap (RatFunc K) (AlgFun K) RatFunc.X)
        ((![MvPolynomial.X 0, 1] : Fin 2 → MvPolynomial (Fin 1) K) i)) =
        ![algebraMap (RatFunc K) (AlgFun K) RatFunc.X, 1] := by
      funext i
      fin_cases i <;> simp
    rw [h7, h8] at h6
    have h9 : H.toFun ![a 0, 1] = 0 := h2 (a 0)
    have h10 : ((heightAlgFun K).ofLE he).toFun
        ![algebraMap (RatFunc K) (AlgFun K) RatFunc.X, 1] = 1 := heightAlgFun_ht_X K
    rw [h9, h10] at h6
    norm_num at h6

variable {L : Type w'} [Field L] {H' : GVFHeight e L} {f : K →+* L}
  {hf : ∀ {n : ℕ} (x : Fin n → K), H'.toFun (f ∘ x) = H.toFun x}

/-- If `K` is existentially closed in `L`, then the linear systems over `K` with a nonzero right
side have no smaller solutions in `L`. -/
theorem linearEC_of_isExistentiallyClosed (h : (H.toEmb H' f hf).IsExistentiallyClosed) :
    H.LinearEC H' f := by
  intro p n D b _ x hx ε hε
  classical
  -- the equations of the system, as polynomials
  let q : Fin p → MvPolynomial (Fin n) K := fun i =>
    ∑ j, MvPolynomial.C (D i j) * MvPolynomial.X j - MvPolynomial.C (b i)
  obtain ⟨y, h1, -, h2⟩ := exists_eval_of_isExistentiallyClosed_of_finite hf h x
    (Finset.univ.image q) 1 (fun _ : Unit => (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K))
    hε (fun r hr => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hr
      have h3 := congrFun hx i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Function.comp_apply] at h3
      simp [q, MvPolynomial.eval₂_sum, h3]) (by simp)
  have h3 := h2 ()
  simp only [MvPolynomial.eval_X, MvPolynomial.eval₂_X] at h3
  refine ⟨y, funext fun i => ?_, ?_⟩
  · have h4 := h1 (q i) (Finset.mem_image_of_mem q (Finset.mem_univ i))
    simp only [q, map_sub, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] at h4
    simpa [Matrix.mulVec, dotProduct] using sub_eq_zero.1 h4
  · rw [H.height_fin, H'.height_fin]
    linarith [(abs_lt.1 h3).2]

/-! ### From linear systems to defects -/

/-- The height of a tuple does not change in an extension. -/
theorem height_comp_ringHom (hf : ∀ {n : ℕ} (x : Fin n → K), H'.toFun (f ∘ x) = H.toFun x)
    {ι : Type*} [Finite ι] (x : ι → K) : H'.height (f ∘ x) = H.height x := by
  rw [H.height_eq (Finite.equivFin ι).symm, H'.height_eq (Finite.equivFin ι).symm,
    Function.comp_assoc, hf]

/-- The Plücker height of a matrix does not change in an extension. -/
theorem plucker_map (hf : ∀ {n : ℕ} (x : Fin n → K), H'.toFun (f ∘ x) = H.toFun x)
    {ι : Type*} [Finite ι] {r : ℕ} (Y : Matrix ι (Fin r) K) :
    H'.plucker (Y.map f) = H.plucker Y := by
  rw [plucker, plucker, ← height_comp_ringHom hf]
  congr 1
  funext g
  exact (RingHom.map_det f _).symm

/-- A matrix with linearly independent columns has a left inverse. -/
theorem exists_mul_eq_one {m k : ℕ} {U : Matrix (Fin m) (Fin k) K}
    (hU : LinearIndependent K U.col) : ∃ Q : Matrix (Fin k) (Fin m) K, Q * U = 1 := by
  obtain ⟨g, hg⟩ := U.mulVecLin.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (Matrix.mulVec_injective_iff.2 hU))
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  rw [← LinearMap.toMatrix'_id, ← hg, LinearMap.toMatrix'_comp, Matrix.toMatrix'_mulVecLin]

/-- A column of a matrix `P * U` is the product of `P` with the column of `U`. -/
theorem mulVec_col {m n k : ℕ} (P : Matrix (Fin n) (Fin m) K) (U : Matrix (Fin m) (Fin k) K)
    (j : Fin k) : P.mulVec (U.col j) = (P * U).col j := by
  rw [← Matrix.mulVec_single_one, ← Matrix.mulVec_single_one, Matrix.mulVec_mulVec]

/-- One step of the construction. Let `u` be `k` linearly independent vectors over `K`, and let `w`
be `k + 1` linearly independent solutions in `L` of a homogeneous system `D x = 0` over `K`. Then
the system has a solution in `K` that does not lie in the span of `u` and that is not much larger
than one of the vectors `w i`. -/
theorem exists_mulVec_eq_zero_notMem_span (h : H.LinearEC H' f) {m k : ℕ}
    (D : Matrix (Fin m) (Fin m) K) {u : Fin k → Fin m → K} (hu : LinearIndependent K u)
    {w : Fin (k + 1) → Fin m → L} (hw : LinearIndependent L w)
    (hDw : ∀ i, (D.map f).mulVec (w i) = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (i : Fin (k + 1)) (y : Fin m → K), D.mulVec y = 0 ∧
      y ∉ Submodule.span K (Set.range u) ∧ H.height y < H'.height (w i) + δ := by
  let U : Matrix (Fin m) (Fin k) K := Matrix.of fun a j => u j a
  have hU : U.col = u := rfl
  obtain ⟨Q, hQ⟩ := exists_mul_eq_one (U := U) hu
  -- the matrix `P` vanishes on the span of `u`, and over `L` its kernel is this span
  let P : Matrix (Fin m) (Fin m) K := 1 - U * Q
  have hPU : P * U = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hQ, Matrix.mul_one, sub_self]
  have hPu (y : Fin m → K) (hy : y ∈ Submodule.span K (Set.range u)) : P.mulVec y = 0 := by
    have h1 : Submodule.span K (Set.range u) ≤ LinearMap.ker P.mulVecLin := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨j, rfl⟩
      change P.mulVec (U.col j) = 0
      rw [mulVec_col, hPU]
      rfl
    exact h1 hy
  have h1 : ∃ i, (P.map f).mulVec (w i) ≠ 0 := by
    by_contra h2
    push Not at h2
    have h3 : w = (U.map f).mulVecLin ∘ fun i => (Q.map f).mulVec (w i) := by
      funext i
      have h4 : ((1 - U * Q).map f).mulVec (w i) = 0 := h2 i
      rw [Matrix.map_sub f f.map_sub, Matrix.map_one f f.map_zero f.map_one, Matrix.map_mul,
        Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero, ← Matrix.mulVec_mulVec] at h4
      exact h4
    rw [h3] at hw
    have h5 := (LinearIndependent.of_comp _ hw).fintype_card_le_finrank
    simp at h5
  obtain ⟨i, hi⟩ := h1
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hi
  set c : L := (P.map f).mulVec (w i) l with hc
  have hc0 : c ≠ 0 := hl
  -- the system `D x = 0`, `P_l x = 1`
  let E : Matrix (Fin (m + 1)) (Fin m) K := Matrix.of (Fin.cons (P l) D)
  let b : Fin (m + 1) → K := Fin.cons 1 0
  have hE (x : Fin m → L) : (E.map f).mulVec x =
      Fin.cons ((P.map f).mulVec x l) ((D.map f).mulVec x) := by
    funext j
    refine Fin.cases ?_ (fun a => ?_) j <;> rfl
  have hb : b ≠ 0 := Function.ne_iff.2 ⟨0, one_ne_zero⟩
  have hx : (E.map f).mulVec (c⁻¹ • w i) = f ∘ b := by
    rw [hE, Matrix.mulVec_smul, Matrix.mulVec_smul, hDw, smul_zero]
    funext j
    refine Fin.cases ?_ (fun a => ?_) j
    · simp [b, ← hc, hc0]
    · simp [b]
  obtain ⟨y, hy, hy'⟩ := h (m + 1) m E b hb _ hx δ hδ
  have hy1 : Fin.cons (P.mulVec y l) (D.mulVec y) = b := by
    rw [← hy]
    funext j
    refine Fin.cases ?_ (fun a => ?_) j <;> rfl
  refine ⟨i, y, ?_, fun hy2 => ?_, ?_⟩
  · funext a
    simpa [b] using congrFun hy1 a.succ
  · have h2 := congrFun hy1 0
    rw [hPu y hy2] at h2
    simp [b] at h2
  · refine hy'.trans_eq (congrArg (· + δ) ?_)
    exact H'.height_mul_left (inv_ne_zero hc0) (w i)

/-- The construction of the vectors. Let `w` be linearly independent solutions in `L` of a
homogeneous system `D x = 0` over `K`, in the order of their heights. Then the system has linearly
independent solutions `u i` in `K` such that `u i` is not much larger than `w i`. -/
theorem exists_linearIndependent_mulVec_eq_zero (h : H.LinearEC H' f) {m r : ℕ}
    (D : Matrix (Fin m) (Fin m) K) {w : Fin r → Fin m → L} (hw : LinearIndependent L w)
    (hDw : ∀ i, (D.map f).mulVec (w i) = 0) (hmono : Monotone fun i => H'.height (w i)) {δ : ℝ}
    (hδ : 0 < δ) (k : ℕ) (hk : k ≤ r) :
    ∃ u : Fin k → Fin m → K, LinearIndependent K u ∧ (∀ i, D.mulVec (u i) = 0) ∧
      ∀ i, H.height (u i) < H'.height (w (Fin.castLE hk i)) + δ := by
  induction k with
  | zero => exact ⟨fun i => i.elim0, linearIndependent_empty_type, fun i => i.elim0,
      fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨u, hu, hDu, hu'⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨i, y, hy, hy1, hy2⟩ := exists_mulVec_eq_zero_notMem_span h D hu
      (hw.comp _ (Fin.castLE_injective hk)) (fun i => hDw _) hδ
    refine ⟨Fin.snoc u y, linearIndependent_finSnoc.2 ⟨hu, hy1⟩, fun j => ?_, fun j => ?_⟩
    · refine Fin.lastCases ?_ (fun a => ?_) j
      · rwa [Fin.snoc_last]
      · rw [Fin.snoc_castSucc]
        exact hDu a
    · refine Fin.lastCases ?_ (fun a => ?_) j
      · rw [Fin.snoc_last]
        refine hy2.trans_le (add_le_add_left (hmono ?_) δ)
        exact Fin.le_def.2 (Nat.le_of_lt_succ i.isLt)
      · rw [Fin.snoc_castSucc]
        exact hu' a

/-- If the linear systems over `K` have no smaller solutions in the extension `L`, then every bound
for the defect of `L` in rank `r` holds for `K`. -/
theorem DefectLE.of_linearEC (hf : ∀ {n : ℕ} (x : Fin n → K), H'.toFun (f ∘ x) = H.toFun x)
    (h : H.LinearEC H' f) {r : ℕ} {c : ℝ} (hL : H'.DefectLE r c) : H.DefectLE r c := by
  intro m Y hY ε hε
  -- the column space of `Y` is the kernel of `D`
  obtain ⟨Q, hQ⟩ := exists_mul_eq_one hY
  let D : Matrix (Fin m) (Fin m) K := 1 - Y * Q
  have hDY : D * Y = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hQ, Matrix.mul_one, sub_self]
  have hQ' : Q.map f * Y.map f = 1 := by
    rw [← Matrix.map_mul, hQ, Matrix.map_one f f.map_zero f.map_one]
  have hY' : LinearIndependent L (Y.map f).col := by
    refine Matrix.mulVec_injective_iff.1 (Function.LeftInverse.injective
      (g := (Q.map f).mulVec) fun x => ?_)
    rw [Matrix.mulVec_mulVec, hQ', Matrix.one_mulVec]
  -- a basis of small height over `L`, in the order of the heights
  obtain ⟨C', hC', h1⟩ := hL m (Y.map f) hY' (ε / 2) (half_pos hε)
  rw [plucker_map hf] at h1
  set V : Matrix (Fin m) (Fin r) L := Y.map f * C' with hV
  have hV' : LinearIndependent L V.col := by
    refine Matrix.mulVec_injective_iff.1 ?_
    have h2 : V.mulVec = (Y.map f).mulVec ∘ C'.mulVec := by
      funext x
      rw [hV, Function.comp_apply, Matrix.mulVec_mulVec]
    rw [h2]
    exact (Matrix.mulVec_injective_iff.2 hY').comp
      (Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 hC'.isUnit))
  let σ : Equiv.Perm (Fin r) := Tuple.sort fun j => H'.height (V.col j)
  have hDw (j : Fin r) : (D.map f).mulVec (V.col (σ j)) = 0 := by
    rw [mulVec_col, hV, ← Matrix.mul_assoc, ← Matrix.map_mul, hDY]
    simp
  have hδ : 0 < ε / (2 * (r + 1)) := by positivity
  obtain ⟨u, hu, hDu, hu'⟩ := exists_linearIndependent_mulVec_eq_zero h D
    (hV'.comp σ σ.injective) hDw (Tuple.monotone_sort fun j => H'.height (V.col j)) hδ r le_rfl
  -- the vectors `u j` are the columns of `Y * C`
  let U : Matrix (Fin m) (Fin r) K := Matrix.of fun a j => u j a
  have hU : U.col = u := rfl
  have hYU : Y * (Q * U) = U := by
    have h2 : (1 - Y * Q) * U = 0 := by
      ext a j
      exact congrFun (hDu j) a
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h2
    rw [← Matrix.mul_assoc]
    exact h2.symm
  refine ⟨Q * U, ?_, ?_⟩
  · refine ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1
      fun a a' h2 => ?_)).ne_zero
    have h3 := congrArg Y.mulVec h2
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hYU] at h3
    exact Matrix.mulVec_injective_iff.2 (hU ▸ hu) h3
  · rw [hYU]
    have h2 : H.colSum U ≤ ∑ j, (H'.height (V.col (σ j)) + ε / (2 * (r + 1))) :=
      Finset.sum_le_sum fun j _ => (hu' j).le
    have h3 : ∑ j, H'.height (V.col (σ j)) = H'.colSum V :=
      Equiv.sum_comp σ fun j => H'.height (V.col j)
    rw [Finset.sum_add_distrib, h3, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h2
    have h4 : (r : ℝ) * (ε / (2 * (r + 1))) ≤ ε / 2 := by
      rw [div_mul_eq_div_div, mul_div_assoc']
      refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
      nlinarith
    linarith

end P0102.GVFHeight
