module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.DedekindDomain.Factorization

/-!
# Free lattices over Dedekind domains

Let `R` be a Dedekind domain with the field of fractions `K`, and let `Y` be a matrix over `K` with
`r` independent columns. Its rows generate a lattice in the space of linear forms on `K ^ r`, which
is a direct sum of fractional ideals, but in general it is not free. We multiply `Y` by tuples `w i`
of elements of `K`, for `i < r`, and take the direct sum of the results. This matrix has `r ^ 2`
columns, and for suitable tuples its rows generate a free lattice (`P0160.exists_frame`): after a
change of the basis of `K ^ (r ^ 2)` it has entries in `R` and a left inverse over `R`. So at every
place that is not greater than `1` on `R` it is, up to this change of the basis, an isometry for the
maximum norms.

The `w i` are generators of the inverses of the fractional ideals in the direct sum. Then the new
lattice is a direct sum of fractional ideals `I * J⁻¹`, for all pairs of the ideals, and the sum of
an ideal and its inverse is free (`P0160.exists_pair`).
-/

@[expose] public section

open Matrix

namespace P0160

variable (R : Type*) [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K] {m : Type*} [Fintype m]

/-- Fractional ideals are invertible: for a tuple `a` of elements of `K`, not all zero, there is a
tuple `b` with `∑ s, b s * a s = 1` such that all products of elements of the two tuples belong
to `R`. -/
theorem exists_tuple_inv {a : m → K} (ha : a ≠ 0) :
    ∃ b : m → K, ∑ s, b s * a s = 1 ∧ ∀ s s', b s * a s' ∈ (algebraMap R K).range := by
  classical
  let J : FractionalIdeal (nonZeroDivisors R) K := FractionalIdeal.spanFinset R Finset.univ a
  let J' : Submodule R K := (J⁻¹ : FractionalIdeal (nonZeroDivisors R) K)
  have hJ : J ≠ 0 := FractionalIdeal.spanFinset_ne_zero.2 (by
    obtain ⟨s, hs⟩ := Function.ne_iff.1 ha
    exact ⟨s, Finset.mem_univ s, hs⟩)
  have hmem (x : K) : x ∈ J ↔ ∃ c : m → R, ∑ s, c s • a s = x := by
    rw [← FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.coeToSubmodule_spanFinset,
      Finset.coe_univ, Set.image_univ, Submodule.mem_span_range_iff_exists_fun]
  have h1 : (1 : K) ∈ J * J⁻¹ := by
    rw [mul_inv_cancel₀ hJ]
    exact FractionalIdeal.one_mem_one _
  have h2 : ∃ b : m → K, (∀ s, b s ∈ J⁻¹) ∧ ∑ s, b s * a s = 1 := by
    refine FractionalIdeal.mul_induction_on (C := fun x => ∃ b : m → K, (∀ s, b s ∈ J⁻¹) ∧
      ∑ s, b s * a s = x) h1 (fun x hx y hy => ?_) fun x y hx hy => ?_
    · obtain ⟨c, rfl⟩ := (hmem x).1 hx
      refine ⟨fun s => c s • y, fun s => J'.smul_mem _ hy, ?_⟩
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [smul_mul_assoc, smul_mul_assoc, mul_comm y]
    · obtain ⟨b, hb, rfl⟩ := hx
      obtain ⟨b', hb', rfl⟩ := hy
      refine ⟨fun s => b s + b' s, fun s => J'.add_mem (hb s) (hb' s), ?_⟩
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => add_mul _ _ _
  obtain ⟨b, hb, h3⟩ := h2
  refine ⟨b, h3, fun s s' => ?_⟩
  have h4 : b s * a s' ∈ J⁻¹ * J := FractionalIdeal.mul_mem_mul (hb s)
    ((hmem _).2 ⟨Pi.single s' 1, by simp [Pi.single_apply]⟩)
  rw [inv_mul_cancel₀ hJ] at h4
  exact (FractionalIdeal.mem_one_iff _).1 h4

/-- **The sum of an ideal and its inverse is free.** Let the tuples `a` and `b` generate a
fractional ideal `I` and its inverse. There are `x₁, x₂` in `I` and `y₁, y₂` in the inverse with
`x₁ * y₁ + x₂ * y₂ = 1`. -/
theorem exists_pair {a b : m → K} (h : ∑ s, b s * a s = 1)
    (hab : ∀ s s', b s * a s' ∈ (algebraMap R K).range) :
    ∃ x₁ x₂ y₁ y₂ : K, x₁ * y₁ + x₂ * y₂ = 1 ∧ ∀ s, b s * x₁ ∈ (algebraMap R K).range ∧
      b s * x₂ ∈ (algebraMap R K).range ∧ y₁ * a s ∈ (algebraMap R K).range ∧
        y₂ * a s ∈ (algebraMap R K).range := by
  classical
  have ha : a ≠ 0 := by
    rintro rfl
    simp at h
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) a
  have hd0 : algebraMap R K d ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.2
  choose c hc using hd
  have hc' (s) : algebraMap R K (c s) = algebraMap R K d * a s := by
    rw [hc s, Algebra.smul_def]
  obtain ⟨s₀, hs₀⟩ := Function.ne_iff.1 ha
  have hcs₀ : c s₀ ≠ 0 := fun h0 => by
    have := hc' s₀
    rw [h0, map_zero] at this
    exact mul_ne_zero hd0 hs₀ this.symm
  obtain ⟨z, hz⟩ := IsDedekindDomain.exists_eq_span_pair (I := Ideal.span (Set.range c))
    (Ideal.subset_span ⟨s₀, rfl⟩) hcs₀
  -- the two generators
  let x : Fin 2 → K :=
    ![algebraMap R K (c s₀) / algebraMap R K d, algebraMap R K z / algebraMap R K d]
  have hx0 : x ≠ 0 := fun h0 => by
    have h1 : algebraMap R K (c s₀) / algebraMap R K d = 0 := congrFun h0 0
    rw [hc', mul_div_cancel_left₀ _ hd0] at h1
    exact hs₀ h1
  obtain ⟨y, hy, hxy⟩ := exists_tuple_inv R hx0
  rw [Fin.sum_univ_two] at hy
  have hbx {t : R} (ht : t ∈ Ideal.span (Set.range c)) (s) :
      b s * (algebraMap R K t / algebraMap R K d) ∈ (algebraMap R K).range := by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 ht
    have h1 : b s * (algebraMap R K (∑ i, q i * c i) / algebraMap R K d) =
        ∑ i, algebraMap R K (q i) * (b s * a i) := by
      rw [map_sum, Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, hc']
      field_simp
    rw [h1]
    exact sum_mem fun i _ => mul_mem ⟨_, rfl⟩ (hab s i)
  have hya (i : Fin 2) (s) : y i * a s ∈ (algebraMap R K).range := by
    have h1 : c s ∈ Ideal.span {c s₀, z} := hz ▸ Ideal.subset_span ⟨s, rfl⟩
    obtain ⟨α, β, hαβ⟩ := Ideal.mem_span_pair.1 h1
    have h2 : y i * a s = algebraMap R K α * (y i * x 0) + algebraMap R K β * (y i * x 1) := by
      have h3 : a s = algebraMap R K (c s) / algebraMap R K d := by
        rw [hc', mul_div_cancel_left₀ _ hd0]
      rw [h3, ← hαβ, map_add, map_mul, map_mul]
      simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [h2]
    exact add_mem (mul_mem ⟨_, rfl⟩ (hxy i 0)) (mul_mem ⟨_, rfl⟩ (hxy i 1))
  refine ⟨x 0, x 1, y 0, y 1, by rw [← hy]; ring, fun s => ⟨?_, ?_, hya 0 s, hya 1 s⟩⟩
  · exact hbx (Ideal.subset_span ⟨s₀, rfl⟩) s
  · exact hbx (hz ▸ Ideal.subset_span (by simp)) s

/-- **Lattices are sums of ideals.** A matrix `Y` with independent columns is a product `A * V`,
where `V` is invertible, the matrix `A` has a left inverse `W`, and the products of the entries of
the column `l` of `A` with the entries of the row `l` of `W` belong to `R`. -/
theorem exists_sum_of_ideals : ∀ {r : ℕ} {Y : Matrix m (Fin r) K},
    LinearIndependent K Y.col → ∃ (A : Matrix m (Fin r) K) (W : Matrix (Fin r) m K)
      (V V' : Matrix (Fin r) (Fin r) K), Y = A * V ∧ V * V' = 1 ∧ W * A = 1 ∧
        ∀ l s s', W l s * A s' l ∈ (algebraMap R K).range := by
  classical
  intro r
  induction r with
  | zero =>
    intro Y _
    exact ⟨0, 0, 1, 1, by ext i j; exact j.elim0, by simp, by ext i; exact i.elim0,
      fun l => l.elim0⟩
  | succ r ih =>
    intro Y hY
    have hY0 (x : Fin (r + 1) → K) (hx : Y *ᵥ x = 0) : x = 0 := by
      have h1 := Fintype.linearIndependent_iff.1 hY x (by
        rw [← hx, Matrix.mulVec_eq_sum]
        simp [Matrix.col])
      exact funext h1
    set a : m → K := fun s => Y s 0 with ha
    have ha0 : a ≠ 0 := fun h => by
      have h1 := hY0 (Pi.single 0 1) (by rw [Matrix.mulVec_single_one]; exact h)
      simpa using congrFun h1 0
    obtain ⟨b, hb, hab⟩ := exists_tuple_inv R ha0
    let y : Fin (r + 1) → K := b ᵥ* Y
    have hy0 : y 0 = 1 := hb
    let Y'' : Matrix m (Fin r) K := Matrix.of fun s l => Y s l.succ - a s * y l.succ
    have hbY (l) : ∑ s, b s * Y'' s l = 0 := by
      simp only [Y'', Matrix.of_apply, mul_sub, Finset.sum_sub_distrib]
      have h1 : ∑ s, b s * (a s * y l.succ) = y l.succ := by
        simp only [← mul_assoc]
        rw [← Finset.sum_mul, hb, one_mul]
      rw [h1]
      exact sub_self _
    have hY'' : LinearIndependent K Y''.col := by
      refine Fintype.linearIndependent_iff.2 fun c hc => ?_
      have h1 : Y *ᵥ (Fin.cons (-∑ l, y l.succ * c l) c) = 0 := by
        ext s
        have h2 := congrFun hc s
        simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, smul_eq_mul, Y'',
          Matrix.of_apply, Pi.zero_apply, mul_sub, Finset.sum_sub_distrib] at h2
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
          Pi.zero_apply]
        rw [← h2, mul_neg, Finset.mul_sum, neg_add_eq_sub]
        congr 1
        · exact Finset.sum_congr rfl fun l _ => mul_comm _ _
        · exact Finset.sum_congr rfl fun l _ => by ring
      intro l
      simpa using congrFun (hY0 _ h1) l.succ
    obtain ⟨A, W, V, V', h1, h2, h3, h4⟩ := ih hY''
    have hbA (l) : ∑ s, b s * A s l = 0 := by
      have h5 : A = Y'' * V' := by rw [h1, Matrix.mul_assoc, h2, Matrix.mul_one]
      have h6 : (b ᵥ* Y'') = 0 := funext hbY
      have h7 : b ᵥ* A = 0 := by rw [h5, ← Matrix.vecMul_vecMul, h6, Matrix.zero_vecMul]
      exact congrFun h7 l
    have hWA (k l) : ∑ s, W k s * A s l = if k = l then 1 else 0 := by
      rw [← Matrix.mul_apply, h3, Matrix.one_apply]
    let t (k : Fin r) : K := ∑ s, W k s * a s
    refine ⟨Matrix.of fun s => Fin.cons (a s) (A s),
      Matrix.of (Fin.cons b fun k s => W k s - t k * b s),
      Matrix.of (Fin.cons y fun k => Fin.cons 0 (V k)),
      Matrix.of (Fin.cons (Fin.cons 1 fun l => -∑ k, y k.succ * V' k l) fun k => Fin.cons 0 (V' k)),
      ?_, ?_, ?_, ?_⟩
    · ext s l
      refine Fin.cases ?_ (fun l => ?_) l
      · simp [Matrix.mul_apply, Fin.sum_univ_succ, hy0, ha]
      · have h5 := congrFun (congrFun h1 s) l
        rw [Matrix.mul_apply] at h5
        simp only [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.of_apply, Fin.cons_zero,
          Fin.cons_succ, ← h5, Y'']
        ring
    · ext k l
      refine Fin.cases ?_ (fun k => ?_) k <;> refine Fin.cases ?_ (fun l => ?_) l
      · simp [Matrix.mul_apply, Fin.sum_univ_succ, hy0]
      · simp [Matrix.mul_apply, Fin.sum_univ_succ, hy0, (Fin.succ_ne_zero l).symm]
      · simp [Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero]
      · have h5 := congrFun (congrFun h2 k) l
        rw [Matrix.mul_apply] at h5
        simp [Matrix.mul_apply, Fin.sum_univ_succ, h5, Matrix.one_apply]
    · ext k l
      refine Fin.cases ?_ (fun k => ?_) k <;> refine Fin.cases ?_ (fun l => ?_) l
      · simpa [Matrix.mul_apply] using hb
      · simpa [Matrix.mul_apply, Matrix.one_apply, (Fin.succ_ne_zero l).symm] using hbA l
      · simp only [Matrix.mul_apply, Matrix.of_apply, Fin.cons_succ, Fin.cons_zero, sub_mul,
          Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, hb]
        simp [t, Fin.succ_ne_zero]
      · simp only [Matrix.mul_apply, Matrix.of_apply, Fin.cons_succ, sub_mul,
          Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, hbA, hWA]
        simp [Matrix.one_apply]
    · intro l s s'
      refine Fin.cases ?_ (fun l => ?_) l
      · exact hab s s'
      · simp only [Matrix.of_apply, Fin.cons_succ, sub_mul, t, Finset.sum_mul]
        refine sub_mem (h4 l s s') (sum_mem fun i _ => ?_)
        have h5 : W l i * a i * b s * A s' l = W l i * A s' l * (b s * a i) := by ring
        rw [h5]
        exact mul_mem (h4 l i s') (hab s i)

/-- **Free lattices.** See the explanation at the head of the file. -/
theorem exists_frame {r : ℕ} {Y : Matrix m (Fin r) K} (hY : LinearIndependent K Y.col) :
    ∃ (w : Fin r → m → K) (γ γ' : Matrix (Fin r × Fin r) (Fin r × Fin r) K)
      (X : Matrix (Fin r × m × m) (Fin r × Fin r) K)
      (Z : Matrix (Fin r × Fin r) (Fin r × m × m) K),
      (∀ i, w i ≠ 0) ∧ γ * γ' = 1 ∧ Z * X = 1 ∧ (∀ x y, X x y ∈ (algebraMap R K).range) ∧
        (∀ x y, Z x y ∈ (algebraMap R K).range) ∧
          X = (Matrix.of fun (x : Fin r × m × m) (y : Fin r × Fin r) =>
            if x.1 = y.1 then w x.1 x.2.1 * Y x.2.2 y.2 else 0) * γ := by
  classical
  obtain ⟨A, W, V, V', hYA, hVV, hWA, hint⟩ := exists_sum_of_ideals R hY
  have hWA' (k l) : ∑ s, W k s * A s l = if k = l then 1 else 0 := by
    rw [← Matrix.mul_apply, hWA, Matrix.one_apply]
  have hYV : Y * V' = A := by rw [hYA, Matrix.mul_assoc, hVV, Matrix.mul_one]
  have hYV' (s l) : ∑ k, Y s k * V' k l = A s l := by rw [← Matrix.mul_apply, hYV]
  -- the products of the ideals with the inverses
  have hprod (i l : Fin r) : (∑ x : m × m, W l x.2 * A x.1 i * (W i x.1 * A x.2 l) = 1) ∧
      ∀ x x' : m × m, W l x.2 * A x.1 i * (W i x'.1 * A x'.2 l) ∈ (algebraMap R K).range := by
    refine ⟨?_, fun x x' => ?_⟩
    · rw [Fintype.sum_prod_type]
      have h1 (x y) : W l y * A x i * (W i x * A y l) = W i x * A x i * (W l y * A y l) := by ring
      simp only [h1, ← Finset.mul_sum, hWA', ite_true, mul_one]
    · have h1 : W l x.2 * A x.1 i * (W i x'.1 * A x'.2 l) =
          W i x'.1 * A x.1 i * (W l x.2 * A x'.2 l) := by ring
      rw [h1]
      exact mul_mem (hint i _ _) (hint l _ _)
  -- the matrices with two rows
  have hpq : ∃ p q : Fin r → Fin r → K, (∀ i l, p i l * p l i - q i l * q l i = 1) ∧
      (∀ i l s s', W i s' * A s l * p i l ∈ (algebraMap R K).range) ∧
        ∀ i l s s', W i s' * A s l * q i l ∈ (algebraMap R K).range := by
    have h1 (i l) := exists_pair R (a := fun x : m × m => W i x.1 * A x.2 l)
      (b := fun x : m × m => W l x.2 * A x.1 i) (hprod i l).1 (hprod i l).2
    choose x₁ x₂ y₁ y₂ h2 h3 using h1
    refine ⟨fun i l => if i < l then y₁ i l else if l < i then x₁ l i else 1,
      fun i l => if i < l then y₂ i l else if l < i then -x₂ l i else 0, fun i l => ?_,
      fun i l s s' => ?_, fun i l s s' => ?_⟩
    · rcases lt_trichotomy i l with h | rfl | h
      · simp only [h, h.not_gt, ite_true, ite_false]
        linear_combination h2 i l
      · simp
      · simp only [h, h.not_gt, ite_true, ite_false]
        linear_combination h2 l i
    · rcases lt_trichotomy i l with h | rfl | h
      · simp only [h, ite_true]
        rw [mul_comm]
        exact (h3 i l (s', s)).2.2.1
      · simpa using hint i s' s
      · simp only [h, h.not_gt, ite_true, ite_false]
        exact (h3 l i (s, s')).1
    · rcases lt_trichotomy i l with h | rfl | h
      · simp only [h, ite_true]
        rw [mul_comm]
        exact (h3 i l (s', s)).2.2.2
      · simp
      · simp only [h, h.not_gt, ite_true, ite_false, mul_neg]
        exact neg_mem (h3 l i (s, s')).2.1
  obtain ⟨p, q, hpq, hp, hq⟩ := hpq
  let Γ : Matrix (Fin r × Fin r) (Fin r × Fin r) K := Matrix.of fun x y =>
    p x.1 x.2 * (if x = y then 1 else 0) + q x.1 x.2 * (if x.swap = y then 1 else 0)
  let Γ' : Matrix (Fin r × Fin r) (Fin r × Fin r) K := Matrix.of fun x y =>
    p x.2 x.1 * (if x = y then 1 else 0) - q x.1 x.2 * (if x.swap = y then 1 else 0)
  have hΓ : Γ' * Γ = 1 := by
    ext x z
    have h1 : (Γ' * Γ) x z = p x.2 x.1 * Γ x z - q x.1 x.2 * Γ x.swap z := by
      simp only [Matrix.mul_apply, Γ', Matrix.of_apply, sub_mul, Finset.sum_sub_distrib, mul_assoc,
        ← Finset.mul_sum, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [h1, Matrix.one_apply]
    simp only [Γ, Matrix.of_apply, Prod.fst_swap, Prod.snd_swap, Prod.swap_swap]
    linear_combination (if x = z then 1 else 0) * hpq x.1 x.2
  let P : Matrix (Fin r × m × m) (Fin r × Fin r) K := Matrix.of fun x y =>
    if x.1 = y.1 then W x.1 x.2.1 * A x.2.2 y.2 else 0
  let Q : Matrix (Fin r × Fin r) (Fin r × m × m) K := Matrix.of fun y x =>
    if x.1 = y.1 then W y.2 x.2.2 * A x.2.1 y.1 else 0
  have hQP : Q * P = 1 := by
    ext ⟨i, l⟩ ⟨i', l'⟩
    simp only [Matrix.mul_apply, Q, P, Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type,
      Prod.mk.injEq]
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    by_cases h1 : i = i'
    · subst h1
      have h2 (x y) : W l y * A x i * (W i x * A y l') = W i x * A x i * (W l y * A y l') := by ring
      simp only [ite_true, h2, ← Finset.mul_sum, hWA', true_and]
      rw [← Finset.sum_mul, hWA', ite_eq_left rfl, one_mul]
    · simp [h1]
  let U : Matrix (Fin r × Fin r) (Fin r × Fin r) K := Matrix.of fun x y =>
    if x.1 = y.1 then V x.2 y.2 else 0
  let U' : Matrix (Fin r × Fin r) (Fin r × Fin r) K := Matrix.of fun x y =>
    if x.1 = y.1 then V' x.2 y.2 else 0
  have hU : U' * U = 1 := by
    ext ⟨i, l⟩ ⟨i', l'⟩
    simp only [Matrix.mul_apply, U, U', Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type,
      Prod.mk.injEq]
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
    by_cases h1 : i = i'
    · subst h1
      simp only [ite_true, true_and]
      rw [← Matrix.mul_apply, mul_eq_one_comm.1 hVV, Matrix.one_apply]
    · simp [h1]
  have hT (c : Prop) [Decidable c] : (if c then (1 : K) else 0) ∈ (algebraMap R K).range := by
    split_ifs
    exacts [one_mem _, zero_mem _]
  refine ⟨W, U' * Γ, Γ' * U, P * Γ, Γ' * Q, fun i hi => ?_, ?_, ?_, fun x y => ?_,
    fun x y => ?_, ?_⟩
  · have h1 := hWA' i i
    simp [hi] at h1
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Γ, mul_eq_one_comm.1 hΓ, Matrix.one_mul, hU]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQP, Matrix.one_mul, hΓ]
  · rw [Matrix.mul_apply]
    refine sum_mem fun z _ => ?_
    by_cases h1 : x.1 = z.1
    · have h2 : P x z * Γ z y = W z.1 x.2.1 * A x.2.2 z.2 * p z.1 z.2 * (if z = y then 1 else 0) +
          W z.1 x.2.1 * A x.2.2 z.2 * q z.1 z.2 * (if z.swap = y then 1 else 0) := by
        simp only [P, Γ, Matrix.of_apply, h1, ite_true]
        ring
      rw [h2]
      exact add_mem (mul_mem (hp _ _ _ _) (hT _)) (mul_mem (hq _ _ _ _) (hT _))
    · simp [P, h1]
  · rw [Matrix.mul_apply]
    refine sum_mem fun z _ => ?_
    have h1 (x' : Fin r × Fin r) : (if x' = z then (1 : K) else 0) * Q z y =
        (if x' = z then 1 else 0) * Q x' y := by
      split_ifs with h
      · rw [h]
      · simp
    have h2 : Γ' x z * Q z y = (if x = z then 1 else 0) * (Q x y * p x.2 x.1) -
        (if x.swap = z then 1 else 0) * (Q x.swap y * q x.1 x.2) := by
      simp only [Γ', Matrix.of_apply]
      linear_combination p x.2 x.1 * h1 x - q x.1 x.2 * h1 x.swap
    rw [h2]
    refine sub_mem (mul_mem (hT _) ?_) (mul_mem (hT _) ?_)
    · simp only [Q, Matrix.of_apply]
      split_ifs
      · exact hp _ _ _ _
      · simp
    · simp only [Q, Matrix.of_apply, Prod.fst_swap, Prod.snd_swap]
      split_ifs
      · exact hq _ _ _ _
      · simp
  · rw [← Matrix.mul_assoc]
    congr 1
    ext ⟨i, s', s⟩ ⟨i', l⟩
    simp only [Matrix.mul_apply, U', P, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
    by_cases h1 : i = i'
    · simp only [h1, ite_true, mul_assoc, ← Finset.mul_sum, hYV']
    · simp [h1]

end P0160
