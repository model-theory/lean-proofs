module

public import Mathlib.NumberTheory.Height.MvPolynomial
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.RingTheory.Ideal.Norm.RelNorm

/-!
# Heights of tuples in extensions of number fields

Let `L` be a finite extension of a number field `K`. We show that the height of a tuple in `K` over
the field `L` is the height over `K` multiplied by the degree of `L` over `K`, and we prove the
triangle inequality for heights of tuples.

## Main results

* `P0102.logHeight_algebraMap`: `logHeight_L x = [L : K] · logHeight_K x` for tuples `x` in `K`.
* `P0102.logHeight_add_le`: `logHeight (x + y) ≤ [K : ℚ] · log 2 + logHeight (x, y)`.
-/

@[expose] public section

open Height NumberField Module

namespace P0102

variable {K : Type*} [Field K] [NumberField K] {ι : Type*}

/-- The Archimedean part of the height, as a product over the embeddings into `ℂ`. -/
theorem prod_infinitePlace_eq_prod_embeddings (x : ι → K) :
    ∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult = ∏ φ : K →+* ℂ, ⨆ i, ‖φ (x i)‖ := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk fun φ : K →+* ℂ => ⨆ i, ‖φ (x i)‖]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← InfinitePlace.card_filter_mk_eq v, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun φ hφ => ?_
  rw [← (Finset.mem_filter.1 hφ).2]
  rfl

variable {L : Type*} [Field L] [NumberField L] [Algebra K L]

/-- Every embedding of `K` into `ℂ` has `[L : K]` extensions to `L`. -/
theorem card_filter_comp_algebraMap_eq [DecidableEq (K →+* ℂ)] (ψ : K →+* ℂ) :
    (Finset.univ.filter fun φ : L →+* ℂ => φ.comp (algebraMap K L) = ψ).card = finrank K L := by
  let _ : Algebra K ℂ := ψ.toAlgebra
  rw [← AlgHom.card K L ℂ, ← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun φ => { φ.1 with
        commutes' := fun x => DFunLike.congr_fun (Finset.mem_filter.1 φ.2).2 x }
      invFun := fun φ => ⟨φ, Finset.mem_filter.2 ⟨Finset.mem_univ _, φ.comp_algebraMap⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem prod_embeddings_comp_algebraMap (f : (K →+* ℂ) → ℝ) :
    ∏ φ : L →+* ℂ, f (φ.comp (algebraMap K L)) = (∏ ψ : K →+* ℂ, f ψ) ^ finrank K L := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ (fun φ : L →+* ℂ => φ.comp (algebraMap K L)),
    ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun ψ _ => ?_
  rw [← card_filter_comp_algebraMap_eq (L := L) ψ, ← Finset.prod_const]
  exact Finset.prod_congr rfl fun φ hφ => by rw [(Finset.mem_filter.1 hφ).2]

variable [Finite ι]

private theorem mulHeight_algebraMap_aux {y : ι → 𝓞 K} (hy : y ≠ 0) :
    mulHeight (fun i => algebraMap K L (y i)) = mulHeight (fun i => (y i : K)) ^ finrank K L := by
  have hy1 : (fun i => (y i : K)) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
    exact Function.ne_iff.2 ⟨i, by simpa using hi⟩
  have hy2 : (fun i => algebraMap (𝓞 K) (𝓞 L) (y i)) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
    refine Function.ne_iff.2 ⟨i, ?_⟩
    simpa using hi
  have hy3 : (fun i => algebraMap K L (y i)) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hy1
    exact Function.ne_iff.2 ⟨i, by simpa using hi⟩
  have h1 := absNorm_mul_finprod_finitePlace_eq_one hy
  have h2 := absNorm_mul_finprod_finitePlace_eq_one hy2
  have h3 : Ideal.span (Set.range fun i => algebraMap (𝓞 K) (𝓞 L) (y i)) =
      (Ideal.span (Set.range y)).map (algebraMap (𝓞 K) (𝓞 L)) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  rw [h3, Ideal.absNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L, Nat.cast_pow]
    at h2
  rw [NumberField.mulHeight_eq hy1, NumberField.mulHeight_eq hy3,
    prod_infinitePlace_eq_prod_embeddings, prod_infinitePlace_eq_prod_embeddings, mul_pow]
  congr 1
  · exact prod_embeddings_comp_algebraMap fun ψ : K →+* ℂ => ⨆ i, ‖ψ (y i)‖
  · refine mul_left_cancel₀ (pow_ne_zero (finrank K L) (left_ne_zero_of_mul_eq_one h1)) ?_
    rw [← mul_pow, h1, one_pow]
    exact h2

/-- The height of a tuple in an extension of number fields. -/
theorem mulHeight_algebraMap (x : ι → K) :
    mulHeight (fun i => algebraMap K L (x i)) = mulHeight x ^ finrank K L := by
  by_cases hx : x = 0
  · subst hx
    have h : (fun i : ι => algebraMap K L ((0 : ι → K) i)) = 0 := funext fun i => map_zero _
    rw [h, mulHeight_zero, mulHeight_zero, one_pow]
  -- it suffices to consider tuples of integers
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 K)) x
  choose y hy using hb
  have hb0 : algebraMap (𝓞 K) K b ≠ 0 := by simp
  have h1 : (fun i => (y i : K)) = algebraMap (𝓞 K) K b • x := funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, ← Algebra.smul_def]
    exact hy i
  have hy0 : y ≠ 0 := by
    rintro rfl
    refine smul_ne_zero hb0 hx (h1.symm.trans (funext fun i => ?_))
    exact map_zero _
  have h2 : (fun i => algebraMap K L (y i)) =
      algebraMap K L (algebraMap (𝓞 K) K b) • fun i => algebraMap K L (x i) := funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, ← map_mul]
    exact congrArg _ (congrFun h1 i)
  have h3 := mulHeight_algebraMap_aux (L := L) hy0
  rwa [h2, h1, mulHeight_smul_eq_mulHeight _ hb0, mulHeight_smul_eq_mulHeight _ (by simp)]
    at h3

/-- The logarithmic height of a tuple in an extension of number fields. -/
theorem logHeight_algebraMap (x : ι → K) :
    logHeight (fun i => algebraMap K L (x i)) = finrank K L * logHeight x := by
  rw [logHeight, logHeight, mulHeight_algebraMap, Real.log_pow]

/-! ### The triangle inequality -/

omit [NumberField K] [Finite ι] in
open MvPolynomial in
private theorem abv_coeff_le (v : AbsoluteValue K ℝ) (i : ι) (s : ι ⊕ ι →₀ ℕ) :
    v ((X (.inl i) + X (.inr i) : MvPolynomial (ι ⊕ ι) K).coeff s) ≤ 1 := by
  classical
  have h : (Finsupp.single (Sum.inl i : ι ⊕ ι) 1 : ι ⊕ ι →₀ ℕ) ≠ Finsupp.single (Sum.inr i) 1 := by
    intro h
    simpa using (Finsupp.single_left_inj one_ne_zero).1 h
  rw [AddMonoidAlgebra.coeff_add, add_apply, coeff_X, coeff_X]
  split_ifs with h1 h2 h2
  · exact absurd (h1.symm.trans h2) h
  all_goals simp

omit [Finite ι] in
open MvPolynomial in
private theorem mulHeightBound_le [Nonempty ι] :
    mulHeightBound (fun i : ι => (X (.inl i) + X (.inr i) : MvPolynomial (ι ⊕ ι) K)) ≤
      2 ^ totalWeight K := by
  classical
  have hsupp (i : ι) : (X (.inl i) + X (.inr i) : MvPolynomial (ι ⊕ ι) K).support.card ≤ 2 := by
    refine (Finset.card_le_card support_add).trans ((Finset.card_union_le _ _).trans ?_)
    rw [support_X, support_X, Finset.card_singleton, Finset.card_singleton]
  have h1 (v : AbsoluteValue K ℝ) : (⨆ i : ι, (AddMonoidAlgebra.coeff
      (X (.inl i) + X (.inr i) : MvPolynomial (ι ⊕ ι) K)).sum fun _ c => v c) ≤ 2 := by
    refine ciSup_le fun i => ?_
    rw [Finsupp.sum]
    refine (Finset.sum_le_card_nsmul _ _ 1 fun s _ => abv_coeff_le v i s).trans ?_
    rw [nsmul_one]
    exact_mod_cast hsupp i
  rw [mulHeightBound_eq, finprod_eq_one_of_forall_eq_one, mul_one]
  · refine (Multiset.prod_map_le_prod_map₀ _ (fun _ => 2) (fun v _ => Real.iSup_nonneg fun i =>
      Finset.sum_nonneg fun s _ => v.nonneg _) fun v _ => h1 v).trans (le_of_eq ?_)
    rw [Multiset.map_const', Multiset.prod_replicate]
    rfl
  · intro v
    have h2 (i : ι) : max (⨆ s : (X (.inl i) + X (.inr i) : MvPolynomial (ι ⊕ ι) K).support,
        v.val ((X (.inl i) + X (.inr i) : MvPolynomial (ι ⊕ ι) K).coeff s)) 1 = 1 :=
      max_eq_right (Real.iSup_le (fun s => abv_coeff_le v.1 i s) zero_le_one)
    simp only [h2, ciSup_const]

/-- The triangle inequality for heights of tuples. -/
theorem mulHeight_add_le (x y : ι → K) :
    mulHeight (x + y) ≤ 2 ^ finrank ℚ K * mulHeight (Sum.elim x y) := by
  rcases isEmpty_or_nonempty ι with h | h
  · rw [mulHeight_eq_one_of_subsingleton, mulHeight_eq_one_of_subsingleton, mul_one]
    exact one_le_pow₀ one_le_two
  have h := mulHeight_eval_le (N := 1)
    (p := fun i : ι => (MvPolynomial.X (.inl i) + MvPolynomial.X (.inr i) : MvPolynomial (ι ⊕ ι) K))
    (fun i => (MvPolynomial.isHomogeneous_X K _).add (MvPolynomial.isHomogeneous_X K _))
    (Sum.elim x y)
  simp only [map_add, MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr, pow_one] at h
  refine h.trans (mul_le_mul_of_nonneg_right (max_le ?_ (one_le_pow₀ one_le_two))
    (mulHeight_pos _).le)
  rw [← totalWeight_eq_finrank]
  exact mulHeightBound_le

/-- The triangle inequality for logarithmic heights of tuples. -/
theorem logHeight_add_le (x y : ι → K) :
    logHeight (x + y) ≤ finrank ℚ K * Real.log 2 + logHeight (Sum.elim x y) := by
  rw [logHeight, logHeight, ← Real.log_pow, ← Real.log_mul (by positivity) (mulHeight_ne_zero _)]
  exact Real.log_le_log (mulHeight_pos _) (mulHeight_add_le x y)

end P0102
