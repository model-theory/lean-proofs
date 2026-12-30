module

public import Formalized.P0102.Polynomial
public import Formalized.P0102.UltraproductField
public import Formalized.P0102.V4.SentencesAux
public import Formalized.P0102.V4.Defect

/-!
# The axioms of the model companion as sentences

This file writes three properties of a globally valued field `K` as conditions of unbounded
continuous logic (Proposition 6.4 and Appendix B of the paper on P0102):

* `K` is algebraically closed: the theories `P0102.acTheory e n` for `n ≥ 1`;
* `K` contains an element of positive height: the sentence `P0102.posSentence` (it expresses this
  only for algebraically closed fields);
* the bound `ρ r log r` for the subspaces of dimension `r` of `K ^ (r + n)` on which the first `r`
  coordinates are independent (`P0102.GVFHeight.SatB r n`): the sentences
  `P0102.betaSentence r n l` for `l ≥ 1`.

The theory `P0102.axB e` consists of the axioms of globally valued fields with Archimedean error at
most `e` and of these conditions, with the ranks `r = 2 ^ k` only. The sentences `betaSentence` are
defined for all ranks `r ≥ 1`, because the bound for all ranks passes from the standard fields to
the models of their common theory in this way.

## The form of the sentences

The language has no symbol for `-1`. As in the paper, a variable `z` with the condition `z + 1 = 0`
takes its place: the terms come from polynomials with integer coefficients by
`P0102.intPolyOfTerm`, where the variable `none` stands for `-1`.

The sentence `betaSentence r n l` is `sup_{B, z} χ_l(ht (B, z)) · χ_l(ht 2) · [z + 1 = 0] ·
(1 - P)`, where `P = sup_C χ_J(ht C) · [det C ≠ 0] · (1 - min 1 E)` and `E` is the positive part of
`∑ⱼ h((XC)ⱼ) - h(∧ʳ X) - r log₂ r · ht 2` for the matrix `X` with the identity matrix above `B`.
Here `χ_R` is the cut-off between `R` and `R + 1`, and `J = (n r + 3 r²)(l + 1) + 1`. An existence
statement is written as a supremum that is equal to `1`, not as an infimum that is equal to `0`,
because the quantifiers see only elements of bounded height.

That a monic polynomial of degree `n` has a zero is a statement of the form "for all `a` there is
`x` with `φ(a, x) = 0`", where `φ` has the values `0` and `1` and the height of `x` is bounded by
`n` times the height of `a` plus `log₂ n · e`. Such statements are translated by
`GaugedLogic.forallExistsTheory`.

The sentences differ from those of Appendix B of the paper in three points, which do not change
their models: the conditions for algebraic closedness come from the general rule and not from the
sentences `α_{n,L}`; the sentences `betaSentence` exist for all ranks; and the bound `J` is larger
than the one of the paper, which is `(m r + r² + k r)(L + 1) + 1` with `m = r + n` and `r = 2 ^ k`.

## The proofs

The meaning of the three families is proved in `P0102.models_acTheory_iff`,
`P0102.valueIn_posSentence_eq_zero_iff` and `P0102.valueIn_betaSentence_eq_zero_iff`. For the last
one, let the bound `SatB r n` hold, and let the heights of the entries of `B` and the height of `2`
be smaller than `l + 1`. A matrix `C` that attains the bound up to `ε ≤ 1` can be chosen so that
the heights of its entries are at most `J` (`P0102.GVFHeight.SatB.exists_ht_le`), so the formula
`P` has the value `1`. Conversely, if `P` has the value `1` at `B`, then for every `ε` the formula
in the supremum is larger than `1 - ε` at some matrix `C`; this matrix is invertible and attains
the bound up to `ε`.
-/

@[expose] public section

open FirstOrder GaugedLogic MvPolynomial
open scoped CompactlySupported

universe w

namespace P0102

/-! ### Terms and formulas -/

/-- A term for a polynomial with integer coefficients. The variable `none` stands for `-1`. -/
noncomputable def termOf {σ : Type*} (p : MvPolynomial σ ℤ) : gvf.Term (Option σ) :=
  (intPolyOfTerm_surjective p).choose

theorem intPolyOfTerm_termOf {σ : Type*} (p : MvPolynomial σ ℤ) : intPolyOfTerm (termOf p) = p :=
  (intPolyOfTerm_surjective p).choose_spec

/-- The formula for the height of a nonempty finite family of terms. -/
noncomputable def heightG {γ ι : Type*} [Fintype ι] [Nonempty ι] (t : ι → gvf.Term γ) :
    Formula gvf γ :=
  haveI : NeZero (Fintype.card ι) := ⟨Fintype.card_ne_zero⟩
  heightF fun i => t ((Fintype.equivFin ι).symm i)

/-- The formula for the height of `2`. -/
noncomputable def htTwo (γ : Type*) : Formula gvf γ := heightF ![1 + 1, 1]

/-! ### Algebraically closed fields -/

/-- The term `x ^ n + a_{n-1} x ^ (n-1) + ⋯ + a_0` in the variables `a_i = Sum.inl i` and
`x = Sum.inr 0`. -/
def monicTerm (n : ℕ) : gvf.Term (Fin n ⊕ Fin 1) :=
  (List.ofFn fun i : Fin n => (var (Sum.inl i.rev) : gvf.Term (Fin n ⊕ Fin 1))).foldl
    (fun t c => t * var (Sum.inr 0) + c) 1

/-- The conditions that say that every monic polynomial of degree `n` has a zero. -/
noncomputable def acTheory (e : ℝ) (n : ℕ) : Theory gvf :=
  forallExistsTheory (α := Fin n) (β := Fin 1) (fun t => n * t + Real.logb 2 n * e)
    (.eq (monicTerm n) 0)

/-! ### An element of positive height -/

/-- The sentence `1 - sup_x χ_2(ht x) · (1 - min 1 |ht x - 1|)`. Its value is `0` if and only if
there are elements whose heights are arbitrarily close to `1`. -/
noncomputable def posSentence : Sentence gvf :=
  1 - Formula.supAll (β := Fin 1) (cutoff 2 1 one_pos)
    (1 - min 1 (Formula.ht (var 0) - 1).abs)

/-! ### The bound for the defects -/

section Beta

variable (r n : ℕ)

/-- The variables of the outer quantifier: the entries of the matrix `B`, and `none` for `-1`. -/
abbrev BVar : Type := Option (Fin n × Fin r)

/-- The variables of the inner quantifier: the entries of the matrix `C`. -/
abbrev CVar : Type := Fin r × Fin r

/-- The variables of the polynomials: the entries of `B` and of `C`. -/
abbrev BCVar : Type := (Fin n × Fin r) ⊕ (Fin r × Fin r)

/-- The matrix `X` with the identity matrix above the matrix `B` of variables. -/
noncomputable def polyX : Matrix (Fin r ⊕ Fin n) (Fin r) (MvPolynomial (BCVar r n) ℤ) :=
  Matrix.fromRows 1 (Matrix.of fun i j => X (Sum.inl (i, j)))

/-- The matrix `C` of variables. -/
noncomputable def polyC : Matrix (Fin r) (Fin r) (MvPolynomial (BCVar r n) ℤ) :=
  Matrix.of fun i j => X (Sum.inr (i, j))

/-- The place of a variable of a polynomial in the formulas. -/
def bcRelabel : Option (BCVar r n) → BVar r n ⊕ CVar r
  | none => Sum.inl none
  | some (Sum.inl b) => Sum.inl (some b)
  | some (Sum.inr c) => Sum.inr c

/-- The term for a polynomial in the entries of `B` and `C`. -/
noncomputable def bcTerm (p : MvPolynomial (BCVar r n) ℤ) : gvf.Term (BVar r n ⊕ CVar r) :=
  (termOf p).relabel (bcRelabel r n)

variable [NeZero r]

/-- The amount by which the columns of `X C` violate the bound: the positive part of
`∑ⱼ h((XC)ⱼ) - h(∧ʳ X) - r log₂ r · ht 2`. -/
noncomputable def violation : Formula gvf (BVar r n ⊕ CVar r) :=
  max 0 ((BoundedFormula.sum fun j : Fin r =>
      heightG fun i : Fin r ⊕ Fin n => bcTerm r n ((polyX r n * polyC r n) i j)) -
    heightG (fun f : Fin r → Fin r ⊕ Fin n => bcTerm r n (minors (polyX r n) f)) -
    Formula.const (r * Real.logb 2 r) * htTwo _)

/-- The bound for the heights of the entries of `C`. -/
def betaBound (l : ℕ) : ℝ := (n * r + 3 * r ^ 2) * (l + 1) + 1

/-- The formula `P`: how well the bound can be attained by an invertible matrix `C` whose entries
have a height of at most about `betaBound r n l`. -/
noncomputable def attained (l : ℕ) : Formula gvf (BVar r n) :=
  Formula.sup (β := CVar r) (cutoff (betaBound r n l) 1 one_pos)
    (Formula.eq (bcTerm r n (polyC r n).det) 0 * (1 - min 1 (violation r n)))

/-- The sentence `sup_{B, z} χ_l(ht (B, z)) · χ_l(ht 2) · [z + 1 = 0] · (1 - P)`. -/
noncomputable def betaSentence (l : ℕ) : Sentence gvf :=
  Formula.supAll (β := BVar r n) (cutoff l 1 one_pos)
    ((htTwo _).map (cutoff l 1 one_pos).toContinuousMap *
      (1 - Formula.eq (var none + 1) 0) * (1 - attained r n l))

end Beta

/-! ### The theory -/

/-- The axioms of the model companion: the axioms of globally valued fields with Archimedean error
at most `e`, algebraic closedness, an element of positive height, and the bound `k r ht 2` for the
defects in the ranks `r = 2 ^ k`. -/
noncomputable def axB (e : ℝ) : Theory gvf :=
  GVFAx e ∪ (⋃ n : ℕ, ⋃ _ : 1 ≤ n, acTheory e n) ∪ {posSentence} ∪
    Set.range fun x : ℕ × ℕ × ℕ => betaSentence (2 ^ x.1) x.2.1 (x.2.2 + 1)

theorem GVFAx_subset_axB (e : ℝ) : GVFAx e ⊆ axB e := fun _ h => .inl (.inl (.inl h))

variable {e : ℝ} {K : Type w} [Field K]

/-! ### Values in a globally valued field -/

section Values

variable (H : GVFHeight e K) {α : Type*}

/-- The value of a formula in the structure of a globally valued field. -/
local notation "val[" H "]" => @Formula.value gvf _ (GVFHeight.toStructure H) _

/-- The value of a term in the structure of a globally valued field. -/
local notation "tv[" H "]" => @termValue gvf _ (GVFHeight.toStructure H) _

theorem termValue_toStr_add (v : α → K) (s t : gvf.Term α) :
    tv[H] v (s + t) = tv[H] v s + tv[H] v t := rfl

theorem termValue_toStr_mul (v : α → K) (s t : gvf.Term α) :
    tv[H] v (s * t) = tv[H] v s * tv[H] v t := rfl

theorem termValue_toStr_one (v : α → K) : tv[H] v (1 : gvf.Term α) = 1 := rfl

theorem termValue_toStr_zero (v : α → K) : tv[H] v (0 : gvf.Term α) = 0 := rfl

/-- The value of the formula `heightG t` is the height of the tuple of the values of the terms. -/
theorem value_heightG {ι : Type*} [Fintype ι] [Nonempty ι] (t : ι → gvf.Term α) (v : α → K) :
    val[H] (heightG t) v = H.height fun i => tv[H] v (t i) := by
  have : NeZero (Fintype.card ι) := ⟨Fintype.card_ne_zero⟩
  rw [heightG, @value_heightF _ _ H.toStructure, H.height_eq (Fintype.equivFin ι).symm]
  rfl

theorem value_htTwo (v : α → K) : val[H] (htTwo α) v = H.ht 2 := by
  rw [htTwo, @value_heightF _ _ H.toStructure, ← one_add_one_eq_two]
  refine congrArg H.toFun (funext fun i => ?_)
  fin_cases i <;> rfl

/-! #### Algebraically closed fields -/

/-- The value of a term that is built by the rule of Horner. -/
theorem termValue_foldl (v : α → K) (x : gvf.Term α) (l : List (gvf.Term α)) (t : gvf.Term α) :
    tv[H] v (l.foldl (fun t c => t * x + c) t) =
      (l.map (tv[H] v)).foldl (fun s c => s * tv[H] v x + c) (tv[H] v t) := by
  induction l generalizing t with
  | nil => rfl
  | cons c l ih => rw [List.foldl_cons, ih, List.map_cons, List.foldl_cons]; rfl

/-- The rule of Horner for the polynomial `s zⁿ + a_{n-1} z^{n-1} + ⋯ + a_0`. -/
theorem foldl_ofFn_rev (z : K) : ∀ (n : ℕ) (a : Fin n → K) (s : K),
    (List.ofFn fun i : Fin n => a i.rev).foldl (fun s c => s * z + c) s =
      s * z ^ n + ∑ i, a i * z ^ (i : ℕ)
  | 0, a, s => by simp
  | n + 1, a, s => by
    rw [List.ofFn_succ, List.foldl_cons]
    have h := foldl_ofFn_rev z n (fun i => a i.castSucc) (s * z + a (Fin.last n))
    simp only [Fin.rev_succ, Fin.rev_zero] at h ⊢
    rw [h, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    ring

/-- The value of the term `monicTerm n`. -/
theorem termValue_monicTerm (n : ℕ) (v : Fin n ⊕ Fin 1 → K) :
    tv[H] v (monicTerm n) =
      v (Sum.inr 0) ^ n + ∑ i, v (Sum.inl i) * v (Sum.inr 0) ^ (i : ℕ) := by
  rw [monicTerm, termValue_foldl, List.map_ofFn]
  have h := foldl_ofFn_rev (v (Sum.inr 0)) n (fun i => v (Sum.inl i)) 1
  rw [one_mul] at h
  exact h

/-- The meaning of the theories `acTheory e n`: a globally valued field is a model of all of them
if and only if it is algebraically closed. -/
theorem models_acTheory_iff :
    Models H.toStr (⋃ n : ℕ, ⋃ _ : 1 ≤ n, acTheory e n) ↔ IsAlgClosed K := by
  have key (n : ℕ) : Models H.toStr (acTheory e n) ↔
      ∀ a : Fin n → K, ∃ z : K, z ^ n + ∑ i, a i * z ^ (i : ℕ) = 0 := by
    have hR : Monotone fun t : ℝ => n * t + Real.logb 2 n * e :=
      fun s t hst => add_le_add_left (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg n)) _
    have h1 (x : Fin n → K) (y : Fin 1 → K) :
        val[H] (.eq (monicTerm n) 0) (Sum.elim x y) = 0 ↔
          y 0 ^ n + ∑ i, x i * y 0 ^ (i : ℕ) = 0 := by
      rw [@Formula.value_eq _ _ H.toStructure, eqValue_eq_zero_iff, termValue_monicTerm]
      rfl
    rw [acTheory]
    refine (@models_forallExistsTheory _ (moduli e) K H.toStructure _ _ _ _ H.isGauged _ hR _
      (fun x y => ?_) fun x y hy => ?_).trans ⟨fun h a => ?_, fun h x => ?_⟩
    · rw [@Formula.value_eq _ _ H.toStructure]
      exact eqValue_eq_zero_or_one _ _
    · rw [@tupleGauge_of_unique _ _ H.toStructure]
      refine (H.ht_le_of_root x ((h1 x y).1 hy)).trans (add_le_add_left ?_ _)
      refine (H.height_option_le_sum_ht _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ _ fun j _ =>
        @gauge_le_tupleGauge _ _ H.toStructure _ _ x j).trans (le_of_eq ?_)
      simp
    · obtain ⟨y, hy⟩ := h a
      exact ⟨y 0, (h1 a y).1 hy⟩
    · obtain ⟨z, hz⟩ := h x
      exact ⟨fun _ => z, (h1 x _).2 hz⟩
  rw [models_iUnion]
  simp only [models_iUnion, key]
  refine ⟨fun h => IsAlgClosed.of_exists_root _ fun p hp hp' => ?_, fun _ n hn a => ?_⟩
  · obtain ⟨z, hz⟩ := h p.natDegree hp'.natDegree_pos fun j => p.coeff j
    refine ⟨z, ?_⟩
    rw [hp.as_sum, Finset.sum_range]
    simpa [Polynomial.eval_finsetSum] using hz
  · have h1 := Polynomial.degree_sum_fin_lt a
    have h2 := (Polynomial.degree_add_eq_left_of_degree_lt
      (h1.trans_eq (Polynomial.degree_X_pow (R := K) n).symm)).trans (Polynomial.degree_X_pow n)
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _
      (h2.trans_ne (Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 hn)))
    exact ⟨z, by simpa [Polynomial.IsRoot, Polynomial.eval_finsetSum] using hz⟩

/-! #### An element of positive height -/

/-- The meaning of the sentence `posSentence`: an algebraically closed globally valued field gives
it the value `0` if and only if it contains an element of positive height. -/
theorem valueIn_posSentence_eq_zero_iff [IsAlgClosed K] :
    posSentence.valueIn H.toStr = 0 ↔ ∃ x, 0 < H.ht x := by
  let φ : Formula gvf (Empty ⊕ Fin 1) :=
    (1 - min 1 (Formula.ht (var 0) - 1).abs : Formula gvf (Fin 1)).relabel Sum.inr
  have hφ (y : Fin 1 → K) : val[H] φ (Sum.elim Empty.elim y) = 1 - min 1 |H.ht (y 0) - 1| := by
    simp only [φ, @Formula.value_relabel _ _ H.toStructure, Sum.elim_comp_inr]
    rfl
  have hval : posSentence.valueIn H.toStr =
      1 - val[H] (Formula.sup (cutoff 2 1 one_pos) φ) Empty.elim := rfl
  have hg (y : Fin 1 → K) : @tupleGauge gvf K H.toStructure _ y = H.ht (y 0) :=
    @tupleGauge_of_unique _ _ H.toStructure _ _ y
  rw [hval, sub_eq_zero]
  refine ⟨fun h => ?_, fun ⟨x, hx⟩ => le_antisymm ?_ ?_⟩
  · obtain ⟨y, hy⟩ := @Formula.exists_lt_of_lt_value_sup _ _ H.toStructure _ _ _ _ _ _ 0 le_rfl
      (zero_lt_one.trans_eq h)
    rw [hφ] at hy
    refine ⟨y 0, ?_⟩
    have h1 : 0 < 1 - min 1 |H.ht (y 0) - 1| :=
      pos_of_mul_pos_right hy (cutoff_nonneg one_pos)
    have h2 : |H.ht (y 0) - 1| < 1 := by
      by_contra h3
      rw [min_eq_left (not_lt.1 h3)] at h1
      exact lt_irrefl _ (h1.trans_eq (sub_self 1))
    linarith [(abs_lt.1 h2).1]
  · refine le_of_forall_sub_le fun ε hε => ?_
    obtain ⟨y, hy⟩ := H.exists_ht_mem_Ioo hx (le_max_left 0 (1 - ε)) (r := max 0 (1 - ε)) (s := 1)
      (max_lt zero_lt_one (by linarith))
    have h1 := @Formula.le_value_sup _ (moduli e) K H.toStructure _ _ _ (cutoff 2 1 one_pos) φ
      Empty.elim H.isGauged fun _ => y
    rw [hφ, hg, cutoff_eq_one one_pos (by rw [abs_of_nonneg (H.ht_nonneg y)]; linarith [hy.2]),
      one_mul] at h1
    refine le_trans ?_ h1
    have h2 : |H.ht y - 1| ≤ ε := by
      rw [abs_le]
      constructor <;> linarith [hy.2, hy.1, le_max_right 0 (1 - ε)]
    linarith [min_le_right 1 |H.ht y - 1|]
  · refine @Formula.value_sup_le _ _ H.toStructure _ _ _ _ _ _ 1 zero_le_one fun y => ?_
    rw [hφ]
    refine (mul_le_mul (cutoff_le_one one_pos) ?_ ?_ zero_le_one).trans_eq (one_mul 1)
    · linarith [le_min zero_le_one (abs_nonneg (H.ht (y 0) - 1))]
    · linarith [min_le_left 1 |H.ht (y 0) - 1|]

/-! #### The bound for the defects -/

section BetaValues

variable {r n : ℕ}

/-- The matrix `B` that is given by a tuple of values of the variables of the outer quantifier. -/
def matB (v : BVar r n → K) : Matrix (Fin n) (Fin r) K := Matrix.of fun i j => v (some (i, j))

/-- The matrix `C` that is given by a tuple of values of the variables of the inner quantifier. -/
def matC (c : CVar r → K) : Matrix (Fin r) (Fin r) K := Matrix.of fun i j => c (i, j)

/-- The matrix with the identity matrix above the matrix `B`. -/
abbrev matX (v : BVar r n → K) : Matrix (Fin r ⊕ Fin n) (Fin r) K :=
  Matrix.fromRows 1 (matB v)

theorem map_polyX (v : BVar r n → K) (c : CVar r → K) :
    (polyX r n).map (aeval (Sum.elim (fun b => v (some b)) c)) = matX v := by
  ext i j
  rcases i with i | i
  · simp [polyX, Matrix.one_apply, apply_ite]
  · simp [polyX, matB]

theorem map_polyC (v : BVar r n → K) (c : CVar r → K) :
    (polyC r n).map (aeval (Sum.elim (fun b => v (some b)) c)) = matC c := by
  ext i j
  simp [polyC, matC]

theorem aeval_polyX_mul_polyC (v : BVar r n → K) (c : CVar r → K) (i : Fin r ⊕ Fin n)
    (j : Fin r) : aeval (Sum.elim (fun b => v (some b)) c) ((polyX r n * polyC r n) i j) =
      (matX v * matC c) i j := by
  rw [← map_polyX v c, ← map_polyC v c, ← Matrix.map_mul]
  rfl

theorem aeval_minors_polyX (v : BVar r n → K) (c : CVar r → K) (f : Fin r → Fin r ⊕ Fin n) :
    aeval (Sum.elim (fun b => v (some b)) c) (minors (polyX r n) f) =
      minors (matX v) f := by
  rw [minors, minors, AlgHom.map_det, ← map_polyX v c]
  rfl

theorem aeval_det_polyC (v : BVar r n → K) (c : CVar r → K) :
    aeval (Sum.elim (fun b => v (some b)) c) (polyC r n).det = (matC c).det := by
  rw [AlgHom.map_det, ← map_polyC v c]
  rfl

/-- The value of the term for a polynomial in the entries of `B` and `C`, if the variable `none` has
the value `-1`. -/
theorem termValue_bcTerm {v : BVar r n → K} (hv : v none = -1) (c : CVar r → K)
    (p : MvPolynomial (BCVar r n) ℤ) :
    tv[H] (Sum.elim v c) (bcTerm r n p) = aeval (Sum.elim (fun b => v (some b)) c) p := by
  have h : Sum.elim v c ∘ bcRelabel r n =
      fun o => o.elim (-1) (Sum.elim (fun b => v (some b)) c) := by
    funext o
    rcases o with _ | b | b <;> simp [bcRelabel, hv]
  rw [bcTerm, @termValue_relabel _ _ H.toStructure, h]
  exact (termValue_eq_aeval H.toFun _ _).trans (by rw [intPolyOfTerm_termOf])

theorem rho_mul_eq (r : ℕ) : H.rho * r * Real.log r = r * Real.logb 2 r * H.ht 2 := by
  rw [GVFHeight.rho, Real.logb]
  ring

variable [NeZero r]

/-- The value of the formula `violation r n`. -/
theorem value_violation {v : BVar r n → K} (hv : v none = -1) (c : CVar r → K) :
    val[H] (violation r n) (Sum.elim v c) =
      max 0 (H.colSum (matX v * matC c) -
        H.plucker (matX v) - H.rho * r * Real.log r) := by
  rw [violation, rho_mul_eq]
  simp only [Formula.value_max, Formula.value_zero, Formula.value_sub, Formula.value_sum,
    Formula.value_mul, Formula.value_const, value_heightG, value_htTwo, termValue_bcTerm H hv,
    aeval_polyX_mul_polyC, aeval_minors_polyX]
  rfl

/-- The value of the formula in the supremum of `attained r n l`. -/
theorem value_attained_body {v : BVar r n → K} (hv : v none = -1) (c : CVar r → K) :
    val[H] (Formula.eq (bcTerm r n (polyC r n).det) 0 * (1 - min 1 (violation r n)))
      (Sum.elim v c) = eqValue (matC c).det 0 *
        (1 - min 1 (max 0 (H.colSum (matX v * matC c) -
          H.plucker (matX v) - H.rho * r * Real.log r))) := by
  rw [← value_violation H hv, ← aeval_det_polyC v c, ← termValue_bcTerm H hv,
    @Formula.value_mul _ _ H.toStructure, @Formula.value_eq _ _ H.toStructure]
  rfl

/-- The condition `betaSentence r n l = 0`, with the outer quantifier written out. -/
theorem valueIn_betaSentence_eq_zero_iff_forall (l : ℕ) :
    (betaSentence r n l).valueIn H.toStr = 0 ↔ ∀ v : BVar r n → K,
      cutoff l 1 one_pos (@tupleGauge gvf K H.toStructure _ v) *
        (cutoff l 1 one_pos (H.ht 2) * (1 - eqValue (v none + 1) 0) *
          (1 - val[H] (attained r n l) v)) ≤ 0 := by
  refine (@Formula.valueIn_supAll_eq_zero_iff gvf (moduli e) K H.toStructure _ _ H.isGauged
    _ _).trans (forall_congr' fun v => ?_)
  have h1 : val[H] (Formula.eq (var none + 1) 0) v = eqValue (v none + 1) 0 :=
    @Formula.value_eq _ _ H.toStructure _ _ _ _
  rw [← h1, ← value_htTwo H v]
  exact Iff.rfl

/-- If the bound `SatB r n` holds, then for all matrices `B` whose entries have a height of at
most `l + 1` the formula `attained r n l` has the value `1`, if the height of `2` is at most
`l + 1`. -/
theorem one_le_value_attained (hS : H.SatB r n) (l : ℕ) {v : BVar r n → K} (hv : v none = -1)
    (hB : ∀ b, H.ht (v (some b)) ≤ l + 1) (h2 : H.ht 2 ≤ l + 1) :
    1 ≤ val[H] (attained r n l) v := by
  refine le_of_forall_sub_le fun ε hε => ?_
  obtain ⟨C, hC, hC', h⟩ := hS.exists_ht_le (B := matB v) (fun i j => hB (i, j)) h2
    (lt_min hε one_pos) (min_le_right ε 1)
  have h1 := @Formula.le_value_sup _ (moduli e) K H.toStructure _ _ _
    (cutoff (betaBound r n l) 1 one_pos)
    (Formula.eq (bcTerm r n (polyC r n).det) 0 * (1 - min 1 (violation r n))) v H.isGauged
    fun q => C q.1 q.2
  have h3 : @tupleGauge gvf K H.toStructure _ (fun q : CVar r => C q.1 q.2) ≤ betaBound r n l :=
    @tupleGauge_le _ _ H.toStructure _ _ _
      ((H.ht_nonneg _).trans (hC' default default))
      fun q => hC' q.1 q.2
  have h4 : matC (fun q : CVar r => C q.1 q.2) = C := rfl
  rw [value_attained_body H hv, h4, eqValue_of_ne hC, one_mul, cutoff_eq_one one_pos
    (by rwa [abs_of_nonneg (@IsGauged.tupleGauge_nonneg _ _ _ H.toStructure _ H.isGauged _)]),
    one_mul] at h1
  refine le_trans ?_ h1
  have h5 : max 0 (H.colSum (matX v * C) - H.plucker (matX v) - H.rho * r * Real.log r) ≤ ε :=
    max_le hε.le (by linarith [min_le_left ε 1])
  linarith [min_le_right 1
    (max 0 (H.colSum (matX v * C) - H.plucker (matX v) - H.rho * r * Real.log r))]

/-- The bound `SatB r n` gives all sentences `betaSentence r n l` the value `0`. -/
theorem valueIn_betaSentence_eq_zero_of_satB (hS : H.SatB r n) (l : ℕ) :
    (betaSentence r n l).valueIn H.toStr = 0 := by
  refine (valueIn_betaSentence_eq_zero_iff_forall H l).2 fun v => ?_
  by_cases h1 : cutoff (l : ℝ) 1 one_pos (@tupleGauge gvf K H.toStructure _ v) = 0
  · rw [h1, zero_mul]
  by_cases h2 : cutoff (l : ℝ) 1 one_pos (H.ht 2) = 0
  · rw [h2, zero_mul, zero_mul, mul_zero]
  by_cases hv : v none = -1
  · have h3 (b : Fin n × Fin r) : H.ht (v (some b)) ≤ l + 1 :=
      (@gauge_le_tupleGauge _ _ H.toStructure _ _ v (some b)).trans
        ((le_abs_self _).trans (abs_lt_of_cutoff_ne_zero one_pos h1).le)
    have h4 := one_le_value_attained H hS l hv h3
      ((le_abs_self _).trans (abs_lt_of_cutoff_ne_zero one_pos h2).le)
    refine mul_nonpos_of_nonneg_of_nonpos (cutoff_nonneg one_pos)
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (cutoff_nonneg one_pos) ?_) (by linarith))
    linarith [eqValue_le_one (v none + 1) 0]
  · rw [eqValue_of_ne fun h => hv (eq_neg_of_add_eq_zero_left h), sub_self, mul_zero, zero_mul,
      mul_zero]

/-- If all sentences `betaSentence r n l` with `l ≥ 1` have the value `0`, then the bound `SatB r n`
holds. -/
theorem satB_of_valueIn_betaSentence
    (h : ∀ l : ℕ, (betaSentence r n (l + 1)).valueIn H.toStr = 0) : H.SatB r n := by
  intro B ε hε
  let v : BVar r n → K := fun o => o.elim (-1) fun b => B b.1 b.2
  have hv : v none = -1 := rfl
  have hB : matX v = Matrix.fromRows 1 B := rfl
  obtain ⟨l, hl⟩ := exists_nat_ge (max (H.ht 2) (@tupleGauge gvf K H.toStructure _ v))
  have hl' : (l : ℝ) ≤ (l + 1 : ℕ) := by exact_mod_cast l.le_succ
  have h1 := (valueIn_betaSentence_eq_zero_iff_forall H (l + 1)).1 (h l) v
  rw [cutoff_eq_one one_pos (by
      rw [abs_of_nonneg (@IsGauged.tupleGauge_nonneg _ _ _ H.toStructure _ H.isGauged _)]
      exact ((le_max_right _ _).trans hl).trans hl'),
    cutoff_eq_one one_pos (by
      rw [abs_of_nonneg (H.ht_nonneg 2)]
      exact ((le_max_left _ _).trans hl).trans hl'),
    hv, neg_add_cancel, eqValue_self, sub_zero, one_mul, one_mul, one_mul] at h1
  -- a matrix `C` at which the formula in the supremum is larger than `1 - min ε (1 / 2)`
  have hδ : 0 < min ε (1 / 2) := lt_min hε (by norm_num)
  have hδ' : min ε (1 / 2) < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨c, hc⟩ := @Formula.exists_lt_of_lt_value_sup _ _ H.toStructure _ _ _ _ _ _
    (1 - min ε (1 / 2)) (by linarith) (show 1 - min ε (1 / 2) < val[H] (attained r n (l + 1)) v
      by linarith)
  rw [value_attained_body H hv, hB] at hc
  set D := H.colSum (Matrix.fromRows (1 : Matrix (Fin r) (Fin r) K) B * matC c) -
    H.plucker (Matrix.fromRows (1 : Matrix (Fin r) (Fin r) K) B) - H.rho * r * Real.log r
  have h2 : 0 ≤ 1 - min 1 (max 0 D) := by linarith [min_le_left 1 (max 0 D)]
  have h3 : (matC c).det ≠ 0 := fun h0 => by
    rw [h0, eqValue_self, zero_mul, mul_zero] at hc
    linarith
  rw [eqValue_of_ne h3, one_mul] at hc
  have h4 : 1 - min ε (1 / 2) < 1 - min 1 (max 0 D) :=
    hc.trans_le ((mul_le_mul_of_nonneg_right (cutoff_le_one one_pos) h2).trans_eq (one_mul _))
  have h5 : max 0 D < 1 := by
    by_contra h6
    rw [min_eq_left (not_lt.1 h6)] at h4
    linarith
  rw [min_eq_right h5.le] at h4
  refine ⟨matC c, h3, ?_⟩
  linarith [le_max_right 0 D, min_le_left ε (1 / 2)]

end BetaValues

end Values

/-- The meaning of the sentences `betaSentence`: a globally valued field satisfies the conditions
`betaSentence r n l = 0` for all `l ≥ 1` if and only if it satisfies the bound `SatB r n`. -/
theorem valueIn_betaSentence_eq_zero_iff (H : GVFHeight e K) (r n : ℕ) [NeZero r] :
    (∀ l : ℕ, (betaSentence r n (l + 1)).valueIn H.toStr = 0) ↔ H.SatB r n := by
  exact ⟨satB_of_valueIn_betaSentence H,
    fun h l => valueIn_betaSentence_eq_zero_of_satB H h (l + 1)⟩

/-- The models of the axioms: a globally valued field is a model of `axB e` if and only if it is
algebraically closed, contains an element of positive height, and satisfies the bound
`k r ht 2` for the subspaces of dimension `r = 2 ^ k` of all spaces `K ^ (r + n)` on which the
first `r` coordinates are independent. This is Proposition 6.4 of the paper. -/
theorem models_axB_iff (H : GVFHeight e K) :
    Models H.toStr (axB e) ↔
      IsAlgClosed K ∧ (∃ x, 0 < H.ht x) ∧ ∀ k n : ℕ, H.SatB (2 ^ k) n := by
  have hb : Models H.toStr
      (Set.range fun x : ℕ × ℕ × ℕ => betaSentence (2 ^ x.1) x.2.1 (x.2.2 + 1)) ↔
        ∀ k n : ℕ, H.SatB (2 ^ k) n := by
    rw [Models, Set.forall_mem_range]
    exact ⟨fun h k n => (valueIn_betaSentence_eq_zero_iff H (2 ^ k) n).1 fun l => h (k, n, l),
      fun h x => (valueIn_betaSentence_eq_zero_iff H _ _).2 (h _ _) _⟩
  have hp : Models H.toStr {posSentence} ↔ posSentence.valueIn H.toStr = 0 := by
    simp [Models]
  rw [axB, models_union, models_union, models_union, hb, hp, models_acTheory_iff]
  constructor
  · rintro ⟨⟨⟨-, h1⟩, h2⟩, h3⟩
    exact ⟨h1, (valueIn_posSentence_eq_zero_iff H).1 h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨⟨H.models_GVFAx, h1⟩, (valueIn_posSentence_eq_zero_iff H).2 h2⟩, h3⟩

end P0102
