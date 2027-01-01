module

public import Formalized.P0021.GermSort
import Formalized.Common.EncardUnion
import Mathlib.LinearAlgebra.Lagrange

/-!
# Codes for finite sets

Let `F` be an infinite field that is a sort of a valued field `K` with definable operations, for
example `K` itself or the residue field. A definable family of finite subsets of `F ^ n` with at
most `N` elements has a definable map to a power of `F` that determines the sets
(`P0021.exists_code`).

A finite subset of `F` is determined by the coefficients of the monic polynomial whose roots are the
elements of the set (`P0021.exists_code₁`). For a finite set of tuples `a` we consider the sets of
the elements `∑ i, a i * t ^ i`, for sufficiently many constants `t`.
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language TauCeti

universe u

namespace P0021

variable {K : Type u} [Field K] [ValuedField K]

variable {F Y : Type*} [Field F] [PlotSpace valLang K F] [IsSort valLang K F]
  [PlotSpace valLang K Y] [IsSort valLang K Y]

/-! ### Definable operations -/

section Operations

variable {X : Type*} [PlotSpace valLang K X] (hadd : Def[K] fun p : F × F => p.1 + p.2)
  (hmul : Def[K] fun p : F × F => p.1 * p.2)

include hadd in
theorem def_sum_of_add {I : Type*} (s : Finset I) {f : I → X → F} (hf : ∀ i, Def[K] (f i)) :
    Def[K] fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using DefinableOver.const_sort (0 : F)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact hadd.comp (.prodMk (hf i) ih)

include hmul in
theorem def_pow_of_mul {f : X → F} (hf : Def[K] f) (n : ℕ) : Def[K] fun x => f x ^ n := by
  induction n with
  | zero => simpa using DefinableOver.const_sort (1 : F)
  | succ n ih =>
    simp only [pow_succ]
    exact hmul.comp (.prodMk ih hf)

include hadd hmul in
/-- The value of a polynomial whose coefficients depend definably on `x`. -/
theorem def_eval_of_ops {n : ℕ} {c : X → Fin n → F} {b : X → F} (hc : Def[K] c) (hb : Def[K] b) :
    Def[K] fun x => ∑ j, c x j * b x ^ (j : ℕ) :=
  def_sum_of_add hadd _ fun j => hmul.comp (.prodMk (by fun_prop) (def_pow_of_mul hmul hb _))

end Operations

variable (hadd : Def[K] fun p : F × F => p.1 + p.2) (hmul : Def[K] fun p : F × F => p.1 * p.2)

/-! ### Subsets of the field -/

/-- The polynomial with given coefficients. -/
private noncomputable def toPoly {n : ℕ} (c : Fin n → F) : Polynomial F :=
  ∑ j, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)

private theorem eval_toPoly {n : ℕ} (c : Fin n → F) (b : F) :
    (toPoly c).eval b = ∑ j, c j * b ^ (j : ℕ) := by
  simp [toPoly, Polynomial.eval_finsetSum]

private theorem coeff_toPoly {n : ℕ} (c : Fin n → F) (j : Fin n) : (toPoly c).coeff j = c j := by
  rw [toPoly, Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
  · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
  · intro i _ hi
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right]
    exact fun h => hi (Fin.ext h.symm)
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- The coefficients `c` belong to the monic polynomial whose roots are the elements of the finite
set `C`. -/
private def IsCode {N : ℕ} (C : Set F) (c : Fin (N + 1) → F) : Prop :=
  ∃ m : Fin (N + 1), (C.encard ≤ (m : ℕ) ∧ ∀ l : Fin (N + 1), l < m → ¬ C.encard ≤ (l : ℕ)) ∧
    c m = 1 ∧ (∀ j, m < j → c j = 0) ∧ ∀ b, b ∈ C → ∑ j, c j * b ^ (j : ℕ) = 0

private theorem toPoly_eq_iff {n : ℕ} {c : Fin n → F} {P : Polynomial F} (hP : P.natDegree < n) :
    toPoly c = P ↔ ∀ j : Fin n, c j = P.coeff j := by
  constructor
  · rintro rfl j
    exact (coeff_toPoly c j).symm
  · intro h
    ext i
    by_cases hi : i < n
    · rw [← h ⟨i, hi⟩, ← coeff_toPoly c ⟨i, hi⟩]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hP.trans_le (not_lt.1 hi)), toPoly,
        Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right]
      exact fun h => hi (h ▸ j.2)

private theorem isCode_iff {N : ℕ} {C : Finset F} {c : Fin (N + 1) → F} (hN : C.card ≤ N) :
    IsCode (C : Set F) c ↔ toPoly c = ∏ b ∈ C, (Polynomial.X - Polynomial.C b) := by
  have hmonic : (∏ b ∈ C, (Polynomial.X - Polynomial.C b)).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun b _ => Polynomial.monic_X_sub_C b
  have hdeg : (∏ b ∈ C, (Polynomial.X - Polynomial.C b)).natDegree = C.card := by simp
  constructor
  · rintro ⟨m, ⟨h₁, h₂⟩, h₃, h₄, h₅⟩
    rw [encard_coe_eq_coe_finsetCard] at h₁
    simp only [encard_coe_eq_coe_finsetCard] at h₂
    have hm : C.card = m := by
      refine le_antisymm (by exact_mod_cast h₁) (not_lt.1 fun h => ?_)
      exact h₂ ⟨C.card, by omega⟩ h le_rfl
    have hdeg' : (toPoly c).natDegree ≤ m := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
      by_cases hj : m < j
      · rw [h₄ j hj]
        simp
      · exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (not_lt.1 hj)
    have hc : (toPoly c).coeff m = 1 := by rw [coeff_toPoly, h₃]
    have hmonic' : (toPoly c).Monic := Polynomial.monic_of_natDegree_le_of_coeff_eq_one _ hdeg' hc
    have hdeg'' : (toPoly c).natDegree = m := le_antisymm hdeg'
      (Polynomial.le_natDegree_of_ne_zero (by rw [hc]; exact one_ne_zero))
    refine Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq C ?_ fun b hb => ?_
    · refine (Polynomial.degree_sub_lt_left ?_ hmonic'.ne_zero ?_).trans_eq ?_
      · rw [Polynomial.degree_eq_natDegree hmonic'.ne_zero,
          Polynomial.degree_eq_natDegree hmonic.ne_zero, hdeg, hdeg'', hm]
      · rw [hmonic'.leadingCoeff, hmonic.leadingCoeff]
      · rw [Polynomial.degree_eq_natDegree hmonic'.ne_zero, hdeg'', hm]
    · rw [eval_toPoly, h₅ b hb, Polynomial.eval_prod, eq_comm, Finset.prod_eq_zero_iff]
      exact ⟨b, hb, by simp⟩
  · intro h
    have h' := (toPoly_eq_iff (by omega)).1 h
    refine ⟨⟨C.card, by omega⟩, ⟨?_, fun l hl => ?_⟩, ?_, fun j hj => ?_, fun b hb => ?_⟩
    · rw [encard_coe_eq_coe_finsetCard]
    · rw [encard_coe_eq_coe_finsetCard]
      exact fun h => absurd hl (not_lt.2 (by exact_mod_cast h))
    · rw [h']
      have := hmonic.coeff_natDegree
      rwa [hdeg] at this
    · rw [h']
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; exact hj)
    · rw [← eval_toPoly, h, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
      exact ⟨b, hb, by simp⟩

omit [IsSort valLang K Y] in
include hadd hmul in
/-- **Codes for finite subsets of the field.** For a definable family of subsets of `F` with at most
`N` elements there is a definable map to a power of `F` that determines the sets. -/
theorem exists_code₁ {C : Y → Set F} (hC : Def[K] C) {N : ℕ} (hN : ∀ w, (C w).encard ≤ N) :
    ∃ q : Y → Fin (N + 1) → F, Def[K] q ∧ ∀ w w', q w = q w' → C w = C w' := by
  have hfin (w) : ∃ D : Finset F, C w = D ∧ D.card ≤ N := by
    have h := finite_of_encard_le_coe (hN w)
    refine ⟨h.toFinset, h.coe_toFinset.symm, ?_⟩
    have h₁ := hN w
    rw [← h.coe_toFinset, encard_coe_eq_coe_finsetCard] at h₁
    exact_mod_cast h₁
  choose D hD hD' using hfin
  let P (w : Y) : Polynomial F := ∏ b ∈ D w, (Polynomial.X - Polynomial.C b)
  have hP (w) : (P w).natDegree < N + 1 := by
    have : (P w).natDegree = (D w).card := by simp [P]
    exact this.trans_lt (Nat.lt_succ_of_le (hD' w))
  let q (w : Y) (j : Fin (N + 1)) : F := (P w).coeff j
  have hq (w) : toPoly (q w) = P w := (toPoly_eq_iff (hP w)).2 fun _ => rfl
  refine ⟨q, ?_, fun w w' h => ?_⟩
  · -- the graph is definable
    refine .of_graph_sort ((congrArg Def[K] (funext fun p : Y × (Fin (N + 1) → F) =>
      propext ?_)).mp (?_ : Def[K] fun p : Y × (Fin (N + 1) → F) => IsCode (C p.1) p.2))
    · rw [hD, isCode_iff (hD' p.1)]
      constructor
      · intro h
        exact (funext ((toPoly_eq_iff (hP p.1)).1 h)).symm
      · intro h
        rw [← h]
        exact hq p.1
    · unfold IsCode
      refine .exists_finite fun m => .and (.and (.encard_le (hC.comp .fst)) (.forall_finite fun l =>
        .imp (.const_prop _) (.not (.encard_le (hC.comp .fst))))) (.and (by fun_prop) (.and
          (by fun_prop) (.forall_sort (.imp (.mem (hC.comp (.comp .fst .fst)) .snd) (.eq_sort
            (def_eval_of_ops hadd hmul (by fun_prop) (by fun_prop)) (by fun_prop))))))
  · have h₁ : P w = P w' := by rw [← hq, ← hq, h]
    have h₂ (w) : (P w).roots = (D w).val := Polynomial.roots_prod_X_sub_C (D w)
    rw [hD, hD]
    refine congrArg _ (Finset.val_injective ?_)
    rw [← h₂, ← h₂, h₁]

/-! ### Sets of tuples -/

omit [PlotSpace valLang K F] [IsSort valLang K F] in
/-- Two different tuples `a` and `a'` of length `n` have the same value `∑ i, a i * t ^ i` for at
most `n` elements `t`. -/
private theorem encard_agree_le {n : ℕ} {a a' : Fin n → F} (h : a ≠ a') :
    {t | ∑ i, a i * t ^ (i : ℕ) = ∑ i, a' i * t ^ (i : ℕ)}.encard ≤ n := by
  classical
  have h₁ : toPoly a - toPoly a' ≠ 0 := by
    intro h₂
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    refine hi ?_
    rw [← coeff_toPoly a i, ← coeff_toPoly a' i, sub_eq_zero.1 h₂]
  have h₂ : (toPoly a - toPoly a').natDegree ≤ n := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_) <;>
      exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ =>
        (Polynomial.natDegree_C_mul_X_pow_le _ _).trans j.2.le
  calc _ ≤ ((toPoly a - toPoly a').roots.toFinset : Set F).encard := encard_le_encard fun t ht => ?_
    _ = (toPoly a - toPoly a').roots.toFinset.card := encard_coe_eq_coe_finsetCard _
    _ ≤ n := by
      exact_mod_cast (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans h₂)
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots h₁, Polynomial.IsRoot,
    Polynomial.eval_sub, eval_toPoly, eval_toPoly, sub_eq_zero]
  exact ht

omit [IsSort valLang K Y] in
include hadd hmul in
/-- **Codes for finite sets of tuples.** For a definable family of subsets of `F ^ n` with at most
`N` elements there is a definable map to a power of `F` with different values at `w` and `w'` if the
sets for `w` and for `w'` are disjoint and not both empty. -/
theorem exists_code [Infinite F] {n : ℕ} {C : Y → Set (Fin n → F)} (hC : Def[K] C) {N : ℕ}
    (hN : ∀ w, (C w).encard ≤ N) : ∃ (m : ℕ) (q : Y → Fin m → F), Def[K] q ∧
      ∀ w w', q w = q w' → (C w).Nonempty → (C w ∩ C w').Nonempty := by
  obtain ⟨T, hT⟩ := Infinite.exists_subset_card_eq F (N * n + 1)
  -- the values of the linear forms that belong to the elements of `T`
  let B (t : T) (w : Y) : Set F := {b | ∃ a, a ∈ C w ∧ ∑ i, a i * (t : F) ^ (i : ℕ) = b}
  have hB (t : T) : Def[K] (B t) := by
    refine .ofPred (.exists_sort (.and (.mem (hC.comp (.comp .fst .fst)) .snd) (.eq_sort ?_
      (by fun_prop))))
    exact def_eval_of_ops hadd hmul (by fun_prop) (by fun_prop)
  have hBN (t : T) (w : Y) : (B t w).encard ≤ N := by
    refine le_trans (encard_le_encard ?_) ((encard_image_le (fun a : Fin n → F =>
      ∑ i, a i * (t : F) ^ (i : ℕ)) (C w)).trans (hN w))
    rintro b ⟨a, ha, rfl⟩
    exact ⟨a, ha, rfl⟩
  choose q hq hq' using fun t => exists_code₁ hadd hmul (hB t) (hBN t)
  let e := Fintype.equivFin (T × Fin (N + 1))
  refine ⟨_, fun w i => q (e.symm i).1 w (e.symm i).2, .pi fun i => ?_, fun w w' h hne => ?_⟩
  · have := hq (e.symm i).1
    fun_prop
  have h₁ (t : T) : B t w = B t w' := hq' t w w' (funext fun j => by
    simpa using congrFun h (e (t, j)))
  obtain ⟨a, ha⟩ := hne
  refine ⟨a, ha, ?_⟩
  by_contra ha'
  -- otherwise there are not enough elements in `T`
  have h₂ : (T : Set F) ⊆ ⋃ a' ∈ C w', {t | ∑ i, a i * t ^ (i : ℕ) = ∑ i, a' i * t ^ (i : ℕ)} := by
    intro t ht
    have h₃ : ∑ i, a i * t ^ (i : ℕ) ∈ B ⟨t, ht⟩ w' := h₁ ⟨t, ht⟩ ▸ ⟨a, ha, rfl⟩
    obtain ⟨a', ha', h₄⟩ := h₃
    exact mem_biUnion ha' h₄.symm
  have h₃ := (encard_le_encard h₂).trans (encard_biUnion_le_mul (hN w') fun a' ha'' =>
    encard_agree_le fun h => ha' (h ▸ ha''))
  rw [encard_coe_eq_coe_finsetCard, hT] at h₃
  exact absurd h₃ (by exact_mod_cast Nat.not_succ_le_self _)

end P0021
