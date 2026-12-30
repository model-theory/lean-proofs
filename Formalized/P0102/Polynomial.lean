module

public import Formalized.P0102.Field
public import Formalized.Common.GaugedLogic.ExistentiallyClosed
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Existential closedness of globally valued fields in terms of polynomials

A term with parameters in a field `K` is a polynomial over `K`. In this file existential closedness
of an extension `K ⊆ L` of globally valued fields is described with polynomials and heights.

## Main definition

* `P0102.polyOfTerm t`: the polynomial that is given by a term `t` with parameters in `K`.

## Main results

* `P0102.termValue_eq_eval₂`: the value of a term is the value of its polynomial.
* `P0102.polyOfTerm_surjective`: every polynomial is given by a term.
* `P0102.exists_eval_of_isExistentiallyClosed_of_finite`: if `K` is existentially closed in `L`,
  then a tuple `a` in `L` can be replaced by a tuple `a'` in `K` such that finitely many polynomial
  equations and one inequation are preserved, and finitely many heights are changed by less than
  `ε`.
* `P0102.isAlgClosed_of_isExistentiallyClosed`: a field that is existentially closed in an
  algebraically closed field is algebraically closed.
* `P0102.isExistentiallyClosed_toEmb_iff`: the field `K` is existentially closed in `L` if and only
  if for every tuple `a` in `L`, all finite sets `P` of polynomials that vanish at `a`, all
  polynomials `g` that do not vanish at `a`, all finite sets `𝓕` of tuples of polynomials whose
  entries do not vanish at `a`, and all `ε > 0`, there is a tuple `a'` in `K` such that `P` vanishes
  at `a'`, `g` does not vanish at `a'`, and the heights of the tuples `F(a')` and `F(a)` for
  `F ∈ 𝓕` differ by less than `ε`.
-/

@[expose] public section

open FirstOrder GaugedLogic MvPolynomial

universe w w' u

namespace P0102

variable {K : Type w} [Field K] {σ : Type u}

/-- The polynomial that is given by a term with parameters in the field `K`. -/
noncomputable def polyOfTerm : gvf.Term (K ⊕ σ) → MvPolynomial σ K
  | .var (.inl c) => C c
  | .var (.inr i) => X i
  | .func Func.zero _ => 0
  | .func Func.one _ => 1
  | .func Func.add t => polyOfTerm (t 0) + polyOfTerm (t 1)
  | .func Func.mul t => polyOfTerm (t 0) * polyOfTerm (t 1)

theorem polyOfTerm_surjective : Function.Surjective (polyOfTerm : gvf.Term (K ⊕ σ) → _) := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨.var (.inl a), rfl⟩
  | add p q hp hq =>
    obtain ⟨s, rfl⟩ := hp
    obtain ⟨t, rfl⟩ := hq
    exact ⟨.func Func.add ![s, t], rfl⟩
  | mul_X p i hp =>
    obtain ⟨s, rfl⟩ := hp
    exact ⟨.func Func.mul ![s, .var (.inr i)], rfl⟩

/-- The value of a term with parameters in `K` in an extension of `K` is the value of the polynomial
that is given by the term. -/
theorem termValue_eq_eval₂ {L : Type w'} [Field L] (h : ∀ {n : ℕ}, (Fin n → L) → ℝ) (f : K →+* L)
    (a : σ → L) (t : gvf.Term (K ⊕ σ)) :
    @termValue gvf L (fieldStructure L h) _ (Sum.elim f a) t = (polyOfTerm t).eval₂ f a := by
  let _ := fieldStructure L h
  induction t with
  | var z => rcases z with c | i <;> simp [polyOfTerm]
  | @func n F t ih =>
    match n, F with
    | _, .zero => exact (eval₂_zero f a).symm
    | _, .one => exact (eval₂_one f a).symm
    | _, .add =>
      rw [polyOfTerm, eval₂_add, ← ih, ← ih]
      rfl
    | _, .mul =>
      rw [polyOfTerm, eval₂_mul, ← ih, ← ih]
      rfl

section

variable {e : ℝ} {L : Type w'} [Field L] {H : GVFHeight e K} {H' : GVFHeight e L} {f : K →+* L}
  (hf : ∀ {n : ℕ} (x : Fin n → K), H'.toFun (f ∘ x) = H.toFun x)

include hf in
/-- Let `K` be existentially closed in `L`. For every tuple `a` in `L`, all finite sets `P` of
polynomials that vanish at `a`, all polynomials `g` that do not vanish at `a`, all finite sets `𝓕`
of tuples of polynomials, and all `ε > 0`, there is a tuple `a'` in `K` such that `P` vanishes at
`a'`, `g` does not vanish at `a'`, and the heights of the tuples `F(a')` and `F(a)` for `F ∈ 𝓕`
differ by less than `ε`. -/
theorem exists_eval_of_isExistentiallyClosed [Finite σ]
    (h : (H.toEmb H' f hf).IsExistentiallyClosed) (a : σ → L) (P : Finset (MvPolynomial σ K))
    (g : MvPolynomial σ K) (𝓕 : Finset (Σ n : ℕ, Fin (n + 1) → MvPolynomial σ K)) {ε : ℝ}
    (hε : 0 < ε) (hP : ∀ p ∈ P, p.eval₂ f a = 0) (hg : g.eval₂ f a ≠ 0) :
    ∃ a' : σ → K, (∀ p ∈ P, p.eval a' = 0) ∧ g.eval a' ≠ 0 ∧
      ∀ F ∈ 𝓕, |H.toFun (fun i => (F.2 i).eval a') - H'.toFun fun i => (F.2 i).eval₂ f a| < ε := by
  classical
  choose t ht using polyOfTerm_surjective (K := K) (σ := σ)
  -- the values of the formulas `p = 0` and `h F` in `K` and in `L`
  let φ (p : MvPolynomial σ K) : Formula gvf (K ⊕ σ) := .eq (t p) (t 0)
  let ψ (F : Σ n : ℕ, Fin (n + 1) → MvPolynomial σ K) : Formula gvf (K ⊕ σ) :=
    .rel (Pred.height (F.1 + 1)) fun i => t (F.2 i)
  have h1 (p : MvPolynomial σ K) (x : σ → K) :
      termValue (L := gvf) (M := H.toStr) (Sum.elim id x) (t p) = p.eval x := by
    have h1 := termValue_eq_eval₂ H.toFun (RingHom.id K) x (t p)
    rwa [ht] at h1
  have h2 (p : MvPolynomial σ K) :
      termValue (L := gvf) (M := H'.toStr) (Sum.elim (H.toEmb H' f hf ∘ id) a) (t p) =
        p.eval₂ f a := by
    have h1 := termValue_eq_eval₂ H'.toFun f a (t p)
    rwa [ht] at h1
  have hφ1 (p : MvPolynomial σ K) (x : σ → H.toStr) :
      (φ p).value (Sum.elim (γ := H.toStr) id x) = eqValue (M := K) (eval (R := K) x p) 0 :=
    (Formula.value_eq _ _ _).trans (congrArg₂ eqValue (h1 p x) ((h1 0 x).trans (map_zero _)))
  have hφ2 (p : MvPolynomial σ K) :
      (φ p).value (M := H'.toStr) (Sum.elim (H.toEmb H' f hf ∘ id) a) =
        eqValue (M := L) (eval₂ (S₁ := L) f a p) 0 :=
    (Formula.value_eq _ _ _).trans (congrArg₂ eqValue (h2 p) ((h2 0).trans (eval₂_zero f a)))
  have hψ1 (F : Σ n : ℕ, Fin (n + 1) → MvPolynomial σ K) (x : σ → H.toStr) :
      (ψ F).value (Sum.elim (γ := H.toStr) id x) = H.toFun fun i => eval (R := K) x (F.2 i) :=
    (Formula.value_rel _ _ _).trans (congrArg H.toFun (funext fun i => h1 _ _))
  have hψ2 (F : Σ n : ℕ, Fin (n + 1) → MvPolynomial σ K) :
      (ψ F).value (M := H'.toStr) (Sum.elim (H.toEmb H' f hf ∘ id) a) =
        H'.toFun fun i => (F.2 i).eval₂ f a :=
    (Formula.value_rel _ _ _).trans (congrArg H'.toFun (funext fun i => h2 _))
  obtain ⟨a', ha'⟩ := h.exists_of_isAtomic H'.toStr.isGauged
    (insert (φ g) (P.image φ ∪ 𝓕.image ψ)) (fun χ hχ => by
      rcases Finset.mem_insert.1 hχ with rfl | hχ
      · exact Formula.isAtomic_eq _ _
      rcases Finset.mem_union.1 hχ with hχ | hχ
      · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hχ
        exact Formula.isAtomic_eq _ _
      · obtain ⟨F, -, rfl⟩ := Finset.mem_image.1 hχ
        exact Formula.isAtomic_rel _ _) id a (lt_min (half_pos hε) one_half_pos)
  refine ⟨a', fun p hp => ?_, fun h3 => ?_, fun F hF => ?_⟩
  · have h3 := ha' _ (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem φ hp)))
    rw [hφ1, hφ2, hP p hp, eqValue_self, sub_zero] at h3
    refine eq_of_eqValue_lt_one ((le_abs_self _).trans_lt (h3.trans_lt ?_))
    exact (min_le_right _ _).trans_lt (by norm_num)
  · have h4 := ha' _ (Finset.mem_insert_self _ _)
    rw [hφ1, hφ2, h3, eqValue_of_ne hg, eqValue_self, zero_sub, abs_neg, abs_one] at h4
    exact absurd (h4.trans (min_le_right _ _)) (by norm_num)
  · have h3 := ha' _ (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem ψ hF)))
    rw [hψ1, hψ2] at h3
    exact h3.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε))

/-- An additional entry `0` does not change the height. -/
theorem GVFHeight.toFun_cons_zero {n : ℕ} (x : Fin n → K) :
    H.toFun (Fin.cons 0 x : Fin (n + 1) → K) = H.toFun x := by
  rw [← H.height_fin, ← H.height_fin]
  exact (H.height_comp_of_forall_eq_zero_or_mem_range Fin.succ (Fin.cons 0 x) fun i => by
    cases i using Fin.cases with
    | zero => exact .inl rfl
    | succ i => exact .inr ⟨i, rfl⟩).symm

/-- The theorem `P0102.exists_eval_of_isExistentiallyClosed` for a finite family of tuples of
arbitrary lengths. -/
theorem exists_eval_of_isExistentiallyClosed_of_finite [Finite σ] {ι : Type*} [Finite ι]
    (h : (H.toEmb H' f hf).IsExistentiallyClosed) (a : σ → L) (P : Finset (MvPolynomial σ K))
    (g : MvPolynomial σ K) {n : ι → ℕ} (F : ∀ j, Fin (n j) → MvPolynomial σ K) {ε : ℝ}
    (hε : 0 < ε) (hP : ∀ p ∈ P, p.eval₂ f a = 0) (hg : g.eval₂ f a ≠ 0) :
    ∃ a' : σ → K, (∀ p ∈ P, p.eval a' = 0) ∧ g.eval a' ≠ 0 ∧
      ∀ j, |H.toFun (fun i => (F j i).eval a') - H'.toFun fun i => (F j i).eval₂ f a| < ε := by
  classical
  cases nonempty_fintype ι
  obtain ⟨a', h1, h2, h3⟩ := exists_eval_of_isExistentiallyClosed hf h a P g
    (Finset.univ.image fun j => (⟨n j, Fin.cons 0 (F j)⟩ : Σ n, Fin (n + 1) → MvPolynomial σ K))
    hε hP hg
  refine ⟨a', h1, h2, fun j => ?_⟩
  have h4 := h3 _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have h5 : (fun i => eval a' ((Fin.cons 0 (F j) : Fin (n j + 1) → MvPolynomial σ K) i)) =
      Fin.cons 0 fun i => eval a' (F j i) := by
    funext i
    cases i using Fin.cases <;> simp
  have h6 : (fun i => eval₂ f a ((Fin.cons 0 (F j) : Fin (n j + 1) → MvPolynomial σ K) i)) =
      Fin.cons 0 fun i => eval₂ f a (F j i) := by
    funext i
    cases i using Fin.cases <;> simp
  rwa [h5, h6, H.toFun_cons_zero, H'.toFun_cons_zero] at h4

private theorem eval₂_eval₂_C_X {F : Type*} [Field F] (p : Polynomial K) (g : K →+* F)
    (y : Unit → F) : (p.eval₂ C (X ()) : MvPolynomial Unit K).eval₂ g y = p.eval₂ g (y ()) := by
  rw [← coe_eval₂Hom, Polynomial.hom_eval₂, coe_eval₂Hom, eval₂_X]
  congr 1
  ext c
  simp

include hf in
/-- A field that is existentially closed in an algebraically closed field is algebraically closed.
-/
theorem isAlgClosed_of_isExistentiallyClosed [IsAlgClosed L]
    (h : (H.toEmb H' f hf).IsExistentiallyClosed) : IsAlgClosed K := by
  refine IsAlgClosed.of_exists_root _ fun p _ hp => ?_
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_eval₂_eq_zero f p hp.degree_pos.ne'
  obtain ⟨a', h2, -⟩ := exists_eval_of_isExistentiallyClosed hf h (fun _ : Unit => z)
    {p.eval₂ C (X ())} 1 ∅ one_pos (by simpa [eval₂_eval₂_C_X] using hz) (by simp)
  refine ⟨a' (), ?_⟩
  have h3 := h2 _ (Finset.mem_singleton_self _)
  rw [eval, coe_eval₂Hom, eval₂_eval₂_C_X] at h3
  exact h3

/-- The field `K` is existentially closed in `L` if and only if for every tuple `a` in `L`, all
finite sets `P` of polynomials that vanish at `a`, all polynomials `g` that do not vanish at `a`,
all finite sets `𝓕` of tuples of polynomials whose entries do not vanish at `a`, and all `ε > 0`,
there is a tuple `a'` in `K` such that `P` vanishes at `a'`, `g` does not vanish at `a'`, and the
heights of the tuples `F(a')` and `F(a)` for `F ∈ 𝓕` differ by less than `ε`. -/
theorem isExistentiallyClosed_toEmb_iff :
    (H.toEmb H' f hf).IsExistentiallyClosed ↔
      ∀ (m : ℕ) (a : Fin m → L) (P : Finset (MvPolynomial (Fin m) K)) (g : MvPolynomial (Fin m) K)
        (𝓕 : Finset (Σ n : ℕ, Fin (n + 1) → MvPolynomial (Fin m) K)) (ε : ℝ), 0 < ε →
        (∀ p ∈ P, p.eval₂ f a = 0) → g.eval₂ f a ≠ 0 →
        (∀ F ∈ 𝓕, ∀ i, (F.2 i).eval₂ f a ≠ 0) →
          ∃ a' : Fin m → K, (∀ p ∈ P, p.eval a' = 0) ∧ g.eval a' ≠ 0 ∧
            ∀ F ∈ 𝓕,
              |H.toFun (fun i => (F.2 i).eval a') - H'.toFun fun i => (F.2 i).eval₂ f a| < ε := by
  classical
  refine ⟨fun h m a P g 𝓕 ε hε hP hg _ =>
    exists_eval_of_isExistentiallyClosed hf h a P g 𝓕 hε hP hg, fun h => ?_⟩
  let _ := H.toStructure
  let _ := H'.toStructure
  let F : Emb gvf K L := H.toEmb H' f hf
  change F.IsExistentiallyClosed
  refine (Emb.isExistentiallyClosed_iff_forall_isAtomic H'.isGauged).2 fun n m Φ hΦ b a ε hε => ?_
  -- the polynomial of a term, with the parameters `b`
  let q (t : gvf.Term (Fin n ⊕ Fin m)) : MvPolynomial (Fin m) K :=
    polyOfTerm (t.relabel (Sum.map b id))
  have hq1 (t : gvf.Term (Fin n ⊕ Fin m)) (x : Fin m → K) :
      termValue (Sum.elim b x) t = (q t).eval x := by
    have h1 := termValue_eq_eval₂ H.toFun (RingHom.id K) x (t.relabel (Sum.map b id))
    rwa [termValue_relabel, Sum.elim_comp_map] at h1
  have hq2 (t : gvf.Term (Fin n ⊕ Fin m)) :
      termValue (Sum.elim (F ∘ b) a) t = (q t).eval₂ f a := by
    have h1 := termValue_eq_eval₂ H'.toFun f a (t.relabel (Sum.map b id))
    rwa [termValue_relabel, Sum.elim_comp_map] at h1
  -- the conditions for the height of one tuple of polynomials
  have key' {k : ℕ} (t : Fin k → MvPolynomial (Fin m) K) :
      ∃ (P : Finset (MvPolynomial (Fin m) K)) (g : MvPolynomial (Fin m) K)
        (𝓕 : Finset (Σ n : ℕ, Fin (n + 1) → MvPolynomial (Fin m) K)),
        (∀ p ∈ P, p.eval₂ f a = 0) ∧ g.eval₂ f a ≠ 0 ∧
        (∀ F ∈ 𝓕, ∀ i, (F.2 i).eval₂ f a ≠ 0) ∧
        ∀ a' : Fin m → K, (∀ p ∈ P, p.eval a' = 0) → g.eval a' ≠ 0 →
          (∀ F ∈ 𝓕,
            |H.toFun (fun i => (F.2 i).eval a') - H'.toFun fun i => (F.2 i).eval₂ f a| < ε) →
          |H.toFun (fun i => (t i).eval a') - H'.toFun fun i => (t i).eval₂ f a| ≤ ε := by
    let P : Finset (MvPolynomial (Fin m) K) := {i | (t i).eval₂ f a = 0}.toFinset.image t
    have hP (p) (hp : p ∈ P) : p.eval₂ f a = 0 := by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hp
      exact Set.mem_toFinset.1 hi
    have hP' (i) (hi : (t i).eval₂ f a = 0) : t i ∈ P :=
      Finset.mem_image_of_mem t (Set.mem_toFinset.2 hi)
    rcases isEmpty_or_nonempty {i // (t i).eval₂ f a ≠ 0} with h0 | h0
    · have h1 (i) : (t i).eval₂ f a = 0 := not_not.1 fun hi => h0.false ⟨i, hi⟩
      refine ⟨P, 1, ∅, hP, by simp, by simp, fun a' h2 _ _ => ?_⟩
      rw [show (fun i => (t i).eval a') = 0 from funext fun i => h2 _ (hP' i (h1 i)),
        show (fun i => (t i).eval₂ f a) = 0 from funext h1, H.toFun_zero, H'.toFun_zero, sub_self,
        abs_zero]
      exact hε.le
    · obtain ⟨n, hn⟩ : ∃ n, Nat.card {i // (t i).eval₂ f a ≠ 0} = n + 1 :=
        Nat.exists_eq_succ_of_ne_zero Nat.card_pos.ne'
      let σ : Fin (n + 1) ≃ {i // (t i).eval₂ f a ≠ 0} :=
        (finCongr hn.symm).trans (Finite.equivFin _).symm
      have hσ (i) (hi : (t i).eval₂ f a ≠ 0) : i ∈ Set.range fun j => (σ j : Fin k) :=
        ⟨σ.symm ⟨i, hi⟩, by simp⟩
      refine ⟨P, 1, {⟨n, fun j => t (σ j)⟩}, hP, by simp, fun F hF => ?_, fun a' h2 _ h3 => ?_⟩
      · rw [Finset.mem_singleton.1 hF]
        exact fun j => (σ j).2
      · have h4 := h3 _ (Finset.mem_singleton_self _)
        rw [← H.height_fin, ← H'.height_fin] at h4 ⊢
        rw [← H.height_comp_of_forall_eq_zero_or_mem_range (fun j => (σ j : Fin k))
            (fun i => (t i).eval a') fun i => ?_,
          ← H'.height_comp_of_forall_eq_zero_or_mem_range (fun j => (σ j : Fin k))
            (fun i => (t i).eval₂ f a) fun i => ?_]
        · exact h4.le
        · exact or_iff_not_imp_left.2 (hσ i)
        · by_cases hi : (t i).eval₂ f a = 0
          · exact .inl (h2 _ (hP' i hi))
          · exact .inr (hσ i hi)
  -- the conditions for one atomic formula
  have key (φ : Formula gvf (Fin n ⊕ Fin m)) (hφ : φ.IsAtomic) :
      ∃ (P : Finset (MvPolynomial (Fin m) K)) (g : MvPolynomial (Fin m) K)
        (𝓕 : Finset (Σ n : ℕ, Fin (n + 1) → MvPolynomial (Fin m) K)),
        (∀ p ∈ P, p.eval₂ f a = 0) ∧ g.eval₂ f a ≠ 0 ∧
        (∀ F ∈ 𝓕, ∀ i, (F.2 i).eval₂ f a ≠ 0) ∧
        ∀ a' : Fin m → K, (∀ p ∈ P, p.eval a' = 0) → g.eval a' ≠ 0 →
          (∀ F ∈ 𝓕,
            |H.toFun (fun i => (F.2 i).eval a') - H'.toFun fun i => (F.2 i).eval₂ f a| < ε) →
          |φ.value (Sum.elim b a') - φ.value (Sum.elim (F ∘ b) a)| ≤ ε := by
    rcases hφ.exists_eq with ⟨s, t, rfl⟩ | ⟨k, R, t, rfl⟩ | ⟨t, rfl⟩
    · simp only [Formula.value_eq, hq1, hq2]
      by_cases h0 : (q s - q t).eval₂ f a = 0
      · refine ⟨{q s - q t}, 1, ∅, by simpa using h0, by simp, by simp, fun a' h1 _ _ => ?_⟩
        have h2 := h1 _ (Finset.mem_singleton_self _)
        rw [map_sub, sub_eq_zero] at h2
        rw [eval₂_sub, sub_eq_zero] at h0
        rw [h2, h0, eqValue_self, eqValue_self, sub_zero, abs_zero]
        exact hε.le
      · refine ⟨∅, q s - q t, ∅, by simp, h0, by simp, fun a' _ h1 _ => ?_⟩
        rw [map_sub, sub_ne_zero] at h1
        rw [eval₂_sub, sub_eq_zero] at h0
        rw [eqValue_of_ne h1, eqValue_of_ne h0, sub_self, abs_zero]
        exact hε.le
    · obtain ⟨P, g, 𝓕, h1, h2, h3, h4⟩ := key' (fun i => q (t i))
      refine ⟨P, g, 𝓕, h1, h2, h3, fun a' h5 h6 h7 => ?_⟩
      simp only [Formula.value_rel, hq1, hq2]
      cases R with
      | height => exact h4 a' h5 h6 h7
    · obtain ⟨P, g, 𝓕, h1, h2, h3, h4⟩ := key' ![q t, 1]
      refine ⟨P, g, 𝓕, h1, h2, h3, fun a' h5 h6 h7 => ?_⟩
      have h8 := h4 a' h5 h6 h7
      simp only [Formula.value_ht, hq1, hq2]
      have h9 : (fun i => (![q t, 1] i).eval a') = ![(q t).eval a', 1] := by
        funext i
        fin_cases i <;> simp
      have h10 : (fun i => (![q t, 1] i).eval₂ f a) = ![(q t).eval₂ f a, 1] := by
        funext i
        fin_cases i <;> simp
      rw [h9, h10] at h8
      exact h8
  choose! P g 𝓕 hP hg h𝓕 hφ using key
  obtain ⟨a', h1, h2, h3⟩ := h m a (Φ.biUnion P) (∏ φ ∈ Φ, g φ) (Φ.biUnion 𝓕) ε hε
    (fun p hp => by
      obtain ⟨φ, h1, h2⟩ := Finset.mem_biUnion.1 hp
      exact hP φ (hΦ φ h1) p h2)
    (by
      rw [eval₂_prod]
      exact Finset.prod_ne_zero_iff.2 fun φ h1 => hg φ (hΦ φ h1))
    (fun F hF => by
      obtain ⟨φ, h1, h2⟩ := Finset.mem_biUnion.1 hF
      exact h𝓕 φ (hΦ φ h1) F h2)
  rw [map_prod] at h2
  exact ⟨a', fun φ h4 => hφ φ (hΦ φ h4) a' (fun p hp => h1 p (Finset.mem_biUnion.2 ⟨φ, h4, hp⟩))
    (Finset.prod_ne_zero_iff.1 h2 φ h4) fun F hF => h3 F (Finset.mem_biUnion.2 ⟨φ, h4, hF⟩)⟩

end

end P0102
