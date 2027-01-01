module

public import Formalized.P0102.AlgebraicClosure
public import Formalized.P0160.Statement
public import Formalized.P0160.Ultrapower
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Order patterns and the exchange property

Let `x` be a tuple of elements with support `{0}` in a system in the sense of `P0160.System`, and
let `b⁽ᵗ⁾` be a tuple of elements with support `{t}` that depends on the rational number `t` by the
shifts. If the heights of all tuples of polynomials in `(x, b⁽ᵗ⁾)` are the same for `t > 0` and for
`t < 0`, for all systems, then all formulas without quantifiers are stable in the theory of globally
valued fields. This replaces the paragraph on formulas without quantifiers in Section 6 of the
paper on P0160.

## Main definitions and results

* `P0160.exists_infinite_pattern`: a theory with arbitrarily long finite order patterns has a model
  with an infinite one.
* `P0160.Exchange e m n`: the exchange property for tuples of `m` and of `n` elements.
* `P0160.isStableFormula_of_exchange`: the exchange property implies stability.
-/

@[expose] public section

open FirstOrder GaugedLogic P0102 Filter Topology MvPolynomial

universe u v w w'

namespace P0160

/-! ### Infinite patterns -/

/-- If for every `N` there is a model of a theory with an order pattern of length `N` for the
formula `φ`, then there is a model with an infinite order pattern. -/
theorem exists_infinite_pattern {L : Language.{u, v}} [Nonempty (L.Functions 0)] {Δ : Moduli L}
    {T : Theory L} {m n : ℕ} {φ : Formula L (Fin m ⊕ Fin n)} {R α β : ℝ}
    (h : ∀ N : ℕ, ∃ M : Str.{u, v, w} Δ, Models M T ∧ HasOrderPattern φ M R α β N) :
    ∃ M : Str.{u, v, w} Δ, Models M T ∧ ∃ (a : ℕ → Fin m → M) (b : ℕ → Fin n → M),
      (∀ i k, gauge L (a i k) ≤ R) ∧ (∀ i k, gauge L (b i k) ≤ R) ∧
        ∀ i j, (i < j → φ.value (Sum.elim (a i) (b j)) ≤ α) ∧
          (j < i → β ≤ φ.value (Sum.elim (a i) (b j))) := by
  choose M hM a b ha hb hab using h
  let D : Ultrafilter ℕ := hyperfilter ℕ
  have hD (i : ℕ) : ∀ᶠ N in (D : Filter ℕ), i < N :=
    Nat.hyperfilter_le_atTop (eventually_gt_atTop i)
  -- the sequences that represent the elements of the pattern in the ultraproduct
  let a' (i : ℕ) (k : Fin m) : BddSeq M D :=
    ⟨fun N => if h : i < N then a N ⟨i, h⟩ k else Classical.arbitrary _, R,
      (hD i).mono fun N hN => by
        simp only [hN, dite_true]
        exact ha N _ k⟩
  let b' (i : ℕ) (k : Fin n) : BddSeq M D :=
    ⟨fun N => if h : i < N then b N ⟨i, h⟩ k else Classical.arbitrary _, R,
      (hD i).mono fun N hN => by
        simp only [hN, dite_true]
        exact hb N _ k⟩
  have ha' (i : ℕ) (k : Fin m) {N : ℕ} (hN : i < N) : (a' i k).eval N = a N ⟨i, hN⟩ k := by
    change (if h : i < N then a N ⟨i, h⟩ k else _) = _
    simp only [hN, dite_true]
  have hb' (i : ℕ) (k : Fin n) {N : ℕ} (hN : i < N) : (b' i k).eval N = b N ⟨i, hN⟩ k := by
    change (if h : i < N then b N ⟨i, h⟩ k else _) = _
    simp only [hN, dite_true]
  have hlim (i j : ℕ) : Tendsto (fun N => φ.value (Sum.elim (fun k => (a' i k).eval N)
      fun k => (b' j k).eval N)) D (𝓝 (φ.value (M := ultraproduct M D)
        (Sum.elim (fun k => Ultraproduct.mk (a' i k)) fun k => Ultraproduct.mk (b' j k)))) := by
    have := Ultraproduct.tendsto_value (D := D) φ (Sum.elim (a' i) (b' j))
    convert this using 2
    · rename_i N
      congr 1
      funext z
      cases z <;> rfl
    · congr 2
      funext z
      cases z <;> rfl
  refine ⟨ultraproduct M D, models_ultraproduct hM, fun i k => Ultraproduct.mk (a' i k),
    fun i k => Ultraproduct.mk (b' i k), fun i k => ?_, fun i k => ?_, fun i j => ⟨fun hij => ?_,
      fun hij => ?_⟩⟩
  · refine le_of_tendsto (Ultraproduct.tendsto_gauge (a' i k)) ((hD i).mono fun N hN => ?_)
    rw [ha' i k hN]
    exact ha N _ k
  · refine le_of_tendsto (Ultraproduct.tendsto_gauge (b' i k)) ((hD i).mono fun N hN => ?_)
    rw [hb' i k hN]
    exact hb N _ k
  · refine le_of_tendsto (hlim i j) (((hD i).and (hD j)).mono fun N hN => ?_)
    simp only [ha' i _ hN.1, hb' j _ hN.2]
    exact (hab N ⟨i, hN.1⟩ ⟨j, hN.2⟩).1 hij
  · refine ge_of_tendsto (hlim i j) (((hD i).and (hD j)).mono fun N hN => ?_)
    simp only [ha' i _ hN.1, hb' j _ hN.2]
    exact (hab N ⟨i, hN.1⟩ ⟨j, hN.2⟩).2 hij

/-! ### Formulas without quantifiers and polynomials -/

/-- The polynomial with integer coefficients that is given by a term. -/
noncomputable def polyOfTerm {τ : Type u} (t : gvf.Term τ) : MvPolynomial τ ℤ :=
  intPolyOfTerm (t.relabel some)

theorem termValue_eq_aeval_polyOfTerm {τ : Type u} {K : Type w} [Field K] {e : ℝ}
    (H : GVFHeight e K) (v : τ → K) (t : gvf.Term τ) :
    termValue (M := H.toStr) v t = aeval v (polyOfTerm t) := by
  refine Eq.trans ?_ (termValue_eq_aeval H.toFun v (t.relabel some))
  exact (@termValue_relabel gvf K H.toStructure _ _ t some fun o => o.elim (-1) v).symm

section Atoms

variable {e : ℝ} {K : Type w} [Field K] (H : GVFHeight e K) {τ : Type u} (v : τ → K)

theorem value_eq_eq (s t : gvf.Term τ) : (Formula.eq s t).value (M := H.toStr) v =
    eqValue (aeval v (polyOfTerm s)) (aeval v (polyOfTerm t)) :=
  (Formula.value_eq (M := H.toStr) s t v).trans
    (congrArg₂ eqValue (termValue_eq_aeval_polyOfTerm H v s) (termValue_eq_aeval_polyOfTerm H v t))

theorem value_rel_eq {k : ℕ} (R : gvf.Relations k) (t : Fin k → gvf.Term τ) :
    (Formula.rel R t).value (M := H.toStr) v = H.toFun fun l => aeval v (polyOfTerm (t l)) :=
  (Formula.value_rel (M := H.toStr) R t v).trans
    (congrArg H.toFun (funext fun l => termValue_eq_aeval_polyOfTerm H v (t l)))

theorem value_ht_eq (t : gvf.Term τ) : (Formula.ht t).value (M := H.toStr) v =
    H.toFun fun l : Fin 2 => aeval v ((![polyOfTerm t, 1] : Fin 2 → MvPolynomial τ ℤ) l) := by
  refine (Formula.value_ht (M := H.toStr) t v).trans (congrArg H.toFun (funext fun l => ?_))
  fin_cases l
  · exact termValue_eq_aeval_polyOfTerm H v t
  · exact (map_one (aeval v)).symm

end Atoms

theorem eq_zero_iff_toFun_eq {e : ℝ} {E : Type w} [Field E] (G : GVFHeight e E) (x : E) :
    x = 0 ↔ G.toFun (fun _ : Fin 1 => x) = -1 := by
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · rw [hx]
    exact G.toFun_zero 1
  · by_contra h0
    have h1 := G.toFun_single x h0
    rw [show (![x] : Fin 1 → E) = fun _ => x from funext fun i => by fin_cases i; rfl, hx] at h1
    norm_num at h1

theorem aeval_eq_zero_iff_of_toFun_aeval_eq {e e' : ℝ} {K : Type w} {K' : Type w'} [Field K]
    [Field K'] {H : GVFHeight e K} {H' : GVFHeight e' K'} {τ : Type u} {v : τ → K} {v' : τ → K'}
    (h : ∀ (k : ℕ) (f : Fin k → MvPolynomial τ ℤ),
      H.toFun (fun l => aeval v (f l)) = H'.toFun fun l => aeval v' (f l))
    (p : MvPolynomial τ ℤ) : aeval v p = 0 ↔ aeval v' p = 0 := by
  rw [eq_zero_iff_toFun_eq H, eq_zero_iff_toFun_eq H']
  exact (h 1 fun _ => p).congr_left

/-- The value of a formula without quantifiers is determined by the heights of the tuples of values
of polynomials with integer coefficients. -/
theorem value_eq_of_toFun_aeval_eq {e e' : ℝ} {K : Type w} {K' : Type w'} [Field K] [Field K']
    {H : GVFHeight e K} {H' : GVFHeight e' K'} {τ : Type u} {v : τ → K} {v' : τ → K'}
    (h : ∀ (k : ℕ) (f : Fin k → MvPolynomial τ ℤ),
      H.toFun (fun l => aeval v (f l)) = H'.toFun fun l => aeval v' (f l))
    {φ : Formula gvf τ} (hφ : φ.IsQF) :
    φ.value (M := H.toStr) v = φ.value (M := H'.toStr) v' := by
  refine (Formula.IsQF.value_eq (M := H.toStr) hφ v).trans
    (.trans (congrArg _ (funext fun i => ?_)) (Formula.IsQF.value_eq (M := H'.toStr) hφ v').symm)
  obtain ⟨s, t, hst⟩ | ⟨k, r, t, ht⟩ | ⟨t, ht⟩ :=
    Formula.IsAtomic.exists_eq (BoundedFormula.IsQF.isAtomic_atom hφ i)
  · rw [hst]
    refine (value_eq_eq H v s t).trans (.trans ?_ (value_eq_eq H' v' s t).symm)
    have h1 := aeval_eq_zero_iff_of_toFun_aeval_eq h (polyOfTerm s - polyOfTerm t)
    rw [map_sub, map_sub, sub_eq_zero, sub_eq_zero] at h1
    by_cases h2 : aeval v' (polyOfTerm s) = aeval v' (polyOfTerm t)
    · rw [h2, h1.2 h2, eqValue_self, eqValue_self]
    · rw [eqValue_of_ne h2, eqValue_of_ne (mt h1.1 h2)]
  · rw [ht]
    exact (value_rel_eq H v r t).trans ((h k fun l => polyOfTerm (t l)).trans
      (value_rel_eq H' v' r t).symm)
  · rw [ht]
    exact (value_ht_eq H v t).trans ((h 2 ![polyOfTerm t, 1]).trans (value_ht_eq H' v' t).symm)

/-! ### The exchange property -/

/-- The exchange property for tuples of `m` and of `n` elements: in a countable system with
algebraically closed fields `S F` let `x` and `b` be tuples of elements with support in `{0}`. If
one shift moves `0` to the right and another one moves `0` to the left, then `x` has the same
heights of tuples of polynomials together with the two images of `b`. -/
def Exchange (e : ℝ) (m n : ℕ) : Prop :=
  ∀ S : System.{w} e, Countable S.L → S.IsClosed → ∀ (x : Fin m → S.L) (b : Fin n → S.L),
    (∀ i, x i ∈ S.supp {0}) → (∀ j, b j ∈ S.supp {0}) → ∀ σ τ : ℚ ↪o ℚ, 0 < σ 0 → τ 0 < 0 →
      ∀ (k : ℕ) (f : Fin k → MvPolynomial (Fin m ⊕ Fin n) ℤ),
        S.H.toFun (fun l => aeval (Sum.elim x (S.shift σ ∘ b)) (f l)) =
          S.H.toFun fun l => aeval (Sum.elim x (S.shift τ ∘ b)) (f l)

/-- An infinite order pattern for a formula without quantifiers in an algebraically closed globally
valued field contradicts the exchange property. -/
theorem Exchange.not_infinite_pattern {e : ℝ} {m n : ℕ} (h : Exchange.{w} e m n) {K : Type w}
    [Field K] [IsAlgClosed K] (H : GVFHeight e K) {φ : Formula gvf (Fin m ⊕ Fin n)} (hφ : φ.IsQF)
    {R α β : ℝ} (hαβ : α < β) (a : ℕ → Fin m → K) (b : ℕ → Fin n → K)
    (ha : ∀ i k, H.ht (a i k) ≤ R) (hb : ∀ i k, H.ht (b i k) ≤ R)
    (h1 : ∀ i j, i < j → φ.value (M := H.toStr) (Sum.elim (a i) (b j)) ≤ α)
    (h2 : ∀ i j, j < i → β ≤ φ.value (M := H.toStr) (Sum.elim (a i) (b j))) : False := by
  let D : Ultrafilter ℕ := hyperfilter ℕ
  have hD (i : ℕ) : ∀ᶠ N in (D : Filter ℕ), i < N :=
    Nat.hyperfilter_le_atTop (eventually_gt_atTop i)
  let S := iteratedUltrapower H D
  let c : Fin m ⊕ Fin n → ℕ → K := Sum.elim (fun k i => a i k) fun k i => b i k
  have hc : ∀ s i, H.ht (c s i) ≤ R := by
    rintro (k | k) i
    exacts [ha i k, hb i k]
  let v (t : ℚ) : Fin m ⊕ Fin n → S.L := fun s => coord (c s) (hc s) (Sum.elim (fun _ => 0)
    (fun _ => t) s)
  have hv (t : ℚ) : Tendsto (fun x : ℚ → ℕ => φ.value (M := H.toStr) (Sum.elim (a (x 0)) (b (x t))))
      (D.iter ℚ : Filter (ℚ → ℕ)) (𝓝 (φ.value (M := S.H.toStr) (v t))) := by
    refine (tendsto_value_coord c hc (Sum.elim (fun _ => 0) fun _ => t) hφ).congr fun x => ?_
    congr 1
    funext s
    cases s <;> rfl
  have h3 : φ.value (M := S.H.toStr) (v 1) ≤ α := by
    refine le_of_tendsto (hv 1) ?_
    have : ∀ᶠ x in (D.iter ℚ : Filter (ℚ → ℕ)), x 0 < x 1 :=
      (Ultrafilter.eventually_iter_pair_iff (by norm_num)).2 (.of_forall hD)
    exact this.mono fun x hx => h1 _ _ hx
  have h4 : β ≤ φ.value (M := S.H.toStr) (v (-1)) := by
    refine ge_of_tendsto (hv (-1)) ?_
    have : ∀ᶠ x in (D.iter ℚ : Filter (ℚ → ℕ)), x (-1) < x 0 :=
      (Ultrafilter.eventually_iter_pair_iff (by norm_num)).2 (.of_forall hD)
    exact this.mono fun x hx => h2 _ _ hx
  -- a countable subsystem that contains the elements of the sequence
  obtain ⟨T, hT, hTc, hAT, hcl, -⟩ := System.exists_countable (S := S)
    isClosed_iteratedUltrapower (Op := Empty) (ι := fun _ => Empty) (fun o => o.elim)
      (Set.countable_range (v 0))
  let S' := S.restrict T hT
  have hv0 (s) : v 0 s ∈ S.supp {0} := by
    cases s <;> exact coord_mem_supp _ _ 0
  let u : Fin m ⊕ Fin n → S'.L := fun s => ⟨v 0 s, hAT ⟨s, rfl⟩⟩
  let w (t : ℚ) : Fin m ⊕ Fin n → S'.L :=
    Sum.elim (fun k => u (.inl k)) (S'.shift (OrderIso.addRight t).toOrderEmbedding ∘
      fun k => u (.inr k))
  have hw (t : ℚ) : φ.value (M := S'.H.toStr) (w t) = φ.value (M := S.H.toStr) (v t) := by
    let g : Emb gvf S'.H.toStr S.H.toStr := S'.H.toEmb S.H T.subtype fun _ => rfl
    refine (hφ.value_comp g (w t)).symm.trans (congrArg _ (funext fun s => ?_))
    rcases s with k | k
    · rfl
    · refine (shift_coord (c (.inr k)) (hc (.inr k)) (OrderIso.addRight t).toOrderEmbedding
        0).trans ?_
      exact congrArg (coord (c (.inr k)) (hc (.inr k))) (zero_add t)
  have h5 := value_eq_of_toFun_aeval_eq (H := S'.H) (H' := S'.H) (v := w 1) (v' := w (-1))
    (h S' hTc hcl (fun k => u (.inl k)) (fun k => u (.inr k)) (fun k => hv0 _) (fun k => hv0 _)
      _ _ (by simp) (by simp)) hφ
  rw [hw, hw] at h5
  linarith

/-- **The exchange property implies stability.** If it holds for tuples of `m` and of `n` elements,
then every formula `φ(x, y)` without quantifiers, for a tuple `x` of `m` and a tuple `y` of `n`
variables, is stable in the theory of globally valued fields with Archimedean error at most `e`. -/
theorem isStableFormula_of_exchange {e : ℝ} {m n : ℕ} (h : Exchange.{w} e m n)
    {φ : Formula gvf (Fin m ⊕ Fin n)} (hφ : φ.IsQF) :
    IsStableFormula.{0, 0, w} (moduli e) (GVFAx e) φ := by
  intro R α β hαβ
  by_contra! hN
  obtain ⟨M, hM, a, b, ha, hb, hab⟩ := exists_infinite_pattern hN
  have hM' : IsGVF e M := (modelClass_GVFAx_iff M).1 hM
  let _ : Field M := hM'.field
  let H : GVFHeight e M := hM'.gvfHeight
  obtain ⟨H', hH'⟩ := H.exists_algebraicClosure
  let g : Emb gvf H.toStr H'.toStr := H.toEmb H' (algebraMap M (AlgebraicClosure M)) hH'
  have hval (v : Fin m ⊕ Fin n → M) : φ.value (M := H'.toStr) (g ∘ v) = φ.value v := by
    refine (hφ.value_comp g v).trans ?_
    have h1 : H.toStructure = M.str := IsGVF.toStructure_gvfHeight hM' M.isGauged
    change @Formula.value gvf M H.toStructure _ φ v = _
    rw [h1]
  have hgauge (x : M) : H'.ht (g x) = gauge gvf x :=
    (g.gauge_apply x).trans (hM'.gvfHeight_ht M.isGauged x)
  have hval' (i j : ℕ) : φ.value (M := H'.toStr) (Sum.elim (g ∘ a i) (g ∘ b j)) =
      φ.value (Sum.elim (a i) (b j)) :=
    (congrArg _ (Sum.comp_elim g (a i) (b j)).symm).trans (hval _)
  refine h.not_infinite_pattern H' hφ hαβ (fun i => g ∘ a i) (fun i => g ∘ b i)
    (fun i k => (hgauge _).trans_le (ha i k)) (fun i k => (hgauge _).trans_le (hb i k))
    (fun i j hij => ?_) fun i j hij => ?_
  · exact (hval' i j).trans_le ((hab i j).1 hij)
  · exact ((hab i j).2 hij).trans_eq (hval' i j).symm

end P0160
