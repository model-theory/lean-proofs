module

public import Formalized.Common.GaugedLogic.Compactness

/-!
# Unbounded continuous logic: existentially closed embeddings

See `Formalized.Common.GaugedLogic.Basic` for the logic and for the source [BDHS].

## Main definition

* `GaugedLogic.Emb.IsExistentiallyClosed f`: the structure `M` is existentially closed in `N` with
  respect to the embedding `f : M → N` [BDHS, Definition 12.1]: every condition `φ(b, y) = 0` with a
  quantifier-free formula `φ` and parameters `b` in `M` that has a solution `y` of gauge at most `r`
  in `N` has for every `ε > 0` a solution up to `ε` of gauge at most `r + ε` in `M`.

## Main results

* `GaugedLogic.Emb.isExistentiallyClosed_iff_exists_ultrapower`: `M` is existentially closed in `N`
  if and only if there is an embedding of `N` into an ultrapower of `M` over `M`
  [BDHS, Lemma 12.2].
* `GaugedLogic.Emb.isExistentiallyClosed_iff_forall_isAtomic`: `M` is existentially closed in `N` if
  and only if for every tuple in `N` and all finite sets of atomic formulas with parameters in `M`
  there are tuples in `M` at which these formulas have approximately the same values.
* `GaugedLogic.Emb.IsElementary.isExistentiallyClosed`, `GaugedLogic.Emb.IsExistentiallyClosed.comp`
  and `GaugedLogic.Emb.IsExistentiallyClosed.of_comp`: elementary embeddings are existentially
  closed, a composition of existentially closed embeddings is existentially closed, and if `g ∘ f`
  is existentially closed, then `f` is.
* `GaugedLogic.Ultraproduct.isExistentiallyClosed_map`: an ultraproduct of existentially closed
  embeddings is existentially closed.
-/

@[expose] public section

open FirstOrder Filter Topology
open scoped CompactlySupported

universe u v w w' w'' w₁ w₂

namespace GaugedLogic

variable {L : Language.{u, v}} {Δ : Moduli L} {M : Type w} {N : Type w'} {P : Type w''}
  [Structure L M] [Structure L N] [Structure L P]

/-- The structure `M` is existentially closed in `N` with respect to the embedding `f : M → N`
[BDHS, Definition 12.1]: if `φ(x, y)` is a quantifier-free formula, `b` is a tuple in `M`, and `r`
and `ε` are positive real numbers such that there is a tuple `a` in `N` of gauge at most `r` with
`φ(f b, a) = 0`, then there is a tuple `a'` in `M` of gauge at most `r + ε` with
`|φ(b, a')| ≤ ε`. -/
def Emb.IsExistentiallyClosed (f : Emb L M N) : Prop :=
  ∀ (n m : ℕ) (φ : Formula L (Fin n ⊕ Fin m)), φ.IsQF →
    ∀ (b : Fin n → M) (r ε : ℝ), 0 < r → 0 < ε →
      (∃ a : Fin m → N, tupleGauge L a ≤ r ∧ φ.value (Sum.elim (f ∘ b) a) = 0) →
        ∃ a' : Fin m → M, tupleGauge L a' ≤ r + ε ∧ |φ.value (Sum.elim b a')| ≤ ε

namespace Emb

/-- The defining property of existentially closed embeddings for formulas with arbitrarily many
parameters. -/
theorem IsExistentiallyClosed.exists_of_value_eq_zero {f : Emb L M N}
    (hf : f.IsExistentiallyClosed) (hN : IsGauged Δ N) {α : Type w₁} {β : Type w₂} [Finite β]
    {φ : Formula L (α ⊕ β)} (hφ : φ.IsQF) (b : α → M) (a : β → N) {r : ℝ}
    (ha : tupleGauge L a ≤ r) (h : φ.value (Sum.elim (f ∘ b) a) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ a' : β → M, tupleGauge L a' ≤ r + ε ∧ |φ.value (Sum.elim b a')| ≤ ε := by
  obtain ⟨n, g, ψ, rfl⟩ := φ.exists_fin_relabel_sumMap_eq
  have h0 : 0 ≤ r := (hN.tupleGauge_nonneg a).trans ha
  simp only [Formula.value_relabel, Sum.elim_comp_map] at h ⊢
  obtain ⟨a', h1, h2⟩ := hf _ _ ψ (Formula.isQF_relabel_iff.1 hφ) (b ∘ g) (r + ε / 2) (ε / 2)
    (by linarith) (half_pos hε) ⟨a ∘ (Finite.equivFin β).symm, by
      rw [tupleGauge_comp_equiv]
      linarith, h⟩
  refine ⟨a' ∘ Finite.equivFin β, ?_, ?_⟩
  · rw [tupleGauge_comp_equiv]
    linarith
  · rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
    linarith

/-- Elementary embeddings are existentially closed. -/
theorem IsElementary.isExistentiallyClosed {f : Emb L M N} (hf : f.IsElementary)
    (hN : IsGauged Δ N) : f.IsExistentiallyClosed := fun n m φ _ b r ε _ hε ⟨a, ha, h⟩ => by
  have h1 := Formula.one_le_value_near (hε := hε) hN a ha h
  rw [hf.value_comp] at h1
  obtain ⟨a', h2, h3⟩ := Formula.exists_of_value_near_pos (zero_lt_one.trans_le h1)
  exact ⟨a', h2.le, h3.le⟩

theorem isExistentiallyClosed_refl : (refl L M).IsExistentiallyClosed :=
  fun _ _ φ _ b r ε _ hε ⟨a, ha, h⟩ =>
    ⟨a, ha.trans (by linarith), by
      rw [coe_refl, Function.id_comp] at h
      rw [h, abs_zero]
      exact hε.le⟩

/-- A composition of existentially closed embeddings is existentially closed. -/
theorem IsExistentiallyClosed.comp {g : Emb L N P} {f : Emb L M N}
    (hg : g.IsExistentiallyClosed) (hf : f.IsExistentiallyClosed) :
    (g.comp f).IsExistentiallyClosed := fun n m φ hφ b r ε hr hε h => by
  obtain ⟨a, ha, h1⟩ := hg n m φ hφ (f ∘ b) r (ε / 2) hr (half_pos hε) h
  obtain ⟨a', ha', h2⟩ := hf n m (max (φ.abs - Formula.const (ε / 2)) 0)
    ((hφ.abs.sub (Formula.isQF_const _)).max (Formula.isQF_const 0)) b (r + ε / 2) (ε / 2)
    (by linarith) (half_pos hε) ⟨a, ha, by simpa using h1⟩
  refine ⟨a', by linarith, ?_⟩
  simp only [Formula.value_max, Formula.value_sub, Formula.value_abs, Formula.value_const,
    Formula.value_zero] at h2
  have h3 := (le_max_left _ _).trans ((le_abs_self _).trans h2)
  linarith

/-- If `g ∘ f` is existentially closed, then `f` is existentially closed. -/
theorem IsExistentiallyClosed.of_comp {g : Emb L N P} {f : Emb L M N}
    (h : (g.comp f).IsExistentiallyClosed) : f.IsExistentiallyClosed :=
  fun n m φ hφ b r ε hr hε ⟨a, ha, h1⟩ =>
    h n m φ hφ b r ε hr hε ⟨g ∘ a, by rwa [tupleGauge_comp], by
      rw [← h1, ← hφ.value_comp g, Sum.comp_elim]
      rfl⟩

/-- If there is an embedding of `N` over `M` into an elementary extension of `M`, for example into
an ultrapower of `M`, then `M` is existentially closed in `N`. -/
theorem isExistentiallyClosed_of_isElementary (hP : IsGauged Δ P) {f : Emb L M N} (g : Emb L N P)
    (h : (g.comp f).IsElementary) : f.IsExistentiallyClosed :=
  .of_comp (h.isExistentiallyClosed hP)

/-- If `M` is existentially closed in `N`, then for every tuple `a` in `N`, for finitely many atomic
formulas with parameters in `M` and for every `ε > 0` there is a tuple `a'` in `M` at which the
values of these formulas differ by at most `ε` from their values at `a`. -/
theorem IsExistentiallyClosed.exists_of_isAtomic {f : Emb L M N} (hf : f.IsExistentiallyClosed)
    (hN : IsGauged Δ N) {α : Type w₁} {β : Type w₂} [Finite β] (Φ : Finset (Formula L (α ⊕ β)))
    (hΦ : ∀ φ ∈ Φ, φ.IsAtomic) (b : α → M) (a : β → N) {ε : ℝ} (hε : 0 < ε) :
    ∃ a' : β → M, ∀ φ ∈ Φ,
      |φ.value (Sum.elim b a') - φ.value (Sum.elim (f ∘ b) a)| ≤ ε := by
  let ψ : Formula L (α ⊕ β) := Formula.sum fun φ : Φ =>
    (φ.1 - Formula.const (φ.1.value (Sum.elim (f ∘ b) a))).abs
  have hψ : ψ.IsQF := .sum fun φ => ((hΦ φ.1 φ.2).isQF.sub (Formula.isQF_const _)).abs
  obtain ⟨a', -, h⟩ := hf.exists_of_value_eq_zero hN hψ b a le_rfl (by simp [ψ]) hε
  refine ⟨a', fun φ hφ => le_trans ?_ ((le_abs_self _).trans h)⟩
  simp only [ψ, Formula.value_sum, Formula.value_abs, Formula.value_sub, Formula.value_const]
  exact Finset.single_le_sum (f := fun φ : Φ =>
    |φ.1.value (Sum.elim b a') - φ.1.value (Sum.elim (f ∘ b) a)|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ ⟨φ, hφ⟩)

/-- The structure `M` is existentially closed in `N` if and only if for every tuple `a` in `N`, for
finitely many atomic formulas with parameters in `M` and for every `ε > 0` there is a tuple `a'` in
`M` at which the values of these formulas differ by at most `ε` from their values at `a`. -/
theorem isExistentiallyClosed_iff_forall_isAtomic (hN : IsGauged Δ N)
    {f : Emb L M N} : f.IsExistentiallyClosed ↔
      ∀ (n m : ℕ) (Φ : Finset (Formula L (Fin n ⊕ Fin m))), (∀ φ ∈ Φ, φ.IsAtomic) →
        ∀ (b : Fin n → M) (a : Fin m → N) (ε : ℝ), 0 < ε → ∃ a' : Fin m → M, ∀ φ ∈ Φ,
          |φ.value (Sum.elim b a') - φ.value (Sum.elim (f ∘ b) a)| ≤ ε := by
  classical
  refine ⟨fun hf n m Φ hΦ b a ε hε => hf.exists_of_isAtomic hN Φ hΦ b a hε,
    fun h n m φ hφ b r ε hr hε ⟨a, ha, h0⟩ => ?_⟩
  -- `φ` is a continuous function of the atomic formulas in it
  cases nonempty_fintype φ.AtomIndex
  obtain ⟨δ, hδ, h1⟩ := Metric.continuousAt_iff.1 (φ.atomFun.continuous.continuousAt
    (x := fun i => Formula.value (φ.atom i) (Sum.elim (f ∘ b) a))) ε hε
  obtain ⟨a', h2⟩ := h n m (Finset.univ.image φ.atom ∪
      Finset.univ.image fun j => .ht (.var (.inr j))) (fun ψ hψ => by
    rcases Finset.mem_union.1 hψ with hψ | hψ
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hψ
      exact hφ.isAtomic_atom i
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hψ
      exact Formula.isAtomic_ht _) b a (min (δ / 2) ε) (lt_min (half_pos hδ) hε)
  refine ⟨a', tupleGauge_le (by linarith) fun j => ?_, ?_⟩
  · have h3 := h2 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    rw [Formula.value_ht, Formula.value_ht, termValue_var, termValue_var, Sum.elim_inr,
      Sum.elim_inr] at h3
    linarith [(abs_le.1 (h3.trans (min_le_right _ _))).2, gauge_le_tupleGauge (L := L) a j]
  · have h3 := @h1 (fun i => Formula.value (φ.atom i) (Sum.elim b a'))
      ((dist_pi_lt_iff hδ).2 fun i => ?_)
    · rw [← hφ.value_eq, ← hφ.value_eq, h0, dist_zero_right] at h3
      exact h3.le
    · have h4 := h2 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      rw [Real.dist_eq]
      linarith [h4.trans (min_le_left _ _)]

end Emb

/-! ### Existential closedness and ultrapowers -/

section Ultrapower

variable {M : Str.{u, v, w} Δ} {N : Str.{u, v, w'} Δ} [Nonempty M]

/-- If `M` is existentially closed in `N`, then there is an embedding of `N` into an ultrapower of
`M` over `M`; this is one direction of [BDHS, Lemma 12.2]. -/
theorem Emb.IsExistentiallyClosed.exists_ultrapower {f : Emb L M N}
    (hf : f.IsExistentiallyClosed) :
    ∃ (I : Type (max u v w w')) (D : Ultrafilter I) (g : Emb L N (ultrapower M D)),
      ∀ a, g (f a) = diag M D a := by
  classical
  obtain ⟨I, D, k, g, hg, -⟩ := exists_emb_ultraproduct (J := Unit) (fun _ => M) (fun _ => id)
    f {φ | φ.IsQF} (fun φ hφ => hφ.isQF) fun Φ ε hΦ hε => by
      obtain ⟨B, ψ, hψ, h0, h1⟩ := exists_finset_formula.{u, v, w} f Φ
      obtain ⟨y, -, hy⟩ := hf.exists_of_value_eq_zero N.isGauged (hψ hΦ) id _ le_rfl h0 hε
      let w : N → M := fun x => if hx : x ∈ B then y ⟨x, hx⟩ else Classical.arbitrary _
      have hw : (fun b : B => w b) = y := funext fun b => dite_eq_left b.2
      exact ⟨(), w, fun φ hφ => (h1 _ id w φ hφ).trans (by rwa [hw])⟩
  refine ⟨I, D, g, fun a => ?_⟩
  obtain ⟨b, hb, h⟩ := hg a
  rw [h, diag_apply]
  exact Ultraproduct.mk_eq_mk.2 (.of_forall hb)

/-- The structure `M` is existentially closed in `N` if and only if there is an embedding of `N`
into an ultrapower of `M` over `M` [BDHS, Lemma 12.2]. -/
theorem Emb.isExistentiallyClosed_iff_exists_ultrapower {f : Emb L M N} :
    f.IsExistentiallyClosed ↔
      ∃ (I : Type (max u v w w')) (D : Ultrafilter I) (g : Emb L N (ultrapower M D)),
        ∀ a, g (f a) = diag M D a := by
  refine ⟨fun h => h.exists_ultrapower, fun ⟨I, D, g, hg⟩ => ?_⟩
  refine Emb.isExistentiallyClosed_of_isElementary (ultrapower M D).isGauged g ?_
  rw [show g.comp f = diag M D from Emb.ext hg]
  exact isElementary_diag M D

end Ultrapower

/-! ### Existential closedness and ultraproducts -/

/-- An ultraproduct of existentially closed embeddings is existentially closed. -/
theorem Ultraproduct.isExistentiallyClosed_map {I : Type w''} {M : I → Str.{u, v, w} Δ}
    {N : I → Str.{u, v, w'} Δ} [∀ i, Nonempty (M i)] (D : Ultrafilter I)
    (f : ∀ i, Emb L (M i) (N i)) (hf : ∀ i, (f i).IsExistentiallyClosed) :
    (Ultraproduct.map D f).IsExistentiallyClosed := by
  intro n m φ hφ b r ε hr hε ⟨a, ha, h⟩
  have : ∀ i, Nonempty (N i) := fun i => (inferInstance : Nonempty (M i)).map (f i)
  choose b' hb' using fun j => mk_surjective (b j)
  obtain rfl : (fun j => mk (b' j)) = b := funext hb'
  choose a' ha' using fun j => mk_surjective (a j)
  obtain rfl : (fun j => mk (a' j)) = a := funext ha'
  -- the conditions hold approximately in the factors
  have h1 := (tendsto_value φ (Sum.elim (fun j => (b' j).map f) a')).abs
  have h2 : (fun z => mk (Sum.elim (fun j => (b' j).map f) a' z)) =
      Sum.elim (map D f ∘ fun j => mk (b' j)) fun j => mk (a' j) := by
    funext z
    rcases z with z | z <;> rfl
  rw [h2] at h1
  rw [h, abs_zero] at h1
  have h3 : ∀ᶠ i in D, ∃ c : Fin m → M i, tupleGauge L c ≤ r + ε ∧
      |φ.value (Sum.elim (fun j => (b' j).eval i) c)| ≤ ε := by
    have h4 := ha.trans_lt (lt_add_of_pos_right r (half_pos hε))
    filter_upwards [h1.eventually_lt_const (half_pos hε),
      (tendsto_tupleGauge a').eventually_lt_const h4] with i hi hi'
    obtain ⟨c, hc, hc'⟩ := (hf i).exists_of_value_eq_zero (N i).isGauged
      (φ := max (φ.abs - Formula.const (ε / 2)) 0)
      ((hφ.abs.sub (Formula.isQF_const _)).max (Formula.isQF_const 0)) (fun j => (b' j).eval i)
      (fun j => (a' j).eval i) hi'.le (by
        simp only [Formula.value_max, Formula.value_sub, Formula.value_abs, Formula.value_const,
          Formula.value_zero, max_eq_right_iff, sub_nonpos]
        refine le_trans (le_of_eq ?_) hi.le
        congr 2
        funext z
        rcases z with z | z <;> rfl) (half_pos hε)
    refine ⟨c, by linarith, ?_⟩
    simp only [Formula.value_max, Formula.value_sub, Formula.value_abs, Formula.value_const,
      Formula.value_zero] at hc'
    have h3 := (le_max_left _ _).trans ((le_abs_self _).trans hc')
    linarith
  -- the solutions in the factors represent a solution in the ultraproduct
  have h4 (i : I) : ∃ c : Fin m → M i, (∃ c : Fin m → M i, tupleGauge L c ≤ r + ε ∧
      |φ.value (Sum.elim (fun j => (b' j).eval i) c)| ≤ ε) → tupleGauge L c ≤ r + ε ∧
        |φ.value (Sum.elim (fun j => (b' j).eval i) c)| ≤ ε := by
    by_cases h : ∃ c : Fin m → M i, tupleGauge L c ≤ r + ε ∧
      |φ.value (Sum.elim (fun j => (b' j).eval i) c)| ≤ ε
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨fun _ => Classical.arbitrary _, fun h' => (h h').elim⟩
  choose c hc using h4
  let c' : Fin m → BddSeq M D := fun j => ⟨fun i => c i j, r + ε, h3.mono fun i hi =>
    (gauge_le_tupleGauge (c i) j).trans (hc i hi).1⟩
  refine ⟨fun j => mk (c' j), le_of_tendsto (tendsto_tupleGauge c') (h3.mono fun i hi =>
    (hc i hi).1), ?_⟩
  have h5 := (tendsto_value φ (Sum.elim b' c')).abs
  have h6 : (fun z => mk (Sum.elim b' c' z)) =
      Sum.elim (fun j => mk (b' j)) fun j => mk (c' j) := by
    funext z
    rcases z with z | z <;> rfl
  rw [h6] at h5
  refine le_of_tendsto h5 (h3.mono fun i hi => le_trans (le_of_eq ?_) (hc i hi).2)
  congr 2
  funext z
  rcases z with z | z <;> rfl

end GaugedLogic
