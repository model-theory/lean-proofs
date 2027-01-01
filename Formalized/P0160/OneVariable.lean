module

public import Formalized.P0102.Places.Main
public import Formalized.P0160.Exchange
public import Formalized.P0160.ExchangeIntegral

/-!
# Formulas without quantifiers with one variable on one side are stable

We prove that in the theory of globally valued fields with Archimedean error at most `e` every
formula `φ(x; y)` without quantifiers is stable if `x` is a single variable and `y` is a tuple of
variables. By `P0160.isStableFormula_of_exchange` this is a statement about heights
`h(f₁(x, b), …, f_k(x, b))` in a system, where `x` is one element with support in `{0}` and `b` is a
tuple that is shifted to the right or to the left of `0`. The polynomials `f_l(X, b)` in one
variable are products of linear factors `X - β`, so that the height is the integral of a homogeneous
function of the numbers `log |x - β|` and of the logarithms of the absolute values of the leading
coefficients. So the statement follows from `P0160.System.integral_exchange`.

This is the case of one variable of Corollary 1.2 of the paper on P0160. It needs neither the theory
of abelian varieties nor alterations.

## Main results

* `P0160.exchange_one`: the exchange property for one element and a tuple.
* `P0160.isStableFormula_one`: the theorem; `P0160.isStableFormula_one_right` is the same theorem
  for a tuple `x` and a single variable `y`.
-/

@[expose] public section

open FirstOrder GaugedLogic P0102 MeasureTheory Set ConeLaw Function MvPolynomial

universe u v w

namespace P0160

section Field

variable {e : ℝ} {L : Type w} [Field L] {H : GVFHeight e L} (R : H.Repr)

theorem lg_multiset_prod (w : R.Ω) {s : Multiset L} (hs : ∀ c ∈ s, c ≠ 0) :
    lg R w s.prod = (s.map (lg R w)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [lg_one]
  | cons c s ih =>
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons, ← ih fun c hc =>
      hs c (Multiset.mem_cons_of_mem hc)]
    exact lg_mul R w (hs c (Multiset.mem_cons_self c s))
      (Multiset.prod_ne_zero fun h => hs 0 (Multiset.mem_cons_of_mem h) rfl)

section Roots

variable {E : Type w} [Field E] [IsAlgClosed E] (φ : E →+* L) (x : L) {p : Polynomial E}

theorem eval₂_eq_prod_roots :
    p.eval₂ φ x = φ p.leadingCoeff * (p.roots.map fun r => x - φ r).prod := by
  conv_lhs => rw [(IsAlgClosed.splits p).eq_prod_roots]
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_multiset_prod, Multiset.map_map]
  simp

variable {φ x}

omit [IsAlgClosed E] in
theorem eval₂_ne_zero_of_roots (hp : p ≠ 0) (hx : ∀ r, x ≠ φ r) :
    φ p.leadingCoeff ≠ 0 ∧ (p.roots.map fun r => x - φ r).prod ≠ 0 := by
  refine ⟨(map_ne_zero φ).2 (Polynomial.leadingCoeff_ne_zero.2 hp),
    Multiset.prod_ne_zero fun h => ?_⟩
  obtain ⟨r, -, hr⟩ := Multiset.mem_map.1 h
  exact sub_ne_zero.2 (hx r) hr

/-- The logarithm of the absolute value of a value of a polynomial is determined by the differences
to the roots. -/
theorem lg_eval₂ [DecidableEq E] (hp : p ≠ 0) {T : Finset E} (hT : p.roots.toFinset ⊆ T)
    (hx : ∀ r, x ≠ φ r) (w : R.Ω) : lg R w (p.eval₂ φ x) =
      lg R w (φ p.leadingCoeff) + ∑ r ∈ T, (p.roots.count r : ℝ) * lg R w (x - φ r) := by
  have h2 := eval₂_ne_zero_of_roots hp hx
  have h3 : ∀ c ∈ p.roots.map fun r => x - φ r, c ≠ 0 := by
    intro c hc
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hc
    exact sub_ne_zero.2 (hx r)
  rw [eval₂_eq_prod_roots, lg_mul R w h2.1 h2.2, lg_multiset_prod R w h3, Multiset.map_map,
    Finset.sum_multiset_map_count]
  congr 1
  simp only [nsmul_eq_mul, Function.comp_apply]
  refine Finset.sum_subset hT fun r _ hr => ?_
  rw [Multiset.count_eq_zero.2 fun h => hr (Multiset.mem_toFinset.2 h), Nat.cast_zero, zero_mul]

end Roots

/-- The logarithm of the largest absolute value of a tuple that has nonzero elements. -/
theorem log_iSup_eq_sup'_filter (w : R.Ω) {k : ℕ} {y : Fin k → L} {s : Finset (Fin k)}
    (hs : s.Nonempty) (hy : ∀ l, y l ≠ 0 ↔ l ∈ s) :
    Real.log (⨆ l, R.abv w (y l)) = s.sup' hs fun l => lg R w (y l) := by
  obtain ⟨l, hl, h⟩ := Finset.exists_mem_eq_sup' hs fun l => lg R w (y l)
  have hk : Nonempty (Fin k) := ⟨l⟩
  have h1 : ⨆ l, R.abv w (y l) = R.abv w (y l) := by
    refine le_antisymm (ciSup_le fun j => ?_)
      (le_ciSup (f := fun l => R.abv w (y l)) (Finite.bddAbove_range _) l)
    by_cases hj : j ∈ s
    · have h2 := Finset.le_sup' (fun l => lg R w (y l)) hj
      rw [h] at h2
      exact (Real.log_le_log_iff ((R.abv w).pos ((hy j).2 hj)) ((R.abv w).pos ((hy l).2 hl))).1 h2
    · have h2 : y j = 0 := not_not.1 fun h => hj ((hy j).1 h)
      rw [h2, map_zero]
      exact (R.abv w).nonneg _
  rw [h1, h, lg]

end Field

theorem map_aeval_int {K K' : Type*} [CommRing K] [CommRing K'] [Algebra ℤ K] [Algebra ℤ K']
    (φ : K →+* K') {τ : Type*} (v : τ → K) (p : MvPolynomial τ ℤ) :
    φ (aeval v p) = aeval (φ ∘ v) p := by
  have h : φ.comp (aeval v : MvPolynomial τ ℤ →ₐ[ℤ] K).toRingHom =
      (aeval (φ ∘ v) : MvPolynomial τ ℤ →ₐ[ℤ] K').toRingHom :=
    MvPolynomial.ringHom_ext (fun n => by simp) fun i => by simp
  exact RingHom.congr_fun h p

/-- An element with support in `{0}` that also has a support outside of the interval `[a, b]` is
fixed by all shifts that move `0` to a point of the interval. -/
theorem System.shift_eq_self_of_mem_outer {e : ℝ} {S : System.{w} e} {a b : ℚ}
    (h0 : a ≤ 0 ∧ 0 ≤ b) {ρ : ℚ ↪o ℚ} (hρ : a ≤ ρ 0 ∧ ρ 0 ≤ b) {β : S.L} (hβ : β ∈ S.supp {0})
    (hβo : β ∈ S.outer a b) :
    S.shift ρ β = β := by
  obtain ⟨F, hF, h⟩ := hβo
  obtain ⟨π, hπF, hπ⟩ := exists_shift_one hF h0 hρ
  rw [← S.shift_congr (σ := π) hβ (by simpa using hπ)]
  exact System.shift_eq_self h hπF

/-- **The exchange property for one element and a tuple.** -/
theorem exchange_one (e : ℝ) (n : ℕ) : Exchange.{w} e 1 n := by
  intro S hSc hS x b hx hb σ τ hσ hτ k f
  classical
  obtain ⟨R⟩ := hasRepr S.H
  have h0 : τ 0 ≤ 0 ∧ 0 ≤ σ 0 := ⟨hτ.le, hσ.le⟩
  by_cases hxo : x 0 ∈ S.outer (τ 0) (σ 0)
  · -- some shift fixes `x` and maps one image of `b` to the other one
    obtain ⟨F, hF, hxF⟩ := hxo
    obtain ⟨π, hπF, hπ⟩ := exists_shift_one hF (i := τ 0) (j := σ 0) ⟨le_rfl, h0.1.trans h0.2⟩
      ⟨h0.1.trans h0.2, le_rfl⟩
    rw [← S.toFun_shift π fun l => aeval (Sum.elim x (S.shift τ ∘ b)) (f l)]
    congr 1
    funext l
    rw [Function.comp_apply, map_aeval_int]
    congr 2
    funext i
    rcases i with i | j
    · rw [Subsingleton.elim i 0]
      exact (System.shift_eq_self hxF hπF).symm
    · exact (System.shift_shift_eq (hb j) (by simpa using hπ)).symm
  -- the polynomials in one variable
  have := hS {0}
  let p (l : Fin k) : Polynomial (S.supp {0}) :=
    aeval (Sum.elim (fun _ => Polynomial.X) fun j => Polynomial.C ⟨b j, hb j⟩) (f l)
  let φ (ρ : ℚ ↪o ℚ) : S.supp {0} →+* S.L := (S.shift ρ).comp (S.supp {0}).subtype
  have hp (ρ : ℚ ↪o ℚ) (l) :
      aeval (Sum.elim x (S.shift ρ ∘ b)) (f l) = (p l).eval₂ (φ ρ) (x 0) := by
    change _ = Polynomial.eval₂RingHom (φ ρ) (x 0) (aeval _ (f l))
    rw [map_aeval_int]
    congr 2
    funext i
    rcases i with i | j
    · rw [Subsingleton.elim i 0]
      simp
    · simp [φ]
  let s : Finset (Fin k) := Finset.univ.filter fun l => p l ≠ 0
  by_cases hs : s.Nonempty
  swap
  · have h1 (l) : p l = 0 := by
      by_contra h
      exact hs ⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ l, h⟩⟩
    simp only [hp, h1, Polynomial.eval₂_zero]
  -- the roots, those with a support outside of the interval and the other ones
  let T : Finset (S.supp {0}) := s.biUnion fun l => (p l).roots.toFinset
  let Tc := T.filter fun r : S.supp {0} => (r : S.L) ∈ S.outer (τ 0) (σ 0)
  let Tn := T.filter fun r : S.supp {0} => (r : S.L) ∉ S.outer (τ 0) (σ 0)
  let Φ (v : (Tc ⊕ Fin k) ⊕ Tn → ℝ) : ℝ := s.sup' hs fun l => v (.inl (.inr l)) +
    (∑ r : Tc, ((p l).roots.count r.1 : ℝ) * v (.inl (.inl r)) +
      ∑ r : Tn, ((p l).roots.count r.1 : ℝ) * v (.inr r))
  have hΦ : Continuous Φ := Continuous.finset_sup'_apply _ fun l _ => by fun_prop
  have hhom : IsHomogeneous Φ := .finsetSup' _ fun l _ => (isHomogeneous_apply _).add
    (.add (.finsetSum fun r _ => (isHomogeneous_apply _).const_mul _)
      (.finsetSum fun r _ => (isHomogeneous_apply _).const_mul _))
  have hH (ρ : ℚ ↪o ℚ) (hρ : ρ 0 = τ 0 ∨ ρ 0 = σ 0) :
      S.H.toFun (fun l => aeval (Sum.elim x (S.shift ρ ∘ b)) (f l)) =
        ∫ w, Φ (Sum.elim (fun i => lg R w (Sum.elim (fun r : Tc => x 0 - r.1)
          (fun l => S.shift ρ ((p l).leadingCoeff : S.L)) i))
            fun r : Tn => lg R w (x 0 - S.shift ρ r.1)) ∂R.ν := by
    have hρ' : τ 0 ≤ ρ 0 ∧ ρ 0 ≤ σ 0 := by
      rcases hρ with h | h <;> rw [h]
      exacts [⟨le_rfl, h0.1.trans h0.2⟩, ⟨h0.1.trans h0.2, le_rfl⟩]
    have hxr (r : S.supp {0}) : x 0 ≠ φ ρ r :=
      System.ne_of_notMem_outer hτ hσ hρ (hx 0) hxo (System.shift_mem_supp_singleton ρ r.2)
    have hy (l) : (p l).eval₂ (φ ρ) (x 0) ≠ 0 ↔ l ∈ s := by
      refine ⟨fun h => Finset.mem_filter.2 ⟨Finset.mem_univ l, fun h' => h ?_⟩, fun hl => ?_⟩
      · rw [h', Polynomial.eval₂_zero]
      · rw [eval₂_eq_prod_roots]
        exact mul_ne_zero_iff.2 (eval₂_ne_zero_of_roots (Finset.mem_filter.1 hl).2 hxr)
    simp only [hp]
    obtain ⟨l₀, hl₀⟩ := id hs
    rw [R.toFun_eq _ fun h => (hy l₀).2 hl₀ (congrFun h l₀)]
    refine integral_congr_ae (.of_forall fun w => ?_)
    refine (log_iSup_eq_sup'_filter R w hs hy).trans (Finset.sup'_congr _ rfl fun l hl => ?_)
    rw [lg_eval₂ R (Finset.mem_filter.1 hl).2
      (Finset.subset_biUnion_of_mem (fun l => (p l).roots.toFinset) hl) hxr w,
      ← Finset.sum_filter_add_sum_filter_not T fun r : S.supp {0} =>
        (r : S.L) ∈ S.outer (τ 0) (σ 0), ← Finset.sum_coe_sort Tc, ← Finset.sum_coe_sort Tn]
    refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) (Finset.sum_congr rfl fun r _ => ?_)
      (Finset.sum_congr rfl fun r _ => rfl))
    have h2 : S.shift ρ r.1 = r.1 := System.shift_eq_self_of_mem_outer h0 hρ' r.1.2
      (Finset.mem_filter.1 r.2).2
    change _ * lg R w (x 0 - S.shift ρ r.1) = _ * lg R w (x 0 - r.1)
    rw [h2]
  rw [hH σ (.inr rfl), hH τ (.inl rfl)]
  exact System.integral_exchange hS R hσ hτ (hx 0) hxo
    (fun r => sub_mem (hx 0) r.1.2) (fun l => (p l).leadingCoeff.2) (fun r => r.1.2)
    (fun r => (Finset.mem_filter.1 r.2).2) (fun r r' h => Subtype.ext (Subtype.ext h)) hΦ hhom

/-- **Formulas without quantifiers with one variable on one side are stable.** Let `φ(x; y)` be a
formula without quantifiers in the language of globally valued fields, where `x` is a single
variable and `y` is a tuple of variables. Then `φ` is stable in the theory of globally valued fields
with Archimedean error at most `e`: for every `R` and all `α < β` there is a number `N` such that no
globally valued field contains elements `a_i` and tuples `b_i`, for `i < N`, of height at most `R`,
with `φ(a_i; b_j) ≤ α` for `i < j` and `φ(a_i; b_j) ≥ β` for `i > j`. -/
theorem isStableFormula_one (e : ℝ) {n : ℕ} {φ : Formula gvf (Fin 1 ⊕ Fin n)} (hφ : φ.IsQF) :
    IsStableFormula.{0, 0, w} (moduli e) (GVFAx e) φ :=
  isStableFormula_of_exchange (exchange_one e n) hφ

/-- If the formula `φ(x; y)` is stable, then so is the formula `φ(x; y)` with the roles of the two
tuples of variables exchanged. -/
theorem IsStableFormula.swap {L : Language.{u, v}} {Δ : Moduli L} {T : Theory L} {m n : ℕ}
    {φ : Formula L (Fin m ⊕ Fin n)} (h : IsStableFormula.{u, v, w} Δ T φ) :
    IsStableFormula.{u, v, w} Δ T (φ.relabel Sum.swap) := by
  intro R α β hαβ
  obtain ⟨N, hN⟩ := h R α β hαβ
  refine ⟨N, fun M hM ⟨a, b, ha, hb, hab⟩ => hN M hM ?_⟩
  have h1 (i j : Fin N) : (φ.relabel Sum.swap).value (Sum.elim (a i) (b j)) =
      φ.value (Sum.elim (b j) (a i)) := by
    rw [Formula.value_relabel]
    congr 1
    funext k
    cases k <;> rfl
  simp only [h1] at hab
  exact hasOrderPattern_of_reversed b a hb ha fun i j => ⟨(hab j i).2, (hab j i).1⟩

/-- The same theorem for a formula `φ(x; y)` where `y` is a single variable. -/
theorem isStableFormula_one_right (e : ℝ) {m : ℕ} {φ : Formula gvf (Fin m ⊕ Fin 1)}
    (hφ : φ.IsQF) : IsStableFormula.{0, 0, w} (moduli e) (GVFAx e) φ := by
  have h := IsStableFormula.swap (isStableFormula_one.{w} e (φ := φ.relabel Sum.swap)
    (hφ.relabel _))
  have h1 : (φ.relabel Sum.swap).relabel Sum.swap = φ := by
    rw [Formula.relabel_relabel, Sum.swap_swap_eq, Formula.relabel_id]
  rwa [h1] at h

end P0160
