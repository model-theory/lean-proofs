module

public import Formalized.P0102.Language
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
# Heights on fields

A globally valued field is a field with a global height [BDHS, Definition 1.1]. This file contains
the definition for real-valued heights, and the consequences of the axioms that hold in every
globally valued field; see `Formalized.P0102.Language` for the source.

In [BDHS] the height is a function on tuples with values in `ℝ ∪ {-∞}`, and the height of a tuple is
`-∞` if and only if the tuple is `0`. As in the language of globally valued fields, we use the value
`-1` instead of `-∞`.

## Main definitions

* `P0102.GVFHeight e K`: the type of global heights on the field `K` with Archimedean error `e`.
* `P0102.GVFHeight.height H x`: the height of a tuple `x : ι → K` for an arbitrary finite index type
  `ι`.
* `P0102.GVFHeight.ht H x`: the height of the element `x`, that is, of the tuple `(x, 1)`.

## Main results

* `P0102.GVFHeight.height_comp_le`: if all entries of a tuple `y` are entries of `x`, then the
  height of `y` is at most the height of `x`; see also `P0102.GVFHeight.height_le_of_forall` for
  multiples of the entries by `0`, `1` and `-1`, and `P0102.GVFHeight.height_le_of_monoidHom` for
  multiples by roots of unity [BDHS, Lemma 7.3].
* `P0102.GVFHeight.height_le_of_forall_sum`, `P0102.GVFHeight.height_le_of_forall_sum_logb`: the
  triangle inequality for several summands [BDHS, Lemma 7.4].
* `P0102.GVFHeight.ht_add_le`, `P0102.GVFHeight.ht_mul_le`, `P0102.GVFHeight.ht_neg`,
  `P0102.GVFHeight.ht_inv`, `P0102.GVFHeight.ht_pow`: the heights of elements.
* `P0102.GVFHeight.height_le_sum_ht`: a bound for the height of a tuple by the heights of its
  entries.
* `P0102.GVFHeight.ht_le_of_root`: a bound for the height of a root of a monic polynomial.
-/

@[expose] public section

universe w

namespace P0102

/-- A global height on the field `K` with Archimedean error `e` [BDHS, Definition 1.1], with the
value `-1` instead of `-∞` for the tuple `0`. The axioms are those of `P0102.IsGVF`; for `n = 0`
they hold trivially. -/
structure GVFHeight (e : ℝ) (K : Type w) [Field K] where
  /-- The height of a tuple. -/
  toFun : ∀ {n : ℕ}, (Fin n → K) → ℝ
  toFun_zero : ∀ n : ℕ, toFun (0 : Fin n → K) = -1
  toFun_one_one : toFun ![(1 : K), 1] = 0
  toFun_two_one_le : toFun ![(1 + 1 : K), 1] ≤ e
  toFun_comp_perm : ∀ {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → K), toFun (x ∘ σ) = toFun x
  toFun_segre : ∀ {n m : ℕ} (x : Fin n → K) (y : Fin m → K), x ≠ 0 → y ≠ 0 →
    toFun (segre x y) = toFun x + toFun y
  toFun_le_snoc : ∀ {n : ℕ} (x : Fin n → K) (y : K),
    toFun x ≤ toFun (Fin.snoc x y : Fin (n + 1) → K)
  toFun_add_le : ∀ {n : ℕ} (x y : Fin n → K), x ≠ 0 → y ≠ 0 →
    toFun (x + y) ≤ toFun (Fin.append x y) + e
  toFun_single : ∀ x : K, x ≠ 0 → toFun ![x] = 0

namespace GVFHeight

variable {e : ℝ} {K : Type w} [Field K] (H : GVFHeight e K) {ι κ : Type*} [Finite ι] [Finite κ]

/-- The height of a tuple whose entries are indexed by an arbitrary finite type. -/
noncomputable def height (x : ι → K) : ℝ := H.toFun (x ∘ (Finite.equivFin ι).symm)

theorem height_eq {n : ℕ} (σ : Fin n ≃ ι) (x : ι → K) : H.height x = H.toFun (x ∘ σ) := by
  obtain rfl : Nat.card ι = n := Nat.card_eq_of_equiv_fin σ.symm
  rw [height, ← H.toFun_comp_perm (σ.trans (Finite.equivFin ι))]
  congr 1
  funext i
  simp

@[simp]
theorem height_fin {n : ℕ} (x : Fin n → K) : H.height x = H.toFun x := H.height_eq (.refl _) x

theorem height_comp_equiv (σ : κ ≃ ι) (x : ι → K) : H.height (x ∘ σ) = H.height x := by
  rw [H.height_eq (Finite.equivFin κ).symm, H.height_eq ((Finite.equivFin κ).symm.trans σ)]
  rfl

@[simp]
theorem height_zero : H.height (0 : ι → K) = -1 := H.toFun_zero _

/-- Entries can be deleted without increasing the height. -/
theorem height_comp_inl_le (z : ι ⊕ κ → K) : H.height (z ∘ Sum.inl) ≤ H.height z := by
  have key (n m : ℕ) (x : Fin (n + m) → K) : H.toFun (x ∘ Fin.castAdd m) ≤ H.toFun x := by
    induction m with
    | zero => exact le_of_eq rfl
    | succ m ih =>
      refine (ih (Fin.init (n := n + m) x)).trans ?_
      have h := H.toFun_le_snoc (n := n + m) (Fin.init x) (x (Fin.last _))
      exact h.trans (le_of_eq (congrArg H.toFun (Fin.snoc_init_self (n := n + m) x)))
  let σ : Fin (Nat.card ι + Nat.card κ) ≃ ι ⊕ κ :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr (Finite.equivFin ι).symm (Finite.equivFin κ).symm)
  rw [H.height_eq σ, H.height_eq (Finite.equivFin ι).symm]
  refine le_trans (le_of_eq ?_) (key _ _ (z ∘ σ))
  congr 1
  funext i
  simp [σ]

theorem height_comp_le_of_injective {f : κ → ι} (hf : Function.Injective f) (x : ι → K) :
    H.height (x ∘ f) ≤ H.height x := by
  classical
  let σ : κ ⊕ ((Set.range f)ᶜ : Set ι) ≃ ι :=
    (Equiv.sumCongr (Equiv.ofInjective f hf) (.refl _)).trans (Equiv.Set.sumCompl (Set.range f))
  have h := H.height_comp_inl_le (x ∘ σ)
  rwa [H.height_comp_equiv, Function.comp_assoc,
    show σ ∘ Sum.inl = f from funext fun i => by simp [σ]] at h

theorem height_of_unique [Unique ι] {x : ι → K} (hx : x default ≠ 0) : H.height x = 0 := by
  rw [H.height_eq (Equiv.ofUnique (Fin 1) ι), ← H.toFun_single _ hx]
  congr 1
  funext i
  fin_cases i
  simp

theorem height_nonneg {x : ι → K} (hx : x ≠ 0) : 0 ≤ H.height x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  have h := H.height_comp_le_of_injective (f := fun _ : Unit => i) (fun _ _ _ => rfl) x
  rwa [H.height_of_unique (ι := Unit) hi] at h

theorem neg_one_le_height (x : ι → K) : -1 ≤ H.height x := by
  by_cases hx : x = 0
  · rw [hx, height_zero]
  · linarith [H.height_nonneg hx]

theorem height_eq_neg_one_iff {x : ι → K} : H.height x = -1 ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, height_zero]⟩
  by_contra hx
  linarith [H.height_nonneg hx]

/-- The height is additive for tensor products. -/
theorem height_prod {x : ι → K} {y : κ → K} (hx : x ≠ 0) (hy : y ≠ 0) :
    H.height (fun p : ι × κ => x p.1 * y p.2) = H.height x + H.height y := by
  have hx' : x ∘ (Finite.equivFin ι).symm ≠ 0 := fun h => hx (funext fun i => by
    simpa using congrFun h (Finite.equivFin ι i))
  have hy' : y ∘ (Finite.equivFin κ).symm ≠ 0 := fun h => hy (funext fun i => by
    simpa using congrFun h (Finite.equivFin κ i))
  rw [show H.height x + H.height y = _ from (H.toFun_segre _ _ hx' hy').symm,
    H.height_eq (finProdFinEquiv.symm.trans
      (Equiv.prodCongr (Finite.equivFin ι).symm (Finite.equivFin κ).symm))]
  rfl

/-- The height of a tensor power. -/
theorem height_prod_pi {x : ι → K} (hx : x ≠ 0) (k : ℕ) :
    H.height (fun f : Fin k → ι => ∏ j, x (f j)) = k * H.height x := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact H.height_of_unique (by simp)
  | succ k ih =>
    have h1 : (fun f : Fin k → ι => ∏ j, x (f j)) ≠ 0 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
      exact Function.ne_iff.2 ⟨fun _ => i, Finset.prod_ne_zero_iff.2 fun _ _ => hi⟩
    rw [← H.height_comp_equiv (Fin.consEquiv fun _ : Fin (k + 1) => ι), Nat.cast_succ,
      add_one_mul, add_comm (_ * _), ← ih, ← H.height_prod hx h1]
    congr 1
    funext p
    simp [Fin.prod_univ_succ]

theorem height_mul_left {c : K} (hc : c ≠ 0) (x : ι → K) :
    H.height (fun i => c * x i) = H.height x := by
  by_cases hx : x = 0
  · simp [hx, ← Pi.zero_def]
  · have h := H.height_prod (x := fun _ : Unit => c) (Function.ne_iff.2 ⟨(), hc⟩) hx
    rw [H.height_of_unique (ι := Unit) hc, zero_add, ← H.height_comp_equiv (Equiv.punitProd ι).symm]
      at h
    exact h

/-- The tuple `(1, …, 1)` has height `0`. -/
@[simp]
theorem height_one [Nonempty ι] : H.height (1 : ι → K) = 0 := by
  have key (n : ℕ) : H.height (1 : Fin (n + 1) → K) = 0 := by
    induction n with
    | zero => exact H.height_of_unique (ι := Fin 1) one_ne_zero
    | succ n ih =>
      have h2 : H.height (1 : Fin 2 → K) = 0 := by
        rw [height_fin, ← H.toFun_one_one]
        congr 1
        funext i
        fin_cases i <;> rfl
      refine le_antisymm ?_ (H.height_nonneg one_ne_zero)
      have h := H.height_prod (x := (1 : Fin 2 → K)) (y := (1 : Fin (n + 1) → K)) one_ne_zero
        one_ne_zero
      rw [h2, ih, add_zero] at h
      rw [← h]
      let f : Fin (n + 1 + 1) → Fin 2 × Fin (n + 1) := Fin.cases (0, 0) (fun i => (1, i))
      have hf : Function.Injective f := by
        intro i j
        refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> simp [f]
      refine le_trans (le_of_eq ?_) (H.height_comp_le_of_injective hf _)
      congr 1
      funext i
      simp
  obtain ⟨n, hn⟩ : ∃ n, Nat.card ι = n + 1 := Nat.exists_eq_succ_of_ne_zero Nat.card_pos.ne'
  rw [H.height_eq ((finCongr hn.symm).trans (Finite.equivFin ι).symm), ← H.height_fin]
  exact key n

/-- If all entries of a tuple are entries of `x`, then its height is at most the height of `x`. -/
theorem height_comp_le (f : κ → ι) (x : ι → K) : H.height (x ∘ f) ≤ H.height x := by
  by_cases h : x ∘ f = 0
  · rw [h, height_zero]
    exact H.neg_one_le_height x
  · obtain ⟨j, -⟩ := Function.ne_iff.1 h
    have : Nonempty κ := ⟨j⟩
    have hx : x ≠ 0 := by
      rintro rfl
      exact h rfl
    have h1 := H.height_prod (x := (1 : κ → K)) one_ne_zero hx
    rw [height_one, zero_add] at h1
    rw [← h1]
    have hf : Function.Injective fun j => (j, f j) := fun i j h => congrArg Prod.fst h
    refine le_trans (le_of_eq ?_) (H.height_comp_le_of_injective hf _)
    congr 1
    funext i
    simp

theorem height_comp_of_surjective {f : κ → ι} (hf : Function.Surjective f) (x : ι → K) :
    H.height (x ∘ f) = H.height x := by
  refine le_antisymm (H.height_comp_le f x) ?_
  obtain ⟨g, hg⟩ := hf.hasRightInverse
  have h := H.height_comp_le g (x ∘ f)
  rwa [Function.comp_assoc, hg.comp_eq_id, Function.comp_id] at h

/-- The values of a homomorphism from a finite monoid form a tuple of height `0`. This applies to
the tuple `(1, 0)`, to `(1, -1)`, and to the powers of a root of unity. -/
theorem height_monoidHom {G : Type*} [Monoid G] [Finite G] (χ : G →* K) : H.height χ = 0 := by
  have hχ : (χ : G → K) ≠ 0 := Function.ne_iff.2 ⟨1, by simp⟩
  have h := H.height_prod hχ hχ
  have h' := H.height_comp_le (fun p : G × G => p.1 * p.2) χ
  rw [show (χ : G → K) ∘ (fun p : G × G => p.1 * p.2) = fun p => χ p.1 * χ p.2 from
    funext fun p => map_mul χ _ _, h] at h'
  linarith [H.height_nonneg hχ]

/-- If every entry of `y` is the product of an entry of `x` and a value of the homomorphism `χ`,
defined on a finite monoid, then the height of `y` is at most the height of `x`. -/
theorem height_le_of_monoidHom {G : Type*} [Monoid G] [Finite G] (χ : G →* K) {x : ι → K}
    {y : κ → K} (h : ∀ j, ∃ g i, y j = χ g * x i) : H.height y ≤ H.height x := by
  choose g i h using h
  by_cases hy : y = 0
  · rw [hy, height_zero]
    exact H.neg_one_le_height x
  have hx : x ≠ 0 := by
    rintro rfl
    exact hy (funext fun j => by simp [h j])
  have h1 := H.height_prod (x := χ) (Function.ne_iff.2 ⟨1, by simp⟩) hx
  rw [height_monoidHom, zero_add] at h1
  rw [← h1]
  refine le_trans (le_of_eq ?_) (H.height_comp_le (fun j => (g j, i j)) _)
  congr 1
  funext j
  exact h j

/-- If every entry of `y` is `0`, an entry of `x` or the negative of an entry of `x`, then the
height of `y` is at most the height of `x`. -/
theorem height_le_of_forall {x : ι → K} {y : κ → K}
    (h : ∀ j, y j = 0 ∨ ∃ i, y j = x i ∨ y j = -x i) : H.height y ≤ H.height x := by
  by_cases hy : y = 0
  · rw [hy, height_zero]
    exact H.neg_one_le_height x
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.1 hy
  obtain ⟨i₀, -⟩ := (h j₀).resolve_left hj₀
  refine H.height_le_of_monoidHom (SignType.castHom (α := K) : SignType →* K) fun j => ?_
  rcases h j with h | ⟨i, h | h⟩
  · exact ⟨0, i₀, by simp [h]⟩
  · exact ⟨1, i, by simp [h]⟩
  · exact ⟨-1, i, by simp [h]⟩

/-- Entries that are `0` can be omitted. -/
theorem height_comp_of_forall_eq_zero_or_mem_range (f : κ → ι) (x : ι → K)
    (h : ∀ i, x i = 0 ∨ i ∈ Set.range f) : H.height (x ∘ f) = H.height x :=
  le_antisymm (H.height_comp_le f x) (H.height_le_of_forall fun i => (h i).imp id
    fun ⟨j, hj⟩ => ⟨j, .inl (by rw [Function.comp_apply, hj])⟩)

/-! ### The triangle inequality -/

include H in
/-- The Archimedean error is nonnegative. -/
theorem error_nonneg : 0 ≤ e := by
  refine le_trans ?_ H.toFun_two_one_le
  rw [← height_fin]
  exact H.height_nonneg (Function.ne_iff.2 ⟨1, by simp⟩)

/-- The triangle inequality. -/
theorem height_add_le (x y : ι → K) : H.height (x + y) ≤ H.height (Sum.elim x y) + e := by
  have he := H.error_nonneg
  by_cases hx : x = 0
  · have h := H.height_comp_le Sum.inr (Sum.elim x y)
    rw [Sum.elim_comp_inr] at h
    rw [hx, zero_add, ← hx]
    linarith
  by_cases hy : y = 0
  · have h := H.height_comp_le Sum.inl (Sum.elim x y)
    rw [Sum.elim_comp_inl] at h
    rw [hy, add_zero, ← hy]
    linarith
  have hx' : x ∘ (Finite.equivFin ι).symm ≠ 0 := fun h => hx (funext fun i => by
    simpa using congrFun h (Finite.equivFin ι i))
  have hy' : y ∘ (Finite.equivFin ι).symm ≠ 0 := fun h => hy (funext fun i => by
    simpa using congrFun h (Finite.equivFin ι i))
  refine (H.toFun_add_le _ _ hx' hy').trans (le_of_eq ?_)
  rw [H.height_eq (finSumFinEquiv.symm.trans
    (Equiv.sumCongr (Finite.equivFin ι).symm (Finite.equivFin ι).symm))]
  congr 2
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp
  · rw [Fin.append_right, Function.comp_apply, Function.comp_apply, Equiv.trans_apply,
      finSumFinEquiv_symm_apply_natAdd]
    rfl

/-- The triangle inequality for several summands: if every entry of `y` is a sum of at most `2 ^ k`
terms, each of which is `0`, an entry of `x` or the negative of an entry of `x`, then the height of
`y` is at most the height of `x` plus `k * e` [BDHS, Lemma 7.4]. -/
theorem height_le_of_forall_sum (k : ℕ) {x : ι → K} {y : κ → K}
    (h : ∀ j, ∃ l : List K, l.length ≤ 2 ^ k ∧ (∀ a ∈ l, a = 0 ∨ ∃ i, a = x i ∨ a = -x i) ∧
      y j = l.sum) : H.height y ≤ H.height x + k * e := by
  induction k generalizing κ with
  | zero =>
    rw [Nat.cast_zero, zero_mul, add_zero]
    refine H.height_le_of_forall fun j => ?_
    obtain ⟨l, hl, hx, hy⟩ := h j
    match l, hl, hx, hy with
    | [], _, _, hy => exact .inl (by simpa using hy)
    | [a], _, hx, hy =>
      rw [List.sum_singleton] at hy
      exact hy ▸ hx a (List.mem_singleton_self a)
    | _ :: _ :: _, hl, _, _ => simp at hl
  | succ k ih =>
    choose l hl hx hy using h
    have h := H.height_add_le (fun j => ((l j).take (2 ^ k)).sum)
      (fun j => ((l j).drop (2 ^ k)).sum)
    rw [show (fun j => ((l j).take (2 ^ k)).sum) + (fun j => ((l j).drop (2 ^ k)).sum) = y from
      funext fun j => by rw [hy, Pi.add_apply, List.sum_take_add_sum_drop]] at h
    have h' := ih (y := Sum.elim (fun j => ((l j).take (2 ^ k)).sum)
      (fun j => ((l j).drop (2 ^ k)).sum)) (by
        rintro (j | j)
        · exact ⟨_, by simp, fun a ha => hx j a (List.mem_of_mem_take ha), rfl⟩
        · refine ⟨_, ?_, fun a ha => hx j a (List.mem_of_mem_drop ha), rfl⟩
          have := hl j
          rw [pow_succ] at this
          rw [List.length_drop]
          omega)
    push_cast
    linarith

/-- The triangle inequality for several summands, with the optimal constant: if every entry of `y`
is a sum of at most `r` terms, each of which is `0`, an entry of `x` or the negative of an entry of
`x`, then the height of `y` is at most the height of `x` plus `log₂ r * e` [BDHS, Lemma 7.4]. -/
theorem height_le_of_forall_sum_logb {r : ℕ} {x : ι → K} {y : κ → K}
    (h : ∀ j, ∃ l : List K, l.length ≤ r ∧ (∀ a ∈ l, a = 0 ∨ ∃ i, a = x i ∨ a = -x i) ∧
      y j = l.sum) : H.height y ≤ H.height x + Real.logb 2 r * e := by
  have he := H.error_nonneg
  have key (m : ℕ) : H.height y ≤ H.height x + (Real.logb 2 r + (1 / 2) ^ m) * e := by
    have hr (r : ℕ) : 0 ≤ Real.logb 2 r := by
      obtain _ | r := r
      · simp
      · exact Real.logb_nonneg one_lt_two (by norm_cast; omega)
    induction m generalizing ι κ r with
    | zero =>
      have h' := H.height_le_of_forall_sum (Nat.clog 2 r) (x := x) (y := y) fun j =>
        let ⟨l, hl, h⟩ := h j
        ⟨l, hl.trans (Nat.le_pow_clog one_lt_two r), h⟩
      have h2 : (Nat.clog 2 r : ℝ) ≤ Real.logb 2 r + 1 := by
        have := (Nat.ceil_lt_add_one (hr r)).le
        rwa [← Nat.cast_ofNat, Real.natCeil_logb_natCast] at this
      rw [pow_zero]
      linarith [mul_le_mul_of_nonneg_right h2 he]
    | succ m ih =>
      by_cases hy : y = 0
      · rw [hy, height_zero]
        have := mul_nonneg (add_nonneg (hr r) (by positivity : (0 : ℝ) ≤ (1 / 2) ^ (m + 1))) he
        linarith [H.neg_one_le_height x]
      have hx : x ≠ 0 := by
        rintro rfl
        refine hy (funext fun j => ?_)
        obtain ⟨l, -, hl, hj⟩ := h j
        rw [hj]
        exact List.sum_eq_zero fun a ha => (hl a ha).elim id fun ⟨_, h⟩ => by simpa using h
      have h' := ih (r := r * r) (x := fun p : ι × ι => x p.1 * x p.2)
        (y := fun p : κ × κ => y p.1 * y p.2) fun p => by
          obtain ⟨l, hl, hl', h1⟩ := h p.1
          obtain ⟨l₂, hl₂, hl₂', h2⟩ := h p.2
          refine ⟨(l ×ˢ l₂).map fun q => q.1 * q.2, ?_, ?_, ?_⟩
          · rw [List.length_map, List.length_product]
            exact Nat.mul_le_mul hl hl₂
          · intro a ha
            obtain ⟨⟨b, c⟩, hbc, rfl⟩ := List.mem_map.1 ha
            obtain ⟨hb, hc⟩ := List.pair_mem_product.1 hbc
            rcases hl' b hb with rfl | ⟨i, rfl | rfl⟩
            · simp
            all_goals
              rcases hl₂' c hc with rfl | ⟨j, rfl | rfl⟩
              · simp
              all_goals exact .inr ⟨(i, j), by simp⟩
          · rw [h1, h2]
            clear hl hl' h1
            induction l with
            | nil => simp
            | cons a l ih =>
              rw [List.product_cons, List.map_append, List.sum_append, ← ih, List.sum_cons,
                add_mul, List.map_map]
              congr 1
              simpa [Function.comp_def] using (List.sum_map_mul_left l₂ id a).symm
      rw [H.height_prod hx hx, H.height_prod hy hy, Nat.cast_mul] at h'
      have h2 : Real.logb 2 (r * r) = 2 * Real.logb 2 r := by
        rw [← pow_two, Real.logb_pow]
        norm_num
      rw [h2] at h'
      rw [pow_succ]
      linarith
  have h1 : Filter.Tendsto (fun m : ℕ => H.height x + (Real.logb 2 r + (1 / 2) ^ m) * e)
      Filter.atTop (nhds (H.height x + (Real.logb 2 r + 0) * e)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_add _).mul_const _
      |>.const_add _
  rw [add_zero] at h1
  exact ge_of_tendsto' h1 key

/-! ### The heights of elements -/

/-- The height of the element `x`, that is, the height of the tuple `(x, 1)`. -/
noncomputable def ht (x : K) : ℝ := H.toFun ![x, 1]

theorem height_pair (x : K) : H.height ![x, 1] = H.ht x := H.height_fin _

theorem ht_nonneg (x : K) : 0 ≤ H.ht x := by
  rw [← height_pair]
  exact H.height_nonneg (Function.ne_iff.2 ⟨1, by simp⟩)

@[simp]
theorem ht_zero : H.ht 0 = 0 := by
  refine le_antisymm ?_ (H.ht_nonneg 0)
  rw [← height_pair, ← H.height_one (ι := Unit)]
  refine H.height_le_of_forall fun j => ?_
  fin_cases j
  · exact .inl rfl
  · exact .inr ⟨(), .inl rfl⟩

@[simp]
theorem ht_one : H.ht 1 = 0 := H.toFun_one_one

theorem ht_le_of_forall_sum (k : ℕ) {x : ι → K} {y : K}
    (h : ∃ l : List K, l.length ≤ 2 ^ k ∧ (∀ a ∈ l, a = 0 ∨ ∃ i, a = x i ∨ a = -x i) ∧
      y = l.sum) (h1 : ∃ i, x i = 1) : H.ht y ≤ H.height x + k * e := by
  rw [← height_pair]
  refine H.height_le_of_forall_sum k fun j => ?_
  fin_cases j
  · exact h
  · obtain ⟨i, hi⟩ := h1
    refine ⟨[1], by simpa using Nat.one_le_two_pow, fun a ha => ?_, by simp⟩
    exact .inr ⟨i, .inl (by rw [List.mem_singleton.1 ha, hi])⟩

@[simp]
theorem ht_neg (x : K) : H.ht (-x) = H.ht x := by
  have key (x : K) : H.ht (-x) ≤ H.ht x := by
    rw [← height_pair, ← height_pair]
    refine H.height_le_of_forall fun j => ?_
    fin_cases j
    · exact .inr ⟨0, .inr rfl⟩
    · exact .inr ⟨1, .inl rfl⟩
  exact le_antisymm (key x) (by simpa using key (-x))

@[simp]
theorem ht_inv (x : K) : H.ht x⁻¹ = H.ht x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [← height_pair, ← height_pair, ← H.height_mul_left hx, ← H.height_comp_equiv (Equiv.swap 0 1)]
  congr 1
  funext i
  fin_cases i <;> simp [hx]

theorem ht_mul_le (x y : K) : H.ht (x * y) ≤ H.ht x + H.ht y := by
  have h (x : K) : ![x, 1] ≠ 0 := Function.ne_iff.2 ⟨1, by simp⟩
  rw [← height_pair, ← height_pair, ← height_pair, ← H.height_prod (h x) (h y)]
  refine H.height_le_of_forall fun j => ?_
  fin_cases j
  · exact .inr ⟨(0, 0), .inl rfl⟩
  · exact .inr ⟨(1, 1), .inl (by simp)⟩

theorem ht_add_le (x y : K) : H.ht (x + y) ≤ H.ht x + H.ht y + e := by
  have h (x : K) : ![x, 1] ≠ 0 := Function.ne_iff.2 ⟨1, by simp⟩
  have h' := H.ht_le_of_forall_sum 1 (x := fun p : Fin 2 × Fin 2 => ![x, 1] p.1 * ![y, 1] p.2)
    (y := x + y) ⟨[x, y], by simp, ?_, by simp⟩ ⟨(1, 1), by simp⟩
  · rw [H.height_prod (h x) (h y), height_pair, height_pair] at h'
    simpa using h'
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact .inr ⟨(0, 1), .inl (by simp)⟩
    · exact .inr ⟨(1, 0), .inl (by simp)⟩

/-- The height of the tuple `(1, z, …, z ^ n)`. -/
theorem height_powers (z : K) (n : ℕ) :
    H.height (fun i : Fin (n + 1) => z ^ (i : ℕ)) = n * H.ht z := by
  have h0 (n : ℕ) : (fun i : Fin (n + 1) => z ^ (i : ℕ)) ≠ 0 := Function.ne_iff.2 ⟨0, by simp⟩
  induction n with
  | zero => simpa using H.height_of_unique (ι := Fin 1) (x := fun i => z ^ (i : ℕ)) (by simp)
  | succ n ih =>
    have h := H.height_prod (h0 n) (h0 1)
    have h1 : H.height (fun i : Fin (1 + 1) => z ^ (i : ℕ)) = H.ht z := by
      rw [← height_pair, ← H.height_comp_equiv (Equiv.swap 0 1)]
      congr 1
      funext i
      fin_cases i <;> simp
    rw [ih, h1] at h
    have hf : Function.Surjective fun p : Fin (n + 1) × Fin (1 + 1) =>
        (⟨p.1 + p.2, by omega⟩ : Fin (n + 1 + 1)) := by
      intro i
      refine Fin.lastCases ⟨(Fin.last n, 1), ?_⟩ (fun i => ⟨(i, 0), ?_⟩) i <;> ext <;> simp
    rw [← H.height_comp_of_surjective hf]
    simp only [← pow_add] at h
    push_cast
    rw [add_mul, one_mul, ← h]
    rfl

@[simp]
theorem ht_pow (z : K) (n : ℕ) : H.ht (z ^ n) = n * H.ht z := by
  obtain _ | n := n
  · simp
  have h0 : (fun i : Fin (n + 1) => z ^ (i : ℕ)) ≠ 0 := Function.ne_iff.2 ⟨0, by simp⟩
  have h := H.height_prod (x := ![z ^ (n + 1), 1]) (Function.ne_iff.2 ⟨1, by simp⟩) h0
  rw [height_pair, height_powers] at h
  let f : Fin 2 × Fin (n + 1) → Fin (2 * n + 1 + 1) := fun p =>
    if p.1 = 0 then ⟨n + 1 + p.2, by omega⟩ else ⟨p.2, by omega⟩
  have hf : Function.Surjective f := by
    intro i
    by_cases hi : (i : ℕ) < n + 1
    · exact ⟨(1, ⟨i, hi⟩), by simp [f]⟩
    · refine ⟨(0, ⟨i - (n + 1), by omega⟩), ?_⟩
      ext
      simp only [f, ↓reduceIte]
      omega
  have h' := H.height_comp_of_surjective hf fun i => z ^ (i : ℕ)
  rw [height_powers] at h'
  have h2 : (fun i : Fin (2 * n + 1 + 1) => z ^ (i : ℕ)) ∘ f =
      fun p => ![z ^ (n + 1), 1] p.1 * z ^ (p.2 : ℕ) := by
    funext ⟨a, i⟩
    fin_cases a <;> simp [f, pow_add]
  rw [h2, h] at h'
  push_cast at h' ⊢
  linarith

/-- A bound for the height of a tuple, enlarged by the entry `1`, by the heights of its entries. -/
theorem height_option_le_sum_ht [Fintype ι] (x : ι → K) :
    H.height (fun i : Option ι => i.elim 1 x) ≤ ∑ i, H.ht (x i) := by
  have key (n : ℕ) (x : Fin n → K) :
      H.height (fun i : Option (Fin n) => i.elim 1 x) ≤ ∑ i, H.ht (x i) := by
    induction n with
    | zero =>
      have h : (fun i : Option (Fin 0) => i.elim 1 x) = 1 := funext fun i => by
        rcases i with _ | i
        exacts [rfl, i.elim0]
      simp [h]
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      refine le_trans ?_ (add_le_add_left (ih fun i => x i.castSucc) _)
      rw [← height_pair, ← H.height_prod (Function.ne_iff.2 ⟨none, by simp⟩)
        (Function.ne_iff.2 ⟨1, by simp⟩)]
      refine H.height_le_of_forall fun j => .inr ?_
      rcases j with _ | j
      · exact ⟨(none, 1), .inl (by simp)⟩
      · refine Fin.lastCases ?_ (fun j => ?_) j
        · exact ⟨(none, 0), .inl (by simp)⟩
        · exact ⟨(some j, 1), .inl (by simp)⟩
  let σ := (Fintype.equivFin ι).symm
  have h := key _ (x ∘ σ)
  rw [show (fun i : Option (Fin (Fintype.card ι)) => i.elim 1 (x ∘ σ)) =
    (fun i : Option ι => i.elim 1 x) ∘ Equiv.optionCongr σ from funext fun i => by cases i <;> simp,
    H.height_comp_equiv] at h
  exact h.trans_eq (σ.sum_comp fun i => H.ht (x i))

/-- A bound for the height of a tuple by the heights of its entries. -/
theorem height_le_sum_ht [Fintype ι] (x : ι → K) : H.height x ≤ ∑ i, H.ht (x i) :=
  (H.height_comp_le some fun i : Option ι => i.elim 1 x).trans (H.height_option_le_sum_ht x)

/-- A bound for the height of a root of a monic polynomial of degree `n`. -/
theorem ht_le_of_root {n : ℕ} (c : Fin n → K) {z : K}
    (hz : z ^ n + ∑ i, c i * z ^ (i : ℕ) = 0) :
    H.ht z ≤ H.height (fun i : Option (Fin n) => i.elim 1 c) + Real.logb 2 n * e := by
  obtain _ | n := n
  · simp at hz
  have h0 (n : ℕ) : (fun i : Fin (n + 1) => z ^ (i : ℕ)) ≠ 0 := Function.ne_iff.2 ⟨0, by simp⟩
  have h := H.height_le_of_forall_sum_logb (r := n + 1)
    (x := fun p : Option (Fin (n + 1)) × Fin (n + 1) => p.1.elim 1 c * z ^ (p.2 : ℕ))
    (y := fun i : Fin (n + 1 + 1) => z ^ (i : ℕ)) ?_
  · rw [H.height_prod (x := fun i : Option (Fin (n + 1)) => i.elim 1 c)
      (Function.ne_iff.2 ⟨none, by simp⟩) (h0 n), height_powers, height_powers] at h
    push_cast at h ⊢
    linarith
  · intro j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · refine ⟨List.ofFn fun i => -(c i * z ^ (i : ℕ)), by simp, fun a ha => ?_, ?_⟩
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
        exact .inr ⟨(some i, i), .inr rfl⟩
      · rw [List.sum_ofFn, Finset.sum_neg_distrib]
        exact eq_neg_of_add_eq_zero_left hz
    · refine ⟨[z ^ (j : ℕ)], by simp, fun a ha => ?_, by simp⟩
      exact .inr ⟨(none, j), .inl (by simp [List.mem_singleton.1 ha])⟩

end GVFHeight

end P0102
