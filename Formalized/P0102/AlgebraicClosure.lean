module

public import Formalized.P0102.SetHeight
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Order.Zorn

/-!
# Extension of global heights to algebraic extensions

Let `K` be a field with a global height, and let `F` be an algebraic extension of `K`. We show that
the height extends to a global height on `F` with the same Archimedean error.

The source is [BDHS, Proposition 10.5], see `Formalized.P0102.Language`. The result there is
stronger for finite Galois extensions: exactly one extension of the height is invariant under the
Galois group. We prove only that an extension exists. The proof is different from the one in [BDHS],
which represents heights by measures and takes the average over the Galois group. We use only the
axioms of global heights, linear algebra and Zorn's lemma.

## Main results

* `P0102.GVFHeight.exists_extension`: every global height on `K` extends to `F`.
* `P0102.GVFHeight.exists_algebraicClosure`: every global height on `K` extends to the algebraic
  closure of `K`.

## The proof

For finite subsets `S` and `T` of a field, `S + T` and `S * T` are the sets of all sums and of all
products of an element of `S` and an element of `T`, and `S ^ k` is the product of `k` copies of
`S`. The height `H S` of a finite subset `S` of `K` is the height of the tuple of its elements, or
`0` if all elements of `S` are `0`.

A function `p` on the finite subsets of `F` is a *subadditive height* if it is nonnegative and
monotone, if `p (S * T) ≤ p S + p T` and `p (S + S) ≤ p S + e`, and if it is `0` for the sets with
one element (`P0102.IsSubadditiveHeight`). It comes from a global height if
`p (S * T) = p S + p T` for all `S` and `T` that have elements different from `0`
(`P0102.IsSubadditiveHeight.toGVFHeight`). We look for such a function among the subadditive heights
on `F` that extend the height of the finite subsets of `K` (`P0102.GVFHeight.extensions`).

1. There is a subadditive height that extends the height of `K`
   (`P0102.GVFHeight.extensions_nonempty`). Its value at `S` is the infimum of the numbers
   `H B + r * e` for which there are an element `c ≠ 0` of `F` and a finite subset `W` of `F`, with
   an element different from `0`, such that all elements of `S * W` are sums of `2 ^ r` elements of
   `c * B * W`. Such numbers exist because `S` generates a finite extension of `K`. If `S` is a
   subset of `K`, then none of them is smaller than `H S`: we take `k`-th powers, apply a `K`-linear
   form `F → K`, divide by `k` and let `k` tend to infinity
   (`P0102.GVFHeight.setHeight_le_of_subset_sums`).
2. By Zorn's lemma there is a minimal one, `p` (`P0102.GVFHeight.exists_minimal`).
3. The infimum of `p (S ^ k) / k` for `k ≥ 1` is again such an extension. It is at most `p`, so it
   is equal to `p`. Hence `p (S ^ k) = k * p S` (`P0102.GVFHeight.pow_eq_of_minimal`).
4. Let `T` have an element different from `0`. The infimum of `max 0 (p (S * T ^ k) - k * p T)` for
   `k ≥ 0` is again such an extension, so it is equal to `p`. Hence `p (S * T) = p S + p T` if `S`
   has an element different from `0` (`P0102.GVFHeight.mul_eq_of_minimal`). To see that the infimum
   extends the height of `K`, we use step 3 and the result for the subsets `T` of `K`, which is
   proved first.
-/

@[expose] public section

open scoped Pointwise

universe w w'

namespace P0102.GVFHeight

section Finset

variable {e : ℝ} {K : Type w} {F : Type w'} [Field K] [Field F] [DecidableEq K] [DecidableEq F]
  (H : GVFHeight e K)

/-! ### Minimal extensions -/

/-- The subadditive heights on `F` that extend the height of finite subsets of `K`. -/
def extensions (f : K →+* F) : Set (Finset F → ℝ) :=
  {p | IsSubadditiveHeight e p ∧ ∀ S : Finset K, p (S.image f) = H.setHeight S}

variable {H} {f : K →+* F} {p : Finset F → ℝ}

omit [DecidableEq K] in
/-- If there is a subadditive height on `F` that extends the height of `K`, then there is a minimal
one, by Zorn's lemma. -/
theorem exists_minimal (hp : p ∈ H.extensions f) : ∃ q, Minimal (· ∈ H.extensions f) q := by
  refine (zorn_ge_nonempty₀ (H.extensions f) (fun c hc hchain y hy => ?_) p hp).imp
    fun _ => And.right
  let Q (S : Finset F) (t : ℝ) : Prop := ∃ q ∈ c, q S ≤ t
  have nonneg {S : Finset F} {t : ℝ} (h : Q S t) : 0 ≤ t :=
    let ⟨_, hq, h⟩ := h
    ((hc hq).1.nonneg S).trans h
  refine ⟨fun S => sInf {t | Q S t},
    ⟨.of_sInf (fun S => ⟨y S, y, hy, le_rfl⟩) nonneg ?_ ?_ ?_ ?_, fun S => ?_⟩,
    fun q hq S => csInf_le ⟨0, fun t ht => nonneg ht⟩ ⟨q, hq, le_rfl⟩⟩
  · rintro S T t h ⟨q, hq, ht⟩
    exact ⟨q, hq, ((hc hq).1.mono h).trans ht⟩
  · rintro S T s t ⟨q, hq, hs⟩ ⟨q', hq', ht⟩
    rcases hchain.total hq' hq with h | h
    · exact ⟨q, hq, ((hc hq).1.mul_le S T).trans (add_le_add hs ((h T).trans ht))⟩
    · exact ⟨q', hq', ((hc hq').1.mul_le S T).trans (add_le_add ((h S).trans hs) ht)⟩
  · rintro S t ⟨q, hq, ht⟩
    exact ⟨q, hq, ((hc hq).1.add_self_le S).trans (add_le_add_left ht e)⟩
  · exact fun a => ⟨y, hy, ((hc hy).1.singleton a).le⟩
  · have h : {t | Q (S.image f) t} = Set.Ici (H.setHeight S) := by
      ext t
      exact ⟨fun ⟨q, hq, h⟩ => ((hc hq).2 S).symm.le.trans h,
        fun h => ⟨y, hy, ((hc hy).2 S).le.trans h⟩⟩
    exact (congrArg sInf h).trans csInf_Ici

/-- A minimal extension satisfies `p (S ^ k) = k * p S`. -/
theorem pow_eq_of_minimal (hp : Minimal (· ∈ H.extensions f) p) (S : Finset F) (k : ℕ) :
    p (S ^ k) = k * p S := by
  obtain ⟨hp1, hp2⟩ := hp.prop
  let Q (S : Finset F) (t : ℝ) : Prop := ∃ k : ℕ, 0 < k ∧ p (S ^ k) ≤ k * t
  have hQ (S : Finset F) : Q S (p S) := ⟨1, one_pos, by simp⟩
  have nonneg {S : Finset F} {t : ℝ} (h : Q S t) : 0 ≤ t := by
    obtain ⟨k, hk, h⟩ := h
    exact nonneg_of_mul_nonneg_right ((hp1.nonneg _).trans h) (Nat.cast_pos.2 hk)
  have h1 : IsSubadditiveHeight e fun S => sInf {t | Q S t} := by
    refine .of_sInf (fun S => ⟨_, hQ S⟩) nonneg ?_ ?_ ?_ ?_
    · rintro S T t h ⟨k, hk, ht⟩
      exact ⟨k, hk, (hp1.mono (Finset.pow_subset_pow_left h)).trans ht⟩
    · rintro S T s t ⟨k, hk, hs⟩ ⟨l, hl, ht⟩
      refine ⟨k * l, Nat.mul_pos hk hl, ?_⟩
      have h1 := hp1.pow_le (S ^ k) l
      have h2 := hp1.pow_le (T ^ l) k
      have h3 := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) l)
      have h4 := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) k)
      rw [← pow_mul] at h1
      rw [← pow_mul, mul_comm l k] at h2
      rw [mul_pow]
      push_cast
      linarith [hp1.mul_le (S ^ (k * l)) (T ^ (k * l))]
    · rintro S t ⟨k, hk, ht⟩
      refine ⟨k, hk, ?_⟩
      linarith [hp1.mono (add_self_pow_subset S k), hp1.sums_le (S ^ k) k]
    · exact fun c => ⟨1, one_pos, by simp [hp1.singleton]⟩
  have h2 : (fun S => sInf {t | Q S t}) ∈ H.extensions f := by
    refine ⟨h1, fun A => ?_⟩
    have h : {t | Q (A.image f) t} = Set.Ici (H.setHeight A) := by
      ext t
      refine ⟨fun ⟨k, hk, h⟩ => ?_, fun h => ⟨1, one_pos, by simpa [hp2] using h⟩⟩
      rw [← Finset.image_pow, hp2, H.setHeight_pow] at h
      exact le_of_mul_le_mul_left h (Nat.cast_pos.2 hk)
    exact (congrArg sInf h).trans csInf_Ici
  have h3 : p S ≤ sInf {t | Q S t} :=
    hp.le_of_le h2 (fun S => csInf_le ⟨0, fun t ht => nonneg ht⟩ (hQ S)) S
  obtain rfl | hk := k.eq_zero_or_pos
  · rw [pow_zero, ← Finset.singleton_one, hp1.singleton, Nat.cast_zero, zero_mul]
  · have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
    refine le_antisymm (hp1.pow_le S k) ?_
    rw [← le_div_iff₀' hk']
    exact h3.trans (csInf_le ⟨0, fun t ht => nonneg ht⟩ ⟨k, hk, by field_simp; rfl⟩)

/-- A minimal extension is additive for the products of sets with elements different from `0`. -/
theorem mul_eq_of_minimal (hp : Minimal (· ∈ H.extensions f) p) (S T : Finset F)
    (hS : ∃ a ∈ S, a ≠ 0) (hT : ∃ a ∈ T, a ≠ 0) : p (S * T) = p S + p T := by
  obtain ⟨hp1, hp2⟩ := hp.prop
  -- This is true for `T` if `p (A * T ^ k)` has the expected value for all subsets `A` of `K`.
  have key {T : Finset F} (h : ∀ A : Finset K, (∃ a ∈ A, a ≠ 0) → ∀ k : ℕ,
      p (A.image f * T ^ k) = H.setHeight A + k * p T) {S : Finset F} (hS : ∃ a ∈ S, a ≠ 0) :
      p (S * T) = p S + p T := by
    let Q (S : Finset F) (t : ℝ) : Prop := 0 ≤ t ∧ ∃ k : ℕ, p (S * T ^ k) ≤ t + k * p T
    have hb (S : Finset F) : BddBelow {t | Q S t} := ⟨0, fun t ht => ht.1⟩
    have hQ (S : Finset F) : Q S (p S) := ⟨hp1.nonneg S, 0, by simp⟩
    have h1 : IsSubadditiveHeight e fun S => sInf {t | Q S t} := by
      refine .of_sInf (fun S => ⟨_, hQ S⟩) (fun h => h.1) ?_ ?_ ?_ ?_
      · rintro S S' t h ⟨ht, k, hk⟩
        exact ⟨ht, k, (hp1.mono (Finset.mul_subset_mul_right h)).trans hk⟩
      · rintro S S' s t ⟨hs, k, hk⟩ ⟨ht, l, hl⟩
        refine ⟨add_nonneg hs ht, k + l, ?_⟩
        rw [pow_add, mul_mul_mul_comm]
        push_cast
        linarith [hp1.mul_le (S * T ^ k) (S' * T ^ l)]
      · rintro S t ⟨ht, k, hk⟩
        refine ⟨add_nonneg ht hp1.error_nonneg, k, ?_⟩
        linarith [hp1.mono (Finset.add_mul_subset S S (T ^ k)), hp1.add_self_le (S * T ^ k)]
      · exact fun c => ⟨le_rfl, 0, by simp [hp1.singleton]⟩
    have h2 : (fun S => sInf {t | Q S t}) ∈ H.extensions f := by
      refine ⟨h1, fun A => le_antisymm (csInf_le (hb _) (hp2 A ▸ hQ _)) (le_csInf ⟨_, hQ _⟩ ?_)⟩
      rintro t ⟨ht, k, hk⟩
      by_cases hA : ∃ a ∈ A, a ≠ 0
      · rw [h A hA] at hk
        linarith
      · push Not at hA
        rwa [H.isSubadditiveHeight.eq_zero hA]
    have h3 : p S ≤ sInf {t | Q S t} := hp.le_of_le h2 (fun S => csInf_le (hb S) (hQ S)) S
    refine le_antisymm (hp1.mul_le S T) ?_
    rw [← le_sub_iff_add_le]
    exact h3.trans (csInf_le (hb S) ⟨sub_nonneg.2 (hp1.le_mul hS T), 1, by simp⟩)
  -- So it is true if `T` is a subset of `K`, and with this result it is true for all `T`.
  have h1 {A : Finset K} (hA : ∃ a ∈ A, a ≠ 0) {S : Finset F} (hS : ∃ a ∈ S, a ≠ 0) :
      p (S * A.image f) = p S + p (A.image f) := by
    refine key (fun B hB k => ?_) hS
    rw [← Finset.image_pow, ← Finset.image_mul, hp2, hp2,
      H.setHeight_mul hB (exists_mem_pow_ne_zero hA k), H.setHeight_pow]
  refine key (fun A hA k => ?_) hS
  rw [mul_comm, h1 hA (exists_mem_pow_ne_zero hT k), hp2, pow_eq_of_minimal hp, add_comm]

/-! ### The existence of a subadditive extension -/

section Algebraic

variable (H) [Algebra K F]

/-- Let `A` and `B` be finite subsets of `K`, let `c ≠ 0` be an element of `F`, and let `W` be a
finite subset of `F` with an element different from `0`. If all elements of `A * W` are sums of
`2 ^ r` elements of `c * B * W`, then the height of `A` is at most the height of `B` plus
`r * e`. -/
theorem setHeight_le_of_subset_sums {A B : Finset K} {W : Finset F} {c : F} {r : ℕ} (hc : c ≠ 0)
    (hW : ∃ w ∈ W, w ≠ 0) (h : A.image (algebraMap K F) * W ⊆
      sums r ({c} * B.image (algebraMap K F) * W)) :
    H.setHeight A ≤ H.setHeight B + r * e := by
  obtain ⟨w₀, hw₀, hw₀'⟩ := hW
  let b := Module.Basis.ofVectorSpace K F
  -- The set `L` contains all coordinates of the elements of `W`.
  let L : Finset K := insert 0 (W.biUnion fun w => (b.repr w).support.image (b.repr w))
  have hL (i) {w : F} (hw : w ∈ W) : b.repr w i ∈ L := by
    by_cases h0 : b.repr w i = 0
    · rw [h0]
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2
        ⟨w, hw, Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.2 h0)⟩)
  have key (k : ℕ) : k * H.setHeight A ≤ k * (H.setHeight B + r * e) + H.setHeight L := by
    have hck : c ^ k ≠ 0 := pow_ne_zero k hc
    obtain ⟨i, hi⟩ : ∃ i, b.repr ((c ^ k)⁻¹ * w₀) i ≠ 0 := by
      by_contra! h0
      exact mul_ne_zero (inv_ne_zero hck) hw₀' (b.repr.map_eq_zero_iff.1 (Finsupp.ext h0))
    -- We apply the linear form `g` to the `k`-th power of the hypothesis.
    let g : F →ₗ[K] K := (b.coord i).comp (LinearMap.mulLeft K (c ^ k)⁻¹)
    have hg (a : K) (x : F) : g (algebraMap K F a * x) = a * g x := by
      rw [← Algebra.smul_def, map_smul, smul_eq_mul]
    have h1 : {g w₀} * A ^ k ⊆ sums (r * k) (B ^ k * L) := by
      have h2 := Finset.image_subset_image (f := (g : F →+ K)) (pow_mul_subset_sums h k)
      rw [image_sums, mul_pow, Finset.singleton_pow, ← Finset.image_pow, ← Finset.image_pow] at h2
      intro x hx
      obtain ⟨_, hz, a, ha, rfl⟩ := Finset.mem_mul.1 hx
      rw [Finset.mem_singleton.1 hz, mul_comm (g w₀), ← hg]
      refine sums_mono _ (fun y hy => ?_) (h2 (Finset.mem_image_of_mem _
        (Finset.mul_mem_mul (Finset.mem_image_of_mem _ ha) hw₀)))
      simp only [Finset.mem_image, Finset.mem_mul, Finset.mem_singleton] at hy
      obtain ⟨_, ⟨_, ⟨_, rfl, _, ⟨u, hu, rfl⟩, rfl⟩, w, hw, rfl⟩, rfl⟩ := hy
      refine Finset.mem_mul.2 ⟨u, hu, b.repr w i, hL i hw, ?_⟩
      rw [mul_assoc, mul_left_comm]
      exact Eq.trans (by simp [g, hck]) (hg u _).symm
    have h2 := H.isSubadditiveHeight.mono h1
    rw [H.isSubadditiveHeight.singleton_mul (show g w₀ ≠ 0 from hi), H.setHeight_pow] at h2
    have h3 := H.isSubadditiveHeight.sums_le (B ^ k * L) (r * k)
    have h4 := H.isSubadditiveHeight.mul_le (B ^ k) L
    rw [H.setHeight_pow] at h4
    push_cast at h3
    linarith
  by_contra! hlt
  obtain ⟨k, hk⟩ := exists_nat_gt (H.setHeight L / (H.setHeight A - (H.setHeight B + r * e)))
  rw [div_lt_iff₀ (sub_pos.2 hlt)] at hk
  linarith [key k]

omit [DecidableEq K] in
/-- If `0 ∈ B`, then the set of all sums of `2 ^ r` elements of `B * W` grows with `r` and `B`. -/
theorem sums_image_mul_subset {W : Finset F} (hW : W.Nonempty) {r s : ℕ} (hrs : r ≤ s)
    {B C : Finset K} (hB : 0 ∈ B) (hBC : B ⊆ C) :
    sums r (B.image (algebraMap K F) * W) ⊆ sums s (C.image (algebraMap K F) * W) := by
  obtain ⟨w, hw⟩ := hW
  exact (sums_mono_left hrs (Finset.mem_mul.2
    ⟨0, Finset.mem_image.2 ⟨0, hB, map_zero _⟩, w, hw, zero_mul w⟩)).trans
      (sums_mono s (Finset.mul_subset_mul_right (Finset.image_subset_image hBC)))

/-- Every element of the linear span of `W` is a sum of `2 ^ r` elements of `B * W`, for some `r`
and some finite subset `B` of `K`. -/
theorem exists_mem_sums_of_mem_span {W : Finset F} (hW : W.Nonempty) {x : F}
    (hx : x ∈ Submodule.span K (W : Set F)) :
    ∃ (r : ℕ) (B : Finset K), 0 ∈ B ∧ x ∈ sums r (B.image (algebraMap K F) * W) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    exact ⟨0, {0, 1}, by simp, Finset.mem_mul.2
      ⟨1, Finset.mem_image.2 ⟨1, by simp, map_one _⟩, x, hx, one_mul x⟩⟩
  | zero =>
    obtain ⟨w, hw⟩ := hW
    exact ⟨0, {0}, by simp, Finset.mem_mul.2
      ⟨0, Finset.mem_image.2 ⟨0, by simp, map_zero _⟩, w, hw, zero_mul w⟩⟩
  | add x y _ _ hx hy =>
    obtain ⟨r, B, hB, hx⟩ := hx
    obtain ⟨s, C, hC, hy⟩ := hy
    refine ⟨max r s + 1, B ∪ C, Finset.mem_union_left _ hB, ?_⟩
    rw [sums_succ]
    exact Finset.add_mem_add
      (sums_image_mul_subset hW (le_max_left r s) hB Finset.subset_union_left hx)
      (sums_image_mul_subset hW (le_max_right r s) hC Finset.subset_union_right hy)
  | smul a x _ hx =>
    obtain ⟨r, B, hB, hx⟩ := hx
    refine ⟨r, {a} * B, Finset.mem_mul.2 ⟨a, by simp, 0, hB, mul_zero a⟩, ?_⟩
    rw [Finset.image_mul, Finset.image_singleton, mul_assoc, Algebra.smul_def]
    exact mul_sums_subset _ _ _ (Finset.mul_mem_mul (Finset.mem_singleton_self _) hx)

/-- Let `F` be algebraic over `K`. For every finite subset `S` of `F` there are finite subsets `B`
of `K` and `W` of `F` such that all elements of `S * W` are sums of `2 ^ r` elements of `B * W`. For
`W` we take a set that spans the finite extension of `K` generated by `S`. -/
theorem exists_subset_sums [Algebra.IsAlgebraic K F] (S : Finset F) :
    ∃ (r : ℕ) (B : Finset K) (W : Finset F), (∃ w ∈ W, w ≠ 0) ∧
      S * W ⊆ sums r (B.image (algebraMap K F) * W) := by
  obtain ⟨W, hW⟩ := fg_adjoin_of_finite (R := K) S.finite_toSet
    fun x _ => Algebra.IsIntegral.isIntegral x
  have hW0 : ∃ w ∈ W, w ≠ 0 := by
    by_contra! h
    have h1 : (1 : F) ∈ Submodule.span K (W : Set F) := by
      rw [hW]
      exact one_mem (Algebra.adjoin K (S : Set F))
    rw [Submodule.span_eq_bot.2 h, Submodule.mem_bot] at h1
    exact one_ne_zero h1
  have hW1 : W.Nonempty := hW0.imp fun _ h => h.1
  have hSW (x : F) (hx : x ∈ S * W) : x ∈ Submodule.span K (W : Set F) := by
    obtain ⟨s, hs, w, hw, rfl⟩ := Finset.mem_mul.1 hx
    have hw' : w ∈ Subalgebra.toSubmodule (Algebra.adjoin K (S : Set F)) :=
      hW ▸ Submodule.subset_span hw
    rw [hW]
    exact (Algebra.adjoin K (S : Set F)).mul_mem (Algebra.subset_adjoin hs) hw'
  choose! r B hB hx using fun x hx => exists_mem_sums_of_mem_span hW1 (hSW x hx)
  exact ⟨(S * W).sup r, (S * W).biUnion B, W, hW0, fun x hxS => sums_image_mul_subset hW1
    (Finset.le_sup hxS) (hB x hxS) (Finset.subset_biUnion_of_mem B hxS) (hx x hxS)⟩

/-- If `F` is algebraic over `K`, then there is a subadditive height on `F` that extends the height
of the finite subsets of `K`. -/
theorem extensions_nonempty [Algebra.IsAlgebraic K F] :
    (H.extensions (algebraMap K F)).Nonempty := by
  let Q (S : Finset F) (t : ℝ) : Prop := ∃ (r : ℕ) (B : Finset K) (c : F) (W : Finset F), c ≠ 0 ∧
    (∃ w ∈ W, w ≠ 0) ∧ S * W ⊆ sums r ({c} * B.image (algebraMap K F) * W) ∧
      H.setHeight B + r * e ≤ t
  have nonneg {S : Finset F} {t : ℝ} (h : Q S t) : 0 ≤ t :=
    let ⟨r, B, _, _, _, _, _, h⟩ := h
    (add_nonneg (H.isSubadditiveHeight.nonneg B) (mul_nonneg r.cast_nonneg H.error_nonneg)).trans h
  have hQ (A : Finset K) : Q (A.image (algebraMap K F)) (H.setHeight A) :=
    ⟨0, A, 1, {1}, one_ne_zero, ⟨1, by simp, one_ne_zero⟩,
      by rw [sums_zero, Finset.singleton_one, one_mul], by simp⟩
  refine ⟨fun S => sInf {t | Q S t}, .of_sInf (fun S => ?_) nonneg ?_ ?_ ?_ (fun c => ?_),
    fun A => le_antisymm (csInf_le ⟨0, fun t ht => nonneg ht⟩ (hQ A)) (le_csInf ⟨_, hQ A⟩ ?_)⟩
  · obtain ⟨r, B, W, hW, h⟩ := exists_subset_sums (K := K) S
    exact ⟨_, r, B, 1, W, one_ne_zero, hW, by rwa [Finset.singleton_one, one_mul], le_rfl⟩
  · rintro S T t h ⟨r, B, c, W, hc, hW, h', ht⟩
    exact ⟨r, B, c, W, hc, hW, (Finset.mul_subset_mul_right h).trans h', ht⟩
  · rintro S S' s t ⟨r, B, c, W, hc, ⟨w, hw, hw0⟩, h, hs⟩
      ⟨r', B', c', W', hc', ⟨w', hw', hw0'⟩, h', ht⟩
    refine ⟨r + r', B * B', c * c', W * W', mul_ne_zero hc hc',
      ⟨w * w', Finset.mul_mem_mul hw hw', mul_ne_zero hw0 hw0'⟩, ?_, ?_⟩
    · rw [mul_mul_mul_comm]
      refine (Finset.mul_subset_mul h h').trans ((sums_mul_sums_subset _ _ _ _).trans_eq ?_)
      rw [← Finset.singleton_mul_singleton, Finset.image_mul]
      congr 1
      ac_rfl
    · push_cast
      linarith [H.isSubadditiveHeight.mul_le B B']
  · rintro S t ⟨r, B, c, W, hc, hW, h, ht⟩
    refine ⟨r + 1, B, c, W, hc, hW, ?_, by push_cast; linarith⟩
    rw [sums_succ]
    exact (Finset.add_mul_subset S S W).trans (Finset.add_subset_add h h)
  · by_cases hc : c = 0
    · have h := hQ {0}
      rwa [Finset.image_singleton, map_zero, H.isSubadditiveHeight.singleton, ← hc] at h
    · exact ⟨0, {1}, c, {1}, hc, ⟨1, by simp, one_ne_zero⟩, by simp,
        by simp [H.isSubadditiveHeight.singleton]⟩
  · rintro t ⟨r, B, c, W, hc, hW, h, ht⟩
    exact (H.setHeight_le_of_subset_sums hc hW h).trans ht

end Algebraic

end Finset

/-! ### Extension of global heights -/

variable {K : Type w} [Field K]

/-- Every global height on a field `K` extends to every algebraic extension `F` of `K`, with the
same Archimedean error; compare [BDHS, Proposition 10.5]. -/
theorem exists_extension {F : Type w'} [Field F] [Algebra K F] [Algebra.IsAlgebraic K F] {e : ℝ}
    (H : GVFHeight e K) : ∃ H' : GVFHeight e F, ∀ {n : ℕ} (x : Fin n → K),
      H'.toFun (algebraMap K F ∘ x) = H.toFun x := by
  classical
  obtain ⟨p₀, hp₀⟩ := H.extensions_nonempty (F := F)
  obtain ⟨p, hp⟩ := exists_minimal hp₀
  refine ⟨hp.prop.1.toGVFHeight (mul_eq_of_minimal hp), fun {n} x => ?_⟩
  by_cases hx : x = 0
  · rw [hx, show algebraMap K F ∘ (0 : Fin n → K) = 0 from funext fun _ => map_zero _, toFun_zero,
      toFun_zero]
  · have hx' : algebraMap K F ∘ x ≠ 0 := fun h => hx (funext fun i => by simpa using congrFun h i)
    rw [IsSubadditiveHeight.toGVFHeight_toFun _ _ hx', ← Finset.image_image, hp.prop.2,
      H.setHeight_image hx]

/-- Every global height on a field extends to the algebraic closure, with the same Archimedean
error [BDHS, Proposition 10.5]. -/
theorem exists_algebraicClosure {e : ℝ} (H : GVFHeight e K) :
    ∃ H' : GVFHeight e (AlgebraicClosure K), ∀ {n : ℕ} (x : Fin n → K),
      H'.toFun (algebraMap K (AlgebraicClosure K) ∘ x) = H.toFun x :=
  H.exists_extension

end P0102.GVFHeight
