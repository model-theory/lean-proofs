module

public import Formalized.Common.GenericJets.LeftEnd
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Infinitely close hyperreal numbers

Elementary rules for the relation `Near S x y` (the distance of `x` and `y` is smaller than all
positive elements of the subfield `S` of `ℝ*`), and the fact that the values of a polynomial in the
coordinates of points at two infinitely close places are infinitely close, if the second place is in
`S` and not at a left end point. The reason is that the functions `f j` and all their derivatives
satisfy a Lipschitz condition on the interval `[a j + c, b j]` for every `c > 0`, with a constant
that is at most a multiple of a power of `1 / c`.
-/

@[expose] public section

open Set

namespace GenericJets

variable {S : Subfield ℝ*} {x y z x' y' : ℝ*}

theorem Near.refl (S : Subfield ℝ*) (x : ℝ*) : Near S x x := fun δ _ hδ => by
  rwa [sub_self, abs_zero]

theorem Near.symm (h : Near S x y) : Near S y x := fun δ hδS hδ => by
  rw [abs_sub_comm]
  exact h δ hδS hδ

theorem Near.trans (h : Near S x y) (h' : Near S y z) : Near S x z := fun δ hδS hδ => by
  have h2 : δ / 2 ∈ S := S.div_mem hδS (ofNat_mem S 2)
  linarith [abs_sub_le x y z, h _ h2 (half_pos hδ), h' _ h2 (half_pos hδ)]

theorem Near.mono {T : Subfield ℝ*} (h : Near S x y) (hT : T ≤ S) : Near T x y :=
  fun δ hδT hδ => h δ (hT hδT) hδ

theorem Near.sub (h : Near S x y) (h' : Near S x' y') : Near S (x - x') (y - y') :=
  fun δ hδS hδ => by
    have h2 : δ / 2 ∈ S := S.div_mem hδS (ofNat_mem S 2)
    rw [sub_sub_sub_comm]
    linarith [abs_sub (x - y) (x' - y'), h _ h2 (half_pos hδ), h' _ h2 (half_pos hδ)]

/-- Two elements of `S` that are infinitely close are equal. -/
theorem Near.eq (h : Near S x y) (hx : x ∈ S) (hy : y ∈ S) : x = y := by
  by_contra hne
  exact lt_irrefl _ (h |x - y| (abs_mem_iff.2 (S.sub_mem hx hy)) (abs_pos.2 (sub_ne_zero.2 hne)))

/-- If `y ∈ S` is infinitely close to the positive number `x`, then `0 ≤ y`. -/
theorem Near.nonneg (h : Near S x y) (hy : y ∈ S) (hx : 0 < x) : 0 ≤ y := by
  by_contra! h0
  linarith [le_abs_self (x - y), h (-y) (S.neg_mem hy) (neg_pos.2 h0)]

/-- One positive infinitely small number has an order of magnitude that is independent. -/
theorem Near.magIndep {b : ℝ*} (hb : 0 < b) (h : Near S b 0) : MagIndep S fun _ : Fin 1 => b := by
  have h1 : ∀ δ ∈ S, 0 < δ → b < δ := fun δ hδS hδ => by
    simpa [abs_of_pos hb] using h δ hδS hδ
  have h2 : ∀ n : ℤ, 0 < n → ∀ H ∈ S, 0 < H → b ^ n < H⁻¹ := fun n hn H hHS hH => by
    refine lt_of_le_of_lt ?_ (h1 H⁻¹ (S.inv_mem hHS) (inv_pos.2 hH))
    simpa using zpow_le_zpow_right_of_le_one₀ hb (h1 1 S.one_mem one_pos).le hn
  refine ⟨fun _ => hb, fun k hk H hHS hH ⟨h3, h4⟩ => ?_⟩
  rw [Fin.prod_univ_one] at h3 h4
  have h5 : k 0 ≠ 0 := fun h0 => hk (funext fun i => by rw [Subsingleton.elim i 0, h0]; rfl)
  rcases h5.lt_or_gt with h6 | h6
  · have h7 := h2 (-k 0) (by omega) H hHS hH
    rw [zpow_neg] at h7
    exact h7.not_ge (inv_anti₀ (zpow_pos hb _) h4)
  · exact (h2 _ h6 H hHS hH).not_ge h3

/-- A polynomial satisfies a Lipschitz condition near a given point `x₀`: if the distance of `x v`
and `x₀ v` is at most `B v * δ` for all `v`, where `δ ≤ 1`, then the distance of the values at `x`
and `x₀` is at most `C * δ`. If the coefficients and the numbers `x₀ v` and `B v` are in the
subfield `S`, then there is such a constant `C` in `S`. -/
theorem exists_lipschitz_eval₂ {σ k K : Type*} [CommRing k] [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {S : Subfield K} (φ : k →+* K) {x₀ : σ → K} (hx₀ : ∀ v, x₀ v ∈ S)
    {B : σ → K} (hB : ∀ v, B v ∈ S) (hB0 : ∀ v, 0 ≤ B v) (G : MvPolynomial σ k)
    (hG : ∀ m, φ (G.coeff m) ∈ S) : ∃ C ∈ S, 0 ≤ C ∧
      ∀ δ ≤ 1, ∀ x : σ → K, (∀ v, |x v - x₀ v| ≤ B v * δ) →
        |G.eval₂ φ x - G.eval₂ φ x₀| ≤ C * δ := by
  obtain ⟨G, rfl⟩ : G ∈ range (MvPolynomial.map (S.toSubring.comap φ).subtype) := by
    refine MvPolynomial.mem_range_map_iff_coeffs_subset.2 fun a ha => ?_
    obtain ⟨m, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 ha
    exact ⟨⟨_, hG m⟩, rfl⟩
  simp only [MvPolynomial.eval₂_map]
  clear hG
  induction G using MvPolynomial.induction_on with
  | C a => exact ⟨0, S.zero_mem, le_rfl, fun δ _ x _ => by simp⟩
  | add p p' hp hp' =>
    obtain ⟨C, hC, hC0, h⟩ := hp
    obtain ⟨C', hC', hC0', h'⟩ := hp'
    refine ⟨C + C', S.add_mem hC hC', add_nonneg hC0 hC0', fun δ hδ x hx => ?_⟩
    rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_add, add_sub_add_comm, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h δ hδ x hx) (h' δ hδ x hx))
  | mul_X p v hp =>
    obtain ⟨C, hC, hC0, h⟩ := hp
    have h0 : p.eval₂ (φ.comp (S.toSubring.comap φ).subtype) x₀ ∈ S :=
      MvPolynomial.eval₂_mem (fun m _ => (p.coeff m).2) hx₀
    refine ⟨C * (|x₀ v| + B v) + |p.eval₂ (φ.comp (S.toSubring.comap φ).subtype) x₀| * B v,
      S.add_mem (S.mul_mem hC (S.add_mem (abs_mem_iff.2 (hx₀ v)) (hB v)))
        (S.mul_mem (abs_mem_iff.2 h0) (hB v)), by have := hB0 v; positivity, fun δ hδ x hx => ?_⟩
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.eval₂_X]
    have h1 := h δ hδ x hx
    have h2 : |x v| ≤ |x₀ v| + B v := by
      linarith [abs_sub_abs_le_abs_sub (x v) (x₀ v), hx v,
        mul_le_of_le_one_right (hB0 v) hδ]
    generalize p.eval₂ _ x = a at h1 ⊢
    generalize p.eval₂ _ x₀ = a₀ at h1 ⊢
    calc |a * x v - a₀ * x₀ v| = |(a - a₀) * x v + a₀ * (x v - x₀ v)| := by ring_nf
      _ ≤ |a - a₀| * |x v| + |a₀| * |x v - x₀ v| := by
        rw [← abs_mul, ← abs_mul]
        exact abs_add_le _ _
      _ ≤ C * δ * (|x₀ v| + B v) + |a₀| * (B v * δ) :=
        add_le_add (mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1))
          (mul_le_mul_of_nonneg_left (hx v) (abs_nonneg _))
      _ = _ := by ring

variable {J : Type} (D : JetData J)

/-- The growth of the functions at the left end point of their interval, for hyperreal numbers. -/
theorem exists_abs_F_le (j : J) (i : ℕ) : ∃ C N : ℕ, ∀ z ∈ D.I j, (D.a j : ℝ*) < z →
    |D.F j i z| ≤ C * (z - D.a j)⁻¹ ^ N := by
  obtain ⟨C, N, h⟩ := (D.hasLeftExpansion j).exists_bound (by exact_mod_cast D.a_lt_b j)
    (D.hasDerivWithinAt j) i
  refine ⟨C, N, fun z hz haz => ?_⟩
  obtain ⟨u, rfl⟩ := Hyperreal.ofSeq_surjective z
  rw [D.ofSeq_mem_I] at hz
  rw [ratCast_eq_ofSeq, Hyperreal.ofSeq_lt_ofSeq] at haz
  have h1 : |D.F j i (Hyperreal.ofSeq u)| = Hyperreal.ofSeq fun m => |D.f j i (u m)| :=
    Filter.Germ.abs_def _
  have h2 : (C : ℝ*) * (Hyperreal.ofSeq u - D.a j)⁻¹ ^ N =
      Hyperreal.ofSeq fun m => (C : ℝ) * (u m - D.a j)⁻¹ ^ N := by
    rw [ratCast_eq_ofSeq]; rfl
  rw [h1, h2]
  exact Hyperreal.ofSeq_le_ofSeq.2 ((hz.and haz).mono fun m hm => h _ ⟨hm.2, hm.1.2⟩)

/-- The functions satisfy a Lipschitz condition on the interval `[a j + c, b j]`. The constant is a
multiple of a power of `1 / c`. -/
theorem exists_lipschitz (j : J) (i : ℕ) : ∃ C N : ℕ, ∀ c > 0, ∀ z ∈ D.I j, ∀ w ∈ D.I j,
    D.a j + c ≤ z → D.a j + c ≤ w → |D.F j i z - D.F j i w| ≤ C * c⁻¹ ^ N * |z - w| := by
  obtain ⟨C, N, h⟩ := (D.hasLeftExpansion j).exists_bound (by exact_mod_cast D.a_lt_b j)
    (D.hasDerivWithinAt j) (i + 1)
  have key : ∀ c > 0, ∀ z ∈ Icc (D.a j : ℝ) (D.b j), ∀ w ∈ Icc (D.a j : ℝ) (D.b j),
      D.a j + c ≤ z → D.a j + c ≤ w → |D.f j i z - D.f j i w| ≤ C * c⁻¹ ^ N * |z - w| := by
    intro c hc z hz w hw hz' hw'
    have hsub : Icc (D.a j + c : ℝ) (D.b j) ⊆ Icc (D.a j : ℝ) (D.b j) :=
      Icc_subset_Icc_left (by linarith)
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := D.f j (i + 1))
      (s := Icc (D.a j + c : ℝ) (D.b j)) (fun x hx => (D.hasDerivWithinAt j i x
        ⟨by linarith [hx.1], hx.2⟩).mono hsub) (fun x hx => ?_) (convex_Icc _ _) ⟨hw', hw.2⟩
        ⟨hz', hz.2⟩
    refine (h x ⟨by linarith [hx.1], hx.2⟩).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg C))
    refine pow_le_pow_left₀ (inv_nonneg.2 (by linarith [hx.1])) (inv_anti₀ hc ?_) N
    linarith [hx.1]
  refine ⟨C, N, fun c hc z hz w hw hz' hw' => ?_⟩
  obtain ⟨u, rfl⟩ := Hyperreal.ofSeq_surjective z
  obtain ⟨v, rfl⟩ := Hyperreal.ofSeq_surjective w
  obtain ⟨d, rfl⟩ := Hyperreal.ofSeq_surjective c
  rw [D.ofSeq_mem_I] at hz hw
  have h0 : (D.a j : ℝ*) + Hyperreal.ofSeq d = Hyperreal.ofSeq fun m => (D.a j : ℝ) + d m := by
    rw [ratCast_eq_ofSeq]; rfl
  rw [h0, Hyperreal.ofSeq_le_ofSeq] at hz' hw'
  have hc' : ∀ᶠ m in Filter.hyperfilter ℕ, 0 < d m := Hyperreal.ofSeq_lt_ofSeq.1 hc
  have h1 (s t : ℕ → ℝ) : |Hyperreal.ofSeq s - Hyperreal.ofSeq t| =
    Hyperreal.ofSeq fun m => |s m - t m| := Filter.Germ.abs_def _
  have h2 : (C : ℝ*) * (Hyperreal.ofSeq d)⁻¹ ^ N * (Hyperreal.ofSeq fun m => |u m - v m|) =
      Hyperreal.ofSeq fun m => (C : ℝ) * (d m)⁻¹ ^ N * |u m - v m| := rfl
  rw [JetData.F, star_ofSeq, star_ofSeq, h1, h1, h2]
  refine Hyperreal.ofSeq_le_ofSeq.2 ?_
  filter_upwards [hz, hw, hz', hw', hc'] with m h1 h2 h3 h4 h5
  exact key _ h5 _ h1 _ h2 h3 h4

/-- Finitely many elements of `S` that are larger than the left end points of their intervals have a
common distance `c ∈ S` from these end points. -/
private theorem exists_common_distance {n : ℕ} {idx : Fin n → J} {q₀ : Fin n → ℝ*}
    (hq₀ : ∀ l, q₀ l ∈ S) (ha : ∀ l, (D.a (idx l) : ℝ*) < q₀ l) :
    ∃ c ∈ S, 0 < c ∧ ∀ l, D.a (idx l) + c + c ≤ q₀ l := by
  have h0 (l) : 0 < 2 * (q₀ l - D.a (idx l))⁻¹ := by
    have := sub_pos.2 (ha l)
    positivity
  have hS (l) : 2 * (q₀ l - D.a (idx l))⁻¹ ∈ S :=
    S.mul_mem (ofNat_mem S 2) (S.inv_mem (S.sub_mem (hq₀ l) (SubfieldClass.ratCast_mem S _)))
  have h1 : 0 ≤ ∑ l, 2 * (q₀ l - D.a (idx l))⁻¹ := Finset.sum_nonneg fun l _ => (h0 l).le
  refine ⟨(1 + ∑ l, 2 * (q₀ l - D.a (idx l))⁻¹)⁻¹,
    S.inv_mem (S.add_mem S.one_mem (S.sum_mem fun l _ => hS l)), by positivity, fun l => ?_⟩
  have h2 := Finset.single_le_sum (fun l _ => (h0 l).le) (Finset.mem_univ l)
  have h3 := sub_pos.2 (ha l)
  have h4 : (1 + ∑ l, 2 * (q₀ l - D.a (idx l))⁻¹)⁻¹ ≤ (q₀ l - D.a (idx l)) / 2 := by
    rw [inv_le_comm₀ (by positivity) (by positivity), inv_div, div_eq_mul_inv]
    linarith
  linarith

/-- The coordinates of points satisfy a Lipschitz condition near given points `q₀ l` of `S` that are
not at a left end point, with constants in `S`. -/
private theorem exists_lipschitz_jval {n : ℕ} {idx : Fin n → J} {q₀ : Fin n → ℝ*}
    (hq₀ : ∀ l, q₀ l ∈ S) (hI₀ : ∀ l, q₀ l ∈ Ioc (D.a (idx l) : ℝ*) (D.b (idx l))) :
    ∃ c ∈ S, 0 < c ∧ ∃ B : JVar n → ℝ*, (∀ v, B v ∈ S) ∧ (∀ v, 0 ≤ B v) ∧
      ∀ δ ≤ c, ∀ (X X₀ : ℝ*) (q : Fin n → ℝ*), |X - X₀| ≤ δ → (∀ l, |q l - q₀ l| ≤ δ) →
      (∀ l, q l ∈ D.I (idx l)) →
      ∀ v, |jval D.F idx X q v - jval D.F idx X₀ q₀ v| ≤ B v * δ := by
  obtain ⟨c, hcS, hc, hca⟩ := exists_common_distance D hq₀ fun l => (hI₀ l).1
  choose C N hCN using exists_lipschitz D
  let B : JVar n → ℝ*
    | none => 1
    | some (_, 0) => 1
    | some (l, i + 1) => C (idx l) i * c⁻¹ ^ N (idx l) i
  refine ⟨c, hcS, hc, B, ?_, ?_, fun δ hδ X X₀ q hX hq hI v => ?_⟩
  · rintro (_ | ⟨l, _ | i⟩)
    exacts [S.one_mem, S.one_mem, S.mul_mem (natCast_mem S _) (S.pow_mem (S.inv_mem hcS) _)]
  · rintro (_ | ⟨l, _ | i⟩)
    exacts [zero_le_one, zero_le_one, by positivity]
  match v with
  | none => simpa [jval, B] using hX
  | some (l, 0) => simpa [jval, B] using hq l
  | some (l, i + 1) =>
    have h1 := hca l
    refine (hCN _ i c hc _ (hI l) _ (Ioc_subset_Icc_self (hI₀ l)) ?_ (by linarith)).trans
      (mul_le_mul_of_nonneg_left (hq l) (by positivity))
    linarith [(abs_le.1 (hq l)).1]

/-- If `S` is closed under the functions, then it contains all coordinates of its points. -/
private theorem jval_mem {n : ℕ} (idx : Fin n → J) (hS : ∀ j i, ∀ z ∈ S, D.F j i z ∈ S)
    {X : ℝ*} {q : Fin n → ℝ*} (hX : X ∈ S) (hq : ∀ l, q l ∈ S) : ∀ v, jval D.F idx X q v ∈ S
  | none => hX
  | some (l, 0) => hq l
  | some (l, _ + 1) => hS _ _ _ (hq l)

/-- Polynomials in the coordinates of points that are not at a left end point are continuous. If the
coefficients, the parameter `X₀` and the points `q₀ l` are in `S`, then for `δ` in `S` there is a
suitable `η` in `S`. -/
private theorem exists_modulus_jeval {k : Type*} [CommRing k] (φ : k →+* ℝ*) {n : ℕ}
    (idx : Fin n → J) (hS : ∀ j i, ∀ z ∈ S, D.F j i z ∈ S) {X₀ : ℝ*} {q₀ : Fin n → ℝ*}
    (hX₀ : X₀ ∈ S) (hq₀ : ∀ l, q₀ l ∈ S)
    (hI₀ : ∀ l, q₀ l ∈ Ioc (D.a (idx l) : ℝ*) (D.b (idx l)))
    (G : MvPolynomial (JVar n) k) (hG : ∀ m, φ (G.coeff m) ∈ S) {δ : ℝ*} (hδS : δ ∈ S)
    (hδ : 0 < δ) :
    ∃ η ∈ S, 0 < η ∧ ∀ (X : ℝ*) (q : Fin n → ℝ*), |X - X₀| < η → (∀ l, |q l - q₀ l| < η) →
      (∀ l, q l ∈ D.I (idx l)) → |jeval φ D.F idx X q G - jeval φ D.F idx X₀ q₀ G| < δ := by
  obtain ⟨c, hcS, hc, B, hBS, hB0, hB⟩ := exists_lipschitz_jval D hq₀ hI₀
  obtain ⟨C, hCS, hC0, hC⟩ :=
    exists_lipschitz_eval₂ φ (jval_mem D idx hS hX₀ hq₀) hBS hB0 G hG
  have h0 : 0 < C + δ + 1 := by linarith
  have h1 : 0 < δ / (C + δ + 1) := div_pos hδ h0
  refine ⟨min c (δ / (C + δ + 1)), ?_, lt_min hc h1, fun X q hX hq hI => ?_⟩
  · rcases min_choice c (δ / (C + δ + 1)) with h | h <;> rw [h]
    exacts [hcS, S.div_mem hδS (S.add_mem (S.add_mem hCS hδS) S.one_mem)]
  have h2 := min_le_right c (δ / (C + δ + 1))
  refine (hC _ (h2.trans ((div_le_one h0).2 (by linarith))) _
    (hB _ (min_le_left _ _) _ _ _ hX.le (fun l => (hq l).le) hI)).trans_lt ?_
  refine (mul_le_mul_of_nonneg_left h2 hC0).trans_lt ?_
  rw [← mul_div_assoc, div_lt_iff₀ h0]
  nlinarith [mul_pos hδ hδ]

/-- Values of polynomials in the coordinates of points with infinitely close parameters. Let `S` be
closed under the functions and contain the coefficients of `G`, the parameter `X'` and the points
`q' l`, which are not at a left end point. If `X` and the `q l` are infinitely close to `X'` and the
`q' l`, then the values of `G` are infinitely close, and the value for `X'` and `q'` is in `S`. -/
theorem near_jeval {k : Type*} [CommRing k] (φ : k →+* ℝ*) {n : ℕ} (idx : Fin n → J)
    (hS : ∀ j i, ∀ z ∈ S, D.F j i z ∈ S) {X X' : ℝ*} {q q' : Fin n → ℝ*} (hX : Near S X X')
    (hX' : X' ∈ S) (hq : ∀ l, Near S (q l) (q' l)) (hq' : ∀ l, q' l ∈ S)
    (hqI : ∀ l, q l ∈ D.I (idx l)) (hqI' : ∀ l, q' l ∈ Ioc (D.a (idx l) : ℝ*) (D.b (idx l)))
    (G : MvPolynomial (JVar n) k) (hG : ∀ m, φ (G.coeff m) ∈ S) :
    Near S (jeval φ D.F idx X q G) (jeval φ D.F idx X' q' G) ∧ jeval φ D.F idx X' q' G ∈ S := by
  refine ⟨fun δ hδS hδ => ?_, MvPolynomial.eval₂_mem (fun m _ => hG m) (jval_mem D idx hS hX' hq')⟩
  obtain ⟨η, hηS, hη, h⟩ := exists_modulus_jeval D φ idx hS hX' hq' hqI' G hG hδS hδ
  exact h X q (hX η hηS hη) (fun l => hq l η hηS hη) hqI

/-- Polynomials in the coordinates of points that are not at a left end point are continuous. -/
theorem continuous_jeval {k : Type*} [CommRing k] (φ : k →+* ℝ*) {n : ℕ} (idx : Fin n → J) {X : ℝ*}
    {q : Fin n → ℝ*} (hq : ∀ l, q l ∈ Ioc (D.a (idx l) : ℝ*) (D.b (idx l)))
    (G : MvPolynomial (JVar n) k) {δ : ℝ*} (hδ : 0 < δ) :
    ∃ η > 0, ∀ (X' : ℝ*) (q' : Fin n → ℝ*), |X' - X| < η → (∀ l, |q' l - q l| < η) →
      (∀ l, q' l ∈ D.I (idx l)) → |jeval φ D.F idx X' q' G - jeval φ D.F idx X q G| < δ := by
  have hT (x : ℝ*) : x ∈ (⊤ : Subfield ℝ*) := Subfield.mem_top x
  obtain ⟨η, -, hη, h⟩ := exists_modulus_jeval D φ idx (fun _ _ _ _ => hT _) (hT X)
    (fun l => hT (q l)) hq G (fun _ => hT _) (hT δ) hδ
  exact ⟨η, hη, h⟩

end GenericJets
