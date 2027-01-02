module

public import Formalized.P0025.Addition.Approximation
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# P0025: a copy of a tuple in the initial segment

Let `R` be the ring of differences of a model `M` of `PA⁻` with division with remainder, let `J` be
a nonstandard initial segment that satisfies induction, and let `I` be the convex subring of `R`
that belongs to `J`. The main result says that, as far as linear forms with small coefficients are
concerned, every tuple in `R` has a copy in `I` (`P0025.exists_copy`): for every `n` there is a
nonstandard `H` in `J` such that for all `b₁, …, bₙ` in `R` and all `D > 0` in `J` there are
`b'₁, …, b'ₙ` in `I` with `b'ᵢ ≡ bᵢ` modulo `D` such that `m₀ + m₁ b₁ + ⋯ + mₙ bₙ` and
`m₀ + m₁ b'₁ + ⋯ + mₙ b'ₙ` have the same sign for all `m₀, …, mₙ` with `|mᵢ| ≤ H`.

The proof is by induction on `n`. We may suppose that some `bᵢ` does not belong to `I`. Let `x` be
the largest absolute value of the `bᵢ`. By simultaneous approximation we can write
`s bᵢ = aᵢ x + eᵢ` with `s` and `aᵢ` in `I` such that `eᵢ` is small in comparison with `x`. We use
the induction hypothesis for the elements `eᵢ`, and we replace `x` by a sufficiently large element
of `I`.
-/

@[expose] public section

open FirstOrder

universe u

namespace P0025

open Question

variable {J : Type u} [PAMinus J] {M : Type u} [PAMinus M] {R : Type u} [CommRing R]
  [LinearOrder R] [IsStrictOrderedRing R] {f : M →+* R} {g : J →+* M}

/-- If `|E| < x`, then the sign of `A x + E` is the sign of `A`, provided that `A ≠ 0`. -/
theorem nonneg_iff_of_abs_lt (hf : IsRingOf f) {A x E : R} (hE : |E| < x) (hA : A ≠ 0) :
    0 ≤ A * x + E ↔ 0 < A := by
  have hx : 0 < x := (abs_nonneg E).trans_lt hE
  obtain ⟨h₁, h₂⟩ := abs_lt.1 hE
  rcases lt_or_gt_of_ne hA with h | h
  · refine iff_of_false (fun h₃ => ?_) h.not_gt
    have h₄ := mul_le_mul_of_nonneg_right (hf.one_le_of_pos (neg_pos.2 h)) hx.le
    linarith
  · refine iff_of_true ?_ h
    have h₄ := mul_le_mul_of_nonneg_right (hf.one_le_of_pos h) hx.le
    linarith

/-- **Copies of tuples in the initial segment.** There is a nonstandard `H` in `J` such that for
every tuple `b` in the ring of differences and every `D > 0` in `J` there is a tuple `b'` in the
convex subring that belongs to `J` with the following properties. The members of `b` and `b'` are
congruent modulo `D`, and linear forms with coefficients of absolute value at most `H` have the same
signs at `b` and `b'`. -/
theorem exists_copy (hind : ∀ (n : ℕ) (φ : lang.BoundedFormula Empty (n + 1)),
    @SatisfiesInduction J (lstr J) n φ) (hf : IsRingOf f) (hg : IsInitial g)
    (hdiv : ∀ y z : M, 0 < z → ∃ q j, y = z * q + j ∧ j < z) {K : J}
    (hK : ∀ k : ℕ, (k : J) < K) (n : ℕ) :
    ∃ H : J, (∀ k : ℕ, (k : J) < H) ∧ ∀ (b : Fin n → R) (D : J), 0 < D →
      ∃ b' : Fin n → R, (∀ i, b' i ∈ hull hf g) ∧ (∀ i, f (g D) ∣ b i - b' i) ∧
        ∀ (m₀ : R) (m : Fin n → R), |m₀| ≤ f (g H) → (∀ i, |m i| ≤ f (g H)) →
          (0 ≤ m₀ + ∑ i, m i * b i ↔ 0 ≤ m₀ + ∑ i, m i * b' i) := by
  induction n with
  | zero =>
    exact ⟨K, hK, fun b D _ => ⟨b, fun i => i.elim0, fun i => i.elim0, fun _ _ _ _ => Iff.rfl⟩⟩
  | succ n ih =>
    obtain ⟨H', hH', ih⟩ := ih
    obtain ⟨u, hu, hsim⟩ := exists_simultaneous hind hf hg hdiv n hH'
    have hR : IsExpr fun v : Option Unit → J => ((2 * n + 2 : ℕ) : J) * v none ≤ v (some ()) := by
      express
    obtain ⟨H, hH, hHu⟩ := hR.overspill hind hu (fun _ => u) fun k => by
      exact (show (((2 * n + 2) * k : ℕ) : J) = ((2 * n + 2 : ℕ) : J) * (k : J) by
        push_cast; ring) ▸ (hu _).le
    replace hHu : ((2 * n + 2 : ℕ) : J) * H ≤ u := hHu
    refine ⟨H, hH, fun b D hD => ?_⟩
    by_cases hall : ∀ i, b i ∈ hull hf g
    · exact ⟨b, hall, fun i => by simp, fun _ _ _ _ => Iff.rfl⟩
    -- the largest absolute value
    obtain ⟨i₁, hi₁⟩ := Finite.exists_max fun i => |b i|
    have hx : |b i₁| ∉ hull hf g := fun h =>
      hall fun i => mem_hull_of_abs_le (by rw [abs_abs]; exact hi₁ i) h
    obtain ⟨ε, hε, hε'⟩ : ∃ ε : R, b i₁ = ε * |b i₁| ∧ ε ∈ hull hf g := by
      rcases abs_choice (b i₁) with h | h
      · exact ⟨1, by rw [h, one_mul], one_mem _⟩
      · exact ⟨-1, by rw [h]; ring, neg_mem (one_mem _)⟩
    generalize |b i₁| = x at hx hε hi₁
    have hx₀ : 0 < x := by
      refine lt_of_le_of_ne ((abs_nonneg _).trans (hi₁ i₁)) fun h => hx (h ▸ zero_mem _)
    have hlt {r : R} (hr : r ∈ hull hf g) : r < x := lt_of_not_mem_hull hx hx₀.le hr
    -- approximation
    let y : Fin n → R := fun j => b (i₁.succAbove j)
    obtain ⟨s, hs, hsu, ha⟩ := hsim x y hx₀
    choose a ha using ha
    have hS : 1 ≤ f (g s) := by
      rw [← map_one f, hf.le_iff, ← map_one g]
      exact hg.strictMono.monotone hs
    have hS₀ : 0 < f (g s) := one_pos.trans_le hS
    have hSm : f (g s) ∈ hull hf g := map_mem_hull s
    have hHm : f (g H) ∈ hull hf g := map_mem_hull H
    have hH₀ : 0 ≤ f (g H) := hf.map_nonneg _
    have hU : 1 ≤ f (g u) := by
      rw [← map_one f, hf.le_iff, ← map_one g]
      exact hg.strictMono.monotone (by simpa using (hu 1).le)
    let e : Fin n → R := fun j => f (g s) * y j - a j * x
    have he (j : Fin n) : |e j| ≤ x :=
      le_trans (le_mul_of_one_le_left (abs_nonneg _) hU) (ha j)
    have ham (j : Fin n) : a j ∈ hull hf g := by
      have h₁ : |a j| * x ≤ (f (g s) + 1) * x := by
        have h₂ : a j * x = f (g s) * y j - e j := by simp only [e]; ring
        calc |a j| * x = |a j * x| := by rw [abs_mul, abs_of_pos hx₀]
          _ ≤ |f (g s) * y j| + |e j| := by rw [h₂]; exact abs_sub _ _
          _ ≤ f (g s) * x + x := by
            rw [abs_mul, abs_of_pos hS₀]
            exact add_le_add (mul_le_mul_of_nonneg_left (hi₁ _) hS₀.le) (he j)
          _ = (f (g s) + 1) * x := by ring
      refine mem_hull_of_abs_le ?_ (add_mem hSm (one_mem _))
      exact (le_of_mul_le_mul_right h₁ hx₀).trans (le_abs_self _)
    -- the copy of the small elements
    have hsD : 0 < s * D := mul_pos (zero_lt_one.trans_le hs) hD
    obtain ⟨e', he'm, he'd, he's⟩ := ih e (s * D) hsD
    choose t ht using he'd
    -- the copy of the large element
    have hD₁ : 0 < f (g (s * D)) := by
      rw [← map_zero f, hf.lt_iff, ← map_zero g]
      exact hg.strictMono hsD
    obtain ⟨c, r, hxr, hr₀, hr⟩ := hf.exists_div hdiv x hD₁
    have hrm : r ∈ hull hf g :=
      mem_hull_of_abs_le (by rw [abs_of_nonneg hr₀, abs_of_pos hD₁]; exact hr.le) (map_mem_hull _)
    let B : R := f (g s) * f (g H) + ∑ j, f (g H) * |e' j| + 1
    have hBm : B ∈ hull hf g := add_mem (add_mem (mul_mem hSm hHm) (sum_mem fun j _ =>
      mul_mem hHm (mem_hull_of_abs_le (abs_abs _).le (he'm j)))) (one_mem _)
    have hB₀ : 0 ≤ B := by positivity
    let x' : R := r + f (g (s * D)) * B
    have hx'm : x' ∈ hull hf g := add_mem hrm (mul_mem (map_mem_hull _) hBm)
    have hx'B : B ≤ x' := by
      have h₁ := le_mul_of_one_le_left hB₀ (hf.one_le_of_pos hD₁)
      linarith
    let y' : Fin n → R := fun j => y j - f (g D) * (a j * (c - B) + t j)
    have hy' (j : Fin n) : f (g s) * y' j = a j * x' + e' j := by
      have h₁ : f (g s) * y j - a j * x - e' j = f (g (s * D)) * t j := ht j
      have h₂ : f (g (s * D)) = f (g s) * f (g D) := by rw [map_mul, map_mul]
      simp only [y', x']
      rw [h₂] at h₁ hxr ⊢
      linear_combination h₁ + a j * hxr
    refine ⟨i₁.insertNth (ε * x') y', ?_, ?_, fun m₀ m hm₀ hm => ?_⟩
    · refine (Fin.forall_iff_succAbove i₁).2 ⟨?_, fun j => ?_⟩
      · rw [Fin.insertNth_apply_same]
        exact mul_mem hε' hx'm
      · rw [Fin.insertNth_apply_succAbove]
        have h₁ : f (g s) * y' j ∈ hull hf g := by
          rw [hy']
          exact add_mem (mul_mem (ham j) hx'm) (he'm j)
        refine mem_hull_of_abs_le ?_ h₁
        rw [abs_mul, abs_of_pos hS₀]
        exact le_mul_of_one_le_left (abs_nonneg _) hS
    · refine (Fin.forall_iff_succAbove i₁).2 ⟨?_, fun j => ?_⟩
      · rw [Fin.insertNth_apply_same]
        refine ⟨ε * f (g s) * (c - B), ?_⟩
        rw [hε]
        simp only [x']
        nth_rw 1 [hxr]
        rw [map_mul, map_mul]
        ring
      · rw [Fin.insertNth_apply_succAbove]
        exact ⟨a j * (c - B) + t j, by simp only [y', y]; ring⟩
    -- the signs
    · rw [Fin.sum_univ_succAbove _ i₁, Fin.sum_univ_succAbove _ i₁]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      let m' : Fin n → R := fun j => m (i₁.succAbove j)
      let A : R := f (g s) * (m i₁ * ε) + ∑ j, a j * m' j
      have hsum (z : R) (y e : Fin n → R) (hy : ∀ j, f (g s) * y j = a j * z + e j) :
          f (g s) * (m₀ + (m i₁ * (ε * z) + ∑ j, m' j * y j)) =
            A * z + (f (g s) * m₀ + ∑ j, m' j * e j) := by
        have h₁ : f (g s) * ∑ j, m' j * y j = (∑ j, a j * m' j) * z + ∑ j, m' j * e j := by
          rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by linear_combination m' j * hy j
        simp only [A]
        linear_combination h₁
      rw [← mul_nonneg_iff_of_pos_left hS₀, hε, hsum x y e fun j => by simp only [e]; ring,
        ← mul_nonneg_iff_of_pos_left (b := m₀ + (m i₁ * (ε * x') + ∑ j, m (i₁.succAbove j) * y' j))
          hS₀, hsum x' y' e' hy']
      -- the errors
      have herr (e : Fin n → R) : |f (g s) * m₀ + ∑ j, m' j * e j| ≤
          f (g s) * f (g H) + ∑ j, f (g H) * |e j| := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ => ?_)))
        · rw [abs_mul, abs_of_pos hS₀]
          exact mul_le_mul_of_nonneg_left hm₀ hS₀.le
        · rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hm _) (abs_nonneg _)
      have hE' : |f (g s) * m₀ + ∑ j, m' j * e' j| < x' :=
        ((herr e').trans_lt (lt_add_one _)).trans_le hx'B
      have hE : |f (g s) * m₀ + ∑ j, m' j * e j| < x := by
        have h₁ : 2 * (f (g s) * f (g H)) < x :=
          hlt (mul_mem (ofNat_mem _ 2) (mul_mem hSm hHm))
        have h₂ : ((n : R) + 1) * (2 * ∑ j, f (g H) * |e j|) ≤ (n : R) * x := by
          have h₃ (j : Fin n) : ((n : R) + 1) * (2 * (f (g H) * |e j|)) ≤ x := by
            refine le_trans ?_ (ha j)
            have h₄ : ((2 * n + 2 : ℕ) : R) * f (g H) ≤ f (g u) := by
              rw [← map_natCast f, ← map_natCast g, ← map_mul, ← map_mul, hf.le_iff]
              exact hg.strictMono.monotone hHu
            calc ((n : R) + 1) * (2 * (f (g H) * |e j|))
                = ((2 * n + 2 : ℕ) : R) * f (g H) * |e j| := by push_cast; ring
              _ ≤ f (g u) * |e j| := mul_le_mul_of_nonneg_right h₄ (abs_nonneg _)
          calc ((n : R) + 1) * (2 * ∑ j, f (g H) * |e j|)
              = ∑ j, ((n : R) + 1) * (2 * (f (g H) * |e j|)) := by
                rw [Finset.mul_sum, Finset.mul_sum]
            _ ≤ ∑ _j : Fin n, x := Finset.sum_le_sum fun j _ => h₃ j
            _ = (n : R) * x := by simp
        have h₅ : 2 * ∑ j, f (g H) * |e j| ≤ x := by
          have h₆ : (0 : R) < (n : R) + 1 := by positivity
          refine le_of_mul_le_mul_left (h₂.trans ?_) h₆
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hx₀.le
        have h₇ := herr e
        linarith
      by_cases hA : A = 0
      · rw [hA, zero_mul, zero_mul, zero_add, zero_add]
        have hsH : s * H ≤ H' := by
          refine le_trans (mul_le_mul' le_rfl (le_trans ?_ hHu)) hsu
          refine le_mul_of_one_le_left' ?_
          exact mod_cast (by omega : 1 ≤ 2 * n + 2)
        refine he's _ _ ?_ fun j => (hm _).trans (hf.le_iff.2 (hg.strictMono.monotone ?_))
        · rw [abs_mul, abs_of_pos hS₀]
          refine (mul_le_mul_of_nonneg_left hm₀ hS₀.le).trans ?_
          rw [← map_mul, ← map_mul]
          exact hf.le_iff.2 (hg.strictMono.monotone hsH)
        · exact (le_mul_of_one_le_left' hs).trans hsH
      · rw [nonneg_iff_of_abs_lt hf hE hA, nonneg_iff_of_abs_lt hf hE' hA]

end P0025
