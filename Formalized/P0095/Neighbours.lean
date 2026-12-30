module

public import Formalized.P0095.Cycle
public import Formalized.P0095.Interpolation
public import Mathlib.Analysis.Complex.Basic

/-!
# P0095: distinguishing pairs of points

Let `𝒟` be a family of finite subsets of a field `K` such that every finite subset of `K` is
contained in a member of `𝒟`. Suppose that `K` can be embedded into the complex numbers. The main
result is `P0095.exists_separating`: for every nonempty finite family of pairs `x e ≠ y e` there are
a set `D` in `𝒟` and a fractional linear transformation `g` such that, for more than a twentieth of
the indices `e`, exactly one of the points `g (x e)` and `g (y e)` lies in `D`.

The paper has a similar statement. It considers the pairs `(x, x + 1)` for all `x` in a finite set,
with a tenth instead of a twentieth. In place of a member of `𝒟` it takes an arbitrary finite set
that contains a certain finite set `Ω`. For the proof, suppose that the result is false for a family
of pairs.

* There is a finite set `T₁` that contains exactly one element of at least half of the pairs
  (`P0095.exists_half_cut`).
* By interpolation, there are fractional linear transformations that depend on a parameter `u`. At
  the points outside of `T₁` their values are polynomials in `u`. At the points of `T₁` a simple
  fraction `1 / (u - a)` is added to the polynomial (`P0095.exists_interpolation`).
* Let `W 0, …, W ℓ = W 0` be the cycle of random variables from `P0095.exists_cycle`, and let `D` be
  a member of `𝒟` that contains all values of `W 0`. Among all `r ≠ 0` such that, for some `i` and
  `c`, the variable `c + r * W i` falls into `D` with probability at least one half, there is one
  whose image in the complex numbers has the smallest absolute value
  (`P0095.Neighbours.exists_smallest_scale`).
* The relations between `W i` and `W (i + 1)` lead to a smaller number of this kind, namely the
  product of `r` with some `(y e - x e) / (u - a)`. This is a contradiction.

In the paper, an infinite sequence of random variables takes the place of the cycle, and the
probabilities of their single values become arbitrarily small. An affine image of each of them would
fall into `D` with probability at least one half, and this is impossible because `D` is finite. So
the paper does not compare the numbers `r`, and it does not need the complex numbers.
-/

@[expose] public section

open Finset Filter Polynomial

open scoped BigOperators

namespace P0095

/-- Half of finitely many pairs of points can be separated by one set. -/
theorem exists_half_cut {K ι : Type*} [DecidableEq K] (s : Finset ι) (x y : ι → K)
    (h : ∀ e ∈ s, x e ≠ y e) :
    ∃ T : Finset K, #s ≤ 2 * #{e ∈ s | ¬(x e ∈ T ↔ y e ∈ T)} := by
  set V := s.image x with hV
  have h₁ : ∀ e ∈ s, #V.powerset = 2 * #{T ∈ V.powerset | ¬(x e ∈ T ↔ y e ∈ T)} := by
    intro e he
    have hx : x e ∈ V := mem_image_of_mem x he
    have hV' : ∀ T ⊆ V, symmDiff {x e} T ⊆ V := fun T hT v hv => by
      rcases mem_symmDiff.1 hv with hv | hv
      · rwa [mem_singleton.1 hv.1]
      · exact hT hv.1
    have hiff : ∀ T : Finset K,
        ((x e ∈ symmDiff {x e} T ↔ y e ∈ symmDiff {x e} T) ↔ ¬(x e ∈ T ↔ y e ∈ T)) := by
      intro T
      have h₂ := (h e he).symm
      by_cases hxT : x e ∈ T <;> by_cases hyT : y e ∈ T <;> simp [mem_symmDiff, hxT, hyT, h₂]
    have h₂ : #{T ∈ V.powerset | x e ∈ T ↔ y e ∈ T} =
        #{T ∈ V.powerset | ¬(x e ∈ T ↔ y e ∈ T)} := by
      refine card_nbij' (symmDiff {x e}) (symmDiff {x e}) ?_ ?_ ?_ ?_
      · intro T hT
        simp only [coe_filter, mem_powerset, Set.mem_ofPred_eq] at hT ⊢
        exact ⟨hV' T hT.1, by rw [hiff T, not_not]; exact hT.2⟩
      · intro T hT
        simp only [coe_filter, mem_powerset, Set.mem_ofPred_eq] at hT ⊢
        exact ⟨hV' T hT.1, (hiff T).2 hT.2⟩
      · exact fun T _ => symmDiff_symmDiff_cancel_left _ _
      · exact fun T _ => symmDiff_symmDiff_cancel_left _ _
    rw [← card_filter_add_card_filter_not (s := V.powerset) (fun T => x e ∈ T ↔ y e ∈ T), h₂,
      two_mul]
  have h₃ : ∑ _T ∈ V.powerset, #s = ∑ T ∈ V.powerset, 2 * #{e ∈ s | ¬(x e ∈ T ↔ y e ∈ T)} := by
    rw [sum_const, smul_eq_mul, mul_comm, ← smul_eq_mul, ← sum_const, sum_congr rfl h₁, ← mul_sum,
      ← mul_sum]
    simp only [card_filter]
    rw [sum_comm]
  obtain ⟨T, -, hT⟩ := exists_le_of_sum_le ⟨∅, empty_mem_powerset V⟩ h₃.le
  exact ⟨T, hT⟩

namespace Neighbours

variable {K : Type*}

open scoped Classical in
/-- The characteristic function of a finite set, with real values. -/
noncomputable def ind (D : Finset K) (v : K) : ℝ := if v ∈ D then 1 else 0

theorem ind_mem_Icc (D : Finset K) (v : K) : 0 ≤ ind D v ∧ ind D v ≤ 1 := by
  unfold ind
  split_ifs <;> norm_num

theorem ind_mul_one_sub_le (D : Finset K) (v w : K) :
    ind D v * (1 - ind D w) ≤ |ind D v - ind D w| := by
  unfold ind
  split_ifs <;> norm_num

theorem abs_ind_sub_le (D : Finset K) (v w : K) : |ind D v - ind D w| ≤ 1 := by
  unfold ind
  split_ifs <;> norm_num

theorem sum_abs_ind_sub [DecidableEq K] {ι : Type*} (s : Finset ι) (D : Finset K) (g h : ι → K) :
    ∑ e ∈ s, |ind D (g e) - ind D (h e)| = #{e ∈ s | ¬(g e ∈ D ↔ h e ∈ D)} := by
  rw [card_filter, Nat.cast_sum]
  refine sum_congr rfl fun e _ => ?_
  by_cases h₁ : g e ∈ D <;> by_cases h₂ : h e ∈ D <;> simp [ind, h₁, h₂]

open scoped Classical in
/-- If no value of `X` has probability `1 / 2`, then every set of values with probability at least
`1 / 2` has two elements. -/
theorem exists_two_values {α : Type*} {W : Finset α} {X : α → K}
    (hW : ∀ e : K, 2 * #{ω ∈ W | X ω = e} < #W) {D : Finset K} {g : K → K}
    (h : 1 / 2 ≤ 𝔼 ω ∈ W, ind D (g (X ω))) :
    ∃ ω₁ ∈ W, ∃ ω₂ ∈ W, X ω₁ ≠ X ω₂ ∧ g (X ω₁) ∈ D ∧ g (X ω₂) ∈ D := by
  have hW₀ : W.Nonempty := by
    by_contra hW₀
    rw [not_nonempty_iff_eq_empty.1 hW₀] at h
    norm_num at h
  have h₁ : #W ≤ 2 * #{ω ∈ W | g (X ω) ∈ D} := by
    have h₂ : 𝔼 ω ∈ W, ind D (g (X ω)) = #{ω ∈ W | g (X ω) ∈ D} / #W := by
      rw [expect_eq_sum_div_card]
      simp [ind, sum_boole]
    have h₃ : (0 : ℝ) < #W := by exact_mod_cast hW₀.card_pos
    rw [h₂, div_le_div_iff₀ two_pos h₃] at h
    have h₄ : (#W : ℝ) ≤ 2 * #{ω ∈ W | g (X ω) ∈ D} := by linarith
    exact_mod_cast h₄
  obtain ⟨ω₁, hω₁⟩ : {ω ∈ W | g (X ω) ∈ D}.Nonempty := by
    rw [← card_pos]
    have := hW₀.card_pos
    omega
  by_contra! hcon
  have h₂ : {ω ∈ W | g (X ω) ∈ D} ⊆ {ω ∈ W | X ω = X ω₁} := by
    intro ω hω
    rw [mem_filter] at hω hω₁ ⊢
    refine ⟨hω.1, ?_⟩
    by_contra hne
    exact hcon ω hω.1 ω₁ hω₁.1 hne hω.2 hω₁.2
  have h₃ := card_le_card h₂
  have h₄ := hW (X ω₁)
  omega

open scoped Classical in
/-- The smallest scale: among all `r ≠ 0` such that some `c + r * W i` falls into `D` with
probability at least `1 / 2`, there is one with the smallest absolute value. -/
theorem exists_smallest_scale [Field K] (φ : K →+* ℂ) {α : Type*} {X : α → K} {ℓ : ℕ}
    (hℓ : 0 < ℓ) {W : ℕ → Finset α} (hcyc : W ℓ = W 0)
    (hW : ∀ i, ∀ e : K, 2 * #{ω ∈ W i | X ω = e} < #(W i)) {D : Finset K}
    (hD : ∀ ω ∈ W 0, X ω ∈ D) :
    ∃ i < ℓ, ∃ c r : K, r ≠ 0 ∧ 1 / 2 ≤ 𝔼 ω ∈ W i, ind D (c + r * X ω) ∧
      ∀ r' : K, r' ≠ 0 → ‖φ r'‖ < ‖φ r‖ → ∀ c' : K,
        𝔼 ω ∈ W (i + 1), ind D (c' + r' * X ω) < 1 / 2 := by
  let S : Set K := {r | r ≠ 0 ∧ ∃ i < ℓ, ∃ c : K, 1 / 2 ≤ 𝔼 ω ∈ W i, ind D (c + r * X ω)}
  let V : Finset K := (range ℓ).biUnion fun i => (W i).image X
  have hfin : S.Finite := by
    refine (((D ×ˢ D) ×ˢ (V ×ˢ V)).image
      fun q => (q.1.1 - q.1.2) / (q.2.1 - q.2.2)).finite_toSet.subset ?_
    rintro r ⟨-, i, hi, c, h⟩
    obtain ⟨ω₁, hω₁, ω₂, hω₂, hne, h₁, h₂⟩ :=
      exists_two_values (g := fun v => c + r * v) (hW i) h
    have hV : ∀ ω ∈ W i, X ω ∈ V := fun ω hω =>
      mem_biUnion.2 ⟨i, mem_range.2 hi, mem_image_of_mem _ hω⟩
    refine mem_coe.2 (mem_image.2 ⟨((c + r * X ω₁, c + r * X ω₂), (X ω₁, X ω₂)), ?_, ?_⟩)
    · exact mem_product.2 ⟨mem_product.2 ⟨h₁, h₂⟩, mem_product.2 ⟨hV _ hω₁, hV _ hω₂⟩⟩
    · rw [div_eq_iff (sub_ne_zero.2 hne)]
      ring
  have hone : (1 : K) ∈ S := by
    refine ⟨one_ne_zero, 0, hℓ, 0, ?_⟩
    have h₁ : ∀ ω ∈ W 0, ind D (0 + 1 * X ω) = 1 := fun ω hω => by simp [ind, hD ω hω]
    have h₂ : (W 0).Nonempty := card_pos.1 ((Nat.zero_le _).trans_lt (hW 0 0))
    rw [expect_congr rfl h₁, expect_const h₂]
    norm_num
  obtain ⟨r, ⟨hr, i, hi, c, h⟩, hmin⟩ := Set.exists_min_image S (fun r => ‖φ r‖) hfin ⟨1, hone⟩
  refine ⟨i, hi, c, r, hr, h, fun r' hr' hlt c' => ?_⟩
  by_contra! hcon
  refine (hmin r' ⟨hr', ?_⟩).not_gt hlt
  rcases (Nat.succ_le_of_lt hi).eq_or_lt with h₁ | h₁
  · refine ⟨0, hℓ, c', ?_⟩
    rwa [← hcyc, ← h₁]
  · exact ⟨i + 1, h₁, c', hcon⟩

/-- The first part of the proof of `P0095.exists_separating`: if few pairs are separated by the
values of `Y`, and `T` separates half of the pairs, then the large probability at the points outside
of `T` gives a point in `T` with a large probability. -/
theorem exists_large [DecidableEq K] {Ω ι : Type*} {s : Finset ι} (hs : s.Nonempty) {x y : ι → K}
    {T : Finset K} (hT : #s ≤ 2 * #{e ∈ s | ¬(x e ∈ T ↔ y e ∈ T)}) {W : Finset Ω}
    (hW : W.Nonempty) {Y : K → Ω → K} {D : Finset K}
    (hsep : ∀ ω ∈ W, ∑ e ∈ s, |ind D (Y (x e) ω) - ind D (Y (y e) ω)| ≤ #s / 20) {q : ℝ}
    (hx : ∀ e ∈ s, x e ∉ T → q ≤ 𝔼 ω ∈ W, ind D (Y (x e) ω))
    (hy : ∀ e ∈ s, y e ∉ T → q ≤ 𝔼 ω ∈ W, ind D (Y (y e) ω)) :
    ∃ z ∈ T, q - 1 / 10 ≤ 𝔼 ω ∈ W, ind D (Y z ω) := by
  set s' := {e ∈ s | ¬(x e ∈ T ↔ y e ∈ T)} with hs'
  have hs'' : s'.Nonempty := by
    rw [← card_pos]
    have := hs.card_pos
    omega
  have h₁ : ∑ e ∈ s', 𝔼 ω ∈ W, |ind D (Y (x e) ω) - ind D (Y (y e) ω)| ≤
      ∑ _e ∈ s', (1 / 10 : ℝ) :=
    calc ∑ e ∈ s', 𝔼 ω ∈ W, |ind D (Y (x e) ω) - ind D (Y (y e) ω)|
        ≤ ∑ e ∈ s, 𝔼 ω ∈ W, |ind D (Y (x e) ω) - ind D (Y (y e) ω)| :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun e _ _ =>
            expect_nonneg fun _ _ => abs_nonneg _
      _ = 𝔼 ω ∈ W, ∑ e ∈ s, |ind D (Y (x e) ω) - ind D (Y (y e) ω)| :=
          (expect_sum_comm _ _ _).symm
      _ ≤ #s / 20 := expect_le hW hsep
      _ ≤ ∑ _e ∈ s', (1 / 10 : ℝ) := by
          rw [sum_const, nsmul_eq_mul]
          have h₂ : (#s : ℝ) ≤ 2 * #s' := by exact_mod_cast hT
          linarith
  obtain ⟨e, he, h₂⟩ := exists_le_of_sum_le hs'' h₁
  have h₃ : |𝔼 ω ∈ W, ind D (Y (x e) ω) - 𝔼 ω ∈ W, ind D (Y (y e) ω)| ≤ 1 / 10 := by
    rw [← expect_sub_distrib]
    exact (abs_expect_le _ _).trans h₂
  obtain ⟨hes, he'⟩ := mem_filter.1 he
  obtain ⟨h₄, h₅⟩ := abs_le.1 h₃
  by_cases hxT : x e ∈ T
  · have hyT : y e ∉ T := fun hyT => he' ⟨fun _ => hyT, fun _ => hxT⟩
    exact ⟨x e, hxT, by linarith [hy e hes hyT]⟩
  · have hyT : y e ∈ T := by
      by_contra hyT
      exact he' ⟨fun h => absurd h hxT, fun h => absurd h hyT⟩
    exact ⟨y e, hyT, by linarith [hx e hes hxT]⟩

/-- The last part of the proof of `P0095.exists_separating`: a variable `Z` that falls into a set
with probability at least `0.39` cannot be almost invariant under the translations by the values of
a variable that falls into every translate of this set with probability less than `1 / 2`. -/
theorem false_of_small [Add K] {Ω ι β : Type*} {s : Finset ι} (hs : s.Nonempty) {W : Finset Ω}
    {H : Finset β} (hH : H.Nonempty) {Z : Ω → K} {t : ι → β → K} {D : Finset K} {g : K → K}
    (hlarge : 39 / 100 ≤ 𝔼 ω ∈ W, ind D (g (Z ω)))
    (hsmall : ∀ h ∈ H, ∑ e ∈ s, 𝔼 ω ∈ W, |ind D (g (Z ω)) - ind D (g (Z ω + t e h))| ≤
      #s * (6 / 100))
    (hhalf : ∀ e ∈ s, ∀ ζ : K, 𝔼 h ∈ H, ind D (g (ζ + t e h)) < 1 / 2) : False := by
  have h₁ : ∑ e ∈ s, 𝔼 h ∈ H, 𝔼 ω ∈ W, |ind D (g (Z ω)) - ind D (g (Z ω + t e h))| ≤
      ∑ _e ∈ s, (6 / 100 : ℝ) := by
    rw [← expect_sum_comm, sum_const, nsmul_eq_mul]
    exact expect_le hH hsmall
  obtain ⟨e, he, h₂⟩ := exists_le_of_sum_le hs h₁
  rw [expect_comm] at h₂
  have h₃ : 𝔼 ω ∈ W, ind D (g (Z ω)) * (1 / 2) ≤
      𝔼 ω ∈ W, 𝔼 h ∈ H, |ind D (g (Z ω)) - ind D (g (Z ω + t e h))| := by
    refine expect_le_expect fun ω _ => ?_
    calc ind D (g (Z ω)) * (1 / 2)
        ≤ ind D (g (Z ω)) * (1 - 𝔼 h ∈ H, ind D (g (Z ω + t e h))) :=
          mul_le_mul_of_nonneg_left (by linarith [hhalf e he (Z ω)]) (ind_mem_Icc _ _).1
      _ = 𝔼 h ∈ H, ind D (g (Z ω)) * (1 - ind D (g (Z ω + t e h))) := by
          rw [← mul_expect, expect_sub_distrib, expect_const hH]
      _ ≤ _ := expect_le_expect fun h _ => ind_mul_one_sub_le _ _ _
  rw [← expect_mul] at h₃
  linarith

/-- The numbers `t + b` are far away from finitely many given points, if `b` is large. -/
theorem eventually_far [Field K] [CharZero K] (φ : K →+* ℂ) (Ξ : Finset K) (A : Finset ℕ) (R : ℝ)
    (t : K) : ∀ᶠ b : ℕ in atTop, t + b ∉ Ξ ∧ ∀ a ∈ A, R < ‖φ (t + b) - a‖ := by
  have h₁ : ∀ᶠ b : ℕ in atTop, t + b ∉ Ξ := by
    rw [← Nat.cofinite_eq_atTop]
    have hinj : Function.Injective fun b : ℕ => t + b :=
      (add_right_injective t).comp Nat.cast_injective
    exact hinj.tendsto_cofinite.eventually Ξ.finite_toSet.compl_mem_cofinite
  refine h₁.and ((eventually_all_finset A).2 fun a _ => ?_)
  filter_upwards [eventually_gt_atTop ⌈R + ‖φ t - a‖⌉₊] with b hb
  have h₂ : (b : ℝ) ≤ ‖φ (t + b) - a‖ + ‖φ t - a‖ :=
    calc (b : ℝ) = ‖(b : ℂ)‖ := (Complex.norm_natCast b).symm
      _ = ‖(φ (t + b) - a) - (φ t - a)‖ := by simp [map_add]
      _ ≤ _ := norm_sub_le _ _
  have h₃ := Nat.lt_of_ceil_lt hb
  linarith

/-- A fractional linear expression with determinant zero is constant. -/
theorem div_eq_div_of_det_eq_zero [Field K] {a b c d x y : K} (h : a * d - b * c = 0)
    (hx : c * x + d ≠ 0) (hy : c * y + d ≠ 0) :
    (a * x + b) / (c * x + d) = (a * y + b) / (c * y + d) := by
  rw [div_eq_div_iff hx hy]
  linear_combination (x - y) * h

end Neighbours

open Neighbours in
/-- **Distinguishing pairs.** Let `𝒟` be a cofinal family of finite subsets of a field that is
embedded into the complex numbers. For every nonempty finite family of pairs `x e ≠ y e` there are a
member `D` of `𝒟` and a fractional linear transformation such that, for more than a twentieth of the
pairs, exactly one of the two points is mapped into `D`. The transformation has no pole in a given
finite set `Z` and at the points `x e` and `y e`. -/
theorem exists_separating {K : Type*} [Field K] [DecidableEq K] (φ : K →+* ℂ) (𝒟 : Set (Finset K))
    (h𝒟 : ∀ F : Finset K, ∃ D ∈ 𝒟, F ⊆ D) (Z : Finset K) {ι : Type*} (s : Finset ι)
    (hs : s.Nonempty) (x y : ι → K) (hne : ∀ e ∈ s, x e ≠ y e) :
    ∃ D ∈ 𝒟, ∃ a b c d : K, a * d - b * c ≠ 0 ∧ (∀ z ∈ Z, c * z + d ≠ 0) ∧
      (∀ e ∈ s, c * x e + d ≠ 0 ∧ c * y e + d ≠ 0) ∧
      (#s : ℝ) / 20 < #{e ∈ s | ¬((a * x e + b) / (c * x e + d) ∈ D ↔
        (a * y e + b) / (c * y e + d) ∈ D)} := by
  have : CharZero K := φ.charZero
  obtain ⟨T₁, hT₁⟩ := exists_half_cut s x y hne
  let T : Finset K := Z ∪ (s.image x ∪ s.image y)
  have hxT : ∀ e ∈ s, x e ∈ T := fun e he =>
    mem_union_right _ (mem_union_left _ (mem_image_of_mem x he))
  have hyT : ∀ e ∈ s, y e ∈ T := fun e he =>
    mem_union_right _ (mem_union_right _ (mem_image_of_mem y he))
  obtain ⟨a, P, Ξ, -, hH⟩ := exists_interpolation (T₀ := T \ T₁) (T₁ := T₁) sdiff_disjoint
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ e ∈ s, ‖φ (y e - x e)‖ ≤ R := by
    obtain ⟨R, hR⟩ := (s.image fun e => ‖φ (y e - x e)‖).exists_le
    exact ⟨R, fun e he => hR _ (mem_image_of_mem _ he)⟩
  obtain ⟨α, X, ℓ, W, hℓ, hcyc, hW, hstep⟩ := exists_cycle (s.image x) ((T ∪ T₁).image P)
    (T₁.image a) (fun u => u ∉ Ξ ∧ ∀ n ∈ T₁.image a, R < ‖φ u - n‖)
    (eventually_far φ Ξ (T₁.image a) R) (ε := 1 / 100) (by norm_num)
  obtain ⟨D, hD, hWD⟩ := h𝒟 ((W 0).image X)
  by_contra hcon
  -- The assumption for all fractional linear expressions, also for constant ones.
  have hfew : ∀ a b c d : K, (∀ z ∈ T, c * z + d ≠ 0) →
      ∑ e ∈ s, |ind D ((a * x e + b) / (c * x e + d)) - ind D ((a * y e + b) / (c * y e + d))| ≤
        #s / 20 := by
    intro a b c d hpole
    by_cases hdet : a * d - b * c = 0
    · rw [sum_eq_zero fun e he => ?_]
      · positivity
      · rw [div_eq_div_of_det_eq_zero hdet (hpole _ (hxT e he)) (hpole _ (hyT e he)), sub_self,
          abs_zero]
    · rw [sum_abs_ind_sub]
      exact not_lt.1 fun h => hcon ⟨D, hD, a, b, c, d, hdet,
        fun z hz => hpole z (mem_union_left _ hz),
        fun e he => ⟨hpole _ (hxT e he), hpole _ (hyT e he)⟩, h⟩
  obtain ⟨i, hi, c, r, hr, hhalf, hmin⟩ := exists_smallest_scale φ hℓ hcyc hW (D := D)
    fun ω hω => hWD (mem_image_of_mem _ hω)
  obtain ⟨u, J, ⟨huΞ, hufar⟩, -, hJ, hrel⟩ := hstep i hi
  obtain ⟨κ, γ, -, hH₀, hH₁⟩ := hH u huΞ
  have hWne : ∀ i, (W i).Nonempty := fun i => card_pos.1 ((Nat.zero_le _).trans_lt (hW i 0))
  have hpole : ∀ z ∈ T, 1 * z + γ ≠ 0 := by
    intro z hz
    rw [one_mul]
    by_cases hz₁ : z ∈ T₁
    · exact (hH₁ z hz₁).1
    · exact (hH₀ z (mem_sdiff.2 ⟨hz, hz₁⟩)).1
  have hlow : ∀ z ∈ T, z ∉ T₁ → 1 / 2 - 1 / 100 ≤
      𝔼 ω ∈ W i ×ˢ J, ind D (c + r * (X ω.1 + X ω.2 * (κ / (z + γ)))) := by
    intro z hz hz₁
    have h₁ := (hrel (P z) (mem_image_of_mem _ (mem_union_left _ hz)) (fun v => ind D (c + r * v))
      fun v => ind_mem_Icc _ _).1
    rw [(hH₀ z (mem_sdiff.2 ⟨hz, hz₁⟩)).2]
    linarith [(abs_le.1 h₁).1]
  -- Some variable `Z` at a point of `T₁` falls into the set with a large probability.
  obtain ⟨z, hz, hlarge⟩ := exists_large (W := W i ×ˢ J) (D := D) hs hT₁ ((hWne i).product hJ)
    (Y := fun z ω => c + r * (X ω.1 + X ω.2 * (κ / (z + γ)))) (fun ω _ => by
      have h₁ := hfew (c + r * X ω.1) ((c + r * X ω.1) * γ + r * X ω.2 * κ) 1 γ hpole
      have h₂ : ∀ z ∈ T, ((c + r * X ω.1) * z + ((c + r * X ω.1) * γ + r * X ω.2 * κ)) /
          (1 * z + γ) = c + r * (X ω.1 + X ω.2 * (κ / (z + γ))) := by
        intro z hz
        have h₃ := hpole z hz
        rw [one_mul] at h₃ ⊢
        field_simp
        ring
      refine (le_of_eq (sum_congr rfl fun e he => ?_)).trans h₁
      rw [h₂ _ (hxT e he), h₂ _ (hyT e he)])
    (fun e he => hlow _ (hxT e he)) fun e he => hlow _ (hyT e he)
  simp only [(hH₁ z hz).2] at hlarge
  have hσ : R < ‖φ u - a z‖ := hufar _ (mem_image_of_mem a hz)
  -- The contradiction with the minimality of the scale.
  refine false_of_small (K := K) (D := D) hs (hWne (i + 1)) (W := W i ×ˢ J)
    (Z := fun ω => X ω.1 + X ω.2 * ((P z).eval u + (u - a z)⁻¹))
    (t := fun e h => X h * (y e - x e) * (u - a z)⁻¹) (g := fun v => c + r * v)
    (by linarith) (fun h hh => ?_) fun e he ζ => ?_
  · -- For a fixed value `h`, few pairs are separated after the translation by `h * x e`.
    have h₁ : ∀ e ∈ s, 𝔼 ω ∈ W i ×ˢ J, |ind D (c + r * (X ω.1 + X ω.2 *
          ((P z).eval u + (u - a z)⁻¹))) - ind D (c + r * (X ω.1 + X ω.2 *
          ((P z).eval u + (u - a z)⁻¹) + X h * (y e - x e) * (u - a z)⁻¹))| ≤
        𝔼 ω ∈ W i ×ˢ J, |ind D (c + r * (X ω.1 + X ω.2 *
          ((P z).eval u + (u - a z)⁻¹) + X h * x e * (u - a z)⁻¹)) - ind D (c + r * (X ω.1 +
          X ω.2 * ((P z).eval u + (u - a z)⁻¹) + X h * y e * (u - a z)⁻¹))| + 1 / 100 := by
      intro e he
      have h₂ := (hrel (P z) (mem_image_of_mem _ (mem_union_right _ hz)) (fun v =>
        |ind D (c + r * v) - ind D (c + r * (v + X h * (y e - x e) * (u - a z)⁻¹))|)
        fun v => ⟨abs_nonneg _, abs_ind_sub_le _ _ _⟩).2 (a z) (mem_image_of_mem a hz) h hh (x e)
        (mem_image_of_mem x he)
      have h₃ : ∀ v : K, v + X h * x e * (u - a z)⁻¹ + X h * (y e - x e) * (u - a z)⁻¹ =
          v + X h * y e * (u - a z)⁻¹ := fun v => by ring
      simp only [h₃] at h₂
      linarith [(abs_le.1 h₂).1]
    have h₂ : ∑ e ∈ s, 𝔼 ω ∈ W i ×ˢ J, |ind D (c + r * (X ω.1 + X ω.2 *
          ((P z).eval u + (u - a z)⁻¹) + X h * x e * (u - a z)⁻¹)) - ind D (c + r * (X ω.1 +
          X ω.2 * ((P z).eval u + (u - a z)⁻¹) + X h * y e * (u - a z)⁻¹))| ≤ #s / 20 := by
      rw [← expect_sum_comm]
      refine expect_le ((hWne i).product hJ) fun ω _ => ?_
      refine (le_of_eq (sum_congr rfl fun e he => ?_)).trans (hfew (r * X h * (u - a z)⁻¹)
        (c + r * (X ω.1 + X ω.2 * ((P z).eval u + (u - a z)⁻¹))) 0 1 fun _ _ => by simp)
      have h₃ : ∀ v : K, (r * X h * (u - a z)⁻¹ * v + (c + r * (X ω.1 + X ω.2 *
          ((P z).eval u + (u - a z)⁻¹)))) / (0 * v + 1) = c + r * (X ω.1 + X ω.2 *
          ((P z).eval u + (u - a z)⁻¹) + X h * v * (u - a z)⁻¹) := fun v => by
        rw [zero_mul, zero_add, div_one]
        ring
      rw [h₃, h₃]
    refine (sum_le_sum h₁).trans ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    linarith
  · have h₁ : y e - x e ≠ 0 := sub_ne_zero.2 (hne e he).symm
    have h₂ : 0 < ‖φ u - a z‖ := (norm_nonneg _).trans_lt ((hR e he).trans_lt hσ)
    have h₃ : ‖φ (u - a z)‖ = ‖φ u - a z‖ := by simp
    have h₄ : u - a z ≠ 0 := fun h => by simp [← h₃, h] at h₂
    have h₅ := hmin (r * ((y e - x e) * (u - a z)⁻¹)) (mul_ne_zero hr (mul_ne_zero h₁
      (inv_ne_zero h₄))) (by
        rw [map_mul, norm_mul, map_mul, norm_mul, map_inv₀, norm_inv, h₃]
        refine mul_lt_of_lt_one_right (norm_pos_iff.2 ((map_ne_zero φ).2 hr)) ?_
        rw [← div_eq_mul_inv, div_lt_one h₂]
        exact (hR e he).trans_lt hσ) (c + r * ζ)
    refine lt_of_eq_of_lt (expect_congr rfl fun h _ => ?_) h₅
    congr 1
    ring

end P0095
