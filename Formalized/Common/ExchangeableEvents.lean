module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Sequences of events whose measures depend only on the order of the indices

Two facts on sequences of measurable sets in a measure space `(Ω, m)`, which need not have a finite
measure, and a criterion for the equality of two joint laws.

## Main results

* `MeasureTheory.measure_diff_iUnion_eq_zero`: let `E₀, E₁, …` be measurable sets in a set of finite
  measure such that the measure of `E_j ∖ (E_{j+1} ∪ … ∪ E_{j+n})` does not depend on `j`. Then
  almost every point of `E₀` belongs to some `E_l` with `l ≥ 1`.
* `MeasureTheory.measureReal_inter_eq_of_exchangeable`: let `A` be a set of finite measure, and let
  `(B_i)` be sets such that the measures of `B_i` and of `B_i ∩ B_k`, for `i ≠ k`, do not depend on
  the indices. If `A ∩ B_i` has the measure `α` for infinitely many `i` and the measure `β` for
  infinitely many others, then `α = β`.
* `MeasureTheory.measure_preimage_prodMk_eq`: two joint laws of a pair, which may be infinite near a
  point `(0, 0)`, are equal outside `(0, 0)` if they agree on rectangles of finite measure.
-/

@[expose] public section

open Set
open scoped ENNReal

namespace MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω}

/-- Let `E₀, E₁, …` be measurable sets in a set of finite measure such that the measure of
`E_j ∖ (E_{j+1} ∪ … ∪ E_{j+n})` does not depend on `j`. Then almost every point of `E₀` belongs to
some `E_l` with `l ≥ 1`. -/
theorem measure_diff_iUnion_eq_zero {E : ℕ → Set Ω} {T : Set Ω} (hE : ∀ j, MeasurableSet (E j))
    (hT : m T ≠ ∞) (hET : ∀ j, E j ⊆ T)
    (h : ∀ j n, m (E j \ ⋃ l ∈ Finset.Icc 1 n, E (j + l)) = m (E 0 \ ⋃ l ∈ Finset.Icc 1 n, E l)) :
    m (E 0 \ ⋃ l, E (l + 1)) = 0 := by
  let D (n j : ℕ) : Set Ω := E j \ ⋃ l ∈ Finset.Icc 1 n, E (j + l)
  have hD (n j : ℕ) : MeasurableSet (D n j) :=
    (hE j).diff (Finset.measurableSet_biUnion _ fun l _ => hE _)
  have hdisj (n : ℕ) : (Finset.range (n + 1) : Set ℕ).PairwiseDisjoint (D n) := by
    have key {j k : ℕ} (hk : k < n + 1) (hjk : j < k) : Disjoint (D n j) (D n k) := by
      rw [Set.disjoint_left]
      rintro x ⟨-, h1⟩ ⟨h2, -⟩
      refine h1 (mem_iUnion₂.2 ⟨k - j, Finset.mem_Icc.2 ⟨by lia, by lia⟩, ?_⟩)
      rwa [show j + (k - j) = k by lia]
    intro j hj k hk hjk
    rw [Finset.coe_range, mem_Iio] at hj hk
    rcases lt_or_gt_of_ne hjk with h1 | h1
    · exact key hk h1
    · exact (key hj h1).symm
  have hle (n : ℕ) : (n + 1 : ℕ) * m (E 0 \ ⋃ l, E (l + 1)) ≤ m T := by
    calc (n + 1 : ℕ) * m (E 0 \ ⋃ l, E (l + 1))
        = ∑ _j ∈ Finset.range (n + 1), m (E 0 \ ⋃ l, E (l + 1)) := by simp
      _ ≤ ∑ j ∈ Finset.range (n + 1), m (D n j) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [h j n]
          refine measure_mono (sdiff_subset_sdiff_right ?_)
          refine iUnion₂_subset fun l hl => ?_
          obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by have := (Finset.mem_Icc.1 hl).1; lia⟩
          exact subset_iUnion (fun l => E (l + 1)) k
      _ = m (⋃ j ∈ Finset.range (n + 1), D n j) :=
          (measure_biUnion_finset (hdisj n) fun j _ => hD n j).symm
      _ ≤ m T := measure_mono (iUnion₂_subset fun j _ => sdiff_subset.trans (hET j))
  by_contra h0
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt h0 hT
  refine absurd (hle n) (not_le.2 (hn.trans_le ?_))
  gcongr
  lia

/-- The measures of the intersections of finitely many sets of finite measure form a positive
semidefinite matrix. -/
theorem sum_sum_mul_measureReal_inter_nonneg {ι : Type*} [Fintype ι] {B : ι → Set Ω}
    (hB : ∀ i, MeasurableSet (B i)) (hfin : ∀ i, m (B i) ≠ ∞) (θ : ι → ℝ) :
    0 ≤ ∑ i, ∑ k, θ i * θ k * m.real (B i ∩ B k) := by
  have h1 (w : Ω) : ∑ i, ∑ k, θ i * θ k * (B i ∩ B k).indicator (fun _ => (1 : ℝ)) w =
      (∑ i, θ i * (B i).indicator (fun _ => (1 : ℝ)) w) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    have := inter_indicator_mul (fun _ : Ω => (1 : ℝ)) (fun _ => 1) (s := B i) (t := B k) w
    simp only [mul_one] at this
    rw [this]
    ring
  have hint (i k : ι) : Integrable
      (fun w => θ i * θ k * (B i ∩ B k).indicator (fun _ => (1 : ℝ)) w) m :=
    ((integrable_indicator_iff ((hB i).inter (hB k))).2 (integrableOn_const
      (ne_top_of_le_ne_top (hfin i) (measure_mono inter_subset_left)))).const_mul _
  calc (0 : ℝ) ≤ ∫ w, (∑ i, θ i * (B i).indicator (fun _ => (1 : ℝ)) w) ^ 2 ∂m :=
        integral_nonneg fun w => sq_nonneg _
    _ = ∑ i, ∑ k, θ i * θ k * m.real (B i ∩ B k) := by
        simp only [← h1]
        rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hint i k]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum _ fun k _ => hint i k]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_const_mul, integral_indicator_const _ ((hB i).inter (hB k)), smul_eq_mul,
          mul_one]

/-- Let `A` be a set of finite measure, and let `B` be a family of sets such that the measures of
`B_i` and of `B_i ∩ B_k`, for `i ≠ k`, do not depend on the indices. If the intersections `A ∩ B_i`
have the same measure `α` for all indices of a first kind and the same measure `β` for all indices
of a second kind, and if there are infinitely many indices of both kinds, then `α = β`. -/
theorem measureReal_inter_eq_of_exchangeable {A : Set Ω} {B : ℕ × Bool → Set Ω}
    (hA : MeasurableSet A) (hB : ∀ i, MeasurableSet (B i)) (hAfin : m A ≠ ∞)
    (hBfin : ∀ i, m (B i) ≠ ∞) {a b α β : ℝ} (h1 : ∀ i, m.real (B i) = a)
    (h2 : ∀ i k, i ≠ k → m.real (B i ∩ B k) = b) (hα : ∀ n, m.real (A ∩ B (n, true)) = α)
    (hβ : ∀ n, m.real (A ∩ B (n, false)) = β) : α = β := by
  -- the quadratic form on the span of the indicator functions
  have key (s : ℝ) (N : ℕ) :
      0 ≤ s ^ 2 * m.real A + 2 * s * (N * (α - β)) + 2 * N * (a - b) := by
    let C : Option (Fin N × Bool) → Set Ω := fun o => o.elim A fun i => B (i.1, i.2)
    let ε : Bool → ℝ := fun t => bif t then 1 else -1
    let θ : Option (Fin N × Bool) → ℝ := fun o => o.elim s fun i => ε i.2
    have hC : ∀ o, MeasurableSet (C o) := by rintro (_ | i); exacts [hA, hB _]
    have hCfin : ∀ o, m (C o) ≠ ∞ := by rintro (_ | i); exacts [hAfin, hBfin _]
    have h3 := sum_sum_mul_measureReal_inter_nonneg hC hCfin θ
    have h4 : ∑ i : Fin N × Bool, ε i.2 * m.real (A ∩ B (i.1, i.2)) = N * (α - β) := by
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, hα, hβ, ε, Bool.cond_true,
        Bool.cond_false]
      simp
      ring
    have h5 : ∑ i : Fin N × Bool, ∑ k : Fin N × Bool,
        ε i.2 * ε k.2 * m.real (B (i.1, i.2) ∩ B (k.1, k.2)) = 2 * N * (a - b) := by
      have h6 (i k : Fin N × Bool) : ε i.2 * ε k.2 * m.real (B (i.1, i.2) ∩ B (k.1, k.2)) =
          b * (ε i.2 * ε k.2) + if i = k then a - b else 0 := by
        by_cases hik : i = k
        · subst hik
          have : ε i.2 * ε i.2 = 1 := by rcases i with ⟨_, _ | _⟩ <;> simp [ε]
          rw [inter_self, h1, this, ite_eq_left rfl]
          ring
        · rw [ite_eq_right hik, h2 _ _ fun h => hik (Prod.ext (Fin.ext (Prod.ext_iff.1 h).1)
            (Prod.ext_iff.1 h).2)]
          ring
      have h7 : ∑ i : Fin N × Bool, ε i.2 = 0 := by
        simp [Fintype.sum_prod_type, ε]
      simp only [h6, Finset.sum_add_distrib, ← Finset.mul_sum, h7, mul_zero, zero_add]
      simp
      ring
    have h8 : ∑ o, ∑ o', θ o * θ o' * m.real (C o ∩ C o') =
        s ^ 2 * m.real A + 2 * s * (N * (α - β)) + 2 * N * (a - b) := by
      have h9 : ∑ i : Fin N × Bool, s * ε i.2 * m.real (A ∩ B (i.1, i.2)) =
          s * (N * (α - β)) := by
        rw [← h4, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
      have h10 : ∑ i : Fin N × Bool, ε i.2 * s * m.real (B (i.1, i.2) ∩ A) =
          s * (N * (α - β)) := by
        rw [← h9]
        exact Finset.sum_congr rfl fun i _ => by rw [inter_comm, mul_comm s]
      simp only [Fintype.sum_option, Finset.sum_add_distrib]
      change s * s * m.real (A ∩ A) + ∑ i : Fin N × Bool, ε i.2 * s * m.real (B (i.1, i.2) ∩ A) +
        (∑ i : Fin N × Bool, s * ε i.2 * m.real (A ∩ B (i.1, i.2)) +
          ∑ i : Fin N × Bool, ∑ k : Fin N × Bool,
            ε i.2 * ε k.2 * m.real (B (i.1, i.2) ∩ B (k.1, k.2))) = _
      rw [h9, h10, h5, inter_self]
      ring
    rwa [h8] at h3
  by_contra hne
  have hδ : α - β ≠ 0 := sub_ne_zero.2 hne
  let s : ℝ := -(a - b + 1) / (α - β)
  obtain ⟨N, hN⟩ := exists_nat_gt (s ^ 2 * m.real A)
  have h3 := key s N
  have h4 : s * (α - β) = -(a - b + 1) := div_mul_cancel₀ _ hδ
  have h5 : 2 * s * (N * (α - β)) = 2 * N * (s * (α - β)) := by ring
  rw [h5, h4] at h3
  have h6 : (0 : ℝ) ≤ s ^ 2 * m.real A := by positivity
  nlinarith

/-- The image of a pair with values in a product, where the laws of the components may be infinite
near the points `0`. Suppose that `D` and `D'` have the same law outside `0`, and that the pairs
`(C, D)` and `(C, D')` give the same measure to all rectangles `A × B` where `A` and `B` lie in one
of the sets `U_n` and `V_k`, of finite measure, that exhaust the complements of `0`. Then the joint
laws of `(C, D)` and `(C, D')` are the same outside `(0, 0)`. -/
theorem measure_preimage_prodMk_eq {E E' : Type*} [MeasurableSpace E] [MeasurableSpace E']
    [Zero E] [Zero E'] {C : Ω → E} {D D' : Ω → E'} (hC : Measurable C) (hD : Measurable D)
    (hD' : Measurable D') {U : ℕ → Set E} {V : ℕ → Set E'} (hU : ∀ n, MeasurableSet (U n))
    (hV : ∀ n, MeasurableSet (V n)) (hVm : Monotone V) (hU0 : ⋃ n, U n = {0}ᶜ)
    (hV0 : ⋃ n, V n = {0}ᶜ) (hUfin : ∀ n, m (C ⁻¹' U n) ≠ ∞)
    (hVfin : ∀ n, m (D ⁻¹' V n) ≠ ∞)
    (h1 : ∀ B, MeasurableSet B → 0 ∉ B → m (D ⁻¹' B) = m (D' ⁻¹' B))
    (h2 : ∀ A B n k, MeasurableSet A → MeasurableSet B → A ⊆ U n → B ⊆ V k →
      m (C ⁻¹' A ∩ D ⁻¹' B) = m (C ⁻¹' A ∩ D' ⁻¹' B))
    {Z : Set (E × E')} (hZ : MeasurableSet Z) (h0 : (0, 0) ∉ Z) :
    m {w | (C w, D w) ∈ Z} = m {w | (C w, D' w) ∈ Z} := by
  have hU0' : MeasurableSet ({0}ᶜ : Set E) := hU0 ▸ MeasurableSet.iUnion hU
  have hVsub (B : Set E') (hB0 : 0 ∉ B) : ⋃ k, B ∩ V k = B := by
    rw [← inter_iUnion, hV0]
    exact inter_eq_left.2 fun x hx h => hB0 (h ▸ hx)
  have hVmono (B : Set E') : Monotone fun k => B ∩ V k := fun _ _ h =>
    inter_subset_inter_right _ (hVm h)
  -- rectangles whose first side lies in some `U n`
  have h3 (A : Set E) (n : ℕ) (hA : MeasurableSet A) (hAU : A ⊆ U n) (B : Set E')
      (hB : MeasurableSet B) : m (C ⁻¹' A ∩ D ⁻¹' B) = m (C ⁻¹' A ∩ D' ⁻¹' B) := by
    have h4 (B : Set E') (hB : MeasurableSet B) (hB0 : 0 ∉ B) :
        m (C ⁻¹' A ∩ D ⁻¹' B) = m (C ⁻¹' A ∩ D' ⁻¹' B) := by
      have h5 (G : Ω → E') : m (C ⁻¹' A ∩ G ⁻¹' B) = ⨆ k, m (C ⁻¹' A ∩ G ⁻¹' (B ∩ V k)) := by
        rw [← Monotone.measure_iUnion fun _ _ h =>
          inter_subset_inter_right _ (preimage_mono (hVmono B h)), ← inter_iUnion,
          ← preimage_iUnion, hVsub B hB0]
      rw [h5 D, h5 D']
      exact iSup_congr fun k => h2 A _ n k hA (hB.inter (hV k)) hAU inter_subset_right
    by_cases hB0 : 0 ∈ B
    · have h5 := h4 Bᶜ hB.compl fun h => h hB0
      have h6 {G : Ω → E'} (hG : Measurable G) :
          m (C ⁻¹' A ∩ G ⁻¹' B) + m (C ⁻¹' A ∩ G ⁻¹' Bᶜ) = m (C ⁻¹' A) :=
        measure_inter_add_sdiff _ (hG hB)
      have h7 : m (C ⁻¹' A ∩ D ⁻¹' Bᶜ) ≠ ∞ :=
        ne_top_of_le_ne_top (hUfin n) (measure_mono (inter_subset_left.trans (preimage_mono hAU)))
      have h8 := (h6 hD).trans (h6 hD').symm
      rw [← h5] at h8
      exact (ENNReal.add_left_inj h7).1 h8
    · exact h4 B hB hB0
  -- the joint laws agree where the first component is not `0`
  have h9 (T : Set (E × E')) (hT : MeasurableSet T) :
      m {w | C w ≠ 0 ∧ (C w, D w) ∈ T} = m {w | C w ≠ 0 ∧ (C w, D' w) ∈ T} := by
    have hF {G : Ω → E'} (hG : Measurable G) : Measurable fun w => (C w, G w) := hC.prodMk hG
    have h10 (n : ℕ) : (m.map fun w => (C w, D w)).restrict (U n ×ˢ univ) =
        (m.map fun w => (C w, D' w)).restrict (U n ×ˢ univ) := by
      have h11 {G : Ω → E'} (hG : Measurable G) (A : Set E) (B : Set E') (hA : MeasurableSet A)
          (hB : MeasurableSet B) : ((m.map fun w => (C w, G w)).restrict (U n ×ˢ univ)) (A ×ˢ B) =
            m (C ⁻¹' (A ∩ U n) ∩ G ⁻¹' B) := by
        rw [Measure.restrict_apply (hA.prod hB), prod_inter_prod, inter_univ,
          Measure.map_apply (hF hG) ((hA.inter (hU n)).prod hB)]
        rfl
      have : IsFiniteMeasure ((m.map fun w => (C w, D w)).restrict (U n ×ˢ univ)) := ⟨by
        rw [← univ_prod_univ, h11 hD _ _ .univ .univ, preimage_univ, inter_univ, univ_inter]
        exact (hUfin n).lt_top⟩
      refine Measure.ext_prod fun {A B} hA hB => ?_
      rw [h11 hD A B hA hB, h11 hD' A B hA hB]
      exact h3 _ n (hA.inter (hU n)) inter_subset_right B hB
    have h12 := (Measure.restrict_iUnion_congr (s := fun n => U n ×ˢ (univ : Set E'))).2 h10
    have h13 := congrArg (fun μ => μ T) h12
    rw [← iUnion_prod_const, hU0] at h13
    simp only [Measure.restrict_apply hT] at h13
    rw [Measure.map_apply (hF hD) (hT.inter (hU0'.prod .univ)),
      Measure.map_apply (hF hD') (hT.inter (hU0'.prod .univ))] at h13
    have h14 (G : Ω → E') : (fun w => (C w, G w)) ⁻¹' (T ∩ {0}ᶜ ×ˢ univ) =
        {w | C w ≠ 0 ∧ (C w, G w) ∈ T} := by
      ext w
      simp [and_comm]
    rwa [h14, h14] at h13
  -- the set where the first component is `0`
  have h15 (B : Set E') (hB : MeasurableSet B) (hB0 : 0 ∉ B) :
      m {w | C w = 0 ∧ D w ∈ B} = m {w | C w = 0 ∧ D' w ∈ B} := by
    have h16 (k : ℕ) : m {w | C w = 0 ∧ D w ∈ B ∩ V k} = m {w | C w = 0 ∧ D' w ∈ B ∩ V k} := by
      have hBk : MeasurableSet (B ∩ V k) := hB.inter (hV k)
      have h17 {G : Ω → E'} (hG : Measurable G) : m {w | C w = 0 ∧ G w ∈ B ∩ V k} +
          m {w | C w ≠ 0 ∧ (C w, G w) ∈ (univ : Set E) ×ˢ (B ∩ V k)} = m (G ⁻¹' (B ∩ V k)) := by
        rw [← measure_inter_add_sdiff (G ⁻¹' (B ∩ V k)) (hC hU0'), add_comm]
        congr 2
        · ext w
          simp [and_comm]
        · ext w
          simp [and_comm]
      have h18 : m {w | C w ≠ 0 ∧ (C w, D w) ∈ (univ : Set E) ×ˢ (B ∩ V k)} ≠ ∞ :=
        ne_top_of_le_ne_top (hVfin k) (measure_mono fun w hw => hw.2.2.2)
      have h19 := (h17 hD).trans ((h1 _ hBk fun h => hB0 h.1).trans (h17 hD').symm)
      rw [← h9 _ (MeasurableSet.univ.prod hBk)] at h19
      exact (ENNReal.add_left_inj h18).1 h19
    have h17 (G : Ω → E') : m {w | C w = 0 ∧ G w ∈ B} =
        ⨆ k, m {w | C w = 0 ∧ G w ∈ B ∩ V k} := by
      have h18 : Monotone fun k => {w | C w = 0 ∧ G w ∈ B ∩ V k} := fun _ _ h w hw =>
        ⟨hw.1, hVmono B h hw.2⟩
      rw [← h18.measure_iUnion]
      congr 1
      ext w
      conv_lhs => rw [← hVsub B hB0]
      simp
    rw [h17 D, h17 D']
    exact iSup_congr h16
  have h20 {G : Ω → E'} : m {w | (C w, G w) ∈ Z} = m {w | C w ≠ 0 ∧ (C w, G w) ∈ Z} +
      m {w | C w = 0 ∧ G w ∈ Prod.mk 0 ⁻¹' Z} := by
    rw [← measure_inter_add_sdiff {w | (C w, G w) ∈ Z} (hC hU0')]
    congr 2
    · ext w
      simp [and_comm]
    · ext w
      simp only [preimage_compl, mem_sdiff, mem_ofPred_eq, mem_compl_iff, mem_preimage,
        mem_singleton_iff, not_not]
      constructor
      · rintro ⟨h, h'⟩
        exact ⟨h', h' ▸ h⟩
      · rintro ⟨h, h'⟩
        exact ⟨by rwa [h], h⟩
  rw [h20, h20, h9 Z hZ, h15 _ (measurable_prodMk_left hZ) h0]

end MeasureTheory
