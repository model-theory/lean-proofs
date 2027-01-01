module

public import Formalized.P0102.Slow.Reembed
public import Formalized.P0102.PropertyU.Main

/-!
# Property (U) for defects of slow growth

Let `K` be a countable algebraically closed globally valued field with an element of positive
height whose defects have slow growth (for every `κ > 0` there are arbitrarily large ranks `r`
with defect at most `r ^ (1 + κ)`).

* `P0102.Slow.exists_volumeTheory`: the embedding metrics below a fixed one, with the lower
  volume, are a volume theory in the sense of `P0102.VolumeTheory`.
* `P0102.GVFHeight.propertyU_of_slowGrowth`: Theorem 5.14 of the paper on P0102 in the generality
  of the paper: `K` satisfies property (U).

The proofs are those of `Formalized.P0102.PropertyU.Theory` and `Formalized.P0102.PropertyU.Main`,
with the lower volume `P0102.Slow.lvol` in place of the upper one.
-/

@[expose] public noncomputable section

open Filter

universe w

namespace P0102.Slow

open EmbMetric

section Metric

variable {e : ℝ} {K : Type*} {F : Type*} [Field K] [Field F] [Algebra K F] {μ : Type*}
  {h : μ → F}

/-- The lower volume of a metric: the lower volume of its tuple, divided by `k ^ N`. -/
def lvolume (H : GVFHeight e K) (A : EmbMetric K h) : ℝ :=
  lvol H A.tuple / (A.den : ℝ) ^ (dimF K F + 1)

variable {ι κ : Type*} [Finite ι] [Finite κ]

/-- The lower volume does not change if entries are repeated. -/
theorem lvol_comp (H : GVFHeight e K) {g : κ → ι} (hg : Function.Surjective g) (a : ι → F) :
    lvol H (a ∘ g) = lvol H a := by
  simp only [lvol, secHeight_comp H hg]

/-- An embedding tuple with any finite index set and a denominator give a metric. -/
theorem exists_mk (H : GVFHeight e K) (ℓ : GVFHeight e F) {a : ι → F}
    (ha : IsEmb K a) {k : ℕ} (hk : 0 < k) (hb : Below K a (tpow h k)) :
    ∃ A : EmbMetric K h, A.height ℓ = ℓ.height a / k ∧
      lvolume H A = lvol H a / (k : ℝ) ^ (dimF K F + 1) := by
  let σ := (Finite.equivFin ι).symm
  have : Nonempty (Fin (Nat.card ι)) := ha.1.map σ.symm
  obtain ⟨m, hm, f, hf, hb⟩ := hb
  refine ⟨⟨Nat.card ι, a ∘ σ, k, hk, isEmb_comp σ.surjective ha, m, hm, f, hf, fun n s hs =>
    hb n s (W_comp (K := K) σ.surjective a (n * m) ▸ hs)⟩, ?_, ?_⟩
  · rw [EmbMetric.height, ℓ.height_comp_equiv]
  · rw [lvolume, lvol_comp H σ.surjective]

end Metric

section Main

variable {e : ℝ} {K : Type w} [Field K] [IsAlgClosed K] (H : GVFHeight e K)
  (hpos : ∃ x, 0 < H.ht x) (hslow : H.SlowGrowth) (R : Type w) [CommRing R] [IsDomain R]
  [Algebra K R] [Algebra.FiniteType K R] (ℓ : GVFHeight e (FractionRing R))
  (hℓ : ∀ {n : ℕ} (x : Fin n → K), ℓ.toFun (algebraMap K (FractionRing R) ∘ x) = H.toFun x)
  {μ : Type*} [Finite μ] {h : μ → FractionRing R}

include hpos hslow hℓ

/-- There is a metric of positive lower volume below `h`: the product of `h` and a constant tuple
`(γ, 1)` with `ht γ > 0`. -/
theorem exists_lvolume_pos (hh : IsEmb K h) : ∃ A : EmbMetric K h, 0 < lvolume H A := by
  have hF := trdeg_fractionRing_lt_aleph0 K R
  have ⟨γ, hγ⟩ := hpos
  have hγ0 : γ ≠ 0 := by
    rintro rfl
    exact hγ.ne' H.ht_zero
  have hc (j : Fin 2) : ![γ, 1] j ≠ 0 := by
    fin_cases j
    · exact hγ0
    · exact one_ne_zero
  have hc0 : ![γ, 1] ≠ 0 := fun h0 => hc 0 (congrFun h0 0)
  have hemb : IsEmb K (tmul h (algebraMap K (FractionRing R) ∘ ![γ, 1])) :=
    hh.tmul fun j => (map_ne_zero (algebraMap K (FractionRing R))).2 (hc j)
  obtain ⟨A, -, hA⟩ := exists_mk (h := h) H ℓ hemb one_pos
    (below_of_le fun n => by rw [W_tmul_const h hc0, W_tpow, one_mul])
  refine ⟨A, ?_⟩
  rw [hA, Nat.cast_one, one_pow, div_one]
  refine lt_of_lt_of_le ?_ (le_lvol_tmul_const H hpos hslow R ℓ hℓ hh hc)
  rw [H.height_pair]
  have := Deg_pos hF hh
  positivity

/-- Re-embedding for the metrics below `h`, with the lower volume. -/
theorem exists_reembed (A : EmbMetric K h) {s : ℝ} (hs : 0 ≤ s)
    (hA : 0 < lvolume H A - (dimF K (FractionRing R) + 1 : ℕ) * s * A.degree) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ P : EmbMetric K h,
      lvolume H A - (dimF K (FractionRing R) + 1 : ℕ) * s * A.degree - δ ≤ lvolume H P ∧
        P.height ℓ ≤ A.height ℓ - s + δ := by
  obtain ⟨m, a, k, hk, ha, hb⟩ := A
  simp only [lvolume, EmbMetric.degree, EmbMetric.height] at hA ⊢
  set d := dimF K (FractionRing R) with hd
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = lvol H a - (d + 1 : ℕ) * (k * s) * Deg K a := ⟨_, rfl⟩
  have hEk : lvol H a / (k : ℝ) ^ (d + 1) - (d + 1 : ℕ) * s * (Deg K a / (k : ℝ) ^ d) =
      E / (k : ℝ) ^ (d + 1) := by
    rw [hE, pow_succ]
    field_simp
  rw [hEk] at hA ⊢
  have hE0 : 0 < E := by
    by_contra h0
    exact absurd hA (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (not_lt.1 h0) (by positivity)))
  have hδk : 0 < δ * (k : ℝ) ^ (d + 1) := by positivity
  obtain ⟨δ₁, h1, h1E, h1δ⟩ : ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ < E ∧ δ₁ ≤ δ * (k : ℝ) ^ (d + 1) / 2 :=
    ⟨min (E / 2) (δ * (k : ℝ) ^ (d + 1) / 2), lt_min (by linarith) (by linarith),
      (min_le_left _ _).trans_lt (by linarith), min_le_right _ _⟩
  obtain ⟨δ₂, h2, h2k, h2δ⟩ : ∃ δ₂ : ℝ, 0 < δ₂ ∧ δ₂ ≤ δ * k ∧ δ₂ ≤ δ * (k : ℝ) ^ (d + 1) / 2 :=
    ⟨min (δ * k) (δ * (k : ℝ) ^ (d + 1) / 2), lt_min (by positivity) (by linarith),
      min_le_left _ _, min_le_right _ _⟩
  obtain ⟨m', p, k', hk0, hp, hpa, hev, hht⟩ := reembed H hpos hslow R ℓ hℓ ha
    (s := k * s) (by positivity) (v₀ := lvol H a - δ₁)
    (eventually_le_of_lt_lvol H R (by linarith)) (by rw [← hd]; linarith) h2
  rw [← hd] at hev
  have hvol := le_lvol H hpos hslow R ℓ hℓ hp hev
  have hk0' : (0 : ℝ) < k' := Nat.cast_pos.2 hk0
  refine ⟨⟨m', p, k * k', Nat.mul_pos hk hk0, hp, hpa.trans (below_tpow_tpow hb k')⟩, ?_, ?_⟩
  · simp only [Nat.cast_mul]
    rw [mul_pow, le_div_iff₀ (by positivity)]
    refine le_trans ?_ hvol
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [sub_mul, div_mul_cancel₀ _ (by positivity)]
    linarith
  · simp only [Nat.cast_mul]
    rw [mul_comm (k : ℝ), ← div_div, div_le_iff₀ hk']
    refine hht.trans ?_
    rw [add_mul, sub_mul, div_mul_cancel₀ _ hk'.ne']
    linarith

/-- Moving a metric below `h` in the direction of a tuple `B` of elements of `R`, with the lower
volume. -/
theorem exists_move {n : ℕ} {B : Fin n → R} (hB : ∃ i, B i ≠ 0) {g : R} (hg : g ≠ 0)
    (hBh : Below K (fun j : {j // B j ≠ 0} => algebraMap R (FractionRing R) (B j)) h)
    (A : EmbMetric K h) {t : ℚ} (ht : 0 < t) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (A' : EmbMetric K h) (φ : R →ₐ[K] K),
      (1 + t) * A'.height ℓ =
        A.height ℓ + t * ℓ.height (fun i => algebraMap R (FractionRing R) (B i)) ∧
      φ g ≠ 0 ∧ (∃ i, φ (B i) ≠ 0) ∧
      (dimF K (FractionRing R) + 1 : ℕ) * t * A.degree * H.height (fun i => φ (B i)) ≤
        (1 + t) ^ (dimF K (FractionRing R) + 1) * lvolume H A' + δ := by
  obtain ⟨m₀, a, k, hk, ha, hb⟩ := A
  set d := dimF K (FractionRing R) with hd
  -- the fraction `t = p / m`
  obtain ⟨p, m, hp, hm, htpm⟩ : ∃ p m : ℕ, 0 < p ∧ 0 < m ∧ (t : ℝ) = p / m := by
    refine ⟨t.num.toNat, t.den, by have := Rat.num_pos.2 ht; omega, t.den_pos, ?_⟩
    have h : ((t.num.toNat : ℤ) : ℝ) = (t.num : ℝ) := by
      rw [Int.toNat_of_nonneg (Rat.num_pos.2 ht).le]
    rw [Rat.cast_def, ← h, Int.cast_natCast]
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hp' : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  -- the nonzero entries of `B`, and their products
  let b : {j // B j ≠ 0} → FractionRing R := fun j => algebraMap R (FractionRing R) (B j)
  let BB : (Fin (p * k) → {j // B j ≠ 0}) → R := fun f => ∏ i, B (f i)
  have hJ : Nonempty {j // B j ≠ 0} := hB.elim fun i hi => ⟨⟨i, hi⟩⟩
  have hq : 0 < p * k := Nat.mul_pos hp hk
  have hBB0 (f) : BB f ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => (f i).2
  have hBB : (fun f => algebraMap R (FractionRing R) (BB f)) = tpow b (p * k) :=
    funext fun f => map_prod _ _ _
  have hbq (f) : tpow b (p * k) f ≠ 0 := by
    rw [← hBB]
    exact fun h0 => hBB0 f ((FaithfulSMul.algebraMap_eq_zero_iff R (FractionRing R)).1 h0)
  -- the point
  obtain ⟨φ, hφg, ⟨f₀, hf₀⟩, hφ⟩ := exists_point_le_lvol H hpos hslow R ℓ hℓ (ha.tpow hm) BB
    hBB0 hg (ε := δ * (k * m : ℝ) ^ (d + 1)) (by positivity)
  have hφBB (f) : φ (BB f) = ∏ i, φ (B (f i)) := map_prod _ _ _
  have hφ0 : (fun j : {j // B j ≠ 0} => φ (B j)) ≠ 0 := fun h0 =>
    hf₀ ((hφBB f₀).trans (Finset.prod_eq_zero (Finset.mem_univ ⟨0, hq⟩) (congrFun h0 _)))
  have hhφ : H.height (fun f => φ (BB f)) = (p * k : ℕ) * H.height (fun i => φ (B i)) := by
    rw [← height_nonzero H (map_zero φ) B, ← H.height_prod_pi hφ0]
    exact congrArg H.height (funext hφBB)
  rw [hBB, hhφ, Deg_tpow (trdeg_fractionRing_lt_aleph0 K R) a hm, ← hd] at hφ
  -- the new metric
  have hb0 : b ≠ 0 := fun h0 => hJ.elim fun j =>
    j.2 ((FaithfulSMul.algebraMap_eq_zero_iff R (FractionRing R)).1 (congrFun h0 j))
  have hbelow : Below K (tmul (tpow a m) (tpow b (p * k))) (tpow h (k * (m + p))) := by
    have h1 := (below_tmul (below_tpow_tpow hb m) (hBh.tpow (p * k))).trans
      (below_tmul_tpow h (k * m) (p * k))
    rwa [show k * m + p * k = k * (m + p) by ring] at h1
  obtain ⟨A', hA'h, hA'v⟩ := exists_mk H ℓ ((ha.tpow hm).tmul hbq)
    (Nat.mul_pos hk (Nat.add_pos_left hm p)) hbelow
  have hℓ' : ℓ.height (tmul (tpow a m) (tpow b (p * k))) = m * ℓ.height a +
      (p * k : ℕ) * ℓ.height (fun i => algebraMap R (FractionRing R) (B i)) := by
    rw [← height_nonzero ℓ (map_zero (algebraMap R (FractionRing R))) B,
      ← ℓ.height_prod_pi (ne_zero_of_isEmb ha), ← ℓ.height_prod_pi hb0]
    exact ℓ.height_prod (ne_zero_of_isEmb (ha.tpow hm)) fun h0 => hbq f₀ (congrFun h0 f₀)
  refine ⟨A', φ, ?_, hφg, ?_, ?_⟩
  · rw [hA'h, hℓ', htpm]
    simp only [EmbMetric.height]
    push_cast
    field_simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 hφ0
    exact ⟨j, hj⟩
  · rw [hA'v, htpm, ← hd]
    simp only [EmbMetric.degree]
    rw [← hd]
    push_cast at hφ ⊢
    exact move_aux hk' hm' hp' hφ

end Main

/-- Over an algebraically closed globally valued field with an element of positive height whose
defects have slow growth there is a volume theory for every height on a function field, every
nonzero tuple and every nonzero element. -/
theorem exists_volumeTheory {e : ℝ} {K : Type w} [Field K] [IsAlgClosed K]
    (H : GVFHeight e K) (hpos : ∃ x, 0 < H.ht x) (hslow : H.SlowGrowth) (R : Type w) [CommRing R]
    [IsDomain R] [Algebra K R] [Algebra.FiniteType K R] (ℓ : GVFHeight e (FractionRing R))
    (hℓ : ∀ {n : ℕ} (x : Fin n → K), ℓ.toFun (algebraMap K (FractionRing R) ∘ x) = H.toFun x)
    {n : ℕ} (B : Fin n → R) (g : R) (hg : g ≠ 0) (hB : ∃ i, B i ≠ 0) :
    Nonempty (VolumeTheory H R ℓ B g) := by
  obtain ⟨s, z, hz, hz1⟩ := EmbMetric.exists_isEmb K R
  let b : {j // B j ≠ 0} → FractionRing R := fun j => algebraMap R (FractionRing R) (B j)
  have : Nonempty {j // B j ≠ 0} := hB.elim fun i hi => ⟨⟨i, hi⟩⟩
  have hb (j) : b j ≠ 0 := fun h0 =>
    j.2 ((FaithfulSMul.algebraMap_eq_zero_iff R (FractionRing R)).1 h0)
  have hF := trdeg_fractionRing_lt_aleph0 K R
  exact ⟨{
    Metric := EmbMetric K (tmul z b)
    N := dimF K (FractionRing R) + 1
    one_le_N := Nat.le_add_left 1 _
    ht := EmbMetric.height ℓ
    vol := lvolume H
    deg := EmbMetric.degree
    ht_nonneg := EmbMetric.height_nonneg ℓ
    deg_pos := EmbMetric.degree_pos hF
    deg_bounded := ⟨Deg K (tmul z b), EmbMetric.degree_le hF⟩
    exists_vol_pos := exists_lvolume_pos H hpos hslow R ℓ hℓ (hz.tmul hb)
    reembed := fun A _ hs hA _ hδ => exists_reembed H hpos hslow R ℓ hℓ A hs hA hδ
    move := fun A _ ht _ hδ => exists_move H hpos hslow R ℓ hℓ hB hg
      (EmbMetric.below_tmul_self hz1 b) A ht hδ }⟩

end P0102.Slow

namespace P0102.GVFHeight

variable {e : ℝ} {K : Type w} [Field K] [IsAlgClosed K]

/-- Property (U) with the constant `3` for affine varieties over an algebraically closed globally
valued field with an element of positive height whose defects have slow growth. -/
theorem geomUc_of_slowGrowth (H : GVFHeight e K) (hpos : ∃ x, 0 < H.ht x)
    (hslow : H.SlowGrowth) : H.GeomUc 3 := by
  intro R _ _ _ _ ℓ hℓ n B g ε hε hg hB
  obtain ⟨T⟩ := Slow.exists_volumeTheory H hpos hslow R ℓ hℓ B g hg hB
  exact T.exists_point hB hε

/-- **Property (U)** (Theorem 5.14 of the paper on P0102): an algebraically closed globally valued
field with an element of positive height whose defects have slow growth satisfies property (U).
The paper states this for countable fields. -/
theorem propertyU_of_slowGrowth (H : GVFHeight e K) (hpos : ∃ x, 0 < H.ht x)
    (hslow : H.SlowGrowth) : H.PropertyU :=
  (H.geomUc_of_slowGrowth hpos hslow).propertyUc.propertyU hpos
    fun _ _ H' => H'.exists_extension_finiteDefects

end P0102.GVFHeight
