module

public import Formalized.P0086.Tame.Defect
public import Formalized.P0086.Tame.OrthogonalBasis
public import Formalized.P0086.Tame.Refinement
import Mathlib.Algebra.BigOperators.Field

/-!
# P0086: orthogonal bases and local degrees

Let `L` be a finite extension of a valued field `K`. A valuation of `L` is a norm on the
`K`-vector space `L`. We show that an orthogonal family of nonzero elements of `L` has at most
`e * f` elements (`P0086.Tame.IsOrthogonal.card_le_localDegree`), and that there is an orthogonal
family with `e * f` elements (`P0086.Tame.exists_isOrthogonal_localDegree`). So a henselian field is
defectless if and only if its finite extensions have orthogonal bases. An orthogonal family stays
orthogonal over an immediate extension of `K` (`P0086.Tame.IsOrthogonal.of_immediate`).
-/

@[expose] public section

open IsLocalRing Module ValuationSubring

namespace P0086.Tame

variable {K E Γ₀ : Type*} [Field K] [Field E] [Algebra K E] [LinearOrderedCommGroupWithZero Γ₀]
  (v : Valuation E Γ₀)

/-- A valuation is a norm. -/
theorem isNorm_valuation : IsNorm (v.comap (algebraMap K E)) v where
  eq_zero x hx := (map_eq_zero v).1 hx
  smul c x := by rw [Algebra.smul_def, map_mul, Valuation.comap_apply]
  add_le x y := v.map_add x y

variable {v}

/-- **Products of representatives of values and of residues.** Let the values of the elements `a i`
lie in different cosets of the value group of `K`, and let the residues of the units `b j` be
linearly independent over the residue field of `K`. Then the products are orthogonal. -/
theorem isOrthogonal_mul {I J : Type*} [Fintype I] [Fintype J] {a : I → E} {b : J → E}
    (ha0 : ∀ i, a i ≠ 0)
    (ha : ∀ i i', i ≠ i' → ∀ k : K, v (a i) ≠ v (algebraMap K E k) * v (a i'))
    (hb : ∀ k : J → K, (∀ j, v (algebraMap K E (k j)) ≤ 1) →
      (∃ j, v (algebraMap K E (k j)) = 1) → v (∑ j, k j • b j) = 1) :
    IsOrthogonal (v.comap (algebraMap K E)) v fun p : I × J => a p.1 * b p.2 := by
  classical
  have hb1 (j : J) : v (b j) = 1 := by
    have h1 := hb (Pi.single j 1) (fun i => ?_) ⟨j, by simp⟩
    · simpa [Pi.single_apply, ite_smul] using h1
    · by_cases h : i = j
      · subst h
        simp
      · simp [Pi.single_eq_of_ne h]
  refine ⟨fun p => mul_ne_zero (ha0 _) (v.ne_zero_iff.1 (by rw [hb1]; exact one_ne_zero)),
    fun c p => ?_⟩
  let s (i : I) : E := ∑ j, c (i, j) • b j
  -- the value of a combination of the `b j`
  have hs (i : I) : (∀ j, v (algebraMap K E (c (i, j))) ≤ v (s i)) ∧
      ∃ k : K, v (s i) = v (algebraMap K E k) := by
    by_cases h0 : ∀ j, c (i, j) = 0
    · refine ⟨fun j => by rw [h0, map_zero, map_zero]; exact zero_le, 0, ?_⟩
      simp [s, h0]
    push Not at h0
    obtain ⟨j₀, hj₀⟩ := h0
    obtain ⟨j₁, -, hmax⟩ := Finset.univ.exists_max_image
      (fun j => v (algebraMap K E (c (i, j)))) ⟨j₀, Finset.mem_univ _⟩
    have hne : v (algebraMap K E (c (i, j₁))) ≠ 0 := by
      intro h
      have h1 := hmax j₀ (Finset.mem_univ _)
      rw [h, nonpos_iff_eq_zero, map_eq_zero, map_eq_zero] at h1
      exact hj₀ h1
    have hc : c (i, j₁) ≠ 0 := by
      rintro h
      rw [h, map_zero, map_zero] at hne
      exact hne rfl
    have h1 := hb (fun j => c (i, j) / c (i, j₁)) (fun j => ?_)
      ⟨j₁, by rw [div_self hc, map_one, map_one]⟩
    · have h2 : s i = algebraMap K E (c (i, j₁)) * ∑ j, (c (i, j) / c (i, j₁)) • b j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Algebra.smul_def, Algebra.smul_def, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ hc]
      have h3 : v (s i) = v (algebraMap K E (c (i, j₁))) := by rw [h2, map_mul, h1, mul_one]
      exact ⟨fun j => h3 ▸ hmax j (Finset.mem_univ j), _, h3⟩
    · rw [map_div₀, map_div₀, div_le_one₀ (pos_iff_ne_zero.2 hne)]
      exact hmax j (Finset.mem_univ j)
  have hsum : ∑ p : I × J, c p • (a p.1 * b p.2) = ∑ i, a i * s i := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_smul_comm]
  -- the terms `a i * s i` have different values
  have hterm (i : I) : v (a i * s i) ≤ v (∑ i, a i * s i) := by
    obtain ⟨i₀, -, hmax⟩ := Finset.univ.exists_max_image (fun i => v (a i * s i))
      ⟨i, Finset.mem_univ _⟩
    refine (hmax i (Finset.mem_univ i)).trans ?_
    by_cases h0 : v (a i₀ * s i₀) = 0
    · rw [h0]
      exact zero_le
    refine (v.map_sum_eq_of_lt (f := fun i => a i * s i) (Finset.mem_univ i₀)
      fun i' hi' => ?_).ge
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hi'
    refine lt_of_le_of_ne (hmax i' (Finset.mem_univ i')) fun h => ?_
    obtain ⟨k, hk⟩ := (hs i₀).2
    obtain ⟨k', hk'⟩ := (hs i').2
    have h1 : v (s i') ≠ 0 := by
      intro h2
      rw [← h, map_mul, h2, mul_zero] at h0
      exact h0 rfl
    refine ha i' i₀ hi'.2 (k / k') ?_
    rw [map_div₀, map_div₀, ← hk, ← hk', div_mul_eq_mul_div, eq_div_iff h1, ← map_mul, h, map_mul,
      mul_comm]
  rw [hsum]
  refine le_trans ?_ (hterm p.1)
  rw [map_mul, map_mul, hb1, mul_one, mul_comm, Valuation.comap_apply]
  exact mul_le_mul_right ((hs p.1).1 p.2) _

/-- **Immediate extensions.** An orthogonal family over `K` is orthogonal over `K'` if every
nonzero element of `K'` has the leading term of an element of `K`. -/
theorem IsOrthogonal.of_immediate {K' ι : Type*} [Field K'] [Algebra K' E] [Fintype ι] {e : ι → E}
    (he : IsOrthogonal (v.comap (algebraMap K E)) v e)
    (h : ∀ x : K', x ≠ 0 → ∃ y : K,
      v (algebraMap K' E x - algebraMap K E y) < v (algebraMap K' E x)) :
    IsOrthogonal (v.comap (algebraMap K' E)) v e := by
  classical
  refine ⟨he.1, fun c i => ?_⟩
  have hy (i : ι) : ∃ y : K, v (algebraMap K E y) = v (algebraMap K' E (c i)) ∧
      (c i ≠ 0 → v (algebraMap K' E (c i) - algebraMap K E y) < v (algebraMap K' E (c i))) := by
    by_cases h0 : c i = 0
    · exact ⟨0, by simp [h0], fun h1 => absurd h0 h1⟩
    · obtain ⟨y, hy⟩ := h _ h0
      refine ⟨y, ?_, fun _ => hy⟩
      conv_lhs => rw [← sub_sub_cancel (algebraMap K' E (c i)) (algebraMap K E y)]
      exact v.map_sub_eq_of_lt_left hy
  choose y hyv hy using hy
  obtain ⟨i₀, -, hmax⟩ := Finset.univ.exists_max_image
    (fun i => v (algebraMap K' E (c i)) * v (e i)) ⟨i, Finset.mem_univ _⟩
  rw [Valuation.comap_apply]
  refine (hmax i (Finset.mem_univ i)).trans ?_
  by_cases h0 : v (algebraMap K' E (c i₀)) * v (e i₀) = 0
  · rw [h0]
    exact zero_le
  by_contra! hlt
  -- the difference of the two combinations is small
  have h1 : v (∑ j, c j • e j - ∑ j, y j • e j) < v (algebraMap K' E (c i₀)) * v (e i₀) := by
    rw [← Finset.sum_sub_distrib]
    refine v.map_sum_lt h0 fun j _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def, ← sub_mul, map_mul]
    by_cases hj : c j = 0
    · have h2 : algebraMap K E (y j) = 0 := by
        have h3 := hyv j
        rwa [hj, map_zero, map_zero, map_eq_zero] at h3
      rw [hj, h2, map_zero, sub_zero, map_zero, zero_mul]
      exact pos_iff_ne_zero.2 h0
    · refine lt_of_lt_of_le ?_ (hmax j (Finset.mem_univ j))
      exact mul_lt_mul_of_pos_right (hy j hj) (pos_iff_ne_zero.2 (v.ne_zero_iff.2 (he.1 j)))
  have h2 := he.2 y i₀
  rw [Valuation.comap_apply, hyv] at h2
  refine absurd (h2.trans_lt ?_) (lt_irrefl _)
  rw [show ∑ j, y j • e j = ∑ j, c j • e j - (∑ j, c j • e j - ∑ j, y j • e j) by abel]
  exact v.map_sub_lt hlt h1

section Extension

variable {L : Type*} [Field L] [Algebra K L] [Algebra L E] [IsScalarTower K L E]
  [FiniteDimensional K L]

omit [FiniteDimensional K L] in
/-- A linearly independent family of residues. -/
theorem valuation_sum_eq_one_of_linearIndependent {O : ValuationSubring E} {J : Type*} [Fintype J]
    {b : J → O.comap (algebraMap L E)}
    (hb : LinearIndependent (ResidueField ((O.comap (algebraMap L E)).comap (algebraMap K L)))
      fun j => residue _ (b j)) {k : J → K} (hk : ∀ j, O.valuation (algebraMap K E (k j)) ≤ 1)
    (hk1 : ∃ j, O.valuation (algebraMap K E (k j)) = 1) :
    O.valuation (∑ j, k j • algebraMap L E (b j)) = 1 := by
  let W := O.comap (algebraMap L E)
  let A := W.comap (algebraMap K L)
  have hkA (j : J) : k j ∈ A := by
    change algebraMap L E (algebraMap K L (k j)) ∈ O
    rw [← IsScalarTower.algebraMap_apply, ← O.valuation_le_one_iff]
    exact hk j
  let y : W := ∑ j, algebraMap A W ⟨k j, hkA j⟩ * b j
  have hy : ∑ j, k j • algebraMap L E (b j) = algebraMap L E y := by
    have h1 : (y : L) = ∑ j, algebraMap K L (k j) * (b j : L) := map_sum W.subtype _ _
    rw [h1, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, ← IsScalarTower.algebraMap_apply, Algebra.smul_def]
  rw [hy]
  refine le_antisymm ((O.valuation_le_one_iff _).2 y.2) (not_lt.1 fun hlt => ?_)
  have h1 : residue W y = 0 := by
    rw [residue_eq_zero_iff, valuation_lt_one_iff, ← map_one W.valuation,
      ← valuation_algebraMap_lt_iff (rfl : O.comap (algebraMap L E) = W), map_one, map_one]
    exact hlt
  have h2 : ∑ j, residue A ⟨k j, hkA j⟩ • residue W (b j) = 0 := by
    rw [← h1, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, ResidueField.algebraMap_residue, map_mul]
  obtain ⟨j, hj⟩ := hk1
  have h3 := Fintype.linearIndependent_iff.1 hb _ h2 j
  rw [residue_eq_zero_iff, valuation_lt_one_iff, ← map_one A.valuation,
    ← valuation_algebraMap_lt_iff (rfl : W.comap (algebraMap K L) = A),
    ← valuation_algebraMap_lt_iff (rfl : O.comap (algebraMap L E) = W), map_one, map_one, map_one,
    ← IsScalarTower.algebraMap_apply, hj] at h3
  exact lt_irrefl _ h3

/-- **An orthogonal family with `e * f` elements.** -/
theorem exists_isOrthogonal_localDegree (O : ValuationSubring E) :
    ∃ e : Fin ((O.comap (algebraMap L E)).localDegree K) → L,
      IsOrthogonal (O.valuation.comap (algebraMap K E)) O.valuation
        fun i => algebraMap L E (e i) := by
  classical
  let W := O.comap (algebraMap L E)
  let Q := W.ValueGroupˣ ⧸ W.valueGroupSubgroup K
  have hfin : Finite Q := by
    have := finiteIndex_valueGroupSubgroup (K := K) W
    exact Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype Q := Fintype.ofFinite Q
  -- representatives of the values
  have ha (q : Q) : ∃ x : L, x ≠ 0 ∧ W.valuation x = (q.out : W.ValueGroupˣ) := by
    obtain ⟨x, hx⟩ := W.valuation_surjective (q.out : W.ValueGroupˣ)
    refine ⟨x, ?_, hx⟩
    rintro rfl
    rw [map_zero] at hx
    exact (q.out).ne_zero hx.symm
  choose a ha0 ha using ha
  -- a basis of the residue field
  have : FiniteDimensional (ResidueField (W.comap (algebraMap K L))) (ResidueField W) :=
    finiteDimensional_residueField _ _
  let β := finBasis (ResidueField (W.comap (algebraMap K L))) (ResidueField W)
  choose b hb using fun j => residue_surjective (R := W) (β j)
  have h1 : IsOrthogonal (O.valuation.comap (algebraMap K E)) O.valuation
      fun p : Q × Fin _ => algebraMap L E (a p.1) * algebraMap L E (b p.2) := by
    refine isOrthogonal_mul (a := fun q => algebraMap L E (a q))
      (b := fun j => algebraMap L E (b j))
      (fun q => (map_ne_zero_iff _ (algebraMap L E).injective).2 (ha0 q))
      (fun q q' hqq' k hk => hqq' ?_) fun k hk hk1 => ?_
    · rw [IsScalarTower.algebraMap_apply K L E, ← map_mul, ← map_mul,
        valuation_algebraMap_eq_iff (rfl : O.comap (algebraMap L E) = W), map_mul, ha, ha] at hk
      have hk0 : k ≠ 0 := by
        rintro rfl
        rw [map_zero, map_zero, zero_mul] at hk
        exact q.out.ne_zero hk
      rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q', eq_comm, QuotientGroup.eq,
        mem_valueGroupSubgroup_iff]
      refine ⟨k, hk0, ?_⟩
      rw [Units.val_mul, Units.val_inv_eq_inv_val, hk, mul_comm (W.valuation _),
        inv_mul_cancel_left₀ q'.out.ne_zero]
    · refine valuation_sum_eq_one_of_linearIndependent ?_ hk hk1
      have h5 : (fun j => residue W (b j)) = β := funext hb
      exact h5 ▸ β.linearIndependent
  have hcard : Fintype.card (Q × Fin (finrank (ResidueField (W.comap (algebraMap K L)))
      (ResidueField W))) = W.localDegree K := by
    rw [Fintype.card_prod, Fintype.card_fin, localDegree, residueDegreeOver_def,
      ramificationIndexOver_def, Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  let ε := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun i => a (ε i).1 * b (ε i).2, ?_⟩
  have h2 := h1.comp ε.injective
  simpa only [Function.comp_def, ← map_mul] using h2

/-- **An orthogonal family has at most `e * f` elements.** -/
theorem IsOrthogonal.card_le_localDegree {ι : Type*} [Fintype ι] {O : ValuationSubring E}
    {e : ι → L} (he : IsOrthogonal (O.valuation.comap (algebraMap K E)) O.valuation
      fun i => algebraMap L E (e i)) :
    Fintype.card ι ≤ (O.comap (algebraMap L E)).localDegree K := by
  classical
  let W := O.comap (algebraMap L E)
  let A := W.comap (algebraMap K L)
  let Q := W.ValueGroupˣ ⧸ W.valueGroupSubgroup K
  have hfin : Finite Q := by
    have := finiteIndex_valueGroupSubgroup (K := K) W
    exact Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype Q := Fintype.ofFinite Q
  have : FiniteDimensional (ResidueField A) (ResidueField W) := finiteDimensional_residueField _ _
  have he0 (i : ι) : e i ≠ 0 := fun h => he.1 i (by simp [h])
  have hv0 (i : ι) : W.valuation (e i) ≠ 0 := W.valuation.ne_zero_iff.2 (he0 i)
  let q (i : ι) : Q := QuotientGroup.mk (Units.mk0 _ (hv0 i))
  -- the vectors whose values lie in one coset
  have hfib (i₀ : ι) : (Finset.univ.filter fun i => q i = q i₀).card ≤
      finrank (ResidueField A) (ResidueField W) := by
    let T := {i : ι // q i = q i₀}
    have hk (i : T) : ∃ k : K, k ≠ 0 ∧
        W.valuation (algebraMap K L k * e i) = W.valuation (e i₀) := by
      have h1 := QuotientGroup.eq.1 i.2
      obtain ⟨k, hk0, hk⟩ := W.mem_valueGroupSubgroup_iff.1 h1
      refine ⟨k, hk0, ?_⟩
      rw [map_mul, hk, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_mk0,
        mul_comm, mul_inv_cancel_left₀ (hv0 i)]
    choose k hk0 hk using hk
    have huW (i : T) : algebraMap K L (k i) * e i / e i₀ ∈ W := by
      rw [← W.valuation_le_one_iff, map_div₀, hk, div_self (hv0 i₀)]
    have hli : LinearIndependent (ResidueField A) fun i : T => residue W ⟨_, huW i⟩ := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      choose l hl using fun i => residue_surjective (R := A) (g i)
      -- the combination has a small value
      have h1 : W.valuation ((∑ i : T, algebraMap K L (l i * k i) * e i) / e i₀) < 1 := by
        have h2 : residue W (∑ i : T, algebraMap A W (l i) * ⟨_, huW i⟩) = 0 := by
          rw [map_sum, ← hg]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_mul, ← hl, Algebra.smul_def, ResidueField.algebraMap_residue]
        rw [residue_eq_zero_iff, valuation_lt_one_iff] at h2
        have h3 : ((∑ i : T, algebraMap A W (l i) * ⟨_, huW i⟩ : W) : L) =
            ∑ i : T, algebraMap K L (l i) * (algebraMap K L (k i) * e i / e i₀) :=
          map_sum W.subtype _ _
        rw [h3] at h2
        convert h2 using 2
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul]
        ring
      rw [map_div₀, div_lt_one₀ (pos_iff_ne_zero.2 (hv0 i₀))] at h1
      have h4 := (he.comp (g := ((↑) : T → ι)) Subtype.val_injective).2 (fun i => l i * k i) i
      have h5 : ∑ i : T, ((l i : K) * k i) • algebraMap L E (e i) =
          algebraMap L E (∑ i : T, algebraMap K L (l i * k i) * e i) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Algebra.smul_def, map_mul (algebraMap L E), ← IsScalarTower.algebraMap_apply]
      have h6 : O.valuation (algebraMap L E (algebraMap K L (l i) * (algebraMap K L (k i) * e i))) <
          O.valuation (algebraMap L E (e i₀)) := by
        refine lt_of_le_of_lt (le_of_eq_of_le ?_ (h4.trans_eq (congrArg O.valuation h5))) ?_
        · rw [Valuation.comap_apply, ← map_mul]
          congr 1
          rw [map_mul, map_mul, map_mul, ← IsScalarTower.algebraMap_apply,
            ← IsScalarTower.algebraMap_apply, mul_assoc]
          rfl
        · exact (valuation_algebraMap_lt_iff (rfl : O.comap (algebraMap L E) = W)).2 h1
      rw [valuation_algebraMap_lt_iff (rfl : O.comap (algebraMap L E) = W), map_mul, hk] at h6
      rw [← hl, residue_eq_zero_iff, valuation_lt_one_iff, ← map_one A.valuation,
        ← valuation_algebraMap_lt_iff (rfl : W.comap (algebraMap K L) = A), map_one, map_one]
      by_contra! h7
      exact absurd h6 (not_lt.2 (le_mul_of_one_le_left zero_le h7))
    have h1 := hli.fintype_card_le_finrank
    rwa [Fintype.card_subtype] at h1
  have h1 := Finset.card_le_mul_card_image (s := Finset.univ) (f := q)
    (finrank (ResidueField A) (ResidueField W)) fun r hr => by
      obtain ⟨i₀, -, rfl⟩ := Finset.mem_image.1 hr
      exact hfib i₀
  rw [Finset.card_univ] at h1
  refine h1.trans ?_
  rw [localDegree, mul_comm, residueDegreeOver_def, ramificationIndexOver_def,
    Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  exact Nat.mul_le_mul_right _ (Finset.card_le_univ _)

end Extension

end P0086.Tame
