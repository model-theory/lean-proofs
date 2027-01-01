module

public import Formalized.P0160.LinearForms
public import Formalized.P0160.ResidueGauss

/-!
# The places that are trivial on the fields of two positions

Let `Γ` be a generic point of a plane curve over `T`, with the position `0`. Let `Φ l` be finitely
many polynomials in this point whose coefficients are functions of the position `p ≠ 0`, and let
`P r` be the points of the divisor of these polynomials
(`P0160.System.GenericPoint.exists_divisor`). We consider a number `m` and the function

`m * log (max l, |Φ l (x)|) - m * log (max l ν, |Φ l ν|) + log (max j, |size j|) -
  log (max j, |dist j|)`

on the places, where `size j` and `dist j` are the coefficients of the polynomials in
`P0160.System.RationalPoints.sizeFun` and `P0160.System.RationalPoints.distFun`. It vanishes at
almost every place that is trivial on the fields of the positions `0` and `p`
(`P0160.System.RationalPoints.ae_defect_eq_zero`).
-/

@[expose] public section

open P0102 MeasureTheory Function

universe w

namespace P0160.System

variable {e : ℝ} {S : System.{w} e} {a b : ℚ} {T : Subfield S.L}

theorem GenericPoint.D_pos (Γ : GenericPoint S a b T) : 0 < Γ.D := by
  rcases Nat.eq_zero_or_pos Γ.D with h | h
  · have h1 := Polynomial.eq_one_of_monic_natDegree_zero Γ.monic (Γ.natDegree_eq.trans h)
    have h2 : Γ.G = 1 := by
      simpa using congrArg (Polynomial.Bivariate.equivMvPolynomial T) h1
    have h3 := Γ.aeval_eq
    rw [h2, map_one] at h3
    exact absurd h3 one_ne_zero
  · exact h

/-- The values of the functions of the position belong to the field `acomp`. -/
theorem apply_mem_acomp (h0 : a < 0 ∧ 0 < b) {z : Pos a b → S.L} (hz : z ∈ rep S a b T)
    (p : Pos a b) : z p ∈ S.acomp a b T p :=
  rep_induction (P := fun z => z p ∈ S.acomp a b T p) (fun _ hc => le_acomp _ hc)
    (fun _ hy => sector_le_acomp _ (copy_mem h0 p.2.1 hy)) (fun _ _ => add_mem)
      (fun _ _ => mul_mem) hz

namespace RationalPoints

variable {Γ : GenericPoint S a b T} {𝔄 : Amalgam S a b T} (𝔓 : RationalPoints Γ 𝔄)

/-- The first coordinate of the generic point is different from the first coordinates of the
points. -/
theorem x_ne_pt (hK : S.sector a b ∅ ≤ T) (hT : T ≤ S.sector a b {0}) [IsAlgClosed T]
    (p : Pos a b) (r) : Γ.x 0 ≠ 𝔓.pt p r 0 := fun h =>
  Γ.x_notMem (mem_of_mem_acomp hK hT (Γ.x_mem 0)
    (h ▸ 𝔄.θ_mem p _ : Γ.x 0 ∈ S.acomp a b T p))

/-- The coefficients of the polynomials, as one family. -/
noncomputable def coefFun {k N : ℕ} (Φ : Fin k → Fin N × Fin Γ.D → rep S a b T)
    (i : Fin (Fintype.card (Fin k × (Fin N × Fin Γ.D)))) : Pos a b → S.L :=
  Φ ((Fintype.equivFin _).symm i).1 ((Fintype.equivFin _).symm i).2

theorem iSup_coefFun {k N : ℕ} (Φ : Fin k → Fin N × Fin Γ.D → rep S a b T)
    (v : AbsoluteValue S.L ℝ) (p : Pos a b) :
    ⨆ i, v (coefFun Φ i p) = ⨆ l, ⨆ ν, v ((Φ l ν : Pos a b → S.L) p) := by
  have h1 : ⨆ i, v (coefFun Φ i p) =
      ⨆ x : Fin k × (Fin N × Fin Γ.D), v ((Φ x.1 x.2 : Pos a b → S.L) p) :=
    (Fintype.equivFin (Fin k × (Fin N × Fin Γ.D))).symm.iSup_comp
      (g := fun x : Fin k × (Fin N × Fin Γ.D) => v ((Φ x.1 x.2 : Pos a b → S.L) p))
  rw [h1]
  refine le_antisymm (Real.iSup_le (fun x => ?_) (Real.iSup_nonneg fun l =>
    Real.iSup_nonneg fun ν => v.nonneg _))
      (Real.iSup_le (fun l => Real.iSup_le (fun ν => ?_) ?_) ?_)
  · exact (le_ciSup (f := fun ν => v ((Φ x.1 ν : Pos a b → S.L) p))
      (Set.finite_range _).bddAbove x.2).trans (le_ciSup
        (f := fun l => ⨆ ν, v ((Φ l ν : Pos a b → S.L) p)) (Set.finite_range _).bddAbove x.1)
  · exact le_ciSup (f := fun x : Fin k × (Fin N × Fin Γ.D) => v ((Φ x.1 x.2 : Pos a b → S.L) p))
      (Set.finite_range _).bddAbove (l, ν)
  · exact Real.iSup_nonneg fun _ => v.nonneg _
  · exact Real.iSup_nonneg fun _ => v.nonneg _

/-- The function of the places that vanishes at the places that are trivial on both fields. -/
noncomputable def defect (R : S.H.Repr) {k N : ℕ} (Φ : Fin k → Fin N × Fin Γ.D → rep S a b T)
    (m : ℕ) (u : S.L) (p : Pos a b) (w : R.Ω) : ℝ :=
  m * Real.log (⨆ l, R.abv w (Γ.polyVal (Φ l) p)) - m * Real.log (⨆ i, R.abv w (coefFun Φ i p)) +
    Real.log (⨆ j, R.abv w (𝔓.sizeFun u j p)) - Real.log (⨆ j, R.abv w (𝔓.distFun u Γ.x j p))

/-- The sizes and the distances at a place at which the residue of the generic point is
transcendental. -/
theorem size_eq_dist {v : AbsoluteValue S.L ℝ} (hv : IsNonarchimedean v)
    (h0v : ∀ c ∈ S.sector a b {0}, c ≠ 0 → v c = 1) {Ω : Subfield S.L}
    (hG : ∀ (N : ℕ) (c : Fin N × Fin Γ.D → S.L), (∀ ν, c ν ∈ Ω) →
      v (∑ ν, c ν * (Γ.x 0 ^ (ν.1 : ℕ) * Γ.x 1 ^ (ν.2 : ℕ))) = ⨆ ν, v (c ν)) {t z : S.L}
    (ht : t ∈ Ω) : max 1 (max (v t) (v z)) = max (v (Γ.x 0 - t)) (v (Γ.x 1 - z)) := by
  have hx1 (k) : v (Γ.x k) ≤ 1 := by
    by_cases h : Γ.x k = 0
    · rw [h, map_zero]
      exact zero_le_one
    · exact (h0v _ (Γ.x_mem k) h).le
  -- the first coordinate
  have h1 : v (Γ.x 0 - t) = max 1 (v t) := by
    let i₀ : Fin Γ.D := ⟨0, Γ.D_pos⟩
    have h2 := hG 2 (fun ν => if ν = (0, i₀) then -t else if ν = (1, i₀) then 1 else 0) fun ν => by
      split
      · exact neg_mem ht
      · split
        exacts [one_mem _, zero_mem _]
    have hne : ((0, i₀) : Fin 2 × Fin Γ.D) ≠ (1, i₀) := fun h => by simp at h
    have h3 : ∑ ν : Fin 2 × Fin Γ.D, (if ν = (0, i₀) then -t else if ν = (1, i₀) then 1 else 0) *
        (Γ.x 0 ^ (ν.1 : ℕ) * Γ.x 1 ^ (ν.2 : ℕ)) = Γ.x 0 - t := by
      rw [Finset.sum_eq_add (0, i₀) (1, i₀) hne (fun ν _ hν => by simp [hν.1, hν.2])
        (fun h => absurd (Finset.mem_univ _) h) fun h => absurd (Finset.mem_univ _) h]
      simp [i₀, hne.symm]
      ring
    rw [h3] at h2
    rw [h2]
    refine le_antisymm (Real.iSup_le (fun ν => ?_) (zero_le_one.trans (le_max_left _ _)))
      (max_le ?_ ?_)
    · split
      · rw [v.map_neg]
        exact le_max_right _ _
      · split
        · rw [map_one]
          exact le_max_left _ _
        · rw [map_zero]
          exact zero_le_one.trans (le_max_left _ _)
    · refine le_trans (le_of_eq ?_) (le_ciSup (f := fun ν : Fin 2 × Fin Γ.D =>
        v (if ν = (0, i₀) then -t else if ν = (1, i₀) then 1 else 0))
          (Set.finite_range _).bddAbove (1, i₀))
      simp [hne.symm]
    · refine le_trans (le_of_eq ?_) (le_ciSup (f := fun ν : Fin 2 × Fin Γ.D =>
        v (if ν = (0, i₀) then -t else if ν = (1, i₀) then 1 else 0))
          (Set.finite_range _).bddAbove (0, i₀))
      simp
  have h2 : v (Γ.x 1 - z) ≤ max 1 (v z) := by
    rw [sub_eq_add_neg]
    refine (hv _ _).trans ?_
    rw [v.map_neg]
    exact max_le_max (hx1 1) le_rfl
  rw [h1]
  refine le_antisymm (max_le (le_max_of_le_left (le_max_left _ _)) (max_le
    (le_max_of_le_left (le_max_right _ _)) ?_)) (max_le (max_le (le_max_left _ _)
      (le_max_of_le_right (le_max_left _ _))) (h2.trans (max_le (le_max_left _ _)
        (le_max_of_le_right (le_max_right _ _)))))
  rcases le_or_gt (v z) 1 with h3 | h3
  · exact h3.trans (le_max_of_le_left (le_max_left _ _))
  · refine le_max_of_le_right ?_
    have h4 := hv (Γ.x 1) (-(Γ.x 1 - z))
    rw [show Γ.x 1 + -(Γ.x 1 - z) = z by ring, v.map_neg] at h4
    exact (le_max_iff.1 h4).resolve_left (not_le.2 ((hx1 1).trans_lt h3))

/-- **The function vanishes at the places that are trivial on both fields.** -/
theorem ae_defect_eq_zero [Countable S.L] (R : S.H.Repr) (h0 : a < 0 ∧ 0 < b)
    (hK : S.sector a b ∅ ≤ T) (hT : T ≤ S.sector a b {0}) [IsAlgClosed T] {n : ℕ} {y : Fin n → S.L}
    (hyT : ∀ i, y i ∈ T) (hy : AlgebraicIndependent (S.sector a b ∅) y)
    (hTy : ∀ c ∈ T, IsAlgebraic (Algebra.adjoin (S.sector a b ∅) (Set.range y)) c) {k N : ℕ}
    {Φ : Fin k → Fin N × Fin Γ.D → rep S a b T} (hΦ : ∃ l ν, Φ l ν ≠ 0) {m : ℕ}
    (hm : ∀ (p : Pos a b) (v : AbsoluteValue S.L ℝ), IsNonarchimedean v →
      (∀ c ∈ S.sector a b {0}, c ≠ 0 → v c = 1) → (∀ c ∈ S.acomp a b T p, c ≠ 0 → v c = 1) →
        (⨆ l, v (Γ.polyVal (Φ l) p)) ^ m =
          ∏ r, max (v (Γ.x 0 - 𝔓.pt p r 0)) (v (Γ.x 1 - 𝔓.pt p r 1)))
    {u : S.L} (hu : u ∈ S.sector a b {0}) (hu0 : u ≠ 0) (p : Pos a b) :
    ∀ᵐ w ∂R.ν, IsTrivial R a b {0} w → IsTrivial R a b {p.1} w → 𝔓.defect R Φ m u p w = 0 := by
  have hGz : Polynomial.aevalAeval (Γ.x 0) (Γ.x 1)
      ((Polynomial.Bivariate.equivMvPolynomial T).symm Γ.G) = 0 := by
    rw [aevalAeval_equivMvPolynomial_symm]
    exact Γ.aeval_eq
  filter_upwards [ae_gauss R h0 hK hT hyT hy hTy (Γ.x_mem 0) (Γ.x_mem 1) Γ.x_notMem Γ.monic hGz
    Γ.linearIndependent p] with w hw h1 h2
  have hv : IsNonarchimedean (R.abv w) := h1.isNonarchimedean
  have hu1 : R.abv w u = 1 := h1.abv_eq_one hu hu0
  have hne (r) : Γ.x ≠ 𝔓.pt p r := fun h => 𝔓.x_ne_pt hK hT p r (congrFun h 0)
  have hpos (r) : 0 < max (R.abv w (Γ.x 0 - 𝔓.pt p r 0)) (R.abv w (Γ.x 1 - 𝔓.pt p r 1)) :=
    lt_max_of_lt_left ((R.abv w).pos (sub_ne_zero.2 (𝔓.x_ne_pt hK hT p r)))
  rw [defect, 𝔓.log_iSup_sizeFun _ hv, 𝔓.log_iSup_distFun _ hv hu0 hne]
  simp only [map_mul, hu1, one_mul]
  rcases hw h1 h2 with h3 | h3
  · -- the place is trivial on the algebraic closure of both fields
    have h3' (c : S.L) (hc : c ∈ S.acomp a b T p) (hc0 : c ≠ 0) : R.abv w c = 1 := by
      rw [← exp_lg R w hc0, h3 c hc, Real.exp_zero]
    have h4 : (m : ℝ) * Real.log (⨆ l, R.abv w (Γ.polyVal (Φ l) p)) =
        ∑ r, Real.log (max (R.abv w (Γ.x 0 - 𝔓.pt p r 0)) (R.abv w (Γ.x 1 - 𝔓.pt p r 1))) := by
      rw [← Real.log_pow, hm p _ hv (fun c hc hc0 => h1.abv_eq_one hc hc0) h3',
        Real.log_prod fun r _ => (hpos r).ne']
    have h5 : ⨆ i, R.abv w (coefFun Φ i p) = 1 := by
      obtain ⟨l, ν, hν⟩ := hΦ
      have h6 (l ν) : (Φ l ν : Pos a b → S.L) p ∈ S.acomp a b T p :=
        apply_mem_acomp h0 (Φ l ν).2 p
      refine le_antisymm (Real.iSup_le (fun i => ?_) zero_le_one) ?_
      · by_cases h : coefFun Φ i p = 0
        · rw [h, map_zero]
          exact zero_le_one
        · exact (h3' _ (h6 _ _) h).le
      · have h7 : (Φ l ν : Pos a b → S.L) p ≠ 0 := fun h =>
          hν (Subtype.ext (eq_zero_of_apply_eq_zero h0 hT (Φ l ν).2 h))
        refine (h3' _ (h6 l ν) h7).ge.trans (le_trans (le_of_eq ?_) (le_ciSup
          (f := fun i => R.abv w (coefFun Φ i p)) (Set.finite_range _).bddAbove
            (Fintype.equivFin _ (l, ν))))
        simp [coefFun]
    have h6 (r) : max 1 (max (R.abv w (𝔓.pt p r 0)) (R.abv w (𝔓.pt p r 1))) = 1 := by
      have h7 (k) : R.abv w (𝔓.pt p r k) ≤ 1 := by
        by_cases h : 𝔓.pt p r k = 0
        · rw [h, map_zero]
          exact zero_le_one
        · exact (h3' _ (𝔄.θ_mem p _) h).le
      exact max_eq_left (max_le (h7 0) (h7 1))
    rw [h4, h5]
    simp only [h6, Real.log_one, Finset.sum_const_zero]
    ring
  · -- the residue of the generic point is transcendental
    have h4 (r) := size_eq_dist hv (fun c hc hc0 => h1.abv_eq_one hc hc0) h3
      (t := 𝔓.pt p r 0) (z := 𝔓.pt p r 1) (𝔄.θ_mem p _)
    have h5 : ⨆ l, R.abv w (Γ.polyVal (Φ l) p) = ⨆ i, R.abv w (coefFun Φ i p) := by
      rw [iSup_coefFun]
      exact iSup_congr fun l => h3 N _ fun ν => apply_mem_acomp h0 (Φ l ν).2 p
    simp only [h4]
    rw [h5]
    ring

end RationalPoints

end P0160.System
