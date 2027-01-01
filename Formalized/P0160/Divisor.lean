module

public import Formalized.P0160.CurveIdeal
public import Formalized.P0160.GenericFamily

/-!
# The divisor of finitely many functions on a curve, for all positions

Let `X` be a generic point of a plane curve over `T`, with the position `0`. We consider finitely
many polynomials in this point whose coefficients are functions of the position `p ≠ 0`. There are
finitely many points `P r` of the curve over the common field `Ω` of all positions, which are not
defined over `T`, such that at every place that is trivial on the field of the position `0` and on
the algebraic closure of `T` and the field of the position `p` a power of the largest absolute value
of the polynomials is the product of the distances from `X` to the images of the points
(`P0160.System.GenericPoint.exists_divisor`). Moreover the product of the linear forms that belong
to the points is defined over the ring of the functions of the position, up to a factor.
-/

@[expose] public section

open MvPolynomial P0102 Function

universe w

namespace P0160.System

variable {e : ℝ} {S : System.{w} e} {a b : ℚ} {T : Subfield S.L}

namespace GenericPoint

variable (X : GenericPoint S a b T) (𝔄 : Amalgam S a b T)

/-- The generic point over the algebraic closure of `T` and the field of the position `p`. -/
theorem linearIndependent_acomp (hK : S.sector a b ∅ ≤ T) (hT : T ≤ S.sector a b {0})
    [IsAlgClosed T] (p : Pos a b) : LinearIndependent (S.acomp a b T p)
      fun ν : ℕ × Fin X.D => X.x 0 ^ ν.1 * X.x 1 ^ (ν.2 : ℕ) :=
  linearIndependent_extend (le_acomp _) X.monic X.aeval_eq X.linearIndependent
    (transcendental_acomp hK hT (X.x_mem 0) X.x_notMem p)

/-- The value of a linear combination of monomials with coefficients in the ring of the functions of
the position. -/
noncomputable def polyVal {N : ℕ} (Φ : Fin N × Fin X.D → rep S a b T) (p : Pos a b) : S.L :=
  ∑ ν, (Φ ν : Pos a b → S.L) p * (X.x 0 ^ (ν.1 : ℕ) * X.x 1 ^ (ν.2 : ℕ))

theorem polyVal_ne_zero (h0 : a < 0 ∧ 0 < b) (hK : S.sector a b ∅ ≤ T)
    (hT : T ≤ S.sector a b {0}) [IsAlgClosed T] {N : ℕ} {Φ : Fin N × Fin X.D → rep S a b T}
    {ν : Fin N × Fin X.D} (hν : Φ ν ≠ 0) (p : Pos a b) : X.polyVal Φ p ≠ 0 := by
  intro h
  have hinj : Injective fun ν : Fin N × Fin X.D => ((ν.1 : ℕ), ν.2) := fun ν ν' h => by
    obtain ⟨h4, h5⟩ := Prod.mk.inj h
    exact Prod.ext (Fin.ext h4) h5
  have hmem (ν) : (Φ ν : Pos a b → S.L) p ∈ S.acomp a b T p := by
    refine rep_induction (P := fun z => z p ∈ S.acomp a b T p) (fun c hc => le_acomp _ hc)
      (fun y hy => sector_le_acomp _ (copy_mem h0 p.2.1 hy)) (fun _ _ => add_mem)
        (fun _ _ => mul_mem) (Φ ν).2
  have h1 := Fintype.linearIndependent_iff.1 ((X.linearIndependent_acomp hK hT p).comp _ hinj)
    (fun ν => ⟨_, hmem ν⟩) h ν
  exact hν (Subtype.ext (eq_zero_of_apply_eq_zero h0 hT (Φ ν).2 (congrArg Subtype.val h1)))

/-- **The divisor.** -/
theorem exists_divisor (h0 : a < 0 ∧ 0 < b) (hK : S.sector a b ∅ ≤ T) (hT : T ≤ S.sector a b {0})
    [IsAlgClosed T] {k N : ℕ} {Φ : Fin k → Fin N × Fin X.D → rep S a b T}
    (hΦ : ∃ l ν, Φ l ν ≠ 0) : ∃ (m s : ℕ) (P : Fin s → Fin 2 → 𝔄.Ω) (δ : rep S a b T)
      (Q : MvPolynomial (Fin 3) (rep S a b T)), 0 < m ∧ (∀ r, X.IsPoint 𝔄 (P r)) ∧ 𝔄.ι δ ≠ 0 ∧
        map 𝔄.ι Q = C (𝔄.ι δ) * ∏ r, (MvPolynomial.X 0 + MvPolynomial.X 1 * C (P r 0) +
          MvPolynomial.X 2 * C (P r 1)) ∧
        ∀ (p : Pos a b) (v : AbsoluteValue S.L ℝ), IsNonarchimedean v →
          (∀ c ∈ S.sector a b {0}, c ≠ 0 → v c = 1) → (∀ c ∈ S.acomp a b T p, c ≠ 0 → v c = 1) →
            (⨆ l, v (X.polyVal (Φ l) p)) ^ m =
              ∏ r, max (v (X.x 0 - 𝔄.θ p (P r 0))) (v (X.x 1 - 𝔄.θ p (P r 1))) := by
  classical
  let p₀ : Pos a b := ⟨b / 2, ⟨by linarith, by linarith⟩, by linarith [h0.2]⟩
  let G' : MvPolynomial (Fin 2) 𝔄.Ω := map 𝔄.const X.G
  let f (l : Fin k) : MvPolynomial (Fin 2) 𝔄.Ω :=
    ∑ ν, C (𝔄.ι (Φ l ν)) * (MvPolynomial.X 0 ^ (ν.1 : ℕ) * MvPolynomial.X 1 ^ (ν.2 : ℕ))
  have hG'm : ((Polynomial.Bivariate.equivMvPolynomial 𝔄.Ω).symm G').Monic := by
    rw [equivMvPolynomial_symm_map]
    exact X.monic.map _
  have hG'd : ((Polynomial.Bivariate.equivMvPolynomial 𝔄.Ω).symm G').natDegree = X.D := by
    rw [equivMvPolynomial_symm_map, X.monic.natDegree_map]
    exact X.natDegree_eq
  -- the values at the generic point
  have hevalT (ξ : 𝔄.Ω →+* S.L) (hξ : ∀ c, ξ (𝔄.const c) = c) (Ψ : MvPolynomial (Fin 2) T) :
      eval₂ ξ X.x (map 𝔄.const Ψ) = aeval X.x Ψ := by
    rw [eval₂_map, aeval_def]
    congr 1
    exact RingHom.ext hξ
  have hevalf (ξ : 𝔄.Ω →+* S.L) (p : Pos a b)
      (hξ : ∀ z : rep S a b T, ξ (𝔄.ι z) = (z : Pos a b → S.L) p) (l) :
      eval₂ ξ X.x (f l) = X.polyVal (Φ l) p := by
    rw [← MvPolynomial.coe_eval₂Hom, map_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    simp only [map_mul, map_pow, MvPolynomial.coe_eval₂Hom, eval₂_C, eval₂_X, hξ]
  -- the equation generates a prime ideal over the common field
  let _ : Algebra 𝔄.Ω S.L := (𝔄.θ p₀).toAlgebra
  have hx : aeval X.x G' = 0 := (hevalT _ (𝔄.θ_const p₀) X.G).trans X.aeval_eq
  have hli : LinearIndependent 𝔄.Ω fun ν : ℕ × Fin X.D => X.x 0 ^ ν.1 * X.x 1 ^ (ν.2 : ℕ) := by
    have h1 := X.linearIndependent_acomp hK hT p₀
    rw [linearIndependent_iff'] at h1 ⊢
    intro s c hc ν hν
    have h2 := h1 s (fun ν => ⟨𝔄.θ p₀ (c ν), 𝔄.θ_mem p₀ _⟩) hc ν hν
    exact (map_eq_zero (𝔄.θ p₀)).1 (congrArg Subtype.val h2)
  have hprime := isPrime_span hG'm hG'd hx hli
  have hf : ∃ l, f l ∉ Ideal.span {G'} := by
    obtain ⟨l, ν, hν⟩ := hΦ
    refine ⟨l, fun h => ?_⟩
    have h1 := (aeval_eq_zero_iff_mem_span hG'm hG'd hx hli (f l)).2 h
    exact X.polyVal_ne_zero h0 hK hT hν p₀ ((hevalf _ p₀ (𝔄.θ_ι p₀) l).symm.trans h1)
  obtain ⟨n, P, hP, hPf⟩ := exists_points_iSup_eq.{w, w} hprime hf
  -- the points that are not defined over `T`
  let I := {r : Fin n // P r 0 ∉ Set.range 𝔄.const}
  let E := Fintype.equivFin I
  obtain ⟨m, σ, hm, hσ, δ, Q, hδ, hQ⟩ := 𝔄.exists_conjugates fun i => P (E.symm i).1
  have hσc (j c) : σ j (𝔄.const c) = 𝔄.const c := hσ j _
  let E' := finProdFinEquiv (m := m) (n := Fintype.card I)
  refine ⟨m, m * Fintype.card I, fun r k => σ (E'.symm r).1 (P (E.symm (E'.symm r).2).1 k), δ, Q,
    hm, fun r => ⟨?_, ?_⟩, hδ, ?_, fun p v hv hv0 hvp => ?_⟩
  · have h1 := congrArg (σ (E'.symm r).1) (hP (E.symm (E'.symm r).2).1)
    rw [map_zero, eval_map, ← MvPolynomial.coe_eval₂Hom, ← RingHom.comp_apply,
      MvPolynomial.comp_eval₂Hom, RingHom.ext (f := (σ (E'.symm r).1).comp 𝔄.const)
        (g := 𝔄.const) (hσc _)] at h1
    exact h1
  · rintro ⟨c, hc⟩
    refine (E.symm (E'.symm r).2).2 ⟨c, (σ (E'.symm r).1).injective ?_⟩
    rw [hσc]
    exact hc
  · rw [hQ]
    congr 1
    exact (E'.symm.prod_comp fun x => MvPolynomial.X 0 +
      MvPolynomial.X 1 * C (σ x.1 (P (E.symm x.2).1 0)) +
        MvPolynomial.X 2 * C (σ x.1 (P (E.symm x.2).1 1))).symm
  · -- the formula for one conjugate
    have h1 (j : Fin m) : ⨆ l, v (X.polyVal (Φ l) p) =
        ∏ i : Fin (Fintype.card I), max (v (X.x 0 - 𝔄.θ p (σ j (P (E.symm i).1 0))))
          (v (X.x 1 - 𝔄.θ p (σ j (P (E.symm i).1 1)))) := by
      let ξ : 𝔄.Ω →+* S.L := (𝔄.θ p).comp (σ j)
      have hξ (c) : ξ (𝔄.const c) = c := by
        change 𝔄.θ p (σ j _) = _
        rw [hσc, 𝔄.θ_const]
      have hv1 {c : S.L} (hc : c ∈ S.sector a b {0}) : v c ≤ 1 := by
        by_cases h : c = 0
        · rw [h, map_zero]
          exact zero_le_one
        · exact (hv0 c hc h).le
      have hplace : PlaceAt G' ξ v X.x :=
        { nonarchimedean := hv
          trivial := fun c hc => hvp _ (𝔄.θ_mem p _) ((map_ne_zero ξ).2 hc)
          integral := fun k => hv1 (X.x_mem k)
          eval_eq := (hevalT ξ hξ X.G).trans X.aeval_eq
          eval_pderiv := by
            rw [pderiv_map, hevalT ξ hξ]
            refine hv0 _ ?_ X.aeval_pderiv
            rw [aeval_def, eval₂_eq]
            exact sum_mem fun d _ => mul_mem (hT (X.G.pderiv 1 |>.coeff d).2)
              (prod_mem fun k _ => pow_mem (X.x_mem k) _) }
      have h2 := hPf S.L ξ v X.x hplace
      simp only [hevalf ξ p fun z => by
        change 𝔄.θ p (σ j _) = _
        rw [hσ, 𝔄.θ_ι]] at h2
      rw [h2, E.symm.prod_comp fun r : I => max (v (X.x 0 - 𝔄.θ p (σ j (P r.1 0))))
        (v (X.x 1 - 𝔄.θ p (σ j (P r.1 1)))),
        ← Finset.prod_filter_mul_prod_filter_not Finset.univ
          fun r => P r 0 ∉ Set.range 𝔄.const]
      rw [Finset.prod_eq_one (s := Finset.univ.filter fun r => ¬ P r 0 ∉ Set.range 𝔄.const)
        fun r hr => ?_, mul_one]
      · exact Finset.prod_subtype _ (by simp) _
      · obtain ⟨c, hc⟩ := not_not.1 (Finset.mem_filter.1 hr).2
        refine le_antisymm (hplace.distAt_le_one _) (le_max_of_le_left (Eq.ge ?_))
        rw [← hc, hξ]
        exact hv0 _ (sub_mem (X.x_mem 0) (hT c.2))
          (sub_ne_zero.2 fun h => X.x_notMem (h ▸ c.2))
    have h3 : (⨆ l, v (X.polyVal (Φ l) p)) ^ m = ∏ j : Fin m,
        ∏ i : Fin (Fintype.card I), max (v (X.x 0 - 𝔄.θ p (σ j (P (E.symm i).1 0))))
          (v (X.x 1 - 𝔄.θ p (σ j (P (E.symm i).1 1)))) := by
      rw [Finset.prod_congr rfl fun j _ => (h1 j).symm, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    rw [h3, ← Fintype.prod_prod_type' fun (j : Fin m) (i : Fin (Fintype.card I)) =>
      max (v (X.x 0 - 𝔄.θ p (σ j (P (E.symm i).1 0))))
        (v (X.x 1 - 𝔄.θ p (σ j (P (E.symm i).1 1))))]
    exact (E'.symm.prod_comp fun x : Fin m × Fin (Fintype.card I) =>
      max (v (X.x 0 - 𝔄.θ p (σ x.1 (P (E.symm x.2).1 0))))
        (v (X.x 1 - 𝔄.θ p (σ x.1 (P (E.symm x.2).1 1))))).symm

end GenericPoint

end P0160.System
