module

public import Formalized.P0096.GeneralType.Hensel
public import Formalized.P0096.Free
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# P0096: power series over an ultrapower

A root of a polynomial equation in the ring of power series over an ultrapower of `Ω` is
approximated by roots of the corresponding equations over `Ω` for almost all indices. The
approximate roots are the truncations, and Hensel's lemma improves them to roots.

## Main definitions

* `P0096.hypD`: the derivative of the equation of a hypersurface with respect to the last variable.

## Main statements

* `P0096.GenPt.hypD_ne_zero`: this derivative does not vanish at a generic point.
* `P0096.exists_power_series_roots`: the approximation.
-/

@[expose] public section

namespace P0096

open Filter

/-! ### The derivative of the equation -/

section Derivative

variable {A A' : Type} [CommRing A] [CommRing A'] {r d s : ℕ}

/-- The derivative of the equation of a hypersurface with respect to the last variable. -/
def hypD (α : Fin s → Fin r → ℕ) (κ : Fin s → Fin d) (e : Fin s → A) (t : Fin r → A) (w : A) : A :=
  d * w ^ (d - 1) + ∑ j, e j * (∏ i, t i ^ α j i) * ((κ j : ℕ) * w ^ ((κ j : ℕ) - 1))

theorem hypD_hom (φ : A →+* A') (α : Fin s → Fin r → ℕ) (κ : Fin s → Fin d) (e : Fin s → A)
    (t : Fin r → A) (w : A) :
    hypD α κ (fun i ↦ φ (e i)) (fun i ↦ φ (t i)) (φ w) = φ (hypD α κ e t w) := by
  simp [hypD]

/-- The equation as a polynomial in the last variable. -/
noncomputable def eqPoly (α : Fin s → Fin r → ℕ) (κ : Fin s → Fin d) (e : Fin s → A)
    (t : Fin r → A) : Polynomial A :=
  Polynomial.X ^ d + ∑ j, Polynomial.C (e j * ∏ i, t i ^ α j i) * Polynomial.X ^ (κ j : ℕ)

theorem eqPoly_eval (α : Fin s → Fin r → ℕ) (κ : Fin s → Fin d) (e : Fin s → A) (t : Fin r → A)
    (w : A) : (eqPoly α κ e t).eval w = hyp α κ e t w := by
  simp only [eqPoly, hyp, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]

theorem eqPoly_derivative_eval (α : Fin s → Fin r → ℕ) (κ : Fin s → Fin d) (e : Fin s → A)
    (t : Fin r → A) (w : A) : (eqPoly α κ e t).derivative.eval w = hypD α κ e t w := by
  simp only [eqPoly, hypD, Polynomial.derivative_add, Polynomial.derivative_X_pow,
    Polynomial.derivative_sum, Polynomial.derivative_C_mul, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_finsetSum]

theorem hypD_eq (α : Fin s → Fin r → ℕ) (κ : Fin s → Fin d) (e : Fin s → A) (t : Fin r → A)
    (w : A) : hypD α κ e t w = d * w ^ (d - 1) +
      ∑ k, (∑ j with κ j = k, e j * ∏ i, t i ^ α j i) * ((k : ℕ) * w ^ ((k : ℕ) - 1)) := by
  rw [hypD]
  congr 1
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := κ)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [(Finset.mem_filter.1 hj).2]

end Derivative

section GenPt

variable {Ω : Type} [Field Ω] [CharZero Ω] {F : Subfield Ω} {r d s : ℕ} {α : Fin s → Fin r → ℕ}
  {κ : Fin s → Fin d} {e : Fin s → Ω} {t : Fin r → Ω} {w : Ω}

theorem GenPt.hypD_ne_zero (h : GenPt F α κ e t w) : hypD α κ e t w ≠ 0 := by
  let K := F ⊔ Subfield.closure (Set.range t)
  let c : Fin d → K := fun k ↦ ⟨∑ j with κ j = k, e j * ∏ i, t i ^ α j i,
    Subfield.sum_mem _ fun j _ ↦ Subfield.mul_mem _ ((le_sup_left : F ≤ K) (h.coef j))
      (Subfield.prod_mem _ fun i _ ↦ Subfield.pow_mem _
        (mem_sup_closure (Set.mem_range_self i)) _)⟩
  obtain ⟨hq, -, h1⟩ := minpoly_eq_of_linearIndependent (c := c) (by
    rw [← h.root, hyp_eq]) h.irr
  have hw : IsIntegral K w := ⟨_, hq, by rw [h1, ← Polynomial.aeval_def, minpoly.aeval]⟩
  have h2 := (minpoly.irreducible hw).separable.aeval_derivative_ne_zero (minpoly.aeval K w)
  rw [← h1] at h2
  convert h2 using 1
  rw [hypD_eq]
  simp only [map_add, Polynomial.derivative_X_pow, map_sum, Polynomial.derivative_C_mul, map_mul,
    Polynomial.aeval_C, map_pow, Polynomial.aeval_X, map_natCast]
  rfl

end GenPt

/-! ### Transfer -/

section Transfer

open PowerSeries

variable {ι : Type} {Ω : Type} [Field Ω] {U : Ultrafilter ι}

/-- The power series over `Ω` at the index `i` that belongs to a power series over the ring of all
functions. -/
noncomputable def serAt (i : ι) : (ι → Ω)⟦X⟧ →+* Ω⟦X⟧ :=
  PowerSeries.map (Pi.evalRingHom (fun _ : ι ↦ Ω) i)

variable (U) in
/-- The power series of germs. -/
noncomputable def serGerm : (ι → Ω)⟦X⟧ →+* (UP U Ω)⟦X⟧ := PowerSeries.map (germ U)

theorem eventually_X_pow_dvd {z : (ι → Ω)⟦X⟧} {k : ℕ} (h : X ^ k ∣ serGerm U z) :
    ∀ᶠ i in U, X ^ k ∣ serAt i z := by
  have h1 : ∀ᶠ i in U, ∀ m : Fin k, coeff (m : ℕ) z i = 0 := eventually_forall.2 fun m ↦ by
    have h2 := X_pow_dvd_iff.1 h m m.2
    rw [serGerm, coeff_map] at h2
    exact germ_eq_zero.1 h2
  refine h1.mono fun i hi ↦ X_pow_dvd_iff.2 fun m hm ↦ ?_
  rw [serAt, coeff_map]
  exact hi ⟨m, hm⟩

theorem eventually_coeff_ne_zero {z : (ι → Ω)⟦X⟧} {k : ℕ} (h : coeff k (serGerm U z) ≠ 0) :
    ∀ᶠ i in U, coeff k (serAt i z) ≠ 0 := by
  rw [serGerm, coeff_map] at h
  refine (germ_ne_zero.1 h).mono fun i hi ↦ ?_
  rw [serAt, coeff_map]
  exact hi

/-- The first nonzero coefficient. -/
theorem exists_order {k : Type*} [Field k] {f : k⟦X⟧} (hf : f ≠ 0) :
    ∃ n, X ^ n ∣ f ∧ coeff n f ≠ 0 := by
  classical
  have h1 : ∃ n, coeff n f ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hf (PowerSeries.ext fun n ↦ by rw [hcon n, map_zero])
  refine ⟨Nat.find h1, X_pow_dvd_iff.2 fun m hm ↦ ?_, Nat.find_spec h1⟩
  exact not_not.1 (Nat.find_min h1 hm)

theorem exists_isUnit {k : Type*} [Field k] {f : k⟦X⟧} {n : ℕ} (h : X ^ n ∣ f)
    (hn : coeff n f ≠ 0) : ∃ ε, IsUnit ε ∧ f = X ^ n * ε := by
  obtain ⟨ε, rfl⟩ := h
  refine ⟨ε, ?_, rfl⟩
  rw [isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
  have h1 : coeff n (X ^ n * ε) = constantCoeff ε := by
    have h2 := coeff_X_pow_mul ε n 0
    rwa [zero_add, coeff_zero_eq_constantCoeff_apply] at h2
  rwa [h1] at hn

/-- The coordinates of an arc: the constants `w` and the variable. -/
noncomputable def arcPt {R : Type} [CommRing R] {n : ℕ} (w : Fin n → R) : Fin (n + 1) → R⟦X⟧ :=
  Fin.snoc (fun b ↦ C (w b)) X

theorem map_arcPt {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') {n : ℕ} (w : Fin n → R) :
    (fun b ↦ PowerSeries.map φ (arcPt w b)) = arcPt fun b ↦ φ (w b) := by
  funext b
  refine Fin.lastCases ?_ (fun b ↦ ?_) b <;> simp [arcPt]

/-- A power series over the ultrapower that satisfies an equation is approximated by solutions over
`Ω` for almost all indices. The second and the third equation are used for the numerator and the
denominator of an element of the function field. -/
theorem exists_power_series_roots {n d s : ℕ} {α : Fin s → Fin (n + 1) → ℕ} {κ : Fin s → Fin d}
    {e : Fin s → ι → Ω} {w : Fin n → ι → Ω} {f : (UP U Ω)⟦X⟧}
    (h0 : hyp α κ (fun j ↦ C (germ U (e j))) (arcPt fun b ↦ germ U (w b)) f = 0)
    (h1 : hypD α κ (fun j ↦ C (germ U (e j))) (arcPt fun b ↦ germ U (w b)) f ≠ 0)
    {d₁ s₁ : ℕ} {α₁ : Fin s₁ → Fin (n + 1) → ℕ} {κ₁ : Fin s₁ → Fin d₁} {e₁ : Fin s₁ → ι → Ω}
    (h2 : hyp α₁ κ₁ (fun j ↦ C (germ U (e₁ j))) (arcPt fun b ↦ germ U (w b)) 0 ≠ 0)
    {d₂ s₂ : ℕ} {α₂ : Fin s₂ → Fin (n + 1) → ℕ} {κ₂ : Fin s₂ → Fin d₂} {e₂ : Fin s₂ → ι → Ω}
    (h3 : X * hyp α₁ κ₁ (fun j ↦ C (germ U (e₁ j))) (arcPt fun b ↦ germ U (w b)) 0 ∣
      hyp α₂ κ₂ (fun j ↦ C (germ U (e₂ j))) (arcPt fun b ↦ germ U (w b)) f - f ^ d₂) :
    ∀ᶠ i in U, ∃ f' : Ω⟦X⟧, hyp α κ (fun j ↦ C (e j i)) (arcPt fun b ↦ w b i) f' = 0 ∧
      hyp α₁ κ₁ (fun j ↦ C (e₁ j i)) (arcPt fun b ↦ w b i) 0 ≠ 0 ∧
      X * hyp α₁ κ₁ (fun j ↦ C (e₁ j i)) (arcPt fun b ↦ w b i) 0 ∣
        hyp α₂ κ₂ (fun j ↦ C (e₂ j i)) (arcPt fun b ↦ w b i) f' - f' ^ d₂ := by
  classical
  let T : Fin (n + 1) → (UP U Ω)⟦X⟧ := arcPt fun b ↦ germ U (w b)
  let T' : Fin (n + 1) → (ι → Ω)⟦X⟧ := arcPt w
  let P := eqPoly α κ (fun j ↦ C (germ U (e j))) T
  let P₂ := eqPoly α₂ κ₂ (fun j ↦ C (germ U (e₂ j))) T
  obtain ⟨n₁, hn₁, hn₁'⟩ := exists_order h1
  obtain ⟨c, hc, hc'⟩ := exists_order h2
  let N := 2 * n₁ + 1 + c
  -- the truncation
  let a' : (ι → Ω)⟦X⟧ := PowerSeries.mk fun k ↦ if k < N then rep (coeff k f) else 0
  let a : (UP U Ω)⟦X⟧ := serGerm U a'
  have ha : X ^ N ∣ a - f := by
    refine X_pow_dvd_iff.2 fun m hm ↦ ?_
    have h4 : coeff m a = germ U (coeff m a') := coeff_map _ _ _
    rw [map_sub, h4, coeff_mk, ite_eq_left hm, germ_rep, sub_self]
  have hT : ∀ b, serGerm U (T' b) = T b := fun b ↦ by
    have h4 := congrFun (map_arcPt (R := ι → Ω) (germ U) w) b
    exact h4
  have hTi : ∀ i, (fun b ↦ serAt i (T' b)) = arcPt fun b ↦ w b i := fun i ↦
    map_arcPt (Pi.evalRingHom (fun _ : ι ↦ Ω) i) w
  have hCg : ∀ x : ι → Ω, serGerm U (C x) = C (germ U x) := fun x ↦ by rw [serGerm, map_C]
  have hCi : ∀ (x : ι → Ω) i, serAt i (C x) = C (x i) := fun x i ↦ by
    rw [serAt, map_C]
    rfl
  have hgerm : ∀ {d s : ℕ} (α : Fin s → Fin (n + 1) → ℕ) (κ : Fin s → Fin d) (e : Fin s → ι → Ω)
      (z : (ι → Ω)⟦X⟧), serGerm U (hyp α κ (fun j ↦ C (e j)) T' z) =
        hyp α κ (fun j ↦ C (germ U (e j))) T (serGerm U z) := by
    intro d s α κ e z
    rw [← hyp_hom]
    simp only [hCg, hT]
  have hat : ∀ {d s : ℕ} (α : Fin s → Fin (n + 1) → ℕ) (κ : Fin s → Fin d) (e : Fin s → ι → Ω)
      (z : (ι → Ω)⟦X⟧) i, serAt i (hyp α κ (fun j ↦ C (e j)) T' z) =
        hyp α κ (fun j ↦ C (e j i)) (arcPt fun b ↦ w b i) (serAt i z) := by
    intro d s α κ e z i
    rw [← hyp_hom, hTi]
    simp only [hCi]
  -- the values at the truncation
  have hP : X ^ N ∣ serGerm U (hyp α κ (fun j ↦ C (e j)) T' a') := by
    have h4 := ha.trans (Polynomial.sub_dvd_eval_sub a f P)
    rw [eqPoly_eval, eqPoly_eval, h0, sub_zero] at h4
    rwa [hgerm]
  have hDg : serGerm U (hypD α κ (fun j ↦ C (e j)) T' a') =
      hypD α κ (fun j ↦ C (germ U (e j))) T a := by
    rw [← hypD_hom]
    simp only [hCg, hT]
    rfl
  have hDi : ∀ i, serAt i (hypD α κ (fun j ↦ C (e j)) T' a') =
      hypD α κ (fun j ↦ C (e j i)) (arcPt fun b ↦ w b i) (serAt i a') := by
    intro i
    rw [← hypD_hom, hTi]
    simp only [hCi]
  have hDsub : X ^ N ∣ hypD α κ (fun j ↦ C (germ U (e j))) T a -
      hypD α κ (fun j ↦ C (germ U (e j))) T f := by
    have h4 := ha.trans (Polynomial.sub_dvd_eval_sub a f P.derivative)
    rwa [eqPoly_derivative_eval, eqPoly_derivative_eval] at h4
  have hD1 : X ^ n₁ ∣ serGerm U (hypD α κ (fun j ↦ C (e j)) T' a') := by
    rw [hDg]
    have h4 := (pow_dvd_pow (X : (UP U Ω)⟦X⟧) (show n₁ ≤ N by omega)).trans hDsub
    have h5 := dvd_add h4 hn₁
    rwa [sub_add_cancel] at h5
  have hD2 : coeff n₁ (serGerm U (hypD α κ (fun j ↦ C (e j)) T' a')) ≠ 0 := by
    rw [hDg]
    have h4 := X_pow_dvd_iff.1 hDsub n₁ (by omega)
    rw [map_sub, sub_eq_zero] at h4
    rw [h4]
    exact hn₁'
  have hq : serGerm U (hyp α₁ κ₁ (fun j ↦ C (e₁ j)) T' 0) =
      hyp α₁ κ₁ (fun j ↦ C (germ U (e₁ j))) T 0 := by
    rw [hgerm, map_zero]
  have hp : X ^ (c + 1) ∣ serGerm U (hyp α₂ κ₂ (fun j ↦ C (e₂ j)) T' a' - a' ^ d₂) := by
    rw [map_sub, map_pow, hgerm]
    have h4 : X ^ (c + 1) ∣ hyp α₂ κ₂ (fun j ↦ C (germ U (e₂ j))) T f - f ^ d₂ := by
      refine (Dvd.dvd.trans ?_ h3)
      rw [pow_succ']
      exact mul_dvd_mul_left X hc
    have h5 : X ^ (c + 1) ∣ a - f := (pow_dvd_pow X (by omega)).trans ha
    have h6 := h5.trans (Polynomial.sub_dvd_eval_sub a f P₂)
    rw [eqPoly_eval, eqPoly_eval] at h6
    have h7 := h5.trans (sub_dvd_pow_sub_pow a f d₂)
    have h8 := dvd_add (dvd_sub h6 h7) h4
    refine h8.trans (dvd_of_eq ?_)
    ring
  filter_upwards [eventually_X_pow_dvd hP, eventually_X_pow_dvd hD1, eventually_coeff_ne_zero hD2,
    eventually_X_pow_dvd (z := hyp α₁ κ₁ (fun j ↦ C (e₁ j)) T' 0) (by rw [hq]; exact hc),
    eventually_coeff_ne_zero (z := hyp α₁ κ₁ (fun j ↦ C (e₁ j)) T' 0) (by rw [hq]; exact hc'),
    eventually_X_pow_dvd hp] with i h4 h5 h6 h7 h8 h9
  rw [hat] at h4 h7 h8
  rw [hDi] at h5 h6
  rw [map_sub, map_pow, hat] at h9
  rw [map_zero] at h7 h8
  obtain ⟨ε, hε, h10⟩ := exists_isUnit h5 h6
  let Q := eqPoly α κ (fun j ↦ C (e j i)) (arcPt fun b ↦ w b i)
  obtain ⟨b, hb, hba⟩ := exists_root_near Q (serAt i a') ε hε n₁ c
    (by rw [eqPoly_derivative_eval, h10]) (by rw [eqPoly_eval]; exact h4)
  rw [eqPoly_eval] at hb
  refine ⟨b, hb, fun h11 ↦ h8 (by rw [h11, map_zero]), ?_⟩
  obtain ⟨ε', hε', h12⟩ := exists_isUnit h7 h8
  have h13 : X ^ (c + 1) ∣ b - serAt i a' := (pow_dvd_pow X (by omega)).trans hba
  have h14 := h13.trans (Polynomial.sub_dvd_eval_sub b (serAt i a')
    (eqPoly α₂ κ₂ (fun j ↦ C (e₂ j i)) (arcPt fun b ↦ w b i)))
  rw [eqPoly_eval, eqPoly_eval] at h14
  have h15 := h13.trans (sub_dvd_pow_sub_pow b (serAt i a') d₂)
  have h16 : X ^ (c + 1) ∣ hyp α₂ κ₂ (fun j ↦ C (e₂ j i)) (arcPt fun b ↦ w b i) b - b ^ d₂ := by
    refine (dvd_add (dvd_sub h14 h15) h9).trans (dvd_of_eq ?_)
    ring
  rw [h12, ← mul_assoc, ← pow_succ']
  exact (hε'.mul_right_dvd).2 h16

end Transfer

end P0096
