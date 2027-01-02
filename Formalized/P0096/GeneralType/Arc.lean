module

public import Formalized.P0096.Free
public import Formalized.P0096.GeneralType.Mono
public import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# P0096: prime divisors from power series

Let `(u, π, θ)` be a generic point over `F` of a hypersurface, with `u` and `π` algebraically
independent, and let `E = F(u, π, θ)`. Let `f` be a power series over `Ω` that satisfies the
equation of `θ` with `π` replaced by the variable `X` and with `u` regarded as constants. Then
`π ↦ X` and `θ ↦ f` define an embedding of `E` into the field of Laurent series. The elements that
are mapped to power series form the local ring of a prime divisor of `E` with the uniformizer `π`.

## Main statements

* `P0096.GenPt.exists_arc`.
-/

@[expose] public section

namespace P0096

open Filter

variable {Ω : Type} [Field Ω]

/-- The embedding of power series into Laurent series. -/
noncomputable def toL (Ω : Type) [Field Ω] : PowerSeries Ω →+* LaurentSeries Ω :=
  algebraMap (PowerSeries Ω) (LaurentSeries Ω)

theorem toL_injective : Function.Injective (toL Ω) := HahnSeries.ofPowerSeries_injective

/-- The embedding of constants into Laurent series. -/
noncomputable def constL (Ω : Type) [Field Ω] : Ω →+* LaurentSeries Ω :=
  (toL Ω).comp PowerSeries.C

theorem eval₂_X (p : Polynomial Ω) :
    p.eval₂ (constL Ω) (toL Ω PowerSeries.X) = toL Ω (p : PowerSeries Ω) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval₂_add, hp, hq, Polynomial.coe_add, map_add]
  | monomial k a =>
    rw [Polynomial.eval₂_monomial, Polynomial.coe_monomial, PowerSeries.monomial_eq_C_mul_X_pow,
      map_mul, map_pow]
    rfl

/-- The variable is transcendental over the constants. -/
theorem transcendental_X :
    Transcendental ((⊤ : Subfield Ω).map (constL Ω)) (toL Ω PowerSeries.X) := by
  rintro ⟨p, hp, hpx⟩
  let f : Ω →+* (⊤ : Subfield Ω).map (constL Ω) :=
    (constL Ω).codRestrict _ fun x ↦ ⟨x, trivial, rfl⟩
  have hf : Function.Surjective f := fun ⟨_, x, _, h⟩ ↦ ⟨x, Subtype.ext h⟩
  obtain ⟨q, rfl⟩ := Polynomial.map_surjective f hf p
  rw [Polynomial.aeval_def, Polynomial.eval₂_map] at hpx
  have h1 : q.eval₂ (constL Ω) (toL Ω PowerSeries.X) = 0 := hpx
  rw [eval₂_X, ← map_zero (toL Ω)] at h1
  have h2 := toL_injective h1
  rw [← Polynomial.coe_zero] at h2
  exact hp (by rw [Polynomial.coe_injective Ω h2, Polynomial.map_zero])

/-- The constants `u` and the variable are algebraically independent. -/
theorem algebraicIndependent_snoc_X {F : Subfield Ω} {n : ℕ} {u : Fin n → Ω}
    (hu : AlgebraicIndependent F u) {q : MvPolynomial (Fin (n + 1)) F} (hq : q ≠ 0) :
    q.eval₂ ((constL Ω).comp F.subtype)
      (Fin.snoc (fun i ↦ constL Ω (u i)) (toL Ω PowerSeries.X) : Fin (n + 1) → LaurentSeries Ω) ≠
        0 := by
  let g : F →+* F.map (constL Ω) :=
    ((constL Ω).comp F.subtype).codRestrict (F.map (constL Ω)) fun x ↦ ⟨x, x.2, rfl⟩
  have h1 := algebraicIndependent_append (F := F.map (constL Ω))
    (M := (⊤ : Subfield Ω).map (constL Ω)) (by
      rintro _ ⟨x, -, rfl⟩
      exact ⟨x, trivial, rfl⟩) (s := fun i ↦ constL Ω (u i)) (fun i ↦ ⟨u i, trivial, rfl⟩)
    ((algebraicIndependent_map_iff (constL Ω)).2 hu) (x := fun _ : Unit ↦ toL Ω PowerSeries.X)
    (algebraicIndependent_unique_type_iff.2 transcendental_X)
  let f : Fin (n + 1) → Unit ⊕ Fin n := Fin.snoc Sum.inr (Sum.inl ())
  have hf : Function.Injective f := by
    refine Fin.snoc_injective_iff.2 ⟨Sum.inr_injective, ?_⟩
    rintro ⟨i, hi⟩
    exact Sum.inr_ne_inl hi
  have h3 := h1.comp f hf
  have h4 : (Sum.elim (fun _ : Unit ↦ toL Ω PowerSeries.X) fun i ↦ constL Ω (u i)) ∘ f =
      (Fin.snoc (fun i ↦ constL Ω (u i)) (toL Ω PowerSeries.X) :
        Fin (n + 1) → LaurentSeries Ω) := by
    funext i
    refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> simp [f]
  rw [h4] at h3
  intro h5
  refine hq ((MvPolynomial.map_injective g g.injective) ?_)
  rw [map_zero]
  refine h3.eq_zero_of_aeval_eq_zero _ ?_
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
  exact h5

/-- A power series that satisfies the equation of a generic point gives an embedding into the field
of Laurent series and a prime divisor. -/
theorem GenPt.exists_arc {F : Subfield Ω} {n d a : ℕ} {α : Fin a → Fin (n + 1) → ℕ}
    {κ : Fin a → Fin d} {e : Fin a → Ω} {u : Fin n → Ω} {π θ : Ω}
    (h : GenPt F α κ e (Fin.snoc u π : Fin (n + 1) → Ω) θ) {f : PowerSeries Ω}
    (hf : hyp α κ (fun i ↦ PowerSeries.C (e i))
      (Fin.snoc (fun i ↦ PowerSeries.C (u i)) PowerSeries.X : Fin (n + 1) → PowerSeries Ω) f = 0) :
    ∃ (ψ : Ω → LaurentSeries Ω) (V : Subring Ω),
      HomOn ψ ((F ⊔ Subfield.closure (insert θ (Set.range (Fin.snoc u π : Fin (n + 1) → Ω))) :
        Subfield Ω) : Set Ω) ∧
      (∀ x ∈ F, ψ x = constL Ω x) ∧ (∀ i, ψ (u i) = constL Ω (u i)) ∧
      ψ π = toL Ω PowerSeries.X ∧ ψ θ = toL Ω f ∧
      (∀ x, x ∈ V ↔ x ∈ F ⊔ Subfield.closure (insert θ
        (Set.range (Fin.snoc u π : Fin (n + 1) → Ω))) ∧ ∃ g, toL Ω g = ψ x) ∧
      IsPrimeDiv F (F ⊔ Subfield.closure (insert θ (Set.range (Fin.snoc u π : Fin (n + 1) → Ω))))
        (n + 1) V ∧ ResInd F V u ∧
      IsUniformizer (F ⊔ Subfield.closure (insert θ (Set.range (Fin.snoc u π : Fin (n + 1) → Ω))))
        V π := by
  classical
  let t : Fin (n + 1) → Ω := Fin.snoc u π
  let E := F ⊔ Subfield.closure (insert θ (Set.range t))
  let t' : Fin (n + 1) → LaurentSeries Ω :=
    Fin.snoc (fun i ↦ constL Ω (u i)) (toL Ω PowerSeries.X)
  let j : F →+* LaurentSeries Ω := (constL Ω).comp F.subtype
  have hui : AlgebraicIndependent F u := by
    have h1 := h.ind.comp Fin.castSucc (Fin.castSucc_injective n)
    convert h1 using 1
    funext i
    simp
  have hf' : hyp α κ (fun i ↦ constL Ω (e i)) t' (toL Ω f) = 0 := by
    have h1 := hyp_hom (toL Ω) α κ (fun i ↦ PowerSeries.C (e i))
      (Fin.snoc (fun i ↦ PowerSeries.C (u i)) PowerSeries.X : Fin (n + 1) → PowerSeries Ω) f
    rw [hf, map_zero] at h1
    rw [← h1]
    congr 1
    funext i
    refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · simp [t']
    · simp only [t', Fin.snoc_castSucc]
      rfl
  -- the homomorphism
  obtain ⟨R, ψ, hψ, hR, hψp⟩ := exists_homOn_frac (evPt F.subtype t θ) (evPt j t' (toL Ω f))
    fun p hp ↦ by
      obtain ⟨q, rfl⟩ := h.dvd_of_evPt_eq_zero hp
      rw [map_mul, evPt_hypPoly]
      have h1 : hyp α κ (fun i ↦ j ⟨e i, h.coef i⟩) t' (toL Ω f) = 0 := hf'
      rw [h1, zero_mul]
  have hden : ∀ q : MvPolynomial (Fin (n + 1)) F, q.eval₂ F.subtype t ≠ 0 →
      evPt j t' (toL Ω f) (Polynomial.C q) ≠ 0 := by
    intro q hq
    rw [evPt_C]
    refine algebraicIndependent_snoc_X hui fun h1 ↦ hq ?_
    rw [h1, MvPolynomial.eval₂_zero]
  have hER : (E : Set Ω) ⊆ R := by
    intro x hx
    obtain ⟨p, q, hq, hxp⟩ := GenPt.exists_frac h.coef h.root hx
    exact (hR x).2 ⟨p, Polynomial.C q, hden q hq, hxp⟩
  have hψE : HomOn ψ (E : Set Ω) := hψ.mono hER
  have hval : ∀ p, ψ (evPt F.subtype t θ p) = evPt j t' (toL Ω f) p := by
    intro p
    have h1 := hψp p 1 (by rw [map_one]; exact one_ne_zero)
    rwa [map_one, map_one, div_one, div_one] at h1
  have hψF : ∀ x ∈ F, ψ x = constL Ω x := by
    intro x hx
    have h1 := hval (Polynomial.C (MvPolynomial.C ⟨x, hx⟩))
    rw [evPt_C, evPt_C, MvPolynomial.eval₂_C, MvPolynomial.eval₂_C] at h1
    exact h1
  have hψt : ∀ i, ψ (t i) = t' i := by
    intro i
    have h1 := hval (Polynomial.C (MvPolynomial.X i))
    rwa [evPt_C, evPt_C, MvPolynomial.eval₂_X, MvPolynomial.eval₂_X] at h1
  have hψu : ∀ i, ψ (u i) = constL Ω (u i) := fun i ↦ by
    have h1 := hψt i.castSucc
    simpa [t, t'] using h1
  have hψπ : ψ π = toL Ω PowerSeries.X := by
    have h1 := hψt (Fin.last n)
    simpa [t, t'] using h1
  have hψθ : ψ θ = toL Ω f := by
    have h1 := hval Polynomial.X
    rwa [evPt_X, evPt_X] at h1
  have hFE : F ≤ E := le_sup_left
  have htE : ∀ i, t i ∈ E := fun i ↦
    mem_sup_closure (Set.mem_insert_of_mem _ (Set.mem_range_self i))
  have huE : ∀ i, u i ∈ E := fun i ↦ by simpa [t] using htE i.castSucc
  have hπE : π ∈ E := by simpa [t] using htE (Fin.last n)
  -- the valuation ring
  let V : Subring Ω :=
    { carrier := {x | x ∈ E ∧ ∃ g, toL Ω g = ψ x}
      mul_mem' := by
        rintro x y ⟨hx, g, hg⟩ ⟨hy, g', hg'⟩
        exact ⟨E.mul_mem hx hy, g * g', by rw [map_mul, hg, hg', hψE.mul x hx y hy]⟩
      one_mem' := ⟨E.one_mem, 1, by rw [map_one, hψE.one]⟩
      add_mem' := by
        rintro x y ⟨hx, g, hg⟩ ⟨hy, g', hg'⟩
        exact ⟨E.add_mem hx hy, g + g', by rw [map_add, hg, hg', hψE.add x hx y hy]⟩
      zero_mem' := ⟨E.zero_mem, 0, by rw [map_zero, hψE.zero']⟩
      neg_mem' := by
        rintro x ⟨hx, g, hg⟩
        exact ⟨E.neg_mem hx, -g, by rw [map_neg, hg, hψE.toSubring.neg hx]⟩ }
  have hV : ∀ x, x ∈ V ↔ x ∈ E ∧ ∃ g, toL Ω g = ψ x := fun _ ↦ Iff.rfl
  have hXinv : ¬ ∃ g, toL Ω g = (toL Ω PowerSeries.X)⁻¹ := by
    rintro ⟨g, hg⟩
    have hX : toL Ω PowerSeries.X ≠ 0 := by
      rw [← map_zero (toL Ω)]
      exact toL_injective.ne PowerSeries.X_ne_zero
    have h1 : toL Ω (g * PowerSeries.X) = toL Ω 1 := by
      rw [map_mul, hg, inv_mul_cancel₀ hX, map_one]
    have h2 := congrArg PowerSeries.constantCoeff (toL_injective h1)
    simp at h2
  have hX0 : toL Ω PowerSeries.X ≠ 0 := by
    rw [← map_zero (toL Ω)]
    exact toL_injective.ne PowerSeries.X_ne_zero
  have hπ0 : π ≠ 0 := by
    rintro rfl
    rw [hψE.zero'] at hψπ
    exact hX0 hψπ.symm
  have hπinv : π⁻¹ ∉ V := by
    rintro ⟨-, g, hg⟩
    rw [hψE.inv hπE, hψπ] at hg
    exact hXinv ⟨g, hg⟩
  have hVal : IsValRing E V := by
    refine ⟨fun x hx ↦ hx.1, fun x hx ↦ ?_⟩
    rcases ValuationRing.isInteger_or_isInteger (PowerSeries Ω) (ψ x) with ⟨g, hg⟩ | ⟨g, hg⟩
    · exact Or.inl ⟨hx, g, hg⟩
    · exact Or.inr ⟨E.inv_mem hx, g, by rw [hψE.inv hx]; exact hg⟩
  have hFV : ∀ x ∈ F, x ∈ V := fun x hx ↦ ⟨hFE hx, PowerSeries.C x, (hψF x hx).symm⟩
  have hcl : F ⊔ Subfield.closure (Set.range u) ≤ E := sup_closure_le.2 ⟨hFE, by
    rintro _ ⟨i, rfl⟩
    exact huE i⟩
  have hψc : ∀ x ∈ F ⊔ Subfield.closure (Set.range u), ψ x = constL Ω x := by
    intro x hx
    have h2 : F ⊔ Subfield.closure (Set.range u) =
        Subfield.closure ((F : Set Ω) ∪ Set.range u) := by
      rw [Subfield.closure_union, Subfield.closure_eq]
    rw [h2] at hx
    refine hψE.eqOn_closure (homOn_of_hom (constL Ω) _) ?_ ?_ hx
    · rintro y (hy | ⟨i, rfl⟩)
      · exact hFE hy
      · exact huE i
    · rintro y (hy | ⟨i, rfl⟩)
      · exact hψF y hy
      · exact hψu i
  have hres : ResInd F V u := by
    refine ⟨fun i ↦ ⟨huE i, PowerSeries.C (u i), (hψu i).symm⟩, fun p hp ↦ ?_⟩
    have h1 : MvPolynomial.aeval u p ∈ F ⊔ Subfield.closure (Set.range u) :=
      aeval_mem le_sup_left (fun i ↦ mem_sup_closure (Set.mem_range_self i)) p
    refine ⟨fun h2 ↦ hp (hui.eq_zero_of_aeval_eq_zero p h2), E.inv_mem (hcl h1),
      PowerSeries.C (MvPolynomial.aeval u p)⁻¹, ?_⟩
    rw [hψE.inv (hcl h1), hψc _ h1]
    exact map_inv₀ (constL Ω) (MvPolynomial.aeval u p)
  have hπV : π ∈ V := ⟨hπE, PowerSeries.X, hψπ.symm⟩
  refine ⟨ψ, V, hψE, hψF, hψu, hψπ, hψθ, hV,
    ⟨hVal, hFV, ⟨π⁻¹, E.inv_mem hπE, hπinv⟩, n, rfl, u, hres⟩, hres, hπV, hπ0, hπinv,
    fun y hy hyinv ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨hyE, g, hg⟩ := hy
    have hg0 : PowerSeries.constantCoeff g = 0 := by
      by_contra h1
      refine hyinv ⟨E.inv_mem hyE, g⁻¹, ?_⟩
      have h2 := congrArg (toL Ω) (PowerSeries.mul_inv_cancel g h1)
      rw [map_mul, map_one] at h2
      rw [hψE.inv hyE, ← hg]
      exact (eq_inv_of_mul_eq_one_right h2)
    obtain ⟨g', hg'⟩ := PowerSeries.X_dvd_iff.2 hg0
    refine ⟨E.mul_mem hyE (E.inv_mem hπE), g', ?_⟩
    rw [hψE.mul y hyE _ (E.inv_mem hπE), hψE.inv hπE, hψπ, ← hg, hg', map_mul]
    field_simp
  · have hloc : IsLocalization (Submonoid.powers (PowerSeries.X : PowerSeries Ω))
      (LaurentSeries Ω) := LaurentSeries.of_powerSeries_localization
    obtain ⟨⟨g, ⟨_, N, rfl⟩⟩, hg⟩ := IsLocalization.surj
      (Submonoid.powers (PowerSeries.X : PowerSeries Ω)) (ψ y)
    refine ⟨N, E.mul_mem (E.pow_mem hπE N) hy, g, ?_⟩
    rw [hψE.mul _ (E.pow_mem hπE N) y hy, hψE.toSubring.pow hπE, hψπ, mul_comm]
    refine hg.symm.trans ?_
    congr 1
    exact map_pow (toL Ω) _ _

end P0096
