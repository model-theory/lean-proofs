module

public import Formalized.P0021.Subsets.SameType
import Formalized.Common.ValuedFieldZeros

/-!
# Isolated solutions of square systems persist

Let `E'` be a small subfield of the saturated algebraically closed valued field `K`. We consider
systems of polynomials over `E'` in unknowns and parameters, with as many polynomials as unknowns.
If `w` is an isolated solution for the parameters `u`, then for all parameters `u'` that are
infinitely near to `u` there is a solution that is infinitely near to `w`
(`P0021.exists_near_solution`). This replaces the implicit function theorem. It needs no condition
on the derivatives, so it is true in every characteristic.

Suitable systems are given by `P0021.exists_equations_of_point`: near a point of rank `r` with `m`
coordinates the variety of this point is given by `m - r` equations.
-/

@[expose] public section

open Set Cardinal FirstOrder FirstOrder.Language FieldClosure TauCeti

universe u

namespace P0021

variable {K : Type u} [Field K] [ValuedField K] [IsAlgClosed K] {E E' : Subfield K}
  {κ : Cardinal.{u}} {σ ρ : Type} [Finite σ]

omit [IsAlgClosed K] [Finite σ] in
/-- Let the ideal of the point `a` over `E` be a minimal prime of the ideal `J`. If a point `z` is
infinitely near to `a` and a zero of `J`, then `z` satisfies all polynomial relations over `E` that
hold for `a`. -/
theorem ideal_le_of_minimalPrimes (hE : E ≤ E') {a z : σ → K} (ha : ∀ i, a i ∈ E')
    (hz : ∀ i, Near E' (z i) (a i)) {J : Ideal (MvPolynomial σ E)}
    (hJ : ideal E a ∈ J.minimalPrimes) (hJz : J ≤ ideal E z) : ideal E a ≤ ideal E z := by
  intro H hH
  obtain ⟨s, hs, N, h⟩ := exists_mul_pow_mem hJ hH
  have h₁ : MvPolynomial.aeval z s ≠ 0 := fun h₀ => hs (ideal_le_of_near hE ha hz h₀)
  have h₂ := mem_ideal.1 (hJz h)
  rw [map_mul, map_pow] at h₂
  by_contra h₃
  exact pow_ne_zero N h₃ ((mul_eq_zero.1 h₂).resolve_left h₁)

omit [IsAlgClosed K] in
/-- For a point `a` with coordinates in `E'` whose rank over `E` is at least the number of its
coordinates minus `c`, there are `c` polynomials over `E` that vanish at `a` and describe the
relations of `a` over `E` near `a`: a common zero that is infinitely near to `a` satisfies all
polynomial relations over `E` that hold for `a`. -/
theorem exists_equations_of_point (hE : E ≤ E') {a : σ → K} (ha : ∀ i, a i ∈ E') {c : ℕ}
    (hc : Nat.card σ ≤ (fcl K).rk E (range a) + c) :
    ∃ Φ : Fin c → MvPolynomial σ E, (∀ i, MvPolynomial.aeval a (Φ i) = 0) ∧
      ∀ z : σ → K, (∀ i, Near E' (z i) (a i)) → (∀ i, MvPolynomial.aeval z (Φ i) = 0) →
        ideal E a ≤ ideal E z := by
  obtain ⟨Φ, hΦ, hmin⟩ := exists_mem_minimalPrimes_sup a bot_le (r := Nat.card σ) (c := c)
    (fun Q _ _ _ => le_add_left le_rfl) hc
  refine ⟨Φ, hΦ, fun z hz h => ideal_le_of_minimalPrimes hE ha hz hmin ?_⟩
  refine sup_le bot_le (Ideal.span_le.2 ?_)
  rintro _ ⟨i, rfl⟩
  exact h i

/-- **Isolated solutions persist.** Let `f` be a system of polynomials over the small subfield
`E'`, in unknowns that are indexed by `σ` and parameters that are indexed by `ρ`, with as many
polynomials as unknowns. Let `w` be a solution for the parameters `u`, with coordinates in `E'`, and
suppose that no other solution for the parameters `u` is infinitely near to `w`. Then for all
parameters `u'` that are infinitely near to `u` there is a solution that is infinitely near to
`w`. -/
theorem exists_near_solution (hK : valLang.IsSaturated κ K) (hκ : ℵ₀ ≤ κ) (hE' : #E' < κ)
    (f : σ → MvPolynomial (σ ⊕ ρ) E') {w : σ → K} (hw : ∀ i, w i ∈ E') {u u' : ρ → K}
    (hu : ∀ i, u i ∈ E') (hu' : ∀ i, Near E' (u' i) (u i))
    (hf : ∀ i, MvPolynomial.aeval (Sum.elim w u) (f i) = 0)
    (hiso : ∀ z : σ → K, (∀ i, Near E' (z i) (w i)) →
      (∀ i, MvPolynomial.aeval (Sum.elim z u) (f i) = 0) → z = w) :
    ∃ z : σ → K, (∀ i, Near E' (z i) (w i)) ∧
      ∀ i, MvPolynomial.aeval (Sum.elim z u') (f i) = 0 := by
  -- the system for the parameters `u`, over `E'`, and the system for `u'`, over `coarse E'`
  let ι : E' →+* coarse E' := inclCoarse le_rfl
  let res := IsLocalRing.residue (coarse E')
  let f₀ (i : σ) : MvPolynomial σ E' := MvPolynomial.eval₂Hom MvPolynomial.C
    (Sum.elim MvPolynomial.X fun j => MvPolynomial.C ⟨u j, hu j⟩) (f i)
  have hu'O (j) : u' j ∈ coarse E' := (hu' j).mem_coarse (mem_coarse_of_mem (hu j))
  let F (i : σ) : MvPolynomial σ (coarse E') := MvPolynomial.eval₂Hom (MvPolynomial.C.comp ι)
    (Sum.elim MvPolynomial.X fun j => MvPolynomial.C ⟨u' j, hu'O j⟩) (f i)
  let w' (i : σ) : coarse E' := ι ⟨w i, hw i⟩
  have hf₀ (z : σ → K) (i) :
      MvPolynomial.aeval z (f₀ i) = MvPolynomial.aeval (Sum.elim z u) (f i) := by
    have h : (MvPolynomial.aeval (R := E') z).toRingHom.comp
        (MvPolynomial.eval₂Hom MvPolynomial.C (Sum.elim MvPolynomial.X fun j : ρ =>
          MvPolynomial.C ⟨u j, hu j⟩)) =
        (MvPolynomial.aeval (R := E') (Sum.elim z u)).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun a => by simp) ?_
      rintro (i | i)
      · simp
      · simp; rfl
    exact DFunLike.congr_fun h (f i)
  have hF (z : σ → K) (i) :
      MvPolynomial.aeval z (F i) = MvPolynomial.aeval (Sum.elim z u') (f i) := by
    have h : (MvPolynomial.aeval (R := coarse E') z).toRingHom.comp
        (MvPolynomial.eval₂Hom (MvPolynomial.C.comp ι) (Sum.elim MvPolynomial.X fun j : ρ =>
          MvPolynomial.C ⟨u' j, hu'O j⟩)) =
        (MvPolynomial.aeval (R := E') (Sum.elim z u')).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun a => by simp; rfl) ?_
      rintro (i | i)
      · simp
      · simp
    exact DFunLike.congr_fun h (f i)
  have hres (i) :
      MvPolynomial.map res (F i) = MvPolynomial.map res (MvPolynomial.map ι (f₀ i)) := by
    have h : (MvPolynomial.map res).comp (MvPolynomial.eval₂Hom (MvPolynomial.C.comp ι)
          (Sum.elim MvPolynomial.X fun j : ρ => MvPolynomial.C ⟨u' j, hu'O j⟩)) =
        ((MvPolynomial.map res).comp (MvPolynomial.map ι)).comp (MvPolynomial.eval₂Hom
          MvPolynomial.C (Sum.elim (MvPolynomial.X : σ → MvPolynomial σ E') fun j : ρ =>
            MvPolynomial.C ⟨u j, hu j⟩)) := by
      refine MvPolynomial.ringHom_ext (fun a => by simp) ?_
      rintro (i | i)
      · simp
      · have h₁ := near_iff_residue (x := ⟨u' i, hu'O i⟩) (y := ι ⟨u i, hu i⟩) |>.1 (hu' i)
        simpa using h₁
    exact DFunLike.congr_fun h (f i)
  have hev (H : MvPolynomial σ E') : (MvPolynomial.eval w' (MvPolynomial.map ι H) : K) =
      MvPolynomial.aeval w H := by
    have h : (coarse E').subtype.comp ((MvPolynomial.eval w').comp (MvPolynomial.map ι)) =
        (MvPolynomial.aeval (R := E') w).toRingHom :=
      MvPolynomial.ringHom_ext (fun a => by simp; rfl) fun i => by simp [w']; rfl
    exact DFunLike.congr_fun h H
  -- the ideal of `w` is a minimal prime of the ideal of the first system
  have hmin : ideal E' w ∈ (Ideal.span (range f₀)).minimalPrimes := by
    refine ⟨⟨inferInstance, Ideal.span_le.2 ?_⟩, fun Q ⟨hQ, hQf⟩ hQw => ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact (hf₀ w i).trans (hf i)
    · obtain ⟨z, hz, rfl⟩ := exists_near_ideal_eq hK hκ hE' hw hQw
      rw [hiso z hz fun i => (hf₀ z i).symm.trans (hQf (Ideal.subset_span ⟨i, rfl⟩))]
  have hker : RingHom.ker (MvPolynomial.map res : MvPolynomial σ (coarse E') →+* _) =
      Ideal.map (MvPolynomial.C : coarse E' →+* MvPolynomial σ (coarse E'))
        (IsLocalRing.maximalIdeal (coarse E')) := by
    rw [MvPolynomial.ker_map, IsLocalRing.ker_residue]
  have hsub (i) : MvPolynomial.map ι (f₀ i) - F i ∈
      Ideal.map (MvPolynomial.C : coarse E' →+* MvPolynomial σ (coarse E'))
        (IsLocalRing.maximalIdeal (coarse E')) := by
    rw [← hker, RingHom.mem_ker, map_sub, hres, sub_self]
  have hw' (i) : MvPolynomial.eval w' (F i) ∈ IsLocalRing.maximalIdeal (coarse E') := by
    have h₁ : MvPolynomial.eval w' (MvPolynomial.map ι (f₀ i)) = 0 :=
      Subtype.ext ((hev _).trans ((hf₀ w i).trans (hf i)))
    have h₂ : Ideal.map (MvPolynomial.C : coarse E' →+* MvPolynomial σ (coarse E'))
        (IsLocalRing.maximalIdeal (coarse E')) ≤
          Ideal.comap (MvPolynomial.eval w') (IsLocalRing.maximalIdeal (coarse E')) :=
      Ideal.map_le_iff_le_comap.2 fun a ha => by simpa using ha
    have h₃ := h₂ (hsub i)
    rw [Ideal.mem_comap, map_sub, h₁, zero_sub] at h₃
    simpa using neg_mem h₃
  have hiso' (i) : ∃ (N : ℕ) (s : MvPolynomial σ (coarse E')),
      MvPolynomial.eval w' s ∉ IsLocalRing.maximalIdeal (coarse E') ∧
        s * (MvPolynomial.X i - MvPolynomial.C (w' i)) ^ N ∈ Ideal.span (range F) ⊔
          Ideal.map (MvPolynomial.C : coarse E' →+* MvPolynomial σ (coarse E'))
            (IsLocalRing.maximalIdeal (coarse E')) := by
    obtain ⟨s, hs, N, h⟩ := exists_mul_pow_mem hmin
      (x := MvPolynomial.X i - MvPolynomial.C ⟨w i, hw i⟩) (by
        rw [mem_ideal]
        simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
        exact sub_self _)
    refine ⟨N, MvPolynomial.map ι s, fun h₀ => hs ?_, ?_⟩
    · rw [← IsLocalRing.residue_eq_zero_iff, residue_eq_zero_iff_of_mem] at h₀
      · rwa [hev] at h₀
      · rw [hev]
        exact aeval_mem hw s
    · have h₁ := Ideal.mem_map_of_mem (MvPolynomial.map ι) h
      rw [map_mul, map_pow, map_sub, MvPolynomial.map_X, MvPolynomial.map_C, Ideal.map_span] at h₁
      refine (Ideal.span_le.2 ?_) h₁
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      rw [← sub_add_cancel (MvPolynomial.map ι (f₀ j)) (F j)]
      exact add_mem (Ideal.mem_sup_right (hsub j))
        (Ideal.mem_sup_left (Ideal.subset_span (mem_range_self j)))
  obtain ⟨z, hz, hz₀⟩ := (coarse E').exists_aeval_eq_zero_of_isolated (coarse_ne_top hK hκ hE')
    hw' hiso'
  exact ⟨z, fun i => near_iff.2 (hz i), fun i => (hF z i).symm.trans (hz₀ i)⟩

end P0021
