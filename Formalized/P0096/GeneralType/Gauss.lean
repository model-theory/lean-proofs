module

public import Formalized.P0096.GeneralType.Mono
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# P0096: the Gauss extension of a valuation ring

Let `V` be a valuation ring of a field `E`, and let the elements `l s` be algebraically independent
over `E`. The quotients `A(l) / B(l)` of polynomials over `V` such that some coefficient of `B` is a
unit of `V` form a valuation ring `V'` of `E(l)`. A polynomial `P(l)` over `E` lies in `V'` if and
only if its coefficients lie in `V`.

If `V` is the local ring of a prime divisor of `E` over `F`, then `V'` is the local ring of a prime
divisor of `E(l)` over `F(l)`. It follows that the coefficients of a regular form on `E(l)` over
`F(l)` which is a polynomial in `l` are regular forms on `E` over `F`.

## Main definitions

* `P0096.gauss ρ l`: the ring `V'`, where `ρ` is the residue map of `V`.

## Main statements

* `P0096.isValRing_gauss` and `P0096.coeff_mem_of_gauss`.
* `P0096.resInd_gauss`.
* `P0096.regForm_coeff`: the statement on regular forms.
-/

@[expose] public section

namespace P0096

open MvPolynomial

variable {Ω : Type} [Field Ω] {σ : Type*}

/-- The quotients of polynomials in the elements `l s` over `V` such that the denominator has a
nonzero residue. -/
def gauss {V : Subring Ω} {κ : Type} [Field κ] (ρ : V →+* κ) (l : σ → Ω) : Subring Ω where
  carrier := {x | ∃ a b : MvPolynomial σ V, MvPolynomial.map ρ b ≠ 0 ∧
    x * eval₂ V.subtype l b = eval₂ V.subtype l a}
  mul_mem' := by
    rintro x x' ⟨a, b, hb, h⟩ ⟨a', b', hb', h'⟩
    refine ⟨a * a', b * b', by rw [map_mul]; exact mul_ne_zero hb hb', ?_⟩
    rw [eval₂_mul, eval₂_mul, ← h, ← h']
    ring
  one_mem' := ⟨1, 1, by rw [map_one]; exact one_ne_zero, one_mul _⟩
  add_mem' := by
    rintro x x' ⟨a, b, hb, h⟩ ⟨a', b', hb', h'⟩
    refine ⟨a * b' + a' * b, b * b', by rw [map_mul]; exact mul_ne_zero hb hb', ?_⟩
    rw [eval₂_add, eval₂_mul, eval₂_mul, eval₂_mul, ← h, ← h']
    ring
  zero_mem' := ⟨0, 1, by rw [map_one]; exact one_ne_zero, by simp⟩
  neg_mem' := by
    rintro x ⟨a, b, hb, h⟩
    refine ⟨-a, b, hb, ?_⟩
    rw [neg_mul, h]
    exact (map_neg (eval₂Hom V.subtype l) a).symm

section Gauss

variable {E : Subfield Ω} {V : Subring Ω} (h : IsValRing E V) {κ : Type} [Field κ] {ρ : V →+* κ}
  (hρ : ∀ x : V, ρ x = 0 ↔ ((x : Ω) = 0 ∨ (x : Ω)⁻¹ ∉ V)) {l : σ → Ω}
  (hl : AlgebraicIndependent E l)

theorem mem_gauss {x : Ω} : x ∈ gauss ρ l ↔ ∃ a b : MvPolynomial σ V, MvPolynomial.map ρ b ≠ 0 ∧
    x * eval₂ V.subtype l b = eval₂ V.subtype l a := Iff.rfl

theorem eval₂_mem_gauss (a : MvPolynomial σ V) : eval₂ V.subtype l a ∈ gauss ρ l :=
  ⟨a, 1, by rw [map_one]; exact one_ne_zero, by rw [eval₂_one, mul_one]⟩

theorem le_gauss : ∀ x ∈ V, x ∈ gauss ρ l := fun x hx ↦ by
  have h1 := eval₂_mem_gauss (ρ := ρ) (l := l) (C ⟨x, hx⟩)
  rwa [eval₂_C] at h1

theorem l_mem_gauss (s : σ) : l s ∈ gauss ρ l := by
  have h1 := eval₂_mem_gauss (ρ := ρ) (l := l) (X s)
  rwa [eval₂_X] at h1

include h hl in
theorem eval₂_injective {a : MvPolynomial σ V} (ha : eval₂ V.subtype l a = 0) : a = 0 := by
  let j : V →+* E := V.subtype.codRestrict E fun x ↦ h.le x x.2
  have hj : Function.Injective j := fun x y hxy ↦
    Subtype.ext (congrArg (fun a : E ↦ (a : Ω)) hxy)
  have h1 : aeval l (MvPolynomial.map j a) = 0 := by
    rw [aeval_def, eval₂_map]
    exact ha
  exact MvPolynomial.map_injective j hj (by
    rw [map_zero]
    exact algebraicIndependent_iff.1 hl _ h1)

include h hl in
/-- A polynomial with a nonzero residue has a unit as its value. -/
theorem inv_eval₂_mem_gauss {b : MvPolynomial σ V} (hb : MvPolynomial.map ρ b ≠ 0) :
    eval₂ V.subtype l b ≠ 0 ∧ (eval₂ V.subtype l b)⁻¹ ∈ gauss ρ l := by
  have h0 : eval₂ V.subtype l b ≠ 0 := fun h1 ↦
    hb (by rw [eval₂_injective h hl h1, map_zero])
  exact ⟨h0, 1, b, hb, by rw [inv_mul_cancel₀ h0, eval₂_one]⟩

include h in
/-- Every nonzero polynomial over `E` is a multiple of a polynomial over `V` with a nonzero
residue. -/
theorem exists_primitive (ρ : V →+* κ) {P : MvPolynomial σ E} (hP : P ≠ 0) : ∃ c ∈ E, c ≠ 0 ∧
    ∃ p : MvPolynomial σ V, MvPolynomial.map ρ p ≠ 0 ∧
      (∀ m, (P.coeff m : Ω) = c * (p.coeff m : V)) ∧ aeval l P = c * eval₂ V.subtype l p := by
  classical
  obtain ⟨c, hc, hcV⟩ := h.exists_max (S := P.support.image fun m ↦ (P.coeff m : Ω)) (by
      simpa using hP) (by
      intro x hx
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hx
      refine ⟨(P.coeff m).2, fun h1 ↦ mem_support_iff.1 hm (Subtype.ext h1)⟩)
  obtain ⟨m₀, hm₀, rfl⟩ := Finset.mem_image.1 hc
  have hc0 : (P.coeff m₀ : Ω) ≠ 0 := fun h1 ↦ mem_support_iff.1 hm₀ (Subtype.ext h1)
  let P' : MvPolynomial σ E := C (P.coeff m₀)⁻¹ * P
  have hP' : ∀ m, (P'.coeff m : Ω) = P.coeff m * (P.coeff m₀ : Ω)⁻¹ := fun m ↦ by
    rw [coeff_C_mul, mul_comm]
    rfl
  obtain ⟨q, hq, hqe⟩ := exists_polynomial_lift (R := V) P' (fun m ↦ by
    rw [hP']
    by_cases hm : m ∈ P.support
    · exact hcV _ (Finset.mem_image_of_mem _ hm)
    · rw [notMem_support_iff.1 hm]
      exact (zero_mul (P.coeff m₀ : Ω)⁻¹).symm ▸ V.zero_mem)
  refine ⟨P.coeff m₀, (P.coeff m₀).2, hc0, q, fun h1 ↦ ?_, fun m ↦ ?_, ?_⟩
  · have h2 : ρ (q.coeff m₀) = 0 := by rw [← coeff_map, h1]; rfl
    have h3 : q.coeff m₀ = 1 := Subtype.ext (by
      rw [hq, hP', mul_inv_cancel₀ hc0]
      rfl)
    rw [h3, map_one] at h2
    exact one_ne_zero h2
  · rw [hq, hP', mul_comm (P.coeff m : Ω), ← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
  · rw [hqe, map_mul, aeval_C, ← mul_assoc]
    have h1 : (P.coeff m₀ : Ω) * algebraMap E Ω (P.coeff m₀)⁻¹ = 1 := mul_inv_cancel₀ hc0
    rw [h1, one_mul]

include hρ in
/-- The field `F(l)` is contained in the Gauss extension, if `F` is contained in `V`. -/
theorem closure_le_gauss {F : Subfield Ω} (hF : ∀ x ∈ F, x ∈ V) :
    ∀ x ∈ F ⊔ Subfield.closure (Set.range l), x ∈ gauss ρ l := by
  intro x hx
  obtain ⟨P, Q, hQ, hxQ⟩ := mem_sup_closure_range.1 hx
  obtain ⟨p, hp, hpe⟩ := exists_polynomial_lift (R := V) P fun m ↦ hF _ (P.coeff m).2
  obtain ⟨q, hq, hqe⟩ := exists_polynomial_lift (R := V) Q fun m ↦ hF _ (Q.coeff m).2
  refine ⟨p, q, fun h1 ↦ hQ ?_, by rw [hpe, hqe, hxQ]⟩
  have h2 : Q = 0 := by
    ext m
    have h3 : ρ (q.coeff m) = 0 := by rw [← coeff_map, h1]; rfl
    rcases (hρ _).1 h3 with h4 | h4
    · rw [← hq, h4]
      rfl
    · refine absurd ?_ h4
      rw [hq]
      exact hF _ (F.inv_mem (Q.coeff m).2)
  rw [h2, map_zero]

include h hl in
theorem isValRing_gauss : IsValRing (E ⊔ Subfield.closure (Set.range l)) (gauss ρ l) := by
  have hev : ∀ a : MvPolynomial σ V,
      eval₂ V.subtype l a ∈ E ⊔ Subfield.closure (Set.range l) := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C v =>
      rw [eval₂_C]
      exact (le_sup_left : E ≤ _) (h.le _ v.2)
    | add p q hp hq =>
      rw [eval₂_add]
      exact Subfield.add_mem _ hp hq
    | mul_X p s hp =>
      rw [eval₂_mul, eval₂_X]
      exact Subfield.mul_mem _ hp (mem_sup_closure (Set.mem_range_self s))
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨a, b, hb, hx⟩ := hx
    rw [eq_div_of_mul_eq (inv_eval₂_mem_gauss h hl hb).1 hx]
    exact Subfield.div_mem _ (hev a) (hev b)
  · obtain ⟨P, Q, hQ, hxQ⟩ := mem_sup_closure_range.1 hx
    by_cases hP : P = 0
    · rw [hP, map_zero] at hxQ
      rw [(mul_eq_zero.1 hxQ).resolve_right hQ]
      exact Or.inl (Subring.zero_mem _)
    have hQ0 : Q ≠ 0 := by
      rintro rfl
      exact hQ (map_zero _)
    obtain ⟨c, hcE, hc0, p, hp, -, hPp⟩ := exists_primitive h ρ (l := l) hP
    obtain ⟨c', hcE', hc0', q, hq, -, hQq⟩ := exists_primitive h ρ (l := l) hQ0
    obtain ⟨hp0, hpi⟩ := inv_eval₂_mem_gauss h hl hp
    obtain ⟨hq0, hqi⟩ := inv_eval₂_mem_gauss h hl hq
    have hpm := eval₂_mem_gauss (ρ := ρ) (l := l) p
    have hqm := eval₂_mem_gauss (ρ := ρ) (l := l) q
    have hx1 : x = c / c' * (eval₂ V.subtype l p * (eval₂ V.subtype l q)⁻¹) := by
      rw [hPp, hQq] at hxQ
      field_simp
      linear_combination hxQ
    rcases h.total (c / c') (E.div_mem hcE hcE') with h1 | h1
    · refine Or.inl ?_
      rw [hx1]
      exact Subring.mul_mem _ (le_gauss _ h1) (Subring.mul_mem _ hpm hqi)
    · refine Or.inr ?_
      rw [hx1, mul_inv, mul_inv, inv_inv]
      exact Subring.mul_mem _ (le_gauss _ h1) (Subring.mul_mem _ hpi hqm)

include h hρ hl

/-- The coefficients of a polynomial over `E` with its value in the Gauss extension belong to
`V`. -/
theorem coeff_mem_of_gauss {P : MvPolynomial σ E} (hP : aeval l P ∈ gauss ρ l) (m : σ →₀ ℕ) :
    (P.coeff m : Ω) ∈ V := by
  by_cases hP0 : P = 0
  · rw [hP0]
    exact V.zero_mem
  obtain ⟨c, hcE, hc0, p, hp, hPp, hPe⟩ := exists_primitive h ρ (l := l) hP0
  obtain ⟨a, b, hb, hab⟩ := hP
  -- a coefficient of the product that is a unit
  have h1 : MvPolynomial.map ρ (p * b) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero hp hb
  obtain ⟨m₀, hm₀⟩ : ∃ m₀, ρ ((p * b).coeff m₀) ≠ 0 := by
    by_contra h2
    push Not at h2
    exact h1 (MvPolynomial.ext _ _ fun m ↦ by rw [coeff_map, h2]; rfl)
  have h2 := (hρ _).not.1 hm₀
  push Not at h2
  -- comparison of the coefficients
  have h3 : ∀ m, c * ((p * b).coeff m : V) = (a.coeff m : V) := by
    let j : V →+* E := V.subtype.codRestrict E fun x ↦ h.le x x.2
    have h4 : C (⟨c, hcE⟩ : E) * MvPolynomial.map j (p * b) = MvPolynomial.map j a := by
      have h5 : aeval l (C (⟨c, hcE⟩ : E) * MvPolynomial.map j (p * b) - MvPolynomial.map j a) =
          0 := by
        rw [map_sub, map_mul, aeval_C, aeval_def, aeval_def, eval₂_map, eval₂_map]
        change c * eval₂ V.subtype l (p * b) - eval₂ V.subtype l a = 0
        rw [eval₂_mul, ← hab, hPe]
        ring
      exact sub_eq_zero.1 (algebraicIndependent_iff.1 hl _ h5)
    intro m
    have h5 := congrArg (fun q ↦ ((q.coeff m : E) : Ω)) h4
    simp only [coeff_C_mul, coeff_map] at h5
    exact h5
  have hcV : c ∈ V := by
    have h4 : c = (a.coeff m₀ : V) * ((p * b).coeff m₀ : Ω)⁻¹ := by
      rw [← h3, mul_assoc, mul_inv_cancel₀ h2.1, mul_one]
    rw [h4]
    exact V.mul_mem (Subtype.prop _) h2.2
  rw [hPp]
  exact V.mul_mem hcV (Subtype.prop _)

theorem inv_notMem_gauss {x : Ω} (hx : x ∈ E) (hxV : x ∉ V) : x ∉ gauss ρ l := by
  classical
  intro h1
  refine hxV ?_
  have h2 : aeval l (C (⟨x, hx⟩ : E)) ∈ gauss ρ l := by
    rw [aeval_C]
    exact h1
  have h3 := coeff_mem_of_gauss h hρ hl h2 0
  rwa [coeff_C, ite_eq_left rfl] at h3

omit hρ in
/-- Derivations that preserve `V` and vanish on the elements `l s` preserve the Gauss extension. -/
theorem stable_gauss {F₀ : Subfield Ω} {D : Ω → Ω}
    (hD : IsDer F₀ (E ⊔ Subfield.closure (Set.range l)) D) (hDV : ∀ v ∈ V, D v ∈ V)
    (hDl : ∀ s, D (l s) = 0) : ∀ x ∈ gauss ρ l, D x ∈ gauss ρ l := by
  have hle := (isValRing_gauss (ρ := ρ) h hl).le
  have h1 : ∀ a : MvPolynomial σ V, D (eval₂ V.subtype l a) ∈ gauss ρ l := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C v =>
      rw [eval₂_C]
      exact le_gauss _ (hDV v v.2)
    | add p q hp hq =>
      rw [eval₂_add, hD.add _ (hle _ (eval₂_mem_gauss p)) _ (hle _ (eval₂_mem_gauss q))]
      exact Subring.add_mem _ hp hq
    | mul_X p s hp =>
      rw [eval₂_mul, eval₂_X, hD.mul _ (hle _ (eval₂_mem_gauss p)) _ (hle _ (l_mem_gauss s)), hDl,
        mul_zero, zero_add]
      exact Subring.mul_mem _ (l_mem_gauss s) hp
  intro x hx
  obtain ⟨a, b, hb, hab⟩ := id hx
  obtain ⟨hb0, hbi⟩ := inv_eval₂_mem_gauss h hl hb
  have h2 := h1 a
  rw [← hab, hD.mul _ (hle _ hx) _ (hle _ (eval₂_mem_gauss b))] at h2
  have h3 : D x = (x * D (eval₂ V.subtype l b) + eval₂ V.subtype l b * D x -
      x * D (eval₂ V.subtype l b)) * (eval₂ V.subtype l b)⁻¹ := by
    field_simp
    ring
  rw [h3]
  exact Subring.mul_mem _ (Subring.sub_mem _ h2 (Subring.mul_mem _ hx (h1 b))) hbi

/-- Algebraically independent residues over `F` are algebraically independent over `F(l)`. -/
theorem resInd_gauss {F : Subfield Ω} (hFE : F ≤ E) (hF : ∀ x ∈ F, x ∈ V) {n : ℕ}
    {w : Fin n → Ω} (hw : ResInd F V w) :
    ResInd (F ⊔ Subfield.closure (Set.range l)) (gauss ρ l) w := by
  classical
  have hV' := isValRing_gauss (ρ := ρ) h hl
  obtain ⟨κ', _, ρ', hρ'⟩ := hV'.exists_residue
  let w' : Fin n → gauss ρ l := fun i ↦ ⟨w i, le_gauss _ (hw.1 i)⟩
  let l' : σ → gauss ρ l := fun s ↦ ⟨l s, l_mem_gauss s⟩
  have hwF : ResInd F (gauss ρ l) w :=
    ⟨fun i ↦ le_gauss _ (hw.1 i), fun p hp ↦ ⟨(hw.2 p hp).1, le_gauss _ (hw.2 p hp).2⟩⟩
  have h1 := (resInd_iff hρ' (fun x hx ↦ le_gauss _ (hF x hx)) w').1 hwF
  have hEV : ∀ x ∈ E, x ∈ gauss ρ l → x ∈ V := fun x hx hx' ↦ by
    by_contra h2
    exact inv_notMem_gauss h hρ hl hx h2 hx'
  -- the residues of the elements `l s` are algebraically independent over the residues of `E`
  have h2 : AlgebraicIndependent (resF hρ' E) fun s ↦ ρ' (l' s) := by
    rw [algebraicIndependent_iff]
    intro P hP
    by_contra hP0
    choose f hfE hfP using fun m ↦ (mem_resF hρ').1 (P.coeff m).2
    obtain ⟨p, hp⟩ := exists_coeff_eq P.support
      (fun m ↦ if m ∈ P.support then (⟨f m, hEV _ (hfE m) (f m).2⟩ : V) else 0)
      fun m hm ↦ ite_eq_right hm
    have hpP : ∀ m, ρ' ⟨(p.coeff m : V), le_gauss _ (p.coeff m).2⟩ = (P.coeff m : κ') := by
      intro m
      by_cases hm : m ∈ P.support
      · rw [← hfP m]
        congr 1
        refine Subtype.ext ?_
        simp only [hp m, ite_eq_left hm]
      · rw [notMem_support_iff.1 hm]
        have h3 : (⟨(p.coeff m : V), le_gauss _ (p.coeff m).2⟩ : gauss ρ l) = 0 :=
          Subtype.ext (by simp only [hp m, ite_eq_right hm]; rfl)
        rw [h3, map_zero]
        rfl
    have hpr : MvPolynomial.map ρ p ≠ 0 := by
      intro h3
      refine hP0 (MvPolynomial.ext _ _ fun m ↦ Subtype.ext ?_)
      have h4 : ρ (p.coeff m) = 0 := by rw [← coeff_map, h3]; rfl
      rw [← hpP m]
      refine (hρ' _).2 ?_
      rcases (hρ _).1 h4 with h5 | h5
      · exact Or.inl h5
      · exact Or.inr fun h6 ↦ h5 (hEV _ (E.inv_mem (h.le _ (p.coeff m).2)) h6)
    obtain ⟨h3, h4⟩ := inv_eval₂_mem_gauss h hl hpr
    have h5 : ρ' ⟨_, eval₂_mem_gauss p⟩ = 0 := by
      let j : V →+* gauss ρ l := V.subtype.codRestrict _ fun x ↦ le_gauss _ x.2
      have h6 : (⟨_, eval₂_mem_gauss p⟩ : gauss ρ l) = eval₂ j l' p := by
        refine Subtype.ext ?_
        exact (MvPolynomial.hom_eval₂ p j (gauss ρ l).subtype l').symm
      rw [h6, MvPolynomial.hom_eval₂, ← hP]
      exact eval₂_congr_coeff (fun m ↦ hpP m) _
    rcases (hρ' _).1 h5 with h6 | h6
    · exact h3 h6
    · exact h6 h4
  -- the residues of `F(l)`
  have h3 : resF hρ' (F ⊔ Subfield.closure (Set.range l)) ≤
      resF hρ' F ⊔ Subfield.closure (Set.range fun s ↦ ρ' (l' s)) :=
    resF_closure_le hρ' l_mem_gauss (closure_le_gauss hρ hF)
  have hFE' : resF hρ' F ≤ resF hρ' E := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hFE hx, rfl⟩
  exact (resInd_iff hρ' (closure_le_gauss hρ hF) w').2 (algebraicIndependent_mono h3
    (algebraicIndependent_sup hFE' (fun i ↦ ⟨w' i, h.le _ (hw.1 i), rfl⟩) h1 h2.coe_range))

end Gauss

/-! ### Regular forms -/

/-- If a polynomial in the elements `l s` over `E` is the coefficient of a regular form on `E(l)`
over `F(l)`, then its coefficients are coefficients of regular forms on `E` over `F`. -/
theorem regForm_coeff [CharZero Ω] {F E : Subfield Ω} {d : ℕ} {t : Fin d → Ω}
    {δ δ' : Fin d → Ω → Ω} (hC : Coord F E t δ) (hfg : ∃ S : Finset Ω, E = F ⊔ Subfield.closure S)
    {l : σ → Ω} (hl : AlgebraicIndependent E l)
    (hC' : Coord (F ⊔ Subfield.closure (Set.range l)) (E ⊔ Subfield.closure (Set.range l)) t δ')
    {m : ℕ} {P : MvPolynomial σ E}
    (hP : RegForm (F ⊔ Subfield.closure (Set.range l)) (E ⊔ Subfield.closure (Set.range l)) δ' m
      (aeval l P)) (μ : σ →₀ ℕ) : RegForm F E δ m (P.coeff μ) := by
  refine ⟨(P.coeff μ).2, fun V hV ↦ ?_⟩
  obtain ⟨n, rfl, w, hw⟩ := hV.res
  obtain ⟨π, hπ⟩ := hV.val.exists_uniformizer hV.const hV.ne hw hC hfg
  obtain ⟨D, hD, hDV⟩ := hV.val.stable_coord hV.const hV.ne hw hC hfg hπ
  obtain ⟨κ, _, ρ, hρ⟩ := hV.val.exists_residue
  let F' := F ⊔ Subfield.closure (Set.range l)
  let E' := E ⊔ Subfield.closure (Set.range l)
  let s : Fin (n + 1) → Ω := Fin.snoc w π
  have hsV : ∀ j, s j ∈ V := fun j ↦ by
    refine Fin.lastCases ?_ (fun j ↦ ?_) j
    · simpa [s] using hπ.mem
    · simpa [s] using hw.1 j
  have hsE : ∀ j, s j ∈ E := fun j ↦ hV.val.le _ (hsV j)
  have hF'E' : F' ≤ E' := sup_le_sup_right hC.le _
  -- the derivations on the larger field
  obtain ⟨D', hD'⟩ := exists_coord (F := F') (E := E') (t := s) hF'E'
    (fun j ↦ (le_sup_left : E ≤ E') (hsE j))
    (algebraicIndependent_sup hC.le hsE hD.algebraicIndependent hl.coe_range) (by
      intro x hx
      let K := F' ⊔ Subfield.closure (Set.range s)
      have h1 : ∀ a ∈ K ⊔ Subfield.closure (E : Set Ω), IsAlgebraic K a := fun a ha ↦
        isAlgebraic_sup_closure (fun z hz ↦ isAlgebraic_mono
          (sup_le_sup_right le_sup_left _) (hD.alg z hz)) ha
      refine h1 x ((?_ : E' ≤ _) hx)
      rw [Subfield.closure_eq]
      exact sup_le le_sup_right ((le_sup_right.trans le_sup_left : _ ≤ K).trans le_sup_left))
  have hval := isValRing_gauss (ρ := ρ) hV.val hl
  have hD'V : ∀ i, ∀ v ∈ gauss ρ l, D' i v ∈ gauss ρ l := by
    intro i
    refine stable_gauss hV.val hl (hD'.der i) (fun v hv ↦ ?_) fun j ↦ ?_
    · rw [hD.eqOn hD' le_sup_left le_sup_left i (hV.val.le v hv)]
      exact hDV i v hv
    · exact (hD'.der i).const _ (mem_sup_closure (Set.mem_range_self j))
  -- the prime divisor of the larger field
  have hV' : IsPrimeDiv F' E' (n + 1) (gauss ρ l) :=
    ⟨hval, closure_le_gauss hρ hV.const, ⟨π⁻¹, (le_sup_left : E ≤ E')
      (E.inv_mem (hV.val.le _ hπ.mem)), inv_notMem_gauss hV.val hρ hl
      (E.inv_mem (hV.val.le _ hπ.mem)) hπ.inv⟩, n, rfl, w,
      resInd_gauss hV.val hρ hl hC.le hV.const hw⟩
  obtain ⟨h, hh, u, hu, hgu⟩ := hP.2 _ hV'
  have hJ : jac δ s ≠ 0 := hD.jac_ne_zero hC
  have hJE : jac δ s ∈ E := hC.jac_mem hsE
  have h1 : aeval l P = h * jac D' u ^ m * jac δ s ^ m := by
    rw [hgu, hD'.jac_chain hC'.der fun j ↦ hval.le _ (hu j),
      hC.jac_eq hC' le_sup_left le_sup_left hsE]
    ring
  have h2 : aeval l (C (⟨_, E.inv_mem (E.pow_mem hJE m)⟩ : E) * P) ∈ gauss ρ l := by
    rw [map_mul, aeval_C, h1]
    have h3 : (jac δ s ^ m)⁻¹ * (h * jac D' u ^ m * jac δ s ^ m) = h * jac D' u ^ m := by
      field_simp
    have h4 : h * jac D' u ^ m ∈ gauss ρ l :=
      Subring.mul_mem _ hh (Subring.pow_mem _ (jac_mem fun i j ↦ hD'V i _ (hu j)) m)
    rw [← h3] at h4
    exact h4
  have h3 := coeff_mem_of_gauss hV.val hρ hl h2 μ
  rw [coeff_C_mul] at h3
  refine ⟨_, h3, s, hsV, ?_⟩
  change (P.coeff μ : Ω) = (jac δ s ^ m)⁻¹ * P.coeff μ * jac δ s ^ m
  field_simp

end P0096
