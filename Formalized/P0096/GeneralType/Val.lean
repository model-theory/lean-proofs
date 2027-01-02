module

public import Formalized.P0096.GeneralType.Rank
public import Formalized.P0096.Independent
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# P0096: valuation rings and residues

Valuation rings of a subfield `E` of `Ω` are written as subrings of `Ω`.

## Main definitions

* `P0096.IsValRing E V`: the ring `V` is a valuation ring of `E`.
* `P0096.ResInd F V w`: the residues of the elements `w i` of `V` are algebraically independent over
  the field `F`, which is contained in `V`. In terms of `V` this means that the value of every
  nonzero polynomial over `F` at `w` is a unit of `V`.

## Main statements

* `P0096.IsValRing.mem_of_monic`: valuation rings are integrally closed.
* `P0096.exists_resInd`: a form of Abhyankar's inequality. If there are `n + e` elements of `V` with
  algebraically independent residues that depend on `e` elements over a subfield `E`, then there are
  `n` such elements in `E`.
-/

@[expose] public section

namespace P0096

open MvPolynomial

variable {Ω : Type} [Field Ω]

/-- The subring `V` of `Ω` is a valuation ring of the subfield `E`. -/
structure IsValRing (E : Subfield Ω) (V : Subring Ω) : Prop where
  le : ∀ x ∈ V, x ∈ E
  total : ∀ x ∈ E, x ∈ V ∨ x⁻¹ ∈ V

/-- The residues of the elements `w i` of the valuation ring `V` are algebraically independent over
the field `F`: the value at `w` of every nonzero polynomial over `F` is a unit of `V`. -/
def ResInd (F : Subfield Ω) (V : Subring Ω) {n : ℕ} (w : Fin n → Ω) : Prop :=
  (∀ i, w i ∈ V) ∧ ∀ p : MvPolynomial (Fin n) F, p ≠ 0 → aeval w p ≠ 0 ∧ (aeval w p)⁻¹ ∈ V

namespace IsValRing

variable {E : Subfield Ω} {V : Subring Ω} (h : IsValRing E V)

include h

theorem valuationRing : ValuationRing V := by
  have h1 : PreValuationRing V := ⟨fun a b ↦ ?_⟩
  · exact ⟨⟩
  by_cases ha : (a : Ω) = 0
  · exact ⟨0, Or.inr (by rw [mul_zero]; exact (Subtype.ext ha).symm)⟩
  by_cases hb : (b : Ω) = 0
  · exact ⟨0, Or.inl (by rw [mul_zero]; exact (Subtype.ext hb).symm)⟩
  rcases h.total ((b : Ω) / a) (E.div_mem (h.le b b.2) (h.le a a.2)) with h1 | h1
  · exact ⟨⟨_, h1⟩, Or.inl (Subtype.ext (mul_div_cancel₀ _ ha))⟩
  · rw [inv_div] at h1
    exact ⟨⟨_, h1⟩, Or.inr (Subtype.ext (mul_div_cancel₀ _ hb))⟩

/-- The residue field. -/
theorem exists_residue : ∃ (κ : Type) (_ : Field κ) (ρ : V →+* κ),
    ∀ x : V, ρ x = 0 ↔ ((x : Ω) = 0 ∨ (x : Ω)⁻¹ ∉ V) := by
  have := h.valuationRing
  refine ⟨IsLocalRing.ResidueField V, inferInstance, IsLocalRing.residue V, fun x ↦ ?_⟩
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro h1
    by_contra h2
    push Not at h2
    refine h1 (IsUnit.of_mul_eq_one ⟨_, h2.2⟩ (Subtype.ext ?_))
    exact mul_inv_cancel₀ h2.1
  · rintro h1 ⟨u, hu⟩
    have h2 : (x : Ω) * ((u⁻¹ : Vˣ) : V) = 1 := by
      rw [← hu]
      exact congrArg Subtype.val u.mul_inv
    rcases h1 with h1 | h1
    · rw [h1, zero_mul] at h2
      exact zero_ne_one h2
    · exact h1 (by rw [inv_eq_of_mul_eq_one_right h2]; exact Subtype.prop _)

/-- The intersection with a subfield. -/
theorem inf {E₀ : Subfield Ω} (hE : E₀ ≤ E) : IsValRing E₀ (V ⊓ E₀.toSubring) := by
  refine ⟨fun x hx ↦ hx.2, fun x hx ↦ ?_⟩
  rcases h.total x (hE hx) with h1 | h1
  · exact Or.inl ⟨h1, hx⟩
  · exact Or.inr ⟨h1, E₀.inv_mem hx⟩

/-- Valuation rings are integrally closed. -/
theorem mem_of_monic {n : ℕ} {c : Fin n → Ω} (hc : ∀ i, c i ∈ V) {x : Ω} (hx : x ∈ E)
    (h0 : x ^ n + ∑ i, c i * x ^ (i : ℕ) = 0) : x ∈ V := by
  rcases h.total x hx with h1 | h1
  · exact h1
  by_cases hx0 : x = 0
  · rw [hx0]
    exact V.zero_mem
  rcases n with _ | n
  · simp at h0
  have h2 : x = -∑ i : Fin (n + 1), c i * x⁻¹ ^ (n - (i : ℕ)) := by
    have h3 : ∀ i : Fin (n + 1), c i * x⁻¹ ^ (n - (i : ℕ)) = c i * x ^ (i : ℕ) * x⁻¹ ^ n := by
      intro i
      have h4 : x⁻¹ ^ n = x⁻¹ ^ (n - (i : ℕ)) * x⁻¹ ^ (i : ℕ) := by
        rw [← pow_add]
        congr 1
        omega
      have h5 : x ^ (i : ℕ) * x⁻¹ ^ (i : ℕ) = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hx0, one_pow]
      rw [h4]
      linear_combination (-(c i * x⁻¹ ^ (n - (i : ℕ)))) * h5
    rw [Finset.sum_congr rfl fun i _ ↦ h3 i, ← Finset.sum_mul]
    have h4 : ∑ i : Fin (n + 1), c i * x ^ (i : ℕ) = -x ^ (n + 1) := by linear_combination h0
    rw [h4, neg_mul, neg_neg, pow_succ', mul_assoc, ← mul_pow, mul_inv_cancel₀ hx0, one_pow,
      mul_one]
  rw [h2]
  exact V.neg_mem (V.sum_mem fun i _ ↦ V.mul_mem (hc i) (V.pow_mem h1 _))

/-- Finitely many nonzero elements have a largest one. -/
theorem exists_max {S : Finset Ω} (hS : S.Nonempty) (hSE : ∀ x ∈ S, x ∈ E ∧ x ≠ 0) :
    ∃ c ∈ S, ∀ x ∈ S, x * c⁻¹ ∈ V := by
  classical
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a =>
    refine ⟨a, Finset.mem_singleton_self a, fun x hx ↦ ?_⟩
    rw [Finset.mem_singleton.1 hx, mul_inv_cancel₀ (hSE a (Finset.mem_singleton_self a)).2]
    exact V.one_mem
  | cons a S ha hS ih =>
    rw [Finset.forall_mem_cons] at hSE
    obtain ⟨c, hc, hcS⟩ := ih hSE.2
    obtain ⟨hcE, hc0⟩ := hSE.2 c hc
    rcases h.total (a * c⁻¹) (E.mul_mem hSE.1.1 (E.inv_mem hcE)) with h1 | h1
    · refine ⟨c, Finset.mem_cons_of_mem hc, fun x hx ↦ ?_⟩
      rcases Finset.mem_cons.1 hx with rfl | hx
      · exact h1
      · exact hcS x hx
    · refine ⟨a, Finset.mem_cons_self a S, fun x hx ↦ ?_⟩
      rcases Finset.mem_cons.1 hx with rfl | hx
      · rw [mul_inv_cancel₀ hSE.1.2]
        exact V.one_mem
      · have h2 : x * a⁻¹ = x * c⁻¹ * (a * c⁻¹)⁻¹ := by
          rw [mul_inv, inv_inv]
          field_simp
        rw [h2]
        exact V.mul_mem (hcS x hx) h1

end IsValRing

/-! ### Polynomials with given coefficients -/

theorem exists_coeff_eq {σ R : Type*} [CommRing R] (s : Finset (σ →₀ ℕ)) (f : (σ →₀ ℕ) → R)
    (hf : ∀ m, m ∉ s → f m = 0) : ∃ P : MvPolynomial σ R, ∀ m, P.coeff m = f m := by
  classical
  refine ⟨∑ m ∈ s, monomial m (f m), fun m ↦ ?_⟩
  simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · exact (hf m h).symm

theorem eval₂_congr_coeff {σ A B C : Type*} [CommRing A] [CommRing B] [CommRing C] {f : A →+* C}
    {g : B →+* C} {P : MvPolynomial σ A} {Q : MvPolynomial σ B}
    (h : ∀ m, f (P.coeff m) = g (Q.coeff m)) (t : σ → C) : eval₂ f t P = eval₂ g t Q := by
  have h1 : MvPolynomial.map f P = MvPolynomial.map g Q := by
    ext m
    rw [coeff_map, coeff_map, h]
  rw [← eval_map, h1, eval_map]

/-! ### Residues of the elements of a subfield -/

section Residue

variable {E : Subfield Ω} {V : Subring Ω} {κ : Type} [Field κ] {ρ : V →+* κ}

/-- The residues of the elements of a subfield `K` form a subfield of the residue field. -/
def resF (hρ : ∀ x : V, ρ x = 0 ↔ ((x : Ω) = 0 ∨ (x : Ω)⁻¹ ∉ V)) (K : Subfield Ω) :
    Subfield κ where
  carrier := {y | ∃ x : V, (x : Ω) ∈ K ∧ ρ x = y}
  mul_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x * y, K.mul_mem hx hy, map_mul _ _ _⟩
  one_mem' := ⟨1, K.one_mem, map_one _⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, K.add_mem hx hy, map_add _ _ _⟩
  zero_mem' := ⟨0, K.zero_mem, map_zero _⟩
  neg_mem' := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨-x, K.neg_mem hx, map_neg _ _⟩
  inv_mem' := by
    rintro _ ⟨x, hx, rfl⟩
    by_cases h0 : ρ x = 0
    · rw [h0, inv_zero]
      exact ⟨0, K.zero_mem, map_zero _⟩
    · have h1 := (hρ x).not.1 h0
      push Not at h1
      refine ⟨⟨_, h1.2⟩, K.inv_mem hx, eq_inv_of_mul_eq_one_left ?_⟩
      rw [← map_mul, ← map_one ρ]
      exact congrArg ρ (Subtype.ext (inv_mul_cancel₀ h1.1))

variable (hρ : ∀ x : V, ρ x = 0 ↔ ((x : Ω) = 0 ∨ (x : Ω)⁻¹ ∉ V))

theorem mem_resF {K : Subfield Ω} {y : κ} : y ∈ resF hρ K ↔ ∃ x : V, (x : Ω) ∈ K ∧ ρ x = y :=
  Iff.rfl

/-- The value of a polynomial and its residue. -/
theorem residue_eval {σ : Type*} (z : σ → V) (q : MvPolynomial σ V) :
    ρ (eval z q) = eval₂ ρ (fun i ↦ ρ (z i)) q := by
  rw [← eval₂_id, MvPolynomial.hom_eval₂]
  rfl

theorem coe_eval {σ : Type*} (z : σ → V) (q : MvPolynomial σ V) :
    ((eval z q : V) : Ω) = eval₂ V.subtype (fun i ↦ (z i : Ω)) q := by
  rw [← eval₂_id, ← Subring.coe_subtype, MvPolynomial.hom_eval₂]
  rfl

/-- Algebraically independent residues over the residues of a field that lies in `V`. -/
theorem resInd_iff {F : Subfield Ω} (hF : ∀ x ∈ F, x ∈ V) {n : ℕ} (w : Fin n → V) :
    ResInd F V (fun i ↦ (w i : Ω)) ↔ AlgebraicIndependent (resF hρ F) fun i ↦ ρ (w i) := by
  have hFρ : ∀ x : V, (x : Ω) ∈ F → ρ x = 0 → x = 0 := by
    intro x hx h1
    rcases (hρ x).1 h1 with h2 | h2
    · exact Subtype.ext h2
    · exact absurd (hF _ (F.inv_mem hx)) h2
  constructor
  · intro h
    rw [algebraicIndependent_iff]
    intro P hP
    choose f hf hfP using fun m ↦ (mem_resF hρ).1 (P.coeff m).2
    have hf0 : ∀ m, m ∉ P.support → f m = 0 := fun m hm ↦ hFρ _ (hf m) (by
      rw [hfP, notMem_support_iff.1 hm]
      rfl)
    obtain ⟨q, hq⟩ := exists_coeff_eq P.support f hf0
    obtain ⟨p, hp⟩ := exists_coeff_eq P.support (fun m ↦ (⟨f m, hf m⟩ : F))
      fun m hm ↦ Subtype.ext (by
        change ((f m : V) : Ω) = 0
        rw [hf0 m hm]
        rfl)
    have h1 : aeval (fun i ↦ (w i : Ω)) p = (eval w q : V) := by
      rw [coe_eval]
      exact eval₂_congr_coeff (fun m ↦ by rw [hp, hq]; rfl) _
    have h2 : ρ (eval w q) = 0 := by
      rw [residue_eval, ← hP]
      exact eval₂_congr_coeff (fun m ↦ by rw [hq, hfP]; rfl) _
    have h0 : p = 0 := by
      by_contra hp0
      obtain ⟨h3, h4⟩ := h.2 p hp0
      rw [h1] at h3 h4
      rcases (hρ _).1 h2 with h5 | h5
      · exact h3 h5
      · exact h5 h4
    ext m
    have h3 : f m = 0 := by
      have h4 := hp m
      rw [h0] at h4
      exact Subtype.ext (congrArg Subtype.val h4).symm
    rw [← hfP, h3, map_zero]
    rfl
  · intro h
    refine ⟨fun i ↦ (w i).2, fun p hp ↦ ?_⟩
    obtain ⟨q, hq, hqe⟩ := exists_polynomial_lift p fun m ↦ hF _ (p.coeff m).2
    obtain ⟨P, hP⟩ := exists_coeff_eq p.support
      (fun m ↦ (⟨ρ (q.coeff m), ⟨q.coeff m, by rw [hq]; exact (p.coeff m).2, rfl⟩⟩ : resF hρ F))
      fun m hm ↦ Subtype.ext (by
        have h1 : q.coeff m = 0 := Subtype.ext (by rw [hq, notMem_support_iff.1 hm]; rfl)
        change ρ (q.coeff m) = 0
        rw [h1, map_zero])
    have h2 : aeval (fun i ↦ ρ (w i)) P = ρ (eval w q) := by
      rw [residue_eval]
      exact eval₂_congr_coeff (fun m ↦ by rw [hP]; rfl) _
    have h3 : ρ (eval w q) ≠ 0 := by
      rw [← h2]
      intro h4
      refine hp ?_
      have h5 := (algebraicIndependent_iff.1 h) P h4
      ext m
      have h6 : ρ (q.coeff m) = 0 := by
        have h7 := hP m
        rw [h5] at h7
        exact (congrArg Subtype.val h7).symm
      have h7 := hFρ _ (by rw [hq]; exact (p.coeff m).2) h6
      rw [← hq, h7]
      rfl
    have h4 := (hρ (eval w q)).not.1 h3
    push Not at h4
    rw [coe_eval, hqe] at h4
    exact h4

/-- Elements of a valuation ring whose residues are algebraically independent over the residues of
a subfield `E₀` are algebraically independent over `E₀`. -/
theorem algebraicIndependent_of_residue (h : IsValRing E V) {E₀ : Subfield Ω} (hE : E₀ ≤ E)
    {n : ℕ} {z : Fin n → V} (hz : AlgebraicIndependent (resF hρ E₀) fun i ↦ ρ (z i)) :
    AlgebraicIndependent E₀ fun i ↦ (z i : Ω) := by
  classical
  rw [algebraicIndependent_iff]
  intro p hp
  by_contra hp0
  obtain ⟨c, hc, hcV⟩ := h.exists_max (S := p.support.image fun m ↦ (p.coeff m : Ω)) (by
      simpa using hp0) (by
      intro x hx
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hx
      refine ⟨hE (p.coeff m).2, fun h1 ↦ mem_support_iff.1 hm (Subtype.ext h1)⟩)
  obtain ⟨m₀, hm₀, rfl⟩ := Finset.mem_image.1 hc
  have hc0 : (p.coeff m₀ : Ω) ≠ 0 := fun h1 ↦ mem_support_iff.1 hm₀ (Subtype.ext h1)
  let p' : MvPolynomial (Fin n) E₀ := C (p.coeff m₀)⁻¹ * p
  have hp' : ∀ m, (p'.coeff m : Ω) = p.coeff m * (p.coeff m₀ : Ω)⁻¹ := fun m ↦ by
    rw [coeff_C_mul, mul_comm]
    rfl
  obtain ⟨q, hq, hqe⟩ := exists_polynomial_lift (R := V) p' (fun m ↦ by
    rw [hp']
    by_cases hm : m ∈ p.support
    · exact hcV _ (Finset.mem_image_of_mem _ hm)
    · rw [notMem_support_iff.1 hm]
      exact (zero_mul (p.coeff m₀ : Ω)⁻¹).symm ▸ V.zero_mem)
  obtain ⟨P, hP⟩ := exists_coeff_eq q.support
    (fun m ↦ (⟨ρ (q.coeff m), ⟨q.coeff m, by rw [hq]; exact (p'.coeff m).2, rfl⟩⟩ : resF hρ E₀))
    fun m hm ↦ Subtype.ext (by
      change ρ (q.coeff m) = 0
      rw [notMem_support_iff.1 hm, map_zero])
  have h2 : aeval (fun i ↦ ρ (z i)) P = ρ (eval z q) := by
    rw [residue_eval]
    exact eval₂_congr_coeff (fun m ↦ by rw [hP]; rfl) _
  have h3 : eval z q = 0 := by
    refine Subtype.ext ?_
    rw [coe_eval, hqe, map_mul, hp, mul_zero]
    rfl
  rw [h3, map_zero] at h2
  have h4 := algebraicIndependent_iff.1 hz P h2
  have h5 : q.coeff m₀ = 1 := Subtype.ext (by
    rw [hq, hp', mul_inv_cancel₀ hc0]
    rfl)
  have h6 : ((P.coeff m₀ : resF hρ E₀) : κ) = ρ (q.coeff m₀) := congrArg Subtype.val (hP m₀)
  rw [h4, h5, map_one] at h6
  exact zero_ne_one h6

/-- The residues of the elements of `F(l)` belong to the field that is generated by the residues of
the elements of `F` and the residues of the elements `l s`. -/
theorem resF_closure_le {F : Subfield Ω} {σ : Type*} {l : σ → Ω} (hl : ∀ s, l s ∈ V)
    (hFV : ∀ x ∈ F ⊔ Subfield.closure (Set.range l), x ∈ V) :
    resF hρ (F ⊔ Subfield.closure (Set.range l)) ≤
      resF hρ F ⊔ Subfield.closure (Set.range fun s ↦ ρ ⟨l s, hl s⟩) := by
  have hF : ∀ x ∈ F, x ∈ V := fun x hx ↦ hFV x ((le_sup_left : F ≤ _) hx)
  have h1 : ∀ P : MvPolynomial σ F, ∃ hP : aeval l P ∈ V, ρ ⟨_, hP⟩ ∈
      resF hρ F ⊔ Subfield.closure (Set.range fun s ↦ ρ ⟨l s, hl s⟩) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a =>
      have h2 : aeval l (C a : MvPolynomial σ F) = (a : Ω) := aeval_C _ _
      refine ⟨by rw [h2]; exact hF a a.2, ?_⟩
      refine (le_sup_left : resF hρ F ≤ _) ⟨_, ?_, rfl⟩
      change aeval l (C a : MvPolynomial σ F) ∈ F
      rw [h2]
      exact a.2
    | add p q hp hq =>
      obtain ⟨hp1, hp2⟩ := hp
      obtain ⟨hq1, hq2⟩ := hq
      have h2 : aeval l (p + q) = aeval l p + aeval l q := map_add _ _ _
      refine ⟨by rw [h2]; exact V.add_mem hp1 hq1, ?_⟩
      have h3 : (⟨aeval l (p + q), by rw [h2]; exact V.add_mem hp1 hq1⟩ : V) =
        ⟨_, hp1⟩ + ⟨_, hq1⟩ := Subtype.ext h2
      rw [h3, map_add]
      exact Subfield.add_mem _ hp2 hq2
    | mul_X p s hp =>
      obtain ⟨hp1, hp2⟩ := hp
      have h2 : aeval l (p * X s) = aeval l p * l s := by rw [map_mul, aeval_X]
      refine ⟨by rw [h2]; exact V.mul_mem hp1 (hl s), ?_⟩
      have h3 : (⟨aeval l (p * X s), by rw [h2]; exact V.mul_mem hp1 (hl s)⟩ : V) =
        ⟨_, hp1⟩ * ⟨l s, hl s⟩ := Subtype.ext h2
      rw [h3, map_mul]
      exact Subfield.mul_mem _ hp2 (mem_sup_closure (Set.mem_range_self s))
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨P, Q, hQ, hxQ⟩ := mem_sup_closure_range.1 hx
  obtain ⟨hP1, hP2⟩ := h1 P
  obtain ⟨hQ1, hQ2⟩ := h1 Q
  have hQr : ρ ⟨_, hQ1⟩ ≠ 0 := by
    intro h2
    rcases (hρ _).1 h2 with h3 | h3
    · exact hQ h3
    · exact h3 (hFV _ (Subfield.inv_mem _ (aeval_mem le_sup_left
        (fun s ↦ mem_sup_closure (Set.mem_range_self s)) Q)))
  have h2 : x * ⟨_, hQ1⟩ = ⟨_, hP1⟩ := Subtype.ext hxQ
  have h3 := congrArg ρ h2
  rw [map_mul] at h3
  rw [eq_div_of_mul_eq hQr h3]
  exact Subfield.div_mem _ hP2 hQ2

end Residue

/-- A form of Abhyankar's inequality: if `n + e` elements of a valuation ring have algebraically
independent residues over `F`, and if they are algebraic over the field that is generated by `e`
elements over a subfield `E`, then there are `n` elements of `E` with algebraically independent
residues. -/
theorem exists_resInd {F E E' : Subfield Ω} {V : Subring Ω} (hV : IsValRing E' V)
    (hF : ∀ x ∈ F, x ∈ V) (hE : E ≤ E') {n e : ℕ} {z : Fin (n + e) → Ω}
    (hz : ResInd F V z) {s : Fin e → Ω}
    (hs : ∀ i, IsAlgebraic ↥(E ⊔ Subfield.closure (Set.range s)) (z i)) :
    ∃ w : Fin n → Ω, (∀ i, w i ∈ E) ∧ ResInd F V w := by
  obtain ⟨κ, _, ρ, hρ⟩ := hV.exists_residue
  let z' : Fin (n + e) → V := fun i ↦ ⟨z i, hz.1 i⟩
  have h1 : AlgebraicIndependent (resF hρ F) fun i ↦ ρ (z' i) := (resInd_iff hρ hF z').1 hz
  have h2 : rk (resF hρ E) (Set.range fun i ↦ ρ (z' i)) ≤ e := by
    by_contra h3
    have h4 : ((e + 1 : ℕ) : ℕ∞) ≤ rk (resF hρ E) (Set.range fun i ↦ ρ (z' i)) := by
      push_cast
      exact Order.add_one_le_of_lt (not_le.1 h3)
    obtain ⟨x, hx, hxi⟩ := exists_of_le_rk h4
    choose f hf using hx
    have h5 : AlgebraicIndependent (resF hρ E) fun i ↦ ρ (z' (f i)) := by
      convert hxi using 1
      funext i
      exact hf i
    have h6 := card_le_of_isAlgebraic (algebraicIndependent_of_residue hρ hV hE h5)
      fun i ↦ hs (f i)
    omega
  have h3 : ((n + e : ℕ) : ℕ∞) ≤ rk (resF hρ F) (resF hρ E) + e := by
    rw [← rk_range h1]
    exact (rk_mono _ Set.subset_union_right).trans ((rk_union_le_tower _ (resF hρ E) _).trans
      (by gcongr))
  have h4 : (n : ℕ∞) ≤ rk (resF hρ F) (resF hρ E) := by
    push_cast at h3
    exact (ENat.add_le_add_iff_right (ENat.natCast_ne_top e)).1 h3
  obtain ⟨x, hx, hxi⟩ := exists_of_le_rk h4
  choose w hwE hw using fun i ↦ (mem_resF hρ).1 (hx i)
  refine ⟨fun i ↦ w i, hwE, (resInd_iff hρ hF w).2 ?_⟩
  convert hxi using 1
  funext i
  exact hw i

end P0096
