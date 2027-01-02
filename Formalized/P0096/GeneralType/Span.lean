module

public import Formalized.P0096.GeneralType.Map

/-!
# P0096: linear combinations of regular forms

Let `L` be an extension of `F` that is linearly disjoint from `E` over `F`. If all regular forms on
`L ⊔ E` over `L` are linear combinations of regular forms on `E` over `F` with coefficients in `L`,
and if `L ⊔ E` is of general type over `L`, then `E` is of general type over `F`.

## Main definitions

* `P0096.IsComb F E L δ m g`: the element `g` is a linear combination of coefficients of regular
  `m`-canonical forms on `E` over `F` with coefficients in `L`.

## Main statements

* `P0096.IsGeneralType.descend_of`.
-/

@[expose] public section

namespace P0096

variable {Ω : Type} [Field Ω] {F E L : Subfield Ω} {d : ℕ} {δ : Fin d → Ω → Ω} {m : ℕ}

/-- The element `g` is a linear combination of coefficients of regular `m`-canonical forms on `E`
over `F` with coefficients in `L`. -/
def IsComb (F E L : Subfield Ω) {d : ℕ} (δ : Fin d → Ω → Ω) (m : ℕ) (g : Ω) : Prop :=
  ∃ (n : ℕ) (c e : Fin n → Ω), (∀ i, c i ∈ L) ∧ (∀ i, RegForm F E δ m (e i)) ∧ g = ∑ i, c i * e i

theorem IsComb.div_mem {g g' : Ω} (hg : IsComb F E L δ m g) (hg' : IsComb F E L δ m g')
    (h0 : g' ≠ 0) : g / g' ∈ L ⊔ formField F E δ m := by
  obtain ⟨n, c, e, hc, he, rfl⟩ := hg
  obtain ⟨n', c', e', hc', he', rfl⟩ := hg'
  obtain ⟨i₀, hi₀⟩ : ∃ i, e' i ≠ 0 := by
    by_contra h1
    push Not at h1
    exact h0 (Finset.sum_eq_zero fun i _ ↦ by rw [h1, mul_zero])
  have key : ∀ {n : ℕ} {c e : Fin n → Ω}, (∀ i, c i ∈ L) → (∀ i, RegForm F E δ m (e i)) →
      (∑ i, c i * e i) / e' i₀ ∈ L ⊔ formField F E δ m := by
    intro n c e hc he
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Subfield.sum_mem _ fun i _ ↦ ?_
    rw [← div_eq_mul_inv, mul_div_assoc]
    refine Subfield.mul_mem _ ((le_sup_left : L ≤ _) (hc i)) ?_
    exact (le_sup_right : formField F E δ m ≤ _)
      (mem_sup_closure ⟨_, _, he i, he' i₀, hi₀, rfl⟩)
  have h1 := Subfield.div_mem _ (key hc he) (key hc' he')
  rwa [div_div_div_cancel_right₀ hi₀] at h1

/-- An element of `E` that is algebraic over a field which is linearly disjoint from `E` over `N` is
algebraic over `N`. -/
theorem isAlgebraic_of_linDisj {N L' : Subfield Ω} (h : LinDisj N E L') {x : Ω} (hx : x ∈ E)
    (hxL : IsAlgebraic L' x) : IsAlgebraic N x := by
  obtain ⟨p, hp, hpx⟩ := hxL
  have h1 : ¬ LinearIndependent N fun i : Fin (p.natDegree + 1) ↦ x ^ (i : ℕ) := by
    intro h2
    have h3 := (linInd_iff L' _).1 (h _ _ (fun i ↦ E.pow_mem hx _) h2)
      (fun i ↦ (p.coeff i : Ω)) (fun i ↦ (p.coeff i).2) (by
        rw [Polynomial.aeval_eq_sum_range, Finset.sum_range] at hpx
        exact hpx) (Fin.last _)
    exact Polynomial.leadingCoeff_ne_zero.2 hp (Subtype.ext h3)
  rw [linInd_iff] at h1
  push Not at h1
  obtain ⟨c, hc, hs, i, hi⟩ := h1
  let q : Polynomial N := ∑ i : Fin (p.natDegree + 1), Polynomial.monomial (i : ℕ) ⟨c i, hc i⟩
  have hq : ∀ i : Fin (p.natDegree + 1), (q.coeff i : Ω) = c i := by
    intro i
    simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single i]
    · rw [Finsupp.single_eq_same]
    · intro j _ hji
      exact Finsupp.single_eq_of_ne fun h2 ↦ hji (Fin.ext h2).symm
    · exact fun h2 ↦ absurd (Finset.mem_univ i) h2
  refine ⟨q, fun h2 ↦ hi ?_, ?_⟩
  · rw [← hq i, h2]
    rfl
  · rw [map_sum, ← hs]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.aeval_monomial]
    rfl

/-- A criterion for the descent of general type to a smaller base field. -/
theorem IsGeneralType.descend_of [CharZero Ω] (hFL : F ≤ L) (hdisj : LinDisj F E L)
    (hfg : ∃ S : Finset Ω, E = F ⊔ Subfield.closure S) {t : Fin d → Ω} {δ' : Fin d → Ω → Ω}
    (hC : Coord F E t δ) (hC' : Coord L (L ⊔ E) t δ') (hG : IsGeneralType L (L ⊔ E))
    (hspan : ∀ m g, RegForm L (L ⊔ E) δ' m g → IsComb F E L δ m g) : IsGeneralType F E := by
  obtain ⟨m, hm, h1⟩ := hG.coord hC'
  have h2 : formField L (L ⊔ E) δ' m ≤ formField F E δ m ⊔ L := by
    refine sup_closure_le.2 ⟨le_sup_right, ?_⟩
    rintro _ ⟨g, g', hg, hg', h0, rfl⟩
    have h3 := (hspan m g hg).div_mem (hspan m g' hg') h0
    rwa [sup_comm] at h3
  refine ⟨hfg, d, t, δ, hC, m, hm, fun x hx ↦ ?_⟩
  exact isAlgebraic_of_linDisj (hdisj.base le_sup_left (formField_le hC.le m) hFL) hx
    (isAlgebraic_mono h2 (h1 x ((le_sup_right : E ≤ L ⊔ E) hx)))

end P0096
