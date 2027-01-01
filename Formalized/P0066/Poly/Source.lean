module

public import Formalized.P0066.Poly.Main
public import Formalized.P0066.Source

/-!
# The group in a polynomially bounded structure, with the definitions of the textbooks

This file states Theorem 1.2 (`P0066.Poly.exists_polynomiallyBounded`) with the definitions of
`Formalized.P0066.Source`, in which the dimension of a definable set is the largest dimension of a
cell that it contains (`P0066.Poly.exists_group`). It also derives from it that an abelian
torsion-free group of dimension two that is definable in an o-minimal expansion of a real closed
field need not be the product of two definable subgroups of dimension one
(`P0066.Poly.not_forall_split`).
-/

@[expose] public section

open FirstOrder Set P0066.Source
open FirstOrder.Language (realFieldLang realFieldWith orderedStructure_realFieldWith
  definableField_realFieldWith definableOver_realFieldWith definableOver_iff_definable)

namespace P0066.Poly

section Structure

variable {m : ℕ} (F : (Fin m → ℝ) → ℝ)

theorem expandsField_realFieldWith :
    letI := realFieldWith F
    ExpandsField (realFieldLang m) ℝ := by
  let := realFieldWith F
  have := orderedStructure_realFieldWith F
  have := definableField_realFieldWith F
  exact ⟨definableOver_iff_definable.1 (by fun_prop), definableOver_iff_definable.1 (by fun_prop),
    definableOver_iff_definable.1 (by fun_prop)⟩

end Structure

/-- **Theorem 1.2.** There is a function `F : ℝ × ℝ → ℝ` such that the structure
`(ℝ, ≤, +, ·, F)` is o-minimal and polynomially bounded and has the following property. The set
`G = (0, ∞) × ℝ` with the operation `(x, s) * (y, t) = (x * y, s + t + F x y)` is an abelian
torsion-free group, and `{1} × ℝ` is the only definable subgroup of dimension one. The group `G` is
definable and has dimension two. -/
theorem exists_group :
    ∃ F : ℝ → ℝ → ℝ, letI := realFieldWith fun v : Fin 2 → ℝ => F (v 0) (v 1);
      IsOMinimal (realFieldLang 2) ℝ ∧ (realFieldLang 2).IsPolynomiallyBounded ∧
      ∃ _ : CommGroup {v : Fin 2 → ℝ | 0 < v 0},
        (∀ g h : {v : Fin 2 → ℝ | 0 < v 0},
          (g * h).1 = ![g.1 0 * h.1 0, g.1 1 + h.1 1 + F (g.1 0) (h.1 0)]) ∧
        IsDefinableGroup (realFieldLang 2) {v : Fin 2 → ℝ | 0 < v 0} ∧
        HasDim (realFieldLang 2) {v : Fin 2 → ℝ | 0 < v 0} 2 ∧
        (∀ g : {v : Fin 2 → ℝ | 0 < v 0}, ∀ k : ℕ, k ≠ 0 → g ^ k = 1 → g = 1) ∧
        ∀ H : Subgroup {v : Fin 2 → ℝ | 0 < v 0},
          IsDefinableSubgroup (realFieldLang 2) H 1 ↔ ∀ g, g ∈ H ↔ g.1 0 = 1 := by
  obtain ⟨F, hO, hP, G, hG, htf, hH⟩ := exists_polynomiallyBounded
  let := realFieldWith fun v : Fin 2 → ℝ => F (v 0) (v 1)
  have := orderedStructure_realFieldWith fun v : Fin 2 → ℝ => F (v 0) (v 1)
  have := definableField_realFieldWith fun v : Fin 2 → ℝ => F (v 0) (v 1)
  refine ⟨F, isOMinimal_iff.2 hO, hP, G, hG, ?_, ?_, htf, fun H => ?_⟩
  · have h1 := (definableOver_realFieldWith fun v : Fin 2 → ℝ => F (v 0) (v 1)).mono
      (empty_subset univ)
    refine ⟨definableOver_iff_definable.1 (by fun_prop), ?_⟩
    have h2 : {z : (Fin 2 ⊕ Fin 2) ⊕ Fin 2 → ℝ | ∃ x y : {v : Fin 2 → ℝ | 0 < v 0},
        z = Sum.elim (Sum.elim x y) ((x * y : {v : Fin 2 → ℝ | 0 < v 0}) : Fin 2 → ℝ)} =
      {z | 0 < z (.inl (.inl 0)) ∧ 0 < z (.inl (.inr 0)) ∧
        z (.inr 0) = z (.inl (.inl 0)) * z (.inl (.inr 0)) ∧
        z (.inr 1) = z (.inl (.inl 1)) + z (.inl (.inr 1)) +
          F (z (.inl (.inl 0))) (z (.inl (.inr 0)))} := by
      ext z
      constructor
      · rintro ⟨x, y, rfl⟩
        refine ⟨x.2, y.2, ?_, ?_⟩
        · exact congrFun (hG x y) 0
        · exact congrFun (hG x y) 1
      · rintro ⟨hx, hy, h3, h4⟩
        refine ⟨⟨fun i => z (.inl (.inl i)), hx⟩, ⟨fun i => z (.inl (.inr i)), hy⟩, ?_⟩
        rw [hG]
        funext i
        rcases i with (i | i) | i
        · rfl
        · rfl
        · fin_cases i
          exacts [h3, h4]
    rw [h2]
    refine definableOver_iff_definable.1 ?_
    have h3 := h1.comp (g := fun z : (Fin 2 ⊕ Fin 2) ⊕ Fin 2 → ℝ =>
      ![z (.inl (.inl 0)), z (.inl (.inr 0))]) (by fun_prop)
    exact .and (by fun_prop) (.and (by fun_prop) (.and (by fun_prop)
      (.eq (by fun_prop) (.add (by fun_prop) h3))))
  · have h1 : IsOpen {w : Fin 2 → ℝ | 0 < w 0} := isOpen_lt continuous_const (continuous_apply 0)
    have h2 : (![1, 0] : Fin 2 → ℝ) ∈ {w : Fin 2 → ℝ | 0 < w 0} := one_pos (α := ℝ)
    refine (hasDim_iff (expandsField_realFieldWith _) (isOMinimal_iff.2 hO)
      (definableOver_iff_definable.1 (by fun_prop)) ⟨_, h2⟩).2 ?_
    exact oDim_eq_of_interior_nonempty ⟨_, h1.interior_eq.symm ▸ h2⟩
  · refine Iff.trans (and_congr_right fun h => ?_) (hH H)
    exact hasDim_iff (expandsField_realFieldWith _) (isOMinimal_iff.2 hO) h ⟨_, 1, H.one_mem, rfl⟩

/-- An abelian torsion-free group of dimension two that is definable in an o-minimal expansion of a
real closed field need not be the product of two definable subgroups of dimension one. -/
theorem not_forall_split :
    ¬ ∀ (M : Type) [Field M] [LinearOrder M] [IsStrictOrderedRing M] [IsRealClosed M]
        [TopologicalSpace M] [OrderTopology M] (L : Language.{0, 0}) [L.Structure M],
        ExpandsField L M → IsOMinimal L M →
        ∀ (n : ℕ) (G : Set (Fin n → M)) [CommGroup G], IsDefinableGroup L G → HasDim L G 2 →
          (∀ g : G, ∀ k : ℕ, k ≠ 0 → g ^ k = 1 → g = 1) →
          ∃ H A : Subgroup G, IsDefinableSubgroup L H 1 ∧ IsDefinableSubgroup L A 1 ∧
            ∀ g : G, ∃ h ∈ H, ∃ a ∈ A, h * a = g := by
  intro h
  obtain ⟨F, hO, -, G, hG, hGd, hG2, htf, hH⟩ := exists_group
  let := realFieldWith fun v : Fin 2 → ℝ => F (v 0) (v 1)
  obtain ⟨H, A, hH1, hA1, hHA⟩ := h ℝ (realFieldLang 2) (expandsField_realFieldWith _) hO 2
    {v : Fin 2 → ℝ | 0 < v 0} hGd hG2 htf
  obtain ⟨x, hx, y, hy, hxy⟩ := hHA ⟨![2, 0], two_pos (α := ℝ)⟩
  have h1 := congrFun (hG x y) 0
  rw [hxy] at h1
  have h2 : (2 : ℝ) = x.1 0 * y.1 0 := h1
  rw [((hH H).1 hH1 x).1 hx, ((hH A).1 hA1 y).1 hy] at h2
  norm_num at h2

end P0066.Poly
