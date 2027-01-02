module

public import Formalized.P0160.MainEstimate.BalanceFrame
public import Formalized.P0160.MainEstimate.FrameGood

/-!
# The induction step for small vectors

The extension of the field in position zero is algebraic over the field obtained by adjoining
one transcendental element. We use a single curve for the entries of the matrix and a free
lattice over its function field. Balancing the summands allows us to return to the original
matrix with a factor of two in the constant.
-/

@[expose] public section

open Matrix
open scoped IntermediateField

universe w

namespace P0160.System

variable {e : ℝ} {S : System.{w} e} [Countable S.L] {a b : ℚ} {T E : Subfield S.L}
  {t : S.L} {R : S.H.Repr} {C₀ : ℝ}

/-- **Small vectors after adjoining one element and taking an algebraic extension.** -/
theorem SmallVectors.adjoin (hS : S.IsClosed) (hsb : S.HasSmallBases)
    (hpos : ∃ c ∈ S.supp ∅, 0 < S.H.ht c) (h0 : a < 0 ∧ 0 < b)
    (hT : IsBase S a b T) (hTE : T ≤ E) (hE : E ≤ S.sector a b {0})
    (ht : t ∈ E) (htT : t ∉ T) (halg : ∀ c ∈ E, IsAlgebraic T⟮t⟯ c)
    (hC₀ : 0 ≤ C₀) (hC : SmallVectors R a b T C₀) :
    SmallVectors R a b E (2 * (C₀ + 15 * S.H.rho)) := by
  intro P hP m r hr Y hY hdet
  obtain ⟨Γ, htE, hzE, hΓ⟩ := exists_curvePoint_matrix hT hTE hE ht htT halg hY
  let F := T ⊔ S.sector a b P
  have hTF : T ≤ F := le_sup_left
  obtain ⟨B⟩ := Γ.exists_frame hTF hΓ hdet
  have hF : S.supp ∅ ≤ F := fun _ hc => hTF (hT.outer_le (mem_sector_of_mem_supp hc))
  have hFV : F ≤ Subfield.closure ((F : Set S.L) ∪ {Γ.t, Γ.z}) :=
    fun _ hc => Subfield.subset_closure (.inl hc)
  have hVE := Γ.closure_le_sup hTE htE hzE (S.sector a b P)
  have := Fin.pos_iff_nonempty.1 hr
  exact B.hasSmall hS h0.1 hpos hE hF hFV hVE hr hdet
    (Γ.hasSmall_of_integral hS hsb hT h0 hP hC₀ hC hTE hE htE hzE)

end P0160.System
