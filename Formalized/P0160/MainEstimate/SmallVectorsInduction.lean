module

public import Formalized.P0160.FullSymmetry
public import Formalized.P0160.MainEstimate.SmallVectorsBase
public import Formalized.P0160.MainEstimate.SmallVectorsStep

/-!
# Small vectors over fields of finite transcendence degree

The constant is uniform in the other positions. It may depend on the field at position zero.
We adjoin one element at a time, taking algebraic closures along the way.
-/

@[expose] public section

universe w

namespace P0160.System

variable {e : ℝ} {S : System.{w} e} {a b : ℚ}

theorem isBase_acl {n : ℕ} {y : Fin n → S.L} (hS : S.IsClosed)
    (hy : ∀ i, y i ∈ S.sector a b {0}) (hyi : AlgebraicIndependent (S.sector a b ∅) y) :
    IsBase S a b (S.acl a b (Set.range y)) where
  outer_le := sector_le_acl _
  le := acl_le_sector hS (Set.range_subset_iff.2 hy)
  closed := isAlgClosed_acl hS _
  exists_basis := ⟨n, y, fun i => subset_acl _ ⟨i, rfl⟩, hyi, fun _ h => mem_acl.1 h⟩

/-- Any finite family in position zero is contained in such a field. -/
theorem exists_isBase (hS : S.IsClosed) {ι : Type*} [Finite ι] {x : ι → S.L}
    (hx : ∀ i, x i ∈ S.sector a b {0}) :
    ∃ T, IsBase S a b T ∧ ∀ i, x i ∈ T := by
  obtain ⟨n, y, hy, hyi, hx'⟩ := exists_independent_acl hx
  exact ⟨_, isBase_acl hS hy hyi, hx'⟩

variable [Countable S.L] (R : S.H.Repr)

theorem smallVectors_acl (hS : S.IsClosed) (hsb : S.HasSmallBases)
    (hpos : ∃ c ∈ S.supp ∅, 0 < S.H.ht c) (h0 : a < 0 ∧ 0 < b) (n : ℕ) :
    ∀ {y : Fin n → S.L}, (∀ i, y i ∈ S.sector a b {0}) →
      AlgebraicIndependent (S.sector a b ∅) y →
        ∃ C, 0 ≤ C ∧ SmallVectors R a b (S.acl a b (Set.range y)) C := by
  induction n with
  | zero =>
    intro y _ _
    have := isAlgClosed_sector (a := a) (b := b) hS ∅
    have hE : S.acl a b (Set.range y) = S.sector a b ∅ := by
      refine le_antisymm (acl_le (fun _ => mem_of_isAlgebraic) le_rfl ?_) (sector_le_acl _)
      rintro _ ⟨i, _⟩
      exact i.elim0
    rw [hE]
    exact ⟨_, S.H.rho_nonneg, smallVectors_base hsb R⟩
  | succ n ih =>
    intro y hy hyi
    let z : Fin n → S.L := fun i => y i.castSucc
    have hz (i) : z i ∈ S.sector a b {0} := hy _
    have hzi : AlgebraicIndependent (S.sector a b ∅) z :=
      hyi.comp Fin.castSucc (Fin.castSucc_injective n)
    have hTE : S.acl a b (Set.range z) ≤ S.acl a b (Set.range y) := by
      refine acl_le (fun _ => mem_acl_of_isAlgebraic) (sector_le_acl _) ?_
      rintro _ ⟨i, rfl⟩
      exact subset_acl _ ⟨i.castSucc, rfl⟩
    obtain ⟨C, hC₀, hC⟩ := ih hz hzi
    obtain ⟨htT, halg⟩ := acl_last hyi
    refine ⟨_, ?_, SmallVectors.adjoin hS hsb hpos h0 (isBase_acl hS hz hzi) hTE
      (isBase_acl hS hy hyi).le (subset_acl _ ⟨Fin.last n, rfl⟩) htT halg hC₀ hC⟩
    have := S.H.rho_nonneg
    positivity

/-- The bound is simultaneous for all matrices over the compositum with the given field. -/
theorem IsBase.smallVectors {T : Subfield S.L} (hT : IsBase S a b T)
    (hS : S.IsClosed) (hsb : S.HasSmallBases) (hpos : ∃ c ∈ S.supp ∅, 0 < S.H.ht c)
    (h0 : a < 0 ∧ 0 < b) : ∃ C, 0 ≤ C ∧ SmallVectors R a b T C := by
  obtain ⟨n, y, hy, hyi, halg⟩ := hT.exists_basis
  have := hT.closed
  have hE : T = S.acl a b (Set.range y) := le_antisymm (fun c hc => mem_acl.2 (halg c hc))
    (acl_le (fun _ => mem_of_isAlgebraic) hT.outer_le (Set.range_subset_iff.2 hy))
  rw [hE]
  exact smallVectors_acl R hS hsb hpos h0 n (fun i => hT.le (hy i)) hyi

end P0160.System
