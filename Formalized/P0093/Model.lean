module

public import Formalized.P0096.Tower

/-!
# P0093: the field

The field `K` of G. Conant, J. Freitag, C. Terry, C.-M. Tran, E. Walsberg and J. Ye, *A new stable
field*, arXiv:2612.31953v1, Section 2.2. It is the field of the construction for P0096 without
vertices and edges. The construction begins with the field `k` of the algebraic numbers. In every
step a generic point of an admissible variety over the last field is added, and every admissible
variety occurs infinitely often.

## Main statements

* `P0093.exists_model`: the field has the properties that are collected in `P0096.IsModel`.
* `P0093.B_eq`: without vertices and edges, the field `B` is the field of constants.
-/

@[expose] public section

namespace P0093

open P0096

/-- There is a countable field with the properties of `P0096.IsModel` and without vertices and
edges. -/
theorem exists_model (G : GeneralTypeFacts) : ∃ (Ω : Type) (_ : Field Ω) (_ : CharZero Ω)
    (_ : IsAlgClosed Ω) (_ : Countable Ω) (k₀ : Subfield Ω) (_ : IsAlgClosed k₀)
    (M : HField 0 Ω), M.E = ∅ ∧ IsModel G k₀ M := by
  obtain ⟨Ω, _, _, _, _, k, Z, hk, hZ⟩ := exists_ambient (Ix 0 ⊕ ℕ)
  choose y hy using fun s : Ix 0 ↦
    IsAlgClosed.exists_pow_nat_eq (Z (Sum.inl s) ^ 10 - 1) (n := 2) (by norm_num)
  let D : Ground 0 Ω := ⟨k, ∅, fun s ↦ Z (Sum.inl s), y, hk, hZ.comp _ Sum.inl_injective, hy,
    fun l ↦ l.elim0⟩
  have hζ : AlgebraicIndependent D.k₀ (Sum.elim D.z fun i ↦ Z (Sum.inr i)) := by
    convert hZ using 1
    funext s
    rcases s with s | s <;> rfl
  have : Nonempty (P0096.Task Ω) := ⟨⟨(0, 0, 0), Fin.elim0, Fin.elim0, Fin.elim0⟩⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat (P0096.Task Ω)
  have h := D.isModel (G := G) (τ := fun j ↦ f j.unpair.1) hζ fun t m₀ ↦ by
    obtain ⟨i, rfl⟩ := hf t
    exact ⟨Nat.pair i m₀, Nat.right_le_pair _ _, by simp⟩
  exact ⟨Ω, inferInstance, inferInstance, inferInstance, inferInstance, D.k₀, D.isAlgClosed, _,
    Set.image_empty _, h⟩

variable {Ω : Type} [Field Ω] {M : HField 0 Ω}

/-- Without vertices and edges, the field `B` is the field of constants. -/
theorem B_eq (hE : M.E = ∅) : M.B = M.k := by
  refine le_antisymm (Subfield.closure_le.2 fun x hx ↦ ?_) (IsModel.k_le_B M)
  rcases HField.mem_sub.1 hx with hx | ⟨l, -⟩ | ⟨v, ⟨l, -⟩, -⟩ | ⟨e, he, -⟩ | ⟨e, he, -⟩
  · exact hx
  · exact l.elim0
  · exact l.elim0
  · rw [hE] at he
    exact absurd he (Set.notMem_empty e)
  · rw [hE] at he
    exact absurd he (Set.notMem_empty e)

end P0093
