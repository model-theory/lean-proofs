module

public import Formalized.P0038.Plus.Union
public import Mathlib.SetTheory.Cardinal.Free

/-!
# The cardinality of `G(S)`

If `Q` is infinite, then `Q⁺` has the same cardinality as `Q`, because there are as many triples as
elements of `Q`. So for an infinite set `S` the groups `Q_n(S)` and `G(S)` have the cardinality of
`S` (`P0038.mk_qGroup`, `P0038.mk_gGroup`).
-/

@[expose] public section

universe u

open scoped Cardinal

namespace P0038

theorem mk_freeGroup_le (α : Type u) : #(FreeGroup α) ≤ max #α ℵ₀ := by
  obtain h | h := isEmpty_or_nonempty α
  · have : Subsingleton (FreeGroup α) := inferInstance
    exact ((Cardinal.le_one_iff_subsingleton.2 this).trans Cardinal.one_le_aleph0).trans
      (le_max_right ..)
  · exact (Cardinal.mk_freeGroup α).le

theorem mk_triple_le (Q : Type u) [Group Q] [Infinite Q] : #(Triple Q) ≤ #Q := by
  have h₀ := Cardinal.aleph0_le_mk Q
  let f : Triple Q → Finset Q × Q × Q := fun l => (l.finite.toFinset, l.x, l.y)
  have hf : Function.Injective f := fun l l' h => by
    obtain ⟨h₁, h₂, h₃⟩ : l.finite.toFinset = l'.finite.toFinset ∧ l.x = l'.x ∧ l.y = l'.y := by
      simpa [f] using h
    exact Triple.ext (by simpa using h₁) h₂ h₃
  refine (Cardinal.mk_le_of_injective hf).trans ?_
  rw [Cardinal.mk_prod, Cardinal.mk_prod]
  simp only [Cardinal.lift_id, Cardinal.mk_finset_of_infinite, Cardinal.mul_eq_self h₀, le_refl]

theorem mk_plus_le (Q : Type u) [Group Q] [Infinite Q] : #(Plus Q) ≤ #Q := by
  have h₀ := Cardinal.aleph0_le_mk Q
  have h₁ : #(Plus Q) ≤ #(FreeGroup (FreeGroup (Triple Q) × Q)) :=
    Cardinal.mk_le_of_surjective (PresentedGroup.mk_surjective {r | PlusRel Q r})
  have h₂ : #(FreeGroup (Triple Q)) ≤ #Q :=
    (mk_freeGroup_le _).trans (max_le (mk_triple_le Q) h₀)
  refine h₁.trans ((mk_freeGroup_le _).trans (max_le ?_ h₀))
  rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
  exact (mul_le_mul' h₂ le_rfl).trans (Cardinal.mul_eq_self h₀).le

variable (S : Type u) [Infinite S]

instance (n : ℕ) : Infinite (QGroup S n) :=
  .of_injective (fun s => QGroup.map (Nat.zero_le n) (FreeGroup.of s : FreeGroup S))
    ((QGroup.map_injective _).comp FreeGroup.of_injective)

theorem mk_qGroup_le (n : ℕ) : #(QGroup S n) ≤ #S := by
  induction n with
  | zero => exact (mk_freeGroup_le S).trans (max_le le_rfl (Cardinal.aleph0_le_mk S))
  | succ n ih => exact (mk_plus_le (QGroup S n)).trans ih

/-- For an infinite set `S` the group `G(S)` has the cardinality of `S`. -/
theorem mk_gGroup : #(GGroup S) = #S := by
  refine le_antisymm ?_ ?_
  · have h : #(GGroup S) ≤ #(Σ n : ULift.{u} ℕ, QGroup S n.down) :=
      Cardinal.mk_le_of_surjective (f := fun p => GGroup.of p.1.down p.2) fun p => by
        obtain ⟨n, -, q, rfl⟩ := GGroup.exists_of 0 p
        exact ⟨⟨⟨n⟩, q⟩, rfl⟩
    refine h.trans ?_
    rw [Cardinal.mk_sigma]
    refine (Cardinal.sum_le_sum _ (fun _ => #S) fun n : ULift ℕ => mk_qGroup_le S n.down).trans ?_
    rw [Cardinal.sum_const', Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
    exact (Cardinal.aleph0_mul_eq (Cardinal.aleph0_le_mk S)).le
  · exact Cardinal.mk_le_of_injective
      (f := fun s => GGroup.of 0 (FreeGroup.of s : FreeGroup S))
      ((GGroup.of_injective 0).comp FreeGroup.of_injective)

end P0038
