module

public import Formalized.P0031.Main
public import Formalized.P0032.Sanity

/-!
# P0031: the notions are the usual ones

The theorems of this file are not used in the proof. They are meant for the reader who wants to
check that the final theorem speaks about the usual notions.

* `P0031.ringEquiv_eval`: a bijection between two models of Peano arithmetic that preserves `+` and
  `·` preserves all formulas of arithmetic. So it is an isomorphism of the models.
* `P0031.exists_ringAut_apply_ne`: a countable recursively saturated model has an automorphism that
  is not the identity. There are such models (`P0032.exists_countable_recursivelySaturated`).
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0031

variable {M N : Type} [ORingStructure M] [ORingStructure N]
  [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] [N↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem ringEquiv_zero (r : M ≃+* N) : r 0 = 0 := by
  have h := r.map_add 0 0
  rw [add_zero] at h
  exact left_eq_add.mp h

theorem ringEquiv_one (r : M ≃+* N) : r 1 = 1 := by
  have h := r.map_mul 1 1
  rw [mul_one] at h
  have h₀ : r 1 ≠ 0 := fun h' ↦
    one_ne_zero (M := M) (r.injective (h'.trans (ringEquiv_zero r).symm))
  exact (left_eq_mul₀ h₀).mp h

/-- The isomorphisms for `+` and `·` preserve the order. -/
theorem ringEquiv_lt (r : M ≃+* N) (x y : M) : r x < r y ↔ x < y := by
  have key {M N : Type} [ORingStructure M] [ORingStructure N] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
      [N↓[ℒₒᵣ] ⊧* 𝗣𝗔] (r : M ≃+* N) {x y : M} (h : x < y) : r x < r y := by
    obtain ⟨z, rfl⟩ := exists_add_of_le h.le
    rw [r.map_add]
    have hz : z ≠ 0 := by rintro rfl; simp at h
    have hz' : r z ≠ 0 := fun h' ↦ hz (r.injective (h'.trans (ringEquiv_zero r).symm))
    exact lt_add_of_pos_right _ (pos_iff_ne_zero.mpr hz')
  exact ⟨fun h ↦ by simpa using key r.symm h, key r⟩

/-- The isomorphisms for `+` and `·` preserve all formulas of arithmetic. -/
theorem ringEquiv_eval (r : M ≃+* N) {n : ℕ} (φ : ArithmeticSemisentence n) (v : Fin n → M) :
    N ⊧/(r ∘ v) φ ↔ M ⊧/v φ := by
  let f : M ≃ₛ[ℒₒᵣ] N :=
    { toFun := r
      func' := fun {k} f v ↦ by
        cases f
        · exact ringEquiv_zero r
        · exact ringEquiv_one r
        · exact r.map_add (v 0) (v 1)
        · exact r.map_mul (v 0) (v 1)
      rel' := fun {k} R v ↦ by
        cases R
        · exact fun h ↦ congrArg r h
        · exact (ringEquiv_lt r (v 0) (v 1)).mpr
      toFun_inj := r.injective
      rel_inv' := fun {k} R v ↦ by
        cases R
        · exact fun h ↦ r.injective h
        · exact (ringEquiv_lt r (v 0) (v 1)).mp
      toFun_bij := r.bijective }
  have h := f.toElementarySubstructure.isElementary (φ := Rewriting.emb φ) trivial v (fun _ ↦ 0)
  rw [Semiformula.eval_emb, Semiformula.eval_emb] at h
  exact h

/-- A countable recursively saturated model of Peano arithmetic has an automorphism that is not the
identity. -/
theorem exists_ringAut_apply_ne [Countable M] (hM : RecursivelySaturated ℒₒᵣ M) :
    ∃ (g : RingAut M) (x : M), g x ≠ x := by
  obtain ⟨e, he⟩ := exists_forall_of_recPred hM (P := fun m (v : Fin 1 → M) ↦ (m : M) < v 0)
    (by show_definable) ![] fun m ↦ ⟨((m + 1 : ℕ) : M), fun m' hm' ↦ by
      change (m' : M) < ((m + 1 : ℕ) : M)
      exact_mod_cast Nat.lt_succ_of_le hm'⟩
  have he' : e ∉ expSegment (0 : M) := fun ⟨n, hn⟩ ↦ by
    obtain ⟨l, hl⟩ := P0032.exists_natCast_iterate_exp (M := M) n 0
    rw [Nat.cast_zero] at hl
    exact (he l).not_ge (hl ▸ hn)
  obtain ⟨g, hg, -, x, -, hx⟩ := exists_mem_stab_apply_ne hM (isExpCut_expSegment 0) he' 0
  exact ⟨P0032.ringAutEquiv.symm ⟨g, hg.1⟩, x, hx⟩

end P0031
