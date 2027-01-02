module

public import Formalized.P0149.Defs
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.FieldTheory.Finiteness

/-!
# Good cosets and the case of dimension zero

Over a prime field every subgroup is a subspace. We verify that every point of a
coset counts the same errors and prove the conjecture for the two constant sets.
-/

@[expose] public section

namespace P0149

variable {p : ℕ} [Fact p.Prime] {G : Type*} [AddCommGroup G] [Module (ZMod p) G]

/-- The subgroup condition imposes no extra restrictions on the linear subspaces. -/
theorem exists_space (U : AddSubgroup G) :
    ∃ H : Submodule (ZMod p) G, H.toAddSubgroup = U :=
  ⟨AddSubgroup.toZModSubmodule p U, rfl⟩

/-- A different starting point in a coset gives the same number of errors. -/
theorem errors_add (A : Set G) (H : Submodule (ZMod p) G) (x g z : G) (u : H) :
    errors A H x g (z + u) = errors A H x g z := by
  refine Nat.card_congr ((Equiv.addLeft u).subtypeEquiv fun h => ?_)
  simp only [Equiv.coe_addLeft, Submodule.coe_add, add_assoc]

/-- The set of covered points is a union of cosets of the chosen subspace. -/
theorem mem_covered_add (A : Set G) (H : Submodule (ZMod p) G) {r : ℕ} (g : Fin r → G)
    (x z : G) (ε : ℝ) (u : H) :
    z + (u : G) ∈ covered A ε g x H ↔ z ∈ covered A ε g x H := by
  simp only [covered, Set.mem_ofPred_eq, errors_add]

/-- If no grid of side one can be shattered then every translate agrees everywhere. -/
theorem errors_eq_zero_of_not_shatters_one {A : Set G} (h : ¬ Shatters A 1)
    (H : Submodule (ZMod p) G) (x g z : G) : errors A H x g z = 0 := by
  refine Nat.card_eq_zero.2 (.inl ⟨?_⟩)
  rintro ⟨v, hv⟩
  apply hv
  have h' := mt shatters_one_iff.mpr h
  constructor
  · exact fun ha => by_contra fun hb => h' ⟨⟨_, ha⟩, ⟨_, hb⟩⟩
  · exact fun hb => by_contra fun ha => h' ⟨⟨_, hb⟩, ⟨_, ha⟩⟩

/-- One representative and the whole group work for `k = 1`. -/
theorem hasPacking_one [Finite G] {A : Set G} (h : ¬ Shatters A 1)
    {ε R D : ℝ} (hε : 0 < ε) (hR : 1 ≤ R) (hD : 0 ≤ D) :
    HasPacking p A ε R D := by
  refine ⟨1, 0, by simpa using hR, fun x => ⟨⊤, ?_, ?_⟩⟩
  · have hf := Submodule.finrank_quotient_add_finrank (⊤ : Submodule (ZMod p) G)
    rw [finrank_top, add_eq_right] at hf
    simpa [hf] using hD
  · have hc : covered A ε (0 : Fin 1 → G) x (⊤ : Submodule (ZMod p) G) = Set.univ := by
      refine Set.eq_univ_of_forall fun z => ⟨0, ?_⟩
      rw [errors_eq_zero_of_not_shatters_one h, Nat.cast_zero]
      exact mul_pos hε (by exact_mod_cast Nat.card_pos)
    rw [hc, Nat.card_coe_set_eq, Set.ncard_univ]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith)

/-- The conjecture is true for a grid of side one. -/
theorem packingConjecture_one (p : ℕ) [Fact p.Prime] : PackingConjecture p 1 := by
  refine ⟨1, one_pos, fun ε hε hε' => ⟨0, fun n _ A hA =>
    hasPacking_one hA hε ?_ (sq_nonneg _)⟩⟩
  rw [one_mul, Real.rpow_neg_one]
  exact (one_le_inv₀ hε).2 hε'.le

end P0149
