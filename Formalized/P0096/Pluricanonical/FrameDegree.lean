module

public import Formalized.P0096.Pluricanonical.SmallDegree
public import Formalized.P0096.Pluricanonical.Permute
public import Mathlib.FieldTheory.Relrank

@[expose] public section

/-! # Bounding the degree by fixing a projective frame -/

namespace P0096.FrameDegree
open IntermediateField Set SmallDegree
variable {K R L : Type} [Field K] [Field R] [Field L] [Algebra K R] [Algebra K L]
  {m b n r : ℕ}

theorem degree_of_le {B C : IntermediateField K R} (h : B ≤ C)
    [FiniteDimensional B R] :
    FiniteDimensional C R ∧ Module.finrank C R ≤ Module.finrank B R := by
  let := (IntermediateField.inclusion h).toAlgebra
  have : IsScalarTower B C R := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional C R := Module.Finite.of_restrictScalars_finite B C R
  refine ⟨this, ?_⟩
  exact Nat.le_of_dvd Module.finrank_pos
    ⟨_, by rw [Nat.mul_comm]; exact (Module.finrank_mul_finrank B C R).symm⟩

/-- Adjoining one marked point to A costs at most the degree over B. -/
theorem one_degree (A : IntermediateField K L) (B : IntermediateField K R)
    [FiniteDimensional B R] (f : R →ₐ[K] L) (hf : B ≤ A.comap f) :
    let U := extendScalars (le_sup_left : A ≤ A ⊔ f.fieldRange)
    FiniteDimensional A U ∧ Module.finrank A U ≤ Module.finrank B R := by
  obtain ⟨hfin, hdeg⟩ := degree_of_le hf
  have h := Module.rank_lt_aleph0 (A.comap f) R
  rw [rank_comap] at h
  have h' := (relrank_sup_left_le h).trans_lt h
  rw [relrank_eq_rank_of_le le_sup_left] at h'
  refine ⟨Module.rank_lt_aleph0_iff.mp h', ?_⟩
  rw [← relfinrank_eq_finrank_of_le]
  rw [finrank_comap] at hdeg
  exact (relfinrank_sup_left_le (by rw [← finrank_comap]; exact Module.finrank_pos.ne')).trans hdeg

/-- A compositum of finitely many extensions of bounded degree. -/
theorem degree_sup {U : Type} [Field U] [Algebra U L] {J : Type} [Fintype J]
    (C : J → IntermediateField U L) {D : ℕ} (h : ∀ j, Module.finrank U (C j) ≤ D) :
    Module.finrank U ↥(⨆ j, C j) ≤ D ^ Fintype.card J := by
  classical
  suffices ∀ s : Finset J, Module.finrank U ↥(s.sup C) ≤ D ^ s.card by
    rw [← Finset.sup_univ_eq_iSup, ← Finset.card_univ]
    exact this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty, IntermediateField.finrank_bot, Finset.card_empty, pow_zero]
  | insert j s hj ih =>
    rw [Finset.sup_insert, Finset.card_insert_of_notMem hj, pow_succ']
    exact (finrank_sup_le _ _).trans (Nat.mul_le_mul (h j) ih)

/-- Once b points fix the frame, the degree is bounded independently of m. -/
theorem degree_of_frame (A : IntermediateField K L) (B : IntermediateField K R)
    [FiniteDimensional B R] (ε : Fin m → R →ₐ[K] L) (g : Fin b → Fin m)
    (hb : ∀ j, B ≤ A.comap (ε (g j)))
    (frame : ∀ E : IntermediateField K L, A ≤ E →
      (∀ j x, ε (g j) x ∈ E) → E = ⊤) :
    FiniteDimensional A L ∧ Module.finrank A L ≤ Module.finrank B R ^ b := by
  let C j := extendScalars (le_sup_left : A ≤ A ⊔ (ε (g j)).fieldRange)
  have hf (j) : FiniteDimensional A (C j) := (one_degree A B _ (hb j)).1
  have hu := frame ((⨆ j, C j).restrictScalars K)
    (fun x hx ↦ (⨆ j, C j).algebraMap_mem ⟨x, hx⟩)
    (fun j x ↦ (le_iSup C j) ((le_sup_right : (ε (g j)).fieldRange ≤
      A ⊔ (ε (g j)).fieldRange) ⟨x, rfl⟩))
  have he : (⨆ j, C j) = ⊤ := top_le_iff.mp fun x _ ↦
    (show x ∈ (⨆ j, C j).restrictScalars K by rw [hu]; trivial)
  have heq : Module.finrank A ↥(⨆ j, C j) = Module.finrank A L := by
    rw [he, finrank_top']
  have dh := degree_sup C fun j ↦ (one_degree A B _ (hb j)).2
  rw [Fintype.card_fin, heq] at dh
  exact ⟨Module.finite_of_finrank_pos (heq ▸ Module.finrank_pos), dh⟩

theorem finite_of_basis (ξ : Fin r → R) (hg : adjoin K (range ξ) = ⊤)
    (z : Fin n → R) (hz : IsTranscendenceBasis K z) :
    FiniteDimensional (adjoin K (range z)) R := by
  let B := adjoin K (range z)
  have h : Algebra.IsAlgebraic B R := hz.isAlgebraic_field
  have htop : adjoin B (range ξ) = ⊤ := by
    have hle : adjoin K (range ξ) ≤ (adjoin B (range ξ)).restrictScalars K :=
      adjoin_le_iff.mpr (fun _ hx ↦ subset_adjoin _ _ hx)
    rw [hg] at hle
    exact top_le_iff.mp fun _ hx ↦ hle hx
  have hfin : FiniteDimensional B (adjoin B (range ξ)) :=
    IntermediateField.finiteDimensional_adjoin (fun x _ ↦ Algebra.IsIntegral.isIntegral x)
  have hd := Module.finrank_pos (R := B) (M := ↥(adjoin B (range ξ)))
  rw [htop, finrank_top'] at hd
  exact Module.finite_of_finrank_pos hd

end P0096.FrameDegree
