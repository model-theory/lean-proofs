module

public import Formalized.P0149.Rigidity
public import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Evaluating linear maps on a tuple

Expansion means that on every sufficiently short independent tuple of length s the
possible values of the linear map have codimension at most s. A failure of this property
is witnessed by a surjection onto s + 1 coordinates.
-/

@[expose] public section

open Module Function LinearMap

namespace P0149

noncomputable section

variable {p : ℕ} [Fact p.Prime] {X Y Z : Type*} {ι : Type*}
  [AddCommGroup X] [Module (ZMod p) X] [AddCommGroup Y] [Module (ZMod p) Y]
  [AddCommGroup Z] [Module (ZMod p) Z]

/-- Evaluation with values in Y. -/
def observe (v : ι → X) : (X →ₗ[ZMod p] Y) →ₗ[ZMod p] (ι → Y) where
  toFun g := fun i => g (v i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem observe_surj {v : ι → X} (hv : LinearIndependent (ZMod p) v) :
    Surjective (observe (Y := Y) (p := p) v) := by
  intro w
  let b := Basis.span hv
  let f := b.constr (ZMod p) w
  obtain ⟨g, hg⟩ := f.exists_extend
  refine ⟨g, funext fun i => ?_⟩
  change g (v i) = w i
  rw [← Basis.coe_span_apply hv]
  exact (DFunLike.congr_fun hg (b i)).trans (b.constr_basis _ w i)

theorem choose_lift {F : X →ₗ[ZMod p] Y} (hF : Surjective F) :
    ∃ S : Y →ₗ[ZMod p] X, ∀ y, F (S y) = y := by
  obtain ⟨S, hS⟩ := F.exists_rightInverse_of_surjective (range_eq_top.mpr hF)
  exact ⟨S, DFunLike.congr_fun hS⟩

/-- Evaluation of a bilinear map in its second argument. -/
def row (M : X →ₗ[ZMod p] X →ₗ[ZMod p] Y) (v : ι → X) :
    X →ₗ[ZMod p] ι → Y := (observe v).comp M

theorem row_apply (M : X →ₗ[ZMod p] X →ₗ[ZMod p] Y) (v : ι → X) (x : X) (i : ι) :
    row M v x i = M x (v i) := rfl

def Expands (M : X →ₗ[ZMod p] X →ₗ[ZMod p] Y) (b : ℕ) : Prop :=
  ∀ s : ℕ, s ≤ b → ∀ v : Fin s → X, LinearIndependent (ZMod p) v →
    (finrank (ZMod p) Y - 1) * s ≤ finrank (ZMod p) (row M v).range

theorem dim_tuple (p : ℕ) [Fact p.Prime] (Y : Type*) [AddCommGroup Y] [Module (ZMod p) Y]
    [Finite Y] (s : ℕ) : finrank (ZMod p) (Fin s → Y) = finrank (ZMod p) Y * s := by
  rw [finrank_pi_fintype]
  simp [Nat.mul_comm]

theorem dim_V (p : ℕ) [Fact p.Prime] (s : ℕ) : finrank (ZMod p) (V p s) = s := by
  unfold V
  rw [finrank_pi, Fintype.card_fin]

theorem card_V (p : ℕ) [Fact p.Prime] (s : ℕ) : Nat.card (V p s) = p ^ s := by
  rw [cardVec p, dim_V]

variable [Finite X] [Finite Y]

scoped instance finiteQuot (H : Submodule (ZMod p) X) : Finite (X ⧸ H) :=
  Finite.of_surjective H.mkQ H.mkQ_surjective

theorem exists_onto (hdim : finrank (ZMod p) Z ≤ finrank (ZMod p) X) [Finite Z] :
    ∃ L : X →ₗ[ZMod p] Z, Surjective L := by
  obtain ⟨F, hF⟩ := finrank_le_iff_exists_linearMap.mp hdim
  obtain ⟨G, hG⟩ := F.exists_leftInverse_of_injective (ker_eq_bot.mpr hF)
  exact ⟨G, fun z => ⟨F z, DFunLike.congr_fun hG z⟩⟩

omit [Finite X] in
theorem exists_witness {s : ℕ} (F : X →ₗ[ZMod p] Fin s → Y)
    (h : finrank (ZMod p) F.range < (finrank (ZMod p) Y - 1) * s) :
    ∃ L : (Fin s → Y) →ₗ[ZMod p] V p (s + 1), Surjective L ∧ L.comp F = 0 := by
  have hd : finrank (ZMod p) (V p (s + 1)) ≤
      finrank (ZMod p) ((Fin s → Y) ⧸ F.range) := by
    have he := F.range.finrank_quotient_add_finrank
    rw [dim_tuple] at he
    rw [dim_V]
    rw [Nat.sub_mul, one_mul] at h
    omega
  obtain ⟨G, hG⟩ := exists_onto hd
  refine ⟨G.comp F.range.mkQ, hG.comp F.range.mkQ_surjective, ?_⟩
  apply LinearMap.ext
  intro x
  have hz : F.range.mkQ (F x) = 0 :=
    LinearMap.mem_ker.mp (by rw [Submodule.ker_mkQ]; exact mem_range_self F x)
  simp only [LinearMap.comp_apply, hz, map_zero, LinearMap.zero_apply]

end

end P0149
