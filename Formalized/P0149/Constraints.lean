module

public import Formalized.P0149.Evaluation

/-!
# Counting relations on a polar form

For a fixed independent s-tuple and a given surjection to t coordinates, the constraints
on the bilinear map have rank at least (n-s)t. The image contains all maps vanishing on
the s-tuple. To see this, take linear sections first of the surjection, then of evaluation.
The transposed part of the resulting bilinear map contributes zero.
-/

@[expose] public section

open Module Function LinearMap

namespace P0149

noncomputable section

variable {p : ℕ} [Fact p.Prime] {X Y Z : Type*} {s : ℕ} [AddCommGroup X] [Module (ZMod p) X]
  [AddCommGroup Y] [Module (ZMod p) Y] [AddCommGroup Z] [Module (ZMod p) Z]

/-- Relations to be tested on a symmetric bilinear map. -/
def constraints (v : Fin s → X) (L : (Fin s → Y) →ₗ[ZMod p] Z) :
    (X →ₗ[ZMod p] X →ₗ[ZMod p] Y) →ₗ[ZMod p] (X →ₗ[ZMod p] Z) where
  toFun B := L.comp (row (polar B) v)
  map_add' B C := by
    apply LinearMap.ext
    intro x
    change L (row (polar (B + C)) v x) = L (row (polar B) v x) + L (row (polar C) v x)
    rw [← map_add]
    congr 1
    ext i
    simp only [row_apply, polar, LinearMap.add_apply, flip_apply, Pi.add_apply]
    abel
  map_smul' c B := by
    apply LinearMap.ext
    intro x
    change L (row (polar (c • B)) v x) = c • L (row (polar B) v x)
    rw [← map_smul]
    congr 1
    ext i
    simp only [row_apply, polar, LinearMap.add_apply, flip_apply, LinearMap.smul_apply,
      Pi.smul_apply, smul_add]

theorem mem_constraints {v : Fin s → X} (hv : LinearIndependent (ZMod p) v)
    {L : (Fin s → Y) →ₗ[ZMod p] Z} (hL : Surjective L) {G : X →ₗ[ZMod p] Z}
    (hG : ∀ i, G (v i) = 0) : G ∈ (constraints v L).range := by
  obtain ⟨S, hS⟩ := choose_lift hL
  obtain ⟨T, hT⟩ := choose_lift (observe_surj (Y := Y) hv)
  let B := T.comp (S.comp G)
  refine ⟨B, LinearMap.ext fun x => ?_⟩
  have hx : row (polar B) v x = S (G x) := by
    ext i
    have hi : B (v i) = 0 := by simp [B, hG]
    simp only [row_apply, polar, LinearMap.add_apply, flip_apply,
      hi, LinearMap.zero_apply, add_zero]
    exact congrFun (hT (S (G x))) i
  change L (row (polar B) v x) = G x
  rw [hx, hS]

/-- Lift a map out of a quotient to the whole space. -/
def fromQuotient (H : Submodule (ZMod p) X) :
    ((X ⧸ H) →ₗ[ZMod p] Z) →ₗ[ZMod p] (X →ₗ[ZMod p] Z) where
  toFun G := G.comp H.mkQ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem fromQuotient_inj (H : Submodule (ZMod p) X) : Injective (fromQuotient (Z := Z) H) := by
  intro f g h
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := H.mkQ_surjective y
  exact DFunLike.congr_fun h x

variable [Finite X] [Finite Z]

theorem rank_constraints {v : Fin s → X} (hv : LinearIndependent (ZMod p) v)
    {L : (Fin s → Y) →ₗ[ZMod p] Z} (hL : Surjective L) :
    (finrank (ZMod p) X - s) * finrank (ZMod p) Z ≤
      finrank (ZMod p) (constraints v L).range := by
  let H := Submodule.span (ZMod p) (Set.range v)
  have hle : (fromQuotient (Z := Z) H).range ≤ (constraints v L).range := by
    rintro _ ⟨G, rfl⟩
    apply mem_constraints hv hL
    intro i
    have h : H.mkQ (v i) = 0 := by
      rw [← mem_ker, Submodule.ker_mkQ]
      exact Submodule.subset_span ⟨i, rfl⟩
    change G (H.mkQ (v i)) = 0
    rw [h, map_zero]
  have hc := Submodule.finrank_mono hle
  rw [finrank_range_of_inj (fromQuotient_inj H), finrank_linearMap] at hc
  have hq := H.finrank_quotient_add_finrank
  have hh : finrank (ZMod p) H = s := by
    unfold H
    rw [finrank_span_eq_card hv, Fintype.card_fin]
  rw [show finrank (ZMod p) X - s = finrank (ZMod p) (X ⧸ H) by omega]
  exact hc

theorem freq_constraints [Finite Y] {v : Fin s → X} (hv : LinearIndependent (ZMod p) v)
    {L : (Fin s → Y) →ₗ[ZMod p] Z} (hL : Surjective L) :
    freq (fun B => L.comp (row (polar B) v) = 0) ≤
      ((p : ℝ) ^ ((finrank (ZMod p) X - s) * finrank (ZMod p) Z))⁻¹ :=
  freq_linear_le (constraints v L) 0 (rank_constraints hv hL)

end

end P0149
