module

public import Formalized.P0160.DefinitionField
public import Formalized.P0160.LocalEstimate

/-!
# Restricting a tensor identity to smaller fields

Let `K ≤ D` and let `E ≤ U` and `F ≤ V` be fields over `K`. To compare the height inequalities
over `K` and `D`, we lift the tensor `Θ` by solving one of the identities for it. Injectivity of
the comparison map then gives all the identities over `K`. This argument requires no perfectness
assumption on `K`.
-/

@[expose] public section

open P0102 P0102.GVFHeight Function
open scoped TensorProduct

universe u w w' w''

namespace P0160

variable {D : Type w} {U : Type w'} {V : Type w''} [Field D] [Field U] [Field V]
  [Algebra D U] [Algebra D V] {K : Subfield D} {E : IntermediateField K U}
  {F : IntermediateField K V}

/-- The comparison map for the two tensor products. -/
noncomputable def tensorInclusion (E : IntermediateField K U) (F : IntermediateField K V) :
    E ⊗[K] F →ₐ[K] U ⊗[D] V :=
  (Algebra.TensorProduct.mapOfCompatibleSMul D K K U V).comp
    (Algebra.TensorProduct.map E.val F.val)

theorem tensorInclusion_tmul (x : E) (y : F) :
    tensorInclusion E F (x ⊗ₜ[K] y) = (x : U) ⊗ₜ[D] (y : V) := by
  rw [tensorInclusion, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.mapOfCompatibleSMul_tmul]
  rfl

theorem tensorInclusion_injective
    (hF : ∀ (n : ℕ) (g : Fin n → F), LinearIndependent K g →
      LinearIndependent D (fun i => (g i : V))) :
    Injective (tensorInclusion E F) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  obtain ⟨n, f, g, -, hg, rfl⟩ := exists_linearIndependent_tmul z
  rw [map_sum] at hz
  simp only [tensorInclusion_tmul] at hz
  have h : ∑ i, (f i : U) ⊗ₜ[D] (g i : V) =
      ∑ _ : Fin 0, (0 : U) ⊗ₜ[D] (0 : V) := by simpa using hz
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi := mem_span_of_sum_tmul_eq (hF _ _ hg) h i
  have hi' : f i = 0 := Subtype.ext (by simpa using hi)
  rw [hi', TensorProduct.zero_tmul]

section Lift

variable {σ τ κ : Type*} {J : Type u} {s : σ → E} {t : τ → F} {x : J → E} {y : κ → F}
  {Θ : U ⊗[D] V} {M : ℕ}

/-- One equation with nonzero factors suffices to find the tensor over the smaller fields. -/
theorem exists_tensor_lift (hi : Injective (tensorInclusion E F))
    (hs : s ≠ 0) (ht : t ≠ 0) (hΘ : Θ ≠ 0)
    (h : ∀ a b, ∃ (N : ℕ) (q : Fin N → J × κ), N ≤ M ∧
      ((s a : U) ⊗ₜ[D] (t b : V)) * Θ =
        ∑ k, (x (q k).1 : U) ⊗ₜ[D] (y (q k).2 : V)) :
    ∃ θ : E ⊗[K] F, θ ≠ 0 ∧ ∀ a b, ∃ (N : ℕ) (q : Fin N → J × κ), N ≤ M ∧
      (s a ⊗ₜ[K] t b) * θ = ∑ k, x (q k).1 ⊗ₜ[K] y (q k).2 := by
  obtain ⟨a, ha⟩ := ne_iff.1 hs
  obtain ⟨b, hb⟩ := ne_iff.1 ht
  obtain ⟨N, q, -, hq⟩ := h a b
  let θ := ((s a)⁻¹ ⊗ₜ[K] (t b)⁻¹) * ∑ k, x (q k).1 ⊗ₜ[K] y (q k).2
  have hθ : tensorInclusion E F θ = Θ := by
    unfold θ
    rw [map_mul, map_sum]
    simp only [tensorInclusion_tmul]
    rw [← hq, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
      ← IntermediateField.coe_mul, ← IntermediateField.coe_mul,
      inv_mul_cancel₀ ha, inv_mul_cancel₀ hb, IntermediateField.coe_one,
      IntermediateField.coe_one, ← Algebra.TensorProduct.one_def, one_mul]
  refine ⟨θ, fun h0 => hΘ (hθ.symm.trans (h0 ▸ map_zero _)), fun i j => ?_⟩
  obtain ⟨n, p, hn, hp⟩ := h i j
  refine ⟨n, p, hn, hi ?_⟩
  rw [map_mul, hθ, map_sum]
  simpa only [tensorInclusion_tmul] using hp

end Lift

variable {e : ℝ} {H : GVFHeight e U} {H' : GVFHeight e V} {C C' : ℝ}

/-- The height inequality on tuples in `E` and `F`, with identities in the original tensor
product over `D`. -/
theorem height_add_height_le_of_subtensor
    (hD : ∀ {n : ℕ} (x : Fin n → D), H.toFun (algebraMap D U ∘ x) = H'.toFun (algebraMap D V ∘ x))
    (hC : 0 ≤ C) (hC' : 0 ≤ C')
    (hU : HasEstimate (algebraMap K E) (H.comap E.val.toRingHom) C)
    (hV : HasEstimate (algebraMap K F) (H'.comap F.val.toRingHom) C')
    (hi : Injective (tensorInclusion E F)) {Θ : U ⊗[D] V} (hΘ : Θ ≠ 0)
    {σ τ κ : Type*} {J : Type u} [Finite σ] [Finite τ] [Fintype J] [Finite κ] {s : σ → U}
    {t : τ → V} {x : J → U} {y : κ → V} (hsE : ∀ a, s a ∈ E) (htF : ∀ b, t b ∈ F)
    (hxE : ∀ j, x j ∈ E) (hyF : ∀ j, y j ∈ F) (hs : s ≠ 0) (ht : t ≠ 0) {M : ℕ}
    (h : ∀ a b, ∃ (N : ℕ) (q : Fin N → J × κ), N ≤ M ∧
      (s a ⊗ₜ[D] t b) * Θ = ∑ k, x (q k).1 ⊗ₜ[D] y (q k).2) :
    H.height s + H'.height t ≤ H.height x + H'.height y + H'.rho * Real.log M +
      (C + C' + H.rho + 3 * H'.rho) * Real.log (Fintype.card J + 1) := by
  let s' : σ → E := fun a => ⟨s a, hsE a⟩
  let t' : τ → F := fun b => ⟨t b, htF b⟩
  let x' : J → E := fun i => ⟨x i, hxE i⟩
  let y' : κ → F := fun i => ⟨y i, hyF i⟩
  have hs' : s' ≠ 0 := fun h0 => hs (funext fun i => congrArg Subtype.val (congrFun h0 i))
  have ht' : t' ≠ 0 := fun h0 => ht (funext fun i => congrArg Subtype.val (congrFun h0 i))
  obtain ⟨θ, hθ, htens⟩ := exists_tensor_lift (x := x') (y := y') hi hs' ht' hΘ h
  have h1 := height_add_height_le_of_tensor (H := H.comap E.val.toRingHom)
    (H' := H'.comap F.val.toRingHom) (fun z => hD (K.subtype ∘ z)) hC hC' hU hV hθ
    hs' ht' htens
  have hρ : (H.comap E.val.toRingHom).rho = H.rho :=
    (rho_eq_of_ringHom _ (f := E.val.toRingHom) fun _ => rfl).symm
  have hρ' : (H'.comap F.val.toRingHom).rho = H'.rho :=
    (rho_eq_of_ringHom _ (f := F.val.toRingHom) fun _ => rfl).symm
  rw [hρ, hρ'] at h1
  exact h1

/-- For fixed finite sets in the two extensions, choose just one coefficient field and
constants. These choices apply to arbitrary powers of the sets. -/
theorem exists_estimate_fields (hU : HasLocalEstimate (algebraMap D U) H)
    (hV : HasLocalEstimate (algebraMap D V) H') (X : Finset U) (Y : Finset V) :
    ∃ (K : Subfield D) (E : IntermediateField K U) (F : IntermediateField K V) (C C' : ℝ),
      (∀ x ∈ X, x ∈ E) ∧ (∀ y ∈ Y, y ∈ F) ∧
      HasEstimate (algebraMap K E) (H.comap E.val.toRingHom) C ∧
      HasEstimate (algebraMap K F) (H'.comap F.val.toRingHom) C' ∧
      Injective (tensorInclusion E F) := by
  classical
  obtain ⟨B, hB⟩ := exists_definitionField (D := D) X
  obtain ⟨B', hB'⟩ := exists_definitionField (D := D) Y
  let K := Subfield.closure (↑(B ∪ B') : Set D)
  have hE := hB K fun _ hb => Subfield.subset_closure (Finset.mem_union_left _ hb)
  have hF := hB' K fun _ hb => Subfield.subset_closure (Finset.mem_union_right _ hb)
  obtain ⟨C, hC⟩ := hU (B ∪ B')
  obtain ⟨C', hC'⟩ := hV (B ∪ B')
  exact ⟨K, IntermediateField.adjoin K (X : Set U), IntermediateField.adjoin K (Y : Set V),
    C, C', fun _ hx => IntermediateField.subset_adjoin _ _ hx,
    fun _ hy => IntermediateField.subset_adjoin _ _ hy, hC.restrict hE, hC'.restrict hF,
    tensorInclusion_injective hF⟩

end P0160
