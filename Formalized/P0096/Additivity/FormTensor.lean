module

public import Formalized.P0096.Additivity.ArcTensor

/-! # Pulling positive cotangent tensors to a common function field -/

@[expose] public section

namespace P0096.ArcCover

variable {Ω : Type} [Field Ω] [CharZero Ω] {F E E' : Subfield Ω}

/-- An exterior power on E gives a nonzero tensor on the ambient field.
If the local coefficient is b, evaluation on derivations integral on the
local coordinates yields b times an integral element. -/
theorem form_tensor {d m : ℕ} {t : Fin d → Ω} {δ : Fin d → Ω → Ω}
    (hC : Coord F E t δ) {g : Ω} (hg0 : g ≠ 0) :
    ∃ (r : ℕ) (T : MultilinearMap (RingHom.id Ω) (fun _ : Fin r => Derivation F Ω Ω) Ω),
      T ≠ 0 ∧ ∀ (v : Places F) (b : Ω) (u : Fin d → Ω),
        (∀ i, u i ∈ E) → g = b * jac δ u ^ m →
        ∀ f : Fin r → Derivation F Ω Ω, (∀ i j, f i (u j) ∈ v.val) →
        ∃ z ∈ v.val, T f = b * z := by
  classical
  obtain ⟨A,hA,hjac⟩ := exists_jacTensor hC.algebraicIndependent
  obtain ⟨r,U,hU,hu⟩ := nonzero_pow hA m
  refine ⟨r,g • U,smul_ne_zero hg0 hU,?_⟩
  intro v b u huv he f hf
  obtain ⟨j,hj⟩ := hu f
  let B (l : Fin m) := jac (fun i => ⇑(f (j l i))) u
  have hB : ∀ l, B l ∈ v.val := by
    intro l
    exact jac_mem (V := v.val.toSubring) fun i a => hf _ _
  have hp : ∏ l, B l ∈ v.val := prod_mem fun l _ => hB l
  have hq (l : Fin m) : jac δ u * A (f ∘ j l) = B l := by
    rw [hjac,mul_comm]
    exact (hC.jac_chain (D := fun i => ⇑(f (j l i)))
      (fun i => isDer_of_derivation _) huv).symm
  have hval : (g • U) f = b * ∏ l, B l := by
    rw [smul_apply,smul_eq_mul,he,hj,mul_assoc]
    congr 1
    rw [show jac δ u ^ m = ∏ _ : Fin m, jac δ u by simp,← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun l _ => hq l
  exact ⟨_,hp,hval⟩

/-- A tensor on the base that simultaneously clears the given functions. -/
theorem tensor_with_multipliers (hG : IsGeneralType F E) (S : Finset Ω)
    (hS : ∀ s ∈ S, s ∈ E) :
    ∃ (r : ℕ) (T : MultilinearMap (RingHom.id Ω) (fun _ : Fin r => Derivation F Ω Ω) Ω),
      T ≠ 0 ∧ Bounded F S T := by
  classical
  obtain ⟨d,t,δ,hC,-⟩ := hG.2
  obtain ⟨m,g,-,hg0,-,hg⟩ := exists_frame_finset hG hC S hS
  obtain ⟨r,T,hT,hb⟩ := form_tensor (m := m) hC hg0
  refine ⟨r,T,hT,fun v => ?_⟩
  obtain ⟨b,hb₀,u,hu,he,hbs⟩ := hg v
  refine ⟨Finset.univ.image u, ?_,?_⟩
  · intro x hx
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hx
    exact (hu i).1
  intro f hf
  obtain ⟨z,hz,e⟩ := hb v b u (fun i => (hu i).2) he f
    (fun i j => hf i _ (Finset.mem_image_of_mem u (Finset.mem_univ j)))
  rw [e]
  exact ⟨mul_mem hb₀ hz,fun a ha => by
    rw [← mul_assoc,mul_comm a]
    exact mul_mem (hbs a ha) hz⟩

end P0096.ArcCover
