module

public import Formalized.P0096.Additivity.ArcCriterion
public import Formalized.P0096.Additivity.FormTensor
public import Formalized.P0096.Additivity.RelativeFrame
public import Formalized.P0096.Additivity.TowerInduction
public import Formalized.P0096.Additivity.AdditivityLift

/-!
# Additivity over a base of general type

Remove a transcendental parameter x from the base. A relative form and its
multiples by field generators have a common bound at infinity. Pull a
tensor on the original base up to the ambient field, choosing it so that
multiplication by the required power of x preserves integrality. Their
tensor product is integral and carries all the generators. The function-field
arc criterion converts it into pluricanonical forms of full dimension.
-/

@[expose] public section

namespace P0096.ArcCover

variable {Ω : Type} [Field Ω] [CharZero Ω] {F E : Subfield Ω} {x : Ω}

/-- The transcendental step in the induction on generators of the base. -/
theorem generalType_step (hE : IsGeneralType F E) (hxE : x ∈ E) (hx : Transcendental F x)
    (hG : IsGeneralType (F ⊔ Subfield.closure {x}) ⊤) : IsGeneralType F ⊤ := by
  classical
  obtain ⟨n,S,d,t,δ,m,g,h1,hgen,hC,-,hg0,hg⟩ := exists_relative_frame hG hx
  obtain ⟨r,T,hT,ht⟩ := form_tensor (m := m) hC hg0
  obtain ⟨e,B,hB,hb⟩ := tensor_with_multipliers hE {x^n} (by simpa using E.pow_mem hxE n)
  obtain ⟨U,hU,hprod⟩ := nonzero_product hB hT
  refine generalType_of_tensor h1 hgen hU ?_
  intro v
  obtain ⟨b,u,hu,he,hfin,hinf⟩ := hg v
  obtain ⟨s,hs,hBs⟩ := hb v
  refine ⟨s ∪ Finset.univ.image u,?_,?_⟩
  · intro y hy
    rcases Finset.mem_union.mp hy with hy|hy
    · exact hs y hy
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hy
    exact hu i
  intro f hf
  let f₁ := f ∘ Fin.castAdd r
  let f₂ := f ∘ Fin.natAdd e
  obtain ⟨hf₁,hf₁'⟩ := hBs f₁ (fun i z hz => hf _ z (Finset.mem_union_left _ hz))
  have hp : x ^ n * B f₁ ∈ v.val := hf₁' _ (Finset.mem_singleton_self _)
  obtain ⟨a,ha,hf₂⟩ := ht v b u (fun _ => trivial) he f₂ (fun i j =>
    hf _ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem u (Finset.mem_univ j))))
  have hr (z) (hz : z ∈ S) : z * U f ∈ v.val := by
    rw [hprod]
    change z * (B f₁ * T f₂) ∈ v.val
    rw [hf₂]
    rcases v.val.mem_or_inv_mem x with h|h
    · rw [show z * (B f₁ * (b * a)) = B f₁ * (b * z) * a by ring]
      exact mul_mem (mul_mem hf₁ (hfin h z hz)) ha
    · have hx0 : x ≠ 0 := by rintro rfl; exact hx isAlgebraic_zero
      have eq : z * (B f₁ * (b * a)) =
          (x ^ n * B f₁) * (x⁻¹ ^ n * (b * z)) * a := by
        rw [mul_mul_mul_comm (x ^ n),← mul_pow,mul_inv_cancel₀ hx0,one_pow]
        ring
      rw [eq]
      exact mul_mem (mul_mem hp (hinf h z hz)) ha
  exact ⟨by simpa using hr 1 h1,hr⟩

/-- A tower of two general type extensions has general type, including
arbitrary characteristic-zero fields of constants. -/
theorem generalType_tower {L : Subfield Ω} (hE : IsGeneralType F E)
    (hL : IsGeneralType E L) : IsGeneralType F L :=
  additivity_of_step generalType_step hE hL

/-- The additivity input in the field-theoretic statement of P0096. -/
theorem additivity : P0096.Additivity :=
  additivity_of_subfield generalType_tower

end P0096.ArcCover
