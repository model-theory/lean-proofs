module

public import Formalized.Common.Monster.Imaginary
public import Formalized.Common.NSOP1.ForkingCalculus
import Formalized.Common.Hyperimaginary.Forking
import Formalized.Common.ImaginaryTransfer
import Formalized.Common.NSOP1.Lascar
import Formalized.Common.Simple.TypeDefinable

/-!
# Imaginary elements and strong automorphisms

Let `𝕄` be a monster model and let `D` be a small set. An imaginary element is algebraic over `D` if
and only if it is fixed by all automorphisms that fix a small model that contains `D`.

* `FirstOrder.Language.Imaginary.map_eq_of_mem_aclEq`: one direction.
* `FirstOrder.Language.mem_aclEq_of_forall_fixes`: the other direction.
-/

@[expose] public section

universe u v w

open Set Cardinal

namespace FirstOrder.Language

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {D M : Set 𝕄} {e : Imaginary L 𝕄}

/-- An automorphism that fixes a model `M ⊇ D` fixes all imaginary elements that are algebraic over
`D`. -/
theorem Imaginary.map_eq_of_mem_aclEq [h : IsModelSet L M] (hDM : D ⊆ M) (he : e ∈ L.aclEq D)
    {σ : 𝕄 ≃[L] 𝕄} (hσ : σ.Fixes M) : e.map σ = e := by
  obtain ⟨S, rfl⟩ := h.exists_eq
  have hD : S.subtype '' (S.subtype ⁻¹' D) = D := by
    rw [image_preimage_eq_iff]
    exact fun x hx => ⟨⟨x, hDM hx⟩, rfl⟩
  rw [← hD] at he
  obtain ⟨x, hx⟩ := Imaginary.exists_of_eq_of_mem_aclEq S.subtype he
  rw [← hx, Imaginary.map_of]
  congr 1
  exact funext fun i => hσ _ (x i).2

variable {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ]

include κ

/-- An imaginary element that is fixed by all automorphisms that fix a small model that contains `D`
is algebraic over `D`. -/
theorem mem_aclEq_of_forall_fixes [HasExistenceIn L 𝕄] [SmallerThan κ D]
    (h : ∀ M : Set 𝕄, SmallerThan κ M → IsModelSet L M → D ⊆ M → ∀ σ : 𝕄 ≃[L] 𝕄, σ.Fixes M →
      e.map σ = e) : e ∈ L.aclEq D := by
  by_contra hno
  have hinf : {e' | ∃ σ : 𝕄 ≃[L] 𝕄, σ.Fixes D ∧ e.map σ = e'}.Infinite := fun h =>
    hno (mem_aclEq_iff.2 h)
  let f := hinf.natEmbedding
  choose σ hσ hσf using fun n => (f n).2
  have hne {i j : ℕ} (hij : i ≠ j) : e.map (σ i) ≠ e.map (σ j) := by
    rw [hσf, hσf]
    exact fun h => hij (f.injective (Subtype.ext h))
  have hmap (τ : 𝕄 ≃[L] 𝕄) : e.map τ = Imaginary.of e.sort (τ ∘ e.rep) := by
    conv_lhs => rw [← e.of_rep]
    rfl
  -- an indiscernible sequence of conjugates of a representative that are not equivalent
  obtain ⟨I, hI⟩ := exists_isExtraction L (fun n => σ n ∘ e.rep) D
  have hX : D.TypeDefinable L ({w : ℕ × Fin e.sort.arity → 𝕄 |
      L.SameTypeOver D e.rep fun k => w (0, k)} ∩
        {w | e.sort.rel (fun k => w (0, k)) fun k => w (1, k)}ᶜ) := by
    refine ((typeDefinable_setOf_sameTypeOver _).preimage_comp _).inter
      (Definable.typeDefinable (Definable.compl ?_))
    exact (e.sort.definable.preimage_comp (Sum.elim (fun k => (0, k)) fun k => (1, k))).mono
      (empty_subset D)
  obtain ⟨h₁, h₂⟩ := hI.mem_of_typeDefinable hX fun g hg => by
    refine ⟨(σ (g 0)).sameTypeOver (hσ _) _, fun h' => hne (hg zero_lt_one).ne ?_⟩
    rw [hmap, hmap]
    exact Imaginary.of_eq_of.2 h'
  refine h₂ ?_
  obtain ⟨τ, hτ, hτI⟩ := conjOver_iff_sameTypeOver.2 h₁
  obtain ⟨P, _, _, hDP, hP, -⟩ := hI.isIndiscernibleSeq.exists_isModelSet (g := id) strictMono_id
    Subset.rfl (forkIndep_of_subset Subset.rfl _)
  obtain ⟨ρ, hρ, hρI⟩ := hP.conjOver 0 1
  -- the conjugate of `ρ` under `τ⁻¹` fixes a model that contains `D`, so it fixes `e`
  have hfix : ((τ.symm.comp ρ).comp τ).Fixes (τ.symm '' P) := by
    rintro _ ⟨x, hx, rfl⟩
    change τ.symm (ρ (τ (τ.symm x))) = τ.symm x
    rw [τ.apply_symm_apply, hρ x hx]
  have h₃ := h (τ.symm '' P) inferInstance inferInstance
    (hτ.symm.image_eq ▸ image_mono hDP) _ hfix
  rw [hmap] at h₃
  conv_rhs at h₃ => rw [← e.of_rep]
  have h₄ := (e.sort.rel_comp_iff τ).2 (Imaginary.of_eq_of.1 h₃)
  have h₅ : τ ∘ ((τ.symm.comp ρ).comp τ) ∘ e.rep = I 1 := by
    rw [← hρI]
    funext k
    exact (τ.apply_symm_apply _).trans (congrArg ρ (congr_fun hτI k))
  rw [h₅, hτI] at h₄
  exact e.sort.rel.symm' h₄

end FirstOrder.Language
