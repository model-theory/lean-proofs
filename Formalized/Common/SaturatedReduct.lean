module

public import Formalized.Common.Monster.Saturated

/-!
# Reducts of saturated structures

* `FirstOrder.Language.IsSaturated.of_isExpansionOn`: a nonempty structure that is `κ`-saturated for
  a language `L'` is also `κ`-saturated for a smaller language `L`, for an infinite cardinal `κ`.
-/

public section

universe u v u' v' w

open Cardinal

namespace FirstOrder.Language

/-- Let `M` be a structure for the language `L'`, and also for the language `L`, whose symbols are
interpreted by means of the map `f : L → L'` of languages. If `M` is `κ`-saturated as a structure
for `L'`, then it is `κ`-saturated as a structure for `L`. -/
theorem IsSaturated.of_isExpansionOn {L : Language.{u, v}} {L' : Language.{u', v'}} (f : L →ᴸ L')
    {κ : Cardinal.{w}} {M : Type w} [Nonempty M] [L.Structure M] [L'.Structure M]
    [f.IsExpansionOn M] (h : L'.IsSaturated κ M) (hκ : ℵ₀ ≤ κ) : L.IsSaturated κ M := by
  classical
  refine ⟨fun {ι} a ha => ?_⟩
  let : (constantsOn ι).Structure M := constantsOn.structure a
  intro p
  -- the sentences of `p` as formulas with the variables `ι` for the parameters
  let c (σ : L[[ι]][[Unit]].Sentence) : L.Formula (ι ⊕ Unit) :=
    BoundedFormula.constantsVarsEquiv (Formula.equivSentence.symm σ)
  have hc (σ : L[[ι]][[Unit]].Sentence) (x : Unit → M) : (c σ).Realize (Sum.elim a x) ↔
      σ ∈ (L[[ι]].completeTheory M).typeOf x :=
    BoundedFormula.realize_constantsVarsEquiv.trans Theory.CompleteType.mem_typeOf.symm
  obtain ⟨x, hx⟩ := h.exists_realize_of_small hκ (lift_lt.2 ha)
    (lift_mk_lt_of_finite (ι := Unit) hκ) a ((fun σ => f.onFormula (c σ)) '' {σ | σ ∈ p})
    fun s hs => by
      obtain ⟨t, ht, rfl⟩ := Finset.subset_set_image_iff.1 hs
      obtain ⟨x, hx⟩ := p.exists_forall_mem_typeOf t ht
      refine ⟨x, fun ψ hψ => ?_⟩
      obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hψ
      exact (f.realize_onFormula _).2 ((hc σ x).2 (hx σ hσ))
  have hx (σ : L[[ι]][[Unit]].Sentence) (hσ : σ ∈ p) :
      σ ∈ (L[[ι]].completeTheory M).typeOf x :=
    (hc σ x).1 ((f.realize_onFormula _).1 (hx _ ⟨σ, hσ, rfl⟩))
  refine ⟨inferInstance, x, SetLike.ext fun σ => ⟨fun hσ => ?_, hx σ⟩⟩
  by_contra hn
  exact (Theory.CompleteType.not_mem_iff _ σ).1 (hx _ ((p.not_mem_iff σ).2 hn)) hσ

end FirstOrder.Language
