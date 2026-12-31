module

public import Formalized.Common.NTP2Models
import Formalized.Common.Monster
import Formalized.Common.SaturatedReduct

/-!
# The tree property of the second kind in other models and other languages

The tree property of the second kind (TP₂) and NTP₂ theories are defined in
`Formalized.Common.Forking`. In `Formalized.Common.NTP2Models` we show that one may change the
model, and here that one may change the language.

* `FirstOrder.Language.Theory.IsNTP2.completeTheory_of_isExpansionOn`: **NTP₂ passes to reducts**.
  If the complete theory of a structure is NTP₂, then so is its complete theory in a smaller
  language.
-/

@[expose] public section

universe u v u' v' w

open Cardinal

namespace FirstOrder.Language

variable {L : Language.{u, v}}

/-- **NTP₂ passes to reducts.** Let `M` be a structure for the language `L'`, and also for the
language `L`, whose symbols are interpreted by means of the map `f : L → L'` of languages. If the
complete theory of `M` in the language `L'` is NTP₂, then so is its complete theory in the language
`L`. -/
theorem Theory.IsNTP2.completeTheory_of_isExpansionOn {L' : Language.{u', v'}} (f : L →ᴸ L')
    {M : Type w} [Nonempty M] [L.Structure M] [L'.Structure M] [f.IsExpansionOn M]
    (h : (L'.completeTheory M).IsNTP2) : (L.completeTheory M).IsNTP2 := by
  rintro m n φ ⟨N, _, _, _, hφ⟩
  -- a saturated elementary extension of `M` in the language `L'`, into which `N` embeds
  let κ : Cardinal.{max u' v' w (max u v)} := Order.succ (max ℵ₀ (lift.{max u' v' w} #N))
  obtain ⟨𝕄, _, ⟨e⟩, h𝕄⟩ := exists_isMonster.{u', v', w, max u v} (L := L') M κ
  have hκ : ℵ₀ ≤ κ := (le_max_left _ _).trans (Order.lt_succ _).le
  let : L.Structure 𝕄 := f.reduct 𝕄
  have : f.IsExpansionOn 𝕄 := LHom.isExpansionOn_reduct f 𝕄
  have : Nonempty 𝕄 := Nonempty.map e inferInstance
  have hM𝕄 : M ≅[L] 𝕄 := elementarilyEquivalent_iff.2 fun θ => by
    rw [← f.realize_onSentence M θ, ← f.realize_onSentence 𝕄 θ]
    exact e.elementarilyEquivalent.realize_sentence _
  have hNM : N ≅[L] M := (completeTheory.isComplete L M).models_elementarily_equivalent N M
  obtain ⟨g⟩ := (h𝕄.isSaturated.of_isExpansionOn f hκ).exists_elementaryEmbedding hκ
    (N := N) (by simp [κ]) (hNM.trans hM𝕄)
  have h𝕄' : 𝕄 ⊨ L'.completeTheory M := e.elementarilyEquivalent.theory_model_iff.1 inferInstance
  refine h m n (f.onFormula φ) (Formula.HasTreePropertyTwoIn.hasTreePropertyTwo (N := 𝕄) ?_)
  simpa only [Formula.HasTreePropertyTwoIn, LHom.realize_onFormula] using
    hφ.of_elementaryEmbedding g

end FirstOrder.Language
