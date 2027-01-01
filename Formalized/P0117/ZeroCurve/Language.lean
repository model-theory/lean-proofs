module

public import Formalized.Common.Forking
public import Mathlib.ModelTheory.LanguageMap

/-!
# P0117: forking in two languages with the same symbols

There are several ways to write down the language of differential rings. This file shows that it
does not matter which one is used. Let `φ` be a translation of the symbols of the language `L` into
those of the language `L'`, and let `ψ` be a translation in the other direction, such that `ψ` takes
back every symbol of `L` that `φ` translates. Let `M` be a structure for both languages in which the
symbols have the same meaning as their translations.

* `P0117.typeForks_of_lhom`: if the type of a tuple over `B` forks over `C` in the sense of `L`,
  then it forks over `C` in the sense of `L'`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

universe w

namespace P0117

variable {L L' : Language.{0, 0}} (φ : L →ᴸ L') (ψ : L' →ᴸ L) {M : Type w} [L.Structure M]
  [L'.Structure M] {α β : Type*}

/-- Tuples with the same type in the sense of `L` have the same type in the sense of `L'`. -/
theorem sameTypeOver_of_lhom [ψ.IsExpansionOn M] {C : Set M} {a b : α → M}
    (h : L.SameTypeOver C a b) : L'.SameTypeOver C a b := fun χ => by
  rw [← ψ.realize_onFormula χ, ← ψ.realize_onFormula χ]
  exact h _

/-- An elementary embedding for the language `L` is an elementary embedding for `L'`. -/
theorem exists_elementaryEmbedding_of_lhom [ψ.IsExpansionOn M] {N : Type w} [L.Structure N]
    [L'.Structure N] [ψ.IsExpansionOn N] (e : M ↪ₑ[L] N) : ∃ e' : M ↪ₑ[L'] N, ⇑e' = e :=
  ⟨⟨e, fun n χ x => by
    rw [← ψ.realize_onFormula χ, ← ψ.realize_onFormula χ]
    exact e.map_formula _ x⟩, rfl⟩

variable (hfun : ∀ {n : ℕ} (f : L.Functions n), ψ.onFunction (φ.onFunction f) = f)
  (hrel : ∀ {n : ℕ} (r : L.Relations n), ψ.onRelation (φ.onRelation r) = r)
include hfun hrel

theorem isExpansionOn_of_lhom (N : Type w) [L.Structure N] :
    letI := ψ.reduct N
    φ.IsExpansionOn N := by
  let _ := ψ.reduct N
  exact
    { map_onFunction := fun f x => by
        change Structure.funMap (ψ.onFunction (φ.onFunction f)) x = _
        rw [hfun]
      map_onRelation := fun r x => by
        change Structure.RelMap (ψ.onRelation (φ.onRelation r)) x = _
        rw [hrel] }

/-- If the formula `χ(x; b)` of `L` divides over `C`, then so does its translation. -/
theorem divides_onFormula [ψ.IsExpansionOn M] {χ : L.Formula (α ⊕ β)} {b : β → M} {C : Set M}
    (h : χ.Divides b C) : (φ.onFormula χ).Divides b C := by
  obtain ⟨N, _, e, k, c, hc, hk⟩ := h
  let _ : L'.Structure N := ψ.reduct N
  have _ : φ.IsExpansionOn N := isExpansionOn_of_lhom φ ψ hfun hrel N
  obtain ⟨e', he'⟩ := exists_elementaryEmbedding_of_lhom ψ e
  refine ⟨N, inferInstance, e', k, c, fun i => ?_, fun s hs => ?_⟩
  · rw [he']
    exact sameTypeOver_of_lhom ψ (hc i)
  · rintro ⟨a, ha⟩
    exact hk s hs ⟨a, fun i hi => (φ.realize_onFormula χ).1 (ha i hi)⟩

/-- If the formula `χ(x; b)` of `L` forks over `C`, then so does its translation. -/
theorem forks_onFormula [ψ.IsExpansionOn M] {χ : L.Formula (α ⊕ β)} {b : β → M} {C : Set M}
    (h : χ.Forks b C) : (φ.onFormula χ).Forks b C := by
  obtain ⟨N, _, e, r, n, θ, d, hθ, hcover⟩ := h
  let _ : L'.Structure N := ψ.reduct N
  have _ : φ.IsExpansionOn N := isExpansionOn_of_lhom φ ψ hfun hrel N
  obtain ⟨e', he'⟩ := exists_elementaryEmbedding_of_lhom ψ e
  refine ⟨N, inferInstance, e', r, n, fun l => φ.onFormula (θ l), d, fun l => ?_, fun a ha => ?_⟩
  · rw [he']
    exact divides_onFormula φ ψ hfun hrel (hθ l)
  · rw [he'] at ha
    obtain ⟨l, hl⟩ := hcover a ((φ.realize_onFormula χ).1 ha)
    exact ⟨l, (φ.realize_onFormula (θ l)).2 hl⟩

/-- **Forking does not depend on the names of the symbols.** If the type of the tuple `a` over `B`
forks over `C` in the sense of the language `L`, then it forks over `C` in the sense of `L'`. -/
theorem typeForks_of_lhom [φ.IsExpansionOn M] [ψ.IsExpansionOn M] {a : α → M} {B C : Set M}
    (h : L.TypeForks a B C) : L'.TypeForks a B C := by
  obtain ⟨n, χ, b, hb, hχ, hf⟩ := h
  exact ⟨n, φ.onFormula χ, b, hb, (φ.realize_onFormula χ).2 hχ,
    forks_onFormula φ ψ hfun hrel hf⟩

end P0117
