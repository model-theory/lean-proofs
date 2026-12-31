module

public import Formalized.Common.DividesWith
import Formalized.Common.NTP2
import Formalized.Common.Resilience
import Mathlib.ModelTheory.Skolem
import TauCeti.ModelTheory.Sublanguage
import TauCeti.ModelTheory.Substructures

/-!
# NTP₂ theories are resilient, for arbitrary languages

Let `(eᵢ)`, for `i ∈ ℤ`, be an indiscernible sequence of tuples in a model of an NTP₂ theory, and
let `(fⱼ)`, for `j ∈ ℕ`, be a sequence with `f₀ = e₀` that is indiscernible over all `eᵢ` with
`i ≠ 0`. If the formulas `φ(x; eᵢ)` are consistent, then the formulas `φ(x; fⱼ)` are consistent.
This is a theorem of A. Chernikov; see `Formalized.Common.Resilience`, where it is stated for
languages and models in the lowest universe. Here we prove it for all languages and all models. A
formula contains only finitely many symbols, and only countably many elements of the model are
considered. So we can pass to a language and to a model in the lowest universe.

* `FirstOrder.Language.Formula.exists_onFormula_eq`: every formula comes from a language in the
  lowest universe.
* `FirstOrder.Language.exists_elementaryEmbedding_comp_eq`: if the language belongs to the lowest
  universe, then every family of elements whose set of indices belongs to the lowest universe lies
  in the image of an elementary embedding of a structure in the lowest universe.
* `FirstOrder.Language.IsIndiscernibleSeq.of_elementaryEmbedding`: indiscernible sequences remain
  indiscernible if we pass to an elementary submodel and to a smaller language.
* `FirstOrder.Language.Theory.IsNTP2.exists_forall_realize_of_entries`: the theorem for all
  languages and all models.
* `FirstOrder.Language.Theory.IsNTP2.exists_forall_realize_of_set`: the same for a set of formulas
  in small tuples of variables, in a monster model.
-/

@[expose] public section

universe u v w u₁ u₂ u' v' w'

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {T : L.Theory}

/-! ### Passage to the lowest universe -/

/-- Every formula is the image of a formula in a language of the lowest universe, because it
contains only finitely many symbols. -/
theorem Formula.exists_onFormula_eq {α : Type u₁} (φ : L.Formula α) :
    ∃ (L₀ : Language.{0, 0}) (g : L₀ →ᴸ L) (φ₀ : L₀.Formula α), g.onFormula φ₀ = φ := by
  obtain ⟨F, hF, R, hR, h⟩ := BoundedFormula.exists_finite_forall_mem_range_onBoundedFormula φ
  have := hF.to_subtype
  have := hR.to_subtype
  obtain ⟨ψ, hψ⟩ := h F R Subset.rfl Subset.rfl
  have h₁ (n : ℕ) : Countable ((symbSublang F R).Functions n) :=
    (sigma_mk_injective (β := (symbSublang F R).Functions)).countable
  have h₂ (n : ℕ) : Countable ((symbSublang F R).Relations n) :=
    (sigma_mk_injective (β := (symbSublang F R).Relations)).countable
  let L₀ : Language.{0, 0} := ⟨fun n => Shrink.{0} ((symbSublang F R).Functions n),
    fun n => Shrink.{0} ((symbSublang F R).Relations n)⟩
  let i : symbSublang F R →ᴸ L₀ := ⟨fun _ => equivShrink _, fun _ => equivShrink _⟩
  let j : L₀ →ᴸ symbSublang F R := ⟨fun _ => (equivShrink _).symm, fun _ => (equivShrink _).symm⟩
  have hij : ((symbSublangIncl F R).comp j).comp i = symbSublangIncl F R := by
    refine LHom.funext ?_ ?_ <;> funext n x <;> simp [i, j]
  refine ⟨L₀, (symbSublangIncl F R).comp j, i.onBoundedFormula ψ, ?_⟩
  exact (congr_fun (LHom.comp_onBoundedFormula ((symbSublangIncl F R).comp j) i) ψ).symm.trans
    ((congrArg (fun g : symbSublang F R →ᴸ L => g.onBoundedFormula ψ) hij).trans hψ)

/-- Let `x` be a family of elements of a structure `M`. If the language and the set of indices
belong to the lowest universe, then the family lies in an elementary submodel that is isomorphic to
a structure in the lowest universe. -/
theorem exists_elementaryEmbedding_comp_eq {L₀ : Language.{0, 0}} {M : Type w} [L₀.Structure M]
    [Nonempty M] {ι : Type} (x : ι → M) :
    ∃ (N : Type) (_ : L₀.Structure N) (j : N ↪ₑ[L₀] M) (y : ι → N), j ∘ y = x := by
  -- the elementary substructure that the family generates in the language with Skolem functions
  let S₁ : (L₀.sum L₀.skolem₁).Substructure M := Substructure.closure _ (range x)
  let S : L₀.ElementarySubstructure M := S₁.elementarySkolem₁Reduct
  have : Small.{0} S := by
    refine small_of_surjective (f := fun t : (L₀.sum L₀.skolem₁).Term ι =>
      (⟨_, Substructure.mem_closure_range_iff_exists_term.2 ⟨t, rfl⟩⟩ : S)) fun z => ?_
    obtain ⟨t, ht⟩ := Substructure.mem_closure_range_iff_exists_term.1 z.2
    exact ⟨t, Subtype.ext ht⟩
  let e : S ≃ Shrink.{0} S := equivShrink S
  let _ : L₀.Structure (Shrink.{0} S) := e.inducedStructure
  exact ⟨Shrink.{0} S, inferInstance,
    S.subtype.comp e.inducedStructureEquiv.symm.toElementaryEmbedding,
    fun i => e ⟨x i, Substructure.subset_closure ⟨i, rfl⟩⟩,
    funext fun i => congrArg Subtype.val (e.symm_apply_apply _)⟩

/-- A sequence of tuples in an elementary submodel is indiscernible in a smaller language if it is
indiscernible in the larger model and the larger language. -/
theorem IsIndiscernibleSeq.of_elementaryEmbedding {L' : Language.{u', v'}} (g : L' →ᴸ L)
    {M : Type w} {N : Type w'} [L.Structure M] [L'.Structure M] [g.IsExpansionOn M]
    [L'.Structure N] (j : N ↪ₑ[L'] M) {I : Type u₁} [LinearOrder I] {γ : Type u₂} {a : I → γ → N}
    {C : Set N} {D : Set M} (h : L.IsIndiscernibleSeq D fun i => j ∘ a i) (hD : ∀ c ∈ C, j c ∈ D) :
    L'.IsIndiscernibleSeq C a := by
  refine isIndiscernibleSeq_iff_sameTypeOver.2 fun n f f' hf hf' φ => ?_
  have := (isIndiscernibleSeq_iff_sameTypeOver.1 h n f f' hf hf').realize_iff (g.onFormula φ)
    (fun c : C => j c) fun c => hD c c.2
  rw [LHom.realize_onFormula, LHom.realize_onFormula] at this
  have key (f : Fin n → I) : Sum.elim (fun x : Fin n × γ => (j ∘ a (f x.1)) x.2)
      (fun c : C => j c) = j ∘ Sum.elim (fun x : Fin n × γ => a (f x.1) x.2) (↑) := by
    rw [Sum.comp_elim]
    rfl
  rwa [key, key, j.map_formula, j.map_formula] at this

/-! ### Resilience -/

/-- **NTP₂ theories are resilient**, for arbitrary languages and models. Let `(e i)`, for `i ∈ ℤ`,
be an indiscernible sequence of tuples in a model `M` of the NTP₂ theory `T`, and let `(f j)`, for
`j ∈ ℕ`, be a sequence with `f 0 = e 0` that is indiscernible over the entries of all `e i` with
`i ≠ 0`. If all finite subsets of the set of formulas `φ(x; e i)` are satisfiable, then all finite
subsets of the set of formulas `φ(x; f j)` are satisfiable. See A. Chernikov, *NTP₂ and resilience*,
2026, https://github.com/archernikov/ntp2-resilience. -/
theorem Theory.IsNTP2.exists_forall_realize_of_entries (hT : T.IsNTP2) {M : Type w}
    [L.Structure M] [Nonempty M] [M ⊨ T] {α : Type u₁} {β : Type u₂} [Finite α] [Finite β]
    {φ : L.Formula (α ⊕ β)} {e : ℤ → β → M} {f : ℕ → β → M} (h₀ : f 0 = e 0)
    (he : L.IsIndiscernibleSeq ∅ e) (hf : L.IsIndiscernibleSeq (entries e {0}ᶜ) f)
    (h : ∀ s : Finset ℤ, ∃ a : α → M, ∀ i ∈ s, φ.Realize (Sum.elim a (e i))) (s : Finset ℕ) :
    ∃ a : α → M, ∀ j ∈ s, φ.Realize (Sum.elim a (f j)) := by
  obtain ⟨n, ⟨u⟩⟩ := Finite.exists_equiv_fin α
  obtain ⟨m, ⟨v⟩⟩ := Finite.exists_equiv_fin β
  -- a language in the lowest universe
  obtain ⟨L₀, g, φ₀, hφ₀⟩ := (φ.relabel (Sum.map u v)).exists_onFormula_eq
  let : L₀.Structure M := g.reduct M
  have : g.IsExpansionOn M := LHom.isExpansionOn_reduct g M
  have hφ (a : α → M) (b : β → M) :
      φ₀.Realize (Sum.elim (a ∘ u.symm) (b ∘ v.symm)) ↔ φ.Realize (Sum.elim a b) := by
    rw [← g.realize_onFormula, hφ₀, Formula.realize_relabel, Sum.elim_comp_map]
    simp [Function.comp_assoc]
  have hT₀ : (L₀.completeTheory M).IsNTP2 :=
    (hT.mono fun θ hθ => Theory.realize_sentence_of_mem T hθ).completeTheory_of_isExpansionOn g
  -- an elementary submodel in the lowest universe
  obtain ⟨N, _, j, y, hy⟩ := exists_elementaryEmbedding_comp_eq (L₀ := L₀)
    (Sum.elim (fun p : ℤ × Fin m => e p.1 (v.symm p.2)) fun p : ℕ × Fin m => f p.1 (v.symm p.2))
  have hye (i : ℤ) : (j ∘ fun l => y (.inl (i, l))) = e i ∘ v.symm :=
    funext fun l => congr_fun hy (.inl (i, l))
  have hyf (i : ℕ) : (j ∘ fun l => y (.inr (i, l))) = f i ∘ v.symm :=
    funext fun l => congr_fun hy (.inr (i, l))
  have : Nonempty N := j.elementarilyEquivalent.nonempty_iff.2 ‹_›
  have : N ⊨ L₀.completeTheory M := j.elementarilyEquivalent.theory_model_iff.2 inferInstance
  have h₁ : (fun l => y (.inr (0, l))) = fun l => y (.inl (0, l)) := funext fun l => j.injective
    (congr_fun ((hyf 0).trans ((congrArg (· ∘ v.symm) h₀).trans (hye 0).symm)) l)
  have h₂ : L₀.IsIndiscernibleSeq ∅ fun (i : ℤ) l => y (.inl (i, l)) := by
    refine IsIndiscernibleSeq.of_elementaryEmbedding g j (D := ∅) ?_ (by simp)
    simpa only [hye] using he.comp_right v.symm
  have h₃ : L₀.IsIndiscernibleSeq {z | ∃ i ≠ 0, ∃ l, y (.inl (i, l)) = z}
      fun (i : ℕ) l => y (.inr (i, l)) := by
    refine IsIndiscernibleSeq.of_elementaryEmbedding g j (D := entries e {0}ᶜ) ?_ ?_
    · simpa only [hyf] using hf.comp_right v.symm
    · rintro _ ⟨i, hi, l, rfl⟩
      exact ⟨i, hi, v.symm l, (congr_fun (hye i) l).symm⟩
  obtain ⟨a, ha⟩ := hT₀.exists_forall_realize_of_isIndiscernibleSeq (φ := φ₀) h₁ h₂ h₃ (fun t => by
    obtain ⟨a, ha⟩ := h t
    obtain ⟨b, hb⟩ := (j.exists_forall_realize_iff φ₀ fun (i : t) l => y (.inl (i, l))).1
      ⟨a ∘ u.symm, fun i => by
        have := (hφ a (e i)).2 (ha i i.2)
        rwa [← hye] at this⟩
    exact ⟨b, fun i hi => hb ⟨i, hi⟩⟩) s
  refine ⟨j ∘ a ∘ u, fun i hi => (hφ _ _).1 ?_⟩
  rw [← hyf, show (j ∘ a ∘ u) ∘ u.symm = j ∘ a by simp [Function.comp_assoc], ← Sum.comp_elim]
  exact (j.map_formula φ₀ _).2 (ha i hi)

/-- **Resilience for types.** Let `𝕄` be a monster model of the NTP₂ theory `T`, let `(e i)`, for
`i ∈ ℤ`, be an indiscernible sequence of small tuples, and let `(f j)`, for `j ∈ ℕ`, be a sequence
with `f 0 = e 0` that is indiscernible over the entries of all `e i` with `i ≠ 0`. Let `Θ(x; y)` be
a set of formulas, where `x` is a small tuple of variables. If the sets `Θ(x; e i)` have a common
solution, then the sets `Θ(x; f j)` have a common solution. -/
theorem Theory.IsNTP2.exists_forall_realize_of_set (hT : T.IsNTP2) {𝕄 : Type w} [L.Structure 𝕄]
    {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ] [Nonempty 𝕄] [𝕄 ⊨ T]
    {δ : Type u₁} {γ : Type u₂} [SmallerThan κ δ] [SmallerThan κ γ] (Θ : Set (L.Formula (δ ⊕ γ)))
    {e : ℤ → γ → 𝕄} {f : ℕ → γ → 𝕄} (h₀ : f 0 = e 0) (he : L.IsIndiscernibleSeq ∅ e)
    (hf : L.IsIndiscernibleSeq (entries e {0}ᶜ) f)
    (h : ∃ x : δ → 𝕄, ∀ i, ∀ χ ∈ Θ, χ.Realize (Sum.elim x (e i))) :
    ∃ x : δ → 𝕄, ∀ j, ∀ χ ∈ Θ, χ.Realize (Sum.elim x (f j)) := by
  classical
  -- by compactness it suffices to consider finitely many formulas and finitely many tuples
  suffices H : ∀ s : Finset (ℕ × Θ), ∃ x : δ → 𝕄, ∀ p ∈ s, (p.2.1.relabel
      (Sum.map id fun l => (p.1, l))).Realize (Sum.elim x fun q : ℕ × γ => f q.1 q.2) by
    obtain ⟨x, hx⟩ := exists_forall_realize_of_finset H
    refine ⟨x, fun j χ hχ => ?_⟩
    have := hx (j, ⟨χ, hχ⟩)
    rwa [Formula.realize_relabel, Sum.elim_comp_map] at this
  intro s
  -- the conjunction of the formulas, as a formula in finite tuples of variables
  obtain ⟨n, m, u, v, φ, hu, -, hφ⟩ :=
    (Formula.iInf fun p : s => (p.1.2.1 : L.Formula (δ ⊕ γ))).exists_fin_sum
  obtain ⟨x, hx⟩ := h
  obtain ⟨a, ha⟩ := hT.exists_forall_realize_of_entries (φ := φ) (e := fun i => e i ∘ v)
    (f := fun j => f j ∘ v) (congrArg (· ∘ v) h₀) (he.comp_right v)
    ((hf.comp_right v).mono (by
      rintro _ ⟨i, hi, l, rfl⟩
      exact ⟨i, hi, v l, rfl⟩))
    (fun t => ⟨x ∘ u, fun i _ => (hφ 𝕄 x (e i)).1
      (Formula.realize_iInf.2 fun p => hx i _ p.1.2.2)⟩) (s.image Prod.fst)
  refine ⟨Function.extend u a x, fun p hp => ?_⟩
  have := (hφ 𝕄 (Function.extend u a x) (f p.1)).2 (by
    rw [Function.extend_comp hu]
    exact ha _ (Finset.mem_image_of_mem _ hp))
  rw [Formula.realize_relabel, Sum.elim_comp_map]
  exact Formula.realize_iInf.1 this ⟨p, hp⟩

end FirstOrder.Language
