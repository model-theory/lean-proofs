module

public import Formalized.P0030.Counterexample

/-!
# P0030: elementary extensions with a larger standard system

Let `X` be the family over a subset `D` of the Cantor space of
`Formalized.Common.CorrelatedArrays.Arithmetic`, and let `X₀` be the family over an uncountable
proper subset `D₀` of `D`. Let `M` be a nonstandard model of Peano arithmetic with the standard
system `X₀`. Then `M` has no elementary extension with the standard system `X`
(`P0030.standardSystem_ne_of_elementaryEmbedding`).

**The proof.** Let `N` be an elementary extension of `M` with the standard system `X`. In `N` there
are codes `g i` of the arrays `G i`, for `i` in `D`, and nonstandard elements `c i j` such that, for
all nonstandard `h ≤ c i j`, the element `j` belongs to the support of `q i h`, or `i` belongs to
the support of `q j h` (`P0030.exists_codes`). For `i` and `j` in `D₀` we can find `g i` and `c i j`
in `M`. Let `k` be an element of `D` that is not in `D₀`. By `P0030.exists_mem_support` there are
`i`, `j` and `j' ≠ j` in `D₀` such that `k` belongs to the support of `q i h` for `h = c j j'`. But
`g i` and `h` belong to `M`. Hence `q i h` belongs to the standard system `X₀` of `M`, and so it has
a support that is contained in `D₀`.
-/

@[expose] public section

open FirstOrder
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open CorrelatedArrays (IsCorrelated)
open P0027 (ArithClosed Submodel PredOver IsElementary)

namespace P0030

section

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {K : Submodel M}

/-- The trace on the natural numbers of a set that is definable with parameters from the submodel
`K` belongs to the standard system of `K`, if `K` has a nonstandard element. -/
theorem setOf_mem_standardSystem_of_predOver (hK : ∃ e ∈ K, IsNonstandardElement e) {P : M → Prop}
    (hP : PredOver K fun v : Fin 1 → M => P (v 0)) : {n : ℕ | P n} ∈ K.standardSystem := by
  obtain ⟨e, heK, he⟩ := hK
  obtain ⟨B, hBK, hB⟩ := hP.exists_code heK
  exact ⟨B, hBK, Set.ext fun n => ((hB n).trans (and_iff_right (he n))).symm⟩

/-- The standard system of the image of an elementary embedding. -/
theorem standardSystem_range {K : Type*} [ORingStructure K] [K↓[ℒₒᵣ] ⊧* 𝗣𝗔] {j : K → M}
    (hj : IsElementary j) : hj.range.standardSystem = P0027.standardSystem K := by
  ext A
  constructor
  · rintro ⟨_, ⟨B, rfl⟩, rfl⟩
    exact ⟨B, hj.setOf_mem B⟩
  · rintro ⟨B, rfl⟩
    exact ⟨j B, ⟨B, rfl⟩, (hj.setOf_mem B).symm⟩

/-- **Submodels with the standard system of a smaller family.** Let `X` be an arithmetically closed
family with correlated arrays `G i`, for `i` in `I`, and finite supports. Let `D` be an uncountable
proper subset of `I`. Let `K` be a submodel of `M` with a nonstandard element whose standard system
is arithmetically closed, contains the sets `A i` and the arrays `G i` for all `i` in `D`, and
consists of sets with supports in `D`. Then `X` is not the standard system of `M`. -/
theorem standardSystem_ne_of_submodel {I : Type*} {X : Set (Set ℕ)} {A : I → Set ℕ}
    {G : I → ℕ → ℕ → Prop} {F : Set ℕ → Finset I} (hG : IsCorrelated X A G F) (hX : ArithClosed X)
    {D : Set I} (hD : ¬ D.Countable) (hne : D ≠ Set.univ) (hK : ∃ e ∈ K, IsNonstandardElement e)
    (hKX : ArithClosed K.standardSystem) (hA : ∀ i ∈ D, A i ∈ K.standardSystem)
    (hGK : ∀ i ∈ D, {m : ℕ | G i m.unpair.1 m.unpair.2} ∈ K.standardSystem)
    (hF : ∀ q ∈ K.standardSystem, ∀ i ∈ F q, i ∈ D) : P0027.standardSystem M ≠ X := by
  intro hM
  obtain ⟨g, c, hgK, hcK, hc⟩ := exists_codes hG hX hM hK hKX hA hGK
  obtain ⟨k, hk⟩ := (Set.ne_univ_iff_exists_notMem D).1 hne
  obtain ⟨i, hi, j, hj, j', hj', -, h⟩ := exists_mem_support hD hk
    (F := fun i (h : {c : M // IsNonstandardElement c}) => F {s : ℕ | ⟪(s : M), (h : M)⟫ ∈ g i}) hc
  refine hk (hF _ ?_ k h)
  have h1 := hgK i hi
  have h2 := hcK j hj j' hj'
  exact setOf_mem_standardSystem_of_predOver hK (P := fun x => ⟪x, (c j j' : M)⟫ ∈ g i)
    (by show_over)

end

/-- The same for the models of Peano arithmetic in the sense of Mathlib: if the standard system of
the nonstandard model `M` is arithmetically closed, contains the sets `A i` and the arrays `G i` for
all `i` in `D`, and consists of sets with supports in `D`, then `X` is not the standard system of an
elementary extension of `M`. -/
theorem standardSystem_ne_of_elementaryEmbedding {I : Type*} {X : Set (Set ℕ)} {A : I → Set ℕ}
    {G : I → ℕ → ℕ → Prop} {F : Set ℕ → Finset I} (hG : IsCorrelated X A G F) (hX : ArithClosed X)
    {D : Set I} (hD : ¬ D.Countable) (hne : D ≠ Set.univ) {M N : Type*} [PA.Model M] [PA.Model N]
    (hM : PA.IsNonstandard M) (hMX : ArithClosed (PA.standardSystem M))
    (hA : ∀ i ∈ D, A i ∈ PA.standardSystem M)
    (hGM : ∀ i ∈ D, {m : ℕ | G i m.unpair.1 m.unpair.2} ∈ PA.standardSystem M)
    (hF : ∀ q ∈ PA.standardSystem M, ∀ i ∈ F q, i ∈ D) (j : M ↪ₑ[PA.lang] N) :
    PA.standardSystem N ≠ X := by
  have := PA.models_peano M
  have := PA.models_peano N
  have hj : IsElementary j := PA.eval_map j
  obtain ⟨e, he⟩ := id hM
  have he : IsNonstandardElement (j e) :=
    (hj.isNonstandardElement_iff e).2 ((PA.isNonstandardElement_iff e).2 he)
  have hN : PA.IsNonstandard N := ⟨j e, (PA.isNonstandardElement_iff _).1 he⟩
  rw [standardSystem_eq M hM, ← standardSystem_range hj] at hMX hA hGM hF
  rw [standardSystem_eq N hN]
  exact standardSystem_ne_of_submodel (K := hj.range) hG hX hD hne ⟨j e, ⟨e, rfl⟩, he⟩ hMX hA hGM hF

end P0030
