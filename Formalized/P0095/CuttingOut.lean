module

public import Formalized.P0095.CutPos
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# P0095: the cutting out theorem and its converse

Let `B` and `S` be finite subsets of a field `K`, and let `A` be a subset of `B`. The set `S` *cuts
out* `A` from `B` if there is a fractional linear transformation `g x = (a * x + b) / (c * x + d)`
over `K`, with `a * d - b * c ≠ 0` and without pole in `B`, such that `A` is the set of all `x` in
`B` with `g x ∈ S` (`P0095.CutsOut`). These transformations are given by the action of the group
`GL₂(K)` on the projective line (`P0095.cutsOut_iff_exists_smul`).

The main theorem is `P0095.cuttingOut_iff`. A field `K` is not locally finite, that is, some finite
subset of `K` generates an infinite subfield, if and only if the following holds: for every finite
set `B ⊆ K` there is a finite set `Ω ⊆ K` such that every finite set `S ⊆ K` that contains `Ω` cuts
out every subset of `B` from `B`. Nothing is assumed about the elements of `S` outside of `Ω`.

* If `K` is not locally finite, then this follows from the cutting theorem
  `P0095.cutStatement_of_not_isLocallyFinite`, which is about families of finite sets. The two forms
  of the statement are equivalent for every field (`P0095.cutStatement_iff`).
* If `K` is locally finite, then every finite subset of `K` is contained in a finite subfield. A
  fractional linear transformation that maps three elements of a subfield into this subfield maps
  all elements of the subfield into it, except for its pole (`P0095.div_mem_of_three`). Let `B` be a
  set with at least four elements, and let `A` arise from `B` if one element is left out. Then no
  finite subfield that contains `B` cuts out `A` from `B`
  (`P0095.IsLocallyFinite.exists_not_cutsOut`).

The statement and the proof follow the paper *Minimal fields are algebraically closed*, with these
differences. For the part of the proof that uses ergodic theory, which is the same in all
characteristics, the differences are listed in `Formalized.P0095`.

* The paper assumes that `K` is infinite. This is not necessary, because both conditions fail for
  finite fields.
* The paper treats all fields that are not locally finite at the same time. It uses the values of
  random polynomials whose coefficients lie in the ring of integers or in the polynomial ring
  `𝔽ₚ[θ]`. Here characteristic zero is treated separately, in `Formalized.P0095.Cutting`. In
  positive characteristic, finite additive subgroups of `K` take the place of the random variables,
  and `θ` is one of the variables of the polynomials. Then no error terms occur, and one kind of
  step is enough instead of two (`Formalized.P0095.CutPosGroups`, `Formalized.P0095.CutPosBoxes`).
* The paper distinguishes the pairs `(x, x + 1)` only, and more than a tenth of them at the same
  time. Here the pairs are arbitrary, and a tenth is replaced by a twentieth.
-/

@[expose] public section

open Finset

universe u

namespace P0095

variable {K : Type u} [Field K]

/-- The finite set `S` *cuts out* the set `A` from the finite set `B`: there is a fractional linear
transformation `g` without pole in `B` such that `A` is the set of all `x` in `B` with `g x ∈ S`.
(Only the elements of `A` that lie in `B` matter. In the theorems below, `A` is a subset of `B`.) -/
def CutsOut (S A B : Finset K) : Prop :=
  ∃ a b c d : K, a * d - b * c ≠ 0 ∧ (∀ x ∈ B, c * x + d ≠ 0) ∧
    ∀ x ∈ B, (x ∈ A ↔ (a * x + b) / (c * x + d) ∈ S)

open scoped OnePoint in
/-- The definition of `P0095.CutsOut` in terms of the action of the group `GL₂(K)` on the projective
line `K ∪ {∞}`. That `g` has no pole at `x` means that `g • x` is different from `∞`. -/
theorem cutsOut_iff_exists_smul [DecidableEq K] {S A B : Finset K} :
    CutsOut S A B ↔ ∃ g : GL (Fin 2) K, ∀ x ∈ B, g • (x : OnePoint K) ≠ ∞ ∧
      (x ∈ A ↔ ∃ y ∈ S, g • (x : OnePoint K) = y) := by
  have key : ∀ (g : GL (Fin 2) K) (x : K), (g • (x : OnePoint K) ≠ ∞ ∧
      (x ∈ A ↔ ∃ y ∈ S, g • (x : OnePoint K) = y)) ↔ g 1 0 * x + g 1 1 ≠ 0 ∧
        (x ∈ A ↔ (g 0 0 * x + g 0 1) / (g 1 0 * x + g 1 1) ∈ S) := by
    intro g x
    rw [OnePoint.smul_some_eq_ite]
    split_ifs with h <;> simp [h]
  constructor
  · rintro ⟨a, b, c, d, hdet, hpole, hcut⟩
    refine ⟨.mkOfDetNeZero !![a, b; c, d] (by rwa [Matrix.det_fin_two_of]), fun x hx => ?_⟩
    exact (key _ x).2 ⟨hpole x hx, hcut x hx⟩
  · rintro ⟨g, hg⟩
    refine ⟨g 0 0, g 0 1, g 1 0, g 1 1, ?_, fun x hx => ((key g x).1 (hg x hx)).1,
      fun x hx => ((key g x).1 (hg x hx)).2⟩
    have h := g.det_ne_zero
    rwa [Matrix.det_fin_two] at h

/-- The cutting theorem for cofinal families of finite sets is equivalent to the statement for
single finite sets: for every finite set `B` there is a finite set `Ω` such that every finite set
`S` that contains `Ω` cuts out every subset `A` of `B` from `B`. -/
theorem cutStatement_iff : CutStatement K ↔
    ∀ B : Finset K, ∃ Ω : Finset K, ∀ S : Finset K, Ω ⊆ S → ∀ A ⊆ B, CutsOut S A B := by
  classical
  refine ⟨fun h B => ?_, fun h 𝒟 h𝒟 A B hAB => ?_⟩
  · -- For a fixed subset `A` of `B`, the sets that do not cut out `A` are not a cofinal family.
    have h₁ : ∀ A ⊆ B, ∃ Ω : Finset K, ∀ S : Finset K, Ω ⊆ S → CutsOut S A B := by
      intro A hA
      by_contra! hcon
      obtain ⟨S, hS, hcut⟩ := h {S | ¬CutsOut S A B}
        (fun Ω => (hcon Ω).imp fun S hS => ⟨hS.2, hS.1⟩) A B hA
      exact hS hcut
    -- `B` has only finitely many subsets.
    choose! Ω hΩ using h₁
    exact ⟨B.powerset.biUnion Ω, fun S hS A hA =>
      hΩ A hA S ((subset_biUnion_of_mem Ω (mem_powerset.2 hA)).trans hS)⟩
  · obtain ⟨Ω, hΩ⟩ := h B
    obtain ⟨D, hD, hΩD⟩ := h𝒟 Ω
    exact ⟨D, hD, hΩ D hΩD A hAB⟩

/-- The difference of two values of a fractional linear transformation. -/
theorem div_sub_div_eq {a b c d u v : K} (hu : c * u + d ≠ 0) (hv : c * v + d ≠ 0) :
    (a * u + b) / (c * u + d) - (a * v + b) / (c * v + d) =
      (a * d - b * c) * (u - v) / ((c * u + d) * (c * v + d)) := by
  rw [div_sub_div _ _ hu hv]
  congr 1
  ring

/-- If a fractional linear transformation maps three distinct elements of a subfield into this
subfield, then it maps every element of the subfield into the subfield, except for its pole. For the
proof, one solves the equation between the cross-ratios of the four points and of their images. -/
theorem div_mem_of_three (E : Subfield K) {a b c d x₁ x₂ x₃ x : K} (hdet : a * d - b * c ≠ 0)
    (h₁₂ : x₁ ≠ x₂) (h₁₃ : x₁ ≠ x₃) (h₂₃ : x₂ ≠ x₃) (hx₁ : x₁ ∈ E) (hx₂ : x₂ ∈ E) (hx₃ : x₃ ∈ E)
    (hx : x ∈ E) (hd₁ : c * x₁ + d ≠ 0) (hd₂ : c * x₂ + d ≠ 0) (hd₃ : c * x₃ + d ≠ 0)
    (hd : c * x + d ≠ 0) (hy₁ : (a * x₁ + b) / (c * x₁ + d) ∈ E)
    (hy₂ : (a * x₂ + b) / (c * x₂ + d) ∈ E) (hy₃ : (a * x₃ + b) / (c * x₃ + d) ∈ E) :
    (a * x + b) / (c * x + d) ∈ E := by
  have h₁ := div_sub_div_eq (a := a) (b := b) hd₁ hd
  have h₂ := div_sub_div_eq (a := a) (b := b) hd₂ hd
  have h₃ := div_sub_div_eq (a := a) (b := b) hd₁ hd₃
  have h₄ := div_sub_div_eq (a := a) (b := b) hd₂ hd₃
  generalize (a * x₁ + b) / (c * x₁ + d) = y₁ at *
  generalize (a * x₂ + b) / (c * x₂ + d) = y₂ at *
  generalize (a * x₃ + b) / (c * x₃ + d) = y₃ at *
  generalize (a * x + b) / (c * x + d) = y at *
  -- the equation is linear in `y`, and `M` is the leading coefficient
  have hM : (y₂ - y₃) * (x₁ - x₃) * (x₂ - x) - (y₁ - y₃) * (x₁ - x) * (x₂ - x₃) ≠ 0 := by
    have h : (y₂ - y₃) * (x₁ - x₃) * (x₂ - x) - (y₁ - y₃) * (x₁ - x) * (x₂ - x₃) =
        (a * d - b * c) * (x₂ - x₃) * (x₁ - x₃) * (x₂ - x₁) * (c * x + d) /
          ((c * x₁ + d) * (c * x₂ + d) * (c * x₃ + d)) := by
      rw [h₃, h₄, eq_div_iff (mul_ne_zero (mul_ne_zero hd₁ hd₂) hd₃)]
      generalize hp₁ : c * x₁ + d = p₁ at *
      generalize hp₂ : c * x₂ + d = p₂ at *
      generalize hp₃ : c * x₃ + d = p₃ at *
      field_simp
      rw [← hp₁, ← hp₂]
      ring
    rw [h]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hdet
      (sub_ne_zero.2 h₂₃)) (sub_ne_zero.2 h₁₃)) (sub_ne_zero.2 h₁₂.symm)) hd)
      (mul_ne_zero (mul_ne_zero hd₁ hd₂) hd₃)
  have hy : y = (y₁ * (y₂ - y₃) * (x₁ - x₃) * (x₂ - x) - y₂ * (y₁ - y₃) * (x₁ - x) * (x₂ - x₃)) /
      ((y₂ - y₃) * (x₁ - x₃) * (x₂ - x) - (y₁ - y₃) * (x₁ - x) * (x₂ - x₃)) := by
    have h : (y₁ - y) * (y₂ - y₃) * (x₁ - x₃) * (x₂ - x) =
        (y₂ - y) * (y₁ - y₃) * (x₁ - x) * (x₂ - x₃) := by
      rw [h₁, h₂, h₃, h₄]
      generalize c * x₁ + d = p₁
      generalize c * x₂ + d = p₂
      generalize c * x₃ + d = p₃
      generalize c * x + d = p
      ring
    rw [eq_div_iff hM]
    linear_combination -h
  rw [hy]
  have hsub : ∀ {u v : K}, u ∈ E → v ∈ E → u - v ∈ E := fun hu hv => sub_mem hu hv
  exact div_mem (hsub (mul_mem (mul_mem (mul_mem hy₁ (hsub hy₂ hy₃)) (hsub hx₁ hx₃)) (hsub hx₂ hx))
    (mul_mem (mul_mem (mul_mem hy₂ (hsub hy₁ hy₃)) (hsub hx₁ hx)) (hsub hx₂ hx₃)))
    (hsub (mul_mem (mul_mem (hsub hy₂ hy₃) (hsub hx₁ hx₃)) (hsub hx₂ hx))
      (mul_mem (mul_mem (hsub hy₁ hy₃) (hsub hx₁ hx)) (hsub hx₂ hx₃)))

/-- Let `K` be a locally finite field, and let `B` be a finite subset of `K` with at least four
elements. Every finite subset `Ω` of `K` is contained in a finite set `S` that does not cut out
every subset of `B` from `B`. Here `S` is the subfield that is generated by `Ω` and `B`. -/
theorem IsLocallyFinite.exists_not_cutsOut (h : IsLocallyFinite K) {B : Finset K} (hB : 4 ≤ #B)
    (Ω : Finset K) : ∃ S : Finset K, Ω ⊆ S ∧ ∃ A ⊆ B, ¬CutsOut S A B := by
  classical
  let E : Subfield K := Subfield.closure (Ω ∪ B : Finset K)
  have hE : ∀ x ∈ Ω ∪ B, x ∈ E := fun x hx => Subfield.subset_closure hx
  have hmem : ∀ x, x ∈ (h (Ω ∪ B)).toFinset ↔ x ∈ E := fun x => Set.Finite.mem_toFinset _
  -- the subset `A` arises from `B` if the element `x` is left out
  obtain ⟨x, hx⟩ : B.Nonempty := card_pos.1 (by omega)
  refine ⟨(h (Ω ∪ B)).toFinset, fun x hx => (hmem x).2 (hE x (mem_union_left _ hx)), B.erase x,
    erase_subset _ _, ?_⟩
  rintro ⟨a, b, c, d, hdet, hpole, hcut⟩
  obtain ⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, h₁₂, h₁₃, h₂₃⟩ := two_lt_card.1
    (show 2 < #(B.erase x) by rw [card_erase_of_mem hx]; omega)
  have hB : ∀ {z}, z ∈ B.erase x → z ∈ B := mem_of_mem_erase
  have hz : ∀ {z}, z ∈ B.erase x → (a * z + b) / (c * z + d) ∈ E := fun hz =>
    (hmem _).1 ((hcut _ (hB hz)).1 hz)
  have hzE : ∀ {z}, z ∈ B → z ∈ E := fun hz => hE _ (mem_union_right _ hz)
  exact notMem_erase x B ((hcut x hx).2 ((hmem _).2 (div_mem_of_three E hdet h₁₂ h₁₃ h₂₃
    (hzE (hB hx₁)) (hzE (hB hx₂)) (hzE (hB hx₃)) (hzE hx) (hpole _ (hB hx₁)) (hpole _ (hB hx₂))
    (hpole _ (hB hx₃)) (hpole x hx) (hz hx₁) (hz hx₂) (hz hx₃))))

/-- **The cutting out theorem and its converse.** For a field `K` the following are equivalent.

* The field `K` is not locally finite, that is, some finite subset of `K` generates an infinite
  subfield.
* For every finite set `B ⊆ K` there is a finite set `Ω ⊆ K` with the following property. For every
  finite set `S ⊆ K` that contains `Ω` and for every `A ⊆ B`, there is a fractional linear
  transformation `g` without pole in `B` such that `A` is the set of all `x` in `B` with `g x ∈ S`.

The theorem is of interest for infinite fields. For a finite field both conditions fail. -/
theorem cuttingOut_iff (K : Type u) [Field K] :
    ¬IsLocallyFinite K ↔
      ∀ B : Finset K, ∃ Ω : Finset K, ∀ S : Finset K, Ω ⊆ S → ∀ A ⊆ B, ∃ a b c d : K,
        a * d - b * c ≠ 0 ∧ (∀ x ∈ B, c * x + d ≠ 0) ∧
          ∀ x ∈ B, (x ∈ A ↔ (a * x + b) / (c * x + d) ∈ S) := by
  refine ⟨fun h => cutStatement_iff.1 (cutStatement_of_not_isLocallyFinite K h), fun h hK => ?_⟩
  rcases finite_or_infinite K with hfin | hinf
  · -- the set of all elements of a finite field does not cut out the empty set from `{0}`
    have := Fintype.ofFinite K
    obtain ⟨Ω, hΩ⟩ := h {0}
    obtain ⟨a, b, c, d, -, -, hcut⟩ := hΩ univ (subset_univ Ω) ∅ (empty_subset _)
    exact notMem_empty _ ((hcut 0 (mem_singleton_self 0)).2 (mem_univ _))
  · obtain ⟨B, hB⟩ := Infinite.exists_subset_card_eq K 4
    obtain ⟨Ω, hΩ⟩ := h B
    obtain ⟨S, hS, A, hA, hcut⟩ := hK.exists_not_cutsOut hB.ge Ω
    exact hcut (hΩ S hS A hA)

end P0095
