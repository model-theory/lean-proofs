module

public import Formalized.Common.DividesWith

/-!
# Indiscernible limits of finite sequences

Suppose that we have finite sequences `x₀, x₁, …` of small tuples in a monster model, where `xᵣ` has
`r` members. Let `I` be a small linear order. By Ramsey's theorem and compactness there is an
indiscernible family of tuples with `I` as its set of indices such that every formula that is true
for finitely many members of the family is true for a subsequence of one of the given sequences.
Here we prove this in a form that uses ultrafilters: the type of the family is a limit of the types
of subsequences of the given sequences. So the family has all properties of the given sequences that
pass to subsequences and to limits.

* `FirstOrder.Language.realizesLimit_empty_iff`: when a tuple realizes a limit type over the empty
  set.
* `FirstOrder.Language.RealizesLimit.exists_sumElim`: a realization of a limit type can be extended
  to a realization of the limit type of longer tuples.
* `FirstOrder.Language.exists_isIndiscernibleSeq_realizesLimit`: **indiscernible limits**.
-/

@[expose] public section

universe u v w u₁ u₂ u₃

open Cardinal Set Filter

namespace FirstOrder.Language

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {γ : Type u₁} {δ : Type u₂}

/-- The formulas without parameters that are true for a realization of a limit type. -/
theorem RealizesLimit.realize_formula_iff {𝒰 : Ultrafilter (γ → 𝕄)} {B : Set 𝕄} {a : γ → 𝕄}
    (h : L.RealizesLimit 𝒰 B a) (φ : L.Formula γ) :
    φ.Realize a ↔ ∀ᶠ x : γ → 𝕄 in 𝒰, φ.Realize x := by
  have := h (φ.relabel (Sum.inl : γ → γ ⊕ Fin 0)) Fin.elim0 fun i => i.elim0
  simpa only [Formula.realize_relabel, Sum.elim_comp_inl] using this

/-- A tuple realizes a limit type over the empty set if every formula that is true for this tuple is
true for almost all tuples. -/
theorem realizesLimit_empty_iff {𝒰 : Ultrafilter (γ → 𝕄)} {a : γ → 𝕄} :
    L.RealizesLimit 𝒰 ∅ a ↔ ∀ φ : L.Formula γ, φ.Realize a → ∀ᶠ x : γ → 𝕄 in 𝒰, φ.Realize x := by
  refine ⟨fun h φ => (h.realize_formula_iff φ).1, fun h m φ b hb => ?_⟩
  let ψ : L.Formula γ := φ.relabel (Sum.elim id fun i => (hb i).elim)
  have hψ (x : γ → 𝕄) : ψ.Realize x ↔ φ.Realize (Sum.elim x b) := by
    rw [Formula.realize_relabel, Sum.comp_elim, Function.comp_id]
    exact iff_of_eq (congrArg _ (congrArg _ (funext fun i => (hb i).elim)))
  simp only [← hψ]
  refine ⟨h ψ, fun h' => ?_⟩
  by_contra H
  obtain ⟨x, hx, hx'⟩ := (h'.and (h ψ.not (Formula.realize_not.2 H))).exists
  exact Formula.realize_not.1 hx' hx

variable {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ]

include κ

/-- **Limits of pairs.** Let `𝒱` be an ultrafilter on a set `X`, and let `x p` and `y p`, for
`p ∈ X`, be small tuples. If `a` realizes the limit of the types of the tuples `x p`, then there is
a tuple `c` such that the pair `a, c` realizes the limit of the types of the pairs `x p, y p`. -/
theorem RealizesLimit.exists_sumElim {X : Type u₃} {𝒱 : Ultrafilter X} {x : X → γ → 𝕄} {B : Set 𝕄}
    [SmallerThan κ B] [SmallerThan κ γ] [SmallerThan κ δ] {a : γ → 𝕄}
    (h : L.RealizesLimit (𝒱.map x) B a) (y : X → δ → 𝕄) :
    ∃ c : δ → 𝕄, L.RealizesLimit (𝒱.map fun p => Sum.elim (x p) (y p)) B (Sum.elim a c) := by
  obtain ⟨z, hz⟩ := exists_realizesLimit L (𝒱.map fun p => Sum.elim (x p) (y p)) B
  have h₁ := hz.comp Sum.inl
  rw [Ultrafilter.map_map, show (fun t : γ ⊕ δ → 𝕄 => t ∘ Sum.inl) ∘
    (fun p => Sum.elim (x p) (y p)) = x from rfl] at h₁
  obtain ⟨σ, hσ, rfl⟩ := h₁.conjOver h
  exact ⟨σ ∘ z ∘ Sum.inr, (Sum.elim_comp_inl_inr (σ ∘ z)).symm ▸ hz.image hσ⟩

/-- **Indiscernible limits of finite sequences.** For every number `r` let `x r` be a sequence of
small tuples. Only its first `r` members are important. Let `I` be a small linear order. Then there
are an indiscernible family `a` of tuples with `I` as its set of indices, and an ultrafilter on the
set of all triples `(F, r, h)`, where `F` is a finite subset of `I`, `r` a number and `h` a map from
`I` to `ℕ`, with the following properties. For almost all triples, `F` contains a given finite set,
and `h` is strictly increasing on `F` and maps `F` into the set of numbers smaller than `r`. The
family `a` realizes the limit of the types of the families `x r (h i)`, for `i ∈ I`. -/
theorem exists_isIndiscernibleSeq_realizesLimit [Nonempty 𝕄] [SmallerThan κ γ]
    (x : ℕ → ℕ → γ → 𝕄) (I : Type u₂) [LinearOrder I] [SmallerThan κ I] :
    ∃ (a : I → γ → 𝕄) (𝒱 : Ultrafilter (Finset I × ℕ × (I → ℕ))), L.IsIndiscernibleSeq ∅ a ∧
      (∀ F₀ : Finset I, ∀ᶠ p : Finset I × ℕ × (I → ℕ) in 𝒱,
        F₀ ⊆ p.1 ∧ StrictMonoOn p.2.2 p.1 ∧ ∀ i ∈ p.1, p.2.2 i < p.2.1) ∧
      L.RealizesLimit (𝒱.map fun (p : Finset I × ℕ × (I → ℕ)) (q : I × γ) =>
        x p.2.1 (p.2.2 q.1) q.2) ∅
        fun q => a q.1 q.2 := by
  classical
  -- an infinite sequence `c`, and an indiscernible family `a` that is extracted from it
  obtain ⟨c, hc⟩ := exists_realizesLimit L (seqLimit fun r (q : ℕ × γ) => x r q.1 q.2) (∅ : Set 𝕄)
  obtain ⟨a, ha, hac, -⟩ := (BigMonster.isSaturated (L := L) (𝕄 := 𝕄)).exists_isIndiscernibleSeq'
    RegularUncountable.aleph0_lt.le (rfl : 𝕄 ≅[L] 𝕄) (fun j l => c (j, l)) (I := I)
    (SmallerThan.lift_mk_lt κ (I × γ))
  -- finitely many formulas that are true for `a` are true for one of the given sequences
  have key (F : Finset I) (Δ : Finset {ψ : L.Formula (I × γ) // ψ.Realize fun q => a q.1 q.2}) :
      ∃ (r : ℕ) (h : I → ℕ), StrictMonoOn h F ∧ (∀ i ∈ F, h i < r) ∧
        ∀ ψ ∈ Δ, ψ.1.Realize fun q => x r (h q.1) q.2 := by
    obtain ⟨h, hh, hψ⟩ := hac (Formula.iInf fun ψ : Δ => ψ.1.1) F
      (Formula.realize_iInf.2 fun ψ => ψ.1.2)
    have h₁ := (hc.realize_formula_iff
      ((Formula.iInf fun ψ : Δ => ψ.1.1).relabel fun q => (h q.1, q.2))).1 (by
        rw [Formula.realize_relabel]
        exact hψ)
    obtain ⟨r, hr, hrψ⟩ := exists_of_eventually_seqLimit h₁ (F.sup h + 1)
    rw [Formula.realize_relabel] at hrψ
    exact ⟨r, h, hh, fun i hi => (Nat.lt_succ_of_le (Finset.le_sup hi)).trans_le hr,
      fun ψ hψ => Formula.realize_iInf.1 hrψ ⟨ψ, hψ⟩⟩
  choose r h h₁ h₂ h₃ using key
  let Ψ (p : Finset I × Finset {ψ : L.Formula (I × γ) // ψ.Realize fun q => a q.1 q.2}) :
      Finset I × ℕ × (I → ℕ) := (p.1, r p.1 p.2, h p.1 p.2)
  refine ⟨a, (Ultrafilter.of atTop).map Ψ, ha, fun F₀ => ?_, ?_⟩
  · exact ((eventually_ge_atTop (F₀, ∅)).filter_mono (Ultrafilter.of_le _)).mono fun p hp =>
      ⟨hp.1, h₁ _ _, h₂ _ _⟩
  · rw [Ultrafilter.map_map]
    refine realizesLimit_empty_iff.2 fun ψ hψ => ?_
    exact ((eventually_ge_atTop (∅, {⟨ψ, hψ⟩})).filter_mono (Ultrafilter.of_le _)).mono fun p hp =>
      h₃ _ _ ⟨ψ, hψ⟩ (hp.2 (Finset.mem_singleton_self _))

end FirstOrder.Language
