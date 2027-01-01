module

public import Formalized.Common.NSOP1.KimModel

/-!
# The independence theorem over models

Let `𝕄` be a monster model in which no formula has the property SOP₁, and let `M` be a small model.

* `FirstOrder.Language.KimIndepModel.exists_conjOver_of_coheirIndep`: the weak independence theorem.
* `FirstOrder.Language.KimIndepModel.exists_conjOver`: **the independence theorem.** Let `a` and
  `a'` have the same type over `M`, let `a` be Kim-independent from `B` and `a'` from `B'`, and let
  `B` and `B'` be Kim-independent, all over `M`. Then some tuple `a''` has the type of `a` over
  `M ∪ B` and the type of `a'` over `M ∪ B'` and is Kim-independent from `B ∪ B'` over `M`.
* `FirstOrder.Language.KimIndepModel.exists_conjOver_union`: a stronger form, where in addition `B'`
  and `a''` together are Kim-independent from `B`.

The independence theorem is due to I. Kaplan and N. Ramsey, *On Kim-independence*, J. Eur. Math.
Soc. 22 (2020). The stronger form goes back to A. Kruckman and N. Ramsey, *Generic expansion and
Skolemization in NSOP₁ theories*, Ann. Pure Appl. Logic 169 (2018).

The proof of the weak independence theorem follows the paper of Kaplan and Ramsey (Proposition 6.1
in arXiv:1702.03894v2), except that its first step
(`FirstOrder.Language.KimIndepModel.exists_fixes_union_right`) uses a sequence that is indiscernible
over two sets, where the paper uses compactness. The same argument is used in the proof of Lemma 5.3
of J. Dobrowolski, B. Kim and N. Ramsey, *Independence over arbitrary sets in NSOP₁ theories*
(arXiv:1909.08368v1).

The proof of the independence theorem is different from the one in the paper, which uses tree Morley
sequences. We first show that the types of `a` over `M ∪ B` and of `a'` over `M ∪ B'` have a common
realization (`FirstOrder.Language.KimIndepModel.exists_conjOver_conjOver`). For this we construct
arrays of any finite length by induction and apply `FirstOrder.Language.exists_not_pairArray`. Then
we use this result for coheir sequences that start with `a` and `a'`. From a common realization we
extract a sequence that is indiscernible over `M ∪ B ∪ B'`, and `a''` is its first member.
-/

@[expose] public section

universe u v w u₁ u₂ u₃

open Cardinal Set

namespace FirstOrder.Language

/-! ### Auxiliary lemmas -/

section Auxiliary

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {γ : Type u₁}

/-- Two definable sets of tuples of any length are given by formulas about one finite part of the
tuples. -/
private theorem exists_fin_realize_iff {C C' : Set 𝕄} {X X' : Set (γ → 𝕄)} (hX : C.Definable L X)
    (hX' : C'.Definable L X') :
    ∃ (n m m' : ℕ) (f : Fin n → γ) (c : Fin m → C) (c' : Fin m' → C')
      (χ : L.Formula (Fin n ⊕ Fin m)) (χ' : L.Formula (Fin n ⊕ Fin m')), Function.Injective f ∧
      (∀ x, x ∈ X ↔ χ.Realize (Sum.elim (x ∘ f) fun i => (c i : 𝕄))) ∧
      ∀ x, x ∈ X' ↔ χ'.Realize (Sum.elim (x ∘ f) fun i => (c' i : 𝕄)) := by
  classical
  obtain ⟨φ, rfl⟩ := definable_iff_exists_formula_sum.1 hX
  obtain ⟨φ', rfl⟩ := definable_iff_exists_formula_sum.1 hX'
  obtain ⟨m, n, c, g, ψ, -, -, hψ⟩ := φ.exists_fin_sum
  obtain ⟨m', n', c', g', ψ', -, -, hψ'⟩ := φ'.exists_fin_sum
  let F : Finset γ := Finset.univ.image g ∪ Finset.univ.image g'
  let f : Fin F.card → γ := fun i => F.equivFin.symm i
  have hf (y : γ) (hy : y ∈ F) : ∃ i, f i = y := ⟨F.equivFin ⟨y, hy⟩, by simp [f]⟩
  choose p hp using fun i => hf (g i) (Finset.mem_union_left _ (by simp))
  choose p' hp' using fun i => hf (g' i) (Finset.mem_union_right _ (by simp))
  refine ⟨F.card, m, m', f, c, c', ψ.relabel (Sum.elim Sum.inr (Sum.inl ∘ p)),
    ψ'.relabel (Sum.elim Sum.inr (Sum.inl ∘ p')),
    Subtype.val_injective.comp F.equivFin.symm.injective, fun x => ?_, fun x => ?_⟩
  · rw [Formula.realize_relabel, Sum.comp_elim, ← Function.comp_assoc, Sum.elim_comp_inr,
      Sum.elim_comp_inl, Function.comp_assoc, show f ∘ p = g from funext hp]
    exact hψ 𝕄 _ x
  · rw [Formula.realize_relabel, Sum.comp_elim, ← Function.comp_assoc, Sum.elim_comp_inr,
      Sum.elim_comp_inl, Function.comp_assoc, show f ∘ p' = g' from funext hp']
    exact hψ' 𝕄 _ x

end Auxiliary

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {M A B B' : Set 𝕄} {γ : Type u₁}
  {β : Type u₂} {β' : Type u₃} {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ]

include κ

variable [IsNSOP1In L 𝕄] [IsModelSet L M] [SmallerThan κ M]

/-! ### The weak independence theorem -/

variable [SmallerThan κ B] [SmallerThan κ B'] [SmallerThan κ γ] {a a' : γ → 𝕄}

/-- Let `a` and `a'` have the same type over `M`, let `a` be Kim-independent from `B` and `a'` from
`B'` over `M`. Then `a` is Kim-independent from the union of `B` and some set `θ(B')` for which
`(a, θ(B'))` has the type of `(a', B')` over `M`. -/
theorem KimIndepModel.exists_fixes_union_right (haa' : L.ConjOver M a a')
    (h : L.KimIndepModel M (range a) B) (h' : L.KimIndepModel M (range a') B') :
    ∃ θ : 𝕄 ≃[L] 𝕄, θ.Fixes M ∧ θ ∘ a' = a ∧ L.KimIndepModel M (range a) (B ∪ θ '' B') := by
  -- `s` is a coheir sequence that starts with `a` and is indiscernible over `M ∪ B`
  obtain ⟨s, hs, hsa, hs₁⟩ := h.symm.exists_isCoheirSeq_isIndiscernibleSeq
  -- a copy `ρ(τ(B'))` of `B'` such that `s` is indiscernible over it
  obtain ⟨τ, hτ, hτa⟩ := haa'.symm
  have h₁ : L.KimIndepModel M (τ '' B') (range (s 0)) := by
    rw [hsa, ← hτa, range_comp]
    exact h'.symm.image_of_fixes kimSmall_isInvariant hτ
  obtain ⟨ρ, hρ, hs₂, -⟩ := h₁.exists_fixes_isIndiscernibleSeq' hs
  -- a sequence that is indiscernible over both sets
  obtain ⟨t, ht⟩ := exists_isExtraction L s (M ∪ B ∪ ρ '' (τ '' B'))
  obtain ⟨σ₁, hσ₁, hσ₁s⟩ := ht.exists_fixes hs₁ subset_union_left
  obtain ⟨σ₂, hσ₂, hσ₂s⟩ := ht.exists_fixes hs₂ (union_subset_union_left _ subset_union_left)
  -- we move this sequence back to `s`
  have hσ₁M := hσ₁.mono subset_union_left
  have hσ₂M := hσ₂.mono subset_union_left
  have hρM := hρ.mono subset_union_left
  let θ : 𝕄 ≃[L] 𝕄 := (σ₁.symm.comp σ₂).comp (ρ.comp τ)
  have hθB' : θ '' B' = σ₁.symm '' (ρ '' (τ '' B')) := by
    simp only [θ, Equiv.image_comp, (hσ₂.mono subset_union_right).image_eq]
  refine ⟨θ, (hσ₁M.symm.comp hσ₂M).comp (hρM.comp hτ), ?_, ?_⟩
  · simp only [θ, Equiv.comp_comp, hτa]
    rw [← hsa, Equiv.fixes_range_iff.1 (hρ.mono subset_union_right), hσ₂s, ← hσ₁s,
      Equiv.symm_comp_comp]
  · have hs₃ : L.IsIndiscernibleSeq (M ∪ (B ∪ θ '' B')) s := by
      have := ht.isIndiscernibleSeq.image σ₁.symm
      rw [image_union, hσ₁.symm.image_eq, ← hθB', union_assoc] at this
      simpa only [← hσ₁s, Equiv.symm_comp_comp] using this
    rw [← hsa]
    exact KimIndepModel.symm ((hs.kimIndepModel hs₃ 0).mono subset_union_left
      ((range_subset_entries (mem_Ici.2 le_rfl)).trans subset_union_right))

/-- **The weak independence theorem.** Here `B'` is independent from `B` over `M` in the sense that
its type over `M ∪ B` is finitely satisfiable in `M`. -/
theorem KimIndepModel.exists_conjOver_of_coheirIndep (haa' : L.ConjOver M a a')
    (h : L.KimIndepModel M (range a) B) (h' : L.KimIndepModel M (range a') B')
    (hB : L.CoheirIndep M B' B) :
    ∃ a'' : γ → 𝕄, L.ConjOver (M ∪ B) a a'' ∧ L.ConjOver (M ∪ B') a' a'' ∧
      L.KimIndepModel M (range a'') (B ∪ B') := by
  obtain ⟨θ, hθ, hθa, h₁⟩ := h.exists_fixes_union_right haa' h'
  -- a copy `σ₃(B')` of `B'` over `M ∪ B` that is independent from `B ∪ θ(B')`
  obtain ⟨σ₃, hσ₃, h₂⟩ := hB.exists_fixes (coheirSmall_isIdealAt M) (θ '' B')
  -- a copy `π(B ∪ θ(B'))` of `B ∪ θ(B')` whose second part is `σ₃(B')`
  obtain ⟨π, hπ, hπB', h₃⟩ : ∃ π : 𝕄 ≃[L] 𝕄, π.Fixes M ∧ (∀ x ∈ B', π (θ x) = σ₃ x) ∧
      L.CoheirIndep M (π '' (B ∪ θ '' B')) (B ∪ θ '' B') := by
    obtain ⟨σ₄, hσ₄, h₃⟩ := CoheirIndep.exists_fixes_union h₂ (σ₃ '' (θ.symm '' B))
    refine ⟨σ₄.comp (σ₃.comp θ.symm), (hσ₄.mono subset_union_left).comp
      ((hσ₃.mono subset_union_left).comp hθ.symm), fun x hx => ?_, ?_⟩
    · simp only [Equiv.comp_apply, Equiv.symm_apply_apply]
      exact hσ₄ _ (.inr (mem_image_of_mem _ hx))
    · rw [image_union, Equiv.image_comp, Equiv.image_comp, Equiv.image_comp, Equiv.image_comp,
        Equiv.symm_image_image, hσ₄.image_eq_of_subset subset_union_right]
      exact h₃
  -- both are the first two members of a coheir sequence, and we move `a` so that this sequence is
  -- indiscernible over the image of `a`
  obtain ⟨d, hd, hd₀, hd₁⟩ := CoheirIndep.exists_isCoheirSeq (M := M)
    (e₀ := ((↑) : ↥(B ∪ θ '' B') → 𝕄)) (e₁ := π ∘ (↑)) (by
      rwa [range_comp, Subtype.range_coe]) ⟨π, hπ, rfl⟩
  have h₄ : L.KimIndepModel M (range a) (range (d 0)) := by rwa [hd₀, Subtype.range_coe]
  obtain ⟨σ₅, hσ₅, h₅, h₆⟩ := h₄.exists_fixes_isIndiscernibleSeq' hd
  obtain ⟨σ₆, hσ₆, h₇⟩ := h₅.conjOver 0 1
  have hσ₅' : σ₅.Fixes (M ∪ (B ∪ θ '' B')) := by rwa [hd₀, Subtype.range_coe] at hσ₅
  rw [hd₀, hd₁] at h₇
  replace h₇ : ∀ x ∈ B ∪ θ '' B', σ₆ x = π x := fun x hx => congr_fun h₇ ⟨x, hx⟩
  have hσ₃M := hσ₃.mono subset_union_left
  -- finally we move `σ₃(B')` back to `B'`
  refine ⟨σ₃.symm ∘ σ₅ ∘ a, ⟨σ₃.symm.comp σ₅, hσ₃.symm.comp (hσ₅'.mono ?_), rfl⟩,
    ⟨σ₃.symm.comp (σ₆.comp (σ₅.comp θ)), ?_, ?_⟩, ?_⟩
  · exact union_subset_union_right _ subset_union_left
  · refine Equiv.Fixes.union (hσ₃M.symm.comp ((hσ₆.mono subset_union_left).comp
      ((hσ₅.mono subset_union_left).comp hθ))) fun x hx => ?_
    have hx' : θ x ∈ B ∪ θ '' B' := .inr (mem_image_of_mem _ hx)
    simp only [Equiv.comp_apply]
    rw [hσ₅' _ (.inr hx'), h₇ _ hx', hπB' _ hx, Equiv.symm_apply_apply]
  · have h₈ : σ₆ ∘ σ₅ ∘ a = σ₅ ∘ a := hσ₆.comp_eq fun i => .inr ⟨a i, mem_range_self i, rfl⟩
    simp only [Equiv.comp_comp, hθa, h₈]
  · have hd₀' : B ∪ θ '' B' ⊆ entries d univ := by
      have := range_subset_entries (a := d) (mem_univ 0)
      rwa [hd₀, Subtype.range_coe] at this
    have hd₁' : π '' (B ∪ θ '' B') ⊆ entries d univ := by
      have := range_subset_entries (a := d) (mem_univ 1)
      rwa [hd₁, range_comp, Subtype.range_coe] at this
    have h₈ : B ∪ σ₃ '' B' ⊆ entries d univ := by
      refine union_subset (subset_union_left.trans hd₀') ?_
      rintro _ ⟨x, hx, rfl⟩
      exact hd₁' ⟨θ x, .inr (mem_image_of_mem _ hx), hπB' x hx⟩
    have := (h₆.mono_right h₈).image_of_fixes kimSmall_isInvariant hσ₃M.symm
    rwa [image_union, Equiv.symm_image_image, hσ₃.symm.image_eq_of_subset subset_union_right,
      ← range_comp, ← range_comp] at this

/-! ### Consistency of the two types

Let `a` and `a'` be conjugate over `M`, let `a` be Kim-independent from the tuple `b` and `a'` from
the tuple `b'`, and let `b` and `b'` be Kim-independent over `M`. We construct arrays of any finite
length as in `exists_not_pairArray`. The limit type of an ultrafilter `𝒬` that is concentrated on
tuples from `M` serves to find new copies of `b`. -/

section Arrays

variable [SmallerThan κ β] [SmallerThan κ β'] {𝒬 : Ultrafilter (β → 𝕄)} {b : β → 𝕄}
  {y₀ : ℕ → β' → 𝕄}

omit [SmallerThan κ B] [SmallerThan κ B'] [SmallerThan κ γ] in
/-- **The first half of the inductive step.** Let `y₀` be a coheir sequence over `M` that is
indiscernible over `M` and `b`, and let `y` be a conjugate of `y₀` over `M` that is indiscernible
over `M ∪ W`. Then `(b, y₀)` has a copy `(b₁, z)` over `M` such that `b₁` realizes the limit type of
`b` over `M ∪ W`, `z` has the type of `y` over `M ∪ W`, and `z` is indiscernible over `M`, `W` and
`b₁`. -/
private theorem IsCoheirSeq.exists_realizesLimit_seq (h𝒬 : ∀ᶠ x : β → 𝕄 in 𝒬, ∀ i, x i ∈ M)
    (hb : L.RealizesLimit 𝒬 M b) (hy₀ : L.IsCoheirSeq M y₀)
    (hy₀b : L.IsIndiscernibleSeq (M ∪ range b) y₀) {W : Set 𝕄} [SmallerThan κ W] {y : ℕ → β' → 𝕄}
    (hy : L.IsIndiscernibleSeq (M ∪ W) y) {ρ : 𝕄 ≃[L] 𝕄} (hρ : ρ.Fixes M)
    (hρy : ∀ i, ρ ∘ y₀ i = y i) :
    ∃ (b₁ : β → 𝕄) (z : ℕ → β' → 𝕄), L.RealizesLimit 𝒬 (M ∪ W) b₁ ∧
      L.IsIndiscernibleSeq (M ∪ (W ∪ range b₁)) z ∧
      (∃ π : 𝕄 ≃[L] 𝕄, π.Fixes (M ∪ W) ∧ ∀ i, π ∘ y i = z i) ∧
      ∃ π : 𝕄 ≃[L] 𝕄, π.Fixes M ∧ π ∘ b = b₁ ∧ ∀ i, π ∘ y₀ i = z i := by
  obtain ⟨b₁, hb₁⟩ := exists_realizesLimit L 𝒬 (M ∪ W)
  obtain ⟨σ, hσ, hσb⟩ := hb.conjOver (hb₁.mono subset_union_left)
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : ℕ → β' → 𝕄, ∀ i, σ ∘ y₀ i = z₀ i := ⟨_, fun _ => rfl⟩
  have hyM : L.IsCoheirSeq M y := by simpa only [hρy] using hy₀.image_of_fixes hρ
  have hz₀M : L.IsCoheirSeq M z₀ := by simpa only [hz₀] using hy₀.image_of_fixes hσ
  have hz₀b : L.IsIndiscernibleSeq (M ∪ range b₁) z₀ := by
    simpa only [hz₀, image_union, hσ.image_eq, ← range_comp, hσb] using hy₀b.image σ
  -- the weak independence theorem for the two sequences `y` and `z₀`
  obtain ⟨y', hy', hy'', -⟩ := (hyM.kimIndepModel_range hy).exists_conjOver_of_coheirIndep
    (conjOver_prod_iff.2 ⟨σ.comp ρ.symm, hσ.comp hρ.symm, fun i => by
      rw [← hρy, ← hz₀, Equiv.comp_comp, Equiv.symm_comp_comp]⟩) (hz₀M.kimIndepModel_range hz₀b)
    (hb₁.coheirIndep h𝒬)
  obtain ⟨z₁, hz₁⟩ : ∃ z₁ : ℕ → β' → 𝕄, (fun p : ℕ × β' => z₁ p.1 p.2) = y' :=
    ⟨fun i k => y' (i, k), rfl⟩
  rw [← hz₁, conjOver_prod_iff] at hy' hy''
  obtain ⟨σ₁, hσ₁, hσ₁y⟩ := hy'
  obtain ⟨σ₂, hσ₂, hσ₂y⟩ := hy''
  -- from the result we extract a sequence that is indiscernible over both sets
  have hz₁W : L.IsIndiscernibleSeq (M ∪ W) z₁ := by
    simpa only [hσ₁y, hσ₁.image_eq] using hy.image σ₁
  have hz₁b : L.IsIndiscernibleSeq (M ∪ range b₁) z₁ := by
    simpa only [hσ₂y, hσ₂.image_eq] using hz₀b.image σ₂
  obtain ⟨z, hz⟩ := exists_isExtraction L z₁ (M ∪ (W ∪ range b₁))
  obtain ⟨σ₃, hσ₃, hσ₃z⟩ := hz.exists_fixes hz₁W (union_subset_union_right _ subset_union_left)
  obtain ⟨σ₄, hσ₄, hσ₄z⟩ := hz.exists_fixes hz₁b (union_subset_union_right _ subset_union_right)
  refine ⟨b₁, z, hb₁, hz.isIndiscernibleSeq, ⟨σ₃.comp σ₁, hσ₃.comp hσ₁, fun i => ?_⟩,
    σ₄.comp (σ₂.comp σ), (hσ₄.mono subset_union_left).comp ((hσ₂.mono subset_union_left).comp hσ),
    ?_, fun i => ?_⟩
  · rw [Equiv.comp_comp, hσ₁y, hσ₃z]
  · rw [Equiv.comp_comp, Equiv.comp_comp, hσb,
      Equiv.fixes_range_iff.1 (hσ₂.mono subset_union_right),
      Equiv.fixes_range_iff.1 (hσ₄.mono subset_union_right)]
  · rw [Equiv.comp_comp, Equiv.comp_comp, hz₀, hσ₂y, hσ₄z]

omit [SmallerThan κ B] [SmallerThan κ B'] [SmallerThan κ β'] in
/-- **The second half of the inductive step.** Let `b₂` realize the limit type of `b` over `M ∪ V`,
and let `x₀` be a conjugate of `a` over `M` that is Kim-independent from `V`. Then `x₀` has a copy
`x₁` over `M ∪ V` such that `(x₁, b₂)` has the type of `(a, b)` over `M`. -/
private theorem KimIndepModel.exists_conjOver_of_realizesLimit
    (h𝒬 : ∀ᶠ x : β → 𝕄 in 𝒬, ∀ i, x i ∈ M) (hb : L.RealizesLimit 𝒬 M b)
    (h : L.KimIndepModel M (range a) (range b)) {V : Set 𝕄} [SmallerThan κ V] {b₂ : β → 𝕄}
    (hb₂ : L.RealizesLimit 𝒬 (M ∪ V) b₂) {x₀ : γ → 𝕄} (hx₀ : L.ConjOver M a x₀)
    (hx₀V : L.KimIndepModel M (range x₀) V) :
    ∃ x₁ : γ → 𝕄, L.ConjOver (M ∪ V) x₀ x₁ ∧ L.ConjOver M (Sum.elim a b) (Sum.elim x₁ b₂) ∧
      L.KimIndepModel M (range x₁) (V ∪ range b₂) := by
  obtain ⟨σ, hσ, hσb⟩ := hb.conjOver (hb₂.mono subset_union_left)
  have h₁ : L.KimIndepModel M (range (σ ∘ a)) (range b₂) := by
    rw [range_comp, ← hσb, range_comp]
    exact h.image_of_fixes kimSmall_isInvariant hσ
  obtain ⟨x₁, hx₁, hx₁', h₂⟩ := hx₀V.exists_conjOver_of_coheirIndep
    (hx₀.symm.trans ⟨σ, hσ, rfl⟩) h₁ (hb₂.coheirIndep h𝒬)
  exact ⟨x₁, hx₁, .trans ⟨σ, hσ, by rw [Sum.comp_elim, hσb]⟩ (conjOver_sumElim_iff.2 hx₁'), h₂⟩

variable (L) in
/-- The arrays that are constructed in the proof of the independence theorem. We write `b'` for the
first member of the sequence `y₀`. An array of length `n` consists of the tuples `dⱼ`, `eⱼ`, `e'ⱼ`
for `j < n`, a sequence `y` that is used to find the next tuples, and a tuple `x`, with the
following properties. -/
private structure PairArray (M : Set 𝕄) (a a' : γ → 𝕄) (b : β → 𝕄) (y₀ : ℕ → β' → 𝕄) (n : ℕ)
    (d : ℕ → β' → 𝕄) (e e' : ℕ → β → 𝕄) (y : ℕ → β' → 𝕄) (x : γ → 𝕄) : Prop where
  /-- The sequence `y` is conjugate to `y₀` over `M`. -/
  conj_seq : ∃ σ : 𝕄 ≃[L] 𝕄, σ.Fixes M ∧ ∀ i, σ ∘ y₀ i = y i
  /-- The sequence `y` is indiscernible over `M` and the array. -/
  isIndiscernibleSeq : L.IsIndiscernibleSeq
    (M ∪ (entries d (Iio n) ∪ entries e (Iio n) ∪ entries e' (Iio n))) y
  /-- The pairs `(e'ⱼ, yᵢ)` have the type of `(b, b')` over `M`. -/
  pair_seq : ∀ j < n, ∀ i, L.ConjOver M (Sum.elim b (y₀ 0)) (Sum.elim (e' j) (y i))
  /-- The pairs `(e'ⱼ, dᵢ)` with `j ≤ i` have the type of `(b, b')` over `M`. -/
  pair : ∀ i < n, ∀ j ≤ i, L.ConjOver M (Sum.elim b (y₀ 0)) (Sum.elim (e' j) (d i))
  /-- The pairs `(x, eⱼ)` have the type of `(a, b)` over `M`. -/
  left : ∀ j < n, L.ConjOver M (Sum.elim a b) (Sum.elim x (e j))
  /-- The pairs `(x, dⱼ)` have the type of `(a', b')` over `M`. -/
  right : ∀ j < n, L.ConjOver M (Sum.elim a' (y₀ 0)) (Sum.elim x (d j))
  /-- The pairs `(x, yᵢ)` have the type of `(a', b')` over `M`. -/
  right_seq : ∀ i, L.ConjOver M (Sum.elim a' (y₀ 0)) (Sum.elim x (y i))
  /-- The tuple `x` is Kim-independent from the tuples `dⱼ`, `eⱼ` and `yᵢ` over `M`. -/
  indep : L.KimIndepModel M (range x) (entries d (Iio n) ∪ entries e (Iio n) ∪ entries y univ)
  /-- The tuples `eⱼ` and `e'ⱼ` have the same type over `M` and the array of length `j`. -/
  conj : ∀ j < n, L.ConjOver (M ∪ (entries d (Iio j) ∪ entries e (Iio j) ∪ entries e' (Iio j)))
    (e j) (e' j)

omit [SmallerThan κ B] [SmallerThan κ B'] in
/-- **The inductive step.** -/
private theorem PairArray.exists_succ {n : ℕ} {d : ℕ → β' → 𝕄} {e e' : ℕ → β → 𝕄}
    {y : ℕ → β' → 𝕄} {x : γ → 𝕄} (hA : L.PairArray M a a' b y₀ n d e e' y x)
    (h𝒬 : ∀ᶠ x : β → 𝕄 in 𝒬, ∀ i, x i ∈ M) (hb : L.RealizesLimit 𝒬 M b)
    (hy₀ : L.IsCoheirSeq M y₀) (hy₀b : L.IsIndiscernibleSeq (M ∪ range b) y₀)
    (haa' : L.ConjOver M a a') (h : L.KimIndepModel M (range a) (range b)) :
    ∃ d e e' y x, L.PairArray M a a' b y₀ (n + 1) d e e' y x := by
  -- `b₁` is the next tuple `e'ₙ`, and `z` is the new sequence together with the next tuple `dₙ`
  obtain ⟨ρ, hρ, hρy⟩ := hA.conj_seq
  obtain ⟨b₁, z, hb₁, hz, ⟨π, hπ, hπy⟩, π', hπ', hπ'b, hπ'y⟩ :=
    hy₀.exists_realizesLimit_seq h𝒬 hb hy₀b hA.isIndiscernibleSeq hρ hρy
  have hπM := hπ.mono subset_union_left
  have hπW := hπ.mono subset_union_right
  have hπd {j : ℕ} (hj : j < n) : π ∘ d j = d j :=
    hπW.comp_eq fun k => .inl (.inl (apply_mem_entries (mem_Iio.2 hj) k))
  have hπe {j : ℕ} (hj : j < n) : π ∘ e j = e j :=
    hπW.comp_eq fun k => .inl (.inr (apply_mem_entries (mem_Iio.2 hj) k))
  have hπe' {j : ℕ} (hj : j < n) : π ∘ e' j = e' j :=
    hπW.comp_eq fun k => .inr (apply_mem_entries (mem_Iio.2 hj) k)
  -- `b₂` is the next tuple `eₙ`, and `x₁` is the new tuple `x`
  obtain ⟨b₂, hb₂⟩ := exists_realizesLimit L 𝒬
    (M ∪ (entries d (Iio n) ∪ entries e (Iio n) ∪ entries e' (Iio n) ∪ range b₁ ∪ entries z univ))
  have hV : entries d (Iio n) ∪ entries e (Iio n) ∪ entries z univ ⊆
      entries d (Iio n) ∪ entries e (Iio n) ∪ entries e' (Iio n) ∪ range b₁ ∪ entries z univ :=
    union_subset_union_left _ (subset_union_left.trans subset_union_left)
  have hxV : L.KimIndepModel M (range (π ∘ x))
      (entries d (Iio n) ∪ entries e (Iio n) ∪ entries z univ) := by
    have := hA.indep.image_of_fixes kimSmall_isInvariant hπM
    rwa [image_union, hπW.image_eq_of_subset subset_union_left, image_entries, funext hπy,
      ← range_comp] at this
  have hx : L.ConjOver M a (π ∘ x) :=
    haa'.trans (((hA.right_seq 0).comp Sum.inl).trans ⟨π, hπM, rfl⟩)
  obtain ⟨x₁, ⟨σ, hσ, hσx⟩, hx₁b, hx₁⟩ := h.exists_conjOver_of_realizesLimit h𝒬 hb
    (hb₂.mono (union_subset_union_right M hV)) hx hxV
  have hσM := hσ.mono subset_union_left
  have hσV := hσ.mono subset_union_right
  have hσd {j : ℕ} (hj : j < n) : σ ∘ d j = d j :=
    hσV.comp_eq fun k => .inl (.inl (apply_mem_entries (mem_Iio.2 hj) k))
  have hσe {j : ℕ} (hj : j < n) : σ ∘ e j = e j :=
    hσV.comp_eq fun k => .inl (.inr (apply_mem_entries (mem_Iio.2 hj) k))
  have hσz (i : ℕ) : σ ∘ z i = z i :=
    hσV.comp_eq fun k => .inr (apply_mem_entries (mem_univ i) k)
  -- the types of the pairs that contain a member of `z`
  have h₁ (j : ℕ) (hj : j < n + 1) (i : ℕ) : L.ConjOver M (Sum.elim b (y₀ 0))
      (Sum.elim (Function.update e' n b₁ j) (z i)) := by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · rw [Function.update_of_ne hj.ne]
      exact (hA.pair_seq j hj i).trans ⟨π, hπM, by rw [Sum.comp_elim, hπe' hj, hπy]⟩
    · obtain ⟨τ, hτ, hτy⟩ := hy₀b.conjOver 0 i
      rw [Function.update_self]
      refine ⟨π'.comp τ, hπ'.comp (hτ.mono subset_union_left), ?_⟩
      rw [Sum.comp_elim, Equiv.comp_comp, Equiv.comp_comp, hτy,
        Equiv.fixes_range_iff.1 (hτ.mono subset_union_right), hπ'b, hπ'y]
  have h₂ (i : ℕ) : L.ConjOver M (Sum.elim a' (y₀ 0)) (Sum.elim x₁ (z i)) :=
    (hA.right_seq i).trans ⟨σ.comp π, hσM.comp hπM, by
      rw [Sum.comp_elim, Equiv.comp_comp, Equiv.comp_comp, hσx, hπy, hσz]⟩
  refine ⟨Function.update d n (z 0), Function.update e n b₂, Function.update e' n b₁,
    fun i => z (1 + i), x₁, ?_, ?_, fun j hj i => h₁ j hj (1 + i), fun i hi j hj => ?_,
    fun j hj => ?_, fun j hj => ?_, fun i => h₂ (1 + i), ?_, fun j hj => ?_⟩
  · obtain ⟨τ, hτ, hτz⟩ := hz.exists_fixes (e := fun i : ℕ => i) (e' := fun i => 1 + i) (by simp)
    exact ⟨τ.comp π', (hτ.mono subset_union_left).comp hπ', fun i => by
      rw [Equiv.comp_comp, hπ'y, hτz]⟩
  · -- the type of `b₂` over the other tuples is finitely satisfiable in `M`
    have h₃ := (hz.union_of_coheirIndep (hb₂.coheirIndep h𝒬)).tail 1
    have hz₀ := range_subset_entries (a := z) (mem_Iio.2 zero_lt_one)
    simp only [entries_update_succ]
    refine h₃.mono fun t ht => ?_
    have := @hz₀ t
    simp only [mem_union] at ht ⊢
    tauto
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · rw [Function.update_of_ne hi.ne, Function.update_of_ne (hj.trans_lt hi).ne]
      exact hA.pair i hi j hj
    · rw [Function.update_self]
      exact h₁ j (Nat.lt_succ_of_le hj) 0
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · rw [Function.update_of_ne hj.ne]
      exact (hA.left j hj).trans ⟨σ.comp π, hσM.comp hπM, by
        rw [Sum.comp_elim, Equiv.comp_comp, Equiv.comp_comp, hσx, hπe hj, hσe hj]⟩
    · rwa [Function.update_self]
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · rw [Function.update_of_ne hj.ne]
      exact (hA.right j hj).trans ⟨σ.comp π, hσM.comp hπM, by
        rw [Sum.comp_elim, Equiv.comp_comp, Equiv.comp_comp, hσx, hπd hj, hσd hj]⟩
    · rw [Function.update_self]
      exact h₂ 0
  · have hz₀ := range_subset_entries (a := z) (mem_univ 0)
    have hz₁ : entries (fun i => z (1 + i)) univ ⊆ entries z univ := by
      rintro _ ⟨i, -, k, rfl⟩
      exact apply_mem_entries (mem_univ _) k
    simp only [entries_update_succ]
    refine hx₁.mono_right fun t ht => ?_
    have := @hz₀ t
    have := @hz₁ t
    simp only [mem_union] at ht ⊢
    tauto
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · rw [Function.update_of_ne hj.ne, Function.update_of_ne hj.ne, entries_update_of_le _ _ hj.le,
        entries_update_of_le _ _ hj.le, entries_update_of_le _ _ hj.le]
      exact hA.conj j hj
    · rw [Function.update_self, Function.update_self, entries_update_of_le _ _ le_rfl,
        entries_update_of_le _ _ le_rfl, entries_update_of_le _ _ le_rfl]
      exact (hb₂.mono (union_subset_union_right M
        (subset_union_left.trans subset_union_left))).conjOver hb₁

omit [SmallerThan κ B] [SmallerThan κ B'] in
/-- There are arrays of each length. -/
private theorem KimIndepModel.exists_pairArray {b' : β' → 𝕄} (haa' : L.ConjOver M a a')
    (h : L.KimIndepModel M (range a) (range b)) (h' : L.KimIndepModel M (range a') (range b'))
    (hb : L.KimIndepModel M (range b) (range b')) :
    ∃ y₀ : ℕ → β' → 𝕄, y₀ 0 = b' ∧ ∀ n, ∃ d e e' y x, L.PairArray M a a' b y₀ n d e e' y x := by
  obtain ⟨y₀, hy₀, rfl, hy₀b⟩ := hb.exists_isCoheirSeq_isIndiscernibleSeq
  obtain ⟨𝒬, h𝒬, hb𝒬⟩ := exists_ultrafilter_of_isModelSet L M b
  refine ⟨y₀, rfl, fun n => ?_⟩
  induction n with
  | zero =>
    obtain ⟨σ, hσ, hσy, hσa⟩ := h'.exists_fixes_isIndiscernibleSeq' hy₀
    rw [← range_comp] at hσy hσa
    refine ⟨fun _ => y₀ 0, fun _ => b, fun _ => b, y₀, σ ∘ a', ⟨.refl L 𝕄, .refl M, fun _ => rfl⟩,
      ?_, by simp, by simp, by simp, by simp, fun i => ?_, ?_, by simp⟩
    · exact hy₀b.mono (by simp)
    · obtain ⟨τ, hτ, hτy⟩ := hσy.conjOver 0 i
      refine ⟨τ.comp σ, (hτ.mono subset_union_left).comp (hσ.mono subset_union_left), ?_⟩
      rw [Sum.comp_elim, Equiv.comp_comp, Equiv.comp_comp,
        Equiv.fixes_range_iff.1 (hτ.mono subset_union_right),
        Equiv.fixes_range_iff.1 (hσ.mono subset_union_right), hτy]
    · simpa using hσa
  | succ n ih =>
    obtain ⟨d, e, e', y, x, hA⟩ := ih
    exact hA.exists_succ h𝒬 hb𝒬 hy₀ hy₀b haa' h

end Arrays

/-- **Consistency.** Let `a` and `a'` have the same type over `M`, let `a` be Kim-independent from
`B` and `a'` from `B'`, and let `B` and `B'` be Kim-independent, all over `M`. Then the types of `a`
over `M ∪ B` and of `a'` over `M ∪ B'` have a common realization. -/
theorem KimIndepModel.exists_conjOver_conjOver (haa' : L.ConjOver M a a')
    (h : L.KimIndepModel M (range a) B) (h' : L.KimIndepModel M (range a') B')
    (hB : L.KimIndepModel M B B') :
    ∃ a'' : γ → 𝕄, L.ConjOver (M ∪ B) a a'' ∧ L.ConjOver (M ∪ B') a' a'' := by
  classical
  -- a set that is definable over `M ∪ B` and contains `a` and a set that is definable over `M ∪ B'`
  -- and contains `a'` have a common element
  have key {X X' : Set (γ → 𝕄)} (hX : (M ∪ B).Definable L X) (hX' : (M ∪ B').Definable L X')
      (haX : a ∈ X) (haX' : a' ∈ X') : (X ∩ X').Nonempty := by
    obtain ⟨n, m, m', f, c, c', χ, χ', hf, hχ, hχ'⟩ := exists_fin_realize_iff hX hX'
    obtain ⟨N, hN⟩ := exists_not_pairArray (𝕄 := 𝕄) χ' χ
    have hB₁ : L.KimIndepModel M (range ((↑) : ↥(M ∪ B) → 𝕄)) (range ((↑) : ↥(M ∪ B') → 𝕄)) := by
      rw [Subtype.range_coe, Subtype.range_coe]
      exact KimIndepModel.symm (KimIndepModel.symm hB.union_base).union_base
    obtain ⟨y₀, hy₀, hA⟩ := KimIndepModel.exists_pairArray haa'
      (by rw [Subtype.range_coe]; exact h.union_base)
      (by rw [Subtype.range_coe]; exact h'.union_base) hB₁
    obtain ⟨d, e, e', y, x, hA⟩ := hA N
    have hsub {m l : ℕ} {D : Set 𝕄} (s : ℕ → D → 𝕄) (g : Fin m → D) :
        entries (fun i => s i ∘ g) (Iio l) ⊆ entries s (Iio l) := by
      rintro _ ⟨i, hi, k, rfl⟩
      exact apply_mem_entries hi (g k)
    obtain ⟨i, hi, j, hj, z, hz', hz⟩ := hN (fun i => d i ∘ c') (fun i => e i ∘ c)
      (fun i => e' i ∘ c)
      (fun i hi => ((hA.conj i hi).comp c).mono (subset_union_of_subset_right
        (union_subset_union (union_subset_union (hsub d c') (hsub e c)) (hsub e' c)) _))
      ⟨x ∘ f, fun i hi => ⟨by
        have := ((hA.right i hi).comp (Sum.map f c')).realize_formula_iff χ'
        rw [Sum.elim_comp_map, Sum.elim_comp_map, hy₀] at this
        exact this.1 ((hχ' a').1 haX'), by
        have := ((hA.left i hi).comp (Sum.map f c)).realize_formula_iff χ
        rw [Sum.elim_comp_map, Sum.elim_comp_map] at this
        exact this.1 ((hχ a).1 haX)⟩⟩
    -- we move the pair `(e'ⱼ, dᵢ)` to the pair of the enumerations of the two sets
    obtain ⟨σ, -, hσ⟩ := hA.pair i hi j hj
    rw [Sum.comp_elim, Sum.elim_eq_iff, hy₀] at hσ
    have hw : Function.extend f (σ.symm ∘ z) a ∘ f = σ.symm ∘ z :=
      funext fun i => hf.extend_apply _ _ i
    refine ⟨Function.extend f (σ.symm ∘ z) a, (hχ _).2 ?_, (hχ' _).2 ?_⟩
    · rw [hw, σ.sameType _ χ, Sum.comp_elim, Equiv.comp_symm_comp]
      rwa [← hσ.1] at hz
    · rw [hw, σ.sameType _ χ', Sum.comp_elim, Equiv.comp_symm_comp]
      rwa [← hσ.2] at hz'
  -- compactness
  let 𝓕 (C : Set 𝕄) (c : γ → 𝕄) : Set (Set (γ → 𝕄)) := {X | C.Definable L X ∧ c ∈ X}
  have h𝓕 (C : Set 𝕄) (c : γ → 𝕄) (s : Finset (Set (γ → 𝕄))) :
      C.Definable L (⋂₀ (↑s ∩ 𝓕 C c)) ∧ c ∈ ⋂₀ (↑s ∩ 𝓕 C c) :=
    ⟨.sInter_of_finite (s.finite_toSet.inter_of_left _) fun X hX => hX.2.1, fun X hX => hX.2.2⟩
  obtain ⟨z, hz⟩ := (BigMonster.isSaturated (L := L) (𝕄 := 𝕄)).sInter_nonempty
    RegularUncountable.aleph0_lt.le (A := ↑(M ∪ B ∪ (M ∪ B'))) (SmallerThan.mk_lt κ _)
    (SmallerThan.lift_mk_lt κ γ) (𝓕 := 𝓕 (M ∪ B) a ∪ 𝓕 (M ∪ B') a')
    (fun X hX => hX.elim (fun hX => hX.1.mono subset_union_left)
      fun hX => hX.1.mono subset_union_right) fun s hs => by
      obtain ⟨z, hz, hz'⟩ := key (h𝓕 _ a s).1 (h𝓕 _ a' s).1 (h𝓕 _ a s).2 (h𝓕 _ a' s).2
      exact ⟨z, fun X hX => (hs hX).elim (fun h => hz X ⟨hX, h⟩) fun h => hz' X ⟨hX, h⟩⟩
  have hz' (C : Set 𝕄) (c : γ → 𝕄) (hC : ∀ X ∈ 𝓕 C c, z ∈ X) : L.SameTypeOver C c z :=
    sameTypeOver_iff_forall_definable.2 fun X hX =>
      ⟨fun hc => hC X ⟨hX, hc⟩, fun hzX => by_contra fun hc => hC Xᶜ ⟨hX.compl, hc⟩ hzX⟩
  exact ⟨z, conjOver_iff_sameTypeOver.2 (hz' _ _ fun X hX => hz X (.inl hX)),
    conjOver_iff_sameTypeOver.2 (hz' _ _ fun X hX => hz X (.inr hX))⟩

/-! ### The independence theorem -/

/-- **The independence theorem.** -/
theorem KimIndepModel.exists_conjOver (haa' : L.ConjOver M a a')
    (h : L.KimIndepModel M (range a) B) (h' : L.KimIndepModel M (range a') B')
    (hB : L.KimIndepModel M B B') :
    ∃ a'' : γ → 𝕄, L.ConjOver (M ∪ B) a a'' ∧ L.ConjOver (M ∪ B') a' a'' ∧
      L.KimIndepModel M (range a'') (B ∪ B') := by
  -- coheir sequences `s` and `s'` that start with `a` and `a'`, are conjugate over `M`, and are
  -- indiscernible over `M ∪ B` and over `M ∪ B'`
  obtain ⟨s, hs, rfl, hsB⟩ := h.symm.exists_isCoheirSeq_isIndiscernibleSeq
  obtain ⟨s', ⟨ρ, hρ, hρs⟩, rfl, hsB'⟩ : ∃ s' : ℕ → γ → 𝕄, (∃ ρ : 𝕄 ≃[L] 𝕄, ρ.Fixes M ∧
      ∀ i, ρ ∘ s i = s' i) ∧ s' 0 = a' ∧ L.IsIndiscernibleSeq (M ∪ B') s' := by
    obtain ⟨τ, hτ, rfl⟩ := haa'
    obtain ⟨σ, hσ, hsB', -⟩ := h'.symm.exists_fixes_isIndiscernibleSeq (hs.image_of_fixes hτ)
    exact ⟨_, ⟨σ.comp τ, (hσ.mono subset_union_left).comp hτ, fun _ => rfl⟩,
      Equiv.fixes_range_iff.1 (hσ.mono subset_union_right), hsB'⟩
  have hs' : L.IsCoheirSeq M s' := by simpa only [hρs] using hs.image_of_fixes hρ
  -- a sequence `t` that has the type of `s` over `M ∪ B` and the type of `s'` over `M ∪ B'`
  obtain ⟨t', ht, ht'⟩ := (hs.kimIndepModel_range hsB).exists_conjOver_conjOver
    (conjOver_prod_iff.2 ⟨ρ, hρ, hρs⟩) (hs'.kimIndepModel_range hsB') hB
  obtain ⟨t, rfl⟩ : ∃ t : ℕ → γ → 𝕄, (fun p : ℕ × γ => t p.1 p.2) = t' :=
    ⟨fun i k => t' (i, k), rfl⟩
  obtain ⟨σ₁, hσ₁, hσ₁s⟩ := conjOver_prod_iff.1 ht
  obtain ⟨σ₂, hσ₂, hσ₂s⟩ := conjOver_prod_iff.1 ht'
  -- from `t` we extract a sequence that is indiscernible over `M ∪ B ∪ B'`
  have htB : L.IsIndiscernibleSeq (M ∪ B) t := by
    simpa only [hσ₁s, hσ₁.image_eq] using hsB.image σ₁
  have htB' : L.IsIndiscernibleSeq (M ∪ B') t := by
    simpa only [hσ₂s, hσ₂.image_eq] using hsB'.image σ₂
  have htM : L.IsCoheirSeq M t := by
    simpa only [hσ₁s] using hs.image_of_fixes (hσ₁.mono subset_union_left)
  obtain ⟨r, hr⟩ := exists_isExtraction L t (M ∪ (B ∪ B'))
  obtain ⟨σ₃, hσ₃, hσ₃r⟩ := hr.exists_fixes htB (union_subset_union_right _ subset_union_left)
  obtain ⟨σ₄, hσ₄, hσ₄r⟩ := hr.exists_fixes htB' (union_subset_union_right _ subset_union_right)
  have hrM : L.IsCoheirSeq M r := by
    simpa only [hσ₃r] using htM.image_of_fixes (hσ₃.mono subset_union_left)
  refine ⟨r 0, ⟨σ₃.comp σ₁, hσ₃.comp hσ₁, ?_⟩, ⟨σ₄.comp σ₂, hσ₄.comp hσ₂, ?_⟩,
    (hrM.kimIndepModel_range hr.isIndiscernibleSeq).mono_left ?_⟩
  · rw [Equiv.comp_comp, hσ₁s, hσ₃r]
  · rw [Equiv.comp_comp, hσ₂s, hσ₄r]
  · rintro _ ⟨k, rfl⟩
    exact ⟨(0, k), rfl⟩

/-- **The independence theorem**, in a stronger form: in addition `B'` and `a''` together are
Kim-independent from `B` over `M`. -/
theorem KimIndepModel.exists_conjOver_union (haa' : L.ConjOver M a a')
    (h : L.KimIndepModel M (range a) B) (h' : L.KimIndepModel M (range a') B')
    (hB : L.KimIndepModel M B' B) :
    ∃ a'' : γ → 𝕄, L.ConjOver (M ∪ B) a a'' ∧ L.ConjOver (M ∪ B') a' a'' ∧
      L.KimIndepModel M (B' ∪ range a'') B ∧ L.KimIndepModel M (range a'') (B' ∪ B) := by
  -- a coheir sequence `s` that starts with an enumeration of `B` and is indiscernible over `M ∪ B'`
  obtain ⟨s, hs, hs₀, hsB'⟩ := KimIndepModel.exists_isCoheirSeq_isIndiscernibleSeq
    (b := ((↑) : B → 𝕄)) (by rwa [Subtype.range_coe])
  have hsB : range (s 0) = B := by rw [hs₀, Subtype.range_coe]
  have hBs : B ⊆ entries s univ := hsB.symm.subset.trans (range_subset_entries (mem_univ 0))
  -- a copy `σ(a)` of `a` over `M ∪ B` such that `s` is indiscernible over it
  rw [← hsB] at h
  obtain ⟨σ, hσ, hsσ, hσs⟩ := h.exists_fixes_isIndiscernibleSeq' hs
  rw [hsB] at hσ
  rw [← range_comp] at hsσ hσs
  -- the independence theorem for `σ(a)` and `s` on one side and `a'` and `B'` on the other side
  have hσM := hσ.mono subset_union_left
  have hsB'' := hs.kimIndepModel_range hsB'
  rw [← entries_univ] at hsB''
  obtain ⟨c, ⟨π, hπ, hπc⟩, hc, hcs⟩ := KimIndepModel.exists_conjOver
    (.trans ⟨σ.symm, hσM.symm, σ.symm_comp_comp a⟩ haa') hσs h' hsB''
  have hsc : L.IsIndiscernibleSeq (M ∪ range c) s := by
    have := hsσ.image π
    rw [image_union, (hπ.mono subset_union_left).image_eq, ← range_comp, hπc] at this
    simpa only [hπ.comp_eq fun k => .inr (apply_mem_entries (mem_univ _) k)] using this
  -- from `s` we extract a sequence `r` that is indiscernible over `M`, `B'` and `c`
  obtain ⟨r, hr⟩ := exists_isExtraction L s (M ∪ (B' ∪ range c))
  obtain ⟨σ₁, hσ₁, hσ₁r⟩ := hr.exists_fixes hsB' (union_subset_union_right _ subset_union_left)
  obtain ⟨σ₂, hσ₂, hσ₂r⟩ := hr.exists_fixes hsc (union_subset_union_right _ subset_union_right)
  have hσ₁M := hσ₁.mono subset_union_left
  have hrM : L.IsCoheirSeq M r := by simpa only [hσ₁r] using hs.image_of_fixes hσ₁M
  have h₁ : L.KimIndepModel M (B' ∪ range c) (range (r 0)) :=
    (hrM.kimIndepModel hr.isIndiscernibleSeq 0).mono subset_union_left
      ((range_subset_entries (mem_Ici.2 le_rfl)).trans subset_union_right)
  have h₂ : L.KimIndepModel M (range c) (B' ∪ range (r 0)) := by
    refine (hr.indepOf_right kimSmall_isInvariant hsB' subset_union_left
      (subset_union_right.trans subset_union_right) (subset_union_left.trans subset_union_right)
      ?_).mono_right (union_subset_union_right _ (range_subset_entries (mem_univ 0)))
    rwa [union_comm]
  -- we move the first member of `r` back to `B`
  have hσ₁B' : σ₁.symm '' B' = B' := hσ₁.symm.image_eq_of_subset subset_union_right
  have hσ₁B : σ₁.symm '' range (r 0) = B := by
    rw [← range_comp, ← hσ₁r, Equiv.symm_comp_comp, hsB]
  refine ⟨σ₁.symm ∘ c, ⟨σ₁.symm.comp (σ₂.comp (π.comp σ)), ?_, ?_⟩,
    hc.trans ⟨σ₁.symm, hσ₁.symm, rfl⟩, ?_, ?_⟩
  · refine Equiv.Fixes.union (hσ₁M.symm.comp ((hσ₂.mono subset_union_left).comp
      ((hπ.mono subset_union_left).comp hσM))) fun x hx => ?_
    have h₃ : σ₂ x = σ₁ x := by
      rw [← hsB] at hx
      obtain ⟨k, rfl⟩ := hx
      exact congr_fun ((hσ₂r 0).trans (hσ₁r 0).symm) k
    simp only [Equiv.comp_apply]
    rw [hσ x (.inr hx), hπ x (.inr (hBs hx)), h₃, Equiv.symm_apply_apply]
  · simp only [Equiv.comp_comp, hπc]
    rw [Equiv.fixes_range_iff.1 (hσ₂.mono subset_union_right)]
  · have := h₁.image_of_fixes kimSmall_isInvariant hσ₁M.symm
    rwa [image_union, hσ₁B', hσ₁B, ← range_comp] at this
  · have := h₂.image_of_fixes kimSmall_isInvariant hσ₁M.symm
    rwa [image_union, hσ₁B', hσ₁B, ← range_comp] at this

end FirstOrder.Language
