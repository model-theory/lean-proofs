module

public import Formalized.Common.NSOP1.Independence
public import Formalized.Common.NSOP1.Limit

/-!
# Independence of extracted sequences and of limits

Let `J` be a notion of smallness, which defines an independence relation (see
`Formalized.Common.NSOP1.Independence`).

* `FirstOrder.Language.IsExtraction.indepOf_left`, `FirstOrder.Language.IsExtraction.indepOf_right`,
  `FirstOrder.Language.IsExtraction.indepOf_entries_apply`: extraction preserves independence.
* `FirstOrder.Language.RealizesLimit.indepOf_left`,
  `FirstOrder.Language.RealizesLimit.indepOf_right`: if almost all tuples with respect to an
  ultrafilter are independent, then so is a tuple that realizes the limit type.
-/

@[expose] public section

universe u v w u₁ u₂ u₃

open Cardinal Set Filter

namespace FirstOrder.Language

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄]

/-! ### Extraction -/

namespace IsExtraction

variable {D : Set 𝕄} {γ : Type u₁} {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ]
  {a a' : ℕ → γ → 𝕄}

include κ

variable {J : SmallnessNotion L 𝕄} {E X Y : Set 𝕄}

omit κ [BigMonster L κ 𝕄] [RegularUncountable κ] in
/-- Extraction preserves independence if the sequence is on the left side. The other sets have to be
contained in `D`. -/
theorem indepOf_left (h : L.IsExtraction D a a') (hE : E ⊆ D) (hX : X ⊆ D) (hY : Y ⊆ D)
    (hi : IndepOf J E (Y ∪ entries a univ) X) : IndepOf J E (Y ∪ entries a' univ) X := by
  intro n m φ u b hu hb hφ hsmall
  obtain ⟨g, -, u', b', hφ', hu', -, hσ⟩ := h.exists_realize_entries (t := ∅) hY
    (union_subset hE hX) hu (fun i => .inl (hb i)) hφ
  obtain rfl : b' = b := hσ (.refl L 𝕄) (.refl _) (by simp)
  exact hi φ u' b' (fun i => union_subset_union_right _ (entries_mono (subset_univ _)) (hu' i)) hb
    hφ' hsmall

omit κ [BigMonster L κ 𝕄] [RegularUncountable κ] in
/-- Extraction preserves the independence of each member, together with a constant part, from a set
`X`. The constant part, the base and `X` have to be contained in `D`. -/
theorem indepOf_left_apply (h : L.IsExtraction D a a') (hE : E ⊆ D) (hX : X ⊆ D) (hY : Y ⊆ D)
    (hi : ∀ i, IndepOf J E (Y ∪ range (a i)) X) (i : ℕ) : IndepOf J E (Y ∪ range (a' i)) X := by
  intro n m φ u b hu hb hφ hsmall
  rw [← entries_singleton] at hu
  obtain ⟨g, -, u', b', hφ', hu', -, hσ⟩ := h.exists_realize_entries (t := ∅) hY
    (union_subset hE hX) hu (fun i => .inl (hb i)) hφ
  obtain rfl : b' = b := hσ (.refl L 𝕄) (.refl _) (by simp)
  rw [image_singleton, entries_singleton] at hu'
  exact hi (g i) φ u' b' hu' hb hφ' hsmall

/-- Extraction preserves independence if the sequence is on the right side. The base, the left side
and the constant part of the right side have to be contained in `D`, and the sequence has to be
indiscernible over the base and this constant part. -/
theorem indepOf_right (h : L.IsExtraction D a a') (hJ : J.IsInvariant)
    (ha : L.IsIndiscernibleSeq (E ∪ Y) a) (hE : E ⊆ D) (hX : X ⊆ D) (hY : Y ⊆ D) [SmallerThan κ E]
    [SmallerThan κ Y] [SmallerThan κ γ] (hi : IndepOf J E X (Y ∪ entries a univ)) :
    IndepOf J E X (Y ∪ entries a' univ) := by
  intro n m φ u b hu hb hφ hsmall
  rw [← union_assoc] at hb
  obtain ⟨g, hg, u', b', hφ', hu', hb', hσ⟩ := h.exists_realize_entries (s := ∅) hX
    (union_subset hE hY) (fun i => .inl (hu i)) hb hφ
  rw [image_empty, entries_empty, union_empty] at hu'
  -- `a'` is conjugate to `a` over `E ∪ Y`, and `a` is conjugate to its subsequence
  obtain ⟨σ, hσE, hσa⟩ := h.exists_fixes ha (union_subset hE hY)
  obtain ⟨τ, hτE, hτa⟩ := ha.exists_fixes (e := g) (e' := id) fun _ _ => hg.lt_iff_lt
  have hb'b : L.ConjOver E b' b := ⟨σ.comp τ, (hσE.comp hτE).mono subset_union_left,
    hσ _ (hσE.comp hτE) fun l _ => by rw [Equiv.comp_comp, hτa, id, hσa]⟩
  refine hi φ u' b' hu' (fun i => ?_) hφ' ((hJ.iff_of_conjOver hb'b).1 hsmall)
  rw [← union_assoc]
  exact union_subset_union_right _ (entries_mono (subset_univ _)) (hb' i)

/-- Extraction preserves the independence of the earlier members from each member, if the base is
contained in `D` and all members have the same type over the base. -/
theorem indepOf_entries_apply (h : L.IsExtraction D a a') (hJ : J.IsInvariant)
    (ha : ∀ i, L.ConjOver E (a 0) (a i)) (hE : E ⊆ D) [SmallerThan κ E] [SmallerThan κ γ]
    (hi : ∀ i, IndepOf J E (entries a (Iio i)) (range (a i))) (i : ℕ) :
    IndepOf J E (entries a' (Iio i)) (range (a' i)) := by
  intro n m φ u b hu hb hφ hsmall
  rw [← entries_singleton] at hb
  obtain ⟨g, hg, u', b', hφ', hu', hb', hσ⟩ := h.exists_realize_entries (empty_subset D) hE
    (fun l => .inr (hu l)) hb hφ
  rw [empty_union] at hu'
  rw [image_singleton, entries_singleton] at hb'
  -- `a (g i)` and `a' i` have the same type over `E`
  obtain ⟨σ, hσE, hσa⟩ := (ha (g i)).symm.trans (h.conjOver ha hE i)
  have hb'b : L.ConjOver E b' b := ⟨σ, hσE, hσ σ hσE (by simpa using hσa)⟩
  refine hi (g i) φ u' b' (fun l => entries_mono ?_ (hu' l)) hb' hφ'
    ((hJ.iff_of_conjOver hb'b).1 hsmall)
  rintro _ ⟨j, hj, rfl⟩
  exact hg hj

end IsExtraction

/-! ### Limits -/

namespace RealizesLimit

variable {B : Set 𝕄} {γ : Type u₁} {𝒰 : Ultrafilter (γ → 𝕄)} {a : γ → 𝕄}

/-- Let `a` realize the limit type of `𝒰` over `B`, and let `E`, `X` and `Y` be subsets of `B`. If
`X₀, a` and `Y` are independent over `E` for `𝒰`-almost all tuples in place of `a`, for each finite
subset `X₀` of `X`, then `X, a` and `Y` are independent over `E`. -/
theorem indepOf_left {J : SmallnessNotion L 𝕄} {E X Y : Set 𝕄} (h : L.RealizesLimit 𝒰 B a)
    (hE : E ⊆ B) (hX : X ⊆ B) (hY : Y ⊆ B)
    (hi : ∀ X₀ ⊆ X, X₀.Finite → ∀ᶠ x : γ → 𝕄 in 𝒰, IndepOf J E (X₀ ∪ range x) Y) :
    IndepOf J E (X ∪ range a) Y := by
  intro n m φ c b hc hb hφ
  -- each `c i` is an element of `X` or a member of the tuple `a`
  have key (i : Fin n) : ∃ p : γ ⊕ B, Sum.elim a (↑) p = c i ∧
      ∀ x : γ → 𝕄, Sum.elim x (↑) p ∈ range c ∩ X ∪ range x := by
    rcases hc i with hi | ⟨k, hk⟩
    · exact ⟨.inr ⟨c i, hX hi⟩, rfl, fun x => .inl ⟨mem_range_self i, hi⟩⟩
    · exact ⟨.inl k, hk, fun x => .inr (mem_range_self k)⟩
  choose p hp hp' using key
  have hb' (i : Fin m) : b i ∈ B := (hb i).elim (fun h => hE h) fun h => hY h
  let ψ : L.Formula (γ ⊕ B) := φ.relabel (Sum.elim p fun i => .inr ⟨b i, hb' i⟩)
  have hψ (x : γ → 𝕄) :
      ψ.Realize (Sum.elim x (↑)) ↔ φ.Realize (Sum.elim (Sum.elim x (↑) ∘ p) b) := by
    rw [Formula.realize_relabel, Sum.comp_elim]
    exact Iff.rfl
  have h₁ : ψ.Realize (Sum.elim a (↑)) := by
    rwa [hψ, show Sum.elim a (↑) ∘ p = c from funext hp]
  obtain ⟨x, hx, hx'⟩ := (((h.realize_iff ψ fun i => i.2).1 h₁).and
    (hi (range c ∩ X) inter_subset_right ((finite_range c).inter_of_left X))).exists
  exact hx' φ _ b (fun i => hp' i x) hb ((hψ x).1 hx)

/-- Let `a` realize the limit type of `𝒰` over `B`, and let `E`, `X` and `Y` be subsets of `B`. If
`X₀` and `Y, a` are independent over `E` for `𝒰`-almost all tuples in place of `a`, for each finite
subset `X₀` of `X`, and if almost all these tuples are conjugate to `a` over `E ∪ Y`, then `X` and
`Y, a` are independent over `E`. -/
theorem indepOf_right {J : SmallnessNotion L 𝕄} (hJ : J.IsInvariant) {E X Y : Set 𝕄}
    (h : L.RealizesLimit 𝒰 B a) (hE : E ⊆ B) (hX : X ⊆ B) (hY : Y ⊆ B)
    (hc : ∀ᶠ x in 𝒰, L.ConjOver (E ∪ Y) x a)
    (hi : ∀ X₀ ⊆ X, X₀.Finite → ∀ᶠ x : γ → 𝕄 in 𝒰, IndepOf J E X₀ (Y ∪ range x)) :
    IndepOf J E X (Y ∪ range a) := by
  intro n m φ c b hc' hb hφ hsmall
  -- each `b i` is an element of `E ∪ Y` or a member of the tuple `a`
  have key (i : Fin m) : ∃ p : γ ⊕ ↥(E ∪ Y), Sum.elim a (↑) p = b i := by
    rcases hb i with hi | hi | ⟨k, hk⟩
    · exact ⟨.inr ⟨b i, .inl hi⟩, rfl⟩
    · exact ⟨.inr ⟨b i, .inr hi⟩, rfl⟩
    · exact ⟨.inl k, hk⟩
  choose p hp using key
  have hp' (x : γ → 𝕄) (i : Fin m) : Sum.elim x (↑) (p i) ∈ E ∪ (Y ∪ range x) := by
    rcases p i with k | ⟨y, hy | hy⟩
    · exact .inr (.inr (mem_range_self k))
    · exact .inl hy
    · exact .inr (.inl hy)
  let ψ : L.Formula (γ ⊕ (Fin n ⊕ ↥(E ∪ Y))) :=
    φ.relabel (Sum.elim (Sum.inr ∘ Sum.inl) (Sum.map id Sum.inr ∘ p))
  have hψ (x : γ → 𝕄) : ψ.Realize (Sum.elim x (Sum.elim c (↑))) ↔
      φ.Realize (Sum.elim c (Sum.elim x (↑) ∘ p)) := by
    rw [Formula.realize_relabel, Sum.comp_elim, ← Function.comp_assoc, ← Function.comp_assoc,
      Sum.elim_comp_inr, Sum.elim_comp_inl, Sum.elim_comp_map, Sum.elim_comp_inr, Function.comp_id]
  have h₁ : ψ.Realize (Sum.elim a (Sum.elim c (↑))) := by
    rwa [hψ, show Sum.elim a (↑) ∘ p = b from funext hp]
  have h₂ (i : Fin n ⊕ ↥(E ∪ Y)) : Sum.elim c ((↑) : ↥(E ∪ Y) → 𝕄) i ∈ B := by
    rcases i with i | ⟨y, hy | hy⟩
    exacts [hX (hc' i), hE hy, hY hy]
  obtain ⟨x, ⟨hx, hx'⟩, σ, hσ, rfl⟩ := ((((h.realize_iff ψ h₂).1 h₁).and
    (hi (range c) (range_subset_iff.2 hc') (finite_range c))).and hc).exists
  -- the tuple `b` is conjugate over `E` to the tuple with `x` in place of `a`
  have h₃ : L.ConjOver E (Sum.elim x (↑) ∘ p) b := by
    refine ⟨σ, hσ.mono subset_union_left, ?_⟩
    rw [← Function.comp_assoc, Sum.comp_elim,
      hσ.comp_eq (a := ((↑) : ↥(E ∪ Y) → 𝕄)) fun i => i.2]
    exact funext hp
  exact hx' φ c _ (fun i => mem_range_self i) (hp' x) ((hψ x).1 hx)
    ((hJ.iff_of_conjOver h₃).1 hsmall)

end RealizesLimit

end FirstOrder.Language
