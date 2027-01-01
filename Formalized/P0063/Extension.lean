module

public import Formalized.Common.NSOP1.IndependenceLimits
import Mathlib.Data.Finset.Max

/-!
# New tuples over which given sequences remain indiscernible

Everything takes place in a monster model. Let `c β` be a family of sequences of small tuples,
indexed by a linear order. We call them rows. Suppose that each row is indiscernible over a small
set `A ∪ U` and the later rows, and let `t` be a small tuple that is independent from `U` over `A`.
We show that `t` has a copy `t'` over `A ∪ U` that is independent over `A` from any given small set
`B`, such that each row is indiscernible over `A ∪ U`, the later rows and `t'`
(`P0063.exists_conjOver_rows`).

Independence can be any relation that comes from an invariant ideal of formulas, as in
`Formalized.Common.NSOP1.Independence`. It will be used for nonforking, and for the trivial relation
in which everything is independent.

For finitely many rows this is proved by induction from the last row to the first one
(`P0063.exists_conjOver_finset`). Suppose that `t` is already as required for the later rows, and
that it is independent over `A` from everything else. By Ramsey's theorem and compactness there is a
copy `R` of the next row over `A ∪ U` and the later rows that is indiscernible over `t` as well, and
`t` is also independent from `R`. We move `R` back to the row and `t` to a new tuple, and we extend
the type of the new tuple such that it is independent from everything else again. The rows do not
change in this argument, but only the tuple. Since all conditions on `t'` say that certain formulas
with parameters are true, the case of infinitely many rows follows by compactness.
-/

@[expose] public section

universe u v w u₁ u₂ u₃

open Cardinal Set FirstOrder FirstOrder.Language

namespace P0063

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {Λ : Type u₁} {γ : Type u₂}
  {δ : Type u₃}

/-- The sequence of tuples that is the row number `β` of the family `c`. -/
def row (c : Λ → ℕ × γ → 𝕄) (β : Λ) : ℕ → γ → 𝕄 := fun i k => c β (i, k)

theorem entries_row (c : Λ → ℕ × γ → 𝕄) (β : Λ) : entries (row c β) univ = range (c β) := by
  rw [entries_univ]
  rfl

theorem row_congr {c c' : Λ → ℕ × γ → 𝕄} {β : Λ} (h : c β = c' β) : row c β = row c' β :=
  funext fun i => funext fun k => congr_fun h (i, k)

/-- If an automorphism fixes all members of a sequence and the set `C`, then it moves a tuple over
which the sequence is indiscernible to another such tuple. -/
theorem isIndiscernibleSeq_comp {a : ℕ → γ → 𝕄} {C D : Set 𝕄} {t : δ → 𝕄}
    (h : L.IsIndiscernibleSeq (C ∪ range t) a) {ρ : 𝕄 ≃[L] 𝕄} (hρ : ρ.Fixes D) (hC : C ⊆ D)
    (ha : ∀ i k, a i k ∈ D) : L.IsIndiscernibleSeq (C ∪ range (ρ ∘ t)) a := by
  have := h.image ρ
  rwa [image_union, hρ.image_eq_of_subset hC, ← range_comp,
    funext fun i => hρ.comp_eq (ha i)] at this

variable {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ] [LinearOrder Λ]
  [SmallerThan κ Λ] [SmallerThan κ γ] [SmallerThan κ δ] {J : SmallnessNotion L 𝕄}
  {A U B : Set 𝕄} [SmallerThan κ A] [SmallerThan κ U] [SmallerThan κ B] {s : Set Λ}
  {c : Λ → ℕ × γ → 𝕄} {t : δ → 𝕄}

include κ

/-- The main step: finitely many rows. -/
theorem exists_conjOver_finset (hJ : J.IsInvariant) (hJA : J.IsIdealAt A)
    (hc : ∀ β ∈ s, L.IsIndiscernibleSeq (A ∪ U ∪ entries c (s ∩ Ioi β)) (row c β))
    (ht : IndepOf J A (range t) U) (B : Set 𝕄) [SmallerThan κ B] (F : Finset Λ) (hF : ↑F ⊆ s) :
    ∃ t' : δ → 𝕄, L.ConjOver (A ∪ U) t t' ∧ IndepOf J A (range t') (U ∪ entries c s ∪ B) ∧
      ∀ β ∈ F, L.IsIndiscernibleSeq (A ∪ U ∪ entries c (s ∩ Ioi β) ∪ range t') (row c β) := by
  induction F using Finset.induction_on_min with
  | empty =>
    obtain ⟨σ, hσ, h⟩ := ht.exists_fixes hJA (U ∪ entries c s ∪ B)
    refine ⟨σ ∘ t, ⟨σ, hσ, rfl⟩, ?_, by simp⟩
    rw [range_comp]
    exact h.mono_right subset_union_right
  | insert β F hβ ih =>
    rw [Finset.coe_insert, insert_subset_iff] at hF
    obtain ⟨t₀, ht₀, hi, hF₀⟩ := ih hF.2
    set Y : Set 𝕄 := U ∪ entries c (s ∩ Ioi β) with hY
    have hAY : A ∪ Y = A ∪ U ∪ entries c (s ∩ Ioi β) := (union_assoc _ _ _).symm
    have hYs : Y ⊆ U ∪ entries c s := union_subset_union_right _ (entries_mono inter_subset_left)
    have hrow : entries (row c β) univ ⊆ entries c s := by
      rw [entries_row]
      exact range_subset_entries hF.1
    have hind : L.IsIndiscernibleSeq (A ∪ Y) (row c β) := hAY ▸ hc β hF.1
    -- a copy `R` of the row that is indiscernible over the tuple
    obtain ⟨R, hR⟩ := exists_isExtraction L (row c β) (A ∪ Y ∪ range t₀)
    obtain ⟨σ, hσ, hσR⟩ := hR.exists_fixes hind subset_union_left
    have h₁ : IndepOf J A (range t₀) (Y ∪ entries R univ) :=
      hR.indepOf_right hJ hind (subset_union_left.trans subset_union_left) subset_union_right
        (subset_union_right.trans subset_union_left)
        (hi.mono_right ((union_subset hYs (hrow.trans subset_union_right)).trans subset_union_left))
    -- we move the tuple instead of the row
    have hR' : (fun i => σ.symm ∘ R i) = row c β :=
      funext fun i => by rw [← hσR i, Equiv.symm_comp_comp]
    have h₂ : IndepOf J A (range (σ.symm ∘ t₀)) (Y ∪ entries (row c β) univ) := by
      have := h₁.image_of_fixes hJ (hσ.symm.mono subset_union_left)
      rwa [image_union, hσ.symm.image_eq_of_subset subset_union_right, image_entries, hR',
        ← range_comp] at this
    obtain ⟨τ, hτ, h₃⟩ := h₂.exists_fixes hJA (U ∪ entries c s ∪ B)
    have hτY : τ.Fixes (A ∪ Y) := hτ.mono (union_subset_union_right _ subset_union_left)
    refine ⟨τ ∘ σ.symm ∘ t₀, ht₀.trans ⟨τ.comp σ.symm, ?_, Equiv.comp_comp _ _ _⟩, ?_, ?_⟩
    · exact (hτY.comp hσ.symm).mono (union_subset_union_right _ subset_union_left)
    · rw [range_comp]
      exact h₃.mono_right subset_union_right
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · rw [← hAY]
        refine isIndiscernibleSeq_comp ?_ hτ (union_subset_union_right _ subset_union_left)
          fun i k => .inr (.inr (apply_mem_entries (mem_univ i) k))
        have := hR.isIndiscernibleSeq.image σ.symm
        rwa [image_union, hσ.symm.image_eq, ← range_comp, hR'] at this
      · have hsub : A ∪ U ∪ entries c (s ∩ Ioi x) ⊆ A ∪ Y := by
          rw [hAY]
          exact union_subset_union_right _ (entries_mono (inter_subset_inter_right _
            (Ioi_subset_Ioi (hβ x hx).le)))
        have hxs : x ∈ s ∩ Ioi β := ⟨hF.2 hx, hβ x hx⟩
        have hxY (i : ℕ) (k : γ) : row c x i k ∈ A ∪ Y :=
          .inr (.inr (apply_mem_entries (a := c) hxs (i, k)))
        exact isIndiscernibleSeq_comp (isIndiscernibleSeq_comp (hF₀ x hx) hσ.symm hsub hxY) hτY
          hsub hxY

omit κ [BigMonster L κ 𝕄] [RegularUncountable κ] [LinearOrder Λ] [SmallerThan κ Λ]
  [SmallerThan κ γ] [SmallerThan κ δ] in
/-- That a sequence is indiscernible over `C` and the tuple `x` is a property of `x` that is given
by formulas with parameters from `C` and the sequence. -/
theorem isIndiscernibleSeq_of_forall_formula {a : ℕ → γ → 𝕄} {C D : Set 𝕄} (hC : C ⊆ D)
    (ha : ∀ i k, a i k ∈ D) {x : δ → 𝕄}
    (h : ∀ χ : L.Formula (D ⊕ δ), (∀ y : δ → 𝕄, L.IsIndiscernibleSeq (C ∪ range y) a →
      χ.Realize (Sum.elim (↑) y)) → χ.Realize (Sum.elim (↑) x)) :
    L.IsIndiscernibleSeq (C ∪ range x) a := by
  refine IsIndiscernibleSeq.of_sumElim_const (isIndiscernibleSeq_iff_sameTypeOver.2
    fun n f f' hf hf' θ => ?_)
  let q (g : Fin n → ℕ) : (Fin n × (δ ⊕ γ)) ⊕ C → D ⊕ δ :=
    Sum.elim (fun p => p.2.elim Sum.inr fun k => .inl ⟨a (g p.1) k, ha _ _⟩)
      fun d => .inl ⟨d, hC d.2⟩
  have key (g : Fin n → ℕ) (y : δ → 𝕄) : (θ.relabel (q g)).Realize (Sum.elim (↑) y) ↔
      θ.Realize (Sum.elim (fun p : Fin n × (δ ⊕ γ) => Sum.elim y (a (g p.1)) p.2) (↑)) := by
    rw [Formula.realize_relabel]
    refine iff_of_eq (congrArg _ (funext ?_))
    rintro (⟨p, j | k⟩ | d) <;> rfl
  have := h ((θ.relabel (q f)).iff (θ.relabel (q f'))) fun y hy => by
    rw [Formula.realize_iff, key, key]
    exact isIndiscernibleSeq_iff_sameTypeOver.1 hy.sumElim_const n f f' hf hf' θ
  rwa [Formula.realize_iff, key, key] at this

/-- **New tuples.** Let `c` be a family of sequences such that each of them is indiscernible over
`A ∪ U` and the later ones. Let `t` be a tuple that is independent from `U` over `A`. Then `t` has a
copy over `A ∪ U` that is independent over `A` from a given small set `B`, such that each of the
sequences is still indiscernible over `A ∪ U`, the later sequences and this copy. -/
theorem exists_conjOver_rows (hJ : J.IsInvariant) (hJA : J.IsIdealAt A)
    (hc : ∀ β ∈ s, L.IsIndiscernibleSeq (A ∪ U ∪ entries c (s ∩ Ioi β)) (row c β))
    (ht : IndepOf J A (range t) U) (B : Set 𝕄) [SmallerThan κ B] :
    ∃ t' : δ → 𝕄, L.ConjOver (A ∪ U) t t' ∧ IndepOf J A (range t') B ∧
      ∀ β ∈ s, L.IsIndiscernibleSeq (A ∪ U ∪ entries c (s ∩ Ioi β) ∪ range t') (row c β) := by
  classical
  let D : Set 𝕄 := A ∪ U ∪ entries c s
  let Good (F : Finset Λ) (y : δ → 𝕄) : Prop := L.ConjOver (A ∪ U) t y ∧
    ∀ β ∈ F, L.IsIndiscernibleSeq (A ∪ U ∪ entries c (s ∩ Ioi β) ∪ range y) (row c β)
  let Φ : Set (L.Formula (D ⊕ δ)) :=
    {χ | ∃ F : Finset Λ, ↑F ⊆ s ∧ ∀ y, Good F y → χ.Realize (Sum.elim (↑) y)}
  obtain ⟨x, hx, hxi⟩ := hJA.exists_forall_realize Φ (fun S hS n m φ f b hb hφ => by
    choose! F hF hFg using fun χ (hχ : χ ∈ S) => hS hχ
    obtain ⟨y, hy, hyi, hyF⟩ := exists_conjOver_finset hJ hJA hc ht ∅ (S.biUnion F)
      (by simpa using hF)
    refine hyi φ (y ∘ f) b (fun i => mem_range_self _) (fun i => ?_) (hφ y fun χ hχ =>
      hFg χ hχ y ⟨hy, fun β hβ => hyF β (Finset.mem_biUnion.2 ⟨χ, hχ, hβ⟩)⟩)
    rcases hb i with (h | h) | h
    exacts [.inl h, .inr (.inl (.inl h)), .inr (.inl (.inr h))]) B
  refine ⟨x, conjOver_of_forall_realize fun n m φ f d hd hφ => ?_,
    hxi.mono_right subset_union_right, fun β hβ => ?_⟩
  · let χ : L.Formula (D ⊕ δ) :=
      φ.relabel (Sum.elim (fun i => .inr (f i)) fun i => .inl ⟨d i, .inl (hd i)⟩)
    have key (y : δ → 𝕄) : χ.Realize (Sum.elim (↑) y) ↔ φ.Realize (Sum.elim (y ∘ f) d) := by
      rw [Formula.realize_relabel]
      refine iff_of_eq (congrArg _ (funext ?_))
      rintro (i | i) <;> rfl
    exact (key x).1 (hx χ ⟨∅, by simp, fun y hy =>
      (key y).2 (((hy.1.comp f).realize_iff φ hd).1 hφ)⟩)
  · refine isIndiscernibleSeq_of_forall_formula (D := D)
      (union_subset_union_right _ (entries_mono inter_subset_left))
      (fun i k => .inr (apply_mem_entries (a := c) hβ (i, k))) fun χ hχ =>
        hx χ ⟨{β}, by simpa using hβ, fun y hy => hχ y (hy.2 β (Finset.mem_singleton_self β))⟩

end P0063
