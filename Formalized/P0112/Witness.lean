module

public import Formalized.Common.Simple.Sequences

/-!
# Witnesses

Let `p` be the type of a tuple `a` over a small set `A`. An *`m`-witness* for `p` is a sequence of
realizations of `p` that is indiscernible over `A` and not a Morley sequence over `A`, although its
first `m` members are independent over `A`. The invariant `F_Mb(p)` is at least `m` if and only if
there is an `m`-witness, for `m ≥ 2`. Here we show how witnesses can be transferred.

* `FirstOrder.Language.IsWitness`, `FirstOrder.Language.HasWitness`: the definition.
* `FirstOrder.Language.hasWitness_iff_of_forkIndep`: a type has an `m`-witness if and only if its
  nonforking extensions have one.
* `FirstOrder.Language.HasWitness.of_dominates`: if `a` dominates `b` over `A` and the type of `b`
  has an `m`-witness, then the type of `a` has one.
-/

@[expose] public section

universe u v w u₁ u₂

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {A D : Set 𝕄} {γ : Type u₁}
  {δ : Type u₂} {a : γ → 𝕄} {b : δ → 𝕄} {c : ℕ → γ → 𝕄} {m n : ℕ}

variable (L) in
/-- The sequence `c` is an **`m`-witness** for the type of `a` over `A`: it is indiscernible over
`A`, its members realize this type, the first `m` members are independent over `A`, but not all
members are. -/
structure IsWitness (m : ℕ) (A : Set 𝕄) (a : γ → 𝕄) (c : ℕ → γ → 𝕄) : Prop where
  isIndiscernibleSeq : L.IsIndiscernibleSeq A c
  conjOver (i : ℕ) : L.ConjOver A a (c i)
  forkIndep (i : ℕ) (hi : i < m) : L.ForkIndep A (range (c i)) (entries c (Iio i))
  not_forall : ¬ ∀ i, L.ForkIndep A (range (c i)) (entries c (Iio i))

variable (L) in
/-- There is an `m`-witness for the type of `a` over `A`. -/
def HasWitness (m : ℕ) (A : Set 𝕄) (a : γ → 𝕄) : Prop := ∃ c, L.IsWitness m A a c

theorem HasWitness.of_le (h : L.HasWitness n A a) (hmn : m ≤ n) : L.HasWitness m A a := by
  obtain ⟨c, h₁, h₂, h₃, h₄⟩ := h
  exact ⟨c, h₁, h₂, fun i hi => h₃ i (hi.trans_le hmn), h₄⟩

theorem HasWitness.of_conjOver {a' : γ → 𝕄} (h : L.HasWitness m A a) (ha : L.ConjOver A a a') :
    L.HasWitness m A a' := by
  obtain ⟨c, h₁, h₂, h₃, h₄⟩ := h
  exact ⟨c, h₁, fun i => ha.symm.trans (h₂ i), h₃, h₄⟩

/-- The image of a witness under an automorphism over `A` is a witness. -/
theorem IsWitness.image (h : L.IsWitness m A a c) {σ : 𝕄 ≃[L] 𝕄} (hσ : σ.Fixes A) :
    L.IsWitness m A a fun i => σ ∘ c i where
  isIndiscernibleSeq := by
    have := h.isIndiscernibleSeq.image σ
    rwa [hσ.image_eq] at this
  conjOver i := (h.conjOver i).trans ⟨σ, hσ, rfl⟩
  forkIndep i hi := (forkIndep_comp_iff hσ i).2 (h.forkIndep i hi)
  not_forall hall := h.not_forall fun i => (forkIndep_comp_iff hσ i).1 (hall i)

variable {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ] [IsSimpleIn L 𝕄]
  [SmallerThan κ A] [SmallerThan κ D] [SmallerThan κ γ] [SmallerThan κ δ]

include κ

/-- Nonforking extensions have the same witnesses. -/
theorem hasWitness_iff_of_forkIndep (hAD : A ⊆ D) (h : L.ForkIndep A (range a) D) :
    L.HasWitness m D a ↔ L.HasWitness m A a := by
  constructor
  · rintro ⟨c, hc⟩
    -- all members of the sequence are independent from `D` over `A`
    have hD (i : ℕ) : L.ForkIndep A (range (c i)) D := by
      obtain ⟨σ, hσ, hσc⟩ := hc.conjOver i
      have := h.image_of_fixes forkSmall_isInvariant (hσ.mono hAD)
      rwa [← range_comp, hσc, hσ.image_eq] at this
    have hind := hc.isIndiscernibleSeq.mono hAD
    refine ⟨c, hind, fun i => (hc.conjOver i).mono hAD, fun i hi => ?_, fun hall => ?_⟩
    · have h₁ := hc.forkIndep i hi
      have h₂ := hD i
      indep only [h₁, h₂, hAD]
    · -- a Morley sequence over `A` would be independent from `D`
      have h₁ := (isMorleySequenceOver_iff.2 ⟨hind, hall⟩).forkIndep_of_isIndiscernibleSeq (D := D)
        (by rw [union_eq_right.2 hAD]; exact hc.isIndiscernibleSeq)
      refine hc.not_forall fun i => ?_
      have h₂ := hall i
      have h₃ : range (c i) ⊆ entries c univ := range_subset_entries (mem_univ i)
      have h₄ : entries c (Iio i) ⊆ entries c univ := entries_mono (subset_univ _)
      indep only [h₁, h₂, h₃, h₄, hAD]
  · rintro ⟨c, hc⟩
    -- the witness can be moved such that it begins with `a`
    wlog hca : c 0 = a generalizing c
    · obtain ⟨σ, hσ, hσc⟩ := (hc.conjOver 0).symm
      exact this _ (hc.image hσ) hσc
    subst hca
    -- then it can be moved such that it is indiscernible over `D` and independent from `D`
    obtain ⟨σ, hσ, h₁, h₂⟩ :=
      (ForkIndep.symm h).exists_fixes_isIndiscernibleSeq_entries hc.isIndiscernibleSeq
    have hc' := hc.image (hσ.mono subset_union_left)
    have h₀ : σ ∘ c 0 = c 0 := Equiv.fixes_range_iff.1 (hσ.mono subset_union_right)
    rw [union_eq_right.2 hAD] at h₁
    have hsub (i : ℕ) : range (σ ∘ c i) ⊆ entries (fun i => σ ∘ c i) univ :=
      range_subset_entries (a := fun i => σ ∘ c i) (mem_univ i)
    refine ⟨fun i => σ ∘ c i, h₁, fun i => ?_, fun i hi => ?_,
      fun hall => hc'.not_forall fun i => ?_⟩
    · have := h₁.conjOver 0 i
      rwa [h₀] at this
    · have h₃ := hc'.forkIndep i hi
      have h₄ := hsub i
      have h₅ := entries_mono (a := fun i => σ ∘ c i) (subset_univ (Iio i))
      indep only [h₂, h₃, h₄, h₅, hAD]
    · have h₃ := hall i
      have h₄ := hsub i
      indep only [h₂, h₃, h₄, hAD]

omit [IsSimpleIn L 𝕄] in
/-- Let `eᵢ` be conjugates of `b` over `A`. There are tuples `dᵢ` such that `dᵢ, eᵢ` is conjugate to
`a, b` over `A` and `dᵢ` is independent over `A ∪ eᵢ` from all `eⱼ` and from the `dⱼ` with
`j < i`. -/
theorem exists_forall_forkIndep_union_entries [HasExistenceIn L 𝕄] {e : ℕ → δ → 𝕄}
    (he : ∀ i, L.ConjOver A b (e i)) (a : γ → 𝕄) : ∃ d : ℕ → γ → 𝕄,
      (∀ i, L.ConjOver A (Sum.elim a b) (Sum.elim (d i) (e i))) ∧ ∀ i,
        L.ForkIndep (A ∪ range (e i)) (range (d i)) (entries e univ ∪ entries d (Iio i)) := by
  have h (i : ℕ) (B : Set 𝕄) : ∃ x : γ → 𝕄, SmallerThan κ B →
      L.ConjOver A (Sum.elim a b) (Sum.elim x (e i)) ∧
        L.ForkIndep (A ∪ range (e i)) (range x) (entries e univ ∪ B) := by
    by_cases hB : SmallerThan κ B
    · obtain ⟨σ, hσ, hσe⟩ := he i
      obtain ⟨τ, hτ, hτB⟩ := exists_fixes_forkIndep L (A ∪ range (e i)) (range (σ ∘ a))
        (entries e univ ∪ B)
      refine ⟨τ ∘ σ ∘ a, fun _ => ⟨⟨τ.comp σ, (hτ.mono subset_union_left).comp hσ, ?_⟩, ?_⟩⟩
      · rw [Sum.comp_elim, Equiv.comp_comp, Equiv.comp_comp, hσe,
          Equiv.fixes_range_iff.1 (hτ.mono subset_union_right)]
      · rwa [range_comp]
    · exact ⟨a, fun h => (hB h).elim⟩
  choose g hg using h
  let d : ℕ → γ → 𝕄 := wellFounded_lt.fix fun i ih =>
    g i {y | ∃ j, ∃ h : j < i, ∃ k, ih j h k = y}
  have hd (i : ℕ) : d i = g i (entries d (Iio i)) := by
    refine (wellFounded_lt.fix_eq _ i).trans (congrArg (g i) (Set.ext fun y => ?_))
    simp only [mem_entries, mem_Iio, mem_ofPred_eq, exists_prop]
    exact Iff.rfl
  exact ⟨d, fun i => hd i ▸ (hg i (entries d (Iio i)) inferInstance).1,
    fun i => hd i ▸ (hg i (entries d (Iio i)) inferInstance).2⟩

/-- Let `dᵢ` be independent over `A ∪ eᵢ` from all `eⱼ` and from the `dⱼ` with `j < i`. If a member
of a subsequence of `e` is independent over `A` from the earlier members of this subsequence, then
the same holds for the pairs `dᵢ, eᵢ`. -/
theorem forkIndep_sumElim {d : ℕ → γ → 𝕄} {e : ℕ → δ → 𝕄}
    (h : ∀ i, L.ForkIndep (A ∪ range (e i)) (range (d i)) (entries e univ ∪ entries d (Iio i)))
    {g : ℕ → ℕ} (hg : StrictMono g) (i : ℕ)
    (hi : L.ForkIndep A (range (e (g i))) (entries e (g '' Iio i))) :
    L.ForkIndep A (range (Sum.elim (d (g i)) (e (g i))))
      (entries (fun j => Sum.elim (d j) (e j)) (g '' Iio i)) := by
  have hd (i : ℕ) : entries d (g '' Iio i) ⊆ entries d (Iio (g i)) := entries_mono <| by
    rintro _ ⟨j, hj, rfl⟩
    exact hg hj
  have he (s : Set ℕ) : entries e s ⊆ entries e univ := entries_mono (subset_univ s)
  have he' (i : ℕ) : range (e i) ⊆ entries e univ := range_subset_entries (mem_univ i)
  have key (i : ℕ) : L.ForkIndep (A ∪ entries e (g '' Iio i)) (entries d (g '' Iio i))
      (entries e univ) := by
    induction i with
    | zero => exact forkIndep_of_subset (by simp) _
    | succ i ih =>
      have h₁ := h (g i)
      have h₂ := hd i
      have h₃ := he (g '' Iio i)
      have h₄ := he' (g i)
      have : Iio (i + 1) = insert i (Iio i) := Order.Iio_succ_eq_insert i
      rw [this, image_insert_eq, entries_insert, entries_insert]
      indep only [ih, h₁, h₂, h₃, h₄]
  have h₁ := key i
  have h₂ := h (g i)
  have h₃ := hd i
  have h₄ := he (g '' Iio i)
  have h₅ := he' (g i)
  rw [Sum.elim_range, entries_sumElim]
  indep only [hi, h₁, h₂, h₃, h₄, h₅]

/-- If `a` dominates `b` over `A`, then an `m`-witness for the type of `b` gives one for the type of
`a`. -/
theorem HasWitness.of_dominates (h : L.HasWitness m A b)
    (hab : L.Dominates A (range a) (range b)) : L.HasWitness m A a := by
  obtain ⟨e, he⟩ := h
  obtain ⟨d, hde, hd⟩ := exists_forall_forkIndep_union_entries he.conjOver a
  -- the first `m` members of each subsequence of the sequence of pairs are independent
  have hind (i : ℕ) (hi : i < m) (g : ℕ → ℕ) (hg : StrictMono g) :
      L.ForkIndep A (entries (fun j => Sum.elim (d j) (e j)) (g '' Iio i))
        (range (Sum.elim (d (g i)) (e (g i)))) := by
    refine ForkIndep.symm (forkIndep_sumElim hd hg i ?_)
    obtain ⟨σ, hσ, hσe⟩ := he.isIndiscernibleSeq.exists_fixes (e := id) (e' := g)
      fun _ _ => hg.lt_iff_lt.symm
    have := (forkIndep_comp_iff hσ i).2 (he.forkIndep i hi)
    rw [← entries_comp]
    have hσe' (j : ℕ) : σ ∘ e j = e (g j) := hσe j
    simpa only [hσe'] using this
  -- we make the sequence of pairs indiscernible
  obtain ⟨p, hp⟩ := exists_isExtraction L (fun j => Sum.elim (d j) (e j)) A
  have hpc := hp.conjOver hde Subset.rfl
  refine ⟨fun i => p i ∘ Sum.inl, hp.isIndiscernibleSeq.comp_right _, fun i => ?_, fun i hi => ?_,
    fun hall => he.not_forall ?_⟩
  · exact (hpc i).comp Sum.inl
  · refine (ForkIndep.symm (hp.forkIndep_apply Subset.rfl hde i (hind i hi))).mono
      (range_comp_subset_range _ _) ?_
    rintro _ ⟨j, hj, k, rfl⟩
    exact .inr (apply_mem_entries hj _)
  · -- the sequence `e` is conjugate to a part of the new sequence
    obtain ⟨σ, hσ, hσe⟩ := (hp.comp_right Sum.inr).exists_fixes
      (a := fun i => Sum.elim (d i) (e i) ∘ Sum.inr) he.isIndiscernibleSeq Subset.rfl
    have hσe' (i : ℕ) : σ ∘ e i = p i ∘ Sum.inr := hσe i
    have hdom (i : ℕ) : L.Dominates A (range (p i ∘ Sum.inl)) (range (p i ∘ Sum.inr)) := by
      obtain ⟨τ, hτ, hτp⟩ := hpc i
      have := hab.image hτ
      rwa [← hτp, Sum.comp_elim, Sum.elim_comp_inl, Sum.elim_comp_inr, range_comp, range_comp]
    intro n
    -- we replace the first `n + 1` members of the new sequence by the tuples that they dominate
    have hfam := ((isMorleySequenceOver_iff.2 ⟨hp.isIndiscernibleSeq.comp_right Sum.inl,
      hall⟩).indepFam.comp_injective (Fin.val_injective (n := n + 1))).of_dominates
        fun i => hdom i
    rw [← forkIndep_comp_iff hσ]
    simp only [hσe']
    refine hfam.forkIndep (s := {Fin.last n}) (t := Iio (Fin.last n)) (by simp) (by simp) ?_
    rintro _ ⟨j, hj, k, rfl⟩
    exact .inr (mem_iUnion₂.2 ⟨⟨j, Nat.lt_succ_of_lt hj⟩, hj, k, rfl⟩)

end FirstOrder.Language
