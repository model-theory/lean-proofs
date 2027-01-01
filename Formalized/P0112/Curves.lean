module

public import Formalized.Common.Hyperimaginary.CanonicalBase
public import Formalized.P0112.RegularTypes

/-!
# Witnesses and canonical bases

Let `𝕄` be a monster model of a simple theory, and let `u` be a tuple whose type over the small set
`A` has SU-rank at most `2`. We consider sets `B ⊇ A` such that the type of `u` over `B` has rank
`1`, and the canonical base `e` of the strong type of `u` over `B`. For a pair `u = (a, b)` of
points of rank `1` one can think of `u` as a generic point of a plane curve that is defined over
`B`, and of `e` as the coefficients of the curve.

* `FirstOrder.Language.IsCanonicalBase.hasWitness_two`: if the rank of `e` over `A` is at least `2`,
  then a Morley sequence over `B` in the strong type of `u` is a `2`-witness for the type of `u`
  over `A`.
* `FirstOrder.Language.HasWitness.exists_curve`: conversely, if there is an `m`-witness with
  `m ≥ 2`, then there is a set `B` such that the rank of `e` over `A` is at least `m`.
* `FirstOrder.Language.HasWitness.of_two_of_pair`: let `a` and `b` be independent over `A`, and let
  their types over `A` be regular. If the type of the pair has a `2`-witness, then it has
  `m`-witnesses for all `m`.
* `FirstOrder.Language.IsCanonicalBase.suRank_eq_one`: the conclusion for one pair `(a, b)`. If the
  ranks of all these canonical bases have a finite upper bound, then they are equal to `1`.
-/

@[expose] public section

universe u v l u₁ u₂

open Cardinal Set

namespace FirstOrder.Language

open Hyperimaginary

variable {L : Language.{u, v}} {𝕄 : Type (l + 1)} [L.Structure 𝕄]
  [BigMonster L Cardinal.univ.{l, l + 1} 𝕄] [IsSimpleIn L 𝕄] {γ : Type u₁} {δ : Type u₂}
  [SmallerThan Cardinal.univ.{l, l + 1} γ] [SmallerThan Cardinal.univ.{l, l + 1} δ]
  {A B : Set 𝕄} [SmallerThan Cardinal.univ.{l, l + 1} A] {m : ℕ} {u : γ → 𝕄}

/-- **From curves to witnesses.** Let the type of `u` over `A` have rank at most `2`. Suppose that
the type of `u` over `B ⊇ A` forks over `A` and is not algebraic, and that the canonical base of its
strong type has rank at least `2` over `A`. Then the type of `u` over `A` has a `2`-witness, namely
a Morley sequence over `B`. -/
theorem IsCanonicalBase.hasWitness_two [SmallerThan Cardinal.univ.{l, l + 1} B]
    {e : Hyperimaginary.{u, v, l + 1, l} L 𝕄} (he : IsCanonicalBase e u B) (hAB : A ⊆ B)
    (hr : ¬ L.ForkRankGE Cardinal.univ.{l, l + 1} 3 (range u) A)
    (hu : ¬ L.ForkIndep B (range u) (range u)) (hf : ¬ L.ForkIndep A (range u) B)
    (h : SURankGE 2 {e} (ofSet L A)) : L.HasWitness 2 A u := by
  obtain ⟨c, hc, rfl⟩ := exists_isMorleySequenceOver L B u
  obtain ⟨hind, hc'⟩ := isMorleySequenceOver_iff.1 hc
  have h₁ : L.ForkIndep A (range (c 1)) (range (c 0)) := by
    by_contra hno
    exact he.not_suRankGE_two hAB hr hu (hind.sameLascarType 0 0) (hind.sameLascarType 0 1)
      ((hc' 1).mono_right (range_subset_entries (mem_Iio.2 zero_lt_one))) hno h
  refine ⟨c, hind.mono hAB, fun i => (hind.conjOver 0 i).mono hAB, fun i hi => ?_, fun hall => ?_⟩
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · refine (HasExistenceIn.forkIndep_empty A _).mono_right ?_
      rintro _ ⟨j, hj, -⟩
      exact absurd hj (Nat.not_lt_zero j)
    · refine h₁.mono_right ?_
      rintro _ ⟨j, hj, x, rfl⟩
      obtain rfl : j = 0 := by simpa using hj
      exact ⟨x, rfl⟩
  · have hmor : L.IsMorleySequenceOver A c := isMorleySequenceOver_iff.2 ⟨hind.mono hAB, hall⟩
    have := hmor.forkIndep_of_isIndiscernibleSeq (D := B) (by rwa [union_eq_right.2 hAB])
    exact hf ((ForkIndep.symm this).mono_left (range_subset_entries (mem_univ 0)))

/-- **From witnesses to curves.** Let the type of `u` over `A` have rank at most `2` and let it not
be algebraic. If this type has an `m`-witness with `m ≥ 2`, then there is a set `B ⊇ A` such that
the type of `u` over `B` has rank `1` and the canonical base of its strong type has rank at least
`m` over `A`. -/
theorem HasWitness.exists_curve (h : L.HasWitness m A u) (hm : 2 ≤ m)
    (hr : ¬ L.ForkRankGE Cardinal.univ.{l, l + 1} 3 (range u) A)
    (hu : ¬ L.ForkIndep A (range u) (range u)) :
    ∃ B : Set 𝕄, SmallerThan Cardinal.univ.{l, l + 1} B ∧ A ⊆ B ∧
      ¬ L.ForkIndep B (range u) (range u) ∧
        ¬ L.ForkRankGE Cardinal.univ.{l, l + 1} 2 (range u) B ∧
          ∀ e : Hyperimaginary.{u, v, l + 1, l} L 𝕄, IsCanonicalBase e u B →
            SURankGE m {e} (ofSet L A) := by
  -- a sequence `d` of length `ω + ω` such that the second half is a witness and begins with `u`
  obtain ⟨d, hd, hd₀, hw⟩ : ∃ d : ℕ ⊕ₗ ℕ → γ → 𝕄, L.IsIndiscernibleSeq A d ∧ d (Sum.inrₗ 0) = u ∧
      L.IsWitness m A u fun i : ℕ => d (Sum.inrₗ i) := by
    obtain ⟨c, hc⟩ := h
    obtain ⟨d, hd, hdc⟩ := hc.isIndiscernibleSeq.exists_continuation
    obtain ⟨τ, hτ, hτd⟩ := hd.exists_fixes (J := ℕ) (e := Sum.inlₗ) (e' := Sum.inrₗ)
      fun i j => strictMono_inlₗ.lt_iff_lt.trans strictMono_inrₗ.lt_iff_lt.symm
    obtain ⟨ρ, hρ, hρu⟩ : L.ConjOver A (d (Sum.inrₗ 0)) u := by
      have h₀ := hc.conjOver 0
      rw [← hdc] at h₀
      exact (hd.conjOver _ _).trans h₀.symm
    have hd' := hd.image ρ
    rw [hρ.image_eq] at hd'
    refine ⟨fun i => ρ ∘ d i, hd', hρu, ?_⟩
    convert hc.image (hρ.comp hτ) using 2 with i
    rw [← hdc, Equiv.comp_comp, hτd]
  -- the set `B` is the first half
  have hAB : A ⊆ firstHalf A d := subset_union_left
  have hmor := hd.isMorleySequenceOver_inr
  have hind := (isMorleySequenceOver_iff.1 hmor).1
  have hf : ¬ L.ForkIndep A (range u) (firstHalf A d) := fun h' => by
    rw [← hd₀] at h'
    exact hw.not_forall (isMorleySequenceOver_iff.1 ((hd.isMorleySequenceOver_inr_iff id).2 h')).2
  refine ⟨firstHalf A d, inferInstance, hAB, fun h' => ?_, fun h' => ?_, fun e he => ?_⟩
  · -- otherwise the second half is constant
    rw [← hd₀] at h' hu
    have h₁ := hind.eq_of_forkIndep_self h'
    have h₂ := (hw.forkIndep 1 hm).mono_right (range_subset_entries (mem_Iio.2 zero_lt_one))
    rw [h₁] at h₂
    exact hu h₂
  · exact hr ⟨_, inferInstance, hAB, hf, h'⟩
  · refine he.suRankGE hAB (c := fun i : ℕ => d (Sum.inrₗ i)) (fun i => ?_) (fun i h' => ?_)
      hw.forkIndep
    · have := hind.sameLascarType i 0
      rw [hd₀] at this
      exact .of_sameLascarType this
    · obtain ⟨σ, hσ, hσd⟩ := hind.conjOver i 0
      rw [hd₀] at hσd
      refine hf (h'.of_conjOver ⟨σ, ?_, hσd⟩)
      rwa [union_eq_right.2 hAB]

/-- Let `a` and `b` be independent over `A`, and let their types over `A` be regular. If the type of
the pair has a `2`-witness, then it has an `m`-witness for every `m`. -/
theorem HasWitness.of_two_of_pair {a : γ → 𝕄} {b : δ → 𝕄} (hab : L.ForkIndep A (range a) (range b))
    (ha : L.IsRegularSet Cardinal.univ.{l, l + 1} A (range a))
    (hb : L.IsRegularSet Cardinal.univ.{l, l + 1} A (range b))
    (h : L.HasWitness 2 A (Sum.elim a b)) (m : ℕ) : L.HasWitness m A (Sum.elim a b) := by
  -- a model `C ⊇ A` that is independent from the pair over `A`
  obtain ⟨C, _, _, hAC, hC⟩ := exists_isModelSet_forkIndep L A (range (Sum.elim a b))
  rw [← hasWitness_iff_of_forkIndep hAC (ForkIndep.symm hC)] at h ⊢
  rw [Set.Sum.elim_range] at hC
  let π : γ ⊕ δ → Bool := Sum.elim (fun _ => false) fun _ => true
  have h₁ : Sum.elim a b '' (π ⁻¹' {false}) = range a := by
    ext x
    constructor
    · rintro ⟨g | g, hg, rfl⟩
      · exact ⟨g, rfl⟩
      · exact absurd hg (by simp [π])
    · rintro ⟨g, rfl⟩
      exact ⟨.inl g, rfl, rfl⟩
  have h₂ : Sum.elim a b '' (π ⁻¹' {true}) = range b := by
    ext x
    constructor
    · rintro ⟨g | g, hg, rfl⟩
      · exact absurd hg (by simp [π])
      · exact ⟨g, rfl⟩
    · rintro ⟨g, rfl⟩
      exact ⟨.inr g, rfl, rfl⟩
  refine HasWitness.of_two_of_isRegularSet π (IndepFam.of_forall_lt (Bool.forall_bool.2 ⟨?_, ?_⟩))
    (Bool.forall_bool.2 ⟨?_, ?_⟩) h m
  · refine (HasExistenceIn.forkIndep_empty C _).mono_right (iUnion₂_subset fun j hj => ?_)
    exact absurd hj (by cases j <;> simp)
  · rw [h₂]
    have h₃ : L.ForkIndep C (range b) (range a) := by indep only [hab, hC, hAC]
    refine h₃.mono_right (iUnion₂_subset fun j hj => ?_)
    obtain rfl : j = false := by
      cases j
      · rfl
      · exact absurd hj (by simp)
    exact h₁.subset
  · rw [h₁]
    exact ha.of_forkIndep hAC (by indep only [hC])
  · rw [h₂]
    exact hb.of_forkIndep hAC (by indep only [hC])

/-- **The theorem for one pair.** Let `a` and `b` be independent over `A`, and let their types over
`A` have rank `1`. Suppose that the canonical bases of all types of the pair `(a, b)` of rank `1`
over sets `B ⊇ A` have rank at most `k` over `A`. Then these canonical bases have rank `1`. -/
theorem IsCanonicalBase.suRank_eq_one [SmallerThan Cardinal.univ.{l, l + 1} B] {a : γ → 𝕄}
    {b : δ → 𝕄} (hab : L.ForkIndep A (range a) (range b))
    (ha : suRank (ofSet L (range a)) (ofSet L A) = 1)
    (hb : suRank (ofSet L (range b)) (ofSet L A) = 1) {k : ℕ}
    (hk : ∀ (B : Set 𝕄) (e : Hyperimaginary.{u, v, l + 1, l} L 𝕄),
      SmallerThan Cardinal.univ.{l, l + 1} B → A ⊆ B →
        suRank (ofSet L (range (Sum.elim a b))) (ofSet L B) = 1 →
          IsCanonicalBase e (Sum.elim a b) B → suRank {e} (ofSet L A) ≤ k)
    {e : Hyperimaginary.{u, v, l + 1, l} L 𝕄} (he : IsCanonicalBase e (Sum.elim a b) B)
    (hAB : A ⊆ B) (hB : suRank (ofSet L (range (Sum.elim a b))) (ofSet L B) = 1) :
    suRank {e} (ofSet L A) = 1 := by
  obtain ⟨ha₁, ha₂⟩ := suRank_ofSet_eq_one_iff.1 ha
  obtain ⟨hb₁, hb₂⟩ := suRank_ofSet_eq_one_iff.1 hb
  obtain ⟨hB₁, hB₂⟩ := suRank_ofSet_eq_one_iff.1 hB
  have hU : range (Sum.elim a b) = range a ∪ range b := Set.Sum.elim_range a b
  -- the pair has rank at most `2` over `A`, and its type over `B` forks over `A`
  have hr : ¬ L.ForkRankGE Cardinal.univ.{l, l + 1} 3 (range (Sum.elim a b)) A := fun h => by
    rw [hU] at h
    rcases ForkRankGE.union (m := 1) (n := 1) h with h | h
    · exact ha₂ h
    · exact hb₂ (h.mono subset_union_left)
  have hf : ¬ L.ForkIndep A (range (Sum.elim a b)) B := by
    rw [hU] at hB₂ ⊢
    exact not_forkIndep_of_not_forkRankGE_two hab ha₁ hb₁ hAB hB₂
  have hu : ¬ L.ForkIndep A (range (Sum.elim a b)) (range (Sum.elim a b)) := fun h => by
    rw [hU] at h
    exact ha₁ ((h.mono_left subset_union_left).mono_right subset_union_left)
  rw [← Nat.cast_one, suRank_eq_natCast_iff]
  refine ⟨he.suRankGE hAB (c := fun _ => Sum.elim a b) (fun _ => .of_sameLascarType (.refl _ _))
    (fun _ => hf) fun i hi => ?_, fun h => ?_⟩
  · refine (HasExistenceIn.forkIndep_empty A _).mono_right ?_
    rintro _ ⟨j, hj, -⟩
    have : j < i := hj
    omega
  · -- otherwise there are witnesses of all lengths, and so there are canonical bases of all ranks
    have hw := (he.hasWitness_two hAB hr hB₁ hf h).of_two_of_pair hab
      (isRegularSet_of_not_forkRankGE_two ha₁ ha₂) (isRegularSet_of_not_forkRankGE_two hb₁ hb₂)
      (k + 2)
    obtain ⟨B', _, hAB', h₁, h₂, h₃⟩ := hw.exists_curve (by omega) hr hu
    obtain ⟨e', he'⟩ := exists_isCanonicalBase L (Sum.elim a b) B'
    have := hk B' e' ‹_› hAB' (suRank_ofSet_eq_one_iff.2 ⟨h₁, h₂⟩) he'
    exact suRank_le_natCast_iff.1 this ((h₃ e' he').of_le (by omega))

end FirstOrder.Language
