module

public import Formalized.Common.Simple.Sequences

/-!
# Regular types in simple theories

Let `𝕄` be a monster model of a simple theory and let `C` be a small set. A type over `C` that is
not algebraic is *regular* if it is orthogonal to all its forking extensions. Let `A` be the set of
the entries of a realization `x`. The other realizations have the sets of entries `τ(A)`, where `τ`
is an automorphism over `C`. So we can regard regularity as a property of the set `A`.

* `FirstOrder.Language.IsRegularSet`: the type of `A` over `C` is regular.
* `FirstOrder.Language.IsRegularSet.of_forkIndep`: nonforking extensions of regular types are
  regular.
* `FirstOrder.Language.ForkIndep.exists_isMorleySequenceOver_cons`: Morley sequences over `C ∪ B`
  with a given first member whose later members are independent from a given set over `C`.
* `FirstOrder.Language.IsRegularSet.forkIndep_or`: regular types have weight one.
* `FirstOrder.Language.IsRegularSet.dominates`: two dependent sets with regular types dominate each
  other.
* `FirstOrder.Language.IndepFam.exists_update`: a member of an independent family of realizations of
  regular types is exchanged for a realization that depends on the union of the family.
* `FirstOrder.Language.IndepFam.dominates_of_isRegularSet`: an exchange lemma for two independent
  families of realizations of regular types.
-/

@[expose] public section

universe u v w u₁

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {A B C D E : Set 𝕄} {ι : Type u₁}

variable (L) in
/-- The type of the set `A` over `C` is **regular**: `A` is not independent from itself over `C`,
that is, it is not contained in the algebraic closure of `C`, and the type is orthogonal to its
forking extensions. The second condition says the following. Let `D ⊇ C` be small and let `τ(A)` be
another realization. If `A` is independent from `D` over `C` and `τ(A)` is not, then `A` and `τ(A)`
are independent over `D`. -/
structure IsRegularSet (κ : Cardinal.{w}) (C A : Set 𝕄) : Prop where
  not_forkIndep_self : ¬ L.ForkIndep C A A
  forkIndep (D : Set 𝕄) (hD : SmallerThan κ D) (hCD : C ⊆ D) (τ : 𝕄 ≃[L] 𝕄) (hτ : τ.Fixes C)
    (h : L.ForkIndep C A D) (h' : ¬ L.ForkIndep C (τ '' A) D) : L.ForkIndep D A (τ '' A)

variable {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ] [IsSimpleIn L 𝕄]
  [SmallerThan κ A] [SmallerThan κ B] [SmallerThan κ C] [SmallerThan κ D] [SmallerThan κ E]

include κ

omit [IsSimpleIn L 𝕄] [SmallerThan κ B] [SmallerThan κ D] in
/-- A set that is independent from itself over `C` is independent from every set over `C`. -/
theorem ForkIndep.of_self (h : L.ForkIndep C A A) : L.ForkIndep C A E := by
  obtain ⟨σ, hσ, hE⟩ := IndepOf.exists_fixes (forkSmall_isIdealAt C) h E
  rw [(hσ.mono subset_union_right).image_eq] at hE
  exact hE.mono_right subset_union_right

/-- Let `B` be independent from `E` over `C`. Then every small tuple is the first member of a Morley
sequence over `C ∪ B` whose later members together are independent from `E` over `C`. -/
theorem ForkIndep.exists_isMorleySequenceOver_cons {γ : Type u₁} [SmallerThan κ γ]
    (h : L.ForkIndep C B E) (a : γ → 𝕄) : ∃ x : ℕ → γ → 𝕄, L.IsMorleySequenceOver (C ∪ B) x ∧
      x 0 = a ∧ L.ForkIndep C (entries x (Ici 1)) E := by
  obtain ⟨x, hx, rfl⟩ := exists_isMorleySequenceOver L (C ∪ B) a
  have h₁ : L.ForkIndep (C ∪ B) (entries x (Ici 1)) (range (x 0)) := by
    have := hx.forkIndep_entries (s := Ici 1) (t := {0}) (by rintro i hi _ rfl; exact hi)
    rwa [entries_singleton] at this
  -- we move the later members over `C ∪ B` and the first member
  obtain ⟨σ, hσ, h₂⟩ := exists_fixes_forkIndep L (C ∪ B ∪ range (x 0)) (entries x (Ici 1)) E
  have h₃ := h₁.image_left forkSmall_isInvariant hσ
  refine ⟨fun i => σ ∘ x i, hx.image_of_fixes (hσ.mono subset_union_left),
    Equiv.fixes_range_iff.1 (hσ.mono subset_union_right), ?_⟩
  rw [← image_entries]
  indep only [h, h₂, h₃]

namespace IsRegularSet

omit [BigMonster L κ 𝕄] [RegularUncountable κ] [IsSimpleIn L 𝕄] [SmallerThan κ A]
  [SmallerThan κ C] in
/-- Conjugates of regular types are regular. -/
theorem image (h : L.IsRegularSet κ C A) {σ : 𝕄 ≃[L] 𝕄} (hσ : σ.Fixes C) :
    L.IsRegularSet κ C (σ '' A) := by
  refine ⟨fun hs => h.not_forkIndep_self ?_, fun D hD hCD τ hτ h₁ h₂ => ?_⟩
  · simpa only [Equiv.symm_image_image] using hs.image_of_fixes forkSmall_isInvariant hσ.symm
  · -- we move everything back with `σ⁻¹`
    have hτ' : (σ.symm.comp (τ.comp σ)) '' A = σ.symm '' (τ '' (σ '' A)) := by
      rw [Equiv.image_comp, Equiv.image_comp]
    have h₃ := h.forkIndep (σ.symm '' D) inferInstance
      (hσ.symm.image_eq.symm.subset.trans (image_mono hCD)) (σ.symm.comp (τ.comp σ))
      (hσ.symm.comp (hτ.comp hσ))
      (by simpa only [Equiv.symm_image_image] using
        h₁.image_of_fixes forkSmall_isInvariant hσ.symm)
      (fun h₄ => h₂ (by
        have := h₄.image_of_fixes forkSmall_isInvariant hσ
        rwa [hτ', Equiv.image_symm_image, Equiv.image_symm_image] at this))
    have h₅ := h₃.image forkSmall_isInvariant σ
    rwa [hτ', Equiv.image_symm_image, Equiv.image_symm_image] at h₅

/-- Nonforking extensions of regular types are regular. -/
theorem of_forkIndep (h : L.IsRegularSet κ C A) (hCD : C ⊆ D) (hA : L.ForkIndep C A D) :
    L.IsRegularSet κ D A := by
  refine ⟨fun hs => h.not_forkIndep_self (by indep only [hs, hA, hCD]),
    fun D' hD' hDD' τ hτ h₁ h₂ => ?_⟩
  exact h.forkIndep D' hD' (hCD.trans hDD') τ (hτ.mono hCD) (by indep only [h₁, hA, hCD, hDD'])
    fun h₃ => h₂ (by indep only [h₃, hCD, hDD'])

/-- **Weight one.** A set with a regular type over `C` cannot depend on two sets that are
independent over `C`. -/
theorem forkIndep_or (h : L.IsRegularSet κ C A) (hBE : L.ForkIndep C B E) :
    L.ForkIndep C A B ∨ L.ForkIndep C A E := by
  by_contra! hno
  obtain ⟨hAB, hAE⟩ := hno
  -- a Morley sequence over `C ∪ B` that begins with an enumeration of `A`
  obtain ⟨x, hx, hx₀, hxE⟩ := hBE.exists_isMorleySequenceOver_cons ((↑) : A → 𝕄)
  have hxA : range (x 0) = A := by rw [hx₀, Subtype.range_coe]
  have hxi := (isMorleySequenceOver_iff.1 hx).1
  have hxC : L.IsIndiscernibleSeq C x := hxi.mono subset_union_left
  -- the sequence is not independent over `C`, because `A` depends on `B`
  have hdep : ∃ n, ¬ L.ForkIndep C (range (x n)) (entries x (Iio n)) := by
    by_contra! hind
    have h₁ := (isMorleySequenceOver_iff.2 ⟨hxC, hind⟩).forkIndep_of_isIndiscernibleSeq hxi
    exact hAB (ForkIndep.symm (h₁.mono_right
      (hxA.symm.subset.trans (range_subset_entries (mem_univ 0)))))
  -- the first member that depends on the earlier ones
  classical
  obtain ⟨n, hn, hmin⟩ : ∃ n, ¬ L.ForkIndep C (range (x n)) (entries x (Iio n)) ∧
      ∀ m < n, L.ForkIndep C (range (x m)) (entries x (Iio m)) :=
    ⟨Nat.find hdep, Nat.find_spec hdep, fun m hm => not_not.1 (Nat.find_min hdep hm)⟩
  obtain _ | k := n
  · have h₀ : HasExistenceIn L 𝕄 := inferInstance
    exact hn (by simpa using h₀.forkIndep_empty C (range (x 0)))
  -- it is independent from the earlier ones without the first one
  obtain ⟨σ, hσ, hσx⟩ := hxC.exists_fixes (J := ℕ) (e := fun i => i) (e' := fun i => i + 1)
    (by simp)
  set X := entries (fun i => x (i + 1)) (Iio k)
  have h₁ : L.ForkIndep C (range (x (k + 1))) X := by
    have := (hmin k k.lt_succ_self).image_of_fixes forkSmall_isInvariant hσ
    rwa [image_entries, ← range_comp, hσx, funext hσx] at this
  have hXE : X ⊆ entries x (Ici 1) := by
    rintro _ ⟨i, -, j, rfl⟩
    exact apply_mem_entries (Nat.le_add_left 1 i) j
  have hkE : range (x (k + 1)) ⊆ entries x (Ici 1) := range_subset_entries (Nat.le_add_left 1 k)
  have h₂ : L.ForkIndep C (range (x (k + 1))) (C ∪ X ∪ E) := by indep only [h₁, hxE, hXE, hkE]
  -- so it is independent from `A` over these members and `E`, because the type is regular
  obtain ⟨τ, hτ, hτx⟩ := hxC.conjOver 0 (k + 1)
  have hτA : τ '' A = range (x (k + 1)) := by rw [← hτx, range_comp, hxA]
  have h₃ := (h.image hτ).forkIndep (C ∪ X ∪ E) inferInstance
    (subset_union_left.trans subset_union_left) τ.symm hτ.symm (by rwa [hτA])
    (by
      rw [Equiv.symm_image_image]
      exact fun h' => hAE (h'.mono_right subset_union_right))
  rw [Equiv.symm_image_image, hτA] at h₃
  have h₄ : L.ForkIndep C (range (x (k + 1))) (A ∪ X) := by indep only [h₂, h₃]
  refine hn (h₄.mono_right ?_)
  rintro _ ⟨_ | i, hi, j, rfl⟩
  · exact .inl (hxA.subset (mem_range_self j))
  · exact .inr ⟨i, Nat.lt_of_succ_lt_succ hi, j, rfl⟩

/-- Two sets that have regular types over `C` and are dependent over `C` dominate each other. -/
theorem dominates (hB : L.IsRegularSet κ C B) (h : ¬ L.ForkIndep C A B) : L.Dominates C A B := by
  intro E hE
  refine .of_forall_finite_right fun E₀ hE₀ hfin => ?_
  have : Finite E₀ := hfin
  have hE' : L.ForkIndep C A E₀ := hE.mono_right hE₀
  exact (hB.forkIndep_or hE').resolve_left fun h' => h h'.symm

end IsRegularSet

omit [SmallerThan κ D] in
/-- Let `A` dominate `B` over `C ∪ D`, and let `A` be independent over `C ∪ D` from a set `E` that
contains `D`. Then `A ∪ E` dominates `B ∪ E` over `C`. -/
theorem Dominates.union_right (h : L.Dominates (C ∪ D) A B) (hDE : D ⊆ E)
    (hA : L.ForkIndep (C ∪ D) A E) : L.Dominates C (A ∪ E) (B ∪ E) := by
  refine fun F hF => .of_forall_finite_right fun F₀ hF₀ hfin => ?_
  have := hfin.to_subtype
  have := SmallerThan.of_subset (κ := κ) hDE
  have h₁ : L.ForkIndep C (A ∪ E) F₀ := hF.mono_right hF₀
  have h₂ : L.ForkIndep (C ∪ D) B (E ∪ F₀) := h _ (by indep only [h₁, hA, hDE])
  indep only [h₁, h₂, hDE]

/-- **One step of the exchange.** Let `bᵢ` be a finite independent family over `C` whose members
have regular types over `C`. Let `A` have a regular type over `C`, and suppose that `A` depends on
the union of all `bᵢ`, but not on the union of the `bᵢ` with `i ∈ s`. Then there is `j ∉ s` such
that the family with `A` in the place of `bⱼ` is independent, too, and the unions of the two
families dominate each other. -/
theorem IndepFam.exists_update [Finite ι] [DecidableEq ι] {b : ι → Set 𝕄}
    [∀ i, SmallerThan κ (b i)] (hb : L.IndepFam C b) (hb' : ∀ i, L.IsRegularSet κ C (b i))
    (hA : L.IsRegularSet κ C A) {s : Set ι} (hs : L.ForkIndep C A (⋃ i ∈ s, b i))
    (h : ¬ L.ForkIndep C A (⋃ i, b i)) :
    ∃ j ∉ s, L.IndepFam C (Function.update b j A) ∧
      L.Dominates C (⋃ i, b i) (⋃ i, Function.update b j A i) ∧
        L.Dominates C (⋃ i, Function.update b j A i) (⋃ i, b i) := by
  -- a largest set `t ⊇ s` of indices such that `A` does not depend on the union of its members
  obtain ⟨t, hst, ht⟩ :=
    (toFinite {t : Set ι | L.ForkIndep C A (⋃ i ∈ t, b i)}).exists_le_maximal hs
  have h₁ : L.ForkIndep C A (⋃ i ∈ t, b i) := ht.prop
  obtain ⟨j, hj⟩ : ∃ j, j ∉ t := by
    by_contra! hall
    exact h (h₁.mono_right (iUnion_subset fun i => subset_biUnion_of_mem (u := b) (hall i)))
  have h₂ : ¬ L.ForkIndep C A (b j ∪ ⋃ i ∈ t, b i) := fun h' =>
    hj (ht.le_of_ge (y := insert j t) (by rwa [mem_ofPred_eq, biUnion_insert]) (subset_insert j t)
      (mem_insert j t))
  -- over the union of these members `A` and `bⱼ` have regular types and depend on each other
  have htj : (⋃ i ∈ t, b i) ⊆ ⋃ i ∈ ({j}ᶜ : Set ι), b i :=
    biUnion_subset_biUnion_left fun i hi => ne_of_mem_of_not_mem hi hj
  have h₃ : L.ForkIndep C (b j) (⋃ i ∈ ({j}ᶜ : Set ι), b i) :=
    hb.forkIndep (s := {j}) disjoint_compl_right (by simp) subset_union_right
  have h₄ := hA.of_forkIndep subset_union_left h₁.union_base
  have h₅ := (hb' j).of_forkIndep subset_union_left (h₃.mono_right htj).union_base
  have h₆ : ¬ L.ForkIndep (C ∪ ⋃ i ∈ t, b i) A (b j) := fun h' => h₂ (by indep only [h₁, h'])
  have h₇ : L.Dominates (C ∪ ⋃ i ∈ t, b i) A (b j) := h₅.dominates h₆
  have h₈ : L.Dominates (C ∪ ⋃ i ∈ t, b i) (b j) A := h₄.dominates fun h' => h₆ h'.symm
  -- so `A` is independent from the other members, and it can take the place of `bⱼ`
  have h₉ : L.ForkIndep (C ∪ ⋃ i ∈ t, b i) (b j) (⋃ i ∈ ({j}ᶜ : Set ι), b i) := by
    indep only [h₃, htj]
  have h₁₀ := h₈ _ h₉
  have hu (B : Set 𝕄) : (⋃ i, Function.update b j B i) = B ∪ ⋃ i ∈ ({j}ᶜ : Set ι), b i := by
    rw [← biUnion_univ, ← union_compl_self {j}, biUnion_union, biUnion_singleton,
      Function.update_self]
    exact congrArg (B ∪ ·) (iUnion₂_congr fun i hi => Function.update_of_ne hi _ _)
  have hu' := hu (b j)
  rw [Function.update_eq_self] at hu'
  refine ⟨j, fun hjs => hj (hst hjs), hb.update j (by indep only [h₁, h₁₀, htj]), ?_, ?_⟩
  · rw [hu, hu']
    exact h₈.union_right htj h₉
  · rw [hu, hu']
    exact h₇.union_right htj h₁₀

/-- **Exchange.** Let `bᵢ` and `cᵢ` be two finite independent families over `C`, with the same
indices, such that all members have regular types over `C`, and let each `cᵢ` depend on the union of
the `bᵢ`. Then the two unions dominate each other. -/
theorem IndepFam.dominates_of_isRegularSet [Finite ι] {b c : ι → Set 𝕄} [∀ i, SmallerThan κ (b i)]
    [∀ i, SmallerThan κ (c i)] (hb : L.IndepFam C b) (hc : L.IndepFam C c)
    (hb' : ∀ i, L.IsRegularSet κ C (b i)) (hc' : ∀ i, L.IsRegularSet κ C (c i))
    (h : ∀ i, ¬ L.ForkIndep C (c i) (⋃ j, b j)) :
    L.Dominates C (⋃ i, b i) (⋃ i, c i) ∧ L.Dominates C (⋃ i, c i) (⋃ i, b i) := by
  classical
  -- we insert the members of the second family one after the other; `π i` is the place of `cᵢ`
  have key (s : Finset ι) : ∃ (b' : ι → Set 𝕄) (π : ι → ι), (∀ i, SmallerThan κ (b' i)) ∧
      InjOn π s ∧ (∀ i ∈ s, b' (π i) = c i) ∧ L.IndepFam C b' ∧
        (∀ i, L.IsRegularSet κ C (b' i)) ∧ L.Dominates C (⋃ i, b i) (⋃ i, b' i) ∧
          L.Dominates C (⋃ i, b' i) (⋃ i, b i) := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨b, id, inferInstance, by simp, by simp, hb, hb', fun _ h => h, fun _ h => h⟩
    | insert m s hm ih =>
      obtain ⟨b', π, hsmall, hπ, hbc, hind, hreg, h₁, h₂⟩ := ih
      -- `cₘ` is independent from the members that have been inserted
      have h₃ : L.ForkIndep C (c m) (⋃ k ∈ π '' s, b' k) := by
        rw [biUnion_image]
        refine hc.forkIndep (s := {m}) (t := s) (by simpa using hm) (by simp) ?_
        exact (iUnion₂_mono fun i hi => (hbc i hi).subset).trans subset_union_right
      have h₄ : ¬ L.ForkIndep C (c m) (⋃ k, b' k) := fun h' => h m (h₂ _ h'.symm).symm
      obtain ⟨j, hj, h₅, h₆, h₇⟩ := hind.exists_update hreg (hc' m) h₃ h₄
      have hne (i : ι) (hi : i ∈ s) : π i ≠ j := fun h' => hj ⟨i, hi, h'⟩
      have hπ' (i : ι) (hi : i ∈ s) : Function.update π m j i = π i :=
        Function.update_of_ne (ne_of_mem_of_not_mem hi hm) _ _
      refine ⟨Function.update b' j (c m), Function.update π m j, fun i => ?_, ?_, fun i hi => ?_,
        h₅, fun i => ?_, h₁.trans h₆, h₇.trans h₂⟩
      · by_cases hi : i = j
        · subst hi
          rw [Function.update_self]
          infer_instance
        · rw [Function.update_of_ne hi]
          infer_instance
      · rw [Finset.coe_insert, injOn_insert (by simpa using hm)]
        refine ⟨hπ.congr fun i hi => (hπ' i hi).symm, ?_⟩
        rintro ⟨i, hi, h'⟩
        rw [hπ' i hi, Function.update_self] at h'
        exact hne i hi h'
      · rcases Finset.mem_insert.1 hi with rfl | hi
        · rw [Function.update_self, Function.update_self]
        · rw [hπ' i hi, Function.update_of_ne (hne i hi), hbc i hi]
      · by_cases hi : i = j
        · subst hi
          rw [Function.update_self]
          exact hc' m
        · rw [Function.update_of_ne hi]
          exact hreg i
  -- at the end every place is taken by some `cᵢ`
  obtain ⟨_⟩ := nonempty_fintype ι
  obtain ⟨b', π, -, hπ, hbc, -, -, h₁, h₂⟩ := key Finset.univ
  rw [Finset.coe_univ, injOn_univ] at hπ
  have hU : (⋃ i, c i) = ⋃ i, b' i := by
    rw [← (Finite.surjective_of_injective hπ).iUnion_comp b']
    exact iUnion_congr fun i => (hbc i (Finset.mem_univ i)).symm
  rw [hU]
  exact ⟨h₁, h₂⟩

end FirstOrder.Language
