module

public import Formalized.P0112.Array

/-!
# Independent realizations of regular types

Let `b₁, …, bₙ` be independent over a small model `C`, and let all types of the `bᵢ` over `C` be
regular. We show that the type of `b₁ … bₙ` has `m`-witnesses for all `m` if it has a `2`-witness.

* `FirstOrder.Language.hasWitness_succ_of_points`: the case that all `bᵢ` realize the same regular
  type. An `m`-witness with `m ≥ 2` gives an `(m + 1)`-witness.
* `FirstOrder.Language.IsWitness.exists_link`: if a witness for the type of `b₁ … bₙ` becomes a
  Morley sequence whenever a block is left out, then two different blocks `bᵢ` and `bⱼ` are always
  *linked*. This means that there is a set `M ⊇ C` such that `bᵢ` and `bⱼ` are independent from `M`
  over `C`, but not from each other over `M`.
* `FirstOrder.Language.IndepFam.exists_dominates_of_links`: let `b₁, …, bₙ` all be linked to one set
  `A` with a regular type. Then `b₁ … bₙ` and `n` independent copies of `A` dominate each other over
  a larger base.
* `FirstOrder.Language.exists_points`: in the general case a minimal part of the tuple that has a
  `2`-witness can be replaced by a tuple of realizations of one regular type.
* `FirstOrder.Language.HasWitness.of_two_of_isRegularSet`: the theorem.
-/

@[expose] public section

universe u v w u₁ u₂

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {C : Set 𝕄} {ρ : Type u₁}
  {x₀ : ρ → 𝕄} {γ : Type u₁} {ι σ : Type u₂} {m : ℕ}

/-- **A minimal part of a witness.** Let the coordinates of the tuple `b` be divided into finitely
many blocks, by a map `π` to the finite set `ι`. If `c` is an `m`-witness for the type of `b`, then
there is a nonempty set `S` of blocks such that the coordinates in these blocks form an `m`-witness,
and a Morley sequence if any of the blocks are left out. -/
theorem IsWitness.exists_minimal [Finite ι] {b : γ → 𝕄} {c : ℕ → γ → 𝕄} (hc : L.IsWitness m C b c)
    (π : γ → ι) : ∃ S : Set ι, S.Nonempty ∧
      L.IsWitness m C (fun p : π ⁻¹' S => b p) (fun i (p : π ⁻¹' S) => c i p) ∧
        ∀ S' ⊂ S, L.IsMorleySequenceOver C fun i (p : π ⁻¹' S') => c i p := by
  -- a minimal set of blocks on which the sequence is not a Morley sequence
  obtain ⟨S, hS, hmin⟩ := (wellFounded_lt (α := Set ι)).has_min
    {S | ¬ L.IsMorleySequenceOver C fun i (p : π ⁻¹' S) => c i p} ⟨Set.univ, fun h => by
      refine hc.not_forall (isMorleySequenceOver_iff.1 (h.comp_right
        (fun k : γ => (⟨k, mem_univ _⟩ : π ⁻¹' Set.univ)))).2⟩
  have hind : L.IsIndiscernibleSeq C fun i (p : π ⁻¹' S) => c i p :=
    hc.isIndiscernibleSeq.comp_right Subtype.val
  have hrange (i : ℕ) : range (fun p : π ⁻¹' S => c i p) ⊆ range (c i) :=
    range_comp_subset_range Subtype.val (c i)
  refine ⟨S, ?_, ⟨hind, fun i => (hc.conjOver i).comp Subtype.val, fun i hi => ?_, fun h => ?_⟩,
    fun S' hS' => not_not.1 fun h => hmin S' h hS'⟩
  · by_contra hempty
    obtain rfl := not_nonempty_iff_eq_empty.1 hempty
    refine hS (isMorleySequenceOver_iff.2 ⟨hind, fun i => forkIndep_of_subset ?_ _⟩)
    rintro _ ⟨p, rfl⟩
    exact p.2.elim
  · refine (hc.forkIndep i hi).mono (hrange i) (Subset.trans ?_ subset_union_right)
    rintro _ ⟨j, hj, p, rfl⟩
    exact ⟨j, hj, p, rfl⟩
  · exact hS (isMorleySequenceOver_iff.2 ⟨hind, h⟩)

variable {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ] [IsSimpleIn L 𝕄]
  [SmallerThan κ C] [SmallerThan κ ρ] [SmallerThan κ γ] [Finite ι] [Finite σ]

include κ

/-- **One regular type.** Let `b` be a tuple of realizations of one regular type over a small model
`C` that are independent over `C`. If the type of `b` has an `m`-witness for some `m ≥ 2`, then it
has an `(m + 1)`-witness. -/
theorem hasWitness_succ_of_points [IsModelSet L C] (h₀ : L.IsRegularSet κ C (range x₀))
    {b : σ × ρ → 𝕄} (hx : ∀ s, L.ConjOver C x₀ fun r => b (s, r))
    (hfree : L.IndepFam C fun s => range fun r => b (s, r)) (hm : 2 ≤ m)
    (h : L.HasWitness m C b) : L.HasWitness (m + 1) C b := by
  classical
  obtain ⟨c, hc⟩ := h
  -- a minimal set `S` of coordinates on which the sequence is not a Morley sequence
  obtain ⟨S, ⟨z₀, hz₀⟩, hcS, hmin⟩ := hc.exists_minimal Prod.fst
  let d (i : ℕ) (p : S × ρ) : 𝕄 := c i (p.1, p.2)
  let P : Set (σ × ρ) := Prod.fst ⁻¹' S
  let f (p : S × ρ) : P := ⟨(p.1, p.2), p.1.2⟩
  have hrange (i : ℕ) : range (d i) = range fun p : P => c i p := by
    refine Subset.antisymm (range_comp_subset_range f fun p : P => c i p) ?_
    rintro _ ⟨p, rfl⟩
    exact ⟨(⟨p.1.1, p.2⟩, p.1.2), rfl⟩
  have hentries (s : Set ℕ) : entries d s = entries (fun i (p : P) => c i p) s := by
    simp only [entries_eq_biUnion, hrange]
  have hb : L.ConjOver C b (c 0) := hc.conjOver 0
  -- it is enough to find a witness for the coordinates in `S`
  suffices h : L.HasWitness (m + 1) C (d 0) by
    refine (h.of_conjOver (a' := fun p : S × ρ => b (p.1, p.2))
      (hb.symm.comp fun p : S × ρ => ((p.1 : σ), p.2))).of_dominates (.of_subset ?_)
    exact range_comp_subset_range (fun p : S × ρ => ((p.1 : σ), p.2)) b
  by_cases hk : L.ForkIndep C (range (d m)) (entries d (Iio m))
  · -- the sequence itself is a better witness
    refine ⟨d, hc.isIndiscernibleSeq.comp_right fun p : S × ρ => ((p.1 : σ), p.2),
      fun i => (hb.symm.trans (hc.conjOver i)).comp fun p : S × ρ => ((p.1 : σ), p.2),
      fun i hi => ?_, fun h => hcS.not_forall fun i => ?_⟩
    · obtain hi | rfl := Nat.lt_succ_iff_lt_or_eq.1 hi
      · rw [hrange, hentries]
        exact hcS.forkIndep i hi
      · exact hk
    · rw [← hrange, ← hentries]
      exact h i
  · -- the sequence consists of points on the graph of a function with `m` degrees of freedom
    obtain ⟨G, hG⟩ := exists_graphData (κ := κ) (z₀ := (⟨z₀, hz₀⟩ : S)) (k := m) h₀ (c := d)
      (hc.isIndiscernibleSeq.comp_right fun p : S × ρ => ((p.1 : σ), p.2))
      (fun s => (hx s).trans (hb.comp fun r => ((s : σ), r))) (by
        obtain ⟨ν, hν, hνb⟩ := hb
        have := (hfree.comp_injective (Subtype.val_injective (p := (· ∈ S)))).image hν
        simp only [← range_comp] at this
        convert this using 3 with s
        exact funext fun r => (congr_fun hνb ((s : σ), r)).symm)
      (fun i hi => by rw [hrange, hentries]; exact hcS.forkIndep i hi) hk
      ((hmin (S \ {z₀}) (sdiff_singleton_ssubset.2 hz₀)).comp_right
        fun p : {s : S // s ≠ ⟨z₀, hz₀⟩} × ρ => (⟨((p.1 : S), p.2), p.1.1.2, fun h =>
          p.1.2 (Subtype.ext h)⟩ : Prod.fst ⁻¹' (S \ {z₀})))
      fun ⟨s, hs⟩ => (hmin {z₀} ⟨singleton_subset_iff.2 hz₀, fun h =>
          hs (Subtype.ext (h s.2))⟩).comp_right
        fun r => (⟨(z₀, r), rfl⟩ : Prod.fst ⁻¹' ({z₀} : Set σ))
    obtain ⟨D⟩ := G.exists_columns
    exact ((D.hasWitness h₀).of_le (by omega)).of_conjOver hG.symm

omit [Finite ι] in
/-- **Links.** Let `b` consist of blocks that are independent over `C`, and let `c` be a witness for
the type of `b`. Suppose that `c` becomes a Morley sequence if the block with index `i` is left out,
and also if the block with index `j ≠ i` is left out. Then there is a small set `M ⊇ C` such that
these two blocks of `b` are independent from `M` over `C`, but not from each other over `M`. -/
theorem IsWitness.exists_link {b : γ → 𝕄} {π : γ → ι} (hb : L.IndepFam C fun i => b '' (π ⁻¹' {i}))
    {c : ℕ → γ → 𝕄} (hc : L.IsWitness m C b c) {i j : ι} (hij : i ≠ j)
    (hi : L.IsMorleySequenceOver C fun n (p : π ⁻¹' {i}ᶜ) => c n p)
    (hj : L.IsMorleySequenceOver C fun n (p : π ⁻¹' {j}ᶜ) => c n p) :
    ∃ M : Set 𝕄, SmallerThan κ M ∧ C ⊆ M ∧ L.ForkIndep C (b '' (π ⁻¹' {i})) M ∧
      L.ForkIndep C (b '' (π ⁻¹' {j})) M ∧
        ¬ L.ForkIndep M (b '' (π ⁻¹' {i})) (b '' (π ⁻¹' {j})) := by
  -- a sequence of length `ω + ω` with `c` as second half, moved such that `b` is the first member
  -- of the second half
  obtain ⟨e, he, σ, hσ, hσe, rfl⟩ : ∃ e : ℕ ⊕ₗ ℕ → γ → 𝕄, L.IsIndiscernibleSeq C e ∧
      ∃ σ : 𝕄 ≃[L] 𝕄, σ.Fixes C ∧ (∀ n, σ ∘ e (Sum.inrₗ n) = c n) ∧ e (Sum.inrₗ 0) = b := by
    obtain ⟨e, he, hec⟩ := hc.isIndiscernibleSeq.exists_continuation_left (κ := κ)
    obtain ⟨σ, hσ, hσb⟩ := hc.conjOver 0
    have := he.image σ.symm
    rw [hσ.symm.image_eq] at this
    refine ⟨_, this, σ, hσ, fun n => ?_, ?_⟩
    · rw [hec]
      exact funext fun k => σ.apply_symm_apply (c n k)
    · rw [hec, ← hσb]
      exact funext fun k => σ.symm_apply_apply (b k)
  set b := e (Sum.inrₗ 0)
  set B := firstHalf C e
  have hCB : C ⊆ B := subset_union_left
  -- a part of the coordinates of `c` gives a Morley sequence if and only if this part of `b` is
  -- independent from the first half
  have key {δ : Type u₁} [SmallerThan κ δ] (g : δ → γ) :
      L.IsMorleySequenceOver C (fun n => c n ∘ g) ↔ L.ForkIndep C (range (b ∘ g)) B := by
    rw [← he.isMorleySequenceOver_inr_iff g]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · convert h.image_of_fixes hσ.symm using 2 with n
      rw [← hσe]
      exact funext fun k => (σ.symm_apply_apply _).symm
    · convert h.image_of_fixes hσ using 2 with n
      rw [← hσe]
      rfl
  have hbB : ¬ L.ForkIndep C (range b) B := fun h =>
    hc.not_forall (isMorleySequenceOver_iff.1 ((key id).2 h)).2
  have key' {S : Set ι} (h : L.IsMorleySequenceOver C fun n (p : π ⁻¹' S) => c n p) :
      L.ForkIndep C (b '' (π ⁻¹' S)) B := by
    have := (key (Subtype.val : π ⁻¹' S → γ)).1 h
    rwa [range_comp, Subtype.range_coe] at this
  -- the two blocks, and the union `R` of all other blocks
  let R : Set 𝕄 := b '' (π ⁻¹' {i, j}ᶜ)
  have hsub {S S' : Set ι} (h : S ⊆ S') : b '' (π ⁻¹' S) ⊆ b '' (π ⁻¹' S') :=
    image_mono (preimage_mono h)
  have hind (l : ι) (hl : l ∉ ({i, j}ᶜ : Set ι)) : L.ForkIndep C (b '' (π ⁻¹' {l})) R := by
    refine hb.forkIndep (s := {l}) (t := {i, j}ᶜ) (by simpa using hl) (by simp) ?_
    rintro _ ⟨p, hp, rfl⟩
    exact .inr (mem_biUnion hp ⟨p, rfl, rfl⟩)
  have h₁ : L.ForkIndep C (b '' (π ⁻¹' {i}) ∪ R) B := (key' hj).mono_left <|
    union_subset (hsub (by simpa using hij.symm)) (hsub (by simp))
  have h₂ : L.ForkIndep C (b '' (π ⁻¹' {j}) ∪ R) B := (key' hi).mono_left <|
    union_subset (hsub (by simpa using hij)) (hsub (by simp))
  have h₃ := hind i (by simp)
  have h₄ := hind j (by simp)
  refine ⟨B ∪ R, inferInstance, hCB.trans subset_union_left, by indep only [h₁, h₃],
    by indep only [h₂, h₄], fun h => hbB ?_⟩
  have h₅ : L.ForkIndep C (b '' (π ⁻¹' {i}) ∪ (b '' (π ⁻¹' {j}) ∪ R)) B := by
    indep only [h, h₁, h₂, h₃, hCB]
  refine h₅.mono_left ?_
  rintro _ ⟨p, rfl⟩
  by_cases hpi : π p = i
  · exact .inl ⟨p, hpi, rfl⟩
  by_cases hpj : π p = j
  · exact .inr (.inl ⟨p, hpj, rfl⟩)
  · exact .inr (.inr ⟨p, by simp [hpi, hpj], rfl⟩)

/-- **Copies of one regular type.** Let `uᵢ` be finitely many sets that are independent over `C`,
and let `A` be another set, such that all these sets have regular types over `C`. Suppose that there
are sets `Mᵢ ⊇ C` such that `uᵢ` and `A` are independent from `Mᵢ` over `C`, but not from each other
over `Mᵢ`. Then there are automorphisms `σᵢ` over `C` and a small set `D ⊇ C` such that the copies
`σᵢ(A)` of `A` are independent over `C`, the union of the `uᵢ` and the union of the copies are
independent from `D` over `C`, and these two unions dominate each other over `D`. -/
theorem IndepFam.exists_dominates_of_links {u M : ι → Set 𝕄} {A : Set 𝕄}
    [∀ i, SmallerThan κ (u i)] [∀ i, SmallerThan κ (M i)] [SmallerThan κ A] (hu : L.IndepFam C u)
    (hreg : ∀ i, L.IsRegularSet κ C (u i)) (hA : L.IsRegularSet κ C A) (hM : ∀ i, C ⊆ M i)
    (h₁ : ∀ i, L.ForkIndep C (u i) (M i)) (h₂ : ∀ i, L.ForkIndep C A (M i))
    (h₃ : ∀ i, ¬ L.ForkIndep (M i) (u i) A) :
    ∃ (σ : ι → 𝕄 ≃[L] 𝕄) (D : Set 𝕄), (∀ i, (σ i).Fixes C) ∧ (L.IndepFam C fun i => σ i '' A) ∧
      SmallerThan κ D ∧ C ⊆ D ∧
      L.ForkIndep C (⋃ i, u i) D ∧ L.ForkIndep C (⋃ i, σ i '' A) D ∧
      L.Dominates D (⋃ i, u i) (⋃ i, σ i '' A) ∧ L.Dominates D (⋃ i, σ i '' A) (⋃ i, u i) := by
  -- copies of `A` and `Mᵢ` that are attached to the sets `uᵢ`
  obtain ⟨σ, hσ, h⟩ := exists_attached (L := L) (κ := κ) (C := C) (W := ⋃ i, u i) (u := u)
    (v := fun i => A ∪ M i) (subset_iUnion u)
  have hσC (i : ι) : (σ i).Fixes C := (hσ i).mono subset_union_left
  have hσu (i : ι) : σ i '' u i = u i := (hσ i).image_eq_of_subset subset_union_right
  let v (i : ι) : Set 𝕄 := σ i '' A
  let N (i : ι) : Set 𝕄 := σ i '' M i
  have hN (i : ι) : C ⊆ N i := (hσC i).image_eq.symm.subset.trans (image_mono (hM i))
  have hfam : L.IndepFam C fun i => u i ∪ (v i ∪ N i) := by
    have := hu.attach (v := fun i => σ i '' (A ∪ M i)) fun i => (h i).mono_right <|
      iUnion₂_subset fun j hj => union_subset ((subset_iUnion u j).trans subset_union_left) <|
        (subset_biUnion_of_mem (u := fun j => σ j '' (A ∪ M j)) hj).trans subset_union_right
    simpa only [image_union] using this
  have hfam' : L.IndepFam C v := hfam.mono fun i => subset_union_left.trans subset_union_right
  -- the two unions are independent from the union `D` of the sets `Nᵢ`
  let D : Set 𝕄 := C ∪ ⋃ i, N i
  have hCD : C ⊆ D := subset_union_left
  have hD : L.ForkIndep C (⋃ i, u i) D := by
    refine IndepOf.union_base (halves (hfam.mono fun i =>
      union_subset_union_right _ subset_union_right) fun i => ?_)
    simpa only [hσu] using (h₁ i).image_of_fixes forkSmall_isInvariant (hσC i)
  have hD' : L.ForkIndep C (⋃ i, v i) D :=
    IndepOf.union_base <| (hfam.mono fun i => subset_union_right).halves fun i =>
      (h₂ i).image_of_fixes forkSmall_isInvariant (hσC i)
  -- over `D` each `uᵢ` still depends on the copy `σᵢ(A)`
  have hdep (i : ι) : ¬ L.ForkIndep D (u i) (v i) := fun h₄ => by
    refine h₃ i ?_
    have h₅ : L.ForkIndep C (u i ∪ (v i ∪ N i)) (⋃ j ∈ ({i}ᶜ : Set ι), N j) :=
      hfam.forkIndep (s := {i}) disjoint_compl_right (by simp) <|
        (iUnion₂_mono fun j _ => subset_union_right.trans subset_union_right).trans
          subset_union_right
    have h₆ : D = N i ∪ ⋃ j ∈ ({i}ᶜ : Set ι), N j := by
      rw [← biUnion_insert, insert_eq, union_compl_self, biUnion_univ]
      exact union_eq_right.2 ((hN i).trans (subset_iUnion N i))
    have hNi := hN i
    rw [h₆] at h₄
    have h₇ : L.ForkIndep (N i) (u i) (v i) := by indep only [h₄, h₅, hNi]
    have := h₇.image forkSmall_isInvariant (σ i).symm
    rw [← hσu i] at this
    simpa only [N, v, Equiv.symm_image_image] using this
  have hreg₁ (i : ι) : L.IsRegularSet κ D (u i) :=
    (hreg i).of_forkIndep hCD (hD.mono_left (subset_iUnion u i))
  have hreg₂ (i : ι) : L.IsRegularSet κ D (v i) :=
    (hA.image (hσC i)).of_forkIndep hCD (hD'.mono_left (subset_iUnion v i))
  have hfam₁ : L.IndepFam D u := hu.ascend (hD.mono_right subset_union_right)
  have hfam₂ : L.IndepFam D v := hfam'.ascend (hD'.mono_right subset_union_right)
  exact ⟨σ, D, hσC, hfam', inferInstance, hCD, hD, hD',
    (hfam₁.dominates fun i => (hreg₂ i).dominates (hdep i)).2,
    (hfam₂.dominates fun i => (hreg₁ i).dominates fun h => hdep i h.symm).2⟩

/-- **Reduction to one regular type.** Let `b` consist of finitely many blocks that are independent
over `C` and have regular types over `C`. Let `c` be a witness for the type of `b` that becomes a
Morley sequence if any of the blocks are left out. Then there are a tuple `b'` of independent
realizations of one regular type over `C` and a small set `D ⊇ C` that is independent from `b` and
from `b'` over `C` such that `b` and `b'` dominate each other over `D`. -/
theorem exists_points {b : γ → 𝕄} {π : γ → ι} [Nonempty ι]
    (hb : L.IndepFam C fun i => b '' (π ⁻¹' {i}))
    (hreg : ∀ i, L.IsRegularSet κ C (b '' (π ⁻¹' {i}))) {c : ℕ → γ → 𝕄} (hc : L.IsWitness m C b c)
    (hmin : ∀ S : Set ι, S ≠ Set.univ → L.IsMorleySequenceOver C fun i (p : π ⁻¹' S) => c i p) :
    ∃ (i₀ : ι) (b' : ι × (π ⁻¹' {i₀}) → 𝕄) (D : Set 𝕄),
      (∀ i, L.ConjOver C (fun r : π ⁻¹' {i₀} => b r) fun r => b' (i, r)) ∧
      (L.IndepFam C fun i => range fun r => b' (i, r)) ∧ SmallerThan κ D ∧ C ⊆ D ∧
      L.ForkIndep C (range b) D ∧ L.ForkIndep C (range b') D ∧
      L.Dominates D (range b) (range b') ∧ L.Dominates D (range b') (range b) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let u (i : ι) : Set 𝕄 := b '' (π ⁻¹' {i})
  -- each block is linked to the block with index `i₀`; for `i₀` itself the base `C` is enough
  have hlink (i : ι) : ∃ M : Set 𝕄, SmallerThan κ M ∧ C ⊆ M ∧ L.ForkIndep C (u i) M ∧
      L.ForkIndep C (u i₀) M ∧ ¬ L.ForkIndep M (u i) (u i₀) := by
    by_cases hi : i = i₀
    · subst hi
      have h : L.ForkIndep C C (u i) := forkIndep_of_subset Subset.rfl _
      exact ⟨C, inferInstance, Subset.rfl, h.symm, h.symm, (hreg i).not_forkIndep_self⟩
    · exact hc.exists_link hb hi (hmin _ (by simp)) (hmin _ (by simp))
  choose M hMs hCM h₁ h₂ h₃ using hlink
  obtain ⟨σ, D, hσ, hfam, hDs, hCD, hD⟩ :=
    hb.exists_dominates_of_links hreg (hreg i₀) hCM h₁ h₂ h₃
  let b' (p : ι × (π ⁻¹' {i₀})) : 𝕄 := σ p.1 (b p.2)
  have hu : ⋃ i, b '' (π ⁻¹' {i}) = range b := by
    rw [← image_iUnion, ← preimage_iUnion, iUnion_of_singleton, preimage_univ, image_univ]
  have hb' (i : ι) : σ i '' (b '' (π ⁻¹' {i₀})) = range fun r => b' (i, r) := by
    rw [image_eq_range b, ← range_comp]
    rfl
  have hub' : ⋃ i, range (fun r => b' (i, r)) = range b' := by
    ext x
    simp only [mem_range, Prod.exists, mem_iUnion]
  simp only [hb', hub', hu] at hfam hD
  exact ⟨i₀, b', D, fun i => ⟨σ i, hσ i, rfl⟩, hfam, hDs, hCD, hD⟩

/-- **Theorem 1.6 over a model.** Let `b` consist of finitely many blocks that are independent over
the small model `C` and have regular types over `C`. If the type of `b` over `C` has a `2`-witness,
then it has an `m`-witness for every `m`. -/
theorem HasWitness.of_two_of_isRegularSet [IsModelSet L C] {b : γ → 𝕄} (π : γ → ι)
    (hb : L.IndepFam C fun i => b '' (π ⁻¹' {i}))
    (hreg : ∀ i, L.IsRegularSet κ C (b '' (π ⁻¹' {i}))) (h : L.HasWitness 2 C b) (m : ℕ) :
    L.HasWitness m C b := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨S, hS, hcS, hmin⟩ := hc.exists_minimal π
  have := hS.to_subtype
  -- the part of the tuple that belongs to `S`, and its blocks
  let πS : π ⁻¹' S → S := fun p => ⟨π p, p.2⟩
  have hblock (i : S) : (fun p : π ⁻¹' S => b p) '' (πS ⁻¹' {i}) = b '' (π ⁻¹' {i.1}) := by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, congrArg Subtype.val hp, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨k, by simp_all⟩, Subtype.ext hk, rfl⟩
  obtain ⟨i₀, b', D, hb', hfree, hD, hCD, h₁, h₂, h₃, h₄⟩ := exists_points (κ := κ) (π := πS)
    (by simpa only [hblock] using hb.comp_injective Subtype.val_injective)
    (by simpa only [hblock] using fun i : S => hreg i) hcS fun S' hS' => by
      refine (hmin (Subtype.val '' S') ⟨?_, fun h => hS' ?_⟩).comp_right
        (fun p : πS ⁻¹' S' => (⟨p.1.1, ⟨πS p.1, p.2, rfl⟩⟩ : π ⁻¹' (Subtype.val '' S')))
      · rintro _ ⟨i, -, rfl⟩
        exact i.2
      · refine eq_univ_of_forall fun i => ?_
        obtain ⟨j, hj, hji⟩ := h i.2
        rwa [Subtype.ext hji] at hj
  -- both tuples have the same witnesses
  have key (n : ℕ) : L.HasWitness n C (fun p : π ⁻¹' S => b p) ↔ L.HasWitness n C b' := by
    rw [← hasWitness_iff_of_forkIndep hCD h₁, ← hasWitness_iff_of_forkIndep hCD h₂]
    exact ⟨fun h => h.of_dominates h₄, fun h => h.of_dominates h₃⟩
  have hreg₀ : L.IsRegularSet κ C (range fun r : πS ⁻¹' {i₀} => b r) := by
    convert hreg i₀ using 1
    rw [← hblock i₀, image_eq_range]
  have hall (n : ℕ) (hn : 2 ≤ n) : L.HasWitness n C b' := by
    induction n, hn using Nat.le_induction with
    | base => exact (key 2).1 ⟨_, hcS⟩
    | succ n hn ih => exact hasWitness_succ_of_points hreg₀ hb' hfree hn ih
  refine HasWitness.of_dominates ((key m).2 ((hall _ (le_max_left 2 m)).of_le (le_max_right 2 m)))
    (.of_subset ?_)
  exact range_comp_subset_range (Subtype.val : π ⁻¹' S → γ) b

end FirstOrder.Language
