module

public import Formalized.Common.Simple.Decomposition
public import Formalized.P0112.RegularTypes

/-!
# The dichotomy in a monster model

Let `𝕄` be a monster model of a supersimple theory, let `a` be a small tuple and let `A` be a small
set. If the type of `a` over `A` has a `2`-witness, then it has an `m`-witness for every `m`.

* `FirstOrder.Language.HasWitness.exists_finset`: a witness for the type of a tuple gives one for
  the type of a finite part of the tuple.
* `FirstOrder.Language.HasWitness.of_two`: the dichotomy.
-/

@[expose] public section

universe u v w u₁

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {A : Set 𝕄} {γ : Type u₁}

/-- A witness for the type of a tuple gives one for the type of a finite part of the tuple. -/
theorem HasWitness.exists_finset {m : ℕ} {a : γ → 𝕄} (h : L.HasWitness m A a) :
    ∃ s : Finset γ, L.HasWitness m A fun k : s => a k := by
  classical
  obtain ⟨c, hc⟩ := h
  -- otherwise every finite part of the sequence is a Morley sequence
  by_contra! hno
  have hfin (s : Finset γ) (i : ℕ) : L.ForkIndep A (range fun k : s => c i k)
      (entries (fun j (k : s) => c j k) (Iio i)) := by
    by_contra hi
    refine hno s ⟨fun j k => c j k, hc.isIndiscernibleSeq.comp_right Subtype.val,
      fun j => (hc.conjOver j).comp Subtype.val, fun j hj => (hc.forkIndep j hj).mono ?_ ?_,
      fun hall => hi (hall i)⟩
    · exact range_comp_subset_range Subtype.val (c j)
    · rintro _ ⟨l, hl, k, rfl⟩
      exact .inr (apply_mem_entries hl _)
  refine hc.not_forall fun i => ?_
  -- by finite character the sequence is a Morley sequence
  refine .of_forall_finite_left fun X hX hXfin => .of_forall_finite_right fun Y hY hYfin => ?_
  obtain ⟨s, -, hs⟩ := exists_finset_subset_biUnion hXfin (u := fun k => {c i k}) (s := univ)
    fun x hx => by simpa [eq_comm] using hX hx
  obtain ⟨t, -, ht⟩ := exists_finset_subset_biUnion hYfin (s := univ)
    (u := fun k => {y | ∃ j < i, c j k = y}) fun y hy => by
      obtain ⟨j, hj, k, hk⟩ := hY hy
      exact mem_iUnion₂.2 ⟨k, mem_univ k, j, hj, hk⟩
  refine (hfin (s ∪ t) i).mono (fun x hx => ?_) fun y hy => ?_
  · obtain ⟨k, hk, rfl⟩ := mem_iUnion₂.1 (hs hx)
    exact ⟨⟨k, Finset.mem_union_left t hk⟩, rfl⟩
  · obtain ⟨k, hk, j, hj, rfl⟩ := mem_iUnion₂.1 (ht hy)
    exact .inr ⟨j, hj, ⟨k, Finset.mem_union_right s hk⟩, rfl⟩

variable {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ]

include κ

/-- **The dichotomy.** In a supersimple theory every type with a `2`-witness has an `m`-witness for
every `m`. -/
theorem HasWitness.of_two [IsSupersimpleIn L 𝕄] [SmallerThan κ A] [SmallerThan κ γ] {a : γ → 𝕄}
    (h : L.HasWitness 2 A a) (m : ℕ) : L.HasWitness m A a := by
  -- it is enough to treat a finite part of the tuple
  obtain ⟨s, hs⟩ := h.exists_finset
  refine HasWitness.of_dominates (b := fun k : s => a k) ?_
    (.of_subset (range_comp_subset_range (Subtype.val : s → γ) a))
  -- we pass to a tuple of independent realizations of regular types over a model
  obtain ⟨C, n, b, _, _, hAC, h₁, hfin, hb, hreg, h₂, h₃⟩ :=
    exists_isRegularSet_dominates (L := L) (κ := κ) (B := A) (finite_range fun k : s => a k)
  have (i : Fin n) : Finite (b i) := hfin i
  let b' : (Σ i, b i) → 𝕄 := fun p => p.2
  have hblock (i : Fin n) : b' '' (Sigma.fst ⁻¹' {i}) = b i := by
    ext y
    constructor
    · rintro ⟨⟨_, y⟩, rfl, rfl⟩
      exact y.2
    · intro hy
      exact ⟨⟨i, y, hy⟩, rfl, rfl⟩
  have hrange : range b' = ⋃ i, b i := by
    rw [range_sigma_eq_iUnion_range]
    exact iUnion_congr fun i => Subtype.range_coe
  rw [← hrange] at h₂ h₃
  rw [← hasWitness_iff_of_forkIndep hAC h₁] at hs ⊢
  exact ((hs.of_dominates h₃).of_two_of_isRegularSet Sigma.fst (by simpa only [hblock])
    (by simpa only [hblock]) m).of_dominates h₂

end FirstOrder.Language
