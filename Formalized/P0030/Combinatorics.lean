module

public import Formalized.P0033
public import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# P0030: finite supports along a linear order

Let `I` be a set, and let `J` be a linear order. For all `i` in `I` and `h` in `J` let a finite
subset `F i h` of `I` be given, and for all `i` and `j` in `I` an element `c i j` of `J`. Suppose
that for all `i ≠ j` and all `h ≤ c i j` the element `j` belongs to `F i h`, or `i` belongs to
`F j h`.

* `P0030.exists_mem_support`: let `D` be an uncountable subset of `I`, and let `k` be an element of
  `I` that is not in `D`. Then there are `i`, `j` and `j' ≠ j` in `D` such that `k` belongs to
  `F i (c j j')`.
* `P0030.exists_notMem_supports`: hence the cardinality of `I` is at most `ℵ₁`.

If the sets `F i h` do not depend on `h`, then `I` must be countable
(`P0033.exists_notMem_of_uncountable`). Here `h` depends on `i` and `j`.

**The proof of the first theorem.** Let `J₀` be the set of all `c j j'` with `j ≠ j'` in `D`, and
suppose that `k` does not belong to `F i h`, for all `i` in `D` and `h` in `J₀`. For `h` in `J₀` let
`E h` be the set of all `i` in `D` with `h ≤ c i k`. Then `E h` is contained in `F k h`, and so it
is finite. The sets `E h` are linearly ordered by inclusion, so their union is countable
(`P0030.countable_iUnion_of_total`). Hence there is `i` in `D` such that `c i k` is smaller than all
elements of `J₀`. But then for `h = c i k` and all `j ≠ j'` in `D` the element `j'` belongs to
`F j h`, or `j` belongs to `F j' h`. This is impossible, because `D` is uncountable.

**The proof of the second theorem.** If the cardinality of `I` is at least `ℵ₂`, then there are a
subset `D` of cardinality `ℵ₁` and an element `k` that belongs neither to `D` nor to one of the sets
`F i (c j j')` with `i`, `j` and `j'` in `D`.
-/

@[expose] public section

open Set Cardinal

namespace P0030

/-- A family of finite sets that is linearly ordered by inclusion has a countable union. -/
theorem countable_iUnion_of_total {ι I : Type*} {f : ι → Set I} (hf : ∀ i, (f i).Finite)
    (h : ∀ i j, f i ⊆ f j ∨ f j ⊆ f i) : (⋃ i, f i).Countable := by
  have h1 : (range f).Countable := by
    refine (mapsTo_univ ncard _).countable_of_injOn ?_ (to_countable _)
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    obtain h | h := h i j
    · exact eq_of_subset_of_ncard_le h hij.ge (hf j)
    · exact (eq_of_subset_of_ncard_le h hij.le (hf i)).symm
  rw [← sUnion_range]
  refine h1.sUnion ?_
  rintro _ ⟨i, rfl⟩
  exact (hf i).countable

/-- **Finite supports along a linear order.** Let `J` be a linear order, and let `D` be an
uncountable subset of `I` that does not contain `k`. Let the sets `F i h` be finite, and suppose
that `j` is in `F i h` or `i` is in `F j h` for all `i ≠ j` and all `h ≤ c i j`. Then there are `i`,
`j` and `j' ≠ j` in `D` such that `k` is in `F i (c j j')`. -/
theorem exists_mem_support {I J : Type*} [LinearOrder J] {D : Set I} (hD : ¬ D.Countable) {k : I}
    (hk : k ∉ D) {F : I → J → Finset I} {c : I → I → J}
    (hc : ∀ i j, i ≠ j → ∀ h ≤ c i j, j ∈ F i h ∨ i ∈ F j h) :
    ∃ i ∈ D, ∃ j ∈ D, ∃ j' ∈ D, j ≠ j' ∧ k ∈ F i (c j j') := by
  classical
  by_contra! hcon
  let J₀ : Set J := {h | ∃ j ∈ D, ∃ j' ∈ D, j ≠ j' ∧ c j j' = h}
  let E (h : J₀) : Set I := {i | i ∈ D ∧ h ≤ c i k}
  have hE (h : J₀) : (E h).Finite := by
    obtain ⟨_, j, hj, j', hj', hne, rfl⟩ := h
    exact (F k (c j j')).finite_toSet.subset fun i hi =>
      (hc i k (fun h => hk (h ▸ hi.1)) _ hi.2).resolve_left (hcon i hi.1 j hj j' hj' hne)
  have hE' : (⋃ h, E h).Countable := countable_iUnion_of_total hE fun h h' =>
    (le_total h.1 h'.1).symm.imp (fun h1 _ hi => ⟨hi.1, h1.trans hi.2⟩)
      fun h1 _ hi => ⟨hi.1, h1.trans hi.2⟩
  obtain ⟨i, hi, hi'⟩ : ∃ i ∈ D, i ∉ ⋃ h, E h := by
    by_contra! h
    exact hD (hE'.mono h)
  have hle (h : J₀) : c i k ≤ h := le_of_not_ge fun h1 => hi' (mem_iUnion.2 ⟨h, hi, h1⟩)
  have : Uncountable D := ⟨fun h => hD (countable_coe_iff.1 h)⟩
  obtain ⟨j, j', hne, h1, h2⟩ := P0033.exists_notMem_of_uncountable fun j : D =>
    (F j (c i k)).subtype (· ∈ D)
  have hne : (j : I) ≠ j' := fun h => hne (Subtype.ext h)
  obtain h | h := hc j j' hne _ (hle ⟨_, j, j.2, j', j'.2, hne, rfl⟩)
  · exact h1 (Finset.mem_subtype.2 h)
  · exact h2 (Finset.mem_subtype.2 h)

/-- **Finite supports and `ℵ₂`.** Let `#I ≥ ℵ₂`, let `J` be a linear order, and let the sets `F i h`
be finite. Then there are `i ≠ j` and `h ≤ c i j` such that `j` is not in `F i h` and `i` is not in
`F j h`. -/
theorem exists_notMem_supports {I : Type} {J : Type*} [LinearOrder J] (hI : ℵ_ 2 ≤ #I)
    (F : I → J → Finset I) (c : I → I → J) :
    ∃ i j, i ≠ j ∧ ∃ h ≤ c i j, j ∉ F i h ∧ i ∉ F j h := by
  by_contra! hF
  obtain ⟨D, hD⟩ : ∃ D : Set I, #D = ℵ₁ :=
    le_mk_iff_exists_set.1 ((aleph_le_aleph.2 one_le_two).trans hI)
  -- an element that is not in `D` and not in the supports that belong to `D`
  obtain ⟨k, hk⟩ : ∃ k, ∀ p : D × D × D, k ∉ insert p.1.1 (F p.1 (c p.2.1 p.2.2) : Set I) := by
    by_contra! h
    have h1 : #I ≤ ℵ₁ := by
      rw [← mk_univ, ← iUnion_eq_univ_iff.2 h]
      refine (mk_iUnion_le _).trans (mul_le_of_le (aleph0_le_aleph 1) ?_ (ciSup_le' fun p => ?_))
      · simp [hD]
      · exact ((F p.1 _).countable_toSet.insert _).le_aleph0.trans (aleph0_le_aleph 1)
    exact absurd (hI.trans h1) (not_le.2 (aleph_lt_aleph.2 one_lt_two))
  have hD' : ¬ D.Countable := fun h =>
    absurd (hD ▸ h.le_aleph0) (not_le.2 aleph0_lt_aleph_one)
  obtain ⟨i, hi, j, hj, j', hj', -, h⟩ := exists_mem_support hD'
    (fun h => hk ⟨⟨k, h⟩, ⟨k, h⟩, ⟨k, h⟩⟩ (.inl rfl))
    (fun i j hij h hh => or_iff_not_imp_left.2 (hF i j hij h hh))
  exact hk ⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨j', hj'⟩⟩ (.inr h)

end P0030
