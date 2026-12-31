module

public import Formalized.Common.NSOP1.Basic
import Mathlib.Data.Set.Finite.Range

/-!
# The entries of a family of tuples

Let `a i`, for `i` in some set `I` of indices, be a family of tuples of elements of `𝕄`.

* `FirstOrder.Language.entries a s`: the set of all elements that occur in the tuples `a i` for
  `i ∈ s`. If there are few indices and the tuples are small, then this set is small
  (`FirstOrder.Language.SmallerThan.entries`).
* `FirstOrder.Language.entries_univ`, `FirstOrder.Language.range_prod_eq_entries`: this set is the
  range of the family, regarded as one tuple with a pair of indices.
* `FirstOrder.Language.entries_Iio_succ`, `FirstOrder.Language.entries_univ_eq_iUnion`: the entries
  of the first members of a sequence.
* `FirstOrder.Language.exists_sumElim_comp_eq`: if all entries of a tuple `c` belong to `A` or to
  the tuple `b`, then `c` is given by a map into the variables for `A` and `b`.
-/

@[expose] public section

universe u v w u₁ u₃

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {κ : Cardinal.{w}} {𝕄 : Type w} [L.Structure 𝕄]

section Entries

variable {I : Type u₃} {γ : Type u₁}

/-- The set of all **entries** of the tuples `a i` for `i ∈ s`. -/
def entries (a : I → γ → 𝕄) (s : Set I) : Set 𝕄 := {x | ∃ i ∈ s, ∃ k, a i k = x}

variable {a a' : I → γ → 𝕄} {s t : Set I} {i : I}

theorem mem_entries {x : 𝕄} : x ∈ entries a s ↔ ∃ i ∈ s, ∃ k, a i k = x := Iff.rfl

theorem apply_mem_entries (hi : i ∈ s) (k : γ) : a i k ∈ entries a s := ⟨i, hi, k, rfl⟩

theorem range_subset_entries (hi : i ∈ s) : range (a i) ⊆ entries a s := by
  rintro _ ⟨k, rfl⟩
  exact apply_mem_entries hi k

theorem entries_mono (h : s ⊆ t) : entries a s ⊆ entries a t := fun _ ⟨i, hi, k, hk⟩ =>
  ⟨i, h hi, k, hk⟩

/-- The entries only depend on the members with indices from the given set. -/
theorem entries_congr (h : ∀ i ∈ s, a i = a' i) : entries a s = entries a' s :=
  ext fun x => exists_congr fun i => and_congr_right fun hi => by rw [h i hi]

theorem entries_eq_iUnion (a : I → γ → 𝕄) (s : Set I) : entries a s = ⋃ i : s, range (a i) := by
  ext x
  simp [mem_entries]

@[simp] theorem entries_empty (a : I → γ → 𝕄) : entries a ∅ = ∅ := by
  simp [entries]

@[simp] theorem entries_singleton (a : I → γ → 𝕄) (i : I) : entries a {i} = range (a i) := by
  ext x
  simp [mem_entries]

theorem entries_union (a : I → γ → 𝕄) (s t : Set I) :
    entries a (s ∪ t) = entries a s ∪ entries a t := by
  ext x
  simp only [mem_entries, mem_union, or_and_right, exists_or]

theorem entries_insert (a : I → γ → 𝕄) (i : I) (s : Set I) :
    entries a (insert i s) = range (a i) ∪ entries a s := by
  rw [insert_eq, entries_union, entries_singleton]

theorem entries_comp {J : Type*} (a : I → γ → 𝕄) (f : J → I) (s : Set J) :
    entries (fun j => a (f j)) s = entries a (f '' s) := by
  ext x
  simp [mem_entries]

theorem image_entries (σ : 𝕄 ≃[L] 𝕄) (a : I → γ → 𝕄) (s : Set I) :
    σ '' entries a s = entries (fun i => σ ∘ a i) s := by
  ext x
  constructor
  · rintro ⟨_, ⟨i, hi, k, rfl⟩, rfl⟩
    exact ⟨i, hi, k, rfl⟩
  · rintro ⟨i, hi, k, rfl⟩
    exact ⟨_, ⟨i, hi, k, rfl⟩, rfl⟩

/-- The set of all entries is the range of the family with a pair of indices. -/
theorem entries_univ (a : I → γ → 𝕄) : entries a univ = range fun p : I × γ => a p.1 p.2 := by
  ext x
  simp [mem_entries]

/-- The entries of a part of a family, as the range of a tuple. -/
theorem range_prod_eq_entries (a : I → γ → 𝕄) (s : Set I) :
    range (fun p : s × γ => a p.1 p.2) = entries a s := by
  ext x
  simp [mem_entries]

/-- Finitely many entries of a family occur in finitely many members. -/
theorem exists_finite_subset_entries {X : Set 𝕄} (hX : X ⊆ entries a s) (hfin : X.Finite) :
    ∃ t ⊆ s, t.Finite ∧ X ⊆ entries a t := by
  choose i hi k hk using fun x : X => hX x.2
  have := hfin.to_subtype
  exact ⟨range i, range_subset_iff.2 hi, finite_range i, fun x hx =>
    ⟨i ⟨x, hx⟩, mem_range_self _, k ⟨x, hx⟩, hk ⟨x, hx⟩⟩⟩

instance SmallerThan.entries [RegularUncountable κ] [SmallerThan κ γ] [SmallerThan κ I] :
    SmallerThan κ (FirstOrder.Language.entries a s) := by
  rw [entries_eq_iUnion]
  have : SmallerThan κ s := .of_injective _ Subtype.val_injective
  infer_instance

/-! ### Sequences -/

/-- The entries of a sequence are the union of the entries of its finite parts. -/
theorem entries_univ_eq_iUnion (a : ℕ → γ → 𝕄) : entries a univ = ⋃ n, entries a (Iio n) := by
  ext x
  simp only [mem_entries, mem_iUnion]
  exact ⟨fun ⟨i, _, h⟩ => ⟨i + 1, i, i.lt_succ_self, h⟩, fun ⟨_, i, _, h⟩ => ⟨i, mem_univ i, h⟩⟩

/-- The entries of the first `n + 1` members. -/
theorem entries_Iio_succ (a : ℕ → γ → 𝕄) (n : ℕ) :
    entries a (Iio (n + 1)) = entries a (Iio n) ∪ range (a n) := by
  rw [← entries_singleton a n, ← entries_union]
  congr 1
  ext i
  simp only [mem_Iio, mem_union, mem_singleton_iff]
  omega

/-- If the member with the index `n` is replaced, then the earlier entries stay the same. -/
theorem entries_update_of_le (a : ℕ → γ → 𝕄) (x : γ → 𝕄) {n j : ℕ} (h : j ≤ n) :
    entries (Function.update a n x) (Iio j) = entries a (Iio j) :=
  entries_congr fun _ hi => Function.update_of_ne ((mem_Iio.1 hi).trans_le h).ne _ _

/-- The first `n + 1` members, if the member with the index `n` is replaced. -/
theorem entries_update_succ (a : ℕ → γ → 𝕄) (x : γ → 𝕄) (n : ℕ) :
    entries (Function.update a n x) (Iio (n + 1)) = entries a (Iio n) ∪ range x := by
  rw [entries_Iio_succ, entries_update_of_le a x le_rfl, Function.update_self]

end Entries

/-! ### Tuples with entries in a union -/

section Tuples

variable {γ : Type u₁} {ι : Type u₃} {A : Set 𝕄} {b : γ → 𝕄}

/-- If all entries of the tuple `c` belong to `A` or to the tuple `b`, then `c` is given by a map
into the variables for `A` and `b`. -/
theorem exists_sumElim_comp_eq {c : ι → 𝕄} (h : ∀ i, c i ∈ A ∪ range b) :
    ∃ f : ι → A ⊕ γ, Sum.elim (↑) b ∘ f = c := by
  have (i : ι) : ∃ x : A ⊕ γ, Sum.elim (↑) b x = c i :=
    (h i).elim (fun h => ⟨.inl ⟨_, h⟩, rfl⟩) fun ⟨k, hk⟩ => ⟨.inr k, hk⟩
  choose f hf using this
  exact ⟨f, funext hf⟩

/-- The converse of `exists_sumElim_comp_eq`. -/
theorem sumElim_comp_mem (f : ι → A ⊕ γ) (i : ι) : (Sum.elim (↑) b ∘ f) i ∈ A ∪ range b := by
  rcases h : f i with x | x
  · exact .inl (by simp [h])
  · exact .inr (by simp [h])

end Tuples

end FirstOrder.Language
