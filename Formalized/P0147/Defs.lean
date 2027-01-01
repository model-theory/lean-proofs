module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SetFamily.Shatter
public import Mathlib.Data.ENat.Lattice

/-!
# Sample compression schemes: definitions

The definitions are those of A. Chernikov, *Proper sample compression schemes for VC classes*,
arXiv:2611.40502, Definition 1.1.

A *class* on a set `X` is a set `C` of functions from `X` to `{0, 1}`. In Lean it is a set of
functions `X → Bool`, where `false` is `0` and `true` is `1`. The set `X` may be infinite.

* `P0147.Shatters C B` says that `C` shatters the finite set `B`, that is, every function from `B`
  to `{0, 1}` is the restriction of a member of `C`. The VC-dimension `P0147.vcDim C` is the
  supremum of the sizes of these sets, a natural number or `∞`. For finite families of finite sets,
  it is the VC-dimension that is defined in Mathlib (`P0147.vcDim_eq_vcDim`).
* A *labelled sample* is a finite set of points with labels in `{0, 1}`, that is, a finite set of
  pairs `(x, b)`. `P0147.Agrees c S` says that the function `c` gives every point of the sample `S`
  its label, and `P0147.Realizable C S` says that a member of `C` does so. A realizable sample does
  not contain the same point with two labels.
* `P0147.Scheme C k I` is the type of all *labelled sample compression schemes* for the class `C`
  with subsamples of at most `k` points and with extra information in `I`. Such a scheme is *proper*
  (`P0147.Scheme.IsProper`) if the reconstructed function always belongs to `C`. Its *total size* is
  `k + log₂ |I|` (`P0147.Scheme.totalSize`).
* `P0147.SizeSuffices d t` says that the total size `t` is enough for all nonempty classes of
  VC-dimension at most `d`, that is, each of them has a proper scheme of total size at most `t`.
* `P0147.CompressesProperly` is used to state the theorem of Hanneke and Shaeiri, who allow more
  schemes: the points that are kept form a sequence, so that also their order can carry information.
-/

@[expose] public section

universe u v

namespace P0147

variable {X : Type u} {C : Set (X → Bool)}

/-! ### The VC-dimension -/

/-- The class `C` shatters the finite set `B`: every function on `B` with values in `{0, 1}` is the
restriction of a member of `C`. -/
def Shatters (C : Set (X → Bool)) (B : Finset X) : Prop :=
  ∀ l : X → Bool, ∃ c ∈ C, ∀ x ∈ B, c x = l x

/-- The VC-dimension of the class `C`: the supremum of the sizes of the finite sets that `C`
shatters. -/
noncomputable def vcDim (C : Set (X → Bool)) : ℕ∞ :=
  ⨆ (B : Finset X) (_ : Shatters C B), (B.card : ℕ∞)

/-- The VC-dimension is at most `d` if all shattered sets have at most `d` elements. -/
theorem vcDim_le_iff {d : ℕ} : vcDim C ≤ d ↔ ∀ B : Finset X, Shatters C B → B.card ≤ d := by
  simp [vcDim, iSup_le_iff]

/-- The VC-dimension is `d` if `C` shatters a set with `d` elements, but no larger set. -/
theorem vcDim_eq {d : ℕ} (h : ∀ B : Finset X, Shatters C B → B.card ≤ d)
    (B : Finset X) (hB : Shatters C B) (hd : B.card = d) : vcDim C = d :=
  le_antisymm (vcDim_le_iff.2 h) (hd ▸ le_iSup₂ (f := fun (B : Finset X) (_ : Shatters C B) =>
    (B.card : ℕ∞)) B hB)

/-- For a finite family of finite sets, this is the VC-dimension of Mathlib. -/
theorem vcDim_eq_vcDim [DecidableEq X] (𝒜 : Finset (Finset X)) :
    vcDim {c : X → Bool | ∃ A ∈ 𝒜, c = fun x => decide (x ∈ A)} = 𝒜.vcDim := by
  have key : ∀ B : Finset X, Shatters {c : X → Bool | ∃ A ∈ 𝒜, c = fun x => decide (x ∈ A)} B ↔
      𝒜.Shatters B := fun B => by
    constructor
    · intro h t ht
      obtain ⟨_, ⟨A, hA, rfl⟩, hc⟩ := h fun x => decide (x ∈ t)
      refine ⟨A, hA, Finset.ext fun x => ?_⟩
      have h1 : x ∈ B → (x ∈ A ↔ x ∈ t) := fun hx => by simpa using hc x hx
      rw [Finset.mem_inter]
      exact ⟨fun hx => (h1 hx.1).1 hx.2, fun hx => ⟨ht hx, (h1 (ht hx)).2 hx⟩⟩
    · intro h l
      obtain ⟨A, hA, hAB⟩ := h (B.filter_subset fun x => l x = true)
      refine ⟨_, ⟨A, hA, rfl⟩, fun x hx => ?_⟩
      have h1 : x ∈ B ∩ A ↔ x ∈ B.filter fun x => l x = true := by rw [hAB]
      rw [Bool.eq_iff_iff, decide_eq_true_iff]
      simpa only [Finset.mem_inter, Finset.mem_filter, hx, true_and] using h1
  refine le_antisymm (vcDim_le_iff.2 fun B hB => ((key B).1 hB).card_le_vcDim) ?_
  rcases 𝒜.shatterer.eq_empty_or_nonempty with h | h
  · simp [Finset.vcDim, h]
  · obtain ⟨B, hB, hBc⟩ := Finset.exists_mem_eq_sup _ h Finset.card
    rw [Finset.vcDim, hBc]
    exact le_iSup₂ (f := fun (B : Finset X) (_ : Shatters _ B) => (B.card : ℕ∞)) B
      ((key B).2 (Finset.mem_shatterer.1 hB))

/-! ### Labelled samples and compression schemes -/

/-- The function `c` agrees with the labelled sample `S`. -/
def Agrees (c : X → Bool) (S : Finset (X × Bool)) : Prop :=
  ∀ p ∈ S, c p.1 = p.2

/-- Some member of the class `C` realizes the labelled sample `S`. -/
def Realizable (C : Set (X → Bool)) (S : Finset (X × Bool)) : Prop :=
  ∃ c ∈ C, Agrees c S

/-- A *labelled sample compression scheme* for the class `C`, with subsamples of at most `k` points
and with extra information in `I`. It consists of two maps. The map `compress` replaces every sample
`S` that some member of `C` realizes by a subsample of `S` with at most `k` points and an element of
`I`. From these two alone, the map `reconstruct` gives a function on `X` that agrees with `S`.
Nothing is required of the values of `compress` at other samples. -/
structure Scheme (C : Set (X → Bool)) (k : ℕ) (I : Type v) where
  /-- The subsample and the extra information that are kept. -/
  compress : Finset (X × Bool) → Finset (X × Bool) × I
  /-- The function that is reconstructed from a subsample and the extra information. -/
  reconstruct : Finset (X × Bool) → I → X → Bool
  compress_subset : ∀ S, Realizable C S → (compress S).1 ⊆ S
  card_compress_le : ∀ S, Realizable C S → (compress S).1.card ≤ k
  agrees : ∀ S, Realizable C S → Agrees (reconstruct (compress S).1 (compress S).2) S

namespace Scheme

variable {k : ℕ} {I : Type v}

/-- A scheme is *proper* if the reconstructed function always belongs to the class. We require this
for the functions that are reconstructed from samples. For nonempty classes, one may as well require
it for all values of the map `reconstruct`, see `exists_forall_reconstruct_mem`. -/
def IsProper (σ : Scheme C k I) : Prop :=
  ∀ S, Realizable C S → σ.reconstruct (σ.compress S).1 (σ.compress S).2 ∈ C

open Classical in
/-- If there is a proper scheme for a nonempty class, then there is one with the same compression
map for which all values of the map `reconstruct` belong to the class. -/
theorem IsProper.exists_forall_reconstruct_mem {σ : Scheme C k I} (hσ : σ.IsProper)
    (hC : C.Nonempty) :
    ∃ τ : Scheme C k I, τ.compress = σ.compress ∧ ∀ T i, τ.reconstruct T i ∈ C := by
  let r : Finset (X × Bool) → I → X → Bool := fun T i =>
    if σ.reconstruct T i ∈ C then σ.reconstruct T i else hC.some
  have h : ∀ S, Realizable C S → r (σ.compress S).1 (σ.compress S).2 =
      σ.reconstruct (σ.compress S).1 (σ.compress S).2 := fun S hS => ite_eq_left (hσ S hS)
  refine ⟨⟨σ.compress, r, σ.compress_subset, σ.card_compress_le, fun S hS => ?_⟩, rfl,
    fun T i => ?_⟩
  · rw [h S hS]; exact σ.agrees S hS
  · change (if σ.reconstruct T i ∈ C then σ.reconstruct T i else hC.some) ∈ C
    split_ifs with hi
    exacts [hi, hC.some_mem]

open Classical in
/-- Every nonempty class has a proper scheme with empty subsamples and with the class itself as the
set of extra information. So for finite classes the number `k` can be made small if there is enough
extra information. -/
theorem exists_isProper_zero (hC : C.Nonempty) : ∃ σ : Scheme C 0 C, σ.IsProper := by
  let f : Finset (X × Bool) → C := fun S =>
    if h : Realizable C S then ⟨h.choose, h.choose_spec.1⟩ else ⟨hC.some, hC.some_mem⟩
  have hf : ∀ S, Realizable C S → Agrees (f S).1 S := fun S hS => by
    simpa only [f, hS, ↓reduceDIte] using hS.choose_spec.2
  exact ⟨⟨fun S => (∅, f S), fun _ c => c.1, fun _ _ => Finset.empty_subset _, fun _ _ => le_rfl,
    hf⟩, fun S _ => (f S).2⟩

/-- The *total size* `k + log₂ |I|` of a scheme. -/
noncomputable def totalSize [Fintype I] (_ : Scheme C k I) : ℝ :=
  k + Real.logb 2 (Fintype.card I)

end Scheme

/-- The total size `t` is enough for all nonempty classes of VC-dimension at most `d`: each of these
classes has a proper labelled sample compression scheme of total size at most `t`. -/
def SizeSuffices (d : ℕ) (t : ℝ) : Prop :=
  ∀ (X : Type u) (C : Set (X → Bool)), C.Nonempty → vcDim C ≤ d →
    ∃ (k : ℕ) (I : Type) (_ : Fintype I) (σ : Scheme C k I), σ.IsProper ∧ σ.totalSize ≤ t

/-- In this definition, the map `κ` replaces a sample by a *sequence* of at most `k` labelled points
of the sample, in which points may be repeated, and by an element of `I`. The statement says that
the function that `ρ` gives for this sequence and this element belongs to `C` and agrees with the
sample `S`. -/
def CompressesProperly {I : Type v} (C : Set (X → Bool)) (k : ℕ)
    (κ : Finset (X × Bool) → List (X × Bool) × I) (ρ : List (X × Bool) → I → X → Bool)
    (S : Finset (X × Bool)) : Prop :=
  (∀ p ∈ (κ S).1, p ∈ S) ∧ (κ S).1.length ≤ k ∧ ρ (κ S).1 (κ S).2 ∈ C ∧
    Agrees (ρ (κ S).1 (κ S).2) S

end P0147
