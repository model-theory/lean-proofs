module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Countable

/-!
# Proper sample compression schemes need exponential size

Let `C` be a nonempty class of functions from a set `X` to `{0, 1}`. The *VC-dimension* of `C` is
the largest size of a finite set `B ⊆ X` such that every function from `B` to `{0, 1}` is the
restriction of a member of `C`. If there is no largest size, then it is infinite.

A *labelled sample* is a finite set of points of `X` with labels in `{0, 1}`. A *labelled sample
compression scheme* for `C` replaces every sample that some member of `C` realizes by a small
labelled subsample and a little extra information, from which a function on `X` that agrees with the
whole sample can be reconstructed. If the subsamples have at most `k` points and the extra
information ranges over a finite set `I`, then the *total size* of the scheme is `k + log₂ |I|`. The
scheme is *proper* if the reconstructed function always belongs to `C`.

**The question.** A. Chernikov, *Proper sample compression schemes for VC classes*,
arXiv:2611.40502v2, proves that, for some constant `K`, every nonempty class of VC-dimension at most
`d` has a proper scheme of total size at most `2 ^ (K * d)` (Theorem 1.2). Problem 3.16 there asks:
*Can the total size be bounded by a polynomial in `d`? Can it even be `O(d)`?*

**What was known.** Sample compression schemes were introduced by N. Littlestone and M. K. Warmuth
in 1986. If the scheme need not be proper, then the answer to the first question is yes: Y. Cai and
others, *Near-quadratic sample compression for all VC classes*, arXiv:2611.25011, construct schemes
of size `O(d ^ 2 * (log d) ^ 2)`. The conjecture of S. Floyd and M. K. Warmuth (1995) says that even
the size `O(d)` is enough then.

**The answer** to both questions is no. This is a theorem of S. Hanneke and A. Shaeiri, *Proper
sample compression requires exponential size*, arXiv:2612.44200v1: for some constant `c > 0` and
every large `d` there is a countable class of VC-dimension `d` for which every proper scheme has
`k ≥ 2 ^ (c * d)`, however large the finite set `I` is. So the theorem of Chernikov is best possible
up to the constant in the exponent.

* `P0147.no_polynomial_bound` and `P0147.no_linear_bound`: the answers to the two questions.
* `P0147.two_pow_le_totalSize`: a total size that is enough for all nonempty classes of VC-dimension
  at most `d` is at least `2 ^ (c * d)`, for large `d`. This is the lower bound in Corollary 2 of
  Hanneke and Shaeiri.
* `P0147.exists_class`: the theorem of Hanneke and Shaeiri for the schemes that are defined above.
* `P0147.theorem_one_i` and `P0147.theorem_one_ii`: the two parts of Theorem 1 of Hanneke and
  Shaeiri in the strong form that they state. In part (i) the class is countable, and in part (ii)
  the set `X` is finite. The points that are kept form a sequence, whose order may carry
  information, and the scheme needs to be correct for some special samples only.

The theorem of Chernikov and the results on schemes that need not be proper are not a part of this
file.

## Conventions

* `Bool` is the set with the two elements `false` and `true`, which stand for the labels `0` and
  `1`. So a class is a set `C : Set (X → Bool)`.
* `Finset X` is the set of all finite subsets of `X`, and `B.card` is the number of elements of the
  finite set `B`. A labelled sample is a finite set of pairs `(x, b)`, an element of
  `Finset (X × Bool)`. `List (X × Bool)` is the set of all finite sequences of such pairs.
* `ℕ∞` is the set of the natural numbers together with `∞`. If `d` is a natural number, then
  `vcDim C = d` says that the VC-dimension of `C` is finite and equal to `d`.
* `∀ᶠ d : ℕ in atTop, …` means "for all sufficiently large natural numbers `d`", and `∃! f, …` means
  "there is exactly one `f` such that …".
* `(2 : ℝ) ^ (c * d)` is a power with a real exponent, and `Real.logb 2` is the logarithm to the
  base `2`. `Fintype.card I` and `Nat.card I` are the number of elements of the finite set `I`.
* `q.eval (d : ℝ)` is the value of the polynomial `q` at `d`, and `b =O[atTop] fun d => (d : ℝ)`
  says that `b(d) = O(d)`.
* `X : Type u` stands for a set of any size. In the definition of `SizeSuffices`, the finite set `I`
  belongs to `Type`, the lowest universe. This is no restriction, because every finite set can be
  replaced by one with the same number of elements.
-/

@[expose] public section

open Filter Asymptotics

universe u v

namespace P0147

variable {X : Type u} {C : Set (X → Bool)}

/-! ### The VC-dimension -/

/-- The class `C` **shatters** the finite set `B`: every function on `B` with values in `{0, 1}` is
the restriction of a member of `C`. (A. Chernikov, Definition 1.1 (i).) -/
def Shatters (C : Set (X → Bool)) (B : Finset X) : Prop :=
  ∀ l : X → Bool, ∃ c ∈ C, ∀ x ∈ B, c x = l x

/-- The **VC-dimension** of the class `C`: the supremum of the sizes of the finite sets that `C`
shatters. If these sizes are bounded, then it is the largest one. (A. Chernikov, Definition 1.1
(i).) -/
noncomputable def vcDim (C : Set (X → Bool)) : ℕ∞ :=
  ⨆ (B : Finset X) (_ : Shatters C B), (B.card : ℕ∞)

/-! ### Labelled samples and compression schemes -/

/-- The function `c` **agrees** with the labelled sample `S`: it gives every point of the sample its
label. -/
def Agrees (c : X → Bool) (S : Finset (X × Bool)) : Prop :=
  ∀ p ∈ S, c p.1 = p.2

/-- Some member of the class `C` **realizes** the labelled sample `S`, that is, agrees with it. Then
no point occurs in `S` with two labels. So `S` is the same as a finite set of points with a function
from it to `{0, 1}`. (A. Chernikov, Definition 1.1 (ii).) -/
def Realizable (C : Set (X → Bool)) (S : Finset (X × Bool)) : Prop :=
  ∃ c ∈ C, Agrees c S

/-- A **labelled sample compression scheme** for the class `C`, with subsamples of at most `k`
points and with extra information in the set `I`. It consists of two maps. The map `compress`
replaces every sample `S` that some member of `C` realizes by a subsample of `S` with at most `k`
points and an element of `I`. From these two alone, the map `reconstruct` gives a function on `X`
that agrees with `S`. Nothing is required of the values of `compress` at other samples. (A.
Chernikov, Definition 1.1 (iii).) -/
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

/-- A scheme is **proper** if the reconstructed function always belongs to the class. (A. Chernikov,
Definition 1.1 (iv), requires this for all values of the map `reconstruct`. Here it is required only
for the functions that are reconstructed from samples. This makes no difference for the question
whether a nonempty class has such a scheme: the other values of `reconstruct` can be replaced by a
fixed member of the class.) -/
def IsProper (σ : Scheme C k I) : Prop :=
  ∀ S, Realizable C S → σ.reconstruct (σ.compress S).1 (σ.compress S).2 ∈ C

/-- The **total size** `k + log₂ |I|` of a scheme. (A. Chernikov, Definition 1.1 (v).) -/
noncomputable def totalSize [Fintype I] (_ : Scheme C k I) : ℝ :=
  k + Real.logb 2 (Fintype.card I)

end Scheme

/-- **The total size `t` is enough** for all nonempty classes of VC-dimension at most `d`, on sets
`X` of any size: each of these classes has a proper labelled sample compression scheme of total size
at most `t`. -/
def SizeSuffices (d : ℕ) (t : ℝ) : Prop :=
  ∀ (X : Type u) (C : Set (X → Bool)), C.Nonempty → vcDim C ≤ d →
    ∃ (k : ℕ) (I : Type) (_ : Fintype I) (σ : Scheme C k I), σ.IsProper ∧ σ.totalSize ≤ t

/-- This definition is used in `theorem_one_i` and `theorem_one_ii` only. There the map `κ` replaces
a sample by a *sequence* of at most `k` labelled points of the sample, in which points may be
repeated, and by an element of `I`. The statement says that the function that `ρ` gives for this
sequence and this element belongs to `C` and agrees with the sample `S`. (S. Hanneke and A. Shaeiri,
Section 1.1.) -/
def CompressesProperly {I : Type v} (C : Set (X → Bool)) (k : ℕ)
    (κ : Finset (X × Bool) → List (X × Bool) × I) (ρ : List (X × Bool) → I → X → Bool)
    (S : Finset (X × Bool)) : Prop :=
  (∀ p ∈ (κ S).1, p ∈ S) ∧ (κ S).1.length ≤ k ∧ ρ (κ S).1 (κ S).2 ∈ C ∧
    Agrees (ρ (κ S).1 (κ S).2) S

/-! ### The answers to the questions -/

/-- **There is no polynomial bound.** There is no polynomial `q` with real coefficients such that,
for all `d`, every nonempty class of VC-dimension at most `d` has a proper labelled sample
compression scheme of total size at most `q(d)`. -/
theorem no_polynomial_bound :
    ¬ ∃ q : Polynomial ℝ, ∀ d : ℕ, SizeSuffices.{u} d (q.eval (d : ℝ)) := by
  sorry

/-- **There is no bound of the form `O(d)`.** There is no function `b` with `b(d) = O(d)` such that,
for all `d`, every nonempty class of VC-dimension at most `d` has a proper labelled sample
compression scheme of total size at most `b(d)`. -/
theorem no_linear_bound :
    ¬ ∃ b : ℕ → ℝ, b =O[atTop] (fun d => (d : ℝ)) ∧ ∀ d, SizeSuffices.{u} d (b d) := by
  sorry

/-- **The total size has to be exponential.** There is a constant `c > 0` such that, for every large
`d`, a total size `t` that is enough for all nonempty classes of VC-dimension at most `d` is at
least `2 ^ (c * d)`. -/
theorem two_pow_le_totalSize : ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop, ∀ t : ℝ,
    SizeSuffices.{u} d t → (2 : ℝ) ^ (c * d) ≤ t := by
  sorry

/-! ### The theorem of Hanneke and Shaeiri -/

/-- **Proper compression needs exponential size** (a theorem of S. Hanneke and A. Shaeiri). There is
a constant `c > 0` such that, for every large `d`, there is a countable class of VC-dimension `d` on
a countable set with the following property: every proper labelled sample compression scheme for it
has `k ≥ 2 ^ (c * d)`, for every finite set `I` of extra information. The class does not depend on
`I`. -/
theorem exists_class : ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop,
    ∃ (X : Type u) (_ : Countable X) (C : Set (X → Bool)), C.Countable ∧ C.Nonempty ∧
      vcDim C = d ∧ ∀ (k : ℕ) (I : Type v) [Finite I] (σ : Scheme C k I), σ.IsProper →
        (2 : ℝ) ^ (c * d) ≤ k := by
  sorry

/-- **Theorem 1 (i) of Hanneke and Shaeiri**, in the strong form that is stated there. There is a
constant `c > 0` such that, for every large `d`, there is a countable class `C` of VC-dimension `d`
on a countable set with the following property. Let `κ` be a map from samples to pairs of a sequence
of labelled points and an element of a finite set `I`, and let `ρ` be a map from such pairs to
functions. Suppose that, for every sample `S` with all labels `0` that agrees with exactly one
member of `C`, the map `κ` keeps a sequence of at most `k` labelled points of `S`, and `ρ`
reconstructs from it and from the element of `I` a member of `C` that agrees with `S`. Then
`k ≥ 2 ^ (c * d)`. -/
theorem theorem_one_i : ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop,
    ∃ (X : Type u) (_ : Countable X) (C : Set (X → Bool)), C.Countable ∧ vcDim C = d ∧
      ∀ (k : ℕ) (I : Type v) [Finite I] (κ : Finset (X × Bool) → List (X × Bool) × I)
        (ρ : List (X × Bool) → I → X → Bool),
        (∀ S, (∀ p ∈ S, p.2 = false) → (∃! f, f ∈ C ∧ Agrees f S) → CompressesProperly C k κ ρ S) →
          (2 : ℝ) ^ (c * d) ≤ k := by
  sorry

/-- **Theorem 1 (ii) of Hanneke and Shaeiri**, in the strong form that is stated there. There is a
constant `c > 0` such that, for every large `d` and every number `M`, there is a class `C` of
VC-dimension `d` on a finite set `X` with the same property as in `theorem_one_i`, for all sets `I`
with at most `M` elements. (A bound for the size of `I` is necessary here, because every finite
nonempty class `C` has a proper scheme with `k = 0` and `I = C`.) -/
theorem theorem_one_ii : ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop, ∀ M : ℕ,
    ∃ (X : Type u) (_ : Finite X) (C : Set (X → Bool)), vcDim C = d ∧
      ∀ (k : ℕ) (I : Type v) [Finite I] (κ : Finset (X × Bool) → List (X × Bool) × I)
        (ρ : List (X × Bool) → I → X → Bool), Nat.card I ≤ M →
        (∀ S, (∀ p ∈ S, p.2 = false) → (∃! f, f ∈ C ∧ Agrees f S) → CompressesProperly C k κ ρ S) →
          (2 : ℝ) ^ (c * d) ≤ k := by
  sorry

end P0147
