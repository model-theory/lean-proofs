module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SetFamily.Shatter
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.ModelTheory.Satisfiability

/-!
# Ramsey numbers and the Erdős–Hajnal property in NIP structures

Let `M` be a NIP structure, and let `φ(x₁, x₂; z)` be a formula in which `x₁` and `x₂` are tuples of
the same length `d`.

**The question.** *Is there a number `c` such that, for all sufficiently large `n` and all
parameters `b`, every sequence of at least `n ^ c` elements of `M ^ d` has a subsequence
`a₁, …, aₙ` for which the truth value of `φ(aᵢ, aⱼ; b)` is the same for all `i < j`?*

A. Chernikov, S. Starchenko and M. E. M. Thomas conjecture that the answer is yes: this is
Conjecture 6.11 in *Ramsey growth in some NIP structures*, J. Inst. Math. Jussieu 20 (2021),
arXiv:1609.05951v3. In their notation it says that `R*_φ(n) ≤ n ^ c` for all sufficiently large `n`.
If `φ` is symmetric in `x₁` and `x₂`, then it says that the graphs which are definable by `φ` in `M`
have the *Erdős–Hajnal property*: there is a number `δ > 0` such that each of these graphs with a
finite number `n` of vertices has a clique or an independent set with at least `n ^ δ` vertices.

**What was known.** There is such a number `c` for stable formulas, by M. Malliaris and S. Shelah,
*Regularity lemmas for stable graphs*, 2014, and for symmetric formulas in reducts of distal
structures, by A. Chernikov and S. Starchenko, *Regularity lemma for distal structures*, 2018.
Proposition 6.9 of the paper with the question extends the second result to all formulas.

**Why it matters.** If `M` is not NIP, then all finite graphs are definable in `M` by one formula
`φ`, and then the numbers `R*_φ(n)` grow exponentially, as in Ramsey's theorem. By Theorem 1.17 of
the paper with the question, a positive answer also gives better bounds for the corresponding
numbers of formulas `φ(x₁, …, xₖ; z)` with `k ≥ 3` in NIP structures: towers of height `k - 1` in
place of `k`.

**The answer is yes**, because of a theorem on finite graphs. The *VC-dimension* of a graph is the
largest size of a set `S` of vertices such that every subset of `S` is of the form `S ∩ N(v)` for a
vertex `v`, where `N(v)` is the set of the neighbours of `v`.

* T. Nguyen, A. Scott and P. Seymour, *Induced subgraph density. VI. Bounded VC-dimension*, Adv.
  Math. 482 (2025), 110601, arXiv:2312.15572v3, Theorem 1.2: for every `k` there is `δ > 0` such
  that every graph `G` of VC-dimension at most `k` has a clique or an independent set with at least
  `|G| ^ δ` vertices. This was a conjecture of J. Fox, J. Pach and A. Suk.
* S. Sun, Y. Wang and J. Zeng, *A single-exponential Erdős–Hajnal bound for graphs of bounded
  VC-dimension*, arXiv:2607.09049v1, Theorem 1.2: we can take `δ = (h * k) ^ (-k)` for `k ≥ 1`,
  where `h` does not depend on `k`.
* S. Hanneke and A. Shaeiri, *Shattering, Stars, and Thresholds*, arXiv:2612.37345v2, Theorem 7: we
  can take `δ = c / max 1 k`, where `c > 0` does not depend on `k`.

For the question we join two indices `i < j` of a sequence if `φ(aᵢ, aⱼ; b)` is true. Since `M` is
NIP, one number bounds the VC-dimensions of all these graphs.

* `P0056.exists_homogeneous_subsequence`: the answer. The bound holds for all `n`, and `φ` need not
  be symmetric.
* `P0056.erdosHajnal_of_isNIP`: the form for graphs that are definable in `M`.
* `P0056.erdosHajnal_of_vcDim_le`: Theorem 7 of Hanneke and Shaeiri. For each single `k` it is
  Theorem 1.2 of Nguyen, Scott and Seymour.
* `P0056.exponent_le_div`: the order `1 / k` of the exponent is best possible. This follows from
  Theorem 1.6 in J. Fox, J. Pach and A. Suk, *Erdős–Hajnal conjecture for graphs with bounded
  VC-dimension*, Discrete Comput. Geom. 61 (2019), arXiv:1710.03745, and from Remark 5.2 in the
  paper of Sun, Wang and Zeng.

## Conventions

* `L` is a first-order language, and `[L.Structure M]` says that `M` is a structure for `L`. The
  language and the structure can have any size. Mathlib allows empty structures, so `[Nonempty M]`
  is a condition.
* `L.completeTheory M` is the set of all sentences that are true in `M`. A structure is called *NIP*
  if its complete theory is NIP.
* `Fin m` is the set `{0, …, m - 1}`, and a tuple of length `m` of elements of `M` is a function
  `Fin m → M`. The free variables of `φ : L.Formula ((Fin d ⊕ Fin d) ⊕ Fin m)` are divided into the
  tuples `x₁` and `x₂` of length `d` and the tuple `z` of length `m`. For tuples `x`, `y` and `b` of
  these lengths, the condition `φ.Realize (Sum.elim (Sum.elim x y) b)` says that `φ(x, y; b)` is
  true in `M`.
* A sequence of length `N` is a function on `Fin N`, and `s : Fin n ↪o Fin N` is a strictly
  increasing function from `Fin n` to `Fin N`. So `a (s 0), a (s 1), …, a (s (n - 1))` is a
  subsequence of length `n` of the sequence `a`.
* `G : SimpleGraph V` is a graph with the set of vertices `V`, without loops and multiple edges, and
  `G.neighborFinset v` is the set `N(v)` of all vertices that are adjacent to `v`. `G.cliqueNum` and
  `G.indepNum` are the largest numbers of elements of a clique and of an independent set.
  `Fintype.card V` and `V.card` are the numbers of elements of the finite set `V`.
* For a finite family `𝒜` of finite sets, `𝒜.vcDim` is its VC-dimension in Mathlib: the largest
  number of elements of a set `S` such that every subset of `S` is of the form `S ∩ A` with `A ∈ 𝒜`.
* The exponents `c`, `δ` and `c / max 1 k` are real numbers, except for the natural number `c` in
  the first theorem.
-/

@[expose] public section

universe u v u₁ u₂ w

namespace FirstOrder.Language

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

/-! ### NIP theories -/

namespace Formula

variable (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M]

/-- There are `n` tuples `b₁, …, bₙ` in `M` such that for every set `I` of indices some tuple `a`
satisfies `φ(a; bᵢ)` for the indices `i ∈ I` and for no others. -/
def HasIndependencePropertyAt (n : ℕ) : Prop :=
  ∃ b : Fin n → β → M, ∀ I : Set (Fin n), ∃ a : α → M, ∀ i, φ.Realize (Sum.elim a (b i)) ↔ i ∈ I

end Formula

namespace Theory

/-- The formula `φ(x; y)` has the **independence property** in the theory `T`: for every `n` there
are a model of `T` and tuples `b₁, …, bₙ` in it such that every set of indices is of the form
`{i | φ(a; bᵢ)}` for some tuple `a`. (Here `Type (max u v u₁ u₂)` is a bound of Lean for the size
of the model. By the theorem of Löwenheim and Skolem it is no restriction.) -/
def HasIndependenceProperty (T : L.Theory) (φ : L.Formula (α ⊕ β)) : Prop :=
  ∀ n : ℕ, ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
    φ.HasIndependencePropertyAt M n

/-- The theory `T` is **NIP**: no formula `φ(x; y)` in finitely many variables has the independence
property in `T`. If `T` is the complete theory of a structure `M`, then this means that for every
formula `φ(x; y)` the sets that are defined by the formulas `φ(a; y)`, for all tuples `a` in `M`,
do not shatter any set of `n` tuples in `M`, for some number `n`. (A. Chernikov, S. Starchenko and
M. E. M. Thomas, Definition 2.2. They take the sets that are defined by `φ(x; b)`. This makes no
difference, because all formulas are considered, and the names of the variables do not matter.) -/
def IsNIP (T : L.Theory) : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), ¬ T.HasIndependenceProperty φ

end Theory

end FirstOrder.Language

open FirstOrder Language

namespace P0056

/-! ### The VC-dimension of a graph -/

open Classical in
/-- The **VC-dimension** of a finite graph: the largest number of elements of a set `S` of vertices
that is shattered by the neighbourhoods `N(v)` of the vertices `v`. This means that every subset of
`S` is of the form `S ∩ N(v)` for some vertex `v`. Here `N(v)` is the set of all vertices that are
adjacent to `v`. -/
noncomputable def vcDim {V : Type u} [Fintype V] (G : SimpleGraph V) : ℕ :=
  (Finset.univ.image fun v => G.neighborFinset v).vcDim

/-! ### The theorems -/

/-- **The answer to the question.** Let `M` be a NIP structure, and let `φ(x₁, x₂; z)` be a formula
in which `x₁` and `x₂` are tuples of the same length `d`. There is a number `c` such that, for all
numbers `n` and all parameters `b`, every sequence `a 0, …, a (N - 1)` of elements of `M ^ d` of
length `N ≥ n ^ c` has a subsequence of length `n` for which the truth value of `φ(a i, a j; b)` is
the same for all pairs `i < j` of indices of the subsequence. -/
theorem exists_homogeneous_subsequence {L : Language.{u, v}} {M : Type w} [L.Structure M]
    [Nonempty M] (hM : (L.completeTheory M).IsNIP) {d m : ℕ}
    (φ : L.Formula ((Fin d ⊕ Fin d) ⊕ Fin m)) :
    ∃ c : ℕ, ∀ (n : ℕ) (b : Fin m → M) (N : ℕ), n ^ c ≤ N → ∀ a : Fin N → Fin d → M,
      ∃ s : Fin n ↪o Fin N,
        (∀ i j, i < j → φ.Realize (Sum.elim (Sum.elim (a (s i)) (a (s j))) b)) ∨
          ∀ i j, i < j → ¬ φ.Realize (Sum.elim (Sum.elim (a (s i)) (a (s j))) b) := by
  sorry

/-- **Graphs that are definable in NIP structures have the Erdős–Hajnal property.** Let `M` be a NIP
structure, and let `φ(x₁, x₂; z)` be a formula in which `x₁` and `x₂` are tuples of the same length
`d`. There is a number `δ > 0` with the following property. Let `b` be a parameter, and let `V` be a
finite subset of `M ^ d` such that the relation `φ(x₁, x₂; b)` is symmetric on `V`. Then the graph
with the set of vertices `V` in which two different elements `x` and `y` are adjacent if
`φ(x, y; b)` is true has a clique or an independent set `S` with at least `|V| ^ δ` elements. -/
theorem erdosHajnal_of_isNIP {L : Language.{u, v}} {M : Type w} [L.Structure M] [Nonempty M]
    (hM : (L.completeTheory M).IsNIP) {d m : ℕ} (φ : L.Formula ((Fin d ⊕ Fin d) ⊕ Fin m)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (b : Fin m → M) (V : Finset (Fin d → M)),
      (∀ x ∈ V, ∀ y ∈ V, φ.Realize (Sum.elim (Sum.elim x y) b) →
        φ.Realize (Sum.elim (Sum.elim y x) b)) →
      ∃ S ⊆ V, (V.card : ℝ) ^ δ ≤ S.card ∧
        ((∀ x ∈ S, ∀ y ∈ S, x ≠ y → φ.Realize (Sum.elim (Sum.elim x y) b)) ∨
          ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ φ.Realize (Sum.elim (Sum.elim x y) b)) := by
  sorry

/-- **Graphs of bounded VC-dimension have the Erdős–Hajnal property, with an exponent of order
`1 / k`.** There is a number `c > 0` such that every finite graph `G` of VC-dimension at most `k`
has a clique or an independent set with at least `|V| ^ (c / max 1 k)` vertices, where `|V|` is the
number of vertices of `G`. (S. Hanneke and A. Shaeiri, Theorem 7. If `c` may depend on `k`, then
this is T. Nguyen, A. Scott and P. Seymour, Theorem 1.2.) -/
theorem erdosHajnal_of_vcDim_le :
    ∃ c : ℝ, 0 < c ∧ ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (k : ℕ), vcDim G ≤ k →
      (Fintype.card V : ℝ) ^ (c / max 1 k) ≤ max G.cliqueNum G.indepNum := by
  sorry

/-- **The order `1 / k` of the exponent is best possible.** Let `k ≥ 1`. If every graph of
VC-dimension at most `k` on a finite set of `n` vertices has a clique or an independent set with at
least `n ^ δ` vertices, then `δ ≤ 12 / k`. (For `k ≥ 5`, Theorem 1.6 of J. Fox, J. Pach and A. Suk
gives the better bound `4 / k`, and Remark 5.2 of S. Sun, Y. Wang and J. Zeng gives
`1 / k + O(1 / k ^ 2)`.) -/
theorem exponent_le_div {k : ℕ} (hk : 1 ≤ k) {δ : ℝ}
    (h : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), vcDim G ≤ k →
      (n : ℝ) ^ δ ≤ max G.cliqueNum G.indepNum) : δ ≤ 12 / k := by
  sorry

end P0056
