module

public import Formalized.P0102.BigLift.Companion
public import Formalized.P0102.Extensions.Sum
public import Formalized.P0102.Slow.Main
public import Formalized.P0102.V4.Companion

/-!
# The model companion of globally valued fields

The theorems of `P0102.Challenge` with their proofs. This file has three parts: the definitions of
`P0102.Challenge`, word for word; proofs that they agree with the definitions of the library; and
the theorems.

The theorems of the library are in `Formalized.P0102.BigLift.Companion`. There the structures are
arbitrary structures for the language of globally valued fields, in the sense of [BDHS, Section 11],
and `GVF_e` and its model companion are theories in this language. In particular
`P0102.Statement.exists_isModelCompanion_iff` says that the first theorem is equivalent to its form
for these general structures, which is `P0102.exists_modelCompanion`.
-/

@[expose] public section

open MvPolynomial
open scoped CompactlySupported

universe u

namespace GVF

variable {K L : Type u} [Field K] [Field L]

/-! ### Globally valued fields -/

/-- A real-valued function `h` on the set of all finite tuples of elements of `K`, like the
functions in Definition 1.1. (There this set is called `𝔸(K)`.) The value of `h` at the tuple `x` is
written `h x`. -/
structure TupleFun (K : Type u) where
  /-- The value at a tuple. -/
  toFun : ∀ {ι : Type} [Finite ι], (ι → K) → ℝ

/-- This only allows to write `h x` for the value `h.toFun x` of the function `h` at the tuple `x`.
-/
instance {K : Type u} : CoeFun (TupleFun K) fun _ => ∀ {ι : Type} [Finite ι], (ι → K) → ℝ :=
  ⟨TupleFun.toFun⟩

/-- The function `h` is a **global height** on the field `K`, with Archimedean error at most `e`
(Definition 1.1). In other words, `K` with `h` is a **globally valued field** and a model of the
theory `GVF_e` (Definition 11.8). It follows from the axioms that all tuples except `0` have a
height `≥ 0`, and that `ht(2) ≤ e`. -/
structure IsGlobalHeight (e : ℝ) (h : TupleFun K) : Prop where
  /-- *Height of zero*: a tuple has the height `-1` if and only if all its entries are `0`. -/
  eq_neg_one_iff {ι : Type} [Finite ι] (x : ι → K) : h x = -1 ↔ x = 0
  /-- *Height of one*: the tuple `(1, 1)` has the height `0`. -/
  one_one : h ![1, 1] = 0
  /-- *Invariance*: the height does not depend on the order of the entries, nor on the names of the
  indices. -/
  comp_equiv {ι κ : Type} [Finite ι] [Finite κ] (σ : κ ≃ ι) (x : ι → K) : h (x ∘ σ) = h x
  /-- *Additivity*: for `x ≠ 0` and `y ≠ 0` the tuple of all products `x i * y j` has the height
  `h(x) + h(y)`. -/
  tensor {ι κ : Type} [Finite ι] [Finite κ] (x : ι → K) (y : κ → K) (hx : x ≠ 0) (hy : y ≠ 0) :
    h (fun p : ι × κ => x p.1 * y p.2) = h x + h y
  /-- *Monotonicity*: `h(x) ≤ h(x, y)`, where `(x, y)` is the concatenation of `x` and `y`. -/
  le_append {ι κ : Type} [Finite ι] [Finite κ] (x : ι → K) (y : κ → K) : h x ≤ h (Sum.elim x y)
  /-- *Triangle inequality*: `h(x + y) ≤ h(x, y) + e` for two tuples of the same length. -/
  add_le {ι : Type} [Finite ι] (x y : ι → K) : h (x + y) ≤ h (Sum.elim x y) + e
  /-- The height is *global*: `h(c) = 0` for every `c ≠ 0` in `K`. This is the product formula. -/
  single (c : K) (hc : c ≠ 0) : h ![c] = 0

/-- The height `ht(c) = h(1, c)` of an element `c` (Definition 1.1 and Example 11.4). -/
def ht (h : TupleFun K) (c : K) : ℝ := h ![1, c]

/-- The homomorphism `f : K → L` of fields is an **embedding** of globally valued fields: it
preserves the heights. These are the embeddings of structures in Section 12, for example in
Definition 12.5. In other words, `L` is an extension of `K` [P, Section 1.2]. -/
def IsEmbedding (h : TupleFun K) (h' : TupleFun L) (f : K →+* L) : Prop :=
  ∀ {ι : Type} [Finite ι] (x : ι → K), h' (f ∘ x) = h x

/-! ### Unbounded continuous logic -/

/-- The **formulas** with free variables in `α` (Definition 11.5). The atomic formulas are the
heights `h(p₁(x), …, pₙ(x))` and the equations `p(x) = q(x)` for terms `pᵢ`, `p`, `q`. Formulas are
combined by continuous functions `w : ℝⁿ → ℝ`, and by the quantifiers `sup_y f(ht y) φ(x, y)` and
`inf_y f(ht y) φ(x, y)` over finite tuples `y`, where `f` is a continuous function with compact
support. (Only the values of `f` on `[0, ∞)` matter. In [BDHS] the height `ht(p)` of a term is an
atomic formula, too. Here it is `h(1, p)`.) -/
inductive Formula : Type → Type 1
  | height {α ι : Type} [Finite ι] (p : ι → MvPolynomial α ℕ) : Formula α
  | eq {α : Type} (p q : MvPolynomial α ℕ) : Formula α
  | conn {α ι : Type} [Finite ι] (w : C(ι → ℝ, ℝ)) (φ : ι → Formula α) : Formula α
  | sup {α : Type} (β : Type) [Finite β] (f : C_c(ℝ, ℝ)) (φ : Formula (α ⊕ β)) : Formula α
  | inf {α : Type} (β : Type) [Finite β] (f : C_c(ℝ, ℝ)) (φ : Formula (α ⊕ β)) : Formula α

open Classical in
/-- The **value** of a formula at a tuple `x` (Definition 11.5). An equation has the value `0` if it
holds, and `1` if not. The height `ht y` of a tuple is the maximum of the heights `ht(y j)`
(Definition 11.3). A negative supremum and a positive infimum are replaced by `0`. If `h` is a
global height, then the supremum and the infimum are taken over bounded sets, because `f` has
compact support. -/
noncomputable def Formula.value (h : TupleFun K) : {α : Type} → Formula α → (α → K) → ℝ
  | _, height p, x => h fun i => aeval x (p i)
  | _, eq p q, x => if aeval x p = aeval x q then 0 else 1
  | _, conn w φ, x => w fun i => (φ i).value h x
  | _, sup β f φ, x => max 0 (⨆ y : β → K, f (⨆ j, ht h (y j)) * φ.value h (Sum.elim x y))
  | _, inf β f φ, x => min 0 (⨅ y : β → K, f (⨆ j, ht h (y j)) * φ.value h (Sum.elim x y))

/-- A **sentence** is a formula without free variables (Definition 11.5). `K` is a **model** of a
set `T` of sentences if all of them have the value `0` in `K` (Definition 11.6). -/
def Models (h : TupleFun K) (T : Set (Formula Empty)) : Prop := ∀ σ ∈ T, σ.value h Empty.elim = 0

/-! ### The model companion -/

/-- The theory `GVF_e ∪ T` is a **model companion** of `GVF_e` (Definitions 12.3 and 12.5). This
means: its models are models of `GVF_e`; every model of `GVF_e` embeds into one of its models; and
every embedding `f : K → L` between two of its models is *elementary*, that is, it preserves the
values of all formulas. -/
def IsModelCompanion (e : ℝ) (T : Set (Formula Empty)) : Prop :=
  (∀ (K : Type u) [Field K] (h : TupleFun K), IsGlobalHeight e h →
    ∃ (L : Type u) (_ : Field L) (h' : TupleFun L) (f : K →+* L),
      IsGlobalHeight e h' ∧ Models h' T ∧ IsEmbedding h h' f) ∧
  ∀ (K L : Type u) [Field K] [Field L] (h : TupleFun K) (h' : TupleFun L) (f : K →+* L),
    IsGlobalHeight e h → IsGlobalHeight e h' → Models h T → Models h' T → IsEmbedding h h' f →
      ∀ (α : Type) [Finite α] (φ : Formula α) (x : α → K), φ.value h' (f ∘ x) = φ.value h x

end GVF

/-! ### The models of the model companion -/

namespace GVF

variable {K : Type u} [Field K]

/-- The formula has no quantifiers (Definition 11.5). -/
def Formula.IsQuantifierFree : {α : Type} → Formula α → Prop
  | _, height _ => True
  | _, eq _ _ => True
  | _, conn _ φ => ∀ i, (φ i).IsQuantifierFree
  | _, sup _ _ _ => False
  | _, inf _ _ _ => False

/-- The model `K` of `GVF_e` is **existentially closed** (Definitions 12.1 and 12.3): Let `L` be an
extension of `K` that is a model of `GVF_e`, let `φ(x, y)` be a formula without quantifiers, let `b`
be a tuple in `K`, and let `r` and `ε` be positive numbers. If there is a tuple `a` in `L` with
`ht(a) ≤ r` and `φ(b, a) = 0`, then there is a tuple `a'` in `K` with `ht(a') ≤ r + ε` and
`|φ(b, a')| ≤ ε`. Here `ht(a)` is the maximum of the heights `ht(a j)`. -/
def IsExistentiallyClosed (e : ℝ) (h : TupleFun K) : Prop :=
  ∀ (L : Type u) [Field L] (h' : TupleFun L) (f : K →+* L),
    IsGlobalHeight e h' → IsEmbedding h h' f →
      ∀ (α β : Type) [Finite α] [Finite β] (φ : Formula (α ⊕ β)), φ.IsQuantifierFree →
        ∀ (b : α → K) (r ε : ℝ), 0 < r → 0 < ε →
          (∃ a : β → L, (∀ j, ht h' (a j) ≤ r) ∧ φ.value h' (Sum.elim (f ∘ b) a) = 0) →
            ∃ a' : β → K, (∀ j, ht h (a' j) ≤ r + ε) ∧ |φ.value h (Sum.elim b a')| ≤ ε

/-- The model `K` of `GVF_e` is *existentially closed for systems of linear equations*: Let `L` be
an extension of `K` that is a model of `GVF_e`, and let `D x = b` be a system of linear equations
over `K` with `b ≠ 0`. For every solution `x` in `L` and every `ε > 0` there is a solution `y` in
`K` with `h(y) < h(x) + ε`. This is condition (2) of [P, Theorem 1.5]. There it is an equation
between the infima of the heights of the solutions in `K` and in `L`. -/
def IsExistentiallyClosedForLinearSystems (e : ℝ) (h : TupleFun K) : Prop :=
  ∀ (L : Type u) [Field L] (h' : TupleFun L) (f : K →+* L),
    IsGlobalHeight e h' → IsEmbedding h h' f →
      ∀ (m n : ℕ) (D : Matrix (Fin m) (Fin n) K) (b : Fin m → K), b ≠ 0 →
        ∀ x : Fin n → L, (D.map f).mulVec x = f ∘ b → ∀ ε : ℝ, 0 < ε →
          ∃ y : Fin n → K, D.mulVec y = b ∧ h y < h' x + ε

/-- The *Plücker height* `h(W)` of the subspace `W` of `K ^ m` with the basis `v₁, …, vᵣ` [P,
Definition 1.4(a)]: the height of the tuple of all minors of size `r` of the matrix with the columns
`vⱼ`. It does not depend on the basis. The minors are indexed here by all maps `s` from the columns
to the rows. So some of them are repeated and some are `0`, and this does not change the height. -/
noncomputable def pluckerHeight (h : TupleFun K) {m r : ℕ} (v : Fin r → Fin m → K) : ℝ :=
  h fun s : Fin r → Fin m => (Matrix.of fun i j => v j (s i)).det

/-- Every subspace `W` of dimension `r` of a space `K ^ m` has, for every `ε > 0`, a basis whose
heights add up to at most `h(W) + c + ε`. (If `c ≥ 0`, then this says that the *defect* of `K` in
rank `r` is at most `c` [P, Definition 1.4(b)].) -/
def HasSmallBases (h : TupleFun K) (r : ℕ) (c : ℝ) : Prop :=
  ∀ (m : ℕ) (W : Submodule K (Fin m → K)) (v : Module.Basis (Fin r) K W) (ε : ℝ), 0 < ε →
    ∃ u : Module.Basis (Fin r) K W,
      ∑ j, h (u j : Fin m → K) ≤ pluckerHeight h (fun j => (v j : Fin m → K)) + c + ε

end GVF

/-! ### The axioms of the model companion -/

namespace GVF

variable {K : Type u} [Field K]

/-- The matrix `X` of [P, Definition 1.6]: the identity matrix of size `r` above the matrix `B`. It
has `r + n` rows, where `n` is the number of rows of `B`. -/
def stack {R : Type*} [Zero R] [One R] {r n : ℕ} (B : Matrix (Fin n) (Fin r) R) :
    Matrix (Fin (r + n)) (Fin r) R :=
  Matrix.of fun i j => Fin.addCases (fun i' => if i' = j then 1 else 0) (fun i' => B i' j) i

/-- The condition `(B_{k,m})` of [P, Definition 1.6] for `r = 2 ^ k` and `m = r + n`: for every
matrix `B` over `K` with `n` rows and `r` columns, and for the matrix `X` with the identity matrix
above `B`, the infimum of the numbers `∑ⱼ h((X C)ⱼ)` over all invertible matrices `C` is at most
`h(∧ʳ X) + k r ht(2)`. Here `(X C)ⱼ` is the `j`-th column of `X C`, and `h(∧ʳ X)` is the height of
the tuple of all minors of size `r` of `X`. The columns of the matrices `X C` are the bases of the
column space of `X`. -/
def SatisfiesB (h : TupleFun K) (k n : ℕ) : Prop :=
  ∀ (B : Matrix (Fin n) (Fin (2 ^ k)) K) (ε : ℝ), 0 < ε →
    ∃ C : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) K, C.det ≠ 0 ∧
      ∑ j, h (fun i => (stack B * C) i j) ≤
        pluckerHeight h (fun j i => stack B i j) + k * 2 ^ k * ht h 2 + ε

/-- The function `φ_R` of [P, Appendix B]: it is `1` on `[0, R]`, linear on `[R, R + 1]` and `0` on
`[R + 1, ∞)`. (Only its values on `[0, ∞)` matter.) -/
noncomputable def cut (R : ℕ) : C_c(ℝ, ℝ) where
  toFun t := max 0 (min 1 (R + 1 - |t|))
  continuous_toFun := by fun_prop
  hasCompactSupport' := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -((R : ℝ) + 1)) (b := R + 1)) fun t ht => ?_
    have h : (R : ℝ) + 1 < |t| := by
      rw [Set.mem_Icc, ← abs_le, not_le] at ht
      exact ht
    exact max_eq_left ((min_le_right _ _).trans (by linarith))

/-- The term `x ^ n + a_{n-1} x ^ (n-1) + ⋯ + a_0` in the variables `a` and `x`. -/
noncomputable def monic (n : ℕ) : MvPolynomial ((Empty ⊕ Fin n) ⊕ Fin 1) ℕ :=
  X (.inr 0) ^ n + ∑ i : Fin n, X (.inl (.inr i)) * X (.inr 0) ^ (i : ℕ)

/-- The sentence `α_{n,L}` of [P, Appendix B]:
`sup_a φ_L(ht a) φ_L(ht 2) (1 - sup_x φ_{2n(L+1)}(ht x) [p_a(x) = 0])`. The formula `[p = q]` is
`1 - [p ≠ q]`, and `[p ≠ q]` is the atomic formula for the equation, which has the value `0` if the
equation holds. -/
noncomputable def alpha (n L : ℕ) : Formula Empty :=
  .sup (Fin n) (cut L) <| .conn (ι := Fin 2) ⟨fun v => cut L (v 0) * (1 - v 1), by fun_prop⟩
    ![.height ![1, 1 + 1],
      .sup (Fin 1) (cut (2 * n * (L + 1))) <|
        .conn (ι := Fin 1) ⟨fun v => 1 - v 0, by fun_prop⟩ ![.eq (monic n) 0]]

/-- The sentence `ι` of [P, Appendix B]: `1 - sup_x φ_2(ht x) (1 - min {1, |ht x - 1|})`. -/
noncomputable def iota : Formula Empty :=
  .conn (ι := Fin 1) ⟨fun v => 1 - v 0, by fun_prop⟩
    ![.sup (Fin 1) (cut 2) <| .conn (ι := Fin 1) ⟨fun v => 1 - min 1 |v 0 - 1|, by fun_prop⟩
      ![.height ![1, X (.inr 0)]]]

/-- The term `det_z` of [P, Appendix B] for a square matrix of terms: the Leibniz formula for the
determinant, in which every sign `-1` is replaced by the factor `z`. -/
noncomputable def detZ {σ : Type} {r : ℕ} (z : MvPolynomial σ ℕ)
    (M : Matrix (Fin r) (Fin r) (MvPolynomial σ ℕ)) : MvPolynomial σ ℕ :=
  ∑ τ : Equiv.Perm (Fin r), (if Equiv.Perm.sign τ = 1 then 1 else z) * ∏ i, M (τ i) i

/-- The variables of the sentences `β`: the entries of `B`, and `none` for the variable `z`. -/
abbrev BVar (r n : ℕ) : Type := Option (Fin n × Fin r)

/-- The variables of the formulas `E`: those of `BVar`, and the entries of `C`. -/
abbrev BCVar (r n : ℕ) : Type := (Empty ⊕ BVar r n) ⊕ (Fin r × Fin r)

/-- The formula `E(B, C, z) = max {0, ∑ⱼ h((X C)ⱼ) - h(∧ʳ_z X) - k r ht(2)}` of [P, Appendix B],
where `r = 2 ^ k`, `X` is the matrix with the identity matrix above the matrix `B` of variables, and
`∧ʳ_z X` is the tuple of the terms `det_z` of all submatrices of `X` with `r` rows. These
submatrices are given by the sets `s` of `r` rows. -/
noncomputable def betaE (k n : ℕ) : Formula (BCVar (2 ^ k) n) :=
  let B : Matrix (Fin n) (Fin (2 ^ k)) (MvPolynomial (BCVar (2 ^ k) n) ℕ) :=
    Matrix.of fun i j => X (.inl (.inr (some (i, j))))
  let C : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) (MvPolynomial (BCVar (2 ^ k) n) ℕ) :=
    Matrix.of fun l j => X (.inr (l, j))
  .conn (ι := Option (Option (Fin (2 ^ k))))
    ⟨fun v => max 0 (∑ j, v (some (some j)) - v (some none) - k * 2 ^ k * v none), by fun_prop⟩
    fun
    | some (some j) => .height fun i => (stack B * C) i j
    | some none => .height fun s : {s : Finset (Fin (2 ^ k + n)) // s.card = 2 ^ k} =>
        detZ (X (.inl (.inr none))) (Matrix.of fun i l => stack B (s.1.orderEmbOfFin s.2 i) l)
    | none => .height ![1, 1 + 1]

/-- The formula `P_L(B, z) = sup_C φ_J(ht C) [det_z C ≠ 0] (1 - min {1, E(B, C, z)})` of
[P, Appendix B], with `J = (m r + r² + k r)(L + 1) + 1` for `r = 2 ^ k` and `m = r + n`. -/
noncomputable def betaP (k n L : ℕ) : Formula (Empty ⊕ BVar (2 ^ k) n) :=
  .sup (Fin (2 ^ k) × Fin (2 ^ k))
    (cut (((2 ^ k + n) * 2 ^ k + (2 ^ k) ^ 2 + k * 2 ^ k) * (L + 1) + 1)) <|
    .conn (ι := Fin 2) ⟨fun v => v 0 * (1 - min 1 (v 1)), by fun_prop⟩
      ![.eq (detZ (X (.inl (.inr none))) (Matrix.of fun l j => X (.inr (l, j)))) 0, betaE k n]

/-- The sentence `β_{k,m,L}` of [P, Appendix B] for `m = 2 ^ k + n`:
`sup_{B,z} φ_L(ht (B, z)) φ_L(ht 2) [z + 1 = 0] (1 - P_L(B, z))`. -/
noncomputable def beta (k n L : ℕ) : Formula Empty :=
  .sup (BVar (2 ^ k) n) (cut L) <|
    .conn (ι := Fin 3) ⟨fun v => cut L (v 0) * (1 - v 1) * (1 - v 2), by fun_prop⟩
      ![.height ![1, 1 + 1], .eq (X (.inr none) + 1) 0, betaP k n L]

/-- The set `Σ` of sentences of [P, Proposition 6.4 and Appendix B]: the sentences `α_{n,L}`, `ι`
and `β_{k,m,L}` for all integers `n, L ≥ 1`, `k ≥ 0` and `m ≥ 2 ^ k`. -/
def axioms : Set (Formula Empty) :=
  {σ | (∃ n L : ℕ, 1 ≤ n ∧ 1 ≤ L ∧ σ = alpha n L) ∨ σ = iota ∨
    ∃ k n L : ℕ, 1 ≤ L ∧ σ = beta k n L}

/-! ### The standard fields -/

/-- The theory `T*_e` of [P, Theorem 1.7]: the set of all sentences that have the value `0` in
every standard field [P, Example 1.2]. The standard fields are

* for every prime number `p` the algebraic closure of `𝔽_p(t)` with the global height for which `t`
  has the height `1`;
* the field of algebraic numbers with the global heights for which `0 < ht(2) ≤ e`. These are the
  multiples `a` times the Weil height with `a > 0` and `a log 2 ≤ e`.

A global height on these fields is determined by the height of `t` and by the height of `2`. So
for every `p` the first condition is about one height, and the second one is about one height for
every possible value of `ht(2)`. -/
def standardTheory (e : ℝ) : Set (Formula Empty) :=
  {σ | (∀ (p : ℕ) [Fact p.Prime] (h : TupleFun (AlgebraicClosure (RatFunc (ZMod p)))),
      IsGlobalHeight e h → ht h (algebraMap (RatFunc (ZMod p)) _ RatFunc.X) = 1 →
        σ.value h Empty.elim = 0) ∧
    ∀ h : TupleFun (AlgebraicClosure ℚ), IsGlobalHeight e h → 0 < ht h 2 →
      σ.value h Empty.elim = 0}

/-! ### Property (U) and the growth of the defects -/

/-- The defects of `K` have *slow growth* [P, Definition 1.4(c)]: for every `κ > 0` there are
infinitely many ranks `r` in which the defect of `K` is at most `r ^ (1 + κ)`. -/
def HasSlowGrowth (h : TupleFun K) : Prop :=
  ∀ κ : ℝ, 0 < κ → ∀ r₀ : ℕ, ∃ r : ℕ, r₀ ≤ r ∧ HasSmallBases h r ((r : ℝ) ^ (1 + κ))

/-- *Property (U)* [P, Definition 3.6]: the height of a tuple of functions on a variety over `K`,
for a given extension of the height of `K` to the function field, is approximated from above by the
heights of its values at the points over `K`.

Here the variety `X` is given by a point `z` of an extension `L` of `K`: `X` is the locus of `z`
over `K`, its function field is `K(z)`, and the height of `L` gives the height `ℓ` on `K(z)`. The
tuple `B` consists of polynomials over `K`, which are functions on `X`, and the open subset `V` is
the set of the points at which `g` does not vanish. For every `ε > 0` there is a point `x` of `X`
over `K` with `g(x) ≠ 0`, `B(x) ≠ 0` and `h(B(x)) < ℓ(B) + ε`. (A tuple of elements of `K(X)` and a
tuple of polynomials differ by a common denominator, which changes neither `ℓ(B)` nor `h(B(x))`.)
-/
def HasPropertyU (h : TupleFun K) : Prop :=
  ∀ (L : Type u) [Field L] (h' : TupleFun L) (e' : ℝ) (f : K →+* L),
    IsGlobalHeight e' h' → IsEmbedding h h' f →
      ∀ (q n : ℕ) (z : Fin q → L) (B : Fin n → MvPolynomial (Fin q) K)
        (g : MvPolynomial (Fin q) K) (ε : ℝ), 0 < ε → eval₂ f z g ≠ 0 →
        (∃ i, eval₂ f z (B i) ≠ 0) →
          ∃ x : Fin q → K, (∀ p : MvPolynomial (Fin q) K, eval₂ f z p = 0 → eval x p = 0) ∧
            eval x g ≠ 0 ∧ (∃ i, eval x (B i) ≠ 0) ∧
              h (fun i => eval x (B i)) < h' (fun i => eval₂ f z (B i)) + ε

end GVF

/-! ### The general form of the theorem

`P0102.Statement.toHeight` and `P0102.Statement.fn` translate heights, and `P0102.Statement.toG` and
`P0102.Statement.toS` translate formulas. -/

open FirstOrder GaugedLogic Module

universe v

namespace P0102.Statement

variable {e : ℝ}

/-! ### Heights

A function `h` with `GVF.IsGlobalHeight e h` and an element of `P0102.GVFHeight e K` are the same
thing. The first one is a function on the tuples with an arbitrary finite index set, the second one
is given by its values on the tuples with the index sets `Fin n`. -/

section

variable {K : Type u} [Field K]

omit [Field K] in
theorem snoc_comp {n : ℕ} (x : Fin n → K) (y : K) :
    (Fin.snoc x y : Fin (n + 1) → K) ∘ finSumFinEquiv = Sum.elim x fun _ : Fin 1 => y := by
  funext i
  rcases i with i | i
  · exact Fin.snoc_castSucc (α := fun _ => K) y x i
  · fin_cases i
    exact Fin.snoc_last (α := fun _ => K) y x

omit [Field K] in
theorem append_comp {n m : ℕ} (x : Fin n → K) (y : Fin m → K) :
    Fin.append x y ∘ finSumFinEquiv = Sum.elim x y := by
  funext i
  rcases i with i | i <;> simp

section

variable {h : GVF.TupleFun K} (hK : GVF.IsGlobalHeight e h)

/-- A global height in the sense of the statement file as a term of the type `GVFHeight e' K`, if
the height of `2` is at most `e'`. -/
def toHeightAux {e' : ℝ} (h1 : e ≤ e') (h2 : h ![(1 + 1 : K), 1] ≤ e') : GVFHeight e' K where
  toFun x := h x
  toFun_zero _ := (hK.eq_neg_one_iff _).2 rfl
  toFun_one_one := hK.one_one
  toFun_two_one_le := h2
  toFun_comp_perm σ x := hK.comp_equiv σ x
  toFun_segre x y hx hy := by
    rw [← hK.tensor x y hx hy, ← hK.comp_equiv finProdFinEquiv.symm]
    rfl
  toFun_le_snoc x y := by
    rw [← hK.comp_equiv finSumFinEquiv (Fin.snoc x y), snoc_comp]
    exact hK.le_append _ _
  toFun_add_le x y _ _ := by
    rw [← hK.comp_equiv finSumFinEquiv (Fin.append x y), append_comp]
    exact (hK.add_le x y).trans (by gcongr)
  toFun_single := hK.single

include hK in
theorem two_one_le : h ![(1 + 1 : K), 1] ≤ e := by
  -- `(2, 1) = (1, 1) + (1, 0)`, and the height of `(1, 1, 1, 0)` is `0`
  let H := toHeightAux hK (le_max_left e _) (le_max_right e _)
  have h1 : ![(1 + 1 : K), 1] = ![1, 1] + ![1, 0] := by
    funext i
    fin_cases i <;> simp
  have h2 := hK.add_le ![1, 1] ![(1 : K), 0]
  have h3 : h (Sum.elim ![1, 1] ![(1 : K), 0]) ≤ 0 := by
    have h4 : H.height (Sum.elim ![1, 1] ![(1 : K), 0]) = h (Sum.elim ![1, 1] ![(1 : K), 0]) :=
      hK.comp_equiv (Finite.equivFin _).symm _
    rw [← h4, ← H.height_one (ι := Unit)]
    refine H.height_le_of_forall fun i => ?_
    rcases i with i | i <;> fin_cases i <;> simp
  rw [h1]
  linarith

/-- A global height in the sense of the statement file as a term of the type `GVFHeight e K`. -/
def toHeight : GVFHeight e K := toHeightAux hK le_rfl (two_one_le hK)

theorem toHeight_toFun {n : ℕ} (x : Fin n → K) : (toHeight hK).toFun x = h x := rfl

theorem toHeight_height {ι : Type} [Finite ι] (x : ι → K) : (toHeight hK).height x = h x :=
  hK.comp_equiv (Finite.equivFin ι).symm x

theorem toHeight_ht (c : K) : (toHeight hK).ht c = GVF.ht h c := by
  rw [GVFHeight.ht, toHeight_toFun, GVF.ht, ← hK.comp_equiv (Equiv.swap 0 1)]
  congr 1
  funext i
  fin_cases i <;> simp

end

/-- The function on all finite tuples that is given by a term of the type `GVFHeight e K`. -/
noncomputable def fn (H : GVFHeight e K) : GVF.TupleFun K := ⟨fun x => H.height x⟩

theorem isGlobalHeight_fn (H : GVFHeight e K) : GVF.IsGlobalHeight e (fn H) where
  eq_neg_one_iff _ := H.height_eq_neg_one_iff
  one_one := (H.height_fin _).trans H.toFun_one_one
  comp_equiv σ x := H.height_comp_equiv σ x
  tensor _ _ hx hy := H.height_prod hx hy
  le_append x y := H.height_comp_inl_le (Sum.elim x y)
  add_le x y := H.height_add_le x y
  single c hc := (H.height_fin _).trans (H.toFun_single c hc)

theorem toHeight_fn (H : GVFHeight e K) : toHeight (isGlobalHeight_fn H) = H := by
  have h : ∀ (n : ℕ) (x : Fin n → K), (toHeight (isGlobalHeight_fn H)).toFun x = H.toFun x :=
    fun _ x => H.height_fin x
  generalize toHeight (isGlobalHeight_fn H) = H' at h ⊢
  cases H
  cases H'
  congr
  funext n x
  exact h n x

theorem fn_ht (H : GVFHeight e K) (c : K) : GVF.ht (fn H) c = H.ht c := by
  rw [← H.height_pair, ← H.height_comp_equiv (Equiv.swap 0 1)]
  change H.height _ = _
  congr 1
  funext i
  fin_cases i <;> simp

end

/-! ### Embeddings -/

section

variable {K L : Type u} [Field K] [Field L] {h : GVF.TupleFun K} {h' : GVF.TupleFun L}
  (hK : GVF.IsGlobalHeight e h) (hL : GVF.IsGlobalHeight e h') {f : K →+* L}

theorem toHeight_comp (hf : GVF.IsEmbedding h h' f) {n : ℕ} (x : Fin n → K) :
    (toHeight hL).toFun (f ∘ x) = (toHeight hK).toFun x := hf x

theorem isEmbedding_of_toFun {H : GVFHeight e K} {H' : GVFHeight e L}
    (hf : ∀ {n : ℕ} (x : Fin n → K), H'.toFun (f ∘ x) = H.toFun x) :
    GVF.IsEmbedding (fn H) (fn H') f := fun x => GVFHeight.height_comp_ringHom hf x

end

/-! ### Formulas

The formulas of the statement file and those of the library, for the language of globally valued
fields, are translated into each other without a change of their values. -/

section

variable {K : Type u} [Field K]

theorem fn_toHeight {h : GVF.TupleFun K} (hK : GVF.IsGlobalHeight e h) : fn (toHeight hK) = h := by
  obtain ⟨h⟩ := h
  refine congrArg GVF.TupleFun.mk ?_
  funext ι _ x
  exact toHeight_height hK x

/-- The polynomial with nonnegative integer coefficients that is given by a term. -/
noncomputable def polyNat {α : Type v} : gvf.Term α → MvPolynomial α ℕ
  | .var i => X i
  | .func Func.zero _ => 0
  | .func Func.one _ => 1
  | .func Func.add t => polyNat (t 0) + polyNat (t 1)
  | .func Func.mul t => polyNat (t 0) * polyNat (t 1)

theorem polyNat_surjective {α : Type v} : Function.Surjective (polyNat : gvf.Term α → _) := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C n =>
    induction n with
    | zero => exact ⟨.func Func.zero ![], (map_zero C).symm⟩
    | succ n ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨.func Func.add ![t, .func Func.one ![] ], ?_⟩
      rw [map_add, map_one, ← ht]
      rfl
  | add p q hp hq =>
    obtain ⟨s, rfl⟩ := hp
    obtain ⟨t, rfl⟩ := hq
    exact ⟨.func Func.add ![s, t], rfl⟩
  | mul_X p i hp =>
    obtain ⟨s, rfl⟩ := hp
    exact ⟨.func Func.mul ![s, .var i], rfl⟩

/-- A term for a polynomial with nonnegative integer coefficients. -/
noncomputable def natTerm {α : Type v} (p : MvPolynomial α ℕ) : gvf.Term α :=
  (polyNat_surjective p).choose

theorem polyNat_natTerm {α : Type v} (p : MvPolynomial α ℕ) : polyNat (natTerm p) = p :=
  (polyNat_surjective p).choose_spec

theorem termValue_eq_aeval_polyNat (h : ∀ {n : ℕ}, (Fin n → K) → ℝ) {α : Type v} (x : α → K)
    (t : gvf.Term α) : @termValue gvf K (fieldStructure K h) _ x t = aeval x (polyNat t) := by
  let _ := fieldStructure K h
  induction t with
  | var i => simp [polyNat]
  | @func n F t ih =>
    match n, F with
    | _, .zero => exact (map_zero (aeval x)).symm
    | _, .one => exact (map_one (aeval x)).symm
    | _, .add =>
      rw [polyNat, map_add, ← ih, ← ih]
      rfl
    | _, .mul =>
      rw [polyNat, map_mul, ← ih, ← ih]
      rfl

/-- The value of a formula in the structure of a globally valued field. -/
local notation "val[" H "]" => @Formula.value gvf _ (GVFHeight.toStructure H) _

/-- The value of a term in the structure of a globally valued field. -/
local notation "tv[" H "]" => @termValue gvf _ (GVFHeight.toStructure H) _

theorem termValue_natTerm (H : GVFHeight e K) {α : Type v} (x : α → K) (p : MvPolynomial α ℕ) :
    tv[H] x (natTerm p) = aeval x p := by
  rw [← polyNat_natTerm p]
  exact (termValue_eq_aeval_polyNat H.toFun x _).trans (by rw [polyNat_natTerm])

/-- The translation of the formulas of the statement file. -/
noncomputable def toG : ∀ {α : Type}, GVF.Formula α → GaugedLogic.Formula gvf α
  | α, @GVF.Formula.height _ ι hι p =>
    let _ : Fintype ι := @Fintype.ofFinite ι hι
    heightG (γ := α) (ι := Option ι) fun o => natTerm (o.elim 0 p)
  | _, .eq p q => GaugedLogic.Formula.eq (natTerm p) (natTerm q)
  | _, @GVF.Formula.conn _ ι hι w φ => @GaugedLogic.Formula.connective _ _ ι hι w fun i => toG (φ i)
  | _, @GVF.Formula.sup _ β hβ f φ => @GaugedLogic.Formula.sup _ _ β hβ f (toG φ)
  | _, @GVF.Formula.inf _ β hβ f φ => @GaugedLogic.Formula.inf _ _ β hβ f (toG φ)

/-- The translation does not change the values. -/
theorem value_toG (H : GVFHeight e K) {α : Type} (φ : GVF.Formula α) (x : α → K) :
    val[H] (toG φ) x = φ.value (fn H) x := by
  have hg {β : Type} (y : β → K) : @tupleGauge gvf K H.toStructure _ y = ⨆ j, GVF.ht (fn H) (y j) :=
    iSup_congr fun j => (fn_ht H (y j)).symm
  induction φ with
  | @height α ι _ p =>
    let _ := Fintype.ofFinite ι
    rw [toG, value_heightG H]
    change _ = H.height _
    rw [← H.height_comp_of_forall_eq_zero_or_mem_range some _ fun o => ?_]
    · exact congrArg _ (funext fun i => termValue_natTerm H x _)
    · rcases o with _ | i
      · exact .inl ((termValue_natTerm H x _).trans (map_zero _))
      · exact .inr ⟨i, rfl⟩
  | eq p q =>
    rw [toG, @Formula.value_eq _ _ H.toStructure, termValue_natTerm, termValue_natTerm]
    rfl
  | conn w φ ih =>
    rw [toG, @Formula.value_connective _ _ H.toStructure]
    exact congrArg w (funext fun i => ih i x)
  | sup β f φ ih =>
    rw [toG, @Formula.value_sup _ _ H.toStructure]
    simp only [ih, hg]
    rfl
  | inf β f φ ih =>
    rw [toG, @Formula.value_inf _ _ H.toStructure]
    simp only [ih, hg]
    rfl

/-- The places of the variables under a quantifier. -/
def liftPlace {α β : Type} {n : ℕ} (g : α ⊕ Fin n → β) (m : ℕ) : α ⊕ Fin (n + m) → β ⊕ Fin m
  | .inl a => .inl (g (.inl a))
  | .inr i => Fin.addCases (fun j => .inl (g (.inr j))) .inr i

/-- The translation into formulas of the statement file. The map `g` renames the variables. -/
noncomputable def toS {α : Type} : ∀ {n : ℕ}, BoundedFormula gvf α n → ∀ {β : Type},
    (α ⊕ Fin n → β) → GVF.Formula β
  | _, .eq s t, _, g => .eq (polyNat (s.relabel g)) (polyNat (t.relabel g))
  | _, .rel (k := k) _ t, _, g => .height fun i : Fin k => polyNat ((t i).relabel g)
  | _, .ht t, _, g => .height ![1, polyNat (t.relabel g)]
  | _, .conn u φ, _, g => .conn u fun i => toS (φ i) g
  | _, .sup (m := m) f φ, _, g => .sup (Fin m) f (toS φ (liftPlace g m))

theorem aeval_polyNat_relabel (H : GVFHeight e K) {α β : Type} {n : ℕ} (g : α ⊕ Fin n → β)
    (x : β → K) (t : gvf.Term (α ⊕ Fin n)) : aeval x (polyNat (t.relabel g)) =
      tv[H] (Sum.elim (fun a => x (g (.inl a))) fun i => x (g (.inr i))) t := by
  rw [← termValue_eq_aeval_polyNat H.toFun]
  refine (@termValue_relabel gvf K H.toStructure _ _ t g x).trans (congrArg (tv[H] · t) ?_)
  funext z
  rcases z with z | z <;> rfl

theorem value_toS (H : GVFHeight e K) {α : Type} {n : ℕ} (φ : BoundedFormula gvf α n) {β : Type}
    (g : α ⊕ Fin n → β) (x : β → K) : (toS φ g).value (fn H) x =
      @BoundedFormula.value gvf K H.toStructure _ _ φ (fun a => x (g (.inl a)))
        fun i => x (g (.inr i)) := by
  induction φ generalizing β with
  | eq s t =>
    simp only [toS, GVF.Formula.value]
    rw [aeval_polyNat_relabel H, aeval_polyNat_relabel H]
    rfl
  | @rel n k R t =>
    simp only [toS, GVF.Formula.value, aeval_polyNat_relabel H]
    exact H.height_fin _
  | ht t =>
    simp only [toS, GVF.Formula.value]
    refine Eq.trans ?_ (fn_ht H _)
    rw [GVF.ht]
    refine congrArg (fn H).toFun (funext fun i => ?_)
    fin_cases i
    · exact map_one _
    · exact aeval_polyNat_relabel H g x t
  | conn u φ ih =>
    simp only [toS, GVF.Formula.value, ih]
    rfl
  | @sup n m f φ ih =>
    have hg (y : Fin m → K) :
        @tupleGauge gvf K H.toStructure _ y = ⨆ j, GVF.ht (fn H) (y j) :=
      iSup_congr fun j => (fn_ht H (y j)).symm
    simp only [toS, GVF.Formula.value, ih, BoundedFormula.value, hg]
    refine congrArg (max 0) (iSup_congr fun y => congrArg (f _ * ·) ?_)
    refine congrArg (@BoundedFormula.value gvf K H.toStructure _ _ φ _) (funext fun i => ?_)
    induction i using Fin.addCases with
    | left i => simp only [liftPlace, Fin.addCases_left, Fin.append_left, Sum.elim_inl]
    | right i => simp only [liftPlace, Fin.addCases_right, Fin.append_right, Sum.elim_inr]

/-- The value of a sentence and the value of its translation. -/
theorem valueIn_toG (H : GVFHeight e K) (σ : GVF.Formula Empty) :
    Sentence.valueIn (toG σ) H.toStr = σ.value (fn H) Empty.elim :=
  value_toG H σ Empty.elim

theorem value_toS_sentence (H : GVFHeight e K) (σ : Sentence gvf) :
    (toS σ (Sum.elim id Fin.elim0)).value (fn H) Empty.elim = σ.valueIn H.toStr := by
  rw [value_toS]
  exact congrArg (@BoundedFormula.value gvf K H.toStructure _ _ σ Empty.elim)
    (Subsingleton.elim _ _)

/-- The value of a formula and the value of its translation. -/
theorem value_toS_formula (H : GVFHeight e K) {α : Type} (φ : GaugedLogic.Formula gvf α)
    (x : α → K) : (toS φ (Sum.elim id Fin.elim0)).value (fn H) x = val[H] φ x := by
  rw [value_toS]
  exact congrArg (@BoundedFormula.value gvf K H.toStructure _ _ φ x) (Subsingleton.elim _ _)

/-- An embedding that is elementary in the sense of the logic preserves the values of the formulas
of the statement file. -/
theorem value_comp_of_isElementary {L : Type u} [Field L] {H : GVFHeight e K} {H' : GVFHeight e L}
    {f : K →+* L} {hf : ∀ {n : ℕ} (x : Fin n → K), H'.toFun (f ∘ x) = H.toFun x}
    (h : (H.toEmb H' f hf).IsElementary) {α : Type} (φ : GVF.Formula α) (x : α → K) :
    φ.value (fn H') (f ∘ x) = φ.value (fn H) x := by
  rw [← value_toG, ← value_toG]
  exact h.value_comp (toG φ) x

end

/-! ### Model companions -/

/-- Let `T` be a theory whose models are globally valued fields, and let `T'` be a set of sentences
of the statement file with the same models. If `T` is a model companion of `GVF_e`, then `T'` is one
in the sense of the statement file. -/
theorem isModelCompanion_of {T : Theory gvf} {T' : Set (GVF.Formula Empty)}
    (key : IsModelCompanion.{0, 0, u} (moduli e) T (GVFAx e))
    (hT : ∀ M : Str.{0, 0, u} (moduli e), Models M T → Models M (GVFAx e))
    (h : ∀ {K : Type u} [Field K] (H : GVFHeight e K),
      GVF.Models (fn H) T' ↔ Models H.toStr T) : GVF.IsModelCompanion.{u} e T' := by
  constructor
  · intro K _ h₀ hK
    obtain ⟨N, hN, ⟨g⟩⟩ := key.exists_emb (toHeight hK).toStr (toHeight hK).models_GVFAx
    have h1 := (modelClass_GVFAx_iff N).1 (hT N hN)
    obtain ⟨L, _, H', rfl⟩ : ∃ (L : Type u) (_ : Field L) (H' : GVFHeight e L), N = H'.toStr :=
      ⟨N, h1.field, h1.gvfHeight, (IsGVF.toStr_gvfHeight N h1).symm⟩
    refine ⟨L, _, fn H', GVFHeight.ringHomOfEmb g, isGlobalHeight_fn H', (h H').2 hN, ?_⟩
    have h2 : GVF.IsEmbedding (fn (toHeight hK)) (fn H') (GVFHeight.ringHomOfEmb g) :=
      isEmbedding_of_toFun (GVFHeight.toFun_ringHomOfEmb g)
    rwa [fn_toHeight hK] at h2
  · intro K L _ _ h₀ h₀' f hK hL h1 h2 hf α _ φ x
    have h3 := key.isModelComplete (toHeight hK).toStr (toHeight hL).toStr
      ((h _).1 (by rwa [fn_toHeight])) ((h _).1 (by rwa [fn_toHeight]))
      ((toHeight hK).toEmb (toHeight hL) f (toHeight_comp hK hL hf))
    have h4 := value_comp_of_isElementary h3 φ x
    rwa [fn_toHeight, fn_toHeight] at h4

/-- All models of a model companion of `GVF_e` are models of `GVF_e`. -/
theorem models_GVFAx_of_isModelCompanion (he : 0 ≤ e) {T : Theory gvf}
    (h : IsModelCompanion.{0, 0, u} (moduli e) T (GVFAx e)) (M : Str.{0, 0, u} (moduli e))
    (hM : Models M T) : Models M (GVFAx e) :=
  ((IsModelCompanion.models_iff.{0, 0, u} h (BigLift.isModelCompanion_axB he) M).1 hM).mono
    (GVFAx_subset_axB e)

/-- The theory that consists of `GVF_e` and of the translations of the sentences in `T` has the same
models as `GVF_e ∪ T` in the sense of the statement file. -/
theorem models_union_iff {T : Set (GVF.Formula Empty)} {K : Type u} [Field K] (H : GVFHeight e K) :
    Models H.toStr (GVFAx e ∪ toG '' T) ↔ GVF.Models (fn H) T := by
  rw [models_union, and_iff_right H.models_GVFAx, Models, Set.forall_mem_image]
  exact forall₂_congr fun σ _ => by rw [valueIn_toG]

/-- If `GVF_e ∪ T` is a model companion of `GVF_e` in the sense of the statement file, then it is
one in the general sense. -/
theorem isModelCompanion_union {T : Set (GVF.Formula Empty)} (hT : GVF.IsModelCompanion.{u} e T) :
    IsModelCompanion.{0, 0, u} (moduli e) (GVFAx e ∪ toG '' T) (GVFAx e) := by
  obtain ⟨h1, h2⟩ := hT
  have hstr (M : Str.{0, 0, u} (moduli e)) (hM : Models M (GVFAx e)) :
      ∃ (K : Type u) (_ : Field K) (H : GVFHeight e K), M = H.toStr :=
    have h := (modelClass_GVFAx_iff M).1 hM
    ⟨M, h.field, h.gvfHeight, (IsGVF.toStr_gvfHeight M h).symm⟩
  refine ⟨fun M N hM hN f => ?_, fun M hM => ?_, fun M hM =>
    ⟨M, (models_union.1 hM).1, ⟨.refl gvf M⟩⟩⟩
  · obtain ⟨K, _, H, rfl⟩ := hstr M (models_union.1 hM).1
    obtain ⟨L, _, H', rfl⟩ := hstr N (models_union.1 hN).1
    intro n φ a
    have h3 := h2 K L (fn H) (fn H') (GVFHeight.ringHomOfEmb f) (isGlobalHeight_fn H)
      (isGlobalHeight_fn H') ((models_union_iff H).1 hM) ((models_union_iff H').1 hN)
      (isEmbedding_of_toFun (GVFHeight.toFun_ringHomOfEmb f)) (Fin n)
      (toS φ (Sum.elim id Fin.elim0)) a
    exact (value_toS_formula H' φ _).symm.trans (h3.trans (value_toS_formula H φ a))
  · obtain ⟨K, _, H, rfl⟩ := hstr M hM
    obtain ⟨L, _, h', f, hL, h3, hf⟩ := h1 K (fn H) (isGlobalHeight_fn H)
    refine ⟨(toHeight hL).toStr, (models_union_iff _).2 (by rwa [fn_toHeight]),
      ⟨H.toEmb _ f fun x => ?_⟩⟩
    have h4 := toHeight_comp (isGlobalHeight_fn H) hL hf x
    rwa [toHeight_fn] at h4

/-- **The two forms of the theorem are equivalent.** The theory `GVF_e` has a model companion in the
sense of the statement file if and only if it has one in the general sense of [BDHS, Definition
12.5], where the structures are arbitrary structures for the language of globally valued fields,
`GVF_e` is a theory in this language, and the model companion is a theory in this language. -/
theorem exists_isModelCompanion_iff (he : 0 ≤ e) :
    (∃ T : Set (GVF.Formula Empty), GVF.IsModelCompanion.{u} e T) ↔
      ∃ T : Theory gvf, IsModelCompanion.{0, 0, u} (moduli e) T (GVFAx e) := by
  refine ⟨fun ⟨T, hT⟩ => ⟨_, isModelCompanion_union hT⟩, ?_⟩
  rintro ⟨T, h⟩
  refine ⟨(fun σ : Sentence gvf => toS σ (Sum.elim id Fin.elim0)) '' T, isModelCompanion_of h
    (models_GVFAx_of_isModelCompanion he h) fun H => ?_⟩
  rw [GVF.Models, Set.forall_mem_image]
  exact forall₂_congr fun σ _ => by rw [value_toS_sentence]

/-! ### Existentially closed models -/

section

variable {K : Type u} [Field K]

theorem isQF_toG {α : Type} {φ : GVF.Formula α} (h : φ.IsQuantifierFree) : (toG φ).IsQF := by
  induction φ with
  | height p => exact trivial
  | eq p q => exact trivial
  | conn w φ ih => exact BoundedFormula.IsQF.connective (fun i => ih i (h i)) w
  | sup β f φ ih => exact h.elim
  | inf β f φ ih => exact h.elim

theorem isQuantifierFree_toS {α : Type} {n : ℕ} {φ : BoundedFormula gvf α n} (h : φ.IsQF)
    {β : Type} (g : α ⊕ Fin n → β) : (toS φ g).IsQuantifierFree := by
  induction φ generalizing β with
  | eq s t => exact trivial
  | rel R t => exact trivial
  | ht t => exact trivial
  | conn u φ ih => exact fun i => ih i (h i) g
  | sup f φ ih => exact h.elim

/-- A tuple has a gauge of at most `r ≥ 0` if and only if all entries have a height of at most `r`.
-/
theorem tupleGauge_le_iff_ht (H : GVFHeight e K) {β : Type} [Finite β] (y : β → K) {r : ℝ}
    (hr : 0 ≤ r) :
    @tupleGauge gvf K H.toStructure _ y ≤ r ↔ ∀ j, GVF.ht (fn H) (y j) ≤ r :=
  (@tupleGauge_le_iff gvf K H.toStructure _ y r _ hr).trans
    (forall_congr' fun j => by rw [fn_ht]; exact Iff.rfl)

/-- The definition of existentially closed models in the statement file agrees with the general one
in the library. -/
theorem isExistentiallyClosed_iff (H : GVFHeight e K) :
    GVF.IsExistentiallyClosed e (fn H) ↔ IsExistentiallyClosedModel (GVFAx e) H.toStr := by
  constructor
  · intro h1
    refine ⟨H.models_GVFAx, fun N hN f => ?_⟩
    have h := (modelClass_GVFAx_iff N).1 hN
    obtain ⟨L, _, H', rfl⟩ : ∃ (L : Type u) (_ : Field L) (H' : GVFHeight e L), N = H'.toStr :=
      ⟨N, h.field, h.gvfHeight, (IsGVF.toStr_gvfHeight N h).symm⟩
    intro n m φ hφ b r ε hr hε ⟨a, ha, h2⟩
    obtain ⟨a', h3, h4⟩ := h1 L (fn H') (GVFHeight.ringHomOfEmb f) (isGlobalHeight_fn H')
      (isEmbedding_of_toFun (GVFHeight.toFun_ringHomOfEmb f)) (Fin n) (Fin m)
      (toS φ (Sum.elim id Fin.elim0)) (isQuantifierFree_toS hφ _) b r ε hr hε
      ⟨a, (tupleGauge_le_iff_ht H' a hr.le).1 ha, (value_toS_formula H' φ _).trans h2⟩
    refine ⟨a', (tupleGauge_le_iff_ht H a' (by linarith)).2 h3, ?_⟩
    rwa [value_toS_formula] at h4
  · intro h1 L _ h' f hL hf α β _ _ φ hφ b r ε hr hε ⟨a, ha, h2⟩
    have hf' : ∀ {n : ℕ} (x : Fin n → K), (toHeight hL).toFun (f ∘ x) = H.toFun x := fun x => by
      rw [toHeight_toFun]
      exact (hf x).trans (H.height_fin x)
    have h3 := h1.2 (toHeight hL).toStr (toHeight hL).models_GVFAx (H.toEmb (toHeight hL) f hf')
    have h4 : (φ.value (fn (toHeight hL)) (Sum.elim (f ∘ b) a)) = 0 := by rwa [fn_toHeight]
    have ha' : ∀ j, GVF.ht (fn (toHeight hL)) (a j) ≤ r := by rwa [fn_toHeight]
    obtain ⟨a', h5, h6⟩ := h3.exists_of_value_eq_zero (toHeight hL).toStr.isGauged (isQF_toG hφ) b a
      ((tupleGauge_le_iff_ht (toHeight hL) a hr.le).2 ha')
      ((value_toG (toHeight hL) φ _).trans h4) hε
    refine ⟨a', (tupleGauge_le_iff_ht H a' (by linarith)).1 h5, ?_⟩
    rw [← value_toG]
    exact h6

/-- Let `GVF_e ∪ T` be a model companion of `GVF_e` in the sense of the statement file. Its models
are the existentially closed models of `GVF_e`. -/
theorem models_iff_isExistentiallyClosed {T : Set (GVF.Formula Empty)}
    (hT : GVF.IsModelCompanion.{u} e T) {h : GVF.TupleFun K} (hK : GVF.IsGlobalHeight e h) :
    GVF.Models h T ↔ GVF.IsExistentiallyClosed e h := by
  have h1 := (IsModelCompanion.isExistentiallyClosedModel_iff.{0, 0, u} (isModelCompanion_union hT)
    (fun _ hM => (models_union.1 hM).1) (toHeight hK).toStr)
  rw [← isExistentiallyClosed_iff, models_union_iff, fn_toHeight] at h1
  exact h1.symm

end

/-! ### The linear criterion -/

section

variable {K : Type u} [Field K] {h : GVF.TupleFun K} (hK : GVF.IsGlobalHeight e h)

theorem plucker_eq {m r : ℕ} (Y : Matrix (Fin m) (Fin r) K) :
    (toHeight hK).plucker Y = GVF.pluckerHeight h Y.col :=
  toHeight_height hK _

theorem colSum_eq {m r : ℕ} (Y : Matrix (Fin m) (Fin r) K) :
    (toHeight hK).colSum Y = ∑ j, h (Y.col j) :=
  Finset.sum_congr rfl fun _ _ => toHeight_height hK _

/-- The bound for the heights of bases in the statement file agrees with the one in the library,
where the bases are given by matrices. -/
theorem hasSmallBases_iff {r : ℕ} {c : ℝ} :
    GVF.HasSmallBases h r c ↔ (toHeight hK).DefectLE r c := by
  constructor
  · intro h1 m Y hY ε hε
    let W : Submodule K (Fin m → K) := .span K (Set.range Y.col)
    let v : Basis (Fin r) K W := .span hY
    have hv (j : Fin r) : (v j : Fin m → K) = Y.col j :=
      congrArg Subtype.val (Basis.span_apply hY j)
    obtain ⟨u, hu⟩ := h1 m W v ε hε
    rw [funext hv] at hu
    refine ⟨v.toMatrix u, ?_, ?_⟩
    · have h5 := congrArg Matrix.det (v.toMatrix_mul_toMatrix_flip u)
      rw [Matrix.det_mul, Matrix.det_one] at h5
      exact left_ne_zero_of_mul_eq_one h5
    · have h6 (j : Fin r) : (Y * v.toMatrix u).col j = u j := by
        have h7 := congrArg (Subtype.val : W → Fin m → K) (v.sum_repr (u j))
        rw [← h7]
        funext i
        simp only [Matrix.col_apply, Matrix.mul_apply, Basis.toMatrix_apply, Submodule.coe_sum,
          Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hv]
        exact Finset.sum_congr rfl fun k _ => mul_comm _ _
      rw [colSum_eq, plucker_eq]
      simp only [h6]
      exact hu
  · intro h1 m W v ε hε
    let Y : Matrix (Fin m) (Fin r) K := .of fun i j => (v j : Fin m → K) i
    have hY : LinearIndependent K Y.col :=
      v.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
    obtain ⟨C, hC, h2⟩ := h1 m Y hY ε hε
    rw [colSum_eq, plucker_eq] at h2
    let u : Basis (Fin r) K W := v.map (Matrix.toLinearEquiv v C hC.isUnit)
    have hu (j : Fin r) : (u j : Fin m → K) = (Y * C).col j := by
      have h3 : u j = ∑ k, C k j • v k := by
        rw [Basis.map_apply, Matrix.toLinearEquiv_apply, Matrix.toLin_self]
      rw [h3]
      funext i
      simp only [Matrix.col_apply, Matrix.mul_apply, Submodule.coe_sum, Submodule.coe_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    refine ⟨u, ?_⟩
    simp only [hu]
    exact h2

/-- The condition on systems of linear equations in the statement file agrees with the one in the
library. -/
theorem linearSystems_iff : GVF.IsExistentiallyClosedForLinearSystems e h ↔
    ∀ (L : Type u) [Field L] (H' : GVFHeight e L) (f : K →+* L),
      (∀ {n : ℕ} (x : Fin n → K), H'.toFun (f ∘ x) = (toHeight hK).toFun x) →
        (toHeight hK).LinearEC H' f := by
  constructor
  · intro h1 L _ H' f hf m n D b hb x hx ε hε
    have hf' : GVF.IsEmbedding h (fn H') f := by
      rw [← fn_toHeight hK]
      exact isEmbedding_of_toFun hf
    obtain ⟨y, hy, h2⟩ := h1 L (fn H') f (isGlobalHeight_fn H') hf' m n D b hb x hx ε hε
    exact ⟨y, hy, (toHeight_height hK y).trans_lt h2⟩
  · intro h1 L _ h' f hL hf m n D b hb x hx ε hε
    obtain ⟨y, hy, h2⟩ := h1 L (toHeight hL) f (toHeight_comp hK hL hf) m n D b hb x hx ε hε
    rw [toHeight_height, toHeight_height] at h2
    exact ⟨y, hy, h2⟩

include hK in
/-- The third theorem of the statement file. -/
theorem existentiallyClosed_tfae : List.TFAE [
    GVF.IsExistentiallyClosed e h,
    IsAlgClosed K ∧ (∃ c, 0 < GVF.ht h c) ∧ GVF.IsExistentiallyClosedForLinearSystems e h,
    IsAlgClosed K ∧ (∃ c, 0 < GVF.ht h c) ∧
      ∃ C : ℝ, ∀ r : ℕ, 1 ≤ r → GVF.HasSmallBases h r (C * r * Real.log (r + 1)),
    IsAlgClosed K ∧ (∃ c, 0 < GVF.ht h c) ∧
      ∀ r : ℕ, 1 ≤ r → GVF.HasSmallBases h r (GVF.ht h 2 / Real.log 2 * r * Real.log r)] := by
  have he : 0 ≤ e := (toHeight hK).error_nonneg
  have hpos : (∃ c, 0 < GVF.ht h c) ↔ ∃ c, 0 < (toHeight hK).ht c := by simp only [toHeight_ht]
  have hrho : GVF.ht h 2 / Real.log 2 = (toHeight hK).rho := by rw [GVFHeight.rho, toHeight_ht]
  have h1 : GVF.IsExistentiallyClosed e h ↔ _ :=
    (iff_of_eq (by rw [fn_toHeight hK])).trans (isExistentiallyClosed_iff (toHeight hK))
  simp only [h1, hpos, linearSystems_iff hK, hasSmallBases_iff hK, hrho]
  have key (hA : IsAlgClosed K) (hp : ∃ c, 0 < (toHeight hK).ht c) :=
    BigLift.linear_criterion he (toHeight hK) hp
  tfae_have 1 → 4 := fun h2 =>
    have h3 := GVFHeight.isAlgClosed_and_exists_ht_pos h2
    ⟨h3.1, h3.2, ((key h3.1 h3.2).out 1 4).1 h2⟩
  tfae_have 4 → 3 := fun h2 => ⟨h2.1, h2.2.1, ((key h2.1 h2.2.1).out 4 3).1 h2.2.2⟩
  tfae_have 3 → 2 := fun h2 => ⟨h2.1, h2.2.1, ((key h2.1 h2.2.1).out 3 2).1 h2.2.2⟩
  tfae_have 2 → 1 := fun h2 => ((key h2.1 h2.2.1).out 2 1).1 h2.2.2
  tfae_finish

end

/-- The definitions have the expected example. Let `k` be a field. The algebraic closure of the
field `k(t)` of rational functions has a global height with Archimedean error `0` such that `t` has
the height `1` and all elements of `k` have the height `0`. -/
theorem exists_isGlobalHeight_algebraicClosure (k : Type u) [Field k] :
    ∃ h : GVF.TupleFun (AlgebraicClosure (RatFunc k)), GVF.IsGlobalHeight 0 h ∧
      GVF.ht h (algebraMap (RatFunc k) _ RatFunc.X) = 1 ∧
        ∀ c : k, GVF.ht h (algebraMap (RatFunc k) _ (RatFunc.C c)) = 0 :=
  ⟨fn (heightAlgFun k), isGlobalHeight_fn _, (fn_ht _ _).trans (heightAlgFun_ht_X k), fun c => by
    refine (fn_ht _ _).trans ?_
    change (heightAlgFun k).ht (algebraMap k (AlgFun k) c) = 0
    have h : ![algebraMap k (AlgFun k) c, 1] = algebraMap k (AlgFun k) ∘ ![c, 1] := by
      funext i
      fin_cases i <;> simp
    rw [GVFHeight.ht, h, heightAlgFun_algebraMap k (Function.ne_iff.2 ⟨1, by simp⟩)]⟩

end P0102.Statement

namespace P0102.Statement

variable {e : ℝ}

/-! ### The standard fields

The theory `GVF.standardTheory e` of the statement file has the same models as the theory
`P0102.Tstar e` of the library, because the heights of the standard fields are unique. -/

section

/-- The values of formulas do not change along an isomorphism of fields that preserves the
heights. -/
theorem value_comp_ringEquiv {K : Type v} {L : Type u} [Field K] [Field L] {h : GVF.TupleFun K}
    {h' : GVF.TupleFun L} (f : K ≃+* L)
    (hf : ∀ {ι : Type} [Finite ι] (x : ι → K), h' (f ∘ x) = h x) {α : Type} (φ : GVF.Formula α)
    (x : α → K) : φ.value h' (f ∘ x) = φ.value h x := by
  have hae {β : Type} (y : β → K) (p : MvPolynomial β ℕ) : aeval (f ∘ y) p = f (aeval y p) := by
    rw [aeval_def, show algebraMap ℕ L = (f : K →+* L).comp (algebraMap ℕ K) from
      Subsingleton.elim _ _]
    exact (map_aeval y (f : K →+* L) p).symm
  have hht (c : K) : GVF.ht h' (f c) = GVF.ht h c := by
    rw [GVF.ht, GVF.ht, ← hf]
    congr 1
    funext i
    fin_cases i <;> simp
  induction φ with
  | height p =>
    simp only [GVF.Formula.value]
    rw [← hf]
    exact congrArg _ (funext fun i => hae x (p i))
  | eq p q =>
    simp only [GVF.Formula.value]
    rw [hae, hae, f.injective.eq_iff]
  | conn w φ ih =>
    simp only [GVF.Formula.value]
    exact congrArg _ (funext fun i => ih i x)
  | sup β g φ ih =>
    simp only [GVF.Formula.value]
    have hs : Function.Surjective fun y : β → K => (f ∘ y : β → L) := fun y =>
      ⟨f.symm ∘ y, funext fun j => f.apply_symm_apply (y j)⟩
    rw [← hs.iSup_comp]
    refine congrArg _ (iSup_congr fun y => ?_)
    rw [← Sum.comp_elim, ih]
    simp only [Function.comp_apply, hht]
  | inf β g φ ih =>
    simp only [GVF.Formula.value]
    have hs : Function.Surjective fun y : β → K => (f ∘ y : β → L) := fun y =>
      ⟨f.symm ∘ y, funext fun j => f.apply_symm_apply (y j)⟩
    rw [← hs.iInf_comp]
    refine congrArg _ (iInf_congr fun y => ?_)
    rw [← Sum.comp_elim, ih]
    simp only [Function.comp_apply, hht]

variable {K : Type u} [Field K]

theorem GVFHeight.ext_toFun {e : ℝ} {H H' : GVFHeight e K}
    (h : ∀ {n : ℕ} (x : Fin n → K), H.toFun x = H'.toFun x) : H = H' := by
  have h' : @GVFHeight.toFun e K _ H = @GVFHeight.toFun e K _ H' := by
    funext n x
    exact h x
  cases H
  cases H'
  congr

/-- Two global heights in the sense of the statement file that agree as heights of the library
are equal. -/
theorem eq_of_toFun_eq {e' : ℝ} {h h' : GVF.TupleFun K} (hK : GVF.IsGlobalHeight e h)
    (hK' : GVF.IsGlobalHeight e' h')
    (H : ∀ {n : ℕ} (x : Fin n → K), (toHeight hK).toFun x = (toHeight hK').toFun x) : h = h' := by
  rw [← fn_toHeight hK, ← fn_toHeight hK']
  unfold fn GVFHeight.height
  congr
  funext ι _ x
  exact H _

end

/-- A global height on the algebraic closure of `𝔽_p(t)` is determined by the height of `t`. -/
theorem toFun_eq_of_ht_X (p : ℕ) [Fact p.Prime] {e' : ℝ} (H : GVFHeight e (AlgFun (ZMod p)))
    (H' : GVFHeight e' (AlgFun (ZMod p)))
    (h : H.ht (algebraMap (RatFunc (ZMod p)) (AlgFun (ZMod p)) RatFunc.X) =
      H'.ht (algebraMap (RatFunc (ZMod p)) (AlgFun (ZMod p)) RatFunc.X)) {n : ℕ}
    (x : Fin n → AlgFun (ZMod p)) : H.toFun x = H'.toFun x :=
  GVFHeight.toFun_eq_of_ht (k := ZMod p) (algebraMap (RatFunc (ZMod p)) (AlgFun (ZMod p)) RatFunc.X)
    H H' (fun c => H.ht_map_zmod_eq_zero p (algebraMap (ZMod p) (AlgFun (ZMod p))) c)
    (fun c => H'.ht_map_zmod_eq_zero p (algebraMap (ZMod p) (AlgFun (ZMod p))) c) h x

/-- The theory `T*_e` of the statement file and the theory `P0102.Tstar e` of the library have the
same models. -/
theorem models_standardTheory_iff {K : Type u} [Field K] (H : GVFHeight e K) :
    GVF.Models (fn H) (GVF.standardTheory e) ↔ Models H.toStr (Tstar e) := by
  have he := H.error_nonneg
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  constructor
  · intro hM φ hφ
    rw [← value_toS_sentence H φ]
    refine hM _ ⟨fun p _ h hh h1 => ?_, fun h hh h2 => ?_⟩
    · rw [← fn_toHeight hh, value_toS_sentence, ← hφ.1 p, ← valueIn_stdF p he φ]
      have h3 : toHeight hh = (heightStdF p).ofLE he := GVFHeight.ext_toFun fun x =>
        toFun_eq_of_ht_X p _ (heightStdF p)
          (((toHeight_ht hh _).trans h1).trans (heightAlgFun_ht_X (ZMod p)).symm) x
      rw [h3]
      rfl
    · have ha : 0 < GVF.ht h 2 / Real.log 2 := div_pos h2 hl
      have h3 : GVF.ht h 2 / Real.log 2 * Real.log 2 = GVF.ht h 2 := div_mul_cancel₀ _ hl.ne'
      have h4 : GVF.ht h 2 / Real.log 2 * Real.log 2 ≤ e := by
        rw [h3, ← toHeight_ht hh, GVFHeight.ht, ← one_add_one_eq_two]
        exact (toHeight hh).toFun_two_one_le
      rw [← fn_toHeight hh, value_toS_sentence, ← hφ.2 _ ha h4, ← valueIn_stdQ ha h4 φ]
      have h5 : toHeight hh = heightStdQ ha h4 := GVFHeight.ext_toFun fun x =>
        GVFHeight.toFun_eq_of_ht_two _ _ (by
          rw [toHeight_ht, heightStdQ_ht, weilHeight_ht_two, h3]) x
      rw [h5]
      rfl
  · intro hM σ hσ
    rw [← valueIn_toG]
    refine hM _ ⟨fun p _ => ?_, fun a ha h' => ?_⟩
    · rw [← valueIn_stdF p he, stdF, valueIn_toG]
      refine hσ.1 p _ (isGlobalHeight_fn _) ?_
      rw [fn_ht]
      exact heightAlgFun_ht_X (ZMod p)
    · rw [← valueIn_stdQ ha h', stdQ, valueIn_toG]
      refine hσ.2 _ (isGlobalHeight_fn _) ?_
      rw [fn_ht, heightStdQ_ht, weilHeight_ht_two]
      exact mul_pos ha hl

/-- The bound for the bases over the field of algebraic numbers, in the form of the statement
file. -/
def QbarSmallBases (e : ℝ) : Prop :=
  ∀ h : GVF.TupleFun (AlgebraicClosure ℚ), GVF.IsGlobalHeight e h → 0 < GVF.ht h 2 →
    ∀ r : ℕ, 1 ≤ r → GVF.HasSmallBases h r (GVF.ht h 2 / Real.log 2 * r * Real.log r)

theorem standardDefectLE_of_qbarSmallBases (hQ : QbarSmallBases e) : StandardDefectLE e := by
  intro k _ h hS r hr
  rcases hS with ⟨p, hp, he, hS⟩ | ⟨a, ha, hae, hS⟩
  · exact defectLE_of_toStr_eq_stdF h p he hS r
  · have h0 := hQ (fn (heightStdQ ha hae)) (isGlobalHeight_fn _) (by
      rw [fn_ht, heightStdQ_ht, weilHeight_ht_two]
      exact mul_pos ha (Real.log_pos one_lt_two)) r hr
    rw [hasSmallBases_iff (isGlobalHeight_fn _), toHeight_fn, fn_ht] at h0
    have h2 : h.rho = (heightStdQ ha hae).rho := by
      obtain ⟨f, -⟩ := exists_emb_surjective hS
      exact (GVFHeight.rho_eq_of_ringHom h (f := GVFHeight.ringHomOfEmb f)
        fun x => GVFHeight.toFun_ringHomOfEmb f x).symm
    rw [h2]
    exact h0.of_toStr_eq hS

theorem qbarSmallBases_of_isModelCompanion
    (hT : GVF.IsModelCompanion.{u} e (GVF.standardTheory e)) : QbarSmallBases e := by
  intro h hh h2 r hr
  let f : ULift.{u} (AlgebraicClosure ℚ) ≃+* AlgebraicClosure ℚ := ULift.ringEquiv
  let H := (toHeight hh).comap (f : ULift.{u} (AlgebraicClosure ℚ) →+* AlgebraicClosure ℚ)
  have hf {ι : Type} [Finite ι] (x : ι → ULift.{u} (AlgebraicClosure ℚ)) :
      h (f ∘ x) = fn H x := by
    rw [← toHeight_height hh]
    exact (GVFHeight.height_comp_ringHom (H := H) (H' := toHeight hh)
      (f := (f : ULift.{u} (AlgebraicClosure ℚ) →+* AlgebraicClosure ℚ)) (fun _ => rfl) x)
  have hM : GVF.Models (fn H) (GVF.standardTheory e) := fun σ hσ => by
    have h1 := value_comp_ringEquiv f hf σ Empty.elim
    rw [← h1, show (f ∘ Empty.elim : Empty → AlgebraicClosure ℚ) = Empty.elim from
      funext fun i => i.elim]
    exact hσ.2 h hh h2
  have hec := (models_iff_isExistentiallyClosed hT (isGlobalHeight_fn H)).1 hM
  have h30 := (existentiallyClosed_tfae (isGlobalHeight_fn H)).out 1 4
  have h3 := (h30.1 hec).2.2 r hr
  rw [hasSmallBases_iff (isGlobalHeight_fn H), toHeight_fn] at h3
  rw [hasSmallBases_iff hh]
  have h4 : GVF.ht (fn H) 2 = GVF.ht h 2 := by
    rw [fn_ht, GVFHeight.comap_ht, map_ofNat, toHeight_ht]
  rw [h4] at h3
  refine GVFHeight.DefectLE.of_surjective (φ := (f.symm : AlgebraicClosure ℚ →+* _))
    (fun x => ?_) f.symm.surjective h3
  change (toHeight hh).toFun (f ∘ (f.symm ∘ x)) = _
  exact congrArg _ (funext fun i => f.apply_symm_apply (x i))

/-- The theory `T*_e` is a model companion of `GVF_e` if and only if the field of algebraic
numbers has bases with the bound `ρ r log r`, for all its heights with `ht 2 ≤ e`. -/
theorem standardTheory_isModelCompanion_iff (he : 0 ≤ e) :
    GVF.IsModelCompanion.{u} e (GVF.standardTheory e) ↔ QbarSmallBases e := by
  refine ⟨qbarSmallBases_of_isModelCompanion, fun hQ => ?_⟩
  have hD := standardDefectLE_of_qbarSmallBases hQ
  exact isModelCompanion_of (hD.main he) (models_GVFAx_of_isModelCompanion he (hD.main he))
    fun H => models_standardTheory_iff H

/-- With the bound for the first minimum of Hermitian adelic bundles over number fields
(`P0102.FirstMinimum`: a theorem of the literature, which is not proved in these files), the theory
`T*_e` is a model companion of `GVF_e` for every `e ≥ 0`. This is Theorem 1.7(a) of the paper, with
the theorem that the paper cites in Appendix A as a hypothesis. -/
theorem standardTheory_isModelCompanion_of_firstMinimum (hFM : FirstMinimum) (he : 0 ≤ e) :
    GVF.IsModelCompanion.{u} e (GVF.standardTheory e) :=
  isModelCompanion_of ((hFM.standardDefectLE e).main he)
    (models_GVFAx_of_isModelCompanion he ((hFM.standardDefectLE e).main he))
    fun H => models_standardTheory_iff H

theorem qbarSmallBases_zero : QbarSmallBases 0 := fun h hh h2 => by
  have h1 := (toHeight hh).toFun_two_one_le
  rw [one_add_one_eq_two] at h1
  exact absurd ((toHeight_ht hh 2).symm.trans_le h1) (not_le.2 h2)

/-- The heights of the standard fields are unique. -/
theorem standard_height_unique :
    (∀ (p : ℕ) [Fact p.Prime] (e e' : ℝ)
      (h h' : GVF.TupleFun (AlgebraicClosure (RatFunc (ZMod p)))),
      GVF.IsGlobalHeight e h → GVF.IsGlobalHeight e' h' →
      GVF.ht h (algebraMap (RatFunc (ZMod p)) _ RatFunc.X) =
        GVF.ht h' (algebraMap (RatFunc (ZMod p)) _ RatFunc.X) → h = h') ∧
    ∀ (e e' : ℝ) (h h' : GVF.TupleFun (AlgebraicClosure ℚ)),
      GVF.IsGlobalHeight e h → GVF.IsGlobalHeight e' h' → GVF.ht h 2 = GVF.ht h' 2 → h = h' := by
  refine ⟨fun p _ e e' h h' hh hh' h1 => eq_of_toFun_eq hh hh' fun x => ?_,
    fun e e' h h' hh hh' h1 => eq_of_toFun_eq hh hh' fun x => ?_⟩
  · exact toFun_eq_of_ht_X p _ _ (by rw [toHeight_ht, toHeight_ht, h1]) x
  · exact GVFHeight.toFun_eq_of_ht_two _ _ (by rw [toHeight_ht, toHeight_ht, h1]) x

end P0102.Statement

namespace P0102.Statement

variable {e : ℝ}

/-! ### The sentences of Appendix B -/

section Cut

variable {R : ℕ} {t : ℝ}

theorem cut_apply : GVF.cut R t = max 0 (min 1 (R + 1 - |t|)) := rfl

theorem cut_nonneg : 0 ≤ GVF.cut R t := le_max_left _ _

theorem cut_le_one : GVF.cut R t ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem cut_eq_one (h : |t| ≤ R) : GVF.cut R t = 1 := by
  rw [cut_apply, min_eq_left (by linarith)]
  exact max_eq_right zero_le_one

theorem abs_lt_of_cut_pos (h : 0 < GVF.cut R t) : |t| < R + 1 := by
  by_contra! h1
  rw [cut_apply, max_eq_left ((min_le_right _ _).trans (by linarith))] at h
  exact lt_irrefl _ h

end Cut

theorem mul_le_one_of {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_mul_of_nonneg_right ha hb0).trans ((one_mul b).le.trans hb)

section Sup

variable {ι : Type*} [Nonempty ι] {g : ι → ℝ}

theorem max_iSup_eq (hg0 : ∀ y, 0 ≤ g y) (hg1 : ∀ y, g y ≤ 1) : max 0 (⨆ y, g y) = ⨆ y, g y :=
  max_eq_right ((hg0 (Classical.arbitrary ι)).trans (le_ciSup ⟨1, Set.forall_mem_range.2 hg1⟩ _))

theorem iSup_le_one (hg1 : ∀ y, g y ≤ 1) : ⨆ y, g y ≤ 1 := ciSup_le hg1

theorem iSup_eq_zero_iff (hg0 : ∀ y, 0 ≤ g y) (hg1 : ∀ y, g y ≤ 1) :
    ⨆ y, g y = 0 ↔ ∀ y, g y = 0 := by
  refine ⟨fun h y => le_antisymm ?_ (hg0 y), fun h => ?_⟩
  · exact h ▸ le_ciSup ⟨1, Set.forall_mem_range.2 hg1⟩ y
  · rw [show g = fun _ => 0 from funext h, ciSup_const]

theorem one_le_iSup_iff (hg1 : ∀ y, g y ≤ 1) :
    1 ≤ ⨆ y, g y ↔ ∀ ε : ℝ, 0 < ε → ∃ y, 1 - ε < g y := by
  refine ⟨fun h ε hε => ?_, fun h => ?_⟩
  · exact exists_lt_of_lt_ciSup (lt_of_lt_of_le (by linarith) h)
  · refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨y, hy⟩ := h ε hε
    have := le_ciSup ⟨1, Set.forall_mem_range.2 hg1⟩ y
    linarith

end Sup

variable {K : Type u} [Field K] {h : GVF.TupleFun K}

theorem aeval_vec2 {α : Type} (v : α → K) (p q : MvPolynomial α ℕ) :
    (fun i => aeval v (![p, q] i)) = ![aeval v p, aeval v q] := by
  funext i
  fin_cases i <;> rfl

open Classical in
theorem value_alpha (n L : ℕ) : (GVF.alpha n L).value h Empty.elim =
    max 0 (⨆ a : Fin n → K, GVF.cut L (⨆ j, GVF.ht h (a j)) * (GVF.cut L (GVF.ht h 2) *
      (1 - max 0 (⨆ x : Fin 1 → K, GVF.cut (2 * n * (L + 1)) (⨆ j, GVF.ht h (x j)) *
        (1 - if x 0 ^ n + ∑ i, a i * x 0 ^ (i : ℕ) = 0 then 0 else 1))))) := by
  simp only [GVF.alpha, GVF.Formula.value, GVF.monic, aeval_vec2, map_add, map_mul, map_pow,
    map_sum, aeval_X, map_zero, map_one, Sum.elim_inl, Sum.elim_inr, ContinuousMap.coe_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one, one_add_one_eq_two]
  simp only [map_ofNat]
  rfl

theorem value_iota : GVF.iota.value h Empty.elim =
    1 - max 0 (⨆ x : Fin 1 → K, GVF.cut 2 (⨆ j, GVF.ht h (x j)) *
      (1 - min 1 |GVF.ht h (x 0) - 1|)) := by
  simp only [GVF.iota, GVF.Formula.value, aeval_vec2, aeval_X, map_one, Sum.elim_inr,
    ContinuousMap.coe_mk, Matrix.cons_val_zero]
  rfl

section

variable (hK : GVF.IsGlobalHeight e h)

include hK

theorem ht_nonneg' (c : K) : 0 ≤ GVF.ht h c := (toHeight_ht hK c) ▸ (toHeight hK).ht_nonneg c

theorem iSup_ht_nonneg {β : Type} [Finite β] (y : β → K) : 0 ≤ ⨆ j, GVF.ht h (y j) :=
  Real.iSup_nonneg fun j => ht_nonneg' hK (y j)

omit hK in
theorem ht_le_iSup {β : Type} [Finite β] (y : β → K) (j : β) :
    GVF.ht h (y j) ≤ ⨆ j, GVF.ht h (y j) :=
  le_ciSup (Finite.bddAbove_range fun j => GVF.ht h (y j)) j

/-- A natural number `L ≥ 1` that bounds the height of `2` and the heights of the entries of a
tuple. -/
theorem exists_nat_bound {β : Type} [Finite β] (y : β → K) :
    ∃ L : ℕ, 1 ≤ L ∧ GVF.cut L (⨆ j, GVF.ht h (y j)) = 1 ∧ GVF.cut L (GVF.ht h 2) = 1 := by
  obtain ⟨L, hL⟩ := exists_nat_ge (max (⨆ j, GVF.ht h (y j)) (GVF.ht h 2))
  refine ⟨L + 1, Nat.succ_pos L, cut_eq_one ?_, cut_eq_one ?_⟩
  · rw [abs_of_nonneg (iSup_ht_nonneg hK y)]
    push_cast
    linarith [le_max_left (⨆ j, GVF.ht h (y j)) (GVF.ht h 2)]
  · rw [abs_of_nonneg (ht_nonneg' hK 2)]
    push_cast
    linarith [le_max_right (⨆ j, GVF.ht h (y j)) (GVF.ht h 2)]

open Classical in
/-- The meaning of the sentences `α_{n,L}` for one `n`. -/
theorem value_alpha_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) :
    (∀ L : ℕ, 1 ≤ L → (GVF.alpha n L).value h Empty.elim = 0) ↔
      ∀ a : Fin n → K, ∃ z : K, z ^ n + ∑ i, a i * z ^ (i : ℕ) = 0 := by
  have : NeZero n := ⟨Nat.one_le_iff_ne_zero.1 hn⟩
  let H := toHeight hK
  have hG0 (L : ℕ) (a : Fin n → K) (x : Fin 1 → K) :
      0 ≤ GVF.cut (2 * n * (L + 1)) (⨆ j, GVF.ht h (x j)) *
        (1 - if x 0 ^ n + ∑ i, a i * x 0 ^ (i : ℕ) = 0 then 0 else 1) :=
    mul_nonneg cut_nonneg (by split_ifs <;> norm_num)
  have hG1 (L : ℕ) (a : Fin n → K) (x : Fin 1 → K) :
      GVF.cut (2 * n * (L + 1)) (⨆ j, GVF.ht h (x j)) *
        (1 - if x 0 ^ n + ∑ i, a i * x 0 ^ (i : ℕ) = 0 then 0 else 1) ≤ 1 :=
    mul_le_one_of cut_le_one (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
  have hF0 (L : ℕ) (a : Fin n → K) : 0 ≤ GVF.cut L (⨆ j, GVF.ht h (a j)) *
      (GVF.cut L (GVF.ht h 2) * (1 - max 0 (⨆ x : Fin 1 → K,
        GVF.cut (2 * n * (L + 1)) (⨆ j, GVF.ht h (x j)) *
          (1 - if x 0 ^ n + ∑ i, a i * x 0 ^ (i : ℕ) = 0 then 0 else 1)))) := by
    rw [max_iSup_eq (hG0 L a) (hG1 L a)]
    exact mul_nonneg cut_nonneg (mul_nonneg cut_nonneg (sub_nonneg.2 (iSup_le_one (hG1 L a))))
  have hF1 (L : ℕ) (a : Fin n → K) : GVF.cut L (⨆ j, GVF.ht h (a j)) *
      (GVF.cut L (GVF.ht h 2) * (1 - max 0 (⨆ x : Fin 1 → K,
        GVF.cut (2 * n * (L + 1)) (⨆ j, GVF.ht h (x j)) *
          (1 - if x 0 ^ n + ∑ i, a i * x 0 ^ (i : ℕ) = 0 then 0 else 1)))) ≤ 1 := by
    have h1 : 0 ≤ max 0 (⨆ x : Fin 1 → K, GVF.cut (2 * n * (L + 1)) (⨆ j, GVF.ht h (x j)) *
        (1 - if x 0 ^ n + ∑ i, a i * x 0 ^ (i : ℕ) = 0 then 0 else 1)) := le_max_left _ _
    exact mul_le_one_of cut_le_one (mul_nonneg cut_nonneg (by
      rw [max_iSup_eq (hG0 L a) (hG1 L a)]
      exact sub_nonneg.2 (iSup_le_one (hG1 L a))))
      (mul_le_one_of cut_le_one (by
        rw [max_iSup_eq (hG0 L a) (hG1 L a)]
        exact sub_nonneg.2 (iSup_le_one (hG1 L a))) (by linarith))
  have hval (L : ℕ) : (GVF.alpha n L).value h Empty.elim = 0 ↔ ∀ a : Fin n → K,
      GVF.cut L (⨆ j, GVF.ht h (a j)) * (GVF.cut L (GVF.ht h 2) *
        (1 - ⨆ x : Fin 1 → K, GVF.cut (2 * n * (L + 1)) (⨆ j, GVF.ht h (x j)) *
          (1 - if x 0 ^ n + ∑ i, a i * x 0 ^ (i : ℕ) = 0 then 0 else 1))) = 0 := by
    rw [value_alpha, max_iSup_eq (hF0 L) (hF1 L), iSup_eq_zero_iff (hF0 L) (hF1 L)]
    exact forall_congr' fun a => by rw [max_iSup_eq (hG0 L a) (hG1 L a)]
  constructor
  · intro hall a
    obtain ⟨L, hL, h1, h2⟩ := exists_nat_bound hK a
    have h3 := (hval L).1 (hall L hL) a
    rw [h1, h2, one_mul, one_mul, sub_eq_zero] at h3
    obtain ⟨x, hx⟩ := (one_le_iSup_iff (hG1 L a)).1 h3.le 1 one_pos
    refine ⟨x 0, ?_⟩
    by_contra h4
    rw [ite_eq_right h4, sub_self, mul_zero] at hx
    exact lt_irrefl _ hx
  · intro hroot L hL
    refine (hval L).2 fun a => ?_
    by_cases h1 : GVF.cut L (⨆ j, GVF.ht h (a j)) = 0
    · rw [h1, zero_mul]
    by_cases h2 : GVF.cut L (GVF.ht h 2) = 0
    · rw [h2, zero_mul, mul_zero]
    have h1' := abs_lt_of_cut_pos (lt_of_le_of_ne cut_nonneg (Ne.symm h1))
    have h2' := abs_lt_of_cut_pos (lt_of_le_of_ne cut_nonneg (Ne.symm h2))
    rw [abs_of_nonneg (iSup_ht_nonneg hK a)] at h1'
    rw [abs_of_nonneg (ht_nonneg' hK 2)] at h2'
    obtain ⟨z, hz⟩ := hroot a
    have h3 := H.tight.ht_le_of_root a hz
    have h4 : H.tight.height (fun i : Option (Fin n) => i.elim 1 a) ≤ n * ((L : ℝ) + 1) := by
      refine (H.tight.height_option_le_sum_ht a).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ ((L : ℝ) + 1) fun j _ => ?_).trans
        (le_of_eq (by simp; ring))
      exact ((toHeight_ht hK (a j)).le.trans (ht_le_iSup a j)).trans h1'.le
    have h5 : Real.logb 2 n * H.ht 2 ≤ n * ((L : ℝ) + 1) := by
      have h6 := H.rho_mul_log_le n
      rw [GVFHeight.rho, div_mul_eq_mul_div, mul_div_assoc] at h6
      rw [mul_comm]
      refine h6.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n))
      exact (toHeight_ht hK 2).le.trans h2'.le
    have h7 : GVF.ht h z ≤ 2 * n * ((L : ℝ) + 1) := by
      rw [← toHeight_ht hK]
      change H.tight.ht z ≤ _
      linarith
    have h8 : (1 : ℝ) ≤ ⨆ x : Fin 1 → K, GVF.cut (2 * n * (L + 1)) (⨆ j, GVF.ht h (x j)) *
        (1 - if x 0 ^ n + ∑ i, a i * x 0 ^ (i : ℕ) = 0 then 0 else 1) := by
      refine le_trans (le_of_eq ?_) (le_ciSup ⟨1, Set.forall_mem_range.2 (hG1 L a)⟩ fun _ => z)
      rw [ite_eq_left hz, sub_zero, mul_one, ciSup_const, cut_eq_one]
      rw [abs_of_nonneg (ht_nonneg' hK z)]
      push_cast
      exact h7
    rw [le_antisymm (iSup_le_one (hG1 L a)) h8, sub_self, mul_zero, mul_zero]

/-- The meaning of the sentences `α_{n,L}`. -/
theorem value_alpha_eq_zero_iff_isAlgClosed :
    (∀ n L : ℕ, 1 ≤ n → 1 ≤ L → (GVF.alpha n L).value h Empty.elim = 0) ↔ IsAlgClosed K := by
  have key : (∀ n L : ℕ, 1 ≤ n → 1 ≤ L → (GVF.alpha n L).value h Empty.elim = 0) ↔
      ∀ n : ℕ, 1 ≤ n → ∀ a : Fin n → K, ∃ z : K, z ^ n + ∑ i, a i * z ^ (i : ℕ) = 0 :=
    ⟨fun h1 n hn => (value_alpha_eq_zero_iff hK hn).1 fun L hL => h1 n L hn hL,
      fun h1 n L hn hL => (value_alpha_eq_zero_iff hK hn).2 (h1 n hn) L hL⟩
  rw [key]
  refine ⟨fun h => IsAlgClosed.of_exists_root _ fun p hp hp' => ?_, fun _ n hn a => ?_⟩
  · obtain ⟨z, hz⟩ := h p.natDegree hp'.natDegree_pos fun j => p.coeff j
    refine ⟨z, ?_⟩
    rw [hp.as_sum, Finset.sum_range]
    simpa [Polynomial.eval_finsetSum] using hz
  · have h1 := Polynomial.degree_sum_fin_lt a
    have h2 := (Polynomial.degree_add_eq_left_of_degree_lt
      (h1.trans_eq (Polynomial.degree_X_pow (R := K) n).symm)).trans (Polynomial.degree_X_pow n)
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _
      (h2.trans_ne (Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 hn)))
    exact ⟨z, by simpa [Polynomial.IsRoot, Polynomial.eval_finsetSum] using hz⟩

/-- The meaning of the sentence `ι`. -/
theorem value_iota_eq_zero_iff [IsAlgClosed K] :
    GVF.iota.value h Empty.elim = 0 ↔ ∃ c, 0 < GVF.ht h c := by
  let H := toHeight hK
  have hg0 (x : Fin 1 → K) : 0 ≤ GVF.cut 2 (⨆ j, GVF.ht h (x j)) *
      (1 - min 1 |GVF.ht h (x 0) - 1|) :=
    mul_nonneg cut_nonneg (sub_nonneg.2 (min_le_left _ _))
  have hg1 (x : Fin 1 → K) : GVF.cut 2 (⨆ j, GVF.ht h (x j)) *
      (1 - min 1 |GVF.ht h (x 0) - 1|) ≤ 1 :=
    mul_le_one_of cut_le_one (sub_nonneg.2 (min_le_left _ _))
      (by linarith [le_min zero_le_one (abs_nonneg (GVF.ht h (x 0) - 1))])
  rw [value_iota, max_iSup_eq hg0 hg1, sub_eq_zero]
  constructor
  · intro h1
    obtain ⟨x, hx⟩ := (one_le_iSup_iff hg1).1 h1.le 1 one_pos
    refine ⟨x 0, ?_⟩
    have h2 : 0 < 1 - min 1 |GVF.ht h (x 0) - 1| := by
      by_contra h3
      have h4 := mul_nonpos_of_nonneg_of_nonpos (cut_nonneg (R := 2)
        (t := ⨆ j, GVF.ht h (x j))) (not_lt.1 h3)
      linarith
    have h3 : |GVF.ht h (x 0) - 1| < 1 := by
      by_contra h3
      rw [min_eq_left (not_lt.1 h3)] at h2
      exact lt_irrefl _ (h2.trans_eq (sub_self 1))
    linarith [(abs_lt.1 h3).1]
  · rintro ⟨c, hc⟩
    refine le_antisymm ((one_le_iSup_iff hg1).2 fun ε hε => ?_) (iSup_le_one hg1)
    rw [← toHeight_ht hK] at hc
    obtain ⟨y, hy⟩ := H.exists_ht_mem_Ioo hc (le_max_left 0 (1 - ε)) (r := max 0 (1 - ε)) (s := 1)
      (max_lt zero_lt_one (by linarith))
    rw [toHeight_ht hK] at hy
    refine ⟨fun _ => y, ?_⟩
    have h1 := hy.1
    have h2 := hy.2
    have h3 : |GVF.ht h y - 1| = 1 - GVF.ht h y := by
      rw [abs_of_nonpos (by linarith)]
      ring
    rw [ciSup_const, cut_eq_one (by
      rw [abs_of_nonneg (ht_nonneg' hK y)]
      push_cast
      linarith), one_mul, h3, min_eq_right (by linarith [le_max_left 0 (1 - ε)])]
    linarith [le_max_right 0 (1 - ε)]

end

end P0102.Statement

namespace P0102.Statement

variable {e : ℝ}

/-! ### The conditions `(B_{k,m})` -/

section Matrices

variable {K : Type u} [Field K] {r n : ℕ}

/-- The matrix with the identity matrix above `B`, with the rows indexed by `Fin (r + n)`, is the
one of the library up to the names of the rows. -/
theorem stack_apply (B : Matrix (Fin n) (Fin r) K) (i : Fin (r + n)) (j : Fin r) :
    GVF.stack B i j =
      Matrix.fromRows (1 : Matrix (Fin r) (Fin r) K) B (finSumFinEquiv.symm i) j := by
  refine Fin.addCases (fun i' => ?_) (fun i' => ?_) i
  · simp [GVF.stack, Matrix.one_apply]
  · simp [GVF.stack]

theorem stack_mul_apply (B : Matrix (Fin n) (Fin r) K) (C : Matrix (Fin r) (Fin r) K)
    (i : Fin (r + n)) (j : Fin r) : (GVF.stack B * C) i j =
      (Matrix.fromRows (1 : Matrix (Fin r) (Fin r) K) B * C) (finSumFinEquiv.symm i) j := by
  simp only [Matrix.mul_apply, stack_apply]

theorem aeval_stack {σ : Type} (w : σ → K) (B : Matrix (Fin n) (Fin r) (MvPolynomial σ ℕ))
    (i : Fin (r + n)) (j : Fin r) :
    aeval w (GVF.stack B i j) = GVF.stack (B.map (aeval w)) i j := by
  refine Fin.addCases (fun i' => ?_) (fun i' => ?_) i
  · simp [GVF.stack, apply_ite (aeval w)]
  · simp [GVF.stack]

theorem aeval_stack_mul {σ : Type} (w : σ → K) (B : Matrix (Fin n) (Fin r) (MvPolynomial σ ℕ))
    (C : Matrix (Fin r) (Fin r) (MvPolynomial σ ℕ)) (i : Fin (r + n)) (j : Fin r) :
    aeval w ((GVF.stack B * C) i j) =
      (GVF.stack (B.map (aeval w)) * C.map (aeval w)) i j := by
  simp only [Matrix.mul_apply, map_sum, map_mul, aeval_stack, Matrix.map_apply]

/-- If `z` has the value `-1`, then the term `det_z` has the value of the determinant. -/
theorem aeval_detZ {σ : Type} (w : σ → K) {z : MvPolynomial σ ℕ} (hz : aeval w z = -1)
    (M : Matrix (Fin r) (Fin r) (MvPolynomial σ ℕ)) :
    aeval w (GVF.detZ z M) = (M.map (aeval w)).det := by
  rw [GVF.detZ, Matrix.det_apply, map_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [map_mul, map_prod]
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h
  · simp [h]
  · simp [h, hz]

variable {e : ℝ} (H : GVFHeight e K)

/-- The height of the minors does not change if they are taken only for the sets of `r` rows, in
increasing order, instead of all maps from the columns to the rows. -/
theorem height_minors_subsets {m : ℕ} (Y : Matrix (Fin m) (Fin r) K) :
    H.height (fun s : {s : Finset (Fin m) // s.card = r} =>
      (Y.submatrix (s.1.orderEmbOfFin s.2) id).det) = H.height (minors Y) := by
  refine le_antisymm ?_ (H.height_le_of_forall fun f => ?_)
  · exact H.height_comp_le
      (fun s : {s : Finset (Fin m) // s.card = r} => (s.1.orderEmbOfFin s.2 : Fin r → Fin m))
      (minors Y)
  · by_cases hf : Function.Injective f
    · right
      have hs : (Finset.univ.map ⟨f, hf⟩).card = r := by simp
      have hmem (i : Fin r) : ∃ l, (Finset.univ.map ⟨f, hf⟩).orderEmbOfFin hs l = f i := by
        have h1 : f i ∈ Set.range ((Finset.univ.map ⟨f, hf⟩).orderEmbOfFin hs) := by
          rw [Finset.range_orderEmbOfFin]
          simp
        exact h1
      choose τ hτ using hmem
      have hinj : Function.Injective τ := fun i j hij => hf (by rw [← hτ i, ← hτ j, hij])
      let τ' : Equiv.Perm (Fin r) := Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hinj)
      refine ⟨⟨_, hs⟩, ?_⟩
      have h2 : Y.submatrix f id =
          (Y.submatrix ((Finset.univ.map ⟨f, hf⟩).orderEmbOfFin hs) id).submatrix τ' id := by
        ext i j
        simp only [Matrix.submatrix_apply, id]
        exact congrArg (Y · j) (hτ i).symm
      rw [minors, h2, Matrix.det_permute]
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ') with h | h
      · left
        simp [h]
      · right
        simp [h]
    · left
      obtain ⟨i, j, hij, hne⟩ : ∃ i j, f i = f j ∧ i ≠ j := by
        simpa [Function.Injective] using hf
      exact Matrix.det_zero_of_row_eq hne (funext fun l => by simp [hij])

end Matrices

section Bridge

variable {K : Type u} [Field K] {h : GVF.TupleFun K} (hK : GVF.IsGlobalHeight e h) {r n : ℕ}

include hK

theorem colSum_stack (B : Matrix (Fin n) (Fin r) K) (C : Matrix (Fin r) (Fin r) K) :
    ∑ j, h (fun i => (GVF.stack B * C) i j) =
      (toHeight hK).colSum (Matrix.fromRows (1 : Matrix (Fin r) (Fin r) K) B * C) := by
  rw [GVFHeight.colSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : (fun i => (GVF.stack B * C) i j) =
      (fun i => (Matrix.fromRows (1 : Matrix (Fin r) (Fin r) K) B * C) i j) ∘
        finSumFinEquiv.symm := funext fun i => stack_mul_apply B C i j
  rw [toHeight_height hK, h1, hK.comp_equiv]

theorem plucker_stack (B : Matrix (Fin n) (Fin r) K) :
    GVF.pluckerHeight h (fun j i => GVF.stack B i j) =
      (toHeight hK).plucker (Matrix.fromRows (1 : Matrix (Fin r) (Fin r) K) B) := by
  have h1 : (fun s : Fin r → Fin (r + n) => (Matrix.of fun i j => GVF.stack B (s i) j).det) =
      minors (Matrix.fromRows (1 : Matrix (Fin r) (Fin r) K) B) ∘
        (Equiv.arrowCongr (Equiv.refl (Fin r)) finSumFinEquiv.symm) := funext fun s =>
    congrArg Matrix.det (by
      ext i j
      exact stack_apply B (s i) j)
  rw [GVF.pluckerHeight, h1, hK.comp_equiv, GVFHeight.plucker, toHeight_height hK]

theorem plucker_stack_subsets (B : Matrix (Fin n) (Fin r) K) :
    h (fun s : {s : Finset (Fin (r + n)) // s.card = r} =>
      ((GVF.stack B).submatrix (s.1.orderEmbOfFin s.2) id).det) =
      (toHeight hK).plucker (Matrix.fromRows (1 : Matrix (Fin r) (Fin r) K) B) := by
  rw [← toHeight_height hK, height_minors_subsets, ← plucker_stack hK, toHeight_height hK]
  rfl

theorem rho_pow_two (k : ℕ) : (toHeight hK).rho * ((2 ^ k : ℕ) : ℝ) * Real.log ((2 ^ k : ℕ) : ℝ) =
    k * 2 ^ k * GVF.ht h 2 := by
  rw [rho_mul_eq, toHeight_ht hK]
  push_cast
  rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two]
  ring

theorem satisfiesB_iff (k n : ℕ) : GVF.SatisfiesB h k n ↔ (toHeight hK).SatB (2 ^ k) n := by
  simp only [GVF.SatisfiesB, GVFHeight.SatB, colSum_stack hK, plucker_stack hK, rho_pow_two hK]

theorem value_betaE (k n : ℕ) (v : GVF.BVar (2 ^ k) n → K) (c : Fin (2 ^ k) × Fin (2 ^ k) → K)
    (hv : v none = -1) :
    (GVF.betaE k n).value h (Sum.elim (Sum.elim Empty.elim v) c) =
      max 0 ((toHeight hK).colSum (matX v * matC c) - (toHeight hK).plucker (matX v) -
        (toHeight hK).rho * ((2 ^ k : ℕ) : ℝ) * Real.log ((2 ^ k : ℕ) : ℝ)) := by
  simp only [GVF.betaE, GVF.Formula.value, ContinuousMap.coe_mk]
  set w := Sum.elim (Sum.elim Empty.elim v) c with hw
  have hB : (Matrix.of fun i j => (X (Sum.inl (Sum.inr (some (i, j)))) :
      MvPolynomial (GVF.BCVar (2 ^ k) n) ℕ)).map (aeval w) = matB v := by
    ext i j
    simp [matB, hw]
  have hC : (Matrix.of fun l j => (X (Sum.inr (l, j)) :
      MvPolynomial (GVF.BCVar (2 ^ k) n) ℕ)).map (aeval w) = matC c := by
    ext i j
    simp [matC, hw]
  have hz : aeval w (X (Sum.inl (Sum.inr none)) : MvPolynomial (GVF.BCVar (2 ^ k) n) ℕ) = -1 := by
    rw [aeval_X]
    exact hv
  have h2 : (h fun s : {s : Finset (Fin (2 ^ k + n)) // s.card = 2 ^ k} =>
      aeval w (GVF.detZ (X (Sum.inl (Sum.inr none))) (Matrix.of fun i l =>
        GVF.stack (Matrix.of fun i j => (X (Sum.inl (Sum.inr (some (i, j)))) :
          MvPolynomial (GVF.BCVar (2 ^ k) n) ℕ)) (s.1.orderEmbOfFin s.2 i) l))) =
      (toHeight hK).plucker (matX v) := by
    rw [← plucker_stack_subsets hK]
    refine congrArg _ (funext fun s => ?_)
    rw [aeval_detZ w hz]
    refine congrArg _ ?_
    ext i l
    simp only [Matrix.map_apply, Matrix.of_apply, aeval_stack, hB, Matrix.submatrix_apply, id]
  have h3 : (h fun i => aeval w ((![1, 1 + 1] : Fin 2 → MvPolynomial (GVF.BCVar (2 ^ k) n) ℕ) i)) =
      GVF.ht h 2 := by
    rw [aeval_vec2, map_one, map_add, map_one, one_add_one_eq_two]
    rfl
  rw [h2, h3, ← rho_pow_two hK k, ← colSum_stack hK]
  simp only [aeval_stack_mul, hB, hC]

/-- The formula in the supremum `P_L`, as a function of the matrices. -/
noncomputable def attainedBody (H : GVFHeight e K) (k n J : ℕ) (v : GVF.BVar (2 ^ k) n → K)
    (c : Fin (2 ^ k) × Fin (2 ^ k) → K) : ℝ :=
  open Classical in
  GVF.cut J (⨆ j, H.ht (c j)) * ((if (matC c).det = 0 then 0 else 1) *
    (1 - min 1 (max 0 (H.colSum (matX v * matC c) - H.plucker (matX v) -
      H.rho * ((2 ^ k : ℕ) : ℝ) * Real.log ((2 ^ k : ℕ) : ℝ)))))

omit hK in
theorem attainedBody_nonneg (H : GVFHeight e K) (k n J : ℕ) (v : GVF.BVar (2 ^ k) n → K)
    (c : Fin (2 ^ k) × Fin (2 ^ k) → K) : 0 ≤ attainedBody H k n J v c :=
  mul_nonneg cut_nonneg (mul_nonneg (by split_ifs <;> norm_num) (sub_nonneg.2 (min_le_left _ _)))

omit hK in
theorem attainedBody_le_one (H : GVFHeight e K) (k n J : ℕ) (v : GVF.BVar (2 ^ k) n → K)
    (c : Fin (2 ^ k) × Fin (2 ^ k) → K) : attainedBody H k n J v c ≤ 1 :=
  mul_le_one_of cut_le_one
    (mul_nonneg (by split_ifs <;> norm_num) (sub_nonneg.2 (min_le_left _ _)))
    (mul_le_one_of (by split_ifs <;> norm_num) (sub_nonneg.2 (min_le_left _ _))
      (by linarith [le_min (zero_le_one (α := ℝ)) (le_max_left (0 : ℝ)
        (H.colSum (matX v * matC c) - H.plucker (matX v) -
          H.rho * ((2 ^ k : ℕ) : ℝ) * Real.log ((2 ^ k : ℕ) : ℝ)))]))

theorem value_betaP (k n L : ℕ) (v : GVF.BVar (2 ^ k) n → K) (hv : v none = -1) :
    (GVF.betaP k n L).value h (Sum.elim Empty.elim v) =
      ⨆ c, attainedBody (toHeight hK) k n
        (((2 ^ k + n) * 2 ^ k + (2 ^ k) ^ 2 + k * 2 ^ k) * (L + 1) + 1) v c := by
  rw [← max_iSup_eq (attainedBody_nonneg _ k n _ v) (attainedBody_le_one _ k n _ v)]
  simp only [GVF.betaP, GVF.Formula.value, ContinuousMap.coe_mk, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  refine congrArg _ (iSup_congr fun c => ?_)
  have hC : (Matrix.of fun l j => (X (Sum.inr (l, j)) :
      MvPolynomial (GVF.BCVar (2 ^ k) n) ℕ)).map
        (aeval (Sum.elim (Sum.elim Empty.elim v) c)) = matC c := by
    ext i j
    simp [matC]
  rw [value_betaE hK k n v c hv, aeval_detZ _ (by rw [aeval_X]; exact hv), hC, map_zero,
    attainedBody]
  simp only [toHeight_ht]

omit hK in
open Classical in
theorem value_beta (k n L : ℕ) : (GVF.beta k n L).value h Empty.elim =
    max 0 (⨆ v : GVF.BVar (2 ^ k) n → K, GVF.cut L (⨆ j, GVF.ht h (v j)) *
      (GVF.cut L (GVF.ht h 2) * (1 - if v none + 1 = 0 then 0 else 1) *
        (1 - (GVF.betaP k n L).value h (Sum.elim Empty.elim v)))) := by
  simp only [GVF.beta, GVF.Formula.value, ContinuousMap.coe_mk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, aeval_vec2, map_add, map_one, map_zero, aeval_X,
    Sum.elim_inr, one_add_one_eq_two, map_ofNat]
  rfl

open Classical in
/-- The meaning of the sentences `β_{k,m,L}` for `m = 2 ^ k + n`. -/
theorem value_beta_eq_zero_iff (k n : ℕ) :
    (∀ L : ℕ, 1 ≤ L → (GVF.beta k n L).value h Empty.elim = 0) ↔
      (toHeight hK).SatB (2 ^ k) n := by
  let H := toHeight hK
  let J (L : ℕ) : ℕ := ((2 ^ k + n) * 2 ^ k + (2 ^ k) ^ 2 + k * 2 ^ k) * (L + 1) + 1
  have hP0 (L : ℕ) (v : GVF.BVar (2 ^ k) n → K) : 0 ≤ ⨆ c, attainedBody H k n (J L) v c :=
    Real.iSup_nonneg fun c => attainedBody_nonneg H k n _ v c
  have hP1 (L : ℕ) (v : GVF.BVar (2 ^ k) n → K) : ⨆ c, attainedBody H k n (J L) v c ≤ 1 :=
    iSup_le_one (attainedBody_le_one H k n _ v)
  -- the body of the outer supremum
  have hF (L : ℕ) (v : GVF.BVar (2 ^ k) n → K) :
      GVF.cut L (⨆ j, GVF.ht h (v j)) *
        (GVF.cut L (GVF.ht h 2) * (1 - if v none + 1 = 0 then 0 else 1) *
          (1 - (GVF.betaP k n L).value h (Sum.elim Empty.elim v))) =
      GVF.cut L (⨆ j, GVF.ht h (v j)) *
        (GVF.cut L (GVF.ht h 2) * (1 - if v none + 1 = 0 then 0 else 1) *
          (1 - ⨆ c, attainedBody H k n (J L) v c)) := by
    by_cases hv : v none + 1 = 0
    · rw [value_betaP hK k n L v (eq_neg_of_add_eq_zero_left hv)]
    · rw [ite_eq_right hv, sub_self, mul_zero, zero_mul, zero_mul]
  have hF0 (L : ℕ) (v : GVF.BVar (2 ^ k) n → K) : 0 ≤ GVF.cut L (⨆ j, GVF.ht h (v j)) *
      (GVF.cut L (GVF.ht h 2) * (1 - if v none + 1 = 0 then 0 else 1) *
        (1 - ⨆ c, attainedBody H k n (J L) v c)) :=
    mul_nonneg cut_nonneg (mul_nonneg (mul_nonneg cut_nonneg (by split_ifs <;> norm_num))
      (sub_nonneg.2 (hP1 L v)))
  have hF1 (L : ℕ) (v : GVF.BVar (2 ^ k) n → K) : GVF.cut L (⨆ j, GVF.ht h (v j)) *
      (GVF.cut L (GVF.ht h 2) * (1 - if v none + 1 = 0 then 0 else 1) *
        (1 - ⨆ c, attainedBody H k n (J L) v c)) ≤ 1 :=
    mul_le_one_of cut_le_one (mul_nonneg (mul_nonneg cut_nonneg (by split_ifs <;> norm_num))
      (sub_nonneg.2 (hP1 L v)))
      (mul_le_one_of (mul_le_one_of cut_le_one (by split_ifs <;> norm_num)
        (by split_ifs <;> norm_num)) (sub_nonneg.2 (hP1 L v)) (by linarith [hP0 L v]))
  have hval (L : ℕ) : (GVF.beta k n L).value h Empty.elim = 0 ↔
      ∀ v : GVF.BVar (2 ^ k) n → K, GVF.cut L (⨆ j, GVF.ht h (v j)) *
        (GVF.cut L (GVF.ht h 2) * (1 - if v none + 1 = 0 then 0 else 1) *
          (1 - ⨆ c, attainedBody H k n (J L) v c)) = 0 := by
    rw [value_beta]
    simp only [hF]
    rw [max_iSup_eq (hF0 L) (hF1 L), iSup_eq_zero_iff (hF0 L) (hF1 L)]
  constructor
  · intro hall B ε hε
    let v : GVF.BVar (2 ^ k) n → K := fun o => o.elim (-1) fun p => B p.1 p.2
    have hvB : matB v = B := rfl
    obtain ⟨L, hL, h1, h2⟩ := exists_nat_bound hK v
    have h3 := (hval L).1 (hall L hL) v
    rw [h1, h2, ite_eq_left (show v none + 1 = 0 from neg_add_cancel 1), sub_zero, one_mul,
      one_mul, one_mul, sub_eq_zero] at h3
    obtain ⟨c, hc⟩ := (one_le_iSup_iff (attainedBody_le_one H k n _ v)).1 h3.le (min ε 1)
      (lt_min hε one_pos)
    have hc0 : 0 < attainedBody H k n (J L) v c :=
      lt_of_le_of_lt (sub_nonneg.2 (min_le_right _ _)) hc
    rw [attainedBody] at hc hc0
    have hdet : (matC c).det ≠ 0 := fun h0 => by
      rw [ite_eq_left h0, zero_mul, mul_zero] at hc0
      exact lt_irrefl _ hc0
    refine ⟨matC c, hdet, ?_⟩
    rw [ite_eq_right hdet, one_mul] at hc
    have h4 : 1 - min ε 1 < 1 - min 1 (max 0 (H.colSum (matX v * matC c) - H.plucker (matX v) -
        H.rho * ((2 ^ k : ℕ) : ℝ) * Real.log ((2 ^ k : ℕ) : ℝ))) :=
      hc.trans_le ((mul_le_mul_of_nonneg_right cut_le_one
        (sub_nonneg.2 (min_le_left _ _))).trans (one_mul _).le)
    have h5 : min 1 (max 0 (H.colSum (matX v * matC c) - H.plucker (matX v) -
        H.rho * ((2 ^ k : ℕ) : ℝ) * Real.log ((2 ^ k : ℕ) : ℝ))) < min ε 1 := by linarith
    have h6 : max 0 (H.colSum (matX v * matC c) - H.plucker (matX v) -
        H.rho * ((2 ^ k : ℕ) : ℝ) * Real.log ((2 ^ k : ℕ) : ℝ)) < min ε 1 := by
      rcases min_lt_iff.1 h5 with h7 | h7
      · exact absurd (h7.trans_le (min_le_right _ _)) (lt_irrefl _)
      · exact h7
    have h7 := (le_max_right _ _).trans_lt (h6.trans_le (min_le_left _ _))
    change H.colSum (Matrix.fromRows 1 B * matC c) ≤ _
    rw [← hvB]
    linarith
  · intro hS L hL
    refine (hval L).2 fun v => ?_
    by_cases h1 : GVF.cut L (⨆ j, GVF.ht h (v j)) = 0
    · rw [h1, zero_mul]
    by_cases h2 : GVF.cut L (GVF.ht h 2) = 0
    · rw [h2, zero_mul, zero_mul, mul_zero]
    by_cases hv : v none + 1 = 0
    swap
    · rw [ite_eq_right hv, sub_self, mul_zero, zero_mul, mul_zero]
    have h1' := abs_lt_of_cut_pos (lt_of_le_of_ne cut_nonneg (Ne.symm h1))
    have h2' := abs_lt_of_cut_pos (lt_of_le_of_ne cut_nonneg (Ne.symm h2))
    rw [abs_of_nonneg (iSup_ht_nonneg hK v)] at h1'
    rw [abs_of_nonneg (ht_nonneg' hK 2), ← toHeight_ht hK] at h2'
    have hB (i : Fin n) (j : Fin (2 ^ k)) : H.ht (matB v i j) ≤ (L : ℝ) + 1 :=
      ((toHeight_ht hK _).le.trans (ht_le_iSup v (some (i, j)))).trans h1'.le
    have h3 : (1 : ℝ) ≤ ⨆ c, attainedBody H k n (J L) v c := by
      refine (one_le_iSup_iff (attainedBody_le_one H k n _ v)).2 fun ε hε => ?_
      obtain ⟨C₀, hC₀, hle⟩ := hS (matB v) (min ε 1 / 2) (by positivity)
      obtain ⟨C, hC, hsum, hht⟩ := H.exists_ht_le_colSum (matB v) hC₀
      have hmin1 := min_le_right ε 1
      have hmin2 := min_le_left ε 1
      have hmin0 : 0 < min ε 1 := lt_min hε one_pos
      have hpl := H.plucker_fromRows_one_le hB
      have hrho : H.rho * ((2 ^ k : ℕ) : ℝ) * Real.log ((2 ^ k : ℕ) : ℝ) =
          k * 2 ^ k * H.ht 2 := by rw [rho_pow_two hK, toHeight_ht]
      have h20 := H.ht_nonneg 2
      have hk0 : (0 : ℝ) ≤ k * 2 ^ k := by positivity
      have hr0 : (0 : ℝ) ≤ (2 ^ k) ^ 2 := by positivity
      have hbound : H.colSum (matX v * C) ≤ (J L : ℝ) := by
        rw [hsum]
        refine hle.trans ?_
        rw [hrho]
        simp only [J]
        push_cast at hpl ⊢
        nlinarith [mul_le_mul_of_nonneg_left h2'.le hk0, mul_le_mul_of_nonneg_left h2'.le hr0,
          mul_nonneg hr0 (by linarith : (0 : ℝ) ≤ (L : ℝ) + 1)]
      refine ⟨fun p => C p.1 p.2, ?_⟩
      have hCc : matC (fun p : Fin (2 ^ k) × Fin (2 ^ k) => C p.1 p.2) = C := rfl
      rw [attainedBody, hCc, ite_eq_right hC, one_mul, cut_eq_one, one_mul]
      · have h4 : H.colSum (matX v * C) - H.plucker (matX v) -
            H.rho * ((2 ^ k : ℕ) : ℝ) * Real.log ((2 ^ k : ℕ) : ℝ) ≤ min ε 1 / 2 := by
          rw [hsum]
          linarith
        have h5 := (min_le_right 1 (max 0 (H.colSum (matX v * C) - H.plucker (matX v) -
          H.rho * ((2 ^ k : ℕ) : ℝ) * Real.log ((2 ^ k : ℕ) : ℝ)))).trans
            (max_le (by positivity) h4)
        linarith
      · have : Nonempty (Fin (2 ^ k) × Fin (2 ^ k)) :=
          ⟨(⟨0, Nat.two_pow_pos k⟩, ⟨0, Nat.two_pow_pos k⟩)⟩
        rw [abs_of_nonneg (Real.iSup_nonneg fun j => H.ht_nonneg _)]
        exact ciSup_le fun p => (hht p.1 p.2).trans hbound
    rw [le_antisymm (hP1 L v) h3, sub_self, mul_zero, mul_zero]

/-- The sentences of `Σ` have the value `0` if and only if the field is algebraically closed,
contains an element of positive height and satisfies all conditions `(B_{k,m})`. -/
theorem models_axioms_iff : GVF.Models h GVF.axioms ↔
    IsAlgClosed K ∧ (∃ c, 0 < GVF.ht h c) ∧ ∀ k n : ℕ, GVF.SatisfiesB h k n := by
  have h1 : GVF.Models h GVF.axioms ↔
      (∀ n L : ℕ, 1 ≤ n → 1 ≤ L → (GVF.alpha n L).value h Empty.elim = 0) ∧
        GVF.iota.value h Empty.elim = 0 ∧
          ∀ k n L : ℕ, 1 ≤ L → (GVF.beta k n L).value h Empty.elim = 0 := by
    constructor
    · intro hM
      exact ⟨fun n L hn hL => hM _ (.inl ⟨n, L, hn, hL, rfl⟩), hM _ (.inr (.inl rfl)),
        fun k n L hL => hM _ (.inr (.inr ⟨k, n, L, hL, rfl⟩))⟩
    · rintro ⟨ha, hi, hb⟩ σ (⟨n, L, hn, hL, rfl⟩ | rfl | ⟨k, n, L, hL, rfl⟩)
      · exact ha n L hn hL
      · exact hi
      · exact hb k n L hL
  rw [h1, value_alpha_eq_zero_iff_isAlgClosed hK]
  refine and_congr_right fun hA => and_congr (value_iota_eq_zero_iff hK) ?_
  exact ⟨fun hb k n => (satisfiesB_iff hK k n).2 ((value_beta_eq_zero_iff hK k n).1
    fun L hL => hb k n L hL), fun hb k n L hL =>
    (value_beta_eq_zero_iff hK k n).2 ((satisfiesB_iff hK k n).1 (hb k n)) L hL⟩

end Bridge

end P0102.Statement

namespace P0102.Statement

variable {e : ℝ}

/-! ### Property (U) and the growth of the defects -/

section

variable {K : Type u} [Field K] {h : GVF.TupleFun K} (hK : GVF.IsGlobalHeight e h)

include hK

theorem hasSlowGrowth_iff : GVF.HasSlowGrowth h ↔ (toHeight hK).SlowGrowth := by
  simp only [GVF.HasSlowGrowth, GVFHeight.SlowGrowth, hasSmallBases_iff hK]

/-- Property (U) of the library implies property (U) of the statement file. -/
theorem hasPropertyU_of_propertyU (hU : (toHeight hK).PropertyU) : GVF.HasPropertyU h := by
  intro L _ h' e' f hL hf q n z B g ε hε hg hB
  have h2 : (toHeight hL).ht 2 ≤ e := by
    have h3 : (toHeight hL).ht 2 = (toHeight hK).ht 2 := by
      rw [toHeight_ht, toHeight_ht, GVF.ht, GVF.ht, ← hf]
      congr 1
      funext i
      fin_cases i
      · simp
      · exact (map_ofNat f 2).symm
    rw [h3, GVFHeight.ht, ← one_add_one_eq_two]
    exact (toHeight hK).toFun_two_one_le
  obtain ⟨x, hx1, hx2, hx3, hx4⟩ := hU L ((toHeight hL).tight.ofLE h2) f (fun x => hf x) q n z B g
    ε hε hg hB
  refine ⟨x, hx1, hx2, hx3, ?_⟩
  rw [toHeight_height hK] at hx4
  exact hx4.trans_eq (congrArg (· + ε) (toHeight_height hL _))

/-- Corollary 6.6 of the paper in the form of the statement file. -/
theorem existentiallyClosed_tfae_growth [IsAlgClosed K] (hpos : ∃ c, 0 < GVF.ht h c) :
    List.TFAE [GVF.IsExistentiallyClosed e h, GVF.HasSlowGrowth h,
      ∀ r : ℕ, 1 ≤ r → GVF.HasSmallBases h r (GVF.ht h 2 / Real.log 2 * r * Real.log r)] := by
  have he : 0 ≤ e := (toHeight hK).error_nonneg
  have hpos' : ∃ c, 0 < (toHeight hK).ht c := by simpa only [toHeight_ht] using hpos
  have hrho : GVF.ht h 2 / Real.log 2 = (toHeight hK).rho := by rw [GVFHeight.rho, toHeight_ht]
  have h1 : GVF.IsExistentiallyClosed e h ↔ _ :=
    (iff_of_eq (by rw [fn_toHeight hK])).trans (isExistentiallyClosed_iff (toHeight hK))
  simp only [h1, hasSlowGrowth_iff hK, hasSmallBases_iff hK, hrho]
  exact slowGrowth_tfae he (toHeight hK) hpos'

end

end P0102.Statement

namespace P0102.Statement

variable {e : ℝ}

/-- The theory `GVF_e ∪ Σ` is a model companion of `GVF_e`. -/
theorem axioms_isModelCompanion (he : 0 ≤ e) : GVF.IsModelCompanion.{u} e GVF.axioms :=
  isModelCompanion_of (BigLift.isModelCompanion_axB he) (fun _ hM => hM.mono (GVFAx_subset_axB e))
    fun H => by
      rw [models_axioms_iff (isGlobalHeight_fn H), models_axB_iff]
      simp only [satisfiesB_iff (isGlobalHeight_fn H), toHeight_fn, fn_ht]

end P0102.Statement

/-! ### The theorems -/

namespace P0102

/-- **The conjecture of Ben Yaacov, Destic, Hrushovski and Szachniewicz** (Conjectures 1.4 and
12.7). The theory `GVF_e` has a model companion, for every real number `e ≥ 0`. -/
theorem gvf_has_model_companion (e : ℝ) (he : 0 ≤ e) :
    ∃ T : Set (GVF.Formula Empty), GVF.IsModelCompanion.{u} e T :=
  (Statement.exists_isModelCompanion_iff he).2 (exists_modelCompanion e he)

variable {K : Type u} [Field K]

/-- **The models of the model companion** (compare Lemma 12.6 and [P, Theorem 1.7(b)]). Let
`GVF_e ∪ T` be a model companion of `GVF_e`. Its models are the existentially closed models of
`GVF_e`. -/
theorem gvf_models_companion_iff (e : ℝ) (T : Set (GVF.Formula Empty))
    (hT : GVF.IsModelCompanion.{u} e T) (h : GVF.TupleFun K) (hK : GVF.IsGlobalHeight e h) :
    GVF.Models h T ↔ GVF.IsExistentiallyClosed e h :=
  Statement.models_iff_isExistentiallyClosed hT hK

/-- **The linear criterion** [P, Theorem 1.5]. Let `K` be a model of `GVF_e`. The following four
conditions are equivalent. The conditions 2, 3 and 4 contain the condition that `K` is algebraically
closed and that it contains an element of positive height. In [P, Theorem 1.5] this is a hypothesis
on `K`; by [P, Lemma 2.3] all existentially closed models of `GVF_e` satisfy it.

1. `K` is existentially closed.
2. `K` is existentially closed for systems of linear equations.
3. There is a number `C` such that for all `r ≥ 1` every subspace `W` of dimension `r` has, for
   every `ε > 0`, a basis whose heights add up to at most `h(W) + C r log (r + 1) + ε`.
4. For all `r ≥ 1` every subspace `W` of dimension `r` has, for every `ε > 0`, a basis whose heights
   add up to at most `h(W) + ρ r log r + ε`, where `ρ = ht(2) / log 2`. -/
theorem gvf_existentially_closed_tfae (e : ℝ) (h : GVF.TupleFun K) (hK : GVF.IsGlobalHeight e h) :
    List.TFAE [
      GVF.IsExistentiallyClosed e h,
      IsAlgClosed K ∧ (∃ c, 0 < GVF.ht h c) ∧ GVF.IsExistentiallyClosedForLinearSystems e h,
      IsAlgClosed K ∧ (∃ c, 0 < GVF.ht h c) ∧
        ∃ C : ℝ, ∀ r : ℕ, 1 ≤ r → GVF.HasSmallBases h r (C * r * Real.log (r + 1)),
      IsAlgClosed K ∧ (∃ c, 0 < GVF.ht h c) ∧
        ∀ r : ℕ, 1 ≤ r → GVF.HasSmallBases h r (GVF.ht h 2 / Real.log 2 * r * Real.log r)] :=
  Statement.existentiallyClosed_tfae hK

end P0102

namespace P0102

variable {K : Type u} [Field K]

/-- **The axioms as sentences** [P, Proposition 6.4]. A model `K` of `GVF_e` gives all sentences of
`Σ` the value `0` if and only if it is algebraically closed, contains an element of positive height
and satisfies the conditions `(B_{k,m})` for all `k ≥ 0` and `m ≥ 2 ^ k`. -/
theorem gvf_models_axioms_iff (e : ℝ) (h : GVF.TupleFun K) (hK : GVF.IsGlobalHeight e h) :
    GVF.Models h GVF.axioms ↔
      IsAlgClosed K ∧ (∃ c, 0 < GVF.ht h c) ∧ ∀ k n : ℕ, GVF.SatisfiesB h k n :=
  Statement.models_axioms_iff hK

/-- **The explicit axioms of the model companion** [P, Theorem 1.7(c)]. For every real number
`e ≥ 0` the theory `GVF_e ∪ Σ` is a model companion of `GVF_e`. -/
theorem gvf_axioms_isModelCompanion (e : ℝ) (he : 0 ≤ e) :
    GVF.IsModelCompanion.{u} e GVF.axioms :=
  Statement.axioms_isModelCompanion he

/-- **The existentially closed models** [P, Theorem 1.7(b)]. A model `K` of `GVF_e` is existentially
closed if and only if it is algebraically closed, contains an element of positive height and
satisfies the conditions `(B_{k,m})` for all `k ≥ 0` and `m ≥ 2 ^ k`. -/
theorem gvf_existentially_closed_iff_satisfiesB (e : ℝ) (h : GVF.TupleFun K)
    (hK : GVF.IsGlobalHeight e h) :
    GVF.IsExistentiallyClosed e h ↔
      IsAlgClosed K ∧ (∃ c, 0 < GVF.ht h c) ∧ ∀ k n : ℕ, GVF.SatisfiesB h k n :=
  (Statement.models_iff_isExistentiallyClosed
    (Statement.axioms_isModelCompanion (Statement.toHeight hK).error_nonneg) hK).symm.trans
    (Statement.models_axioms_iff hK)

/-- **The common theory of the standard fields** [P, Theorem 1.7(a)], as far as it does not depend
on the arithmetic of number fields. Let `e ≥ 0`. The theory `T*_e` is a model companion of `GVF_e`
if and only if the field of algebraic numbers has small bases for every multiple of the Weil height
with `ht(2) ≤ e`: every subspace of dimension `r` has, for every `ε > 0`, a basis whose heights add
up to at most `h(W) + ρ r log r + ε`, where `ρ = ht(2) / log 2`. This bound for the algebraic
numbers is [P, Proposition 2.8]; its proof in [P, Appendix A] rests on a theorem of S. Zhang on
successive minima, and it is not formalized here. -/
theorem gvf_standardTheory_isModelCompanion_iff (e : ℝ) (he : 0 ≤ e) :
    GVF.IsModelCompanion.{u} e (GVF.standardTheory e) ↔
      ∀ h : GVF.TupleFun (AlgebraicClosure ℚ), GVF.IsGlobalHeight e h → 0 < GVF.ht h 2 →
        ∀ r : ℕ, 1 ≤ r →
          GVF.HasSmallBases h r (GVF.ht h 2 / Real.log 2 * r * Real.log r) :=
  Statement.standardTheory_isModelCompanion_iff he

/-- **The common theory of the standard fields for `e = 0`** [P, Theorem 1.7(a)]. The common theory
`T*_0` of the algebraic closures of the fields `𝔽_p(t)` is a model companion of `GVF_0`. -/
theorem gvf_standardTheory_zero_isModelCompanion :
    GVF.IsModelCompanion.{u} 0 (GVF.standardTheory 0) :=
  (Statement.standardTheory_isModelCompanion_iff le_rfl).2 Statement.qbarSmallBases_zero

/-- **The heights of the standard fields are unique.** A global height on the algebraic closure of
`𝔽_p(t)` is determined by the height of `t`, and a global height on the field of algebraic numbers
is determined by the height of `2` (compare Lemmas 10.1 and 10.2). -/
theorem gvf_standard_height_unique :
    (∀ (p : ℕ) [Fact p.Prime] (e e' : ℝ)
      (h h' : GVF.TupleFun (AlgebraicClosure (RatFunc (ZMod p)))),
      GVF.IsGlobalHeight e h → GVF.IsGlobalHeight e' h' →
      GVF.ht h (algebraMap (RatFunc (ZMod p)) _ RatFunc.X) =
        GVF.ht h' (algebraMap (RatFunc (ZMod p)) _ RatFunc.X) → h = h') ∧
    ∀ (e e' : ℝ) (h h' : GVF.TupleFun (AlgebraicClosure ℚ)),
      GVF.IsGlobalHeight e h → GVF.IsGlobalHeight e' h' → GVF.ht h 2 = GVF.ht h' 2 → h = h' :=
  Statement.standard_height_unique

/-- **Property (U)** [P, Theorem 5.14]. An algebraically closed globally valued field with an
element of positive height whose defects have slow growth satisfies property (U). In [P] the field
is countable; this is not needed. -/
theorem gvf_propertyU_of_slowGrowth (e : ℝ) (h : GVF.TupleFun K) (hK : GVF.IsGlobalHeight e h)
    [IsAlgClosed K] (hpos : ∃ c, 0 < GVF.ht h c) (hslow : GVF.HasSlowGrowth h) :
    GVF.HasPropertyU h :=
  Statement.hasPropertyU_of_propertyU hK
    ((Statement.toHeight hK).propertyU_of_slowGrowth
      (by simpa only [Statement.toHeight_ht] using hpos)
      ((Statement.hasSlowGrowth_iff hK).1 hslow))

/-- **The growth of the defects** [P, Corollary 6.6]. Let `K` be an algebraically closed model of
`GVF_e` that contains an element of positive height. The following are equivalent.

1. `K` is existentially closed.
2. For every `κ > 0` there are infinitely many ranks `r` in which the defect of `K` is at most
   `r ^ (1 + κ)`.
3. For all `r ≥ 1` the defect of `K` in the rank `r` is at most `ρ r log r`, where
   `ρ = ht(2) / log 2`. -/
theorem gvf_existentially_closed_tfae_growth (e : ℝ) (h : GVF.TupleFun K)
    (hK : GVF.IsGlobalHeight e h) [IsAlgClosed K] (hpos : ∃ c, 0 < GVF.ht h c) :
    List.TFAE [
      GVF.IsExistentiallyClosed e h,
      GVF.HasSlowGrowth h,
      ∀ r : ℕ, 1 ≤ r → GVF.HasSmallBases h r (GVF.ht h 2 / Real.log 2 * r * Real.log r)] :=
  Statement.existentiallyClosed_tfae_growth hK hpos

end P0102
