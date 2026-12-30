module

public import Formalized.P0102.BigLift.Companion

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
