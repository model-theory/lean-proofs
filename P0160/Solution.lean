module

public import Formalized.P0102.V4.Sentences
public import Formalized.P0160.UniformGap

/-!
# Stability of existentially closed globally valued fields

We prove both theorems of `P0160.Challenge`. We translate formulas between the two versions of
the language and prove that the translations preserve their values. This also identifies the
fields satisfying `GVF.IsExistentiallyClosed` with the existentially closed models of the library.
These comparisons follow the ones in `P0102.Solution`.

The library proves `P0160.isStable` for any model companion and `P0160.isStableFormula_of_isQF`
for the original theory. The lemma `P0160.IsStableFormula.uniform_gap` passes from fixed
thresholds to one bound for each positive gap. For existentially closed models this gives
`P0160.stable_ec`.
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
Definition 12.5. In other words, `L` is an extension of `K`. -/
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

/-! ### Stable formulas -/

/-- The globally valued field `K` contains an **ordered table** of size `n` with the gap `δ` for the
formula `φ(x, y)`, with elements of height at most `R`: there are tuples `x₁, …, xₙ` and
`y₁, …, yₙ` and a real number `γ` such that the entries `φ(xᵢ, yⱼ)` above the diagonal (`i < j`) are
at most `γ` and those below the diagonal (`i > j`) are at least `γ + δ`. (In Lean the indices are
`0, …, n - 1`.) -/
def HasOrderedTable (h : TupleFun K) {k l : ℕ} (φ : Formula (Fin k ⊕ Fin l)) (R δ : ℝ) (n : ℕ) :
    Prop :=
  ∃ (x : Fin n → Fin k → K) (y : Fin n → Fin l → K) (γ : ℝ),
    (∀ i s, ht h (x i s) ≤ R) ∧ (∀ j t, ht h (y j t) ≤ R) ∧
      ∀ i j, (i < j → φ.value h (Sum.elim (x i) (y j)) ≤ γ) ∧
        (j < i → γ + δ ≤ φ.value h (Sum.elim (x i) (y j)))

/-- The formula `φ(x, y)` is **stable** in the theory `GVF_e` of the globally valued fields with
Archimedean error at most `e` [S, Definition 2.2]: for all `R` and `δ > 0` there is a number `n`
such that no model of `GVF_e` contains an ordered table of size `n` with the gap `δ` and elements of
height at most `R`. -/
def IsStable (e : ℝ) {k l : ℕ} (φ : Formula (Fin k ⊕ Fin l)) : Prop :=
  ∀ R δ : ℝ, 0 < δ → ∃ n : ℕ, ∀ (K : Type u) [Field K] (h : TupleFun K), IsGlobalHeight e h →
    ¬ HasOrderedTable h φ R δ n

/-- Stability in the class of **existentially closed** models of `GVF_e` [S, Definition 2.2].
The bound `n` may depend on `e`, `φ`, `R` and `δ`. It works in every such model for every `γ`. -/
def IsStableInEC (e : ℝ) {k l : ℕ} (φ : Formula (Fin k ⊕ Fin l)) : Prop :=
  ∀ R δ : ℝ, 0 < δ → ∃ n : ℕ, ∀ (K : Type u) [Field K] (h : TupleFun K), IsGlobalHeight e h →
    IsExistentiallyClosed e h → ¬ HasOrderedTable h φ R δ n

end GVF

/-! ### Comparison with the library

`P0160.Entry.toHeight` translates heights, and `P0160.Entry.toG` translates formulas. -/

open FirstOrder GaugedLogic P0102

universe v

namespace P0160.Entry

variable {e : ℝ} {K : Type u} [Field K]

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

theorem fn_ht (H : GVFHeight e K) (c : K) : GVF.ht (fn H) c = H.ht c := by
  rw [← H.height_pair, ← H.height_comp_equiv (Equiv.swap 0 1)]
  change H.height _ = _
  congr 1
  funext i
  fin_cases i <;> simp

variable {L : Type u} [Field L] {f : K →+* L} in
theorem isEmbedding_of_toFun {H : GVFHeight e K} {H' : GVFHeight e L}
    (hf : ∀ {n : ℕ} (x : Fin n → K), H'.toFun (f ∘ x) = H.toFun x) :
    GVF.IsEmbedding (fn H) (fn H') f := fun x => GVFHeight.height_comp_ringHom hf x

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
theorem value_toG_fn (H : GVFHeight e K) {α : Type} (φ : GVF.Formula α) (x : α → K) :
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

/-- The value of a formula and the value of its translation. -/
theorem value_toS_formula (H : GVFHeight e K) {α : Type} (φ : GaugedLogic.Formula gvf α)
    (x : α → K) : (toS φ (Sum.elim id Fin.elim0)).value (fn H) x = val[H] φ x := by
  rw [value_toS]
  exact congrArg (@BoundedFormula.value gvf K H.toStructure _ _ φ x) (Subsingleton.elim _ _)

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
      ((value_toG_fn (toHeight hL) φ _).trans h4) hε
    refine ⟨a', (tupleGauge_le_iff_ht H a' (by linarith)).1 h5, ?_⟩
    rw [← value_toG_fn]
    exact h6

theorem value_toG {h : GVF.TupleFun K} (hK : GVF.IsGlobalHeight e h) {α : Type} (φ : GVF.Formula α)
    (x : α → K) : val[toHeight hK] (toG φ) x = φ.value h x := by
  rw [value_toG_fn, fn_toHeight]

/-- An ordered table for any formula in the statement file gives an order pattern for the
translated formula in the library. -/
theorem hasOrderPattern_toG {h : GVF.TupleFun K} (hK : GVF.IsGlobalHeight e h) {k l : ℕ}
    (φ : GVF.Formula (Fin k ⊕ Fin l)) {R γ α β : ℝ} {n : ℕ} {x : Fin n → Fin k → K}
    {y : Fin n → Fin l → K} (hx : ∀ i s, GVF.ht h (x i s) ≤ R) (hy : ∀ j t, GVF.ht h (y j t) ≤ R)
    (hxy : ∀ i j, (i < j → φ.value h (Sum.elim (x i) (y j)) ≤ γ) ∧
      (j < i → β ≤ φ.value h (Sum.elim (x i) (y j)))) (hα : γ ≤ α) :
    HasOrderPattern (toG φ) (toHeight hK).toStr R α β n := by
  refine ⟨x, y, fun i s => ?_, fun j t => ?_, fun i j => ⟨fun hij => ?_, fun hij => ?_⟩⟩
  · exact (toHeight_ht hK (x i s)).trans_le (hx i s)
  · exact (toHeight_ht hK (y j t)).trans_le (hy j t)
  · exact ((value_toG hK φ _).trans_le ((hxy i j).1 hij)).trans hα
  · exact ((hxy i j).2 hij).trans_eq (value_toG hK φ _).symm

end P0160.Entry

/-! ### The theorems -/

namespace P0160

open Entry

/-- **All formulas are stable in existentially closed globally valued fields** [S, Theorem 1.1].
Here `e` is a nonnegative bound for the Archimedean error. The formula `φ(x, y)` may have
quantifiers, and the tuples of variables `x` and `y` may have arbitrary finite lengths. -/
theorem gvf_existentiallyClosed_stable (e : ℝ) (he : 0 ≤ e) {k l : ℕ}
    (φ : GVF.Formula (Fin k ⊕ Fin l)) : GVF.IsStableInEC.{u} e φ := by
  intro R δ hδ
  obtain ⟨n, hn⟩ := stable_ec.{u} he (toG φ) R hδ
  refine ⟨n, fun K _ h hK hEC ⟨x, y, γ, hx, hy, hxy⟩ => ?_⟩
  have hE := (isExistentiallyClosed_iff (toHeight hK)).1 (by rwa [fn_toHeight])
  exact hn K (toHeight hK) hE γ (hasOrderPattern_toG hK φ hx hy hxy le_rfl)

/-- **All formulas without quantifiers are stable in the theory of globally valued fields** [S,
Corollary 1.2]. Here `φ(x, y)` is a formula in the language of globally valued fields, `x` and `y`
are tuples of variables, and `e` is an arbitrary bound for the Archimedean error. -/
theorem gvf_quantifierFree_stable (e : ℝ) {k l : ℕ} (φ : GVF.Formula (Fin k ⊕ Fin l))
    (hφ : φ.IsQuantifierFree) : GVF.IsStable.{u} e φ := by
  intro R δ hδ
  obtain ⟨n, hn⟩ := (isStableFormula_of_isQF.{u} e (isQF_toG hφ)).uniform_gap R hδ
  refine ⟨n, fun K _ h hK ⟨x, y, γ, hx, hy, hxy⟩ => ?_⟩
  exact hn (toHeight hK).toStr (toHeight hK).models_GVFAx γ
    (hasOrderPattern_toG hK φ hx hy hxy le_rfl)

end P0160
