module

public import Formalized.P0102.V4.Sentences
public import Formalized.P0160.FullSymmetry

/-!
# Formulas without quantifiers are stable in globally valued fields

The theorem of `P0160.Challenge` with its proof. This file has three parts: the definitions of
`P0160.Challenge`, word for word; proofs that they agree with the definitions of the library; and
the theorem.

The theorem of the library is `P0160.isStableFormula_of_isQF` in `Formalized.P0160.FullSymmetry`.
There the structures are arbitrary structures for the language of globally valued fields, in the
sense of [BDHS, Section 11], and the number `n` in the definition of stability depends on the two
bounds `α = γ` and `β = γ + δ`. The values of a formula at elements of bounded height are bounded,
so finitely many intervals are enough, and there is one number `n` for all `γ`.
-/

@[expose] public section

open MvPolynomial
open scoped CompactlySupported

universe u

namespace GVF

variable {K : Type u} [Field K]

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
theorem value_toG {h : GVF.TupleFun K} (hK : GVF.IsGlobalHeight e h) {α : Type} (φ : GVF.Formula α)
    (x : α → K) : val[toHeight hK] (toG φ) x = φ.value h x := by
  let H := toHeight hK
  have hg {β : Type} (y : β → K) : @tupleGauge gvf K H.toStructure _ y = ⨆ j, GVF.ht h (y j) :=
    iSup_congr fun j => toHeight_ht hK (y j)
  induction φ with
  | @height α ι _ p =>
    let _ := Fintype.ofFinite ι
    rw [toG, value_heightG H]
    change _ = h _
    rw [← toHeight_height hK, ← H.height_comp_of_forall_eq_zero_or_mem_range some _ fun o => ?_]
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

theorem isQF_toG {α : Type} {φ : GVF.Formula α} (h : φ.IsQuantifierFree) : (toG φ).IsQF := by
  induction φ with
  | height p => exact trivial
  | eq p q => exact trivial
  | conn w φ ih => exact BoundedFormula.IsQF.connective (fun i => ih i (h i)) w
  | sup β f φ ih => exact h.elim
  | inf β f φ ih => exact h.elim

/-- A formula without quantifiers in the sense of the statement file, and an ordered table for it:
the table is an order pattern in the sense of the library. -/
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

/-! ### The theorem -/

namespace P0160

open Entry

theorem gvf_quantifierFree_stable (e : ℝ) {k l : ℕ} (φ : GVF.Formula (Fin k ⊕ Fin l))
    (hφ : φ.IsQuantifierFree) : GVF.IsStable.{u} e φ
 := by
  intro R δ hδ
  have hstab := isStableFormula_of_isQF.{u} e (isQF_toG hφ)
  obtain ⟨C, hC0, hC⟩ := GaugedLogic.Formula.exists_bound.{0, 0, u} (moduli e) (toG φ) fun _ => R
  -- finitely many intervals of length `δ / 2` cover the possible values of `γ`
  have hδ2 : 0 < δ / 2 := by linarith
  choose N hN using fun t : ℕ => hstab R (-C + (t + 1) * (δ / 2)) (-C + (t + 2) * (δ / 2))
    (by nlinarith)
  obtain ⟨T, hT⟩ := exists_nat_ge (2 * C / (δ / 2))
  refine ⟨max 2 ((Finset.range (T + 1)).sup N), fun K _ h hK ⟨x, y, γ, hx, hy, hxy⟩ => ?_⟩
  have hn : 2 ≤ max 2 ((Finset.range (T + 1)).sup N) := le_max_left _ _
  have hb (i j) : |φ.value h (Sum.elim (x i) (y j))| ≤ C := by
    rw [← value_toG hK φ]
    refine @hC K (toHeight hK).toStructure (toHeight hK).isGauged _ fun a => ?_
    rcases a with s | t
    · exact (toHeight_ht hK (x i s)).trans_le (hx i s)
    · exact (toHeight_ht hK (y j t)).trans_le (hy j t)
  -- the entries at `(0, 1)` and `(1, 0)` show that `γ` lies between `-C` and `C`
  let i₀ : Fin (max 2 ((Finset.range (T + 1)).sup N)) := ⟨0, by lia⟩
  let i₁ : Fin (max 2 ((Finset.range (T + 1)).sup N)) := ⟨1, by lia⟩
  have h01 : i₀ < i₁ := Fin.mk_lt_mk.2 zero_lt_one
  have hγ1 : -C ≤ γ := (neg_le_of_abs_le (hb i₀ i₁)).trans ((hxy i₀ i₁).1 h01)
  have hγ2 : γ + δ ≤ C := ((hxy i₁ i₀).2 h01).trans (le_of_abs_le (hb i₁ i₀))
  -- the interval that contains `γ`
  let t := ⌊(γ + C) / (δ / 2)⌋₊
  have ht0 : 0 ≤ (γ + C) / (δ / 2) := div_nonneg (by linarith) hδ2.le
  have ht1 : t * (δ / 2) ≤ γ + C := (le_div_iff₀ hδ2).1 (Nat.floor_le ht0)
  have ht2 : γ + C ≤ (t + 1) * (δ / 2) := (div_le_iff₀ hδ2).1 (Nat.lt_floor_add_one _).le
  have ht3 : t ≤ T := by
    have h1 : (t : ℝ) ≤ 2 * C / (δ / 2) :=
      (Nat.floor_le ht0).trans (by gcongr; linarith)
    exact_mod_cast h1.trans hT
  have hpat := hasOrderPattern_toG hK φ (α := -C + (t + 1) * (δ / 2)) hx hy hxy (by linarith)
  have hle : N t ≤ max 2 ((Finset.range (T + 1)).sup N) :=
    (Finset.le_sup (f := N) (Finset.mem_range.2 (by lia))).trans (le_max_right _ _)
  obtain ⟨x', y', hx', hy', hxy'⟩ := hpat.mono hle
  exact hN t _ ((toHeight hK).models_GVFAx) ⟨x', y', hx', hy', fun i j =>
    ⟨(hxy' i j).1, fun hij => le_trans (by nlinarith) ((hxy' i j).2 hij)⟩⟩

end P0160
