module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.ModelTheory.Order
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.UnitInterval

/-!
# P0066: the functions, the cone of gradients, and the language

This file has the definitions for the counterexample to the question whether a two-dimensional
abelian torsion-free group that is definable in an o-minimal structure is the direct sum of two
definable subgroups of dimension one.

* For a bounded sequence `a` of real numbers, `B a` is the odd function
  `x |x| e ^ (1 + |x|) u ^ 2 (a₀ + a₁ u / 4 + a₂ u ^ 2 / 4 ^ 2 + …)` with `u = 1 / (1 + |x|)`, and
  `F a (x, y) = B a (x + y) - B a x - B a y`. The number `T a` is `B a 1`.
* `lam m x y` and `tau m` are the gradients of `F a (x, y)` and of `T a` in the first `m`
  coefficients of `a`. The set `W k m` is the closure of the set of all sums of `k` multiples of
  vectors `lam m x y`.
* `Lc` is the language with five relation symbols, for the order and for the graphs of addition,
  multiplication, the exponential function and `F a`. The structure `str a` is `ℝ` with these
  relations, and `Sat a φ` is the set that a formula `φ` without parameters defines in it.
* `dst X w` is the distance of the point `w` to the set `X`, cut off at `1`.
-/

@[expose] public section

namespace P0066

open Set Real FirstOrder Language

/-! ### Sequences of coefficients -/

/-- Sequences of real numbers. They are the coefficients of the functions `B a`. -/
abbrev Seq := ℕ → ℝ

/-- The sequence `b` is bounded. -/
def Bdd (b : Seq) : Prop := ∃ C : ℝ, ∀ j, |b j| ≤ C

/-- The sequence `b` with its first `m` terms replaced by `p`. -/
def mix {m : ℕ} (p : Fin m → ℝ) (b : Seq) : Seq := fun j ↦ if h : j < m then p ⟨j, h⟩ else b j

theorem mix_of_lt {m : ℕ} (p : Fin m → ℝ) (b : Seq) (i : Fin m) : mix p b i = p i := by
  simp [mix]

theorem mix_of_le {m : ℕ} (p : Fin m → ℝ) (b : Seq) {j : ℕ} (h : m ≤ j) : mix p b j = b j := by
  simp [mix, h.not_gt]

theorem Bdd.mix {m : ℕ} (p : Fin m → ℝ) {b : Seq} (hb : Bdd b) : Bdd (mix p b) := by
  obtain ⟨C, hC⟩ := hb
  refine ⟨∑ i, |p i| + |C|, fun j ↦ ?_⟩
  rcases lt_or_ge j m with h | h
  · rw [show P0066.mix p b j = p ⟨j, h⟩ from mix_of_lt p b ⟨j, h⟩]
    exact (Finset.single_le_sum (f := fun i ↦ |p i|) (fun i _ ↦ abs_nonneg _)
      (Finset.mem_univ (⟨j, h⟩ : Fin m))).trans (le_add_of_nonneg_right (abs_nonneg C))
  · rw [mix_of_le p b h]
    exact ((hC j).trans (le_abs_self C)).trans
      (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ ↦ abs_nonneg _))

/-- A sequence of numbers in the unit interval is bounded. -/
theorem bdd_unitInterval (ω : ℕ → unitInterval) : Bdd fun j ↦ (ω j : ℝ) :=
  ⟨1, fun j ↦ by rw [abs_of_nonneg (ω j).2.1]; exact (ω j).2.2⟩

/-! ### The functions -/

/-- The variable of the power series: `u x = 1 / (1 + |x|)`. -/
noncomputable def u (x : ℝ) : ℝ := (1 + |x|)⁻¹

/-- The functions `e j x = x |x| e ^ (1 + |x|) u ^ (2 + j)`. They are odd. In terms of `u = u x` we
have `e j x = (1 - u) ^ 2 e ^ (1 / u) u ^ j` for `x ≥ 0`. -/
noncomputable def e (j : ℕ) (x : ℝ) : ℝ := x * |x| * exp (1 + |x|) * u x ^ (2 + j)

/-- The odd function `B a` with the coefficients `a`. -/
noncomputable def B (a : Seq) (x : ℝ) : ℝ := ∑' j, a j * (4⁻¹ : ℝ) ^ j * e j x

/-- The cocycle `F a (x, y) = B a (x + y) - B a x - B a y`. -/
noncomputable def F (a : Seq) (x y : ℝ) : ℝ := B a (x + y) - B a x - B a y

/-- The number `B a 1`. For almost all sequences `a` of numbers in the unit interval, the set
`{T a}` is not definable without parameters in the structure `(ℝ, ≤, +, ·, exp, F a)`. -/
noncomputable def T (a : Seq) : ℝ := B a 1

/-- The gradient of `F a (x, y)` in the first `m` coefficients of `a`. -/
noncomputable def lam (m : ℕ) (x y : ℝ) : Fin m → ℝ :=
  fun j ↦ (4⁻¹ : ℝ) ^ (j : ℕ) * (e j (x + y) - e j x - e j y)

/-- The gradient of `T a` in the first `m` coefficients of `a`. -/
noncomputable def tau (m : ℕ) : Fin m → ℝ := fun j ↦ (4⁻¹ : ℝ) ^ (j : ℕ) * e j 1

/-! ### The cone of gradients -/

/-- The closure of the set of all sums of `k` multiples of vectors `lam m x y`. -/
def W (k m : ℕ) : Set (Fin m → ℝ) :=
  closure {v | ∃ c x y : Fin k → ℝ, v = ∑ i, c i • lam m (x i) (y i)}

theorem isClosed_W (k m : ℕ) : IsClosed (W k m) := isClosed_closure

theorem zero_mem_W (k m : ℕ) : (0 : Fin m → ℝ) ∈ W k m :=
  subset_closure ⟨0, 0, 0, by simp⟩

theorem smul_mem_W {k m : ℕ} (c : ℝ) {v : Fin m → ℝ} (hv : v ∈ W k m) : c • v ∈ W k m := by
  refine map_mem_closure (continuous_const_smul c) hv ?_
  rintro _ ⟨c', x, y, rfl⟩
  exact ⟨fun i ↦ c * c' i, x, y, by simp [Finset.smul_sum, mul_smul]⟩

theorem add_mem_W {k k' m : ℕ} {v v' : Fin m → ℝ} (hv : v ∈ W k m) (hv' : v' ∈ W k' m) :
    v + v' ∈ W (k + k') m := by
  refine map_mem_closure₂ continuous_add hv hv' ?_
  rintro _ ⟨c, x, y, rfl⟩ _ ⟨c', x', y', rfl⟩
  exact ⟨Fin.append c c', Fin.append x x', Fin.append y y', by simp [Fin.sum_univ_add]⟩

theorem W_subset_W {k k' : ℕ} (h : k ≤ k') (m : ℕ) : W k m ⊆ W k' m := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
  intro v hv
  simpa using add_mem_W hv (zero_mem_W n m)

theorem neg_mem_W {k m : ℕ} {v : Fin m → ℝ} (hv : v ∈ W k m) : -v ∈ W k m := by
  simpa using smul_mem_W (-1) hv

theorem sub_mem_W {k k' m : ℕ} {v v' : Fin m → ℝ} (hv : v ∈ W k m) (hv' : v' ∈ W k' m) :
    v - v' ∈ W (k + k') m := by
  simpa [sub_eq_add_neg] using add_mem_W hv (neg_mem_W hv')

/-- Combinations of two vectors of `W k m` belong to `W (2 * k) m`. -/
theorem smul_add_smul_mem_W {k m : ℕ} {v v' : Fin m → ℝ} (hv : v ∈ W k m) (hv' : v' ∈ W k m)
    (α β : ℝ) : α • v + β • v' ∈ W (2 * k) m := by
  rw [two_mul]
  exact add_mem_W (smul_mem_W α hv) (smul_mem_W β hv')

theorem lam_mem_W (m : ℕ) (x y : ℝ) : lam m x y ∈ W 1 m :=
  subset_closure ⟨fun _ ↦ 1, fun _ ↦ x, fun _ ↦ y, by simp⟩

/-! ### The distance to a set -/

/-- The distance of `w` to the set `X`, cut off at `1`. So it is `1` if `X` is empty. -/
noncomputable def dst {d : ℕ} (X : Set (Fin d → ℝ)) (w : Fin d → ℝ) : ℝ :=
  (min (Metric.infEDist w X) 1).toReal

/-! ### The language and the structures -/

/-- The relation symbols of the language `Lc`. -/
inductive Rel : ℕ → Type
  /-- the order `x ≤ y` -/
  | le : Rel 2
  /-- the graph `x + y = z` of the addition -/
  | add : Rel 3
  /-- the graph `x * y = z` of the multiplication -/
  | mul : Rel 3
  /-- the graph `exp x = y` of the exponential function -/
  | exp : Rel 2
  /-- the graph `F a (x, y) = z` of the cocycle -/
  | cocycle : Rel 3

/-- The language with a relation symbol for the order and one for the graph of each of the functions
`x + y`, `x * y`, `exp x` and `F a (x, y)`. It has no function symbols and no constants. -/
def Lc : Language.{0, 0} := ⟨fun _ ↦ Empty, Rel⟩

instance : Lc.IsRelational := fun _ ↦ inferInstanceAs (IsEmpty Empty)

instance : Lc.IsOrdered := ⟨Rel.le⟩

instance : Countable Lc.Symbols := by
  let f : Lc.Symbols → ℕ := fun s ↦ match s with
    | .inl ⟨_, g⟩ => Empty.elim g
    | .inr ⟨_, .le⟩ => 0
    | .inr ⟨_, .add⟩ => 1
    | .inr ⟨_, .mul⟩ => 2
    | .inr ⟨_, .exp⟩ => 3
    | .inr ⟨_, .cocycle⟩ => 4
  refine Function.Injective.countable (f := f) ?_
  rintro (⟨_, ⟨⟩⟩ | ⟨_, ⟨⟩⟩) (⟨_, ⟨⟩⟩ | ⟨_, ⟨⟩⟩) h <;> first | rfl | simp [f] at h

/-- The structure `(ℝ, ≤, +, ·, exp, F a)`. It is not an instance because it depends on `a`. -/
@[instance_reducible]
noncomputable def str (a : Seq) : Lc.Structure ℝ where
  funMap g := Empty.elim g
  RelMap R := match R with
    | .le => fun v ↦ v 0 ≤ v 1
    | .add => fun v ↦ v 0 + v 1 = v 2
    | .mul => fun v ↦ v 0 * v 1 = v 2
    | .exp => fun v ↦ Real.exp (v 0) = v 1
    | .cocycle => fun v ↦ F a (v 0) (v 1) = v 2

theorem orderedStructure_str (a : Seq) : @Lc.OrderedStructure ℝ _ _ (str a) :=
  @OrderedStructure.mk Lc ℝ _ _ (str a) fun _ ↦ Iff.rfl

/-- The set that the formula `φ` without parameters defines in the structure
`(ℝ, ≤, +, ·, exp, F a)`. -/
def Sat (a : Seq) {d : ℕ} (φ : Lc.BoundedFormula Empty d) : Set (Fin d → ℝ) :=
  {w | @BoundedFormula.Realize Lc ℝ (str a) Empty d φ Empty.elim w}

/-- The terms of the language `Lc` are variables. -/
theorem exists_eq_var {d : ℕ} (t : Lc.Term (Empty ⊕ Fin d)) : ∃ i, t = Term.var (Sum.inr i) := by
  rcases t with (⟨⟨⟩⟩ | i) | ⟨g, _⟩
  · exact ⟨i, rfl⟩
  · exact isEmptyElim g

theorem sat_falsum (a : Seq) {d : ℕ} : Sat a (BoundedFormula.falsum (n := d)) = ∅ := rfl

theorem sat_equal (a : Seq) {d : ℕ} (i j : Fin d) :
    Sat a (BoundedFormula.equal (Term.var (Sum.inr i)) (Term.var (Sum.inr j))) =
      {w | w i = w j} := rfl

theorem sat_le (a : Seq) {d : ℕ} (i j : Fin d) :
    Sat a (BoundedFormula.rel (L := Lc) Rel.le
      ![Term.var (Sum.inr i), Term.var (Sum.inr j)]) = {w | w i ≤ w j} := rfl

theorem sat_add (a : Seq) {d : ℕ} (i j l : Fin d) :
    Sat a (BoundedFormula.rel (L := Lc) Rel.add
      ![Term.var (Sum.inr i), Term.var (Sum.inr j), Term.var (Sum.inr l)]) =
        {w | w i + w j = w l} := rfl

theorem sat_mul (a : Seq) {d : ℕ} (i j l : Fin d) :
    Sat a (BoundedFormula.rel (L := Lc) Rel.mul
      ![Term.var (Sum.inr i), Term.var (Sum.inr j), Term.var (Sum.inr l)]) =
        {w | w i * w j = w l} := rfl

theorem sat_exp (a : Seq) {d : ℕ} (i j : Fin d) :
    Sat a (BoundedFormula.rel (L := Lc) Rel.exp
      ![Term.var (Sum.inr i), Term.var (Sum.inr j)]) = {w | Real.exp (w i) = w j} := rfl

theorem sat_cocycle (a : Seq) {d : ℕ} (i j l : Fin d) :
    Sat a (BoundedFormula.rel (L := Lc) Rel.cocycle
      ![Term.var (Sum.inr i), Term.var (Sum.inr j), Term.var (Sum.inr l)]) =
        {w | F a (w i) (w j) = w l} := rfl

theorem sat_imp (a : Seq) {d : ℕ} (φ ψ : Lc.BoundedFormula Empty d) :
    Sat a (φ.imp ψ) = (Sat a φ)ᶜ ∪ Sat a ψ := by
  ext w
  exact imp_iff_not_or

theorem sat_all (a : Seq) {d : ℕ} (φ : Lc.BoundedFormula Empty (d + 1)) :
    Sat a φ.all = {w | ∀ x : ℝ, (Fin.snoc w x : Fin (d + 1) → ℝ) ∈ Sat a φ} := rfl

/-- To prove something about all formulas of the language `Lc` it is enough to look at the falsum,
the six kinds of atomic formulas, implications and universal quantifiers. -/
theorem formula_induction {P : ∀ d, Lc.BoundedFormula Empty d → Prop}
    (falsum : ∀ d, P d .falsum)
    (equal : ∀ d (i j : Fin d), P d (.equal (.var (.inr i)) (.var (.inr j))))
    (le : ∀ d (i j : Fin d), P d (.rel (L := Lc) Rel.le ![.var (.inr i), .var (.inr j)]))
    (add : ∀ d (i j l : Fin d),
      P d (.rel (L := Lc) Rel.add ![.var (.inr i), .var (.inr j), .var (.inr l)]))
    (mul : ∀ d (i j l : Fin d),
      P d (.rel (L := Lc) Rel.mul ![.var (.inr i), .var (.inr j), .var (.inr l)]))
    (exp : ∀ d (i j : Fin d), P d (.rel (L := Lc) Rel.exp ![.var (.inr i), .var (.inr j)]))
    (cocycle : ∀ d (i j l : Fin d),
      P d (.rel (L := Lc) Rel.cocycle ![.var (.inr i), .var (.inr j), .var (.inr l)]))
    (imp : ∀ d (φ ψ : Lc.BoundedFormula Empty d), P d φ → P d ψ → P d (φ.imp ψ))
    (all : ∀ d (φ : Lc.BoundedFormula Empty (d + 1)), P (d + 1) φ → P d φ.all)
    {d : ℕ} (φ : Lc.BoundedFormula Empty d) : P d φ := by
  induction φ with
  | falsum => exact falsum _
  | equal t₁ t₂ =>
    obtain ⟨i, rfl⟩ := exists_eq_var t₁
    obtain ⟨j, rfl⟩ := exists_eq_var t₂
    exact equal _ i j
  | @rel n l R ts =>
    choose r hr using fun q ↦ exists_eq_var (ts q)
    cases R with
    | le =>
      have : ts = ![.var (.inr (r 0)), .var (.inr (r 1))] := by
        ext1 q; fin_cases q <;> exact hr _
      exact this ▸ le _ _ _
    | add =>
      have : ts = ![.var (.inr (r 0)), .var (.inr (r 1)), .var (.inr (r 2))] := by
        ext1 q; fin_cases q <;> exact hr _
      exact this ▸ add _ _ _ _
    | mul =>
      have : ts = ![.var (.inr (r 0)), .var (.inr (r 1)), .var (.inr (r 2))] := by
        ext1 q; fin_cases q <;> exact hr _
      exact this ▸ mul _ _ _ _
    | exp =>
      have : ts = ![.var (.inr (r 0)), .var (.inr (r 1))] := by
        ext1 q; fin_cases q <;> exact hr _
      exact this ▸ exp _ _ _
    | cocycle =>
      have : ts = ![.var (.inr (r 0)), .var (.inr (r 1)), .var (.inr (r 2))] := by
        ext1 q; fin_cases q <;> exact hr _
      exact this ▸ cocycle _ _ _ _
  | imp φ ψ h₁ h₂ => exact imp _ φ ψ h₁ h₂
  | all φ h => exact all _ φ h

end P0066
