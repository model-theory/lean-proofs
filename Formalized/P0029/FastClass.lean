module

public import Formalized.Common.PeanoCoding
import Formalized.Vendor.AlphaCentauri.FirstOrder.Syntax
import Mathlib.Tactic.FinCases

/-!
# P0029: fast classes

Let `M` be a model of Peano arithmetic. We say that `w` *exceeds* `u` if `w` is larger than every
element of `M` that is definable from `u` (`P0029.Exceeds`). A *fast class* is a set `X` of pairs
`⟪u, w⟫` with the following properties (`P0029.IsFastClass`): every bounded part of `X` is coded in
`M`, for every `u` there is a `w` with `⟪u, w⟫ ∈ X`, and for all such pairs `w` exceeds `u`. Such a
set is not definable.

The theorem of this file says that a nonstandard model with a full satisfaction class has a fast
class (`P0029.Evaluation.exists_isFastClass`). S. T. Smith, *Nonstandard definability*, Ann. Pure
Appl. Logic 42 (1989), Theorem 2.10, proved that it has an undefinable class. The proof follows
R. Kossak and B. Wcisło, *Disjunctions with stopping conditions*, Bull. Symb. Log. 27 (2021),
Sections 3 to 5, where a stronger form of Smith's theorem is proved. The idea goes back to
A. H. Lachlan.

What we use of the satisfaction class is collected in `P0029.Evaluation`: every formula `γ` of `M`
with one free variable, of standard or nonstandard length, has a value `val γ`, which is a set of
elements of `M`. Negation, disjunction and quantifiers act on the values as they should.

## The proof

* The formula `β n` is a conjunction of `n` formulas. For a standard number `n`, its value is a set
  of pairs `⟪u, w⟫`; for given `u` it contains all sufficiently large `w`, and if the `i`-th formula
  defines a function, for some `i < n`, then `w` is larger than the value of this function at `u`.
* For a formula `γ` and a number `i` we can express by a formula `σ γ i` that the value of `γ` is a
  total class that is contained in the value of `β i`. If this is true for all standard numbers `i`,
  then the value of `γ` is a fast class.
* By recursion in `M` one can write down a disjunction with a stopping condition `next γ`. It says:
  take the first `i` such that `σ γ i` is false, and then `β i`. If there is a standard number `i`
  of this kind, then the value of `next γ` is the value of `β i`, and this needs only finitely many
  steps.
* Let `γ₀` be any formula and `γⱼ₊₁ = next γⱼ`, again by recursion in `M`. Suppose that no `γⱼ`
  gives a fast class. Then for every `j` there is a first standard `i = r(j)` such that `σ γⱼ i` is
  false, and `r(j) < r(j + 1)`. If `e` is nonstandard, then `r(e) > r(e - 1) > r(e - 2) > …` is an
  infinite descending sequence of natural numbers, a contradiction.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0029

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-! ### Elements that exceed all definable elements -/

/-- The element `w` is larger than every element that is definable from `u`: if some `y` satisfies
the formula `φ(y, u)`, then some `y < w` satisfies it. -/
def Exceeds (w u : M) : Prop :=
  ∀ φ : ArithmeticSemisentence 2, (∃ y, M ⊧/![y, u] φ) → ∃ y < w, M ⊧/![y, u] φ

/-- The element `w` exceeds `u` if and only if `w` is larger than the values of all definable
functions at `u`. -/
theorem exceeds_iff {w u : M} :
    Exceeds w u ↔ ∀ t : M → M, (DefFun fun v : Fin 1 → M ↦ t (v 0)) → t u < w := by
  constructor
  · rintro h t ⟨φ, hφ⟩
    have hφ' (y : M) : M ⊧/![y, u] φ ↔ y = t u := hφ y ![u]
    obtain ⟨y, hy, hyu⟩ := h φ ⟨t u, (hφ' _).mpr rfl⟩
    exact (hφ' y).mp hyu ▸ hy
  · intro h φ hφ
    obtain ⟨f, hf, hf'⟩ := exists_least (P := fun v : Fin 2 → M ↦ M ⊧/v φ) ⟨φ, fun _ ↦ Iff.rfl⟩
    exact ⟨f ![u], h (fun x ↦ f ![x]) (by show_definable [hf.comp]), (hf' ![u] hφ).1⟩

theorem Exceeds.mono {w w' u : M} (h : Exceeds w u) (hw : w ≤ w') : Exceeds w' u := fun φ hφ ↦ by
  obtain ⟨y, hy, hyu⟩ := h φ hφ
  exact ⟨y, hy.trans_le hw, hyu⟩

/-- An element that exceeds another one is nonstandard. -/
theorem Exceeds.isNonstandardElement {w u : M} (h : Exceeds w u) : IsNonstandardElement w :=
  fun n ↦ exceeds_iff.mp h (fun _ ↦ (n : M)) (by show_definable)

/-! ### Classes -/

/-- Every bounded part of the set `X` is coded by an element of `M`. Such a set is called a class
of `M`. -/
def Coded (X : Set M) : Prop := ∀ b : M, ∃ s : M, ∀ z < b, (z ∈ s ↔ z ∈ X)

/-- For every `u` there is a pair `⟪u, w⟫` in `X`. -/
def Total (X : Set M) : Prop := ∀ u : M, ∃ w, ⟪u, w⟫ ∈ X

/-- The set `X` is a **fast class**: its bounded parts are coded in `M`, for every `u` there is a
pair `⟪u, w⟫` in `X`, and for all these pairs `w` is larger than every element that is definable
from `u`. -/
structure IsFastClass (X : Set M) : Prop where
  coded : Coded X
  total : Total X
  exceeds {u w : M} : ⟪u, w⟫ ∈ X → Exceeds w u

/-- Every definable set is a class. -/
theorem coded_setOf {P : M → Prop} (hP : DefPred fun v : Fin 1 → M ↦ P (v 0)) :
    Coded {z | P z} := fun b ↦ by
  obtain ⟨s, hs⟩ := hP.exists_code ![] b
  exact ⟨s, fun z hz ↦ (hs z).trans (and_iff_right hz)⟩

theorem coded_univ : Coded (Set.univ : Set M) :=
  coded_setOf (P := fun _ : M ↦ True) ⟨⊤, fun _ ↦ by simp⟩

theorem Coded.inter {X Y : Set M} (hX : Coded X) (hY : Coded Y) : Coded (X ∩ Y) := fun b ↦ by
  obtain ⟨s, hs⟩ := hX b
  obtain ⟨t, ht⟩ := hY b
  obtain ⟨r, hr⟩ := DefPred.exists_code (P := fun v : Fin 3 → M ↦ v 0 ∈ v 1 ∧ v 0 ∈ v 2)
    (by show_definable) ![s, t] b
  refine ⟨r, fun z hz ↦ (hr z).trans ((and_iff_right hz).trans ?_)⟩
  exact and_congr (hs z hz) (ht z hz)

/-- The set of all pairs `⟪u, w⟫` such that `X` contains a pair `⟪u, y⟫` with `y < w`. -/
def above (X : Set M) : Set M := {c | ∃ z ∈ X, π₁ z = π₁ c ∧ π₂ z < π₂ c}

theorem Coded.above {X : Set M} (hX : Coded X) : Coded (above X) := fun b ↦ by
  obtain ⟨s, hs⟩ := hX b
  obtain ⟨r, hr⟩ := DefPred.exists_code (P := fun v : Fin 3 → M ↦ ∃ z < v 2, z ∈ v 1 ∧
    π₁ z = π₁ (v 0) ∧ π₂ z < π₂ (v 0)) (by show_definable) ![s, b] b
  refine ⟨r, fun c hc ↦ (hr c).trans ((and_iff_right hc).trans ?_)⟩
  constructor
  · rintro ⟨z, hz, hzs, h⟩
    exact ⟨z, (hs z hz).mp hzs, h⟩
  · rintro ⟨z, hz, h₁, h₂⟩
    have hzb : z < b := by
      rw [← pair_unpair z, h₁]
      exact (pair_lt_pair_right _ h₂).trans_eq (pair_unpair c) |>.trans hc
    exact ⟨z, hzb, (hs z hzb).mpr hz, h₁, h₂⟩

/-- **A fast class is not definable**, even if parameters are allowed. Suppose that `X` is defined
with the parameter `p`. For every `u` let `t u` be the least `w` such that `⟪u, w⟫` belongs to the
set that is defined in the same way with the parameter `u`. Then `⟪p, t p⟫` belongs to `X`, but
`t p` is definable from `p`. -/
theorem IsFastClass.not_definable {X : Set M} (hX : IsFastClass X) :
    ¬ℒₒᵣ-predicate fun z ↦ z ∈ X := by
  classical
  intro hdef
  -- the parameters in the definition, as one element
  obtain ⟨Q, hQ, p, hp⟩ : ∃ Q : (Fin 2 → M) → Prop, DefPred Q ∧ ∃ p, ∀ z, Q ![z, p] ↔ z ∈ X := by
    have : Inhabited M := ⟨0⟩
    obtain ⟨φ, hφ⟩ := hdef
    let n := φ.fvarList.length
    have hn (x : M) : φ.idxOfFVar x < n + 1 := Nat.lt_succ_of_le List.idxOf_le_length
    let σ : ArithmeticSemisentence (1 + (n + 1)) := Rew.bindParams ℒₒᵣ 1 (n + 1) ▹
      Rew.rewriteMap (fun x ↦ (⟨φ.idxOfFVar x, hn x⟩ : Fin (n + 1))) ▹ φ
    let b : Fin (n + 1) → M := fun i ↦ φ.enumerateFVar i
    have hσ (z : M) : M ⊧/(Fin.append ![z] b) σ ↔ z ∈ X := by
      rw [Semiformula.eval_bindParams, Semiformula.eval_rewriteMap]
      simpa [Function.comp_def, b] using hφ ![z]
    refine ⟨fun v ↦ M ⊧/(Fin.append ![v 0] fun i : Fin (n + 1) ↦ nth (v 1) ((i : ℕ) : M)) σ,
      .eval σ fun j ↦ ?_, matrixToVec b, fun z ↦ ?_⟩
    · refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) j
      · simpa using DefFun.proj (M := M) (0 : Fin 2)
      · simpa using DefFun.nth (.proj (1 : Fin 2)) (.natCast (M := M) (j : ℕ))
    · have h₁ : (fun i : Fin (n + 1) ↦ nth (matrixToVec b) ((i : ℕ) : M)) = b :=
        funext fun i ↦ matrixToVec_nth b i
      exact (iff_of_eq (congrArg (fun c ↦ M ⊧/(Fin.append ![z] c) σ) h₁)).trans (hσ z)
  obtain ⟨t, ht, ht'⟩ := exists_least (P := fun v : Fin 2 → M ↦ Q ![⟪v 1, v 0⟫, v 1])
    (by show_definable [hQ.comp])
  obtain ⟨w, hw⟩ := hX.total p
  have h₁ := (ht' ![p] ⟨w, (hp _).mpr hw⟩).1
  exact (exceeds_iff.mp (hX.exceeds ((hp _).mp h₁)) (fun u ↦ t ![u])
    (by show_definable [ht.comp])).false

/-! ### Values of formulas -/

/-- What we need of a full satisfaction class. Certain elements of `M` are called formulas, and
every formula `γ` has a value `val γ`, a set of elements of `M`. The conditions say the following.

* The set of all formulas is definable.
* Negation and disjunction are definable functions, and they act on the values as they should.
* If `P c z` is a definable relation, then the quantifier `∃ z, P c z ∧ γ(z)` is a definable
  function of `γ`, and it acts on the values as it should.
* Every definable set is the value of a formula that is a standard number. -/
structure Evaluation (IsFml : M → Prop) (val : M → Set M) : Prop where
  definable : DefPred fun v : Fin 1 → M ↦ IsFml (v 0)
  neg : ∃ f : M → M, (DefFun fun v : Fin 1 → M ↦ f (v 0)) ∧
    ∀ γ, IsFml γ → IsFml (f γ) ∧ val (f γ) = (val γ)ᶜ
  or : ∃ f : M → M → M, (DefFun fun v : Fin 2 → M ↦ f (v 0) (v 1)) ∧
    ∀ γ δ, IsFml γ → IsFml δ → IsFml (f γ δ) ∧ val (f γ δ) = val γ ∪ val δ
  ex (P : M → M → Prop) : (DefPred fun v : Fin 2 → M ↦ P (v 0) (v 1)) →
    ∃ f : M → M, (DefFun fun v : Fin 1 → M ↦ f (v 0)) ∧
      ∀ γ, IsFml γ → IsFml (f γ) ∧ val (f γ) = {c | ∃ z ∈ val γ, P c z}
  exists_nat (P : M → Prop) : (DefPred fun v : Fin 1 → M ↦ P (v 0)) →
    ∃ n : ℕ, IsFml (n : M) ∧ val n = {c | P c}

namespace Evaluation

variable {IsFml : M → Prop} {val : M → Set M} {n : ℕ}

/-- The operation `F` on sets can be carried out by a definable function on the formulas. -/
def Op (IsFml : M → Prop) (val : M → Set M) (F : (Fin n → Set M) → Set M) : Prop :=
  ∃ f : (Fin n → M) → M, DefFun f ∧ ∀ γ : Fin n → M, (∀ i, IsFml (γ i)) →
    IsFml (f γ) ∧ val (f γ) = F fun i ↦ val (γ i)

variable {F G : (Fin n → Set M) → Set M}

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
theorem Op.congr (hF : Op IsFml val F) (h : ∀ X c, c ∈ F X ↔ c ∈ G X) : Op IsFml val G := by
  obtain rfl : F = G := funext fun X ↦ Set.ext (h X)
  exact hF

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
theorem Op.proj (i : Fin n) : Op IsFml val fun X : Fin n → Set M ↦ X i :=
  ⟨fun γ ↦ γ i, .proj i, fun _ h ↦ ⟨h i, rfl⟩⟩

variable (h : Evaluation IsFml val)

include h

theorem op_compl (hF : Op IsFml val F) : Op IsFml val fun X ↦ (F X)ᶜ := by
  obtain ⟨f, hf, hf'⟩ := hF
  obtain ⟨g, hg, hg'⟩ := h.neg
  refine ⟨fun γ ↦ g (f γ), hg.app₁ hf, fun γ hγ ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := hg' _ (hf' γ hγ).1
  exact ⟨h₁, h₂.trans (by rw [(hf' γ hγ).2])⟩

theorem op_union (hF : Op IsFml val F) (hG : Op IsFml val G) :
    Op IsFml val fun X ↦ F X ∪ G X := by
  obtain ⟨f, hf, hf'⟩ := hF
  obtain ⟨f₂, hf₂, hf₂'⟩ := hG
  obtain ⟨g, hg, hg'⟩ := h.or
  refine ⟨fun γ ↦ g (f γ) (f₂ γ), hg.app₂ hf hf₂, fun γ hγ ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := hg' _ _ (hf' γ hγ).1 (hf₂' γ hγ).1
  exact ⟨h₁, h₂.trans (by rw [(hf' γ hγ).2, (hf₂' γ hγ).2])⟩

theorem op_inter (hF : Op IsFml val F) (hG : Op IsFml val G) :
    Op IsFml val fun X ↦ F X ∩ G X :=
  (h.op_compl (h.op_union (h.op_compl hF) (h.op_compl hG))).congr fun X c ↦ by simp

theorem op_ex (hF : Op IsFml val F) {P : M → M → Prop}
    (hP : DefPred fun v : Fin 2 → M ↦ P (v 0) (v 1)) :
    Op IsFml val fun X ↦ {c | ∃ z ∈ F X, P c z} := by
  obtain ⟨f, hf, hf'⟩ := hF
  obtain ⟨g, hg, hg'⟩ := h.ex P hP
  refine ⟨fun γ ↦ g (f γ), hg.app₁ hf, fun γ hγ ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := hg' _ (hf' γ hγ).1
  exact ⟨h₁, h₂.trans (by rw [(hf' γ hγ).2])⟩

/-- A formula says that the value of another formula is total. -/
theorem op_total (hF : Op IsFml val F) : Op IsFml val fun X ↦ {_c | Total (F X)} :=
  (h.op_compl (h.op_ex (P := fun _ _ ↦ True) (h.op_compl (h.op_ex (P := fun c z ↦ π₁ z = c) hF
    (by show_definable))) ⟨⊤, fun _ ↦ by simp⟩)).congr fun X c ↦ by
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, and_true, not_exists_not]
      refine forall_congr' fun u ↦ ⟨?_, ?_⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨π₂ z, by simpa using hz⟩
      · rintro ⟨w, hw⟩
        exact ⟨_, hw, by simp⟩

/-- A formula says that the value of another formula is a class. -/
theorem op_coded (hF : Op IsFml val F) : Op IsFml val fun X ↦ {_c | Coded (F X)} :=
  (h.op_total (h.op_compl (h.op_union
    (h.op_ex (P := fun c z ↦ z < π₁ c ∧ z ∈ π₂ c) (h.op_compl hF) (by show_definable))
    (h.op_ex (P := fun c z ↦ z < π₁ c ∧ z ∉ π₂ c) hF (by show_definable))))).congr fun X c ↦ by
      refine forall_congr' fun b ↦ exists_congr fun s ↦ ?_
      simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, pi₁_pair, pi₂_pair, not_or,
        not_exists, not_and, not_not]
      constructor
      · rintro ⟨h₁, h₂⟩ z hz
        exact ⟨fun hs ↦ by_contra fun hX ↦ h₁ z hX hz hs, fun hX ↦ h₂ z hX hz⟩
      · intro h₁
        exact ⟨fun z hX hz hs ↦ hX ((h₁ z hz).mp hs), fun z hX hz ↦ (h₁ z hz).mpr hX⟩

/-- A formula says that the value of one formula is contained in the value of another one. -/
theorem op_subset (hF : Op IsFml val F) (hG : Op IsFml val G) :
    Op IsFml val fun X ↦ {_c | F X ⊆ G X} :=
  (h.op_compl (h.op_ex (P := fun _ _ ↦ True) (h.op_inter hF (h.op_compl hG))
    ⟨⊤, fun _ ↦ by simp⟩)).congr fun X c ↦ by
      simp [Set.subset_def]

/-! ### The formulas `β n` and `σ γ i` -/

/-- The set `X` is a total class that is contained in `Y`. -/
def Good (X Y : Set M) : Prop := Total X ∧ Coded X ∧ X ⊆ Y

/-- If the value `X` of a formula is a total class, for example the graph of a definable function
`t`, then we consider the set of all pairs `⟪u, w⟫` such that `w` is larger than some `y` with
`⟪u, y⟫ ∈ X`. Otherwise we consider the set `M`. -/
theorem op_above : Op IsFml val fun X : Fin 1 → Set M ↦
    {c | Total (X 0) ∧ Coded (X 0) → c ∈ above (X 0)} :=
  (h.op_union (h.op_compl (h.op_inter (h.op_total (.proj 0)) (h.op_coded (.proj 0))))
    (h.op_ex (P := fun c z ↦ π₁ z = π₁ c ∧ π₂ z < π₂ c) (.proj 0) (by show_definable))).congr
      fun X c ↦ by
        simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, above]
        tauto

/-- The formula "if the value of the first formula is not a total class that is contained in the
value of the second formula, then the second formula, otherwise the third formula". -/
theorem op_step : Op IsFml val fun X : Fin 3 → Set M ↦
    {c | (¬Good (X 0) (X 1) ∧ c ∈ X 1) ∨ (Good (X 0) (X 1) ∧ c ∈ X 2)} := by
  have h₁ : Op IsFml val fun X : Fin 3 → Set M ↦ {_c | Good (X 0) (X 1)} :=
    (h.op_inter (h.op_total (.proj 0)) (h.op_inter (h.op_coded (.proj 0))
      (h.op_subset (.proj 0) (.proj 1)))).congr fun _ _ ↦ Iff.rfl
  exact (h.op_union (h.op_inter (h.op_compl h₁) (.proj 1)) (h.op_inter h₁ (.proj 2))).congr
    fun _ _ ↦ Iff.rfl

/-- The sequence of the formulas `β n`. The value of `β 0` is `M`. If `n` is a formula, then
`β (n + 1)` is the conjunction of `β n` and of the formula of `op_above` for `n`. -/
theorem exists_beta : ∃ β : M → M, (DefFun fun v : Fin 1 → M ↦ β (v 0)) ∧ (∀ x, IsFml (β x)) ∧
    val (β 0) = Set.univ ∧ ∀ x, val (β (x + 1)) =
      {c | c ∈ val (β x) ∧ (IsFml x → Total (val x) ∧ Coded (val x) → c ∈ above (val x))} := by
  classical
  obtain ⟨f, hf, hf'⟩ := h.op_above
  obtain ⟨g, hg, hg'⟩ := h.op_inter (F := fun X : Fin 2 → Set M ↦ X 0) (.proj 0) (.proj 1)
  obtain ⟨n₀, hn₀, hn₀'⟩ := h.exists_nat (fun _ ↦ True) ⟨⊤, fun _ ↦ by simp⟩
  obtain ⟨G, hG, hG0, hGs⟩ := exists_rec
    (F := fun v : Fin 2 → M ↦ if IsFml (v 1) then g ![v 0, f ![v 1]] else v 0)
    (.ite (h.definable.app₁ (.proj 1)) (by show_definable [hg.comp, hf.comp]) (.proj 0))
    (z := fun _ : Fin 0 → M ↦ (n₀ : M)) (.natCast n₀)
  have h0 : G ![0] = n₀ := hG0 ![]
  have hs (x : M) : G ![x + 1] = if IsFml x then g ![G ![x], f ![x]] else G ![x] := hGs x ![]
  have hfml (x : M) : IsFml (G ![x]) := by
    refine DefPred.ind (P := fun v : Fin 1 → M ↦ IsFml (G v)) (h.definable.app₁ hG) ![] ?_ ?_ x
    · exact h0 ▸ hn₀
    · intro x hx
      rw [show G ((x + 1) :> ![]) = _ from hs x]
      split_ifs with hxf
      · exact (hg' _ (Fin.forall_fin_two.mpr ⟨hx, (hf' ![x] (by simpa using hxf)).1⟩)).1
      · exact hx
  refine ⟨fun x ↦ G ![x], by show_definable [hG.comp], hfml, ?_, fun x ↦ ?_⟩
  · simp [h0, hn₀']
  · simp only [hs]
    split_ifs with hxf
    · obtain ⟨h₁, h₂⟩ := hf' ![x] (by simpa using hxf)
      rw [(hg' _ (Fin.forall_fin_two.mpr ⟨hfml x, h₁⟩)).2]
      ext c
      simp [h₂, hxf]
    · ext c
      simp [hxf]

/-- **Disjunctions with a stopping condition.** Let `β` be a definable sequence of formulas. There
is a definable function `Δ` with the following property. Let `γ` be a formula and `d = i + (k + 1)`.
If the value of `γ` is not a total class that is contained in the value of `β i`, then the formula
`Δ (k + 1) d γ` is equivalent to `β i`, and otherwise it is equivalent to `Δ k d γ`. -/
theorem exists_delta {β : M → M} (hβ : DefFun fun v : Fin 1 → M ↦ β (v 0))
    (hβ' : ∀ x, IsFml (β x)) : ∃ Δ : M → M → M → M,
      (DefFun fun v : Fin 3 → M ↦ Δ (v 0) (v 1) (v 2)) ∧
      (∀ k d γ, IsFml γ → IsFml (Δ k d γ)) ∧
      ∀ k i γ, IsFml γ → val (Δ (k + 1) (i + (k + 1)) γ) =
        {c | (¬Good (val γ) (val (β i)) ∧ c ∈ val (β i)) ∨
          (Good (val γ) (val (β i)) ∧ c ∈ val (Δ k (i + (k + 1)) γ))} := by
  obtain ⟨s, hs, hs'⟩ := h.op_step
  have hs'' (a b c : M) (ha : IsFml a) (hb : IsFml b) (hc : IsFml c) :=
    hs' ![a, b, c] (by intro i; fin_cases i; exacts [ha, hb, hc])
  -- the index `i` as a function of `k` and `d = i + (k + 1)`
  obtain ⟨ι, hι, hι'⟩ := exists_least (P := fun v : Fin 3 → M ↦ v 0 + (v 1 + 1) = v 2)
    (by show_definable)
  have hιi (k i : M) : ι ![k, i + (k + 1)] = i :=
    add_right_cancel (hι' ![k, i + (k + 1)] ⟨i, rfl⟩).1
  obtain ⟨G, hG, hG0, hGs⟩ := exists_rec
    (F := fun v : Fin 4 → M ↦ s ![v 3, β (ι ![v 1, v 2]), v 0])
    (by show_definable [hs.comp, hβ.app₁, hι.comp])
    (z := fun _ : Fin 2 → M ↦ β 0) (by show_definable [hβ.app₁])
  have h0 (d γ : M) : G ![0, d, γ] = β 0 := hG0 ![d, γ]
  have hsucc (k d γ : M) : G ![k + 1, d, γ] = s ![γ, β (ι ![k, d]), G ![k, d, γ]] :=
    hGs k ![d, γ]
  have hfml (k d γ : M) (hγ : IsFml γ) : IsFml (G ![k, d, γ]) := by
    refine DefPred.ind (P := fun v : Fin 3 → M ↦ IsFml (v 2) → IsFml (G v))
      ((h.definable.app₁ (.proj 2)).imp (h.definable.app₁ hG)) ![d, γ] ?_ ?_ k hγ
    · exact fun _ ↦ (h0 d γ).symm ▸ hβ' 0
    · intro k hk hγ
      rw [show G ((k + 1) :> ![d, γ]) = _ from hsucc k d γ]
      exact (hs'' _ _ _ hγ (hβ' _) (hk hγ)).1
  refine ⟨fun k d γ ↦ G ![k, d, γ], by show_definable [hG.comp], hfml, fun k i γ hγ ↦ ?_⟩
  simp only [hsucc, hιi]
  exact (hs'' _ _ _ hγ (hβ' _) (hfml _ _ _ hγ)).2

omit h in
/-- A nonstandard element has a nonstandard predecessor. -/
theorem _root_.P0029.exists_eq_add_one {k : M} (hk : IsNonstandardElement k) :
    ∃ k', k = k' + 1 ∧ IsNonstandardElement k' := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 :=
    ⟨k - 1, (sub_add_self_of_le (one_le_of_zero_lt _ (by simpa using hk 0))).symm⟩
  exact ⟨k', rfl, fun n ↦ by simpa using hk (n + 1)⟩

omit h in
/-- The main property of the disjunctions with a stopping condition: if `i` is the first standard
number for which the value of `γ` is not a total class that is contained in the value of `β i`, then
the formula `Δ k k γ` is equivalent to `β i`, for every nonstandard `k`. -/
theorem val_delta {β : M → M} {Δ : M → M → M → M} {γ : M}
    (hΔ : ∀ k i, val (Δ (k + 1) (i + (k + 1)) γ) =
        {c | (¬Good (val γ) (val (β i)) ∧ c ∈ val (β i)) ∨
          (Good (val γ) (val (β i)) ∧ c ∈ val (Δ k (i + (k + 1)) γ))}) {i : ℕ}
    (hi : ¬Good (val γ) (val (β i))) (hmin : ∀ m < i, Good (val γ) (val (β m))) {k : M}
    (hk : IsNonstandardElement k) : val (Δ k k γ) = val (β i) := by
  have key (m : ℕ) (hm : m ≤ i) : ∀ k : M, IsNonstandardElement k →
      val (Δ k (((i - m : ℕ) : M) + k) γ) = val (β i) := by
    induction m with
    | zero =>
      intro k hk
      obtain ⟨k, rfl, -⟩ := exists_eq_add_one hk
      rw [hΔ]
      simp [hi]
    | succ m ih =>
      intro k hk
      obtain ⟨k, rfl, hk'⟩ := exists_eq_add_one hk
      have h₁ : ((i - m : ℕ) : M) + k = ((i - (m + 1) : ℕ) : M) + (k + 1) := by
        rw [show i - m = i - (m + 1) + 1 by omega]
        push_cast
        rw [add_assoc, add_comm 1 k]
      rw [hΔ, ← h₁, ih (by omega) k hk']
      simp [hmin _ (show i - (m + 1) < i by omega)]
  simpa using key i le_rfl k hk

/-! ### The theorem -/

omit h in
/-- The value of `β i` for a standard number `i`: it is a class, and for every `u` it contains the
pairs `⟪u, w⟫` for all sufficiently large `w`. -/
theorem val_beta {β : M → M} (h0 : val (β 0) = Set.univ) (hs : ∀ x, val (β (x + 1)) =
    {c | c ∈ val (β x) ∧ (IsFml x → Total (val x) ∧ Coded (val x) → c ∈ above (val x))}) (i : ℕ) :
    Coded (val (β i)) ∧ ∀ u, ∃ w₀, ∀ w, w₀ ≤ w → ⟪u, w⟫ ∈ val (β i) := by
  induction i with
  | zero =>
    rw [Nat.cast_zero, h0]
    exact ⟨coded_univ, fun _ ↦ ⟨0, fun _ _ ↦ trivial⟩⟩
  | succ i ih =>
    obtain ⟨h₁, h₂⟩ := ih
    rw [Nat.cast_succ, hs]
    by_cases hi : IsFml (i : M) ∧ Total (val i) ∧ Coded (val i)
    · obtain ⟨hif, hit, hic⟩ := hi
      have h₃ : {c | c ∈ val (β i) ∧ (IsFml (i : M) → Total (val i) ∧ Coded (val i) →
          c ∈ above (val (i : M)))} = val (β i) ∩ above (val (i : M)) :=
        Set.ext fun c ↦ and_congr_right fun _ ↦ ⟨fun h ↦ h hif ⟨hit, hic⟩, fun h _ _ ↦ h⟩
      rw [h₃]
      refine ⟨h₁.inter hic.above, fun u ↦ ?_⟩
      obtain ⟨w₀, hw₀⟩ := h₂ u
      obtain ⟨y, hy⟩ := hit u
      refine ⟨max w₀ (y + 1), fun w hw ↦ ⟨hw₀ w ((le_max_left _ _).trans hw), ?_⟩⟩
      refine ⟨_, hy, by simp, ?_⟩
      simpa using succ_le_iff_lt.mp ((le_max_right _ _).trans hw)
    · have h₃ : {c | c ∈ val (β i) ∧ (IsFml (i : M) → Total (val i) ∧ Coded (val i) →
          c ∈ above (val (i : M)))} = val (β i) :=
        Set.ext fun c ↦ and_iff_left fun h₄ h₅ ↦ absurd ⟨h₄, h₅⟩ hi
      rw [h₃]
      exact ⟨h₁, h₂⟩

/-- **A nonstandard model with a full satisfaction class has a fast class.** -/
theorem exists_isFastClass {e : M} (he : IsNonstandardElement e) :
    ∃ γ, IsFml γ ∧ IsFastClass (val γ) := by
  classical
  obtain ⟨β, hβ, hβ', hβ0, hβs⟩ := h.exists_beta
  obtain ⟨Δ, hΔ, hΔ', hΔs⟩ := h.exists_delta hβ hβ'
  have hval (i : ℕ) := val_beta hβ0 hβs i
  have hmono {m i : ℕ} (hmi : m ≤ i) : val (β i) ⊆ val (β m) := by
    induction hmi with
    | refl => exact subset_rfl
    | @step i _ ih =>
      refine subset_trans (fun c hc ↦ ?_) ih
      rw [Nat.succ_eq_add_one, Nat.cast_succ, hβs] at hc
      exact hc.1
  have hgood {m i : ℕ} (hmi : m ≤ i) : Good (val (β i)) (val (β m)) :=
    ⟨fun u ↦ by obtain ⟨w, hw⟩ := (hval i).2 u; exact ⟨w, hw w le_rfl⟩, (hval i).1, hmono hmi⟩
  -- the sequence of the formulas `γ x`
  obtain ⟨G, hG, hG0, hGs⟩ := exists_rec (F := fun v : Fin 3 → M ↦ Δ (v 2) (v 2) (v 0))
    (hΔ.comp (F := fun v : Fin 3 → M ↦ ![v 2, v 2, v 0]) (by show_definable))
    (z := fun _ : Fin 1 → M ↦ β 0)
    (by show_definable [hβ.app₁])
  have hγ0 : G ![0, e] = β 0 := hG0 ![e]
  have hγs (x : M) : G ![x + 1, e] = Δ e e (G ![x, e]) := hGs x ![e]
  have hfml (x : M) : IsFml (G ![x, e]) := by
    refine DefPred.ind (P := fun v : Fin 2 → M ↦ IsFml (G v)) (h.definable.app₁ hG) ![e] ?_ ?_ x
    · exact hγ0.symm ▸ hβ' 0
    · intro x hx
      rw [show G ((x + 1) :> ![e]) = _ from hγs x]
      exact hΔ' _ _ _ hx
  -- it is enough that one of the values is contained in all `β i`
  suffices h₁ : ∃ x, ∀ i : ℕ, Good (val (G ![x, e])) (val (β i)) by
    obtain ⟨x, hx⟩ := h₁
    refine ⟨_, hfml x, (hx 0).2.1, (hx 0).1, fun {u w} huw ↦ exceeds_iff.mpr fun t ht ↦ ?_⟩
    obtain ⟨n, hn, hn'⟩ := h.exists_nat (fun z ↦ π₂ z = t (π₁ z)) (by show_definable [ht.app₁])
    have h₂ := (hx (n + 1)).2.2 huw
    rw [Nat.cast_succ, hβs, hn'] at h₂
    obtain ⟨z, hz, hz₁, hz₂⟩ := h₂.2 hn ⟨fun u ↦ ⟨t u, by simp⟩,
      coded_setOf (by show_definable [ht.app₁])⟩
    rw [pi₁_pair] at hz₁
    rw [pi₂_pair] at hz₂
    rw [show π₂ z = t (π₁ z) from hz, hz₁] at hz₂
    exact hz₂
  by_contra hcon
  push Not at hcon
  -- the first number `i` for which this is false grows with `x`
  have hlt (x : M) : Nat.find (hcon x) < Nat.find (hcon (x + 1)) := by
    have h₂ : val (G ![x + 1, e]) = val (β (Nat.find (hcon x))) := by
      rw [hγs]
      exact val_delta (fun k i ↦ hΔs k i _ (hfml x)) (Nat.find_spec (hcon x))
        (fun m hm ↦ by simpa using Nat.find_min (hcon x) hm) he
    refine (Nat.lt_find_iff _ _).mpr fun m hm ↦ ?_
    rw [h₂]
    simpa using hgood hm
  have key (n : ℕ) : ∀ x, IsNonstandardElement x → Nat.find (hcon x) ≠ n := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rintro x hx rfl
      obtain ⟨x, rfl, hx'⟩ := exists_eq_add_one hx
      exact ih _ (hlt x) x hx' rfl
  exact key _ e he rfl

end Evaluation

end P0029
