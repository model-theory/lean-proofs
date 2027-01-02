module

public import Formalized.P0025.Degrees.DefModel
public import Formalized.P0025.Dichotomy.Models
public import Mathlib.ModelTheory.Definability
public import Mathlib.ModelTheory.ElementarySubstructures

/-!
# P0025: the elements that are definable from a nonstandard element

Let `N` be a model of the theory `P0025.defTheory`, which has constants `cₖ` for the elements that
are definable from the nonstandard element `c₀`. The values of the constants form an elementary
substructure of `N` for the language `{0, S, +, ·, <}` (`P0025.defSub`,
`P0025.isElementary_defSub`). It is a nonstandard model of `PA⁻` that satisfies induction for all
formulas without parameters. In particular, it is a model of `IE₁⁻`
(`P0025.isModelIE₁Minus_defElem`).

The reason is the following. Let `Y` be a nonempty subset of `N` that is definable with parameters
from the substructure. Then `Y` is definable with the parameter `c₀` alone, and so the theory says
that its smallest element is the value of a constant.
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

namespace P0025

open Question

/-- Every element of a model of `PA⁻` that is different from `0` is the successor of a smaller
element. -/
theorem exists_opSucc_eq {M : Type} [s : lang.Structure M] (h : IsModelPAMinus M) {b : M}
    (hb : b ≠ opZero M) : ∃ z, opSucc z = b ∧ z <ₘ b := by
  obtain ⟨i, rfl⟩ := exists_paMinus h
  rcases eq_zero_or_eq_add_one b with h₁ | ⟨z, rfl⟩
  · exact absurd h₁ hb
  · exact ⟨z, rfl, lt_add_one_iff.2 le_rfl⟩

section

variable {N : Type} [langC.Structure N]

/-- The structure for the language `{0, S, +, ·, <}`, as an instance. -/
local instance : lang.Structure N := baseStr N

/-- The formula `φ(c₀, y)` defines a set with the parameter `c₀`. -/
theorem definable_of_formula (φ : lang.BoundedFormula Empty 2) :
    ({con N 0} : Set N).Definable lang {v : Fin 1 → N | φ.Realize default ![con N 0, v 0]} := by
  refine Set.definable_iff_exists_formula_sum.2 ⟨φ.toFormula.relabel
    (Sum.elim Empty.elim ![.inl ⟨con N 0, rfl⟩, .inr 0]), ?_⟩
  ext v
  simp only [Set.mem_ofPred_eq, Formula.realize_relabel, BoundedFormula.realize_toFormula]
  refine iff_of_eq (congrArg₂ φ.Realize (Subsingleton.elim _ _) (funext fun i => ?_))
  fin_cases i <;> rfl

/-- A set that is definable with the parameter `c₀` is defined by some formula `φ(c₀, y)`. -/
theorem exists_formula_of_definable {Y : Set N}
    (hY : ({con N 0} : Set N).Definable lang {v : Fin 1 → N | v 0 ∈ Y}) :
    ∃ φ : lang.BoundedFormula Empty 2, ∀ y, φ.Realize default ![con N 0, y] ↔ y ∈ Y := by
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.1 hY
  refine ⟨BoundedFormula.relabel (n := 2) (k := 0)
    (Sum.elim (fun _ => .inr 0) fun _ => .inr 1) φ, fun y => ?_⟩
  have h : y ∈ Y ↔ (fun _ : Fin 1 => y) ∈ {v : Fin 1 → N | v 0 ∈ Y} := Iff.rfl
  rw [h, hφ]
  refine (BoundedFormula.realize_relabel (m := 2) (n := 0)).trans ?_
  refine iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) (funext fun o => ?_)
    (Subsingleton.elim _ _))
  rcases o with ⟨a, ha⟩ | i
  · exact (show a = con N 0 from ha).symm
  · rfl

variable (hN : N ⊨ defTheory)

include hN

/-- A nonempty set that is definable with the parameter `c₀` has a smallest element, and this is the
value of a constant. -/
theorem exists_con_least {Y : Set N}
    (hY : ({con N 0} : Set N).Definable lang {v : Fin 1 → N | v 0 ∈ Y}) (hne : Y.Nonempty) :
    ∃ k, con N k ∈ Y ∧ ∀ y, y <ₘ con N k → y ∉ Y := by
  obtain ⟨φ, hφ⟩ := exists_formula_of_definable hY
  obtain ⟨-, -, h, -⟩ := defTheory_consequences hN
  obtain ⟨h₁, h₂⟩ := h φ
  obtain ⟨y, hy⟩ := hne
  exact ⟨_, (hφ _).1 (h₁ ⟨y, (hφ y).2 hy⟩), fun y hy hy' => h₂ y hy ((hφ y).2 hy')⟩

/-- The value of every constant is definable from `c₀`. -/
theorem definable_con (k : ℕ) :
    ({con N 0} : Set N).Definable lang {v : Fin 1 → N | v 0 = con N k} := by
  obtain ⟨hPA, -, h, h'⟩ := defTheory_consequences hN
  match k with
  | 0 =>
    refine (Set.definable_iff_exists_formula_sum.2 ⟨Term.equal (.var (.inr 0))
      (.var (.inl ⟨con N 0, rfl⟩)), ?_⟩)
    ext v
    simp [Formula.realize_equal]
  | p + 1 =>
    rcases h' p with h₀ | ⟨φ, rfl, hφ⟩
    · refine (Set.definable_iff_exists_formula_sum.2 ⟨Term.equal (.var (.inr 0))
        (.func zeroSymb ![]), ?_⟩)
      ext v
      rw [h₀]
      simp only [Set.mem_ofPred_eq, Formula.realize_equal]
      have h₁ : (Term.func zeroSymb ![] : lang.Term (({con N 0} : Set N) ⊕ Fin 1)).realize
          (Sum.elim (↑) v) = opZero N := congrArg (funMap zeroSymb) (Subsingleton.elim _ _)
      rw [h₁]
      rfl
    · obtain ⟨h₁, h₂⟩ := h φ
      have h₁ := h₁ hφ
      have hD := definable_of_formula (N := N) φ
      -- the set of all `y` such that `φ(c₀, y')` for some `y' < y`
      have hlt : ({con N 0} : Set N).Definable lang {w : Fin 2 → N | w 1 <ₘ w 0} := by
        refine (Set.definable_iff_exists_formula_sum.2
          ⟨.rel ltSymb ![.var (.inl (.inr 1)), .var (.inl (.inr 0))], ?_⟩)
        ext w
        refine iff_of_eq (congrArg (RelMap (M := N) ltSymb) (funext fun i => ?_))
        fin_cases i <;> rfl
      have hE := (hlt.inter (hD.preimage_comp ![(1 : Fin 2)])).image_comp ![(0 : Fin 2)]
      refine (congrArg (Set.Definable _ lang) (Set.ext fun v => ?_)).mp (hD.inter hE.compl)
      have hv : v ∈ (fun g : Fin 2 → N => g ∘ ![(0 : Fin 2)]) '' ({w | w 1 <ₘ w 0} ∩
          (fun g : Fin 2 → N => g ∘ ![(1 : Fin 2)]) ⁻¹'
            {v | φ.Realize default ![con N 0, v 0]}) ↔
          ∃ y, y <ₘ v 0 ∧ φ.Realize default ![con N 0, y] := by
        constructor
        · rintro ⟨w, ⟨hw, hw'⟩, rfl⟩
          exact ⟨w 1, hw, hw'⟩
        · rintro ⟨y, hy, hy'⟩
          refine ⟨![v 0, y], ⟨hy, hy'⟩, funext fun i => ?_⟩
          fin_cases i
          rfl
      rw [Set.mem_inter_iff, Set.mem_compl_iff, hv]
      constructor
      · rintro ⟨h₃, h₄⟩
        rcases hPA.lt_trichotomy (v 0) (con N (encodeBoundedFormula φ + 1)) with h₅ | h₅ | h₅
        · exact absurd h₃ (h₂ _ h₅)
        · exact h₅
        · exact absurd ⟨_, h₅, h₁⟩ h₄
      · intro h₃
        rw [Set.mem_ofPred_eq] at h₃
        refine ⟨?_, fun ⟨y, hy, hy'⟩ => h₂ y (h₃ ▸ hy) hy'⟩
        rw [Set.mem_ofPred_eq, h₃]
        exact h₁

/-- Let `φ(x, y)` be a formula, and let the parameters `x` be values of constants. If there is some
`y` with `φ(x, y)`, then the smallest `y` of this kind is the value of a constant. -/
theorem exists_con_realize {n : ℕ} (φ : lang.BoundedFormula Empty (n + 1)) (x : Fin n → N)
    (hx : ∀ i, ∃ k, con N k = x i) (h : ∃ a, φ.Realize default (Fin.snoc x a : Fin (n + 1) → N)) :
    ∃ k, φ.Realize default (Fin.snoc x (con N k) : Fin (n + 1) → N) ∧
      ∀ y, y <ₘ con N k → ¬ φ.Realize default (Fin.snoc x y : Fin (n + 1) → N) := by
  refine exists_con_least hN (Y := {y | φ.Realize default (Fin.snoc x y : Fin (n + 1) → N)}) ?_ h
  have h₁ : ({con N 0} : Set N).Definable lang {w : Fin (n + 1) → N | φ.Realize default w} := by
    refine Set.definable_iff_exists_formula_sum.2 ⟨φ.toFormula.relabel
      (Sum.elim Empty.elim .inr), ?_⟩
    ext w
    simp only [Set.mem_ofPred_eq, Formula.realize_relabel, BoundedFormula.realize_toFormula]
    exact iff_of_eq (congrArg₂ φ.Realize (Subsingleton.elim _ _) rfl)
  have h₂ : ({con N 0} : Set N).Definable lang
      (⋂ i ∈ (Finset.univ : Finset (Fin n)), {w : Fin (n + 1) → N | w i.castSucc = x i}) := by
    refine Set.definable_biInter_finset (fun i => ?_) _
    obtain ⟨k, hk⟩ := hx i
    rw [← hk]
    exact (definable_con hN k).preimage_comp ![i.castSucc]
  have h₃ := (h₁.inter h₂).image_comp ![Fin.last n]
  refine (congrArg (Set.Definable _ lang) (Set.ext fun v => ?_)).mp h₃
  constructor
  · rintro ⟨w, ⟨hw, hw'⟩, rfl⟩
    have h₄ : (Fin.snoc x (w (Fin.last n)) : Fin (n + 1) → N) = w := by
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.snoc_last]
      · rw [Fin.snoc_castSucc]
        exact (Set.mem_iInter₂.1 hw' i (Finset.mem_univ i)).symm
    change φ.Realize default (Fin.snoc x (w (Fin.last n)) : Fin (n + 1) → N)
    rw [h₄]
    exact hw
  · intro hv
    refine ⟨Fin.snoc x (v 0), ⟨hv, Set.mem_iInter₂.2 fun i _ => Fin.snoc_castSucc _ _ _⟩,
      funext fun i => ?_⟩
    fin_cases i
    exact Fin.snoc_last _ _

/-- The substructure that consists of the values of the constants. -/
def defSub : lang.Substructure N where
  carrier := Set.range (con N)
  fun_mem {n} f x hx := by
    -- the value of the function is the only element that satisfies an equation
    let φ : lang.BoundedFormula Empty (n + 1) := .equal (.var (.inr (Fin.last n)))
      (.func f fun i => .var (.inr i.castSucc))
    have hφ (a : N) : φ.Realize default (Fin.snoc x a : Fin (n + 1) → N) ↔ a = funMap f x := by
      change (Fin.snoc x a : Fin (n + 1) → N) (Fin.last n) =
        funMap f (fun i => (Fin.snoc x a : Fin (n + 1) → N) i.castSucc) ↔ _
      simp only [Fin.snoc_last, Fin.snoc_castSucc]
    obtain ⟨k, hk, -⟩ := exists_con_realize hN φ x hx ⟨_, (hφ _).2 rfl⟩
    exact ⟨k, (hφ _).1 hk⟩

/-- The values of the constants form an elementary substructure. -/
theorem isElementary_defSub : (defSub hN).IsElementary := by
  refine Substructure.isElementary_of_exists _ fun n φ x a h => ?_
  obtain ⟨k, hk, -⟩ := exists_con_realize hN φ (fun i => (x i : N)) (fun i => (x i).2) ⟨a, h⟩
  exact ⟨⟨con N k, k, rfl⟩, hk⟩

/-- The values of the constants, as an elementary substructure. -/
def defElem : lang.ElementarySubstructure N := ⟨defSub hN, isElementary_defSub hN⟩

theorem isModelPAMinus_defElem : IsModelPAMinus (defElem hN) :=
  isModelPAMinus_of_axioms fun i => (ElementarySubstructure.realize_sentence _ _).2
    (models_lift_iff.1 (hN.realize_of_mem _ (.inl (.inl ⟨i, rfl⟩))))

/-- The values of the constants form a model of `IE₁⁻`. In fact, induction is true for all formulas
without parameters. -/
theorem isModelIE₁Minus_defElem : IsModelIE₁Minus (defElem hN) := by
  refine ⟨isModelPAMinus_defElem hN, fun φ _ a h0 hs y => ?_⟩
  obtain rfl : a = Fin.elim0 := Subsingleton.elim _ _
  have key (ψ : lang.BoundedFormula Empty (0 + 1)) (y : defElem hN) :
      ψ.Realize default (Fin.snoc (Fin.elim0 : Fin 0 → N) (y : N) : Fin (0 + 1) → N) ↔
        ψ.Realize default (Fin.snoc (Fin.elim0 : Fin 0 → defElem hN) y : Fin (0 + 1) → _) := by
    refine Iff.trans (iff_of_eq (congrArg₂ ψ.Realize (Subsingleton.elim _ _) (funext fun i => ?_)))
      ((defElem hN).subtype.map_boundedFormula ψ default _)
    fin_cases i
    rfl
  by_contra hy
  obtain ⟨k, hk, hk'⟩ := exists_con_realize hN φ.not Fin.elim0 (fun i => i.elim0)
    ⟨y, (key φ.not y).2 hy⟩
  let b : defElem hN := ⟨con N k, k, rfl⟩
  have hb := (key φ.not b).1 hk
  obtain ⟨z, hz, hz'⟩ := exists_opSucc_eq (isModelPAMinus_defElem hN) (b := b) fun h =>
    hb (h ▸ h0)
  refine hb (hz ▸ hs z ((key φ z).1 (not_not.1 fun h => hk' z ?_ h)))
  refine (iff_of_eq (congrArg (RelMap (M := N) ltSymb) (funext fun i => ?_))).mp
    (((defElem hN).subtype.map_rel ltSymb ![z, b]).2 hz')
  fin_cases i <;> rfl

/-- The element `c₀` is nonstandard. -/
theorem isNonstandard_defElem : IsNonstandard (defElem hN) := by
  obtain ⟨hPA, h, -⟩ := defTheory_consequences hN
  refine ⟨⟨con N 0, 0, rfl⟩, fun ⟨k, hk⟩ => ?_⟩
  have hnum : ∀ k : ℕ, ((num (defElem hN) k : defElem hN) : N) = num N k := by
    intro k
    induction k with
    | zero => exact congrArg (funMap zeroSymb) (Subsingleton.elim _ _)
    | succ k ih =>
      refine congrArg (funMap succSymb) (funext fun i => ?_)
      fin_cases i
      exact ih
  have h₁ := h k
  rw [← hnum k, hk] at h₁
  exact hPA.lt_irrefl _ h₁

end

end P0025
