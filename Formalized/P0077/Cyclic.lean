module

public import Formalized.Common.Atoms
public import Formalized.P0076
public import Formalized.P0077.Defs

/-!
# P0077: dense cyclic orders with a named point

The theory of dense cyclic orders is convexly orderable, but it is not weakly VC-minimal
(`Formalized.P0076`). Here we show that it is the reduct of a complete VC-minimal theory: it becomes
VC-minimal if one names a point. This example is due to H. Adler (*Theories controlled by formulas
of Vapnik–Chervonenkis codimension 1*, preprint, 2008, Section 1). See also V. Guingona and
M. C. Laskowski, *On VC-minimal theories and variants*, Arch. Math. Logic 52 (2013), Example 1.3,
and J. Flenner and V. Guingona, *Convexly orderable groups and valued fields*, J. Symb. Log. 79
(2014), Section 2.

* `P0077.pointedCyclicOrder`: the theory of dense cyclic orders with a named point `p`. The language
  has one more constant symbol, and the axioms are the same.
* `P0077.isComplete_pointedCyclicOrder`: this theory is complete.
* `P0077.isVCMinimal_pointedCyclicOrder`: it is VC-minimal.
* `P0077.isReduct_pointedCyclicOrder`: its reduct is the theory of dense cyclic orders.

For the proof of VC-minimality, we cut the cyclic order at `p`. This gives a linear order with the
least element `p`, in which the formula `C(p, x, y)` defines the interval of all `x` with
`p < x < y`. Two of these intervals are always nested. A set that is defined with parameters is a
Boolean combination of such intervals and of sets with one element, because two points satisfy the
same formulas if they compare in the same way with `p` and with the parameters
(`P0076.mem_unarySet_iff_of_lt`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language P0076

namespace P0077

/-- The language of cyclic orders with one more symbol: a constant `p`. -/
abbrev pointedCyclicLang : Language.{0, 0} := cyclicLang[[Unit]]

/-- The inclusion of the language of cyclic orders in the language with the constant `p`. -/
abbrev cyclicInclusion : cyclicLang →ᴸ pointedCyclicLang := cyclicLang.lhomWithConstants Unit

/-- The theory of dense cyclic orders with a named point. It has the same axioms as the theory of
dense cyclic orders. -/
def pointedCyclicOrder : pointedCyclicLang.Theory := cyclicInclusion.onTheory denseCyclicOrder

/-- The named point of a structure in the language `P0077.pointedCyclicLang`. -/
def namedPoint (M : Type*) [pointedCyclicLang.Structure M] : M :=
  ((cyclicLang.con () : pointedCyclicLang.Constants) : M)

/-- For every formula in the language with the constant `p` there is a formula in the language of
cyclic orders that says the same, with one more variable for the named point. -/
theorem exists_realize_iff {α : Type*} (φ : pointedCyclicLang.Formula α) :
    ∃ χ : cyclicLang.Formula (Unit ⊕ α), ∀ (M : Type*) [cyclicLang.Structure M]
      [pointedCyclicLang.Structure M] [cyclicInclusion.IsExpansionOn M] (v : α → M),
        χ.Realize (Sum.elim (fun _ => namedPoint M) v) ↔ φ.Realize v :=
  ⟨BoundedFormula.constantsVarsEquiv φ, fun _ _ _ _ _ => BoundedFormula.realize_constantsVarsEquiv⟩

section Model

variable {M : Type*} [cyclicLang.Structure M] [pointedCyclicLang.Structure M]
  [cyclicInclusion.IsExpansionOn M]

/-- A structure is a model of the theory `P0077.pointedCyclicOrder` if and only if it is a dense
cyclic order. The named point can be any point. -/
theorem model_pointedCyclicOrder_iff : M ⊨ pointedCyclicOrder ↔ M ⊨ denseCyclicOrder :=
  LHom.onTheory_model _ _

/-- The formula `x = y`. -/
def eqFormula : pointedCyclicLang.Formula (Fin 1 ⊕ Fin 1) :=
  (Term.var (.inl 0)).equal (.var (.inr 0))

/-- The formula `C(p, x, y)`. -/
def arcFormula : pointedCyclicLang.Formula (Fin 1 ⊕ Fin 1) :=
  (cyclicInclusion.onRelation symbC).formula
    ![Constants.term (cyclicLang.con ()), .var (.inl 0), .var (.inr 0)]

omit [cyclicLang.Structure M] [cyclicInclusion.IsExpansionOn M] in
/-- The instances of the formula `x = y` are the sets with one element. -/
theorem unarySet_eqFormula (b : Fin 1 → M) : eqFormula.unarySet b = {b 0} := by
  ext x
  simp [eqFormula, Formula.realize_equal]

/-- The instances of the formula `C(p, x, y)` are the arcs that begin at the named point `p`. -/
theorem unarySet_arcFormula (b : Fin 1 → M) :
    arcFormula.unarySet b = {x | C (namedPoint M) x (b 0)} := by
  ext x
  rw [Formula.mem_unarySet, arcFormula, Formula.realize_rel, LHom.map_onRelation, relMap_symbC]
  simp [namedPoint]

end Model

/-- A set with one element and an arbitrary set are not independent. -/
theorem not_crosses_singleton {X : Type*} (x : X) (A : Set X) : ¬ ({x} : Set X).Crosses A := by
  rintro ⟨⟨y, rfl, hy⟩, ⟨z, rfl, hz⟩, -⟩
  exact hz hy

/-! ### The theory is complete and VC-minimal -/

/-- **The theory of dense cyclic orders with a named point is complete.** Indeed, all points of all
dense cyclic orders satisfy the same formulas (`P0076.SameOrder.realize_iff`). -/
theorem isComplete_pointedCyclicOrder : pointedCyclicOrder.IsComplete := by
  refine Theory.IsComplete.isComplete_iff_models_elementarily_equivalent.2 ⟨?_, fun M N => ?_⟩
  · obtain ⟨M⟩ := isSatisfiable_denseCyclicOrder
    let _ : (constantsOn Unit).Structure M := constantsOn.structure fun _ => Classical.arbitrary M
    have : M ⊨ pointedCyclicOrder := model_pointedCyclicOrder_iff.2 inferInstance
    exact Theory.Model.isSatisfiable M
  · let _ := cyclicInclusion.reduct M
    let _ := cyclicInclusion.reduct N
    have hM : M ⊨ denseCyclicOrder := model_pointedCyclicOrder_iff.1 inferInstance
    have hN : N ⊨ denseCyclicOrder := model_pointedCyclicOrder_iff.1 inferInstance
    refine elementarilyEquivalent_iff.2 fun φ => ?_
    obtain ⟨χ, hχ⟩ := exists_realize_iff φ
    refine (hχ M default).symm.trans (Iff.trans (SameOrder.realize_iff χ ⟨fun i j => ?_,
      fun i j k => ?_⟩) (hχ N default))
    · simp [Subsingleton.elim i j]
    · rw [Subsingleton.elim i j, Subsingleton.elim j k]
      exact iff_of_false (fun h => (model_denseCyclicOrder_iff.1 hM).asymm h h)
        fun h => (model_denseCyclicOrder_iff.1 hN).asymm h h

/-- **The theory of dense cyclic orders with a named point `p` is VC-minimal.** The family of
formulas consists of the formulas `x = y` and `C(p, x, y)`. -/
theorem isVCMinimal_pointedCyclicOrder : pointedCyclicOrder.IsVCMinimal := by
  classical
  refine ⟨{⟨1, eqFormula⟩, ⟨1, arcFormula⟩}, fun M _ _ hM => ?_⟩
  let _ := cyclicInclusion.reduct M
  have hM' : M ⊨ denseCyclicOrder := model_pointedCyclicOrder_iff.1 hM
  -- We cut the cyclic order at the named point.
  obtain ⟨_, _, _, hbot, hC⟩ :=
    (model_denseCyclicOrder_iff.1 hM').exists_linearOrder (namedPoint M)
  have harc (b : Fin 1 → M) : arcFormula.unarySet b = Set.Ioo (namedPoint M) (b 0) := by
    ext x
    have h₁ := hbot x
    have h₂ := hbot (b 0)
    rw [unarySet_arcFormula, Set.mem_ofPred_eq, hC, cyc, Set.mem_Ioo]
    grind
  constructor
  · rintro φ hφ ψ hψ b c
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hφ hψ
    rcases hφ with rfl | rfl <;> rcases hψ with rfl | rfl
    · exact unarySet_eqFormula b ▸ not_crosses_singleton _ _
    · exact unarySet_eqFormula b ▸ not_crosses_singleton _ _
    · exact fun h => not_crosses_singleton _ _ (unarySet_eqFormula c ▸ h.symm)
    · change ¬ (arcFormula.unarySet b).Crosses (arcFormula.unarySet c)
      rw [harc, harc, Set.not_crosses_iff]
      rcases le_total (b 0) (c 0) with h | h
      · exact .inr (.inl (Set.Ioo_subset_Ioo_right h))
      · exact .inr (.inr (.inl (Set.Ioo_subset_Ioo_right h)))
  · intro D hD
    obtain ⟨n, φ, b, rfl⟩ := hD.exists_eq_unarySet
    -- The named point becomes a further parameter.
    obtain ⟨χ, hχ⟩ := exists_realize_iff φ
    let c : Fin (n + 1) → M := Fin.cons (namedPoint M) b
    let χ' : cyclicLang.Formula (Fin 1 ⊕ Fin (n + 1)) :=
      χ.relabel (Sum.elim (fun _ => .inr 0) (Sum.map id Fin.succ))
    have h (x : M) : x ∈ φ.unarySet b ↔ x ∈ χ'.unarySet c := by
      rw [Formula.mem_unarySet, Formula.mem_unarySet, Formula.realize_relabel, ← hχ M]
      refine iff_of_eq (congrArg χ.Realize (funext fun i => ?_))
      rcases i with i | i | i
      · rfl
      · rfl
      · simp [c]
    refine BooleanSubalgebra.closure_mono ?_ (BooleanSubalgebra.mem_closure_range_of_forall
      (E := fun i : Fin (n + 1) × Bool => if i.2 then {c i.1} else Set.Ioo (namedPoint M) (c i.1))
      fun x y hxy => ?_)
    · rintro _ ⟨⟨i, _ | _⟩, rfl⟩
      · exact ⟨⟨1, arcFormula⟩, by simp, fun _ => c i, by simp [harc]⟩
      · exact ⟨⟨1, eqFormula⟩, by simp, fun _ => c i, by simp [unarySet_eqFormula]⟩
    · rw [h, h]
      refine mem_unarySet_iff_of_lt hC χ' fun i => ?_
      have h₁ := hxy (i, true)
      have h₂ := hxy (i, false)
      have h₃ := hxy (0, true)
      have h₄ : c 0 = namedPoint M := rfl
      have h₅ := hbot x
      have h₆ := hbot y
      simp only [↓reduceIte, Set.mem_singleton_iff, Bool.false_eq_true, Set.mem_Ioo, h₄] at h₁ h₂ h₃
      grind

/-- **The theory of dense cyclic orders is the reduct of the theory of dense cyclic orders with a
named point.** -/
theorem isReduct_pointedCyclicOrder :
    IsReduct denseCyclicOrder cyclicInclusion pointedCyclicOrder := by
  obtain ⟨M⟩ := isComplete_pointedCyclicOrder.1
  let _ := cyclicInclusion.reduct M
  have : M ⊨ denseCyclicOrder := model_pointedCyclicOrder_iff.1 inferInstance
  exact isReduct_of_model isComplete_denseCyclicOrder isComplete_pointedCyclicOrder M

end P0077
