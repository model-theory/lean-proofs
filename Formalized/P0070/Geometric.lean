module

public import Formalized.P0070.Defs
public import Formalized.P0070.Exchange

/-!
# The exchange property in all models of a theory

The exchange property for the algebraic closure is a statement on all sets of parameters. In this
file it is derived from sentences (`P0070.hasExchange_of_forall_exists`): for every formula
`φ(a, x; y)` and every number `k` there are numbers `l` and `m` such that the following is true for
all tuples `a`. If each of the sets `φ(a, x; M)` has at most `k` elements, then at most `m` elements
`y` belong to more than `l` of these sets. So the exchange property holds in every structure that is
elementarily equivalent to a structure in which these sentences are true.
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language

universe u v w

namespace P0070

variable {L : Language.{u, v}} {n : ℕ}

/-- The relation between `x` and `y` that is defined by the formula `φ(a, x; y)`. -/
def Rel (φ : L.Formula ((Fin n ⊕ Fin 1) ⊕ Fin 1)) {M : Type*} [L.Structure M] (a : Fin n → M)
    (x y : M) : Prop :=
  φ.Realize (Sum.elim (Sum.elim a fun _ => x) fun _ => y)

/-- The formula `φ(a, x; y)` with the variables `x` and `y` exchanged. -/
def swapVars (φ : L.Formula ((Fin n ⊕ Fin 1) ⊕ Fin 1)) : L.Formula ((Fin n ⊕ Fin 1) ⊕ Fin 1) :=
  φ.relabel (Sum.elim (Sum.map Sum.inl id) fun _ => .inl (.inr 0))

/-- The sentence "for all `a`: if each of the sets `φ(a, x; M)` has at most `k` elements, then at
most `m` elements `y` belong to more than `l` of these sets". -/
noncomputable def exchangeSentence (φ : L.Formula ((Fin n ⊕ Fin 1) ⊕ Fin 1)) (k l m : ℕ) :
    L.Sentence :=
  Formula.iAlls (Fin n) (α := Empty) (((Formula.iAlls (Fin 1) (fiberCardLeFormula φ k)).imp
    (fiberCardLeFormula (∼(fiberCardLeFormula (swapVars φ) l)) m)).relabel Sum.inr)

theorem rel_swapVars (φ : L.Formula ((Fin n ⊕ Fin 1) ⊕ Fin 1)) {M : Type*} [L.Structure M]
    (a : Fin n → M) (x y : M) : Rel (swapVars φ) a y x ↔ Rel φ a x y := by
  rw [Rel, swapVars, Formula.realize_relabel, Rel]
  refine iff_of_eq (congrArg _ (funext fun i => ?_))
  rcases i with (i | i) | i <;> rfl

theorem realize_exchangeSentence (φ : L.Formula ((Fin n ⊕ Fin 1) ⊕ Fin 1)) (k l m : ℕ)
    (M : Type*) [L.Structure M] : M ⊨ exchangeSentence φ k l m ↔ ∀ a : Fin n → M,
      (∀ x, {y | Rel φ a x y}.encard ≤ k) → {y | ¬ {x | Rel φ a x y}.encard ≤ l}.encard ≤ m := by
  have h (x : Fin 1 → M) : x = fun _ => x 0 := funext fun i => congrArg x (Subsingleton.elim i 0)
  simp only [exchangeSentence, Sentence.Realize, Formula.realize_iAlls, Formula.realize_relabel,
    Formula.realize_imp, realize_fiberCardLeFormula_iff_encard_le, Formula.realize_not]
  refine forall_congr' fun a => imp_congr
    ⟨fun h₁ x => h₁ fun _ => x, fun h₁ x => by rw [h x]; exact h₁ (x 0)⟩ ?_
  simp only [← rel_swapVars φ]
  exact Iff.rfl

/-- **The exchange property from sentences.** -/
theorem hasExchange_of_forall_exists {M : Type w} [L.Structure M]
    (h : ∀ (n k : ℕ) (φ : L.Formula ((Fin n ⊕ Fin 1) ⊕ Fin 1)), ∃ l m,
      M ⊨ exchangeSentence φ k l m) : HasExchange L M := by
  intro A b c hc hc'
  by_contra hb
  obtain ⟨S, hS, hSfin, hcS⟩ := hc
  obtain ⟨E, hE, rfl⟩ := exists_family_insert (isDefinableSetOver_iff_definable₁.2 hS)
  -- the family `E` is defined by a formula with finitely many parameters from `A`
  have hT : A.Definable L {z : Fin 1 ⊕ Fin 1 → M | z (.inr 0) ∈ E (z (.inl 0))} :=
    definableOver_iff_definable.1 (by fun_prop)
  obtain ⟨A₀, hA₀, hT⟩ := definable_iff_finitely_definable.1 hT
  obtain ⟨ψ, hψ⟩ := definable_iff_exists_formula_sum.1 hT
  let e := A₀.equivFin
  let a : Fin A₀.card → M := fun i => e.symm i
  have ha (i) : a i ∈ A := hA₀ (e.symm i).2
  let φ₀ : L.Formula ((Fin A₀.card ⊕ Fin 1) ⊕ Fin 1) :=
    ψ.relabel (Sum.elim (fun a => .inl (.inl (e a))) (Sum.map Sum.inr id))
  have hφ₀ (x y : M) : Rel φ₀ a x y ↔ y ∈ E x := by
    have h₁ : y ∈ E x ↔ ψ.Realize (Sum.elim (↑) (Sum.elim (fun _ => x) fun _ => y)) :=
      Set.ext_iff.1 hψ (Sum.elim (fun _ => x) fun _ => y)
    rw [h₁, Rel, Formula.realize_relabel]
    refine iff_of_eq (congrArg _ (funext fun i => ?_))
    rcases i with i | i | i <;> simp [a]
  -- we remove the sets with too many elements
  let k := (E b).ncard
  let φ : L.Formula ((Fin A₀.card ⊕ Fin 1) ⊕ Fin 1) :=
    φ₀ ⊓ (fiberCardLeFormula φ₀ k).relabel Sum.inl
  have hφ (x y : M) : Rel φ a x y ↔ y ∈ E x ∧ (E x).encard ≤ k := by
    have h₁ : ((fiberCardLeFormula φ₀ k).relabel Sum.inl).Realize
        (Sum.elim (Sum.elim a fun _ => x) fun _ : Fin 1 => y) ↔ (E x).encard ≤ k := by
      rw [Formula.realize_relabel, Sum.elim_comp_inl, realize_fiberCardLeFormula_iff_encard_le]
      exact iff_of_eq (congrArg (Set.encard · ≤ k) (Set.ext (hφ₀ x)))
    rw [Rel, Formula.realize_inf, h₁]
    exact and_congr_left' (hφ₀ x y)
  obtain ⟨l, m, h₁⟩ := h _ k φ
  have h₂ := (realize_exchangeSentence φ k l m M).1 h₁ a fun x => by
    by_cases hx : (E x).encard ≤ k
    · exact (encard_le_encard fun y hy => ((hφ x y).1 hy).1).trans hx
    · have : {y | Rel φ a x y} = ∅ := eq_empty_of_forall_notMem fun y hy => hx ((hφ x y).1 hy).2
      simp [this]
  have hdef {β : Type} [Finite β] (θ : L.Formula β) (B : Set M) :
      L.DefinableOver B fun z : β → M => θ.Realize z :=
    (definableOver_iff_definable.2 (empty_definable_iff.2 ⟨θ, rfl⟩)).mono (empty_subset B)
  -- the element `c` belongs to many of the sets
  have hcD : ¬ {x | Rel φ a x c}.encard ≤ l := by
    intro hl
    refine hb ⟨_, isDefinableSetOver_iff_definable₁.1 ?_, finite_of_encard_le_coe hl,
      (hφ b c).2 ⟨hcS, hSfin.cast_ncard_eq.ge⟩⟩
    refine (hdef φ (insert c A)).comp (g := fun x => Sum.elim (Sum.elim a fun _ => x) fun _ => c)
      (.sumElim (.sumElim (.const_tuple fun i => ?_) (.pi fun _ => .id)) (.const_tuple fun _ => ?_))
    · exact (L.dcl M).le_closure _ (mem_insert_of_mem c (ha i))
    · exact (L.dcl M).le_closure _ (mem_insert c A)
  refine hc' ⟨_, isDefinableSetOver_iff_definable₁.1 ?_, finite_of_encard_le_coe h₂, hcD⟩
  have h₃ (y : M) : ¬ {x | Rel φ a x y}.encard ≤ l ↔
      Formula.Realize (∼(fiberCardLeFormula (swapVars φ) l)) (Sum.elim a fun _ => y) := by
    rw [Formula.realize_not, realize_fiberCardLeFormula_iff_encard_le]
    refine not_congr (iff_of_eq (congrArg (Set.encard · ≤ l) (Set.ext fun x => ?_)))
    exact (rel_swapVars φ a x y).symm
  refine (congrArg (L.DefinableOver A) (funext fun y => propext (h₃ y))).mpr
    ((hdef (∼(fiberCardLeFormula (swapVars φ) l)) A).comp (g := fun y => Sum.elim a fun _ => y)
      (.sumElim (.const_tuple fun i => (L.dcl M).le_closure _ (ha i)) (.pi fun _ => .id)))

variable {K : Type w} [Field K] [ValField K] [Ample K] [L.Structure K] [CMin L K]

/-- The sentences are true in saturated C-minimal fields. -/
theorem exists_realize_exchangeSentence (hsat : IsSat L K) (k : ℕ)
    (φ : L.Formula ((Fin n ⊕ Fin 1) ⊕ Fin 1)) : ∃ l m, K ⊨ exchangeSentence φ k l m := by
  have hφ : Def[L, K] fun z : (Fin n ⊕ Fin 1) ⊕ Fin 1 → K => φ.Realize z :=
    (definableOver_iff_definable.2 (empty_definable_iff.2 ⟨φ, rfl⟩)).mono (empty_subset _)
  have hR : Def[L, K] fun z : (Fin n → K) × K × K => Rel φ z.1 z.2.1 z.2.2 :=
    hφ.comp (g := fun z : (Fin n → K) × K × K =>
      Sum.elim (Sum.elim z.1 fun _ => z.2.1) fun _ => z.2.2) (by fun_prop)
  obtain ⟨l, hl⟩ := exists_encard_le hsat (α := Fin n ⊕ Fin 1)
    (E := fun z => {x | Rel φ (fun i => z (.inl i)) x (z (.inr 0))})
    (.ofPred (hR.comp (g := fun p : (Fin n ⊕ Fin 1 → K) × K =>
      (fun i => p.1 (.inl i), p.2, p.1 (.inr 0))) (by fun_prop)))
  obtain ⟨m, hm⟩ := exists_encard_le hsat (E := fun a => {y | {x | Rel φ a x y}.Infinite})
    (.ofPred (def_infinite (P := fun (p : (Fin n → K) × K) x => Rel φ p.1 x p.2)
      (hR.comp (g := fun p : ((Fin n → K) × K) × K => (p.1.1, p.2, p.1.2)) (by fun_prop))))
  refine ⟨l, m, (realize_exchangeSentence φ k l m K).2 fun a ha => ?_⟩
  have h₁ : {y | {x | Rel φ a x y}.Infinite}.Finite :=
    finite_infinite hsat (D := fun x => {y | Rel φ a x y}) (.ofPred (hR.comp
      (g := fun p : K × K => (a, p.1, p.2)) (.prodMk (.const_tuple fun i =>
        (L.dcl K).le_closure _ (mem_univ _)) .id))) ha
  refine (encard_le_encard fun y hy => ?_).trans ((hm a).resolve_left (not_infinite.2 h₁))
  exact (hl (Sum.elim a fun _ => y)).resolve_right hy

end P0070
