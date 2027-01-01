module

public import Formalized.Common.PeanoDefinable
public import Formalized.P0026.MarkLang

/-!
# Properties of models of arithmetic with three subsets

The language `Lm` consists of the symbols of arithmetic and three unary predicates. A model of Peano
arithmetic with three subsets is a structure for this language (`MarkedModel`). With a pairing
function one subset can also describe a binary relation, or finitely many functions.

* `Expressible R`: one formula of `Lm` expresses the property `R` in all such models. Here `R` is a
  property of a model `K` and of a tuple `v` of elements of `K`.
* `ExpressibleFun f`: one formula of `Lm` defines the function `f` in all such models.

The lemmas say that these notions are closed under connectives, quantifiers and composition, and
that the usual functions of arithmetic are expressible. The tactic `show_definable` puts them
together. So we never have to write down a long formula of `Lm`: we state the property in the usual
way, and the tactic shows that it is expressible.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open P0026 (Lm Marked markedStructure toLm markAt)
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic

/-- A model of Peano arithmetic together with three subsets. -/
structure MarkedModel where
  /-- The universe of the model. -/
  carrier : Type
  [str : ORingStructure carrier]
  [peano : carrier↓[ℒₒᵣ] ⊧* 𝗣𝗔]
  /-- The three subsets. -/
  mark : Fin 3 → carrier → Prop

namespace MarkedModel

attribute [instance] str peano

instance : CoeSort MarkedModel Type := ⟨carrier⟩

/-- The three subsets interpret the three new predicates. -/
instance (K : MarkedModel) : Tarski.Structure Lm K.carrier := markedStructure K.mark

instance (K : MarkedModel) : Tarski.Structure.Eq Lm K.carrier :=
  inferInstanceAs (Tarski.Structure.Eq Lm (Marked K.carrier K.mark))

end MarkedModel

variable {n l : ℕ}

/-- One formula of `Lm` expresses the property `R` in all models with three subsets. -/
def Expressible (R : ∀ K : MarkedModel, (Fin n → K) → Prop) : Prop :=
  ∃ θ : Semisentence Lm n, ∀ (K : MarkedModel) (v : Fin n → K), K ⊧/v θ ↔ R K v

/-- One formula of `Lm` defines the function `f` in all models with three subsets. -/
def ExpressibleFun (f : ∀ K : MarkedModel, (Fin n → K) → K) : Prop :=
  Expressible fun K (w : Fin (n + 1) → K) ↦ w 0 = f K (w ∘ Fin.succ)

/-! ### Connectives, quantifiers and composition -/

section

variable {R S : ∀ K : MarkedModel, (Fin n → K) → Prop}

theorem Expressible.congr (h : Expressible R) (h' : ∀ K v, R K v ↔ S K v) : Expressible S := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ, fun K v ↦ (hφ K v).trans (h' K v)⟩

@[definable_rule]
protected theorem Expressible.not (h : Expressible R) : Expressible fun K v ↦ ¬R K v := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨∼φ, fun K v ↦ by simp [hφ]⟩

@[definable_rule]
protected theorem Expressible.and (h : Expressible R) (h' : Expressible S) :
    Expressible fun K v ↦ R K v ∧ S K v := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨ψ, hψ⟩ := h'
  exact ⟨φ ⋏ ψ, fun K v ↦ by simp [hφ, hψ]⟩

@[definable_rule]
protected theorem Expressible.or (h : Expressible R) (h' : Expressible S) :
    Expressible fun K v ↦ R K v ∨ S K v :=
  (h.not.and h'.not).not.congr fun K v ↦ by tauto

@[definable_rule]
protected theorem Expressible.imp (h : Expressible R) (h' : Expressible S) :
    Expressible fun K v ↦ R K v → S K v :=
  (h.not.or h').congr fun K v ↦ by tauto

@[definable_rule]
protected theorem Expressible.iff (h : Expressible R) (h' : Expressible S) :
    Expressible fun K v ↦ (R K v ↔ S K v) :=
  ((h.imp h').and (h'.imp h)).congr fun K v ↦ by tauto

@[definable_rule]
protected theorem Expressible.ex {R : ∀ K : MarkedModel, K → (Fin n → K) → Prop}
    (h : Expressible fun K (v : Fin (n + 1) → K) ↦ R K (v 0) (v ∘ Fin.succ)) :
    Expressible fun K v ↦ ∃ x, R K x v := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨∃¹ φ, fun K v ↦ ?_⟩
  rw [Semiformula.eval_ex]
  exact exists_congr fun x ↦ hφ K (x :> v)

@[definable_rule]
protected theorem Expressible.all {R : ∀ K : MarkedModel, K → (Fin n → K) → Prop}
    (h : Expressible fun K (v : Fin (n + 1) → K) ↦ R K (v 0) (v ∘ Fin.succ)) :
    Expressible fun K v ↦ ∀ x, R K x v :=
  (Expressible.ex (R := fun K x v ↦ ¬R K x v) h.not).not.congr fun K v ↦ by push Not; rfl

@[definable_rule]
protected theorem Expressible.fall {R : Fin l → ∀ K : MarkedModel, (Fin n → K) → Prop}
    (h : ∀ i, Expressible (R i)) : Expressible fun K v ↦ ∀ i, R i K v := by
  choose φ hφ using h
  exact ⟨Matrix.conj φ, fun K v ↦ by simp [Matrix.conj_hom_prop, hφ]⟩

@[definable_rule]
protected theorem Expressible.fex {R : Fin l → ∀ K : MarkedModel, (Fin n → K) → Prop}
    (h : ∀ i, Expressible (R i)) : Expressible fun K v ↦ ∃ i, R i K v :=
  (Expressible.fall fun i ↦ (h i).not).not.congr fun K v ↦ by push Not; rfl

/-- The conjunction over a finite type. -/
theorem Expressible.forall_finite {ι : Type*} [Finite ι]
    {R : ι → ∀ K : MarkedModel, (Fin n → K) → Prop} (h : ∀ i, Expressible (R i)) :
    Expressible fun K v ↦ ∀ i, R i K v := by
  obtain ⟨l, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  exact (Expressible.fall fun i ↦ h (e.symm i)).congr fun K v ↦
    (e.symm.surjective.forall (p := fun i ↦ R i K v)).symm

/-- Every formula of arithmetic. -/
theorem Expressible.of_formula (φ : ArithmeticSemisentence n) :
    Expressible fun K v ↦ K ⊧/v φ :=
  ⟨φ.lMap toLm, fun K v ↦ P0026.eval_lMap_toLm K.mark φ v Empty.elim⟩

end

/-- The substitution of functions in a property. -/
theorem Expressible.comp {R : ∀ K : MarkedModel, (Fin l → K) → Prop} (h : Expressible R)
    {F : ∀ K : MarkedModel, (Fin n → K) → Fin l → K}
    (hF : ∀ j, ExpressibleFun fun K v ↦ F K v j) : Expressible fun K v ↦ R K (F K v) := by
  obtain ⟨χ, hχ⟩ := h
  choose ψ hψ using hF
  let C : Semisentence Lm (n + l) := Matrix.conj fun j ↦
    ψ j ⇜ ((#(j.addCast n) : ClosedSemiterm Lm (n + l)) :> fun i ↦ #(i.addNat l))
  refine ⟨∃¹^[l] (C ⋏ (χ ⇜ fun i ↦ (#(i.addCast n) : ClosedSemiterm Lm (n + l)))),
    fun K v ↦ ?_⟩
  rw [Semiformula.eval_exsItr]
  have h₁ (e : Fin l → K) : K ⊧/(Matrix.appendr e v) C ↔ e = F K v := by
    have h₂ (j : Fin l) : K ⊧/(Matrix.appendr e v) (ψ j ⇜
        ((#(j.addCast n) : ClosedSemiterm Lm (n + l)) :> fun i ↦ #(i.addNat l))) ↔
          e j = F K v j := by
      rw [Semiformula.eval_substs]
      refine Iff.trans (iff_of_eq (congrArg (fun e ↦ K ⊧/e (ψ j)) (funext fun i ↦ ?_)))
        (hψ j K (e j :> v))
      cases i using Fin.cases <;> simp
    simp only [C, Matrix.conj_hom_prop, h₂]
    exact ⟨fun h ↦ funext h, fun h i ↦ congrFun h i⟩
  have h₂ (e : Fin l → K) : K ⊧/(Matrix.appendr e v)
      (χ ⇜ fun i ↦ (#(i.addCast n) : ClosedSemiterm Lm (n + l))) ↔ R K e := by
    rw [Semiformula.eval_substs, ← hχ]
    refine iff_of_eq (congrArg (fun e ↦ K ⊧/e χ) (funext fun i ↦ ?_))
    simp
  simp only [LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq, h₁, h₂]
  exact ⟨by rintro ⟨_, rfl, h⟩; exact h, fun h ↦ ⟨_, rfl, h⟩⟩

/-- The variable with the number `i`. -/
@[definable_rule]
protected theorem ExpressibleFun.proj (i : Fin n) : ExpressibleFun fun K (v : Fin n → K) ↦ v i :=
  (Expressible.of_formula “!!(#0) = !!(#i.succ)”).congr fun K v ↦ by simp

theorem ExpressibleFun.lift {f : ∀ K : MarkedModel, (Fin n → K) → K} (hf : ExpressibleFun f) :
    ExpressibleFun fun K (v : Fin (n + 1) → K) ↦ f K (v ∘ Fin.succ) := by
  obtain ⟨φ, h⟩ := hf
  refine ⟨φ ⇜ (#0 :> fun i ↦ #i.succ.succ), fun K w ↦ ?_⟩
  rw [Semiformula.eval_substs]
  refine Iff.trans (iff_of_eq (congrArg (fun e ↦ K ⊧/e φ) (funext fun i ↦ ?_)))
    ((h K (w 0 :> fun i ↦ w i.succ.succ)).trans (by simp [Function.comp_def]))
  cases i using Fin.cases <;> simp

@[definable_rule]
protected theorem ExpressibleFun.vecCons {f : ∀ K : MarkedModel, (Fin n → K) → K}
    {F : ∀ K : MarkedModel, (Fin n → K) → Fin l → K} (hf : ExpressibleFun f)
    (hF : ∀ j, ExpressibleFun fun K v ↦ F K v j) (j : Fin (l + 1)) :
    ExpressibleFun fun K v ↦ (f K v :> F K v) j := by
  cases j using Fin.cases with
  | zero => simpa using hf
  | succ j => simpa using hF j

@[definable_rule]
protected theorem ExpressibleFun.vecEmpty (j : Fin 0) :
    ExpressibleFun fun K (_ : Fin n → K) ↦ (![] : Fin 0 → K) j :=
  j.elim0

/-- The substitution of functions in a function. -/
theorem ExpressibleFun.comp {f : ∀ K : MarkedModel, (Fin l → K) → K} (h : ExpressibleFun f)
    {F : ∀ K : MarkedModel, (Fin n → K) → Fin l → K}
    (hF : ∀ j, ExpressibleFun fun K v ↦ F K v j) : ExpressibleFun fun K v ↦ f K (F K v) :=
  (Expressible.comp h (F := fun K (w : Fin (n + 1) → K) ↦ w 0 :> F K (w ∘ Fin.succ))
    (.vecCons (.proj 0) fun j ↦ (hF j).lift)).congr fun K w ↦ by simp [Function.comp_def]

/-- A formula of arithmetic, after the substitution of functions. -/
@[definable_rule]
protected theorem Expressible.eval (φ : ArithmeticSemisentence l)
    {F : ∀ K : MarkedModel, (Fin n → K) → Fin l → K}
    (hF : ∀ j, ExpressibleFun fun K v ↦ F K v j) : Expressible fun K v ↦ K ⊧/(F K v) φ :=
  (Expressible.of_formula φ).comp hF

section

variable {f g h : ∀ K : MarkedModel, (Fin n → K) → K} (hf : ExpressibleFun f)
  (hg : ExpressibleFun g) (hh : ExpressibleFun h)

include hf in
theorem ExpressibleFun.app₁ {s : ∀ K : MarkedModel, K → K}
    (hs : ExpressibleFun fun K (v : Fin 1 → K) ↦ s K (v 0)) :
    ExpressibleFun fun K v ↦ s K (f K v) :=
  hs.comp (F := fun K v ↦ ![f K v]) (.vecCons hf .vecEmpty)

include hf hg in
theorem ExpressibleFun.app₂ {s : ∀ K : MarkedModel, K → K → K}
    (hs : ExpressibleFun fun K (v : Fin 2 → K) ↦ s K (v 0) (v 1)) :
    ExpressibleFun fun K v ↦ s K (f K v) (g K v) :=
  hs.comp (F := fun K v ↦ ![f K v, g K v]) (.vecCons hf (.vecCons hg .vecEmpty))

include hf hg hh in
theorem ExpressibleFun.app₃ {s : ∀ K : MarkedModel, K → K → K → K}
    (hs : ExpressibleFun fun K (v : Fin 3 → K) ↦ s K (v 0) (v 1) (v 2)) :
    ExpressibleFun fun K v ↦ s K (f K v) (g K v) (h K v) :=
  hs.comp (F := fun K v ↦ ![f K v, g K v, h K v])
    (.vecCons hf (.vecCons hg (.vecCons hh .vecEmpty)))

include hf in
theorem Expressible.app₁ {R : ∀ K : MarkedModel, K → Prop}
    (hR : Expressible fun K (v : Fin 1 → K) ↦ R K (v 0)) :
    Expressible fun K v ↦ R K (f K v) :=
  hR.comp (F := fun K v ↦ ![f K v]) (.vecCons hf .vecEmpty)

include hf hg in
theorem Expressible.app₂ {R : ∀ K : MarkedModel, K → K → Prop}
    (hR : Expressible fun K (v : Fin 2 → K) ↦ R K (v 0) (v 1)) :
    Expressible fun K v ↦ R K (f K v) (g K v) :=
  hR.comp (F := fun K v ↦ ![f K v, g K v]) (.vecCons hf (.vecCons hg .vecEmpty))

include hf hg hh in
theorem Expressible.app₃ {R : ∀ K : MarkedModel, K → K → K → Prop}
    (hR : Expressible fun K (v : Fin 3 → K) ↦ R K (v 0) (v 1) (v 2)) :
    Expressible fun K v ↦ R K (f K v) (g K v) (h K v) :=
  hR.comp (F := fun K v ↦ ![f K v, g K v, h K v])
    (.vecCons hf (.vecCons hg (.vecCons hh .vecEmpty)))

/-! ### Subsets, relations and functions -/

include hf

/-- The three subsets. -/
@[definable_rule]
protected theorem Expressible.mark (i : Fin 3) : Expressible fun K v ↦ K.mark i (f K v) :=
  .app₁ (R := fun K x ↦ K.mark i x) hf ⟨markAt i #0, fun K v ↦
    P0026.eval_markAt K.mark i #0 v Empty.elim⟩

@[definable_rule]
protected theorem ExpressibleFun.pi₁ : ExpressibleFun fun K v ↦ π₁ (f K v) :=
  .app₁ (s := fun K x ↦ π₁ x) hf ((Expressible.of_formula “y a. !pi₁Def y a”).congr (by simp))

@[definable_rule]
protected theorem ExpressibleFun.pi₂ : ExpressibleFun fun K v ↦ π₂ (f K v) :=
  .app₁ (s := fun K x ↦ π₂ x) hf ((Expressible.of_formula “y a. !pi₂Def y a”).congr (by simp))

@[definable_rule]
protected theorem ExpressibleFun.exp : ExpressibleFun fun K v ↦ Exp.exp (f K v) :=
  .app₁ (s := fun K x ↦ Exp.exp x) hf ((Expressible.of_formula “y a. !expDef y a”).congr (by simp))

@[definable_rule]
protected theorem ExpressibleFun.lh : ExpressibleFun fun K v ↦ lh (f K v) :=
  .app₁ (s := fun K x ↦ lh x) hf ((Expressible.of_formula “y a. !lhDef y a”).congr (by simp))

@[definable_rule]
protected theorem ExpressibleFun.len : ExpressibleFun fun K v ↦ len (f K v) :=
  .app₁ (s := fun K x ↦ len x) hf ((Expressible.of_formula “y a. !lenDef y a”).congr (by simp))

@[definable_rule]
protected theorem Expressible.seq : Expressible fun K v ↦ Seq (f K v) :=
  .app₁ (R := fun K x ↦ Seq x) hf ((Expressible.of_formula “a. !seqDef a”).congr (by simp))

include hg

@[definable_rule]
protected theorem Expressible.eq : Expressible fun K v ↦ f K v = g K v :=
  .app₂ (R := fun K x y ↦ x = y) hf hg ((Expressible.of_formula “x y. x = y”).congr (by simp))

@[definable_rule]
protected theorem Expressible.lt : Expressible fun K v ↦ f K v < g K v :=
  .app₂ (R := fun K x y ↦ x < y) hf hg ((Expressible.of_formula “x y. x < y”).congr (by simp))

@[definable_rule]
protected theorem Expressible.le : Expressible fun K v ↦ f K v ≤ g K v :=
  .app₂ (R := fun K x y ↦ x ≤ y) hf hg ((Expressible.of_formula “x y. x ≤ y”).congr (by simp))

@[definable_rule]
protected theorem Expressible.mem : Expressible fun K v ↦ f K v ∈ g K v :=
  .app₂ (R := fun K x y ↦ x ∈ y) hf hg ((Expressible.of_formula “x y. x ∈ y”).congr (by simp))

@[definable_rule]
protected theorem ExpressibleFun.add : ExpressibleFun fun K v ↦ f K v + g K v :=
  .app₂ (s := fun K x y ↦ x + y) hf hg
    ((Expressible.of_formula “z x y. z = x + y”).congr (by simp))

@[definable_rule]
protected theorem ExpressibleFun.mul : ExpressibleFun fun K v ↦ f K v * g K v :=
  .app₂ (s := fun K x y ↦ x * y) hf hg
    ((Expressible.of_formula “z x y. z = x * y”).congr (by simp))

@[definable_rule]
protected theorem ExpressibleFun.pair : ExpressibleFun fun K v ↦ ⟪f K v, g K v⟫ :=
  .app₂ (s := fun K x y ↦ ⟪x, y⟫) hf hg
    ((Expressible.of_formula “z x y. !pairDef z x y”).congr (by simp))

@[definable_rule]
protected theorem ExpressibleFun.znth : ExpressibleFun fun K v ↦ znth (f K v) (g K v) :=
  .app₂ (s := fun K x y ↦ znth x y) hf hg
    ((Expressible.of_formula “z x y. !znthDef z x y”).congr (by simp))

@[definable_rule]
protected theorem ExpressibleFun.nth : ExpressibleFun fun K v ↦ nth (f K v) (g K v) :=
  .app₂ (s := fun K x y ↦ nth x y) hf hg
    ((Expressible.of_formula “z x y. !nthDef z x y”).congr (by simp))

@[definable_rule]
protected theorem ExpressibleFun.adjoin : ExpressibleFun fun K v ↦ f K v ∷ g K v :=
  .app₂ (s := fun K x y ↦ x ∷ y) hf hg
    ((Expressible.of_formula “z x y. !adjoinDef z x y”).congr (by simp))

end

@[definable_rule]
protected theorem ExpressibleFun.natCast (k : ℕ) : ExpressibleFun fun K (_ : Fin n → K) ↦ (k : K) :=
  (Expressible.of_formula (“y. y = ↑k” ⇜ ![#0])).congr fun K v ↦ by simp [numeral_eq_natCast]

@[definable_rule]
protected theorem ExpressibleFun.zero : ExpressibleFun fun K (_ : Fin n → K) ↦ (0 : K) := by
  simpa using ExpressibleFun.natCast 0

@[definable_rule]
protected theorem ExpressibleFun.one : ExpressibleFun fun K (_ : Fin n → K) ↦ (1 : K) := by
  simpa using ExpressibleFun.natCast 1

@[definable_rule]
protected theorem ExpressibleFun.ofNat (k : ℕ) [k.AtLeastTwo] :
    ExpressibleFun fun K (_ : Fin n → K) ↦ (ofNat(k) : K) := by
  simpa using ExpressibleFun.natCast (n := n) (ofNat(k))

/-- A function is expressible if its graph is. -/
theorem ExpressibleFun.of_graph {f : ∀ K : MarkedModel, (Fin n → K) → K}
    {R : ∀ K : MarkedModel, K → (Fin n → K) → Prop}
    (hR : Expressible fun K (w : Fin (n + 1) → K) ↦ R K (w 0) fun i ↦ w i.succ)
    (h : ∀ K y v, R K y v ↔ y = f K v) : ExpressibleFun f :=
  hR.congr fun K _ ↦ h K _ _

end FFL.FirstOrder.Arithmetic
