module

public import Formalized.Common.PeanoCoding
public import Formalized.P0027.Extensions
public import Mathlib.Data.Set.Countable
public import Mathlib.Basic.SetLike.Basic

/-!
# P0027: submodels, and definability over a submodel

We work in one model `V` of Peano arithmetic. An elementary submodel of `V` is the same as a subset
that is closed under all functions that are definable in `V` without parameters, because every
nonempty definable set has a least element. So we define submodels in this way (`P0027.Submodel`).

Let `K` be a submodel. The following notions of definability allow parameters from `K`. Since
finitely many elements of `K` are coded by one element of `K`, one parameter is enough.

* `P0027.PredOver K P`: the relation `P` is definable with parameters from `K`.
* `P0027.FunOver K f`: the function `f` is definable with parameters from `K`.

For the submodel `⊤` this is definability with arbitrary parameters. The tactic `show_over` in
`Formalized.P0027.OverTactic` proves such statements.

* `P0027.PredOver.exists_mem`: if a set that is definable over `K` is not empty, then it has an
  element in `K`.
* `P0027.PredOver.ind`, `P0027.PredOver.exists_min`, `P0027.PredOver.exists_least`: induction and
  least elements for definable predicates.
* `P0027.PredOver.comp`, `P0027.FunOver.comp`: substitution.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0027

variable {V : Type*} [ORingStructure V]

variable (V) in
/-- An elementary *submodel* of the model `V` of Peano arithmetic, given by its set of elements: a
set that is closed under all functions that are definable without parameters. -/
structure Submodel where
  /-- The set of the elements. -/
  carrier : Set V
  closed' : ∀ {n : ℕ} (f : (Fin n → V) → V), DefFun f → ∀ v, (∀ i, v i ∈ carrier) → f v ∈ carrier

namespace Submodel

instance : SetLike (Submodel V) V where
  coe := carrier
  coe_injective := fun K L h ↦ by cases K; cases L; congr

instance : PartialOrder (Submodel V) := .ofSetLike (Submodel V)

@[simp] theorem mem_carrier {K : Submodel V} {x : V} : x ∈ K.carrier ↔ x ∈ K := Iff.rfl

theorem closed (K : Submodel V) {n : ℕ} {f : (Fin n → V) → V} (hf : DefFun f) {v : Fin n → V}
    (hv : ∀ i, v i ∈ K) : f v ∈ K := K.closed' f hf v hv

theorem closed₁ (K : Submodel V) {f : V → V} (hf : DefFun fun v : Fin 1 → V ↦ f (v 0)) {x : V}
    (hx : x ∈ K) : f x ∈ K := K.closed hf (v := ![x]) (by simpa using hx)

theorem closed₂ (K : Submodel V) {f : V → V → V} (hf : DefFun fun v : Fin 2 → V ↦ f (v 0) (v 1))
    {x y : V} (hx : x ∈ K) (hy : y ∈ K) : f x y ∈ K :=
  K.closed hf (v := ![x, y]) (by simp [Fin.forall_fin_two, hx, hy])

/-- The whole model. -/
instance : OrderTop (Submodel V) where
  top := ⟨Set.univ, fun _ _ _ _ ↦ trivial⟩
  le_top := fun _ _ _ ↦ trivial

@[simp] theorem mem_top (x : V) : x ∈ (⊤ : Submodel V) := trivial

variable [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] (K : Submodel V)

theorem natCast_mem (n : ℕ) : (n : V) ∈ K := K.closed (DefFun.natCast (M := V) n) (v := ![]) nofun

theorem zero_mem : (0 : V) ∈ K := by simpa using K.natCast_mem 0

theorem one_mem : (1 : V) ∈ K := by simpa using K.natCast_mem 1

variable {K} in
theorem pair_mem {x y : V} (hx : x ∈ K) (hy : y ∈ K) : ⟪x, y⟫ ∈ K :=
  K.closed₂ (f := fun x y ↦ ⟪x, y⟫) (by show_definable) hx hy

end Submodel

/-! ### Definability over a submodel -/

/-- The relation `P` is *definable over the submodel `K`*, that is, with parameters from `K`. -/
def PredOver (K : Submodel V) {k : ℕ} (P : (Fin k → V) → Prop) : Prop :=
  ∃ p ∈ K, ∃ Q : (Fin (k + 1) → V) → Prop, DefPred Q ∧ ∀ v, P v ↔ Q (p :> v)

/-- The function `f` is *definable over the submodel `K`*, that is, with parameters from `K`. -/
def FunOver (K : Submodel V) {k : ℕ} (f : (Fin k → V) → V) : Prop :=
  ∃ p ∈ K, ∃ g : (Fin (k + 1) → V) → V, DefFun g ∧ ∀ v, f v = g (p :> v)

variable [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] {K L : Submodel V} {k l : ℕ}

omit [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
theorem PredOver.congr {P Q : (Fin k → V) → Prop} (h : PredOver K P) (h' : ∀ v, P v ↔ Q v) :
    PredOver K Q := by
  obtain ⟨p, hp, R, hR, h⟩ := h
  exact ⟨p, hp, R, hR, fun v ↦ (h' v).symm.trans (h v)⟩

omit [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
theorem FunOver.congr {f g : (Fin k → V) → V} (h : FunOver K f) (h' : ∀ v, f v = g v) :
    FunOver K g := funext h' ▸ h

omit [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
theorem PredOver.mono (hKL : K ≤ L) {P : (Fin k → V) → Prop} (h : PredOver K P) : PredOver L P := by
  obtain ⟨p, hp, R, hR, h⟩ := h
  exact ⟨p, hKL hp, R, hR, h⟩

omit [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
theorem FunOver.mono (hKL : K ≤ L) {f : (Fin k → V) → V} (h : FunOver K f) : FunOver L f := by
  obtain ⟨p, hp, R, hR, h⟩ := h
  exact ⟨p, hKL hp, R, hR, h⟩

omit [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
theorem FunOver.const {c : V} (hc : c ∈ K) : FunOver K fun _ : Fin k → V ↦ c :=
  ⟨c, hc, fun w ↦ w 0, .proj 0, fun _ ↦ rfl⟩

@[definable_rule]
protected theorem FunOver.proj (i : Fin k) : FunOver K fun v : Fin k → V ↦ v i :=
  ⟨0, K.zero_mem, fun w ↦ w i.succ, .proj _, fun _ ↦ rfl⟩

/-- Substitution of functions that are definable over `K` in a definable relation. -/
theorem _root_.FFL.FirstOrder.Arithmetic.DefPred.over {R : (Fin l → V) → Prop} (hR : DefPred R)
    {F : (Fin k → V) → Fin l → V} (hF : ∀ j, FunOver K fun v ↦ F v j) :
    PredOver K fun v ↦ R (F v) := by
  choose p hp g hg h using hF
  refine ⟨matrixToVec p, K.closed (f := fun v ↦ matrixToVec v) (by show_definable) hp,
    fun w ↦ R fun j ↦ g j (nth (w 0) ((j : ℕ) : V) :> fun i ↦ w i.succ), ?_, fun v ↦ ?_⟩
  · exact hR.comp fun j ↦ (hg j).comp fun i ↦ by
      cases i using Fin.cases with
      | zero => exact DefFun.nth (.proj 0) (.natCast _)
      | succ i => exact .proj i.succ
  · refine iff_of_eq (congrArg R (funext fun j ↦ ?_))
    simp [h j v]

/-- Substitution of functions that are definable over `K` in a definable function. -/
theorem _root_.FFL.FirstOrder.Arithmetic.DefFun.over {f : (Fin l → V) → V} (hf : DefFun f)
    {F : (Fin k → V) → Fin l → V} (hF : ∀ j, FunOver K fun v ↦ F v j) :
    FunOver K fun v ↦ f (F v) := by
  choose p hp g hg h using hF
  refine ⟨matrixToVec p, K.closed (f := fun v ↦ matrixToVec v) (by show_definable) hp,
    fun w ↦ f fun j ↦ g j (nth (w 0) ((j : ℕ) : V) :> fun i ↦ w i.succ), ?_, fun v ↦ ?_⟩
  · exact hf.comp fun j ↦ (hg j).comp fun i ↦ by
      cases i using Fin.cases with
      | zero => exact DefFun.nth (.proj 0) (.natCast _)
      | succ i => exact .proj i.succ
  · refine congrArg f (funext fun j ↦ ?_)
    simp [h j v]

omit [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
@[definable_rule]
protected theorem FunOver.vecCons {f : (Fin k → V) → V} {F : (Fin k → V) → Fin l → V}
    (hf : FunOver K f) (hF : ∀ j, FunOver K fun v ↦ F v j) (j : Fin (l + 1)) :
    FunOver K fun v ↦ (f v :> F v) j := by
  cases j using Fin.cases with
  | zero => simpa using hf
  | succ j => simpa using hF j

omit [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
@[definable_rule]
protected theorem FunOver.vecEmpty (j : Fin 0) :
    FunOver K fun _ : Fin k → V ↦ (![] : Fin 0 → V) j := j.elim0

theorem FunOver.app₁ {f : V → V} (h : DefFun fun v : Fin 1 → V ↦ f (v 0)) {F : (Fin k → V) → V}
    (hF : FunOver K F) : FunOver K fun v ↦ f (F v) :=
  h.over (F := fun v ↦ ![F v]) (.vecCons hF .vecEmpty)

theorem FunOver.app₂ {f : V → V → V} (h : DefFun fun v : Fin 2 → V ↦ f (v 0) (v 1))
    {F G : (Fin k → V) → V} (hF : FunOver K F) (hG : FunOver K G) :
    FunOver K fun v ↦ f (F v) (G v) :=
  h.over (F := fun v ↦ ![F v, G v]) (.vecCons hF (.vecCons hG .vecEmpty))

theorem PredOver.app₁ {P : V → Prop} (h : DefPred fun v : Fin 1 → V ↦ P (v 0))
    {F : (Fin k → V) → V} (hF : FunOver K F) : PredOver K fun v ↦ P (F v) :=
  h.over (F := fun v ↦ ![F v]) (.vecCons hF .vecEmpty)

theorem PredOver.app₂ {P : V → V → Prop} (h : DefPred fun v : Fin 2 → V ↦ P (v 0) (v 1))
    {F G : (Fin k → V) → V} (hF : FunOver K F) (hG : FunOver K G) :
    PredOver K fun v ↦ P (F v) (G v) :=
  h.over (F := fun v ↦ ![F v, G v]) (.vecCons hF (.vecCons hG .vecEmpty))

theorem PredOver.of_defPred {P : (Fin k → V) → Prop} (h : DefPred P) : PredOver K P :=
  h.over (F := fun v ↦ v) .proj

theorem FunOver.of_defFun {f : (Fin k → V) → V} (h : DefFun f) : FunOver K f :=
  h.over (F := fun v ↦ v) .proj

/-- Substitution in a relation that is definable over `K`. -/
theorem PredOver.comp {R : (Fin l → V) → Prop} (hR : PredOver K R)
    {F : (Fin k → V) → Fin l → V} (hF : ∀ j, FunOver K fun v ↦ F v j) :
    PredOver K fun v ↦ R (F v) := by
  obtain ⟨p, hp, Q, hQ, h⟩ := hR
  refine (hQ.over (F := fun v ↦ p :> F v) fun j ↦ ?_).congr fun v ↦ (h _).symm
  exact FunOver.vecCons (.const hp) hF j

/-- Substitution in a function that is definable over `K`. -/
theorem FunOver.comp {f : (Fin l → V) → V} (hf : FunOver K f)
    {F : (Fin k → V) → Fin l → V} (hF : ∀ j, FunOver K fun v ↦ F v j) :
    FunOver K fun v ↦ f (F v) := by
  obtain ⟨p, hp, Q, hQ, h⟩ := hf
  refine (hQ.over (F := fun v ↦ p :> F v) fun j ↦ ?_).congr fun v ↦ (h _).symm
  exact FunOver.vecCons (.const hp) hF j

/-! ### Connectives and quantifiers -/

theorem PredOver.const (p : Prop) : PredOver K fun _ : Fin k → V ↦ p := by
  by_cases h : p
  · exact (PredOver.of_defPred (P := fun _ ↦ (0 : V) = 0) (by show_definable)).congr
      fun v ↦ by simp [h]
  · exact (PredOver.of_defPred (P := fun _ ↦ (0 : V) ≠ 0) (by show_definable)).congr
      fun v ↦ by simp [h]

omit [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
@[definable_rule]
protected theorem PredOver.not {P : (Fin k → V) → Prop} (h : PredOver K P) :
    PredOver K fun v ↦ ¬P v := by
  obtain ⟨p, hp, Q, hQ, h⟩ := h
  exact ⟨p, hp, fun w ↦ ¬Q w, hQ.not, fun v ↦ not_congr (h v)⟩

@[definable_rule]
protected theorem PredOver.and {P P' : (Fin k → V) → Prop} (h : PredOver K P)
    (h' : PredOver K P') : PredOver K fun v ↦ P v ∧ P' v := by
  obtain ⟨p, hp, Q, hQ, h⟩ := h
  obtain ⟨p', hp', Q', hQ', h'⟩ := h'
  refine ((DefPred.and (hQ.comp (F := fun w : Fin (k + 2) → V ↦ w 0 :> fun i ↦ w i.succ.succ) ?_)
    (hQ'.comp (F := fun w : Fin (k + 2) → V ↦ w 1 :> fun i ↦ w i.succ.succ) ?_)).over
      (F := fun v ↦ p :> p' :> v) ?_).congr fun v ↦ ?_
  · intro j; cases j using Fin.cases
    · exact .proj 0
    · exact .proj _
  · intro j; cases j using Fin.cases
    · exact .proj 1
    · exact .proj _
  · exact FunOver.vecCons (.const hp) (FunOver.vecCons (.const hp') .proj)
  · rw [h, h']
    rfl

@[definable_rule]
protected theorem PredOver.or {P Q : (Fin k → V) → Prop} (h : PredOver K P) (h' : PredOver K Q) :
    PredOver K fun v ↦ P v ∨ Q v :=
  (h.not.and h'.not).not.congr fun v ↦ by tauto

@[definable_rule]
protected theorem PredOver.imp {P Q : (Fin k → V) → Prop} (h : PredOver K P) (h' : PredOver K Q) :
    PredOver K fun v ↦ P v → Q v :=
  (h.not.or h').congr fun v ↦ by tauto

@[definable_rule]
protected theorem PredOver.iff {P Q : (Fin k → V) → Prop} (h : PredOver K P) (h' : PredOver K Q) :
    PredOver K fun v ↦ (P v ↔ Q v) :=
  ((h.imp h').and (h'.imp h)).congr fun v ↦ by tauto

omit [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
@[definable_rule]
protected theorem PredOver.ex {P : V → (Fin k → V) → Prop}
    (h : PredOver K fun v : Fin (k + 1) → V ↦ P (v 0) (v ∘ Fin.succ)) :
    PredOver K fun v ↦ ∃ x, P x v := by
  obtain ⟨p, hp, Q, hQ, h⟩ := h
  refine ⟨p, hp, fun w ↦ ∃ x, Q (w 0 :> x :> fun i ↦ w i.succ), DefPred.ex ?_, fun v ↦ ?_⟩
  · refine hQ.comp (F := fun u : Fin (k + 2) → V ↦ u 1 :> u 0 :> fun i ↦ u i.succ.succ) fun j ↦ ?_
    cases j using Fin.cases with
    | zero => exact .proj 1
    | succ j =>
      cases j using Fin.cases with
      | zero => exact .proj 0
      | succ j => exact .proj _
  · exact exists_congr fun x ↦ (h (x :> v))

omit [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
@[definable_rule]
protected theorem PredOver.all {P : V → (Fin k → V) → Prop}
    (h : PredOver K fun v : Fin (k + 1) → V ↦ P (v 0) (v ∘ Fin.succ)) :
    PredOver K fun v ↦ ∀ x, P x v :=
  (PredOver.ex (P := fun x v ↦ ¬P x v) h.not).not.congr fun v ↦ by push Not; rfl

theorem PredOver.toFun {f : (Fin k → V) → V}
    (h : PredOver K fun w : Fin (k + 1) → V ↦ w 0 = f (w ∘ Fin.succ)) : FunOver K f := by
  obtain ⟨p, hp, Q, hQ, h⟩ := h
  obtain ⟨g, hg, hgQ⟩ := exists_least (P := fun w : Fin (k + 2) → V ↦
    Q (w 1 :> w 0 :> fun i ↦ w i.succ.succ)) (hQ.comp fun j ↦ by
      cases j using Fin.cases with
      | zero => exact .proj 1
      | succ j =>
        cases j using Fin.cases with
        | zero => exact .proj 0
        | succ j => exact .proj _)
  refine ⟨p, hp, g, hg, fun v ↦ ?_⟩
  have key (y : V) : Q (p :> y :> v) ↔ y = f v := (h (y :> v)).symm
  exact ((key _).mp (hgQ (p :> v) ⟨f v, (key _).mpr rfl⟩).1).symm

theorem FunOver.toPred {f : (Fin k → V) → V} (h : FunOver K f) :
    PredOver K fun w : Fin (k + 1) → V ↦ w 0 = f (w ∘ Fin.succ) :=
  PredOver.app₂ (P := fun x y ↦ x = y) (by show_definable) (.proj 0)
    (h.comp (F := fun w : Fin (k + 1) → V ↦ w ∘ Fin.succ) fun j ↦ .proj j.succ)

/-- The least element with a property that is definable over `K`. -/
theorem PredOver.exists_least {P : V → (Fin k → V) → Prop}
    (h : PredOver K fun v : Fin (k + 1) → V ↦ P (v 0) (v ∘ Fin.succ)) :
    ∃ f : (Fin k → V) → V, FunOver K f ∧ ∀ v, (∃ y, P y v) → P (f v) v ∧ ∀ z < f v, ¬P z v := by
  obtain ⟨p, hp, Q, hQ, h⟩ := h
  obtain ⟨g, hg, hgQ⟩ := FFL.FirstOrder.Arithmetic.exists_least (P := fun w : Fin (k + 2) → V ↦
    Q (w 1 :> w 0 :> fun i ↦ w i.succ.succ)) (hQ.comp fun j ↦ by
      cases j using Fin.cases with
      | zero => exact .proj 1
      | succ j =>
        cases j using Fin.cases with
        | zero => exact .proj 0
        | succ j => exact .proj _)
  have key (y : V) (v) : P y v ↔ Q (p :> y :> v) := h (y :> v)
  refine ⟨fun v ↦ g (p :> v), ⟨p, hp, g, hg, fun _ ↦ rfl⟩, fun v hv ↦ ?_⟩
  simp only [key] at hv ⊢
  exact hgQ (p :> v) hv

/-- If a set that is definable over the submodel `K` is not empty, then it has an element
in `K`. -/
theorem PredOver.exists_mem {P : V → Prop} (h : PredOver K fun v : Fin 1 → V ↦ P (v 0))
    (hP : ∃ y, P y) : ∃ y ∈ K, P y := by
  obtain ⟨f, ⟨p, hp, g, hg, hfg⟩, hf⟩ := PredOver.exists_least (P := fun y (_ : Fin 0 → V) ↦ P y) h
  refine ⟨f ![], ?_, (hf ![] hP).1⟩
  rw [hfg]
  exact K.closed hg fun i ↦ by
    cases i using Fin.cases with
    | zero => exact hp
    | succ i => exact i.elim0

omit [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
theorem FunOver.mem {f : V → V} (h : FunOver K fun v : Fin 1 → V ↦ f (v 0)) {x : V} (hx : x ∈ K) :
    f x ∈ K := by
  obtain ⟨p, hp, g, hg, hfg⟩ := h
  rw [show f x = g (p :> ![x]) from hfg ![x]]
  exact K.closed hg fun i ↦ by
    cases i using Fin.cases with
    | zero => exact hp
    | succ i => simpa using hx

/-! ### Induction, least elements and codes -/

/-- Induction for predicates that are definable with parameters. -/
theorem PredOver.ind {P : V → Prop} (h : PredOver ⊤ fun v : Fin 1 → V ↦ P (v 0)) (h0 : P 0)
    (hs : ∀ x, P x → P (x + 1)) : ∀ x, P x := by
  obtain ⟨p, -, Q, hQ, h⟩ := h
  have key (y : V) : P y ↔ Q (p :> y :> ![]) := h ![y]
  intro x
  refine (key x).mpr (DefPred.ind (P := fun w : Fin 2 → V ↦ Q (w 1 :> w 0 :> ![])) ?_ ![p]
    ((key 0).mp h0) (fun x hx ↦ (key _).mp (hs x ((key x).mpr hx))) x)
  exact hQ.comp fun j ↦ by
    cases j using Fin.cases with
    | zero => exact .proj 1
    | succ j =>
      cases j using Fin.cases with
      | zero => exact .proj 0
      | succ j => exact j.elim0

/-- The least number principle for predicates that are definable with parameters. -/
theorem PredOver.exists_min {P : V → Prop} (h : PredOver ⊤ fun v : Fin 1 → V ↦ P (v 0))
    (hP : ∃ y, P y) : ∃ y, P y ∧ ∀ z < y, ¬P z := by
  obtain ⟨f, -, hf⟩ := PredOver.exists_least (P := fun y (_ : Fin 0 → V) ↦ P y) h
  exact ⟨f ![], hf ![] hP⟩

end P0027
