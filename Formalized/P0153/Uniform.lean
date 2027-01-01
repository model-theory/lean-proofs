module

public import Formalized.P0153.Defs
public import Mathlib.Basic.Finite.Sum
public import Mathlib.ModelTheory.Semantics

/-!
# P0153: properties that one formula with colours expresses in all structures

Let `L` be a language and `κ` a type of colours. A property `P M σ x` of a structure `M`, of sets
`σ c ⊆ M` for `c : κ`, and of a tuple `x : α → M` is *uniform* (`P0153.Uniform`) if one formula of
the language `L` with the additional unary predicates `κ` expresses it in all structures and for all
interpretations of the predicates. With this notion we never have to write down a formula: we say
what it means, and prove that it exists with the closure properties below.

The closure properties are: equations and relations between variables, membership in a colour,
Boolean combinations, arbitrary truth functions of finitely many properties, finite conjunctions and
disjunctions, substitution of variables, renaming of the colours, and quantification over elements
and over finite tuples. The proofs are the same as in `Formalized.Common.UniformlyDefinable`, which
is the version of this notion for the models of a theory, without colours.

By `P0153.MonadicallyDependent.exists_graph`, a uniform property of pairs never defines all finite
graphs in a monadically dependent class.
-/

@[expose] public section

universe u v w

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

namespace P0153

variable {L : Language.{u, v}} {κ κ' : Type} {α β : Type*}

/-- A property of a structure `M`, of sets `σ c ⊆ M`, and of the values `x` of variables. -/
abbrev Rel (L : Language.{u, v}) (κ : Type) (α : Type*) :=
  ∀ (M : Type w) [L.Structure M], (κ → Set M) → (α → M) → Prop

/-- One formula with colours expresses the property `P` in all structures. -/
def Uniform (P : Rel.{u, v, w} L κ α) : Prop :=
  ∃ φ : (L.sum (colours κ)).Formula α, ∀ (M : Type w) [L.Structure M] (σ : κ → Set M) (x : α → M),
    Evaluates φ σ x ↔ P M σ x

namespace Uniform

variable {P Q : Rel.{u, v, w} L κ α}

/-- Properties that agree in all structures are uniform together. -/
theorem congr (h : Uniform P) (hPQ : ∀ (M : Type w) [L.Structure M] σ x, P M σ x ↔ Q M σ x) :
    Uniform Q := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ, fun M _ σ x => (hφ M σ x).trans (hPQ M σ x)⟩

/-! ### Atomic properties -/

/-- A property that depends on nothing. -/
theorem const (p : Prop) : Uniform (fun _ _ _ _ => p : Rel.{u, v, w} L κ α) := by
  by_cases hp : p
  · exact ⟨⊤, fun _ _ _ _ => by simp [hp, Evaluates, Formula.Realize]⟩
  · exact ⟨⊥, fun _ _ _ _ => by simp [hp, Evaluates, Formula.Realize]⟩

/-- Equality of the values of two variables. -/
theorem eq (a b : α) : Uniform (fun _ _ _ x => x a = x b : Rel.{u, v, w} L κ α) :=
  ⟨Term.equal (.var a) (.var b), fun _ _ σ _ => by
    let := coloursStructure σ
    exact Formula.realize_equal⟩

/-- A relation symbol of `L`, applied to variables. -/
theorem rel {n : ℕ} (R : L.Relations n) (t : Fin n → α) :
    Uniform (fun _ _ _ x => RelMap R (x ∘ t) : Rel.{u, v, w} L κ α) :=
  ⟨Relations.formula (L := L.sum (colours κ)) (Sum.inl R) fun i => .var (t i), fun _ _ σ _ => by
    let := coloursStructure σ
    exact Formula.realize_rel⟩

/-- Membership in the set that interprets the colour `c`. -/
theorem colour (c : κ) (a : α) : Uniform (fun _ _ σ x => x a ∈ σ c : Rel.{u, v, w} L κ α) :=
  ⟨Relations.formula (L := L.sum (colours κ)) (Sum.inr (.colour c)) fun _ : Fin 1 => .var a,
    fun _ _ σ _ => by
      let := coloursStructure σ
      exact Formula.realize_rel⟩

/-! ### Boolean combinations -/

/-- The negation of a uniform property is uniform. -/
theorem not (h : Uniform P) : Uniform (L := L) fun M _ σ x => ¬ P M σ x := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ.not, fun M _ σ x => by
    let := coloursStructure σ
    exact Formula.realize_not.trans (not_congr (hφ M σ x))⟩

/-- The conjunction of two uniform properties is uniform. -/
theorem and (h : Uniform P) (h' : Uniform Q) :
    Uniform (L := L) fun M _ σ x => P M σ x ∧ Q M σ x := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨ψ, hψ⟩ := h'
  exact ⟨φ ⊓ ψ, fun M _ σ x => by
    let := coloursStructure σ
    exact Formula.realize_inf.trans (and_congr (hφ M σ x) (hψ M σ x))⟩

/-- The disjunction of two uniform properties is uniform. -/
theorem or (h : Uniform P) (h' : Uniform Q) :
    Uniform (L := L) fun M _ σ x => P M σ x ∨ Q M σ x := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨ψ, hψ⟩ := h'
  exact ⟨φ ⊔ ψ, fun M _ σ x => by
    let := coloursStructure σ
    exact Formula.realize_sup.trans (or_congr (hφ M σ x) (hψ M σ x))⟩

/-- The implication between two uniform properties is uniform. -/
theorem imp (h : Uniform P) (h' : Uniform Q) :
    Uniform (L := L) fun M _ σ x => P M σ x → Q M σ x := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨ψ, hψ⟩ := h'
  exact ⟨φ.imp ψ, fun M _ σ x => by
    let := coloursStructure σ
    exact Formula.realize_imp.trans (imp_congr (hφ M σ x) (hψ M σ x))⟩

/-- The equivalence of two uniform properties is uniform. -/
theorem iff (h : Uniform P) (h' : Uniform Q) :
    Uniform (L := L) fun M _ σ x => (P M σ x ↔ Q M σ x) := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨ψ, hψ⟩ := h'
  exact ⟨φ.iff ψ, fun M _ σ x => by
    let := coloursStructure σ
    exact Formula.realize_iff.trans (iff_congr (hφ M σ x) (hψ M σ x))⟩

/-- Finite conjunctions. -/
theorem forall_finite {ι : Type*} [Finite ι] {P : ι → Rel.{u, v, w} L κ α}
    (h : ∀ i, Uniform (P i)) : Uniform (L := L) fun M _ σ x => ∀ i, P i M σ x := by
  choose φ hφ using h
  exact ⟨Formula.iInf φ, fun M _ σ x => by
    let := coloursStructure σ
    exact Formula.realize_iInf.trans (forall_congr' fun i => hφ i M σ x)⟩

/-- Finite disjunctions. -/
theorem exists_finite {ι : Type*} [Finite ι] {P : ι → Rel.{u, v, w} L κ α}
    (h : ∀ i, Uniform (P i)) : Uniform (L := L) fun M _ σ x => ∃ i, P i M σ x := by
  choose φ hφ using h
  exact ⟨Formula.iSup φ, fun M _ σ x => by
    let := coloursStructure σ
    exact Formula.realize_iSup.trans (exists_congr fun i => hφ i M σ x)⟩

/-- Any truth function of finitely many uniform properties. -/
theorem truthFunction {ι : Type*} [Finite ι] {P : ι → Rel.{u, v, w} L κ α}
    (h : ∀ i, Uniform (P i)) (F : (ι → Prop) → Prop) :
    Uniform (L := L) fun M _ σ x => F fun i => P i M σ x := by
  have : Uniform (L := L) fun M _ σ x =>
      ∃ s : {s : ι → Prop // F s}, ∀ i, (P i M σ x ↔ (s : ι → Prop) i) :=
    exists_finite fun s => forall_finite fun i => (h i).iff (const _)
  refine this.congr fun M _ σ x => ⟨fun ⟨s, hs⟩ => ?_, fun hF => ⟨⟨_, hF⟩, fun _ => Iff.rfl⟩⟩
  have : (fun i => P i M σ x) = (s : ι → Prop) := funext fun i => propext (hs i)
  rw [this]
  exact s.2

/-! ### Variables and colours -/

/-- Substitution of variables. -/
theorem relabel (h : Uniform P) (g : α → β) :
    Uniform (L := L) fun M _ σ (x : β → M) => P M σ (x ∘ g) := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ.relabel g, fun M _ σ x => by
    let := coloursStructure σ
    exact Formula.realize_relabel.trans (hφ M σ _)⟩

/-- Renaming of the colours. -/
theorem recolour (h : Uniform P) (g : κ → κ') :
    Uniform (L := L) fun M _ (σ : κ' → Set M) x => P M (σ ∘ g) x := by
  obtain ⟨φ, hφ⟩ := h
  let G : colours κ →ᴸ colours κ' :=
    ⟨fun _ => isEmptyElim, fun _ => fun | .colour c => .colour (g c)⟩
  refine ⟨((LHom.id L).sumMap G).onFormula φ, fun M _ σ x => ?_⟩
  refine Iff.trans ?_ (hφ M (σ ∘ g) x)
  let := coloursStructure (σ ∘ g)
  let := coloursStructure σ
  have : G.IsExpansionOn M := ⟨fun f => isEmptyElim f, fun | .colour c => fun _ => rfl⟩
  exact LHom.realize_onFormula _ _

/-! ### Quantifiers -/

/-- Existential quantification over a finite tuple. -/
theorem exists_tuple [Finite β] {P : Rel.{u, v, w} L κ (α ⊕ β)} (h : Uniform P) :
    Uniform (L := L) fun M _ σ (x : α → M) => ∃ y : β → M, P M σ (Sum.elim x y) := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ.iExs β, fun M _ σ x => by
    let := coloursStructure σ
    exact Formula.realize_iExs.trans (exists_congr fun y => hφ M σ _)⟩

/-- Universal quantification over a finite tuple. -/
theorem forall_tuple [Finite β] {P : Rel.{u, v, w} L κ (α ⊕ β)} (h : Uniform P) :
    Uniform (L := L) fun M _ σ (x : α → M) => ∀ y : β → M, P M σ (Sum.elim x y) := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ.iAlls β, fun M _ σ x => by
    let := coloursStructure σ
    exact Formula.realize_iAlls.trans (forall_congr' fun y => hφ M σ _)⟩

/-- Existential quantification over one element. -/
theorem exists_elem {P : ∀ (M : Type w) [L.Structure M], (κ → Set M) → (α → M) → M → Prop}
    (h : Uniform (L := L) fun M _ σ (x : α ⊕ Unit → M) =>
      P M σ (x ∘ Sum.inl) (x (Sum.inr ()))) :
    Uniform (L := L) fun M _ σ x => ∃ y, P M σ x y :=
  (exists_tuple h).congr fun _ _ _ _ =>
    ⟨fun ⟨y, hy⟩ => ⟨y (), hy⟩, fun ⟨y, hy⟩ => ⟨fun _ => y, hy⟩⟩

/-- Universal quantification over one element. -/
theorem forall_elem {P : ∀ (M : Type w) [L.Structure M], (κ → Set M) → (α → M) → M → Prop}
    (h : Uniform (L := L) fun M _ σ (x : α ⊕ Unit → M) =>
      P M σ (x ∘ Sum.inl) (x (Sum.inr ()))) :
    Uniform (L := L) fun M _ σ x => ∀ y, P M σ x y :=
  (forall_tuple h).congr fun _ _ _ _ => ⟨fun hy y => hy fun _ => y, fun hy y => hy (y ())⟩

end Uniform

/-! ### Uniform properties of pairs in monadically dependent classes -/

/-- A uniform property never defines all finite graphs in a monadically dependent class: some
finite graph `F` is not an induced subgraph of any graph that the property `P` defines in some
structure of the class with some interpretation of the colours. -/
theorem MonadicallyDependent.exists_graph {C : Set (CategoryTheory.Bundled.{w} L.Structure)}
    (hC : MonadicallyDependent C) [Finite κ] {P : Rel L κ (Fin 2)} (hP : Uniform P) :
    ∃ (m : ℕ) (F : SimpleGraph (Fin m)), ∀ M ∈ C, ∀ (σ : κ → Set M) (f : Fin m ↪ M),
      ¬ ∀ i j, i ≠ j → (F.Adj i j ↔ P M σ ![f i, f j] ∨ P M σ ![f j, f i]) := by
  by_contra! hcon
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  obtain ⟨θ, hθ⟩ := hP.recolour e
  refine hC ⟨n, θ, fun m H => ?_⟩
  obtain ⟨M, hM, σ, f, h⟩ := hcon m H
  refine ⟨M, hM, σ ∘ e.symm, f, fun i j hij => ?_⟩
  simp only [hθ, Function.comp_assoc, e.symm_comp_self, Function.comp_id]
  exact h i j hij

end P0153
