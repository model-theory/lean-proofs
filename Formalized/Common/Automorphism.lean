module

public import Mathlib.ModelTheory.Satisfiability

/-!
# The theory of all models of `T` with a distinguished automorphism

For a theory `T` in a language `L`, model theorists write `T_σ` for the theory of all structures
`(M, σ)` where `M` is a model of `T` and `σ` is an automorphism of `M`. Its language is `L` together
with a symbol `σ` for a function of one variable.

* `FirstOrder.Language.withAut`: the language `L ∪ {σ}`.
* `FirstOrder.Language.Theory.withAut`: the theory `T_σ`. Its axioms are those of `T`, together with
  the axioms that say that `σ` is a bijection that commutes with the functions of `L` and preserves
  and reflects the relations of `L`.
* `FirstOrder.Language.withAutStructure`: the structure `(M, σ)` for an automorphism `σ` of `M`.
* `FirstOrder.Language.Theory.model_withAut_iff`: a structure is a model of `T_σ` if and only if its
  reduct to `L` is a model of `T` and its symbol `σ` is interpreted by an automorphism of this reduct.
-/

@[expose] public noncomputable section

universe u v w

namespace FirstOrder.Language

open Structure

/-- The only symbol of `autLanguage`, a function symbol with one argument. -/
inductive AutFunction : ℕ → Type
  | aut : AutFunction 1

/-- The language that consists of a symbol `σ` for a function of one variable. -/
def autLanguage : Language.{0, 0} := ⟨AutFunction, fun _ => Empty⟩

/-- The language `L ∪ {σ}`. -/
abbrev withAut (L : Language.{u, v}) : Language.{u, v} := L.sum autLanguage

variable {L : Language.{u, v}} {α : Type*}

/-- The symbol `σ` of `L ∪ {σ}`. -/
def autSymbol : L.withAut.Functions 1 := Sum.inr AutFunction.aut

/-- The term `σ t`. -/
def Term.aut (t : L.withAut.Term α) : L.withAut.Term α := func autSymbol ![t]

/-- The axiom `∀ x y, σ x = σ y → x = y`. -/
def autInjective : L.withAut.Sentence :=
  Formula.iAlls (Fin 2) <| ((var (Sum.inr 0) : L.withAut.Term (Empty ⊕ Fin 2)).aut.equal
    (var (Sum.inr 1) : L.withAut.Term (Empty ⊕ Fin 2)).aut).imp
      ((var (Sum.inr 0) : L.withAut.Term (Empty ⊕ Fin 2)).equal (var (Sum.inr 1)))

/-- The axiom `∀ y, ∃ x, σ x = y`. -/
def autSurjective : L.withAut.Sentence :=
  Formula.iAlls (Fin 1) <| Formula.iExs (Fin 1) <|
    (var (Sum.inr 0) : L.withAut.Term ((Empty ⊕ Fin 1) ⊕ Fin 1)).aut.equal (var (Sum.inl (Sum.inr 0)))

/-- The axiom `∀ x, σ (f x) = f (σ x)` for a function symbol `f` of `L`. -/
def autFunctionAxiom {n : ℕ} (f : L.Functions n) : L.withAut.Sentence :=
  Formula.iAlls (Fin n) <|
    (func (LHom.sumInl.onFunction f) fun i => var (Sum.inr i) :
        L.withAut.Term (Empty ⊕ Fin n)).aut.equal
      (func (LHom.sumInl.onFunction f) fun i => (var (Sum.inr i) : L.withAut.Term _).aut)

/-- The axiom `∀ x, R (σ x) ↔ R x` for a relation symbol `R` of `L`. -/
def autRelationAxiom {n : ℕ} (R : L.Relations n) : L.withAut.Sentence :=
  Formula.iAlls (Fin n) <|
    (Relations.formula (L := L.withAut) (LHom.sumInl.onRelation R)
      fun i => (var (Sum.inr i) : L.withAut.Term (Empty ⊕ Fin n)).aut).iff
    (Relations.formula (L := L.withAut) (LHom.sumInl.onRelation R)
      fun i => (var (Sum.inr i) : L.withAut.Term (Empty ⊕ Fin n)))

/-- The theory `T_σ` of all models of `T` with a distinguished automorphism `σ`. -/
def Theory.withAut (T : L.Theory) : L.withAut.Theory :=
  LHom.sumInl.onTheory T ∪ {autInjective, autSurjective} ∪
    ((⋃ n, Set.range (autFunctionAxiom (L := L) (n := n))) ∪
      ⋃ n, Set.range (autRelationAxiom (L := L) (n := n)))

section Models

variable {M : Type w} [L.withAut.Structure M]

variable (L) in
/-- The interpretation of the symbol `σ` in a structure for `L ∪ {σ}`. -/
def autFun (x : M) : M := funMap (autSymbol (L := L)) ![x]

@[simp]
theorem Term.realize_aut (t : L.withAut.Term α) (v : α → M) :
    t.aut.realize v = autFun L (t.realize v) := by
  rw [Term.aut, Term.realize_func, autFun]
  exact congrArg _ (funext fun i => by rw [Subsingleton.elim i 0]; rfl)

theorem realize_autInjective :
    M ⊨ (autInjective : L.withAut.Sentence) ↔ Function.Injective (autFun L : M → M) := by
  simp only [Sentence.Realize, autInjective, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_equal, Term.realize_aut, Term.realize_var, Sum.elim_inr]
  exact ⟨fun h x y hxy => h ![x, y] hxy, fun h i hi => h hi⟩

theorem realize_autSurjective :
    M ⊨ (autSurjective : L.withAut.Sentence) ↔ Function.Surjective (autFun L : M → M) := by
  simp only [Sentence.Realize, autSurjective, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_equal, Term.realize_aut, Term.realize_var, Sum.elim_inr, Sum.elim_inl]
  refine ⟨fun h y => ?_, fun h i => ?_⟩
  · obtain ⟨x, hx⟩ := h fun _ => y
    exact ⟨x 0, hx⟩
  · obtain ⟨x, hx⟩ := h (i 0)
    exact ⟨fun _ => x, hx⟩

variable [L.Structure M] [(LHom.sumInl : L →ᴸ L.withAut).IsExpansionOn M]

theorem realize_autFunctionAxiom {n : ℕ} (f : L.Functions n) : M ⊨ autFunctionAxiom f ↔
    ∀ x : Fin n → M, autFun L (funMap f x) = funMap f fun i => autFun L (x i) := by
  simp only [Sentence.Realize, autFunctionAxiom, Formula.realize_iAlls, Formula.realize_equal,
    Term.realize_aut, Term.realize_func, Term.realize_var, Sum.elim_inr, LHom.map_onFunction]

theorem realize_autRelationAxiom {n : ℕ} (R : L.Relations n) : M ⊨ autRelationAxiom R ↔
    ∀ x : Fin n → M, (RelMap R fun i => autFun L (x i)) ↔ RelMap R x := by
  simp only [Sentence.Realize, autRelationAxiom, Formula.realize_iAlls, Formula.realize_iff,
    Formula.realize_rel, Term.realize_aut, Term.realize_var, Sum.elim_inr, LHom.map_onRelation]

/-- A structure is a model of `T_σ` if and only if its reduct to `L` is a model of `T` and its symbol
`σ` is interpreted by an automorphism of this reduct. -/
theorem Theory.model_withAut_iff {T : L.Theory} :
    M ⊨ T.withAut ↔ M ⊨ T ∧ ∃ σ : M ≃[L] M, ∀ x, autFun L x = σ x := by
  have key : M ⊨ T.withAut ↔ M ⊨ T ∧
      (M ⊨ (autInjective : L.withAut.Sentence) ∧ M ⊨ (autSurjective : L.withAut.Sentence)) ∧
      (∀ n, ∀ f : L.Functions n, M ⊨ autFunctionAxiom f) ∧
      ∀ n, ∀ R : L.Relations n, M ⊨ autRelationAxiom R := by
    rw [Theory.withAut, Theory.model_union_iff, Theory.model_union_iff, Theory.model_union_iff,
      LHom.onTheory_model]
    simp [Theory.model_iff, and_assoc]
  rw [key]
  refine and_congr_right fun _ => ⟨fun ⟨⟨hi, hs⟩, hf, hR⟩ => ?_, fun ⟨σ, hσ⟩ => ?_⟩
  · exact ⟨⟨Equiv.ofBijective _ ⟨realize_autInjective.1 hi, realize_autSurjective.1 hs⟩,
      fun f x => (realize_autFunctionAxiom f).1 (hf _ f) x,
      fun R x => (realize_autRelationAxiom R).1 (hR _ R) x⟩, fun _ => rfl⟩
  · have hσ' : (autFun L : M → M) = σ := funext hσ
    refine ⟨⟨realize_autInjective.2 (hσ' ▸ σ.injective),
      realize_autSurjective.2 (hσ' ▸ σ.surjective)⟩, fun n f =>
      (realize_autFunctionAxiom f).2 fun x => ?_, fun n R => (realize_autRelationAxiom R).2 fun x => ?_⟩
    · simp only [hσ]
      exact σ.map_fun f x
    · simp only [hσ]
      exact σ.map_rel R x

end Models

section OfEquiv

variable {M : Type w} [L.Structure M] (σ : M ≃[L] M)

/-- The structure `(M, σ)` for an automorphism `σ` of `M`. -/
@[instance_reducible]
def withAutStructure : L.withAut.Structure M :=
  @sumStructure L autLanguage M _
    { funMap := fun | AutFunction.aut => fun x => σ (x 0)
      RelMap := fun R => R.elim }

theorem withAutStructure_isExpansionOn :
    letI := withAutStructure σ
    (LHom.sumInl : L →ᴸ L.withAut).IsExpansionOn M :=
  let := withAutStructure σ
  { map_onFunction := fun _ _ => rfl
    map_onRelation := fun _ _ => rfl }

theorem autFun_withAutStructure (x : M) :
    letI := withAutStructure σ
    autFun L x = σ x := rfl

/-- If `M` is a model of `T` and `σ` is an automorphism of `M`, then `(M, σ)` is a model of `T_σ`. -/
theorem model_withAutStructure {T : L.Theory} (hM : M ⊨ T) :
    letI := withAutStructure σ
    M ⊨ T.withAut := by
  let := withAutStructure σ
  have := withAutStructure_isExpansionOn σ
  exact Theory.model_withAut_iff.2 ⟨hM, σ, fun _ => rfl⟩

end OfEquiv

end FirstOrder.Language
