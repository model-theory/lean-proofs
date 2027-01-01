module

public import Formalized.Common.Automorphism

/-!
# The theory of all models of `T` with a family of automorphisms

Let `T` be a theory in a language `L`, and let `I` be a set. This file defines theories of
structures `(M, (σᵢ)_{i ∈ I})` where `M` is a model of `T` and the `σᵢ` are automorphisms of `M`
that satisfy given relations. The language is `L` together with a symbol `σᵢ` for a function of one
variable for every element `i` of `I`. For a single automorphism, see
`Formalized.Common.Automorphism`.

* `FirstOrder.Language.withAuts`: the language `L ∪ {σᵢ | i ∈ I}`.
* `FirstOrder.Language.Theory.withAuts`: the theory of all models of `T` with automorphisms `σᵢ`
  that satisfy a set `R` of relations. A relation is a pair of words in `I`; the relation
  `(i₁ i₂ …, j₁ j₂ …)` says that `σᵢ₁ ∘ σᵢ₂ ∘ ⋯ = σⱼ₁ ∘ σⱼ₂ ∘ ⋯`.
* `FirstOrder.Language.Theory.withCommAuts`: the theory of all models of `T` with **commuting
  automorphisms** `σᵢ`.
* `FirstOrder.Language.Theory.withAction`: the theory of all models of `T` with an **action of a
  group** `G` by automorphisms.
* `FirstOrder.Language.Theory.model_withAuts_iff`,
  `FirstOrder.Language.Theory.model_withCommAuts_iff`,
  `FirstOrder.Language.Theory.model_withAction_iff`: the models of these theories.
* `FirstOrder.Language.withAutsStructure`: the structure `(M, (σᵢ)_{i ∈ I})` for a family of
  automorphisms of `M`.
-/

@[expose] public noncomputable section

universe u v w w'

namespace FirstOrder.Language

open Structure

/-- The symbols of `autsLanguage I`: a function symbol with one argument for every `i : I`. -/
inductive AutsFunction (I : Type w) : ℕ → Type w
  | aut (i : I) : AutsFunction I 1

/-- The language that consists of a symbol `σᵢ` for a function of one variable for every `i : I`. -/
def autsLanguage (I : Type w) : Language.{w, 0} := ⟨AutsFunction I, fun _ => Empty⟩

/-- The language `L ∪ {σᵢ | i ∈ I}`. -/
abbrev withAuts (L : Language.{u, v}) (I : Type w) : Language.{max u w, v} := L.sum (autsLanguage I)

variable {L : Language.{u, v}} {I : Type w} {α : Type*}

/-- The symbol `σᵢ` of `L ∪ {σᵢ | i ∈ I}`. -/
def autsSymbol (i : I) : (L.withAuts I).Functions 1 := Sum.inr (.aut i)

/-- The map from the language `L ∪ {σ}` to the language `L ∪ {σᵢ | i ∈ I}` that maps `σ` to `σᵢ`. -/
def autsHom (i : I) : L.withAut →ᴸ L.withAuts I :=
  (LHom.id L).sumMap ⟨fun | _, .aut => .aut i, fun _ r => r.elim⟩

/-- The term `σᵢ₁ (σᵢ₂ (⋯ t))` for the word `i₁ i₂ …`. -/
def Term.autsWord (r : List I) (t : (L.withAuts I).Term α) : (L.withAuts I).Term α :=
  r.foldr (fun i s => func (autsSymbol i) ![s]) t

/-- The axiom `∀ x, σᵢ₁ (σᵢ₂ (⋯ x)) = σⱼ₁ (σⱼ₂ (⋯ x))` for two words `i₁ i₂ …` and `j₁ j₂ …`. -/
def autsRelation (r : List I × List I) : (L.withAuts I).Sentence :=
  Formula.iAlls (Fin 1) <|
    (Term.autsWord r.1 (var (Sum.inr 0) : (L.withAuts I).Term (Empty ⊕ Fin 1))).equal
      (Term.autsWord r.2 (var (Sum.inr 0)))

/-- The theory of all models of `T` with automorphisms `σᵢ`, for `i ∈ I`, that satisfy the set `R`
of relations. Its axioms are those of `T`, those of the theory `T_σ` with `σᵢ` in the place of `σ`,
for every `i`, and the relations. -/
def Theory.withAuts (T : L.Theory) (R : Set (List I × List I)) : (L.withAuts I).Theory :=
  LHom.sumInl.onTheory T ∪ (⋃ i, (autsHom i).onTheory T.withAut) ∪ autsRelation '' R

/-- The theory of all models of `T` with **commuting automorphisms** `σᵢ`, for `i ∈ I`. -/
def Theory.withCommAuts (T : L.Theory) (I : Type w) : (L.withAuts I).Theory :=
  T.withAuts (Set.range fun p : I × I => ([p.1, p.2], [p.2, p.1]))

/-- The theory of all models of `T` with an **action of the group** `G` by automorphisms. The
language has a function symbol for every element of `G`. -/
def Theory.withAction (T : L.Theory) (G : Type w) [Group G] : (L.withAuts G).Theory :=
  T.withAuts (Set.range fun p : G × G => ([p.1, p.2], [p.1 * p.2]))

section Models

variable {M : Type w'} [(L.withAuts I).Structure M]

variable (L) in
/-- The interpretation of the symbol `σᵢ` in a structure for `L ∪ {σᵢ | i ∈ I}`. -/
def autsFun (i : I) (x : M) : M := funMap (autsSymbol (L := L) i) ![x]

theorem Term.realize_autsWord (r : List I) (t : (L.withAuts I).Term α) (v : α → M) :
    (Term.autsWord r t).realize v = r.foldr (autsFun L) (t.realize v) := by
  induction r with
  | nil => rfl
  | cons i r ih =>
    rw [List.foldr_cons, ← ih]
    exact congrArg _ (funext fun j => by rw [Subsingleton.elim j 0]; rfl)

theorem realize_autsRelation (r : List I × List I) :
    M ⊨ (autsRelation r : (L.withAuts I).Sentence) ↔
      ∀ x : M, r.1.foldr (autsFun L) x = r.2.foldr (autsFun L) x := by
  simp only [Sentence.Realize, autsRelation, Formula.realize_iAlls, Formula.realize_equal,
    Term.realize_autsWord, Term.realize_var, Sum.elim_inr]
  exact ⟨fun h x => h fun _ => x, fun h x => h (x 0)⟩

variable [L.Structure M] [(LHom.sumInl : L →ᴸ L.withAuts I).IsExpansionOn M] {T : L.Theory}

/-- A structure is a model of the theory `T_σ` with `σᵢ` in the place of `σ` if and only if its
reduct to `L` is a model of `T` and its symbol `σᵢ` is interpreted by an automorphism of this
reduct. -/
theorem Theory.model_autsHom_withAut_iff (i : I) : M ⊨ (autsHom i).onTheory T.withAut ↔
    M ⊨ T ∧ ∃ σ : M ≃[L] M, ∀ x, autsFun L i x = σ x := by
  let _ : L.withAut.Structure M := (autsHom i).reduct M
  have : (LHom.sumInl : L →ᴸ L.withAut).IsExpansionOn M :=
    { map_onFunction := fun f x => LHom.map_onFunction (LHom.sumInl : L →ᴸ L.withAuts I) f x
      map_onRelation := fun r x => LHom.map_onRelation (LHom.sumInl : L →ᴸ L.withAuts I) r x }
  rw [LHom.onTheory_model, Theory.model_withAut_iff]
  rfl

/-- The models of `T.withAuts R` are the models of `T` with automorphisms `σᵢ` that satisfy the
relations in `R`. -/
theorem Theory.model_withAuts_iff {R : Set (List I × List I)} : M ⊨ T.withAuts R ↔
    M ⊨ T ∧ ∃ σ : I → (M ≃[L] M), (∀ i x, autsFun L i x = σ i x) ∧
      ∀ r ∈ R, ∀ x : M, r.1.foldr (fun i => σ i) x = r.2.foldr (fun i => σ i) x := by
  have key : M ⊨ T.withAuts R ↔ M ⊨ T ∧ (∀ i : I, M ⊨ (autsHom i).onTheory T.withAut) ∧
      ∀ r ∈ R, M ⊨ (autsRelation r : (L.withAuts I).Sentence) := by
    rw [Theory.withAuts, Theory.model_union_iff, Theory.model_union_iff, LHom.onTheory_model]
    simp only [Theory.model_iff, Set.mem_iUnion, forall_exists_index, Set.forall_mem_image,
      and_assoc]
    exact and_congr_right fun _ => and_congr_left fun _ => forall_comm
  rw [key]
  simp only [Theory.model_autsHom_withAut_iff, realize_autsRelation]
  refine and_congr_right fun hT => ⟨fun ⟨h, hR⟩ => ?_, fun ⟨σ, hσ, hR⟩ => ?_⟩
  · choose σ hσ using fun i => (h i).2
    have hσ' : (autsFun L : I → M → M) = fun i => ⇑(σ i) := funext₂ hσ
    exact ⟨σ, hσ, fun r hr x => by simpa only [hσ'] using hR r hr x⟩
  · have hσ' : (autsFun L : I → M → M) = fun i => ⇑(σ i) := funext₂ hσ
    exact ⟨fun i => ⟨hT, σ i, hσ i⟩, fun r hr x => by simpa only [hσ'] using hR r hr x⟩

/-- The models of `T.withCommAuts I` are the models of `T` with commuting automorphisms `σᵢ`. -/
theorem Theory.model_withCommAuts_iff : M ⊨ T.withCommAuts I ↔
    M ⊨ T ∧ ∃ σ : I → (M ≃[L] M), (∀ i x, autsFun L i x = σ i x) ∧
      ∀ i j x, σ i (σ j x) = σ j (σ i x) := by
  rw [Theory.withCommAuts, Theory.model_withAuts_iff]
  simp only [Set.forall_mem_range, Prod.forall, List.foldr_cons, List.foldr_nil]

/-- The models of `T.withAction G` are the models of `T` with an action of `G` by automorphisms. -/
theorem Theory.model_withAction_iff {G : Type w} [Group G] [(L.withAuts G).Structure M]
    [(LHom.sumInl : L →ᴸ L.withAuts G).IsExpansionOn M] : M ⊨ T.withAction G ↔
    M ⊨ T ∧ ∃ σ : G → (M ≃[L] M), (∀ g x, autsFun L g x = σ g x) ∧
      ∀ g h x, σ g (σ h x) = σ (g * h) x := by
  rw [Theory.withAction, Theory.model_withAuts_iff]
  simp only [Set.forall_mem_range, Prod.forall, List.foldr_cons, List.foldr_nil]

end Models

section OfEquiv

variable {M : Type w'} [L.Structure M] (σ : I → (M ≃[L] M))

/-- The structure `(M, (σᵢ)_{i ∈ I})` for a family of automorphisms `σᵢ` of `M`. -/
@[instance_reducible]
def withAutsStructure : (L.withAuts I).Structure M :=
  @sumStructure L (autsLanguage I) M _
    { funMap := fun | AutsFunction.aut i => fun x => σ i (x 0)
      RelMap := fun R => R.elim }

theorem withAutsStructure_isExpansionOn :
    letI := withAutsStructure σ
    (LHom.sumInl : L →ᴸ L.withAuts I).IsExpansionOn M :=
  let := withAutsStructure σ
  { map_onFunction := fun _ _ => rfl
    map_onRelation := fun _ _ => rfl }

theorem autsFun_withAutsStructure (i : I) (x : M) :
    letI := withAutsStructure σ
    autsFun L i x = σ i x := rfl

end OfEquiv

end FirstOrder.Language
