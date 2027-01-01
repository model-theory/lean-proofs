module

public import Formalized.P0128.Baudisch
public import Mathlib.ModelTheory.LanguageMap

/-!
# P0128: Baudisch's groups with names for the constants

Let `p` be an odd prime and let `n ≥ 2`. The file `Formalized.P0128.Baudisch` treats Baudisch's
group `D(n)` as a structure for the language of groups. In the paper of A. Baudisch the language has
also `n` constant symbols, for the elements `c₁, …, cₙ`. This is the language
`Language.group[[Fin n]]`.

* `P0128.main_baudisch_constants`: **the theory of `D(n)` in the language with the constants is
  axiomatized by one sentence**, too. All models of this sentence are infinite, and all countable
  models are isomorphic to `D(n)`, by isomorphisms that preserve the constants.
* `P0128.exists_axiom_of_formula`: the same for every class of groups with constants that is defined
  by one formula, if all groups in the class are infinite and any two countable groups in the class
  are isomorphic, by an isomorphism that preserves the constants.

The sentence consists of the axioms of groups and of the formula `P0128.IsGeneric.exists_formula`
for the constants.
-/

@[expose] public section

namespace P0128

open FirstOrder

attribute [local instance] TauCeti.Group.structureOfGroup

/-- The group `G` with the elements `c₁, …, cₙ` as a structure for the language of groups with `n`
new constant symbols. -/
@[instance_reducible] def constantsStructure {n : ℕ} {G : Type*} [Group G] (c : Fin n → G) :
    (Language.group[[Fin n]]).Structure G :=
  @Language.withConstantsStructure Language.group G _ (Fin n) (Language.constantsOn.structure c)

/-- Every structure for the language of groups with `n` constants that satisfies the axioms of
groups is the structure of a group with `n` elements as constants. -/
theorem exists_group_constants {n : ℕ} (N : Type*) [σ : (Language.group[[Fin n]]).Structure N]
    (hN : N ⊨ (Language.group.lhomWithConstants (Fin n)).onSentence groupAxiom) :
    ∃ (_ : Group N) (c : Fin n → N), constantsStructure c = σ := by
  let τ : Language.group.Structure N := (Language.group.lhomWithConstants (Fin n)).reduct N
  have := Language.LHom.isExpansionOn_reduct (Language.group.lhomWithConstants (Fin n)) N
  rw [Language.LHom.realize_onSentence] at hN
  obtain ⟨g, hg⟩ := exists_group N hN
  refine ⟨g, fun i => Language.Structure.funMap (L := Language.group[[Fin n]]) (n := 0)
    (Sum.inr i) ![], ?_⟩
  refine Language.Structure.ext (funext fun k => funext fun s => funext fun x => ?_)
    (funext fun k => funext fun r => isEmptyElim r)
  rcases s with s | s
  · exact congrArg (fun ν : Language.group.Structure N => @Language.Structure.funMap _ N ν _ s x) hg
  · cases k with
    | zero =>
      exact congrArg (Language.Structure.funMap (L := Language.group[[Fin n]]) (Sum.inr s))
        (Subsingleton.elim ![] x)
    | succ k => exact isEmptyElim s

/-- The language of groups with finitely many new constant symbols is countable. -/
instance countable_functions (n : ℕ) :
    Countable (Σ l, (Language.group[[Fin n]]).Functions l) := by
  have (k : ℕ) : Countable (Language.group.Functions k) :=
    ⟨fun _ => k, fun f g _ => by cases f <;> cases g <;> rfl⟩
  have (k : ℕ) : Countable ((Language.constantsOn (Fin n)).Functions k) := by
    cases k
    exacts [inferInstanceAs (Countable (Fin n)), inferInstanceAs (Countable PEmpty)]
  have (k : ℕ) : Countable ((Language.group[[Fin n]]).Functions k) :=
    inferInstanceAs (Countable (_ ⊕ _))
  infer_instance

/-- **Classes of groups with constants that have one axiom.** Let `Q` be a property of groups with
elements `c₁, …, cₙ`, and suppose that `Q` is expressed by a formula with `n` free variables in the
language of groups. Suppose that all groups with this property are infinite, and that any two
countable groups with this property are isomorphic, by an isomorphism that maps the first tuple of
elements to the second one. Let `G` be a group with the property `Q`. Then there is one sentence `φ`
in the language of groups with `n` constants that axiomatizes the theory of `G` with these
constants: a structure satisfies `φ` if and only if it satisfies the same sentences as `G`. This is
the version of `P0128.exists_axiom_of_sentence` for the language with constants. -/
theorem exists_axiom_of_formula {n : ℕ} {Q : ∀ (G : Type) [Group G], (Fin n → G) → Prop}
    (hQ : ∃ θ : Language.group.Formula (Fin n),
      ∀ (G : Type) [Group G] (v : Fin n → G), θ.Realize v ↔ Q G v)
    (hQ₁ : ∀ (G : Type) [Group G] (v : Fin n → G), Q G v → Infinite G)
    (hQ₂ : ∀ (G H : Type) [Group G] [Group H] [Countable G] [Countable H] (v : Fin n → G)
      (w : Fin n → H), Q G v → Q H w → ∃ e : G ≃* H, ∀ i, e (v i) = w i)
    {G : Type} [Group G] {c : Fin n → G} (hG : Q G c) :
    letI := constantsStructure c
    ∃ φ : (Language.group[[Fin n]]).Sentence, G ⊨ φ ∧
      (∀ (N : Type) [(Language.group[[Fin n]]).Structure N],
        N ⊨ φ ↔ ∀ ψ : (Language.group[[Fin n]]).Sentence, N ⊨ ψ ↔ G ⊨ ψ) ∧
      (∀ (N : Type) [(Language.group[[Fin n]]).Structure N], N ⊨ φ → Infinite N) ∧
      ∀ (N N' : Type) [(Language.group[[Fin n]]).Structure N]
        [(Language.group[[Fin n]]).Structure N'] [Countable N] [Countable N'], N ⊨ φ → N' ⊨ φ →
          Nonempty (N ≃[Language.group[[Fin n]]] N') := by
  obtain ⟨θ, hθ⟩ := hQ
  let φ : (Language.group[[Fin n]]).Sentence :=
    (Language.group.lhomWithConstants (Fin n)).onSentence groupAxiom ⊓
      Language.Formula.equivSentence θ
  -- a structure satisfies `φ` if and only if it is a group with constants that satisfy `Q`
  have hφ (N : Type) [(Language.group[[Fin n]]).Structure N] : N ⊨ φ ↔
      N ⊨ (Language.group.lhomWithConstants (Fin n)).onSentence groupAxiom ∧
        N ⊨ Language.Formula.equivSentence θ := Language.BoundedFormula.realize_inf
  have hθ' {H : Type} [Group H] (v : Fin n → H) : @Language.Sentence.Realize _ H
      (constantsStructure v) (Language.Formula.equivSentence θ) ↔ Q H v := by
    rw [← hθ, ← Language.Formula.realize_equivSentence_symm H, Equiv.symm_apply_apply]
  have hN (N : Type) [σ : (Language.group[[Fin n]]).Structure N] (hN : N ⊨ φ) :
      ∃ (_ : Group N) (v : Fin n → N), constantsStructure v = σ ∧ Q N v := by
    have hN := (hφ N).1 hN
    obtain ⟨g, v, rfl⟩ := exists_group_constants N hN.1
    exact ⟨g, v, rfl, (hθ' v).1 hN.2⟩
  let _ := constantsStructure c
  have hGφ : G ⊨ φ := by
    refine (hφ G).2 ⟨?_, (hθ' c).2 hG⟩
    rw [Language.LHom.realize_onSentence]
    exact (realize_groupAxiom G).2 ⟨⟨mul_assoc, one_mul⟩, inv_mul_cancel⟩
  have hinf (N : Type) [(Language.group[[Fin n]]).Structure N] (h : N ⊨ φ) : Infinite N := by
    obtain ⟨g, v, -, h⟩ := hN N h
    exact hQ₁ N v h
  have hiso (N N' : Type) [(Language.group[[Fin n]]).Structure N]
      [(Language.group[[Fin n]]).Structure N'] [Countable N] [Countable N'] (h : N ⊨ φ)
      (h' : N' ⊨ φ) : Nonempty (N ≃[Language.group[[Fin n]]] N') := by
    obtain ⟨g, v, rfl, h₁⟩ := hN N h
    obtain ⟨g', v', rfl, h₂⟩ := hN N' h'
    obtain ⟨e, he⟩ := hQ₂ N N' v v' h₁ h₂
    exact ⟨e.coeffGroupLanguageEquiv v v' he⟩
  exact ⟨φ, hGφ, realize_iff_forall_of_countable_models hinf hiso hGφ, hinf, hiso⟩

variable {p n : ℕ} [Fact p.Prime] {D : Type} [Group D] {c : Fin n → D}

/-- **Theorem.** Let `p` be an odd prime and let `n ≥ 2`. Let `D` be Baudisch's group `D(n)` with
the constants `c₁, …, cₙ` (`P0128.IsBaudischGroup`). There is a sentence `φ` in the language of
groups with `n` constant symbols that has the following properties.

1. The theory of `D` with its constants is axiomatized by `φ`: a structure satisfies `φ` if and only
   if it satisfies the same sentences as `D`. So this theory is finitely axiomatizable.
2. All models of `φ` are infinite.
3. Every countable model of `φ` is isomorphic to `D`. The isomorphism preserves the constants. -/
theorem main_baudisch_constants (hp : p ≠ 2) (hn : 2 ≤ n) (h : IsBaudischGroup p c) :
    letI := constantsStructure c
    ∃ φ : (Language.group[[Fin n]]).Sentence,
      -- 1.
      (∀ (N : Type) [(Language.group[[Fin n]]).Structure N],
        N ⊨ φ ↔ ∀ ψ : (Language.group[[Fin n]]).Sentence, N ⊨ ψ ↔ D ⊨ ψ) ∧
      -- 2.
      (∀ (N : Type) [(Language.group[[Fin n]]).Structure N], N ⊨ φ → Infinite N) ∧
      -- 3.
      ∀ (N : Type) [(Language.group[[Fin n]]).Structure N] [Countable N], N ⊨ φ →
        Nonempty (N ≃[Language.group[[Fin n]]] D) := by
  have := h.countable
  let _ := constantsStructure c
  obtain ⟨φ, h₁, h₂, h₃, h₄⟩ := exists_axiom_of_formula
    (Q := fun G _ v => ∃ k : (Fin n → ZMod p) → G, IsGeneric p k ∧ ∀ i, k (Pi.single i 1) = v i)
    (IsGeneric.exists_formula p n) (fun _ _ _ ⟨_, hk, _⟩ => hk.infinite hp hn)
    (fun _ _ _ _ _ _ _ _ ⟨_, hk, hv⟩ ⟨_, hk', hw⟩ => (hk.exists_mulEquiv hp hn hk').imp
      fun _ he i => by rw [← hv, he, hw]) (h.exists_isGeneric hp)
  exact ⟨φ, h₂, h₃, fun N _ _ hN => h₄ N D hN h₁⟩

end P0128
