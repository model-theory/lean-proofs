module

public import TauCeti.ModelTheory.Algebra.Group.Basic
public import Formalized.P0128.GroupsProduct
import Formalized.Common.GroupFormula
import Formalized.P0128.GroupsOrder

/-!
# P0128: a central product with a finitely axiomatizable theory

Let `p` be an odd prime, and let `M` be a nonabelian group of order `p ^ 3` and exponent `p ^ 2`.
Let `M(ω)` and `M(n)` be the central products of countably infinitely many copies and of `n` copies
of `M`, amalgamated over the centre of `M`.

* `P0128.main_group`: the theory of `M(ω)` in the language of groups is axiomatized by one sentence.
  All models of this sentence are infinite, and all countable models are isomorphic to `M(ω)`. The
  language of groups has symbols for the element `1`, for the inverse and for the product.
* `P0128.not_isPseudofinite_centralPower`: so `M(ω)` is not pseudofinite, and it does not satisfy
  the limit theory of the groups `M(n)`.

The sentence says that the structure is a group with the property `P0128.PowerNotInner`. In
particular, it says that there is no element `a` with `x ^ p = [x, a]` for all `x`. There is such an
element in every group `M(n)` (`P0128.CentralPower.exists_pow_eq_commutator_iff`).

* `P0128.PowerNotInner.exists_axiom`: the same for every group with this property. The theory is
  complete by the test of Vaught, because all models are infinite and all countable models are
  isomorphic (`P0128.exists_axiom_of_sentence`).

That the theory is supersimple of SU-rank one and one-based is shown in
`Formalized.P0128.GroupsForking`.
-/

@[expose] public section

namespace P0128

open Subgroup FirstOrder
open scoped commutatorElement

attribute [local instance] TauCeti.Group.structureOfGroup

/-! ### The sentence -/

section Sentence

open FirstOrder.Group

variable {p : ℕ} [Fact p.Prime]

/-- The centre has `p` elements if and only if its elements are the entries of a tuple of `p`
different elements. -/
private theorem card_center_iff {G : Type*} [Group G] : Nat.card (center G) = p ↔
    ∃ c : Fin p → G, (∀ i j, c i = c j → i = j) ∧ ∀ y, y ∈ center G ↔ ∃ i, y = c i := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  constructor
  · intro h
    have : Finite (center G) := Nat.finite_of_card_ne_zero (h ▸ hp)
    let e := Finite.equivFinOfCardEq h
    refine ⟨fun i => e.symm i, fun i j hij => e.symm.injective (Subtype.ext hij), fun y =>
      ⟨fun hy => ⟨e ⟨y, hy⟩, by simp⟩, ?_⟩⟩
    rintro ⟨i, rfl⟩
    exact (e.symm i).2
  · rintro ⟨c, hc, h⟩
    refine (Nat.card_congr (Equiv.ofBijective (fun i => (⟨c i, (h _).2 ⟨i, rfl⟩⟩ : center G))
      ⟨fun i j hij => hc i j (congrArg Subtype.val hij), ?_⟩)).symm.trans (Nat.card_fin p)
    rintro ⟨y, hy⟩
    obtain ⟨i, rfl⟩ := (h y).1 hy
    exact ⟨i, rfl⟩

/-- The property `P0128.PowerNotInner` is expressed by a sentence in the language of groups. -/
theorem exists_sentence (p : ℕ) [Fact p.Prime] : ∃ θ : Language.group.Sentence,
    ∀ (G : Type) [Group G], G ⊨ θ ↔ PowerNotInner p G := by
  have hZ : IsFOSet.{0} fun (G : Type) [Group G] => (center G : Set G) :=
    (IsFO.forall_elem (P := fun G _ v g => Commute g (v ()))
      ((IsWord.var _).isFO_commute (.var _))).congr fun G _ v => mem_center_iff.symm
  have h₁ : IsFO.{0} fun (G : Type) [Group G] (_ : Empty → G) => Nat.card (center G) = p :=
    (IsFO.exists_tuple (β := Fin p) (P := fun G _ v => (∀ i j, v (.inr i) = v (.inr j) → i = j) ∧
      ∀ y, y ∈ center G ↔ ∃ i, y = v (.inr i)) (.and (.forall_finite fun i =>
        .forall_finite fun j => ((IsWord.var _).isFO_eq (.var _)).imp (.const _)) (IsFO.forall_elem
          (P := fun G _ v y => y ∈ center G ↔ ∃ i, y = v (Sum.inr i)) ((hZ.isFO_mem (.var _)).iff
            (.exists_finite fun i => (IsWord.var _).isFO_eq (.var (Sum.inl (Sum.inr i)))))))).congr
      fun G _ _ => card_center_iff.symm
  have h₂ : IsFO.{0} fun (G : Type) [Group G] (_ : Empty → G) => ∀ x : G, x ^ p ∈ center G :=
    IsFO.forall_elem (P := fun G _ _ x => x ^ p ∈ center G) (hZ.isFO_mem ((IsWord.var _).pow p))
  have h₃ : IsFO.{0} fun (G : Type) [Group G] (_ : Empty → G) => ∀ x y : G, ⁅x, y⁆ ∈ center G :=
    IsFO.forall_elem (P := fun G _ _ x => ∀ y : G, ⁅x, y⁆ ∈ center G) (IsFO.forall_elem
      (P := fun G _ v y => ⁅v (Sum.inr ()), y⁆ ∈ center G)
        (hZ.isFO_mem ((IsWord.var (Sum.inl (Sum.inr ()))).commutator (.var _))))
  have h₄ : IsFO.{0} fun (G : Type) [Group G] (_ : Empty → G) =>
      ∃ a : G, ∀ x : G, x ^ p = ⁅x, a⁆ :=
    IsFO.exists_elem (P := fun G _ _ a => ∀ x : G, x ^ p = ⁅x, a⁆) (IsFO.forall_elem
      (P := fun G _ v x => x ^ p = ⁅x, v (Sum.inr ())⁆) (((IsWord.var _).pow p).isFO_eq
        ((IsWord.var _).commutator (.var (Sum.inl (Sum.inr ()))))))
  obtain ⟨θ, hθ⟩ := h₁.and (h₂.and (h₃.and h₄.not))
  exact ⟨θ, fun G _ => (hθ G default).trans
    ⟨fun ⟨h, h', h'', h'''⟩ => ⟨h, h', h'', h'''⟩, fun h => ⟨h.1, h.2, h.3, h.4⟩⟩⟩

end Sentence

/-! ### The theory -/

open Language in
/-- The axioms of groups in one sentence: `(x y) z = x (y z)`, `1 x = x` and `x⁻¹ x = 1`. -/
def groupAxiom : Language.group.Sentence :=
  (∀' ∀' ∀' (((&0 * &1) * &2) =' (&0 * (&1 * &2)))) ⊓ (∀' ((1 * &0) =' &0)) ⊓
    ∀' (((&0)⁻¹ * &0) =' 1)

/-- A structure satisfies the sentence `P0128.groupAxiom` if and only if the axioms are true for the
operations that belong to the symbols. -/
theorem realize_groupAxiom (N : Type*) [One N] [Inv N] [Mul N] : N ⊨ groupAxiom ↔
    ((∀ x y z : N, x * y * z = x * (y * z)) ∧ ∀ x : N, 1 * x = x) ∧ ∀ x : N, x⁻¹ * x = 1 := by
  simp [groupAxiom, Language.Sentence.Realize, Language.Formula.Realize, Fin.snoc]

/-- Every structure that satisfies the axioms of groups is the structure of a group. -/
theorem exists_group (N : Type*) [σ : Language.group.Structure N] (hN : N ⊨ groupAxiom) :
    ∃ _ : Group N, TauCeti.Group.structureOfGroup N = σ := by
  let _ := TauCeti.Group.oneOfStructure N
  let _ := TauCeti.Group.invOfStructure N
  let _ := TauCeti.Group.mulOfStructure N
  have hσ : TauCeti.Group.structureOfGroup N = σ := TauCeti.Group.structureOfGroup_ofStructure N
  rw [← hσ, realize_groupAxiom] at hN
  exact ⟨Group.ofLeftAxioms hN.1.1 hN.1.2 hN.2, hσ⟩

/-- **The test of Vaught for one sentence.** Let `φ` be a sentence in a countable language. Suppose
that all models of `φ` are infinite and that any two countable models of `φ` are isomorphic. Let `G`
be a model of `φ`. Then a structure satisfies `φ` if and only if it satisfies the same sentences as
`G`. -/
theorem realize_iff_forall_of_countable_models {L : Language.{0, 0}} [Countable L.Symbols]
    {φ : L.Sentence} (h₁ : ∀ (N : Type) [L.Structure N], N ⊨ φ → Infinite N)
    (h₂ : ∀ (N N' : Type) [L.Structure N] [L.Structure N'] [Countable N] [Countable N'], N ⊨ φ →
      N' ⊨ φ → Nonempty (N ≃[L] N')) {G : Type} [L.Structure G] (hG : G ⊨ φ) (N : Type)
    [L.Structure N] : N ⊨ φ ↔ ∀ ψ : L.Sentence, N ⊨ ψ ↔ G ⊨ ψ := by
  let T : L.Theory := {φ}
  have hT (N : T.ModelType) : N ⊨ φ := Language.Theory.model_singleton_iff.1 N.is_model
  have hGT : G ⊨ T := Language.Theory.model_singleton_iff.2 hG
  have := h₁ G hG
  have hcomplete : T.IsComplete := by
    refine Cardinal.Categorical.isComplete Cardinal.aleph0.{0} T (fun N N' h h' => ?_) le_rfl
      (Cardinal.lift_le.2 (Cardinal.mk_le_aleph0 (α := L.Symbols)))
      (Language.Theory.Model.isSatisfiable G) fun N => h₁ N (hT N)
    have : Countable N := Cardinal.mk_le_aleph0_iff.1 h.le
    have : Countable N' := Cardinal.mk_le_aleph0_iff.1 h'.le
    exact h₂ N N' (hT N) (hT N')
  refine ⟨fun h ψ => ?_, fun h => (h φ).2 hG⟩
  have := h₁ N h
  have : N ⊨ T := Language.Theory.model_singleton_iff.2 h
  exact (hcomplete.realize_sentence_iff ψ N).trans (hcomplete.realize_sentence_iff ψ G).symm

/-- Let `Q` be a property of groups that is expressed by a sentence in the language of groups, and
let `G` be a group with this property. Then every structure that satisfies all sentences that are
true in `G` is the structure of a group with the property `Q`. -/
theorem exists_group_of_model {Q : ∀ (G : Type) [Group G], Prop}
    (hQ : ∃ θ : Language.group.Sentence, ∀ (G : Type) [Group G], G ⊨ θ ↔ Q G) {G : Type} [Group G]
    (hG : Q G) (N : Type) [σ : Language.group.Structure N]
    (hN : N ⊨ Language.group.completeTheory G) :
    ∃ _ : Group N, TauCeti.Group.structureOfGroup N = σ ∧ Q N := by
  obtain ⟨θ, hθ⟩ := hQ
  obtain ⟨g, rfl⟩ := exists_group N (hN.realize_of_mem groupAxiom
    ((realize_groupAxiom G).2 ⟨⟨mul_assoc, one_mul⟩, inv_mul_cancel⟩))
  exact ⟨g, rfl, (hθ N).1 (hN.realize_of_mem θ ((hθ G).2 hG))⟩

/-- **Classes of groups with one axiom.** Let `Q` be a property of groups that is expressed by a
sentence in the language of groups. Suppose that all groups with this property are infinite, and
that any two countable groups with this property are isomorphic. Then these groups are the models of
one sentence `φ` that axiomatizes a complete theory: if `G` is a group with the property `Q`, then a
structure satisfies `φ` if and only if it satisfies the same sentences as `G`. This is the test of
Vaught. -/
theorem exists_axiom_of_sentence {Q : ∀ (G : Type) [Group G], Prop}
    (hQ : ∃ θ : Language.group.Sentence, ∀ (G : Type) [Group G], G ⊨ θ ↔ Q G)
    (hQ₁ : ∀ (G : Type) [Group G], Q G → Infinite G)
    (hQ₂ : ∀ (G H : Type) [Group G] [Group H] [Countable G] [Countable H], Q G → Q H →
      Nonempty (G ≃* H)) {G : Type} [Group G] (hG : Q G) :
    ∃ φ : Language.group.Sentence,
      (∀ (H : Type) [Group H], H ⊨ φ ↔ Q H) ∧
      (∀ (N : Type) [Language.group.Structure N],
        N ⊨ φ ↔ ∀ ψ : Language.group.Sentence, N ⊨ ψ ↔ G ⊨ ψ) ∧
      (∀ (N : Type) [Language.group.Structure N], N ⊨ φ → Infinite N) ∧
      ∀ (N N' : Type) [Language.group.Structure N] [Language.group.Structure N'] [Countable N]
        [Countable N'], N ⊨ φ → N' ⊨ φ → Nonempty (N ≃[Language.group] N') := by
  obtain ⟨θ, hθ⟩ := hQ
  let φ := groupAxiom ⊓ θ
  have hφ (N : Type) [Language.group.Structure N] : N ⊨ φ ↔ N ⊨ groupAxiom ∧ N ⊨ θ :=
    Language.BoundedFormula.realize_inf
  have hN (N : Type) [σ : Language.group.Structure N] (hN : N ⊨ φ) :
      ∃ _ : Group N, TauCeti.Group.structureOfGroup N = σ ∧ Q N := by
    obtain ⟨g, rfl⟩ := exists_group N ((hφ N).1 hN).1
    exact ⟨g, rfl, (hθ N).1 ((hφ N).1 hN).2⟩
  have hH (H : Type) [Group H] : H ⊨ φ ↔ Q H := by
    rw [hφ, hθ]
    exact and_iff_right ((realize_groupAxiom H).2 ⟨⟨mul_assoc, one_mul⟩, inv_mul_cancel⟩)
  have hinf (N : Type) [Language.group.Structure N] (h : N ⊨ φ) : Infinite N := by
    obtain ⟨g, -, h⟩ := hN N h
    exact hQ₁ N h
  have hiso (N N' : Type) [Language.group.Structure N] [Language.group.Structure N'] [Countable N]
      [Countable N'] (h : N ⊨ φ) (h' : N' ⊨ φ) : Nonempty (N ≃[Language.group] N') := by
    obtain ⟨g, rfl, h₁⟩ := hN N h
    obtain ⟨g', rfl, h₂⟩ := hN N' h'
    obtain ⟨e⟩ := hQ₂ N N' h₁ h₂
    exact ⟨e.groupLanguageEquiv⟩
  have (n : ℕ) : Countable (Language.group.Functions n) :=
    ⟨fun _ => n, fun f g _ => by cases f <;> cases g <;> rfl⟩
  exact ⟨φ, hH, fun N _ => realize_iff_forall_of_countable_models hinf hiso ((hH G).2 hG) N, hinf,
    hiso⟩

variable {p : ℕ} [Fact p.Prime]

/-- **The theory of the groups `P0128.PowerNotInner`.** Let `p` be odd. The groups with this
property are the models of one sentence `φ` in the language of groups. This sentence axiomatizes a
complete theory, all its models are infinite, and any two countable models are isomorphic. -/
theorem PowerNotInner.exists_axiom (hp : p ≠ 2) {G : Type} [Group G] (hG : PowerNotInner p G) :
    ∃ φ : Language.group.Sentence,
      (∀ (H : Type) [Group H], H ⊨ φ ↔ PowerNotInner p H) ∧
      (∀ (N : Type) [Language.group.Structure N],
        N ⊨ φ ↔ ∀ ψ : Language.group.Sentence, N ⊨ ψ ↔ G ⊨ ψ) ∧
      (∀ (N : Type) [Language.group.Structure N], N ⊨ φ → Infinite N) ∧
      ∀ (N N' : Type) [Language.group.Structure N] [Language.group.Structure N'] [Countable N]
        [Countable N'], N ⊨ φ → N' ⊨ φ → Nonempty (N ≃[Language.group] N') :=
  exists_axiom_of_sentence (exists_sentence p) (fun _ _ h => h.infinite hp)
    (fun _ _ _ _ _ _ h h' => h.nonempty_mulEquiv hp h') hG

/-! ### The central product of infinitely many groups of order `p ^ 3` -/

/-- A group is *pseudofinite* if it is infinite and every first-order sentence that is true in it
has a finite model. The sentences are those in the language of groups. -/
def IsPseudofinite (G : Type*) [Group G] : Prop :=
  Infinite G ∧ ∀ ψ : Language.group.Sentence, G ⊨ ψ →
    ∃ (N : Type) (_ : Language.group.Structure N), Finite N ∧ N ⊨ ψ

/-- Let `G(n; K)` be the central product of `n` copies of `G`, amalgamated over `K`. The *limit
theory* of these groups consists of all sentences in the language of groups that are true in
`G(n; K)` for all but finitely many `n`. So the groups `G(n; K)` with small `n` do not matter. (Here
`G(0; K)` is the trivial group, and `G(1; K)` is `G`.) -/
def limitTheory {G : Type*} [Group G] (K : Subgroup G) (hK : K ≤ center G) :
    Language.group.Theory :=
  {ψ | ∀ᶠ n in Filter.atTop, CentralPower (Fin n) K hK ⊨ ψ}

section Order

variable {M : Type} [Group M] (hp : p ≠ 2) (hM : Nat.card M = p ^ 3)
  (hexp : Monoid.exponent M = p ^ 2) (hne : ∃ x y : M, x * y ≠ y * x)

include hp hM hexp hne

/-- The central product of infinitely many copies of `M` has the property
`P0128.PowerNotInner`. -/
theorem powerNotInner_centralPower (I : Type*) [Infinite I] :
    PowerNotInner p (CentralPower I (center M) le_rfl) := by
  obtain ⟨h₁, h₂, h₃⟩ := center_of_card_eq_cube hM hne
  have : Finite M := Nat.finite_of_card_ne_zero (hM ▸ pow_ne_zero 3 (Fact.out : p.Prime).ne_zero)
  exact CentralPower.powerNotInner h₁ h₂ h₃ hp ((exponent_eq_sq_iff hM hne).1 hexp)

/-- **Theorem.** Let `p` be an odd prime, and let `M` be a nonabelian group of order `p ^ 3` and
exponent `p ^ 2`. Let `M(ω)` be the central product of countably infinitely many copies of `M`,
amalgamated over the centre of `M`. There is a sentence `φ` in the language of groups with the
following properties.

1. The theory of `M(ω)` is axiomatized by `φ`: a structure satisfies `φ` if and only if it satisfies
   the same sentences as `M(ω)`. So the theory of `M(ω)` is finitely axiomatizable.
2. All models of `φ` are infinite.
3. Every countable model of `φ` is isomorphic to `M(ω)`. So the theory is countably categorical.

The structures and models here are arbitrary structures for the language of groups. It is not
assumed that they are groups. They are not empty, because the language has a symbol for `1`. -/
theorem main_group : ∃ φ : Language.group.Sentence,
    -- 1.
    (∀ (N : Type) [Language.group.Structure N], N ⊨ φ ↔
      ∀ ψ : Language.group.Sentence, N ⊨ ψ ↔ CentralPower ℕ (center M) le_rfl ⊨ ψ) ∧
    -- 2.
    (∀ (N : Type) [Language.group.Structure N], N ⊨ φ → Infinite N) ∧
    -- 3.
    ∀ (N : Type) [Language.group.Structure N] [Countable N], N ⊨ φ →
      Nonempty (N ≃[Language.group] CentralPower ℕ (center M) le_rfl) := by
  have hω := powerNotInner_centralPower hp hM hexp hne ℕ
  have : Finite M := Nat.finite_of_card_ne_zero (hM ▸ pow_ne_zero 3 (Fact.out : p.Prime).ne_zero)
  obtain ⟨φ, h₁, h₂, h₃, h₄⟩ := hω.exists_axiom hp
  exact ⟨φ, h₂, h₃, fun N _ _ hN => h₄ N _ hN ((h₁ _).2 hω)⟩

/-- **Theorem.** The central product `M(ω)` is not pseudofinite, and it does not satisfy the limit
theory of the central products `M(n)` of `n` copies of `M`. The reason for both is that the sentence
`φ` of `P0128.main_group` is true in `M(ω)` and false in every finite group. -/
theorem not_isPseudofinite_centralPower : ¬ IsPseudofinite (CentralPower ℕ (center M) le_rfl) ∧
    ¬ CentralPower ℕ (center M) le_rfl ⊨ limitTheory (center M) le_rfl := by
  obtain ⟨φ, h₁, h₂, -⟩ := main_group hp hM hexp hne
  have : Finite M := Nat.finite_of_card_ne_zero (hM ▸ pow_ne_zero 3 (Fact.out : p.Prime).ne_zero)
  have hφ : CentralPower ℕ (center M) le_rfl ⊨ φ := (h₁ _).2 fun _ => Iff.rfl
  refine ⟨fun ⟨_, h⟩ => ?_, fun h => ?_⟩
  · obtain ⟨N, _, hN, hN'⟩ := h φ hφ
    exact not_finite_iff_infinite.2 (h₂ N hN') hN
  · refine (h.realize_of_mem φ.not (.of_forall fun n hn => ?_)) hφ
    exact not_finite_iff_infinite.2 (h₂ _ hn) inferInstance

end Order

end P0128
