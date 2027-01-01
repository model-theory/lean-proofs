module

public import Formalized.Common.Compactness
public import Formalized.P0077.Defs
public import Formalized.P0077.Directed
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# P0077: the theory is not a reduct of a VC-minimal theory

Let `T` be a theory in any language, and suppose that in every model of `T` two relations `E₁` and
`E₂` and sets `P₀, P₁, …` are given by formulas without parameters that do not depend on the model,
and that they have the properties `P0077.IsMarked`. Then `T` is not VC-minimal
(`P0077.not_isVCMinimal_of_isMarked`). In particular, this holds if they are given by symbols of the
language of `T` (`P0077.not_isVCMinimal`), for example if the reduct of `T` to the language of
`P0077.theory` is this theory.

Suppose that `T` is VC-minimal, and let `Φ` be a family of formulas as in the definition. We say
that instances `ψⱼ(M; cⱼ)` of finitely many formulas `ψⱼ` in `Φ` *represent* a subset of a model `M`
if it is a union of their atoms (`P0077.Represents`). The proof has the following steps.

* `P0077.exists_uniform_representation`: every definable set is represented by finitely many
  instances of formulas in `Φ`. By compactness there are finitely many formulas `ψⱼ` in `Φ` such
  that in all models every `E₁`-class is represented by instances of the formulas `ψⱼ`. The same is
  true for the `E₂`-classes.
* `P0077.exists_forall_represents`: in a model `M`, the set `Pᵢ` is a Boolean combination of
  finitely many instances of formulas in `Φ`. By the results of `Formalized.P0077.Directed` they cut
  atoms in the representations of finitely many `E₂`-classes only. So for all other `E₂`-classes
  `B`, the set `Pᵢ ∩ B` is a union of atoms of every representation of `B`.
* `P0077.theta`: the set `Θₐ` consists of all elements for which every representation of the
  `E₂`-class has a union of atoms with exactly `a + 1` elements inside the class. These sets are
  definable (`P0077.uniformlyDefinable_theta`), every element lies in boundedly many of them
  (`P0077.card_le_of_mem_theta`), and `Θₐ` has an element in `Pᵢ` if `a ≤ i`
  (`P0077.exists_mem_P_mem_theta`).
* If `m` is large, then the sets `Θₐ` with `a < m` are Boolean combinations of finitely many
  instances of formulas in `Φ`. Again, these instances cut atoms in the representations of finitely
  many `E₁`-classes only. So there is an `i ≥ m` such that every atom in the representation of the
  `E₁`-class of `Pᵢ` that lies in this class is contained in `Θₐ` or disjoint from it, for all
  `a < m`. The class has an element in each of these sets `Θₐ`. But it consists of boundedly many
  atoms, and each of them is contained in boundedly many of the sets. This is a contradiction.

No monster model is needed: compactness is used in the first step only, and the other steps take
place in one arbitrary model.
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Language.Theory

universe u v w

namespace P0077

/-! ### Representations by instances of finitely many formulas -/

section Represents

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {J : Type*}

/-- The family of all instances of formulas in `Φ`. -/
def instances (Φ : Set (Σ n : ℕ, L.Formula (Fin 1 ⊕ Fin n))) (M : Type w) [L.Structure M] :
    Set (Set M) :=
  {A | ∃ φ ∈ Φ, ∃ b : Fin φ.1 → M, A = φ.2.unarySet b}

/-- The instance `ψ j (M; c)`. Every formula `ψ j (x; y)` has a tuple `y` of variables for the
parameters of its own. So the parameters `c` for all the formulas together are indexed by the pairs
of an index `j` and one of these variables. -/
def instanceAt (ψ : J → Σ n : ℕ, L.Formula (Fin 1 ⊕ Fin n)) (c : (Σ j, Fin (ψ j).1) → M) (j : J) :
    Set M :=
  (ψ j).2.unarySet fun i => c ⟨j, i⟩

/-- The instances of the formulas `ψ j` with the parameters `c` *represent* the set `B` if `B` is a
union of atoms of these instances. -/
def Represents (ψ : J → Σ n : ℕ, L.Formula (Fin 1 ⊕ Fin n)) (c : (Σ j, Fin (ψ j).1) → M)
    (B : Set M) : Prop :=
  IsUnionOfAtoms (Set.range (instanceAt ψ c)) B

theorem instanceAt_mem_instances {Φ : Set (Σ n : ℕ, L.Formula (Fin 1 ⊕ Fin n))}
    {ψ : J → Σ n : ℕ, L.Formula (Fin 1 ⊕ Fin n)} (hψ : ∀ j, ψ j ∈ Φ)
    (c : (Σ j, Fin (ψ j).1) → M) (j : J) : instanceAt ψ c j ∈ instances Φ M :=
  ⟨ψ j, hψ j, _, rfl⟩

/-- Every Boolean combination of instances of formulas in `Φ` is represented by instances of
finitely many formulas in `Φ`. -/
theorem exists_represents {Φ : Set (Σ n : ℕ, L.Formula (Fin 1 ⊕ Fin n))} {D : Set M}
    (hD : D ∈ BooleanSubalgebra.closure (instances Φ M)) :
    ∃ (s : Σ n : ℕ, Fin n → Φ) (c : (Σ j, Fin (s.2 j).1.1) → M),
      Represents (fun j => (s.2 j).1) c D := by
  obtain ⟨𝓛, h𝓛, hD⟩ := exists_isUnionOfAtoms_of_mem_closure hD
  have h : ∀ j : Fin 𝓛.card, ∃ (φ : Φ) (b : Fin φ.1.1 → M),
      (𝓛.equivFin.symm j : Set M) = φ.1.2.unarySet b := fun j => by
    obtain ⟨φ, hφ, b, hb⟩ := h𝓛 (𝓛.equivFin.symm j).2
    exact ⟨⟨φ, hφ⟩, b, hb⟩
  choose ψ b hb using h
  refine ⟨⟨_, ψ⟩, fun p => b p.1 p.2, hD.mono fun A hA => ⟨𝓛.equivFin ⟨A, hA⟩, ?_⟩⟩
  refine (hb (𝓛.equivFin ⟨A, hA⟩)).symm.trans ?_
  rw [Equiv.symm_apply_apply]

end Represents

/-! ### Uniform representations -/

section Uniform

variable {L : Language.{u, v}} {T : L.Theory}

/-- Membership in an instance of a formula is uniformly definable. -/
theorem uniformlyDefinable_mem_unarySet {α : Type*} {n : ℕ} (φ : L.Formula (Fin 1 ⊕ Fin n))
    (x : α) (y : Fin n → α) :
    T.UniformlyDefinable fun (_M : ModelType.{u, v, w} T) v =>
      v x ∈ φ.unarySet fun i => v (y i) := by
  refine ((UniformlyDefinable.of_formula T φ).relabel (Sum.elim (fun _ => x) y)).congr
    fun M v => ?_
  rw [Formula.mem_unarySet, Sum.comp_elim]
  refine iff_of_eq (congrArg (fun a => φ.Realize (Sum.elim a _)) (funext fun i => ?_))
  simp

/-- It is uniformly definable that instances of finitely many given formulas represent a uniformly
definable set. -/
theorem uniformlyDefinable_represents {α J : Type*} [Finite J]
    (ψ : J → Σ n : ℕ, L.Formula (Fin 1 ⊕ Fin n)) (c : (Σ j, Fin (ψ j).1) → α)
    {B : ∀ M : ModelType.{u, v, w} T, (α → M) → Set M}
    (hB : T.UniformlyDefinable fun M (v : α ⊕ Unit → M) =>
      v (Sum.inr ()) ∈ B M (v ∘ Sum.inl)) :
    T.UniformlyDefinable fun M v => Represents ψ (fun p => v (c p)) (B M v) := by
  have key : T.UniformlyDefinable fun (M : ModelType.{u, v, w} T) v => ∀ x y : M,
      (∀ j, x ∈ instanceAt ψ (fun p => v (c p)) j ↔ y ∈ instanceAt ψ (fun p => v (c p)) j) →
        x ∈ B M v → y ∈ B M v := by
    refine .forall_elem (.forall_elem (.imp (.forall_finite fun j => ?_) (.imp ?_ ?_)))
    · exact (uniformlyDefinable_mem_unarySet (ψ j).2 (Sum.inl (Sum.inr ()))
        fun i => Sum.inl (Sum.inl (c ⟨j, i⟩))).iff
          (uniformlyDefinable_mem_unarySet (ψ j).2 (Sum.inr ())
            fun i => Sum.inl (Sum.inl (c ⟨j, i⟩)))
    · exact hB.relabel Sum.inl
    · exact hB.relabel (Sum.map Sum.inl id)
  refine key.congr fun M v => ?_
  simp only [Represents, IsUnionOfAtoms, sameAtom_range]

/-- A uniformly definable set is definable with parameters. -/
theorem definable₁_of_uniformlyDefinable {α : Type*}
    {B : ∀ M : ModelType.{u, v, w} T, (α → M) → Set M}
    (hB : T.UniformlyDefinable fun M (v : α ⊕ Unit → M) => v (Sum.inr ()) ∈ B M (v ∘ Sum.inl))
    (M : ModelType.{u, v, w} T) (v : α → M) : (Set.univ : Set M).Definable₁ L (B M v) := by
  obtain ⟨φ, hφ⟩ := hB
  rw [Set.Definable₁, Set.definable_iff_exists_formula_sum]
  let g : α ⊕ Unit → (Set.univ : Set M) ⊕ Fin 1 :=
    Sum.elim (fun a => Sum.inl ⟨v a, Set.mem_univ _⟩) fun _ => Sum.inr 0
  exact ⟨φ.relabel g, Set.ext fun x =>
    (hφ M (Sum.elim Subtype.val x ∘ g)).symm.trans Formula.realize_relabel.symm⟩

/-- Suppose that in all models of `T`, every definable set in one variable is a Boolean combination
of instances of formulas in `Φ`. Let `B M v` be sets that are uniformly definable from the tuples
`v` in the models `M` of `T`. Then there are finitely many formulas `ψ j` in `Φ` such that all the
sets `B M v` are represented by instances of the formulas `ψ j`. -/
theorem exists_uniform_representation {Φ : Set (Σ n : ℕ, L.Formula (Fin 1 ⊕ Fin n))}
    (hΦ : ∀ (M : ModelType.{u, v, max u v} T) (D : Set M), (Set.univ : Set M).Definable₁ L D →
      D ∈ BooleanSubalgebra.closure (instances Φ M))
    {α : Type} {B : ∀ M : ModelType.{u, v, max u v} T, (α → M) → Set M}
    (hB : T.UniformlyDefinable fun M (v : α ⊕ Unit → M) =>
      v (Sum.inr ()) ∈ B M (v ∘ Sum.inl)) :
    ∃ (J : Type (max u v)) (_ : Finite J) (ψ : J → Σ n : ℕ, L.Formula (Fin 1 ⊕ Fin n)),
      (∀ j, ψ j ∈ Φ) ∧ ∀ M v, ∃ c, Represents ψ c (B M v) := by
  classical
  -- For a fixed finite sequence `s` of formulas in `Φ`, it is expressed by a formula that instances
  -- of the formulas in `s` represent the set `B M v`.
  have hdef : ∀ s : Σ n : ℕ, Fin n → Φ, T.UniformlyDefinable
      fun (M : ModelType.{u, v, max u v} T) v => ∃ c : (Σ j, Fin (s.2 j).1.1) → M,
        Represents (fun j => (s.2 j).1) c (B M v) := fun s =>
    .exists_tuple (P := fun M v =>
        Represents (fun j => (s.2 j).1) (v ∘ Sum.inr) (B M (v ∘ Sum.inl)))
      (uniformlyDefinable_represents (fun j => (s.2 j).1) Sum.inr
        (B := fun M v => B M (v ∘ Sum.inl)) (hB.relabel (Sum.map Sum.inl id)))
  -- By compactness, a finite set `S` of sequences suffices. We join all of them to one family.
  obtain ⟨S, hS⟩ := UniformlyDefinable.exists_finset hdef fun M v =>
    exists_represents (hΦ M _ (definable₁_of_uniformlyDefinable hB M v))
  refine ⟨Σ s : S, Fin s.1.1, inferInstance, fun j => (j.1.1.2 j.2).1, fun j => (j.1.1.2 j.2).2,
    fun M v => ?_⟩
  obtain ⟨s, hs, c, hc⟩ := hS M v
  -- The parameters for the formulas of the other sequences do not matter.
  let C : ∀ s : S, (Σ j, Fin (s.1.2 j).1.1) → M :=
    Function.update (fun _ _ => Classical.arbitrary M) ⟨s, hs⟩ c
  have hC : C ⟨s, hs⟩ = c := Function.update_self _ _ _
  refine ⟨fun p => C p.1.1 ⟨p.1.2, p.2⟩, IsUnionOfAtoms.mono hc ?_⟩
  rintro _ ⟨j, rfl⟩
  exact ⟨⟨⟨s, hs⟩, j⟩, congrArg (fun c => instanceAt (fun j => (s.2 j).1) c j) hC⟩

end Uniform

/-! ### Reading off the number of marked elements -/

/-- A set has `n + 1` elements if and only if it is the range of an injective sequence of length
`n + 1`. -/
theorem ncard_eq_succ_iff {X : Type*} {S : Set X} {n : ℕ} :
    S.ncard = n + 1 ↔ ∃ w : Fin (n + 1) → X, Function.Injective w ∧ Set.range w = S := by
  constructor
  · intro h
    have : Finite S := Set.finite_of_ncard_ne_zero (by omega)
    let e : S ≃ Fin (n + 1) := Finite.equivFinOfCardEq (by rw [Nat.card_coe_set_eq, h])
    refine ⟨Subtype.val ∘ e.symm, Subtype.val_injective.comp e.symm.injective, ?_⟩
    rw [Set.range_comp, e.symm.surjective.range_eq, Set.image_univ, Subtype.range_coe]
  · rintro ⟨w, hw, rfl⟩
    rw [Set.ncard_range_of_injective hw, Nat.card_fin]

section Theta

variable {L : Language.{u, v}} {J : Type*} (ψ : J → Σ n : ℕ, L.Formula (Fin 1 ⊕ Fin n))

/-- The set `Θₐ` of all elements `z` with the following property: whenever instances of the formulas
`ψ j` represent the `E₂`-class of `z`, some union of atoms of these instances is contained in this
class and has exactly `a + 1` elements. -/
def theta (N : Type w) [L.Structure N] [lang.Structure N] (a : ℕ) : Set N :=
  {z | ∀ c : (Σ j, Fin (ψ j).1) → N, Represents ψ c {x | E₂ N z x} →
    ∃ S ⊆ {x | E₂ N z x}, Represents ψ c S ∧ S.ncard = a + 1}

/-- The sets `Θₐ` are uniformly definable without parameters. -/
theorem uniformlyDefinable_theta {T : L.Theory} [∀ M : ModelType.{u, v, w} T, lang.Structure M]
    [Finite J] (hE₂ : T.UniformlyDefinable fun (M : ModelType.{u, v, w} T) (v : Fin 2 → M) =>
      E₂ M (v 0) (v 1)) (a : ℕ) {α : Type*} (z : α) :
    T.UniformlyDefinable fun (M : ModelType.{u, v, w} T) (v : α → M) => v z ∈ theta ψ M a := by
  have h : T.UniformlyDefinable fun (M : ModelType.{u, v, w} T)
      (v : α ⊕ (Σ j, Fin (ψ j).1) → M) =>
      Represents ψ (fun p => v (Sum.inr p)) {x | E₂ M (v (Sum.inl z)) x} →
        ∃ w : Fin (a + 1) → M, (∀ k l, w k = w l → k = l) ∧ (∀ k, E₂ M (v (Sum.inl z)) (w k)) ∧
          Represents ψ (fun p => v (Sum.inr p)) (Set.range w) := by
    refine .imp ?_ (.exists_tuple (P := fun M v => (∀ k l, v (Sum.inr k) = v (Sum.inr l) → k = l) ∧
      (∀ k, E₂ M (v (Sum.inl (Sum.inl z))) (v (Sum.inr k))) ∧
        Represents ψ (fun p => v (Sum.inl (Sum.inr p))) (Set.range fun k => v (Sum.inr k)))
          (.and ?_ (.and ?_ ?_)))
    · exact uniformlyDefinable_represents ψ Sum.inr (B := fun M v => {x | E₂ M (v (Sum.inl z)) x})
        (hE₂.relabel ![Sum.inl (Sum.inl z), Sum.inr ()])
    · exact .forall_finite fun k => .forall_finite fun l =>
        .imp (.term_eq T (.var (Sum.inr k)) (.var (Sum.inr l))) (.const T _)
    · exact .forall_finite fun k => hE₂.relabel ![Sum.inl (Sum.inl z), Sum.inr k]
    · exact uniformlyDefinable_represents ψ (fun p => Sum.inl (Sum.inr p))
        (B := fun M v => Set.range fun k => v (Sum.inr k))
        (.exists_finite fun k => .term_eq T (.var (Sum.inl (Sum.inr k))) (.var (Sum.inr ())))
  refine (UniformlyDefinable.forall_tuple h).congr fun M v => forall_congr' fun c =>
    imp_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨w, hw, hw', hw''⟩
    exact ⟨Set.range w, Set.range_subset_iff.2 hw', hw'',
      ncard_eq_succ_iff.2 ⟨w, fun k l h => hw k l h, rfl⟩⟩
  · rintro ⟨S, hS, hS', hcard⟩
    obtain ⟨w, hw, rfl⟩ := ncard_eq_succ_iff.1 hcard
    exact ⟨w, fun k l h => hw h, Set.range_subset_iff.1 hS, hS'⟩

variable {ψ} {N : Type w} [L.Structure N] [lang.Structure N] [Finite J]

/-- Every element whose `E₂`-class is represented by instances of the formulas `ψ j` lies in at most
`2 ^ 2 ^ |J|` of the sets `Θₐ`. -/
theorem card_le_of_mem_theta {z : N} {c : (Σ j, Fin (ψ j).1) → N}
    (hc : Represents ψ c {x | E₂ N z x}) (t : Finset ℕ) (ht : ∀ a ∈ t, z ∈ theta ψ N a) :
    t.card ≤ 2 ^ 2 ^ Nat.card J := by
  classical
  have h : ∀ a ∈ t, ∃ S : Set N, Represents ψ c S ∧ S.ncard = a + 1 := fun a ha => by
    obtain ⟨S, -, hS⟩ := ht a ha c hc
    exact ⟨S, hS⟩
  choose! S hS hcard using h
  have hinj : Set.InjOn S (t : Set ℕ) := fun a ha b hb hab => by
    have h := hcard a ha
    rw [hab, hcard b hb] at h
    omega
  rw [← Finset.card_image_of_injOn hinj]
  refine card_le_of_isUnionOfAtoms (A := instanceAt ψ c) _ fun S' hS' => ?_
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hS'
  exact hS a ha

variable {Φ : Set (Σ n : ℕ, L.Formula (Fin 1 ⊕ Fin n))}

/-- For a fixed `i` there is a number `n` such that among any `n` different `E₂`-classes there is a
class `B` for which `Pᵢ ∩ B` is a union of atoms of every representation of `B`. -/
theorem exists_forall_represents (hN : IsMarked N)
    (hΦ : ∀ A ∈ instances Φ N, ∀ B ∈ instances Φ N, ¬ A.Crosses B) (hψ : ∀ j, ψ j ∈ Φ) {i : ℕ}
    (hP : P N i ∈ BooleanSubalgebra.closure (instances Φ N)) :
    ∃ n : ℕ, ∀ x : Fin n → N, (∀ k l, E₂ N (x k) (x l) → k = l) →
      ∃ k, ∀ c, Represents ψ c {y | E₂ N (x k) y} →
        Represents ψ c {y | y ∈ P N i ∧ E₂ N (x k) y} := by
  obtain ⟨𝓓, h𝓓, hP𝓓⟩ := exists_isUnionOfAtoms_of_mem_closure hP
  refine ⟨𝓓.card * 2 ^ Nat.card J + 1, fun x hx => ?_⟩
  by_contra! h
  choose c hc hbad using h
  have hle := card_le_of_not_crosses hΦ 𝓓 h𝓓 Finset.univ (fun k => {y | E₂ N (x k) y})
    (fun k _ l _ hkl => Set.disjoint_left.2 fun y hy hy' =>
      hkl (hx k l (hN.equivalence₂.trans hy (hN.equivalence₂.symm hy'))))
    (fun k => instanceAt ψ (c k)) (fun k _ => instanceAt_mem_instances hψ (c k)) (fun k _ => hc k)
    fun k _ => by
      -- If `Pᵢ ∩ B` is not a union of atoms, then `Pᵢ` cuts an atom in `B`.
      have hk := hbad k
      simp only [Represents, IsUnionOfAtoms, not_forall] at hk
      obtain ⟨y, y', hyy', hy, hy'⟩ := hk
      exact ⟨y, hy.2, y', hyy', fun h => hy' ⟨hP𝓓 h hy.1, hc k hyy' hy.2⟩⟩
  rw [Finset.card_univ, Fintype.card_fin] at hle
  omega

/-- For `a ≤ i`, the set `Pᵢ` has an element in `Θₐ`. -/
theorem exists_mem_P_mem_theta (hN : IsMarked N)
    (hΦ : ∀ A ∈ instances Φ N, ∀ B ∈ instances Φ N, ¬ A.Crosses B) (hψ : ∀ j, ψ j ∈ Φ) {i a : ℕ}
    (hP : P N i ∈ BooleanSubalgebra.closure (instances Φ N)) (ha : a ≤ i) :
    ∃ z ∈ P N i, z ∈ theta ψ N a := by
  obtain ⟨n, hn⟩ := exists_forall_represents hN hΦ hψ hP
  obtain ⟨x, hx, hxP⟩ := hN.exists_classes ha n
  obtain ⟨k, hk⟩ := hn x hx
  exact ⟨x k, (hxP k).1, fun c hc =>
    ⟨{y | y ∈ P N i ∧ E₂ N (x k) y}, fun y hy => hy.2, hk c hc, (hxP k).2⟩⟩

end Theta

/-! ### The contradiction -/

section Main

/-- Suppose that in all models of the theory `T` the relations `E₁` and `E₂` and the sets `Pᵢ` are
given by formulas without parameters that do not depend on the model, and that they have the
properties in `IsMarked`. Then `T` is not VC-minimal. -/
theorem not_isVCMinimal_of_isMarked {L : Language.{u, v}} {T : L.Theory} (hT : T.IsSatisfiable)
    [∀ M : ModelType.{u, v, max u v} T, lang.Structure M]
    (hE₁ : T.UniformlyDefinable fun (M : ModelType.{u, v, max u v} T) (v : Fin 2 → M) =>
      E₁ M (v 0) (v 1))
    (hE₂ : T.UniformlyDefinable fun (M : ModelType.{u, v, max u v} T) (v : Fin 2 → M) =>
      E₂ M (v 0) (v 1))
    (hP : ∀ i, T.UniformlyDefinable fun (M : ModelType.{u, v, max u v} T) (v : Fin 1 → M) =>
      v 0 ∈ P M i)
    (h : ∀ M : ModelType.{u, v, max u v} T, IsMarked M) : ¬ T.IsVCMinimal := by
  classical
  rintro ⟨Φ, hΦ⟩
  have hgen : ∀ (M : ModelType.{u, v, max u v} T) (D : Set M),
      (Set.univ : Set M).Definable₁ L D → D ∈ BooleanSubalgebra.closure (instances Φ M) :=
    fun M => (hΦ M).2
  -- The formulas `ψ₁ j` represent all `E₁`-classes, and the formulas `ψ₂ j` all `E₂`-classes.
  obtain ⟨J₁, _, ψ₁, hψ₁, h₁⟩ := exists_uniform_representation hgen (α := Unit)
    (B := fun M v => {x | E₁ M (v ()) x}) (hE₁.relabel ![Sum.inl (), Sum.inr ()])
  obtain ⟨J₂, _, ψ₂, hψ₂, h₂⟩ := exists_uniform_representation hgen (α := Unit)
    (B := fun M v => {x | E₂ M (v ()) x}) (hE₂.relabel ![Sum.inl (), Sum.inr ()])
  -- From here on, we work in one model `M`.
  obtain ⟨M⟩ := hT
  have hcross : ∀ A ∈ instances Φ M, ∀ B ∈ instances Φ M, ¬ A.Crosses B := by
    rintro _ ⟨φ, hφ, b, rfl⟩ _ ⟨ψ, hψ, c, rfl⟩
    exact (hΦ M).1 φ hφ ψ hψ b c
  obtain ⟨m, hm⟩ : ∃ m, m = 2 ^ 2 ^ Nat.card J₂ * 2 ^ Nat.card J₁ + 1 := ⟨_, rfl⟩
  -- The sets `Θₐ` with `a < m` are Boolean combinations of members of a finite family `𝓓`.
  have hΘ : ∀ a, ∃ 𝓛 : Finset (Set M), (𝓛 : Set (Set M)) ⊆ instances Φ M ∧
      IsUnionOfAtoms (𝓛 : Set (Set M)) (theta ψ₂ M a) := fun a =>
    exists_isUnionOfAtoms_of_mem_closure (hgen M _ (definable₁_of_uniformlyDefinable
      (α := Empty) (B := fun M _ => theta ψ₂ M a)
      (uniformlyDefinable_theta ψ₂ hE₂ a (Sum.inr ())) M Empty.elim))
  choose 𝓛 h𝓛 hΘ using hΘ
  let 𝓓 : Finset (Set M) := (Finset.range m).biUnion 𝓛
  have h𝓓 : (𝓓 : Set (Set M)) ⊆ instances Φ M := fun A hA => by
    obtain ⟨a, -, hA⟩ := Finset.mem_biUnion.1 hA
    exact h𝓛 a hA
  have hΘ𝓓 : ∀ a < m, IsUnionOfAtoms (𝓓 : Set (Set M)) (theta ψ₂ M a) := fun a ha =>
    (hΘ a).mono fun A hA => Finset.mem_biUnion.2 ⟨a, Finset.mem_range.2 ha, hA⟩
  -- For every `i`, choose a representation of the `E₁`-class that contains `Pᵢ`.
  have hne : ∀ i, ∃ p, p ∈ P M i := fun i => by
    obtain ⟨x, -, hx⟩ := (h M).exists_classes (Nat.zero_le i) 1
    exact ⟨x 0, (hx 0).1⟩
  choose p hp using hne
  choose c hc using fun i => h₁ M fun _ => p i
  -- For some `i ≥ m`, no member of `𝓓` cuts an atom in this class.
  obtain ⟨i, him, hi⟩ : ∃ i, m ≤ i ∧ ∀ x ∈ {x | E₁ M (p i) x}, ∀ y,
      SameAtom (Set.range (instanceAt ψ₁ (c i))) x y → SameAtom (𝓓 : Set (Set M)) x y := by
    by_contra! hcon
    have hle := card_le_of_not_crosses hcross 𝓓 h𝓓
      (Finset.Ico m (m + (𝓓.card * 2 ^ Nat.card J₁ + 1))) (fun i => {x | E₁ M (p i) x})
      (fun i _ j _ hij => Set.disjoint_left.2 fun x hx hx' => hij ((h M).eq_of_eqv (hp i) (hp j)
        ((h M).equivalence₁.trans hx ((h M).equivalence₁.symm hx'))))
      (fun i => instanceAt ψ₁ (c i)) (fun i _ => instanceAt_mem_instances hψ₁ (c i))
      (fun i _ => hc i) fun i hi => hcon i (Finset.mem_Ico.1 hi).1
    rw [Nat.card_Ico] at hle
    omega
  -- For every `a < m`, the set `Pᵢ` has an element `z a` in `Θₐ`.
  have hz : ∀ a < m, ∃ z ∈ P M i, z ∈ theta ψ₂ M a := fun a ha =>
    exists_mem_P_mem_theta (h M) hcross hψ₂ (hgen M _ (definable₁_of_uniformlyDefinable
      (α := Empty) (B := fun M _ => P M i) ((hP i).relabel fun _ => Sum.inr ()) M Empty.elim))
      (ha.le.trans him)
  choose! z hzP hzΘ using hz
  -- If the elements `z a` lie in the same atom for several `a`, then each of them lies in all the
  -- corresponding sets `Θₐ`. So this can happen for at most `2 ^ 2 ^ |J₂|` numbers `a`.
  have := Fintype.ofFinite J₁
  have hle := Finset.card_le_mul_card_image_of_maps_to (s := Finset.range m)
    (t := (Finset.univ : Finset (Set J₁))) (f := fun a => {j | z a ∈ instanceAt ψ₁ (c i) j})
    (fun _ _ => Finset.mem_univ _) (2 ^ 2 ^ Nat.card J₂) fun τ _ => by
      rcases Finset.eq_empty_or_nonempty
        ((Finset.range m).filter fun a => {j | z a ∈ instanceAt ψ₁ (c i) j} = τ) with h0 | ⟨b, hb⟩
      · rw [h0, Finset.card_empty]
        exact Nat.zero_le _
      · obtain ⟨-, rfl⟩ := Finset.mem_filter.1 hb
        obtain ⟨d, hd⟩ := h₂ M fun _ => z b
        refine card_le_of_mem_theta hd _ fun a ha => ?_
        obtain ⟨ha, hab⟩ := Finset.mem_filter.1 ha
        rw [Finset.mem_range] at ha
        have hsame : SameAtom (Set.range (instanceAt ψ₁ (c i))) (z a) (z b) :=
          sameAtom_range.2 fun j => Set.ext_iff.1 hab j
        exact hΘ𝓓 a ha (hi (z a) ((h M).eqv_of_mem (hp i) (hzP a ha)) (z b) hsame) (hzΘ a ha)
  -- There are at most `2 ^ |J₁|` atoms, and `m` is too large.
  rw [Finset.card_range, Finset.card_univ, Fintype.card_set, ← Nat.card_eq_fintype_card, hm] at hle
  omega

/-- Let `T'` be a satisfiable theory in a language `L'`, and let `ι` be a map to `L'` from the
language of `P0077.theory`, for example the inclusion if `L'` contains this language. If the reducts
of all models of `T'` have the properties in `IsMarked`, then `T'` is not VC-minimal. -/
theorem not_isVCMinimal {L' : Language.{u, v}} (ι : lang →ᴸ L') (T' : L'.Theory)
    (hT' : T'.IsSatisfiable)
    (h : ∀ (N : Type (max u v)) [L'.Structure N] [Nonempty N] [N ⊨ T'],
      @IsMarked N (ι.reduct N)) : ¬ T'.IsVCMinimal := by
  let : ∀ M : ModelType.{u, v, max u v} T', lang.Structure M := fun M => ι.reduct M
  refine not_isVCMinimal_of_isMarked hT' ?_ ?_ (fun i => ?_) fun M => h M
  · exact (UniformlyDefinable.rel T' (ι.onRelation Rel.eqv₁) ![.var 0, .var 1]).congr
      fun M v => iff_of_eq (congrArg (Structure.RelMap (ι.onRelation Rel.eqv₁))
        (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)))
  · exact (UniformlyDefinable.rel T' (ι.onRelation Rel.eqv₂) ![.var 0, .var 1]).congr
      fun M v => iff_of_eq (congrArg (Structure.RelMap (ι.onRelation Rel.eqv₂))
        (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)))
  · exact (UniformlyDefinable.rel T' (ι.onRelation (Rel.mark i)) ![.var 0]).congr
      fun M v => iff_of_eq (congrArg (Structure.RelMap (ι.onRelation (Rel.mark i)))
        (funext (Fin.forall_fin_one.2 rfl)))

end Main

end P0077
