module

public import Formalized.P0046

/-!
# A characterization of NTP₂ theories by singular local character

The theorems of `P0046.Challenge` with their proofs. This file has three parts: the definitions of
`P0046.Challenge`, word for word; proofs that they agree with the definitions of the library; and
the theorems, which are proved in `Formalized.P0046`.

The definitions of the library are more general. The language and the model may have different
bounds for their size, the tuples of variables may be infinite, and dividing and forking are defined
in every structure, by means of elementary extensions. In a monster model and over small sets this
is the same as the definitions here (`P0046.divides_iff`, `P0046.forks_iff`).
-/

@[expose] public section

open Cardinal FirstOrder FirstOrder.Language

universe w

namespace P0046

variable {L : Language.{w, w}} {U : Type w} [L.Structure U] {m n : ℕ}

/-! ## The definitions of `P0046.Challenge` -/

/-! ### NTP₂ theories and NIP theories -/

/-- The theory `T` is **NTP₂**: no formula `φ(x; y)` has the *tree property of the second kind* in a
model `M` of `T`. This property says that there are a number `k` and an array of tuples `b i j` such
that in every row `i` no tuple `a` satisfies `k` of the formulas `φ(x; b i 0)`, `φ(x; b i 1)`,
`φ(x; b i 2)`, …, but for every choice `f` of one column in each row and for every `r`, some tuple
`a` satisfies the formulas `φ(x; b i (f i))` for all `i < r`. (Kaplan and Simon, Definition 2.2. The
last condition says that the formulas `φ(x; b i (f i))` for all `i` are consistent.) -/
def IsNTP2 (T : L.Theory) : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)) (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T],
    ¬ ∃ (k : ℕ) (b : ℕ → ℕ → Fin n → M),
      (∀ (i : ℕ) (J : Finset ℕ), J.card = k →
        ¬ ∃ a : Fin m → M, ∀ j ∈ J, φ.Realize (Sum.elim a (b i j))) ∧
      ∀ (f : ℕ → ℕ) (r : ℕ), ∃ a : Fin m → M, ∀ i < r, φ.Realize (Sum.elim a (b i (f i)))

/-- The theory `T` is **NIP**: no formula `φ(x; y)` has the *independence property*. This property
says that for every `r` there are tuples `a₁, …, aᵣ` in a model `M` of `T` such that for every set
`I` of indices some tuple `b` in `M` satisfies `φ(aᵢ; b)` for the indices `i ∈ I` and for no others.
(Kaplan and Simon, Definition 2.1, with an infinite sequence of tuples `aᵢ`. By compactness this is
the same.) -/
def IsNIP (T : L.Theory) : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), ∃ r : ℕ,
    ∀ (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T], ¬ ∃ a : Fin r → Fin m → M,
      ∀ I : Set (Fin r), ∃ b : Fin n → M, ∀ i, φ.Realize (Sum.elim (a i) b) ↔ i ∈ I

/-! ### Monster models, dividing and forking -/

/-- The structure `U` is a **monster model** for the cardinal `κ`: it is `κ`-saturated and strongly
`κ`-homogeneous. (P. Simon, *A guide to NIP theories*, Section 1.1.) -/
structure IsMonster (L : Language.{w, w}) (κ : Cardinal.{w}) (U : Type w) [L.Structure U] :
    Prop where
  /-- Let `S` be a set of formulas in a single variable with parameters from a set `A` that has
  fewer than `κ` elements. If any finitely many formulas in `S` have a common solution, then all of
  them have a common solution. -/
  saturated (A : Set U) (S : Set (L.Formula (Fin 1 ⊕ A))) : #A < κ →
    (∀ s : Finset (L.Formula (Fin 1 ⊕ A)), (s : Set (L.Formula (Fin 1 ⊕ A))) ⊆ S →
      ∃ a : Fin 1 → U, ∀ φ ∈ s, φ.Realize (Sum.elim a fun c => (c : U))) →
    ∃ a : Fin 1 → U, ∀ φ ∈ S, φ.Realize (Sum.elim a fun c => (c : U))
  /-- If two tuples with fewer than `κ` entries satisfy the same formulas, then some automorphism
  maps the first one to the second one. -/
  homogeneous {ι : Type w} (a b : ι → U) : #ι < κ →
    (∀ φ : L.Formula ι, φ.Realize a ↔ φ.Realize b) → ∃ σ : U ≃[L] U, ∀ i, σ (a i) = b i

/-- The tuples `a` and `b` have the **same type over the set `C`**: they satisfy the same formulas
with parameters from `C`. -/
def SameTypeOver (L : Language.{w, w}) [L.Structure U] (C : Set U) (a b : Fin n → U) : Prop :=
  ∀ φ : L.Formula (Fin n ⊕ C), φ.Realize (Sum.elim a fun c : C => (c : U)) ↔
    φ.Realize (Sum.elim b fun c : C => (c : U))

/-- The formula `φ(x; b)` **divides** over the set `C`: there are a number `k` and tuples
`c₀, c₁, …` with the same type over `C` as `b` such that no tuple satisfies `k` of the formulas
`φ(x; cᵢ)`. (E. Casanovas, *Stable and simple theories*, lecture notes, 2007, Definition 3.6. There
`k ≥ 2`, which makes no difference.) -/
def Divides (φ : L.Formula (Fin n ⊕ Fin m)) (b : Fin m → U) (C : Set U) : Prop :=
  ∃ (k : ℕ) (c : ℕ → Fin m → U), (∀ i, SameTypeOver L C (c i) b) ∧
    ∀ s : Finset ℕ, s.card = k → ¬ ∃ a : Fin n → U, ∀ i ∈ s, φ.Realize (Sum.elim a (c i))

/-- The formula `φ(x; b)` **forks** over the set `C`: it implies a disjunction of finitely many
formulas `ψ₁(x; d₁), …, ψᵣ(x; dᵣ)` each of which divides over `C`. (E. Casanovas,
Definition 4.3.) -/
def Forks (φ : L.Formula (Fin n ⊕ Fin m)) (b : Fin m → U) (C : Set U) : Prop :=
  ∃ (r : ℕ) (l : Fin r → ℕ) (ψ : ∀ i, L.Formula (Fin n ⊕ Fin (l i))) (d : ∀ i, Fin (l i) → U),
    (∀ i, Divides (ψ i) (d i) C) ∧
      ∀ a : Fin n → U, φ.Realize (Sum.elim a b) → ∃ i, (ψ i).Realize (Sum.elim a (d i))

/-! ### Global types -/

/-- A **global type** in `n` variables is a complete type over `U`: a set of formulas with
parameters from `U` such that any finitely many of them have a common solution in `U`, and which
contains every formula or its negation. -/
structure GlobalType (L : Language.{w, w}) (U : Type w) [L.Structure U] (n : ℕ) where
  /-- The formulas that belong to the type. -/
  formulas : Set (L.Formula (Fin n ⊕ U))
  /-- Any finitely many of them have a common solution. -/
  exists_realize : ∀ s : Finset (L.Formula (Fin n ⊕ U)), (s : Set (L.Formula (Fin n ⊕ U))) ⊆
    formulas → ∃ a : Fin n → U, ∀ φ ∈ s, φ.Realize (Sum.elim a id)
  /-- The type is complete. -/
  mem_or_not_mem : ∀ φ, φ ∈ formulas ∨ φ.not ∈ formulas

/-- The formula `φ(x; b)` belongs to the type `p`. -/
def GlobalType.Contains (p : GlobalType L U n) (φ : L.Formula (Fin n ⊕ Fin m)) (b : Fin m → U) :
    Prop :=
  φ.relabel (Sum.map id b) ∈ p.formulas

/-- The global type `p` **does not fork** over the set `C`: it contains no formula that forks over
`C`. (By definition a set of formulas forks if finitely many of its members together imply such a
disjunction. The type `p` contains the conjunction of any finitely many of its members.) -/
def GlobalType.DoesNotForkOver (p : GlobalType L U n) (C : Set U) : Prop :=
  ∀ (m : ℕ) (φ : L.Formula (Fin n ⊕ Fin m)) (b : Fin m → U), p.Contains φ b → ¬ Forks φ b C

/-- The global type `p` is **finitely satisfiable** in the set `C`: every formula in `p` is
satisfied by a tuple from `C`. -/
def GlobalType.IsFinitelySatisfiableIn (p : GlobalType L U n) (C : Set U) : Prop :=
  ∀ (m : ℕ) (φ : L.Formula (Fin n ⊕ Fin m)) (b : Fin m → U), p.Contains φ b →
    ∃ a : Fin n → U, (∀ i, a i ∈ C) ∧ φ.Realize (Sum.elim a b)

/-- The global type `p` is **invariant** over the set `C`: if the tuples `b` and `b'` have the same
type over `C`, then `p` contains `φ(x; b)` if and only if it contains `φ(x; b')`. In a monster model
and for small sets `C` this means that the automorphisms over `C` fix `p`. (P. Simon, *A guide to
NIP theories*, Definition 2.15.) -/
def GlobalType.IsInvariantOver (p : GlobalType L U n) (C : Set U) : Prop :=
  ∀ (m : ℕ) (φ : L.Formula (Fin n ⊕ Fin m)) (b b' : Fin m → U),
    SameTypeOver L C b b' → (p.Contains φ b ↔ p.Contains φ b')

/-! ### Four forms of singular local character

Here `U` is a monster model, `μ` is a cardinal, and `n` is a number of variables. -/

/-- **Global types that do not fork over a model** (Question 5.7, the strongest version). For every
model `M` of size `μ` and every global type `p` in `n` variables that does not fork over `M` there
is a model `N ≼ M` of size less than `μ` such that `p` does not fork over `N`. -/
def LocalCharacterForGlobalTypes (L : Language.{w, w}) (U : Type w) [L.Structure U]
    (μ : Cardinal.{w}) (n : ℕ) : Prop :=
  ∀ (M : L.ElementarySubstructure U) (p : GlobalType L U n), #M = μ → p.DoesNotForkOver M →
    ∃ N : L.ElementarySubstructure U, N ≤ M ∧ #N < μ ∧ p.DoesNotForkOver N

/-- **Global types that are finitely satisfiable in a model** (Question 5.7, the weakest version).
For every model `M` of size `μ` and every global type `p` in `n` variables that is finitely
satisfiable in `M` there is a model `N ≼ U` of size less than `μ` such that `p` does not fork over
`N`. -/
def LocalCharacterForCoheirs (L : Language.{w, w}) (U : Type w) [L.Structure U]
    (μ : Cardinal.{w}) (n : ℕ) : Prop :=
  ∀ (M : L.ElementarySubstructure U) (p : GlobalType L U n), #M = μ →
    p.IsFinitelySatisfiableIn M → ∃ N : L.ElementarySubstructure U, #N < μ ∧ p.DoesNotForkOver N

/-- **Types over models** (Question 5.2). For every model `M` of size `μ` and every tuple `a` of
length `n` there is a model `N ≼ M` of size less than `μ` such that the type of `a` over `M` does
not fork over `N`: it contains no formula that forks over `N`. -/
def LocalCharacterOverModels (L : Language.{w, w}) (U : Type w) [L.Structure U]
    (μ : Cardinal.{w}) (n : ℕ) : Prop :=
  ∀ (M : L.ElementarySubstructure U) (a : Fin n → U), #M = μ →
    ∃ N : L.ElementarySubstructure U, N ≤ M ∧ #N < μ ∧
      ∀ (m : ℕ) (φ : L.Formula (Fin n ⊕ Fin m)) (b : Fin m → U), (∀ i, b i ∈ M) →
        φ.Realize (Sum.elim a b) → ¬ Forks φ b (N : Set U)

/-- **Types over sets** (Question 5.2). For every set `A` of size `μ` and every tuple `a` of length
`n` there is a set `B ⊆ A` of size less than `μ` such that the type of `a` over `A` does not divide
over `B`: it contains no formula that divides over `B`. -/
def LocalCharacterOverSets (L : Language.{w, w}) (U : Type w) [L.Structure U]
    (μ : Cardinal.{w}) (n : ℕ) : Prop :=
  ∀ (A : Set U) (a : Fin n → U), #A = μ → ∃ B ⊆ A, #B < μ ∧
    ∀ (m : ℕ) (φ : L.Formula (Fin n ⊕ Fin m)) (b : Fin m → U), (∀ i, b i ∈ A) →
      φ.Realize (Sum.elim a b) → ¬ Divides φ b B

/-! ## They agree with the definitions of the library -/

theorem isNTP2_iff {T : L.Theory} : IsNTP2 T ↔ T.IsNTP2 :=
  ⟨fun h m n φ ⟨M, _, _, _, hM⟩ => h m n φ M hM,
    fun h m n φ M _ _ _ hM => h m n φ ⟨M, inferInstance, inferInstance, inferInstance, hM⟩⟩

/-- In the library the finite set of tuples that is divided in all possible ways belongs to the
variables `y`. If there are `2 ^ r` such tuples, numbered by the sets `K` of indices, then there are
`r` tuples `aᵢ` for the variables `x`: the tuple `aᵢ` belongs to the set of all `K` with `i ∈ K`. -/
theorem IsNIP.toLibrary {T : L.Theory} (h : IsNIP T) : T.IsNIP := by
  intro m n φ hφ
  obtain ⟨r, hr⟩ := h m n φ
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin (Set (Fin r))
  obtain ⟨M, _, _, _, b, hb⟩ := hφ N
  choose a ha using fun i : Fin r => hb {k | i ∈ e.symm k}
  exact hr M ⟨a, fun I => ⟨b (e I), fun i => (ha i (e I)).trans (by simp)⟩⟩

/-- The library defines saturated structures by complete types in a language with new constants for
the parameters. Here every such type is translated into a set of formulas with parameters. -/
theorem IsMonster.toLibrary {κ : Cardinal.{w}} [Nonempty U] (h : IsMonster L κ U) :
    L.IsMonster κ U := by
  classical
  refine ⟨⟨fun {ι} a ha => ?_⟩, fun a b hι hab => h.homogeneous a b hι hab⟩
  let : (constantsOn ι).Structure U := constantsOn.structure a
  intro p
  -- the sentences of `p` as formulas with the variables `ι` for the parameters
  let c (σ : L[[ι]][[Unit]].Sentence) : L.Formula (ι ⊕ Unit) :=
    BoundedFormula.constantsVarsEquiv (Formula.equivSentence.symm σ)
  have hc (σ : L[[ι]][[Unit]].Sentence) (x : Unit → U) : (c σ).Realize (Sum.elim a x) ↔
      σ ∈ (L[[ι]].completeTheory U).typeOf x :=
    BoundedFormula.realize_constantsVarsEquiv.trans Theory.CompleteType.mem_typeOf.symm
  -- the same formulas with parameters from the range of `a`
  let g : ι ⊕ Unit → Fin 1 ⊕ Set.range a := Sum.elim (fun i => .inr ⟨a i, i, rfl⟩) fun _ => .inl 0
  have hg (σ : L[[ι]][[Unit]].Sentence) (x : Fin 1 → U) :
      ((c σ).relabel g).Realize (Sum.elim x fun c => (c : U)) ↔
        σ ∈ (L[[ι]].completeTheory U).typeOf (fun _ : Unit => x 0) := by
    rw [Formula.realize_relabel, ← hc]
    refine iff_of_eq (congrArg _ (funext fun i => ?_))
    rcases i with i | i <;> rfl
  obtain ⟨x, hx⟩ := h.saturated (Set.range a) ((fun σ => (c σ).relabel g) '' {σ | σ ∈ p})
    (mk_range_le.trans_lt ha) fun s hs => by
      obtain ⟨t, ht, rfl⟩ := Finset.subset_set_image_iff.1 hs
      obtain ⟨x, hx⟩ := p.exists_forall_mem_typeOf t ht
      refine ⟨fun _ => x (), fun ψ hψ => ?_⟩
      obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hψ
      exact (hg σ _).2 (hx σ hσ)
  have hx (σ : L[[ι]][[Unit]].Sentence) (hσ : σ ∈ p) :
      σ ∈ (L[[ι]].completeTheory U).typeOf (fun _ : Unit => x 0) :=
    (hg σ x).1 (hx _ ⟨σ, hσ, rfl⟩)
  refine ⟨inferInstance, fun _ => x 0, SetLike.ext fun σ => ⟨fun hσ => ?_, hx σ⟩⟩
  by_contra hn
  exact (Theory.CompleteType.not_mem_iff _ σ).1 (hx _ ((p.not_mem_iff σ).2 hn)) hσ

/-- A global type as a global type of the library. -/
def GlobalType.toLibrary (p : GlobalType L U n) : L.GlobalType U (Fin n) :=
  ⟨p.formulas, p.exists_realize, p.mem_or_not_mem⟩

/-- A global type of the library as a global type. -/
def GlobalType.ofLibrary (p : L.GlobalType U (Fin n)) : GlobalType L U n :=
  ⟨p.formulas, p.exists_realize, p.mem_or_not_mem⟩

theorem GlobalType.isFinitelySatisfiableIn_iff {p : GlobalType L U n} {C : Set U} :
    p.IsFinitelySatisfiableIn C ↔ p.toLibrary.IsFinitelySatisfiable C :=
  ⟨fun h _ φ b hφ => h _ φ b hφ, fun h _ φ b hφ => h φ b hφ⟩

section Small

variable {κ : Cardinal.{w}} [BigMonster L κ U] [RegularUncountable κ] {C : Set U} [SmallerThan κ C]

include κ

theorem divides_iff {φ : L.Formula (Fin n ⊕ Fin m)} {b : Fin m → U} :
    Divides φ b C ↔ φ.Divides b C := by
  rw [Formula.divides_iff_exists_conjOver (κ := κ)]
  refine exists₂_congr fun k c => and_congr_left fun _ => forall_congr' fun i => ?_
  rw [conjOver_iff_sameTypeOver (κ := κ)]
  exact ⟨fun h ψ => (h ψ).symm, fun h ψ => (h ψ).symm⟩

theorem forks_iff {φ : L.Formula (Fin n ⊕ Fin m)} {b : Fin m → U} :
    Forks φ b C ↔ φ.Forks b C := by
  rw [forks_iff_exists_divides (κ := κ)]
  simp only [Forks, divides_iff (κ := κ)]

theorem GlobalType.doesNotForkOver_iff {p : GlobalType L U n} :
    p.DoesNotForkOver C ↔ p.toLibrary.NonforkingOver C :=
  ⟨fun h _ φ b hφ hf => h _ φ b hφ ((forks_iff (κ := κ)).2 hf),
    fun h _ φ b hφ hf => h φ b hφ ((forks_iff (κ := κ)).1 hf)⟩

theorem not_typeForks_iff {a : Fin n → U} {A : Set U} :
    (∀ (m : ℕ) (φ : L.Formula (Fin n ⊕ Fin m)) (b : Fin m → U), (∀ i, b i ∈ A) →
      φ.Realize (Sum.elim a b) → ¬ Forks φ b C) ↔ ¬ L.TypeForks a A C := by
  simp only [forks_iff (κ := κ), TypeForks, not_exists, not_and]

theorem not_typeDivides_iff {a : Fin n → U} {A : Set U} :
    (∀ (m : ℕ) (φ : L.Formula (Fin n ⊕ Fin m)) (b : Fin m → U), (∀ i, b i ∈ A) →
      φ.Realize (Sum.elim a b) → ¬ Divides φ b C) ↔ ¬ L.TypeDivides a A C := by
  simp only [divides_iff (κ := κ), TypeDivides, not_exists, not_and]

end Small

/-! ### The four forms of singular local character -/

section LocalCharacter

variable [Nonempty U] {κ μ : Cardinal.{w}}

/-- The condition `|T| < cf(μ)`, as it is written in the library. -/
theorem lift_condition {μ : Cardinal.{w}} (h : max ℵ₀ L.card < μ) :
    max ℵ₀ (lift.{w} L.card) < lift.{max w w} μ := by
  simpa using h

/-- For a set `A` of size `μ < κ` there is a regular cardinal `κ'` such that `U` is a monster model
for `κ'` and all sets of size at most `μ` have fewer than `κ'` elements. -/
theorem exists_small (hU : IsMonster L κ U) (hμκ : μ < κ) (hTμ : max ℵ₀ L.card < μ) {A : Set U}
    (hA : #A = μ) : ∃ κ' : Cardinal.{w}, RegularUncountable κ' ∧ BigMonster L κ' U ∧
      SmallerThan κ' A ∧ ∀ B : Set U, #B < μ → SmallerThan κ' B := by
  obtain ⟨κ', h₁, h₂, h₃⟩ := exists_bigMonster hU.toLibrary hμκ (lift_condition hTμ) hA
  exact ⟨κ', h₁, h₂, h₃, fun B hB => .of_mk_lt (hB.trans (hA ▸ SmallerThan.mk_lt κ' A))⟩

theorem localCharacterForGlobalTypes_iff (hU : IsMonster L κ U) (hμκ : μ < κ)
    (hTμ : max ℵ₀ L.card < μ) :
    LocalCharacterForGlobalTypes L U μ n ↔ LocalCharacterGlobal L U μ n := by
  constructor
  · intro h M p hM hp
    obtain ⟨κ', _, _, _, hs⟩ := exists_small hU hμκ hTμ (A := M) hM
    obtain ⟨N, hNM, hN, hpN⟩ := h M (.ofLibrary p) hM
      ((GlobalType.doesNotForkOver_iff (κ := κ')).2 hp)
    have := hs N hN
    exact ⟨N, hNM, hN, (GlobalType.doesNotForkOver_iff (κ := κ')).1 hpN⟩
  · intro h M p hM hp
    obtain ⟨κ', _, _, _, hs⟩ := exists_small hU hμκ hTμ (A := M) hM
    obtain ⟨N, hNM, hN, hpN⟩ := h M p.toLibrary hM
      ((GlobalType.doesNotForkOver_iff (κ := κ')).1 hp)
    have := hs N hN
    exact ⟨N, hNM, hN, (GlobalType.doesNotForkOver_iff (κ := κ')).2 hpN⟩

theorem localCharacterForCoheirs_iff (hU : IsMonster L κ U) (hμκ : μ < κ)
    (hTμ : max ℵ₀ L.card < μ) :
    LocalCharacterForCoheirs L U μ n ↔ LocalCharacterCoheir L U μ n := by
  constructor
  · intro h M p hM hp
    obtain ⟨κ', _, _, _, hs⟩ := exists_small hU hμκ hTμ (A := M) hM
    obtain ⟨N, hN, hpN⟩ := h M (.ofLibrary p) hM (GlobalType.isFinitelySatisfiableIn_iff.2 hp)
    have := hs N hN
    exact ⟨N, hN, (GlobalType.doesNotForkOver_iff (κ := κ')).1 hpN⟩
  · intro h M p hM hp
    obtain ⟨κ', _, _, _, hs⟩ := exists_small hU hμκ hTμ (A := M) hM
    obtain ⟨N, hN, hpN⟩ := h M p.toLibrary hM (GlobalType.isFinitelySatisfiableIn_iff.1 hp)
    have := hs N hN
    exact ⟨N, hN, (GlobalType.doesNotForkOver_iff (κ := κ')).2 hpN⟩

theorem localCharacterOverModels_iff (hU : IsMonster L κ U) (hμκ : μ < κ)
    (hTμ : max ℵ₀ L.card < μ) :
    LocalCharacterOverModels L U μ n ↔ LocalCharacterModels L U μ n := by
  refine forall₃_congr fun M a hM => exists_congr fun N => and_congr_right fun _ =>
    and_congr_right fun hN => ?_
  obtain ⟨κ', _, _, _, hs⟩ := exists_small hU hμκ hTμ (A := M) hM
  have := hs N hN
  exact not_typeForks_iff (κ := κ')

theorem localCharacterOverSets_iff (hU : IsMonster L κ U) (hμκ : μ < κ)
    (hTμ : max ℵ₀ L.card < μ) :
    LocalCharacterOverSets L U μ n ↔ LocalCharacterSets L U μ n := by
  refine forall₃_congr fun A a hA => exists_congr fun B => and_congr_right fun _ =>
    and_congr_right fun hB => ?_
  obtain ⟨κ', _, _, _, hs⟩ := exists_small hU hμκ hTμ hA
  have := hs B hB
  exact not_typeDivides_iff (κ := κ')

end LocalCharacter

/-! ## The theorems -/

variable {T : L.Theory} [Nonempty U] [U ⊨ T] {κ μ : Cardinal.{w}}

theorem exists_smaller_model_nonforking (hT : IsNTP2 T) (hU : IsMonster L κ U) (hμκ : μ < κ)
    (hμ : μ.IsSingular) (hTμ : max ℵ₀ L.card < μ.ord.cof) (M : L.ElementarySubstructure U)
    (hM : #M = μ) (p : GlobalType L U n) (hp : p.DoesNotForkOver (M : Set U)) :
    ∃ N : L.ElementarySubstructure U, N ≤ M ∧ #N < μ ∧ p.DoesNotForkOver (N : Set U) :=
  (localCharacterForGlobalTypes_iff hU hμκ (hTμ.trans hμ.cof_ord_lt)).2
    (fun _ _ hM hp => exists_nonforkingOver (T := T) (isNTP2_iff.1 hT) hU.toLibrary hμκ hμ
      (lift_condition hTμ) hM hp) M p hM hp

theorem localCharacter_over_models_and_sets (hT : IsNTP2 T) (hU : IsMonster L κ U) (hμκ : μ < κ)
    (hμ : μ.IsSingular) (hTμ : max ℵ₀ L.card < μ.ord.cof) (n : ℕ) :
    LocalCharacterOverModels L U μ n ∧ LocalCharacterOverSets L U μ n :=
  ⟨(localCharacterOverModels_iff hU hμκ (hTμ.trans hμ.cof_ord_lt)).2 fun _ a hM =>
      exists_not_typeForks (isNTP2_iff.1 hT) hU.toLibrary hμκ hμ (lift_condition hTμ) hM a,
    (localCharacterOverSets_iff hU hμκ (hTμ.trans hμ.cof_ord_lt)).2 fun _ a hA =>
      exists_not_typeDivides (isNTP2_iff.1 hT) hU.toLibrary hμκ hμ (lift_condition hTμ) hA a⟩

theorem exists_smaller_model_invariant (hT : IsNIP T) (hU : IsMonster L κ U) (hμκ : μ < κ)
    (hμ : μ.IsSingular) (hTμ : max ℵ₀ L.card < μ.ord.cof) (M : L.ElementarySubstructure U)
    (hM : #M = μ) (p : GlobalType L U n) (hp : p.IsInvariantOver (M : Set U)) :
    ∃ N : L.ElementarySubstructure U, N ≤ M ∧ #N < μ ∧ p.IsInvariantOver (N : Set U) :=
  exists_isInvariant (p := p.toLibrary) hT.toLibrary hU.toLibrary hμκ hμ (lift_condition hTμ) hM hp

theorem isNTP2_tfae (hT : T.IsComplete) (hU : IsMonster L κ U) (hμκ : μ < κ) (hμ : μ.IsSingular)
    (hTμ : max ℵ₀ L.card < μ.ord.cof) :
    List.TFAE [IsNTP2 T,
      ∀ n, LocalCharacterForGlobalTypes L U μ n, ∀ n, LocalCharacterForCoheirs L U μ n,
      ∀ n, LocalCharacterOverModels L U μ n, ∀ n, LocalCharacterOverSets L U μ n,
      LocalCharacterForGlobalTypes L U μ 1, LocalCharacterForCoheirs L U μ 1,
      LocalCharacterOverModels L U μ 1, LocalCharacterOverSets L U μ 1] := by
  have hμT := hTμ.trans hμ.cof_ord_lt
  simpa only [isNTP2_iff, localCharacterForGlobalTypes_iff hU hμκ hμT,
    localCharacterForCoheirs_iff hU hμκ hμT, localCharacterOverModels_iff hU hμκ hμT,
    localCharacterOverSets_iff hU hμκ hμT] using
      tfae_isNTP2 hT hU.toLibrary hμκ hμ (lift_condition hTμ)

theorem exists_type_that_divides (hT : T.IsComplete) (hT' : ¬ IsNTP2 T) :
    ∃ (m : ℕ) (φ : L.Formula (Fin 1 ⊕ Fin m)), ∀ (U : Type w) [L.Structure U] [Nonempty U] [U ⊨ T]
      (κ μ : Cardinal.{w}), IsMonster L κ U → μ < κ → max ℵ₀ L.card < μ →
      ∃ (M : L.ElementarySubstructure U) (p : GlobalType L U 1), #M = μ ∧
        p.IsFinitelySatisfiableIn M ∧
        (∀ B : Set U, #B < μ → ∃ b : Fin m → U, p.Contains φ b ∧ Divides φ b B) ∧
        ∀ B ⊆ (M : Set U), #B < μ →
          ∃ b : Fin m → U, (∀ i, b i ∈ M) ∧ p.Contains φ b ∧ Divides φ b B := by
  obtain ⟨m, φ, h⟩ := exists_globalType_of_not_isNTP2.{w, w, w} hT (mt isNTP2_iff.2 hT')
  refine ⟨m, φ, fun U _ _ _ κ μ hU hμκ hTμ => ?_⟩
  obtain ⟨M, p, hM, hp, h₁, h₂⟩ := h hU.toLibrary hμκ (lift_condition hTμ)
  obtain ⟨κ', _, _, _, hs⟩ := exists_small hU hμκ hTμ (A := M) hM
  refine ⟨M, .ofLibrary p, hM, GlobalType.isFinitelySatisfiableIn_iff.2 hp, fun B hB => ?_,
    fun B hBM hB => ?_⟩
  · have := hs B hB
    obtain ⟨b, hb, hd⟩ := h₂ B hB
    exact ⟨b, hb, (divides_iff (κ := κ')).2 hd⟩
  · have := hs B hB
    obtain ⟨b, hbM, hb, hd⟩ := h₁ B hBM hB
    exact ⟨b, hbM, hb, (divides_iff (κ := κ')).2 hd⟩

end P0046
