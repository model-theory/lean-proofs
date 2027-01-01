module

public import Formalized.P0112
public import Formalized.P0112.RegularTypes
public import Formalized.P0112.ValueOne
import Formalized.Common.Monster.Closure
import Formalized.Common.NSOP1.Transfer
import Formalized.Common.OmegaStable.Supersimple
import Formalized.P0112.ValueOne.SpaceImaginary
import Formalized.P0112.ValueOne.SpaceOmegaStable

/-!
# A dichotomy for Morley sequences in supersimple theories

The theorems of `P0112.Challenge` with their proofs.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

universe u v w u₁ u₂

namespace P0112

/-! ### The definitions of `P0112.Challenge` -/

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {α : Type u₁} {β : Type u₂}

variable (L) in
/-- The tuples `a` and `b` have the **same type** over the set `C`: they satisfy the same formulas
with parameters from `C`. -/
def SameTypeOver (C : Set M) (a b : α → M) : Prop :=
  ∀ φ : L.Formula (α ⊕ C),
    φ.Realize (Sum.elim a fun c => (c : M)) ↔ φ.Realize (Sum.elim b fun c => (c : M))

/-- The formula `φ(x; b)` **divides** over the set `C`: for some number `k` there is, in an
elementary extension of `M`, an infinite sequence `c₀, c₁, …` of tuples with the same type as `b`
over `C` such that no tuple satisfies `k` of the formulas `φ(x; cᵢ)`. (Definition 3.6.) -/
def Divides (φ : L.Formula (α ⊕ β)) (b : β → M) (C : Set M) : Prop :=
  ∃ (N : Type (max u v w)) (_ : L.Structure N) (e : M ↪ₑ[L] N) (k : ℕ) (c : ℕ → β → N),
    (∀ i, SameTypeOver L (e '' C) (c i) (e ∘ b)) ∧
      ∀ s : Finset ℕ, s.card = k → ¬ ∃ a : α → N, ∀ i ∈ s, φ.Realize (Sum.elim a (c i))

/-- The formula `φ(x; b)` **forks** over the set `C`: in an elementary extension of `M` it implies a
disjunction of finitely many formulas `ψ₁(x; d₁), …, ψᵣ(x; dᵣ)` each of which divides over `C`.
(Definition 4.3.) -/
def Forks (φ : L.Formula (α ⊕ β)) (b : β → M) (C : Set M) : Prop :=
  ∃ (N : Type (max u v w)) (_ : L.Structure N) (e : M ↪ₑ[L] N) (r : ℕ) (n : Fin r → ℕ)
    (ψ : ∀ l, L.Formula (α ⊕ Fin (n l))) (d : ∀ l, Fin (n l) → N),
    (∀ l, Divides (ψ l) (d l) (e '' C)) ∧
      ∀ a : α → N, φ.Realize (Sum.elim a (e ∘ b)) → ∃ l, (ψ l).Realize (Sum.elim a (d l))

variable (L) in
/-- The type of the tuple `a` over the set `B` **forks** over the set `C`: it contains a formula
`φ(x; b)`, where `b` is a finite tuple from `B`, that forks over `C`. (Definition 4.3 and
Remark 4.4 (3).) -/
def TypeForks (a : α → M) (B C : Set M) : Prop :=
  ∃ (n : ℕ) (φ : L.Formula (α ⊕ Fin n)) (b : Fin n → M),
    (∀ i, b i ∈ B) ∧ φ.Realize (Sum.elim a b) ∧ Forks φ b C

/-- The theory `T` is **supersimple**: it is simple, and for every finite tuple `a` and every set
`B` in a model of `T` there is a finite subset `A` of `B` such that the type of `a` over `B` does
not fork over `A`. (Definition 13.1. There it is said that the second condition implies the first
one.) -/
def IsSupersimple (T : L.Theory) : Prop :=
  T.IsSimple ∧ ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T] (m : ℕ) (a : Fin m → M)
    (B : Set M), ∃ A ⊆ B, A.Finite ∧ ¬ TypeForks L a B A

variable (L) in
/-- The sequence `a₀, a₁, …` of tuples is **indiscernible** over the set `A`: for all numbers
`i₁ < … < iₙ` and `j₁ < … < jₙ`, the tuple that consists of `a_{i₁}, …, a_{iₙ}` and the tuple that
consists of `a_{j₁}, …, a_{jₙ}` have the same type over `A`. (Definition 16.1, where the sequences
consist of hyperimaginaries.) In Lean `q` is a pair of the number `q.1` of a term and the index
`q.2` of an entry of this term. -/
def IsIndiscernible (A : Set M) (a : ℕ → α → M) : Prop :=
  ∀ (n : ℕ) (i j : Fin n → ℕ), StrictMono i → StrictMono j →
    SameTypeOver L A (fun q : Fin n × α => a (i q.1) q.2) fun q => a (j q.1) q.2

variable (L) in
/-- The term `aₙ` **depends** over `A` on the terms before it: the type of `aₙ` over `A` and the
entries of `a₀, …, aₙ₋₁` forks over `A`. -/
def DependsAt (A : Set M) (a : ℕ → α → M) (n : ℕ) : Prop :=
  TypeForks L (a n) (A ∪ {x | ∃ i < n, ∃ k, x = a i k}) A

variable (L) in
/-- The sequence `a₀, a₁, …` of tuples is a **Morley sequence** over the set `A`: it is
indiscernible over `A`, and no term depends over `A` on the terms before it. (Definition 5.8.) -/
def IsMorleySequence (A : Set M) (a : ℕ → α → M) : Prop :=
  IsIndiscernible L A a ∧ ∀ n, ¬ DependsAt L A a n

/-- For the type `p` over `A` it is **enough** to look at `a₀, …, aₙ`: if `a₀, a₁, …` is a sequence
of realizations of `p` in an elementary extension of `M` that is indiscernible over `A` and is not a
Morley sequence over `A`, then `aₙ` depends over `A` on the terms before it. -/
def IsEnough {A : Set M} (p : CompleteType L A α) (n : ℕ) : Prop :=
  ∀ (N : Type (max u v w u₁)) [L.Structure N] (e : M ↪ₑ[L] N) (a : ℕ → α → N),
    (∀ i, p.Realizes e (a i)) → IsIndiscernible L (e '' A) a →
      ¬ IsMorleySequence L (e '' A) a → DependsAt L (e '' A) a n

/-- The invariant **`F_Mb(p)`** of J. Baldwin, J. Freitag and S. Mutchnik (Definition 2.1.6): the
least `n ≥ 1` such that it is enough to look at `a₀, …, aₙ`, and `∞` if there is no such `n`. In
Lean it is the infimum of these numbers in `ℕ∞`.

The source defines it only for types `p` that are not algebraic. For them the condition `n ≥ 1` is
no restriction: a constant sequence is not a Morley sequence, but its first term does not depend on
anything. If `p` is algebraic, then all sequences of realizations of `p` that are indiscernible over
`A` are constant, and they are Morley sequences. So the value here is `1`. -/
noncomputable def FMb {A : Set M} (p : CompleteType L A α) : ℕ∞ :=
  ⨅ n ∈ {n : ℕ | 1 ≤ n ∧ IsEnough p n}, (n : ℕ∞)

variable (L) in
/-- The type over `A` of the tuple `x` is **regular**: it is not algebraic, and it is orthogonal to
all its forking extensions.

*Not algebraic:* some entry of `x` lies in no finite set that is definable with parameters from `A`.
*Orthogonal to the forking extensions:* let `D` be a set that contains `A`, in an elementary
extension of `M`, and let `y` and `z` be tuples with the same type over `A` as `x`. If the type of
`y` over `D` does not fork over `A` and the type of `z` over `D` forks over `A`, then the type of
`y` over `D` and the entries of `z` does not fork over `D`. (Definition 3.1 of the paper on which
this file is based; D. Palacín, *Forking in simple theories and CM-triviality*, thesis, Barcelona
2012, Definition 1.3.7, has several tuples `z`, which is the same by induction.) -/
def IsRegular (A : Set M) (x : α → M) : Prop :=
  (∃ k, ∀ S : Set M, A.Definable₁ L S → x k ∈ S → S.Infinite) ∧
    ∀ (N : Type (max u v w u₁)) [L.Structure N] (e : M ↪ₑ[L] N) (D : Set N) (y z : α → N),
      e '' A ⊆ D → SameTypeOver L (e '' A) y (e ∘ x) → SameTypeOver L (e '' A) z (e ∘ x) →
        ¬ TypeForks L y D (e '' A) → TypeForks L z D (e '' A) →
          ¬ TypeForks L y (D ∪ Set.range z) D

/-! ### Algebraic forking -/

variable (L) in
/-- Let `E` be an equivalence relation on the `n`-tuples of elements of `M`. The class `c` is
**algebraic** over the set `D`: it belongs to a finite set of classes that is definable over `D`,
that is, to a finite set that consists of the classes of the tuples in a set `X` that is definable
with parameters from `D`. If `E` is definable without parameters, then `c` is an imaginary element,
and this says that `c` belongs to `acl^eq(D)`. -/
def IsAlgebraicClass (D : Set M) {n : ℕ} (E : Setoid (Fin n → M)) (c : Quotient E) : Prop :=
  ∃ X : Set (Fin n → M), D.Definable L X ∧ (Quotient.mk E '' X).Finite ∧ c ∈ Quotient.mk E '' X

/-- The type `p` over `A` has **algebraic forking** (J. Baldwin, J. Freitag and S. Mutchnik,
Definition 2.1.7): if `a` is a realization of `p`, and if `B` is a set such that the type of `a`
over `A ∪ B` forks over `A`, then the intersection of `acl^eq(Aa)` and `acl^eq(AB)` is larger than
`acl^eq(A)`. In Lean: there is an imaginary element `c`, the class of an `n`-tuple modulo `E`, that
is algebraic over `A ∪ {a}` and over `A ∪ B`, but not over `A`. -/
def HasAlgebraicForking {A : Set M} (p : CompleteType L A α) : Prop :=
  ∀ (N : Type (max u v w u₁)) [L.Structure N] (e : M ↪ₑ[L] N) (a : α → N) (B : Set N),
    p.Realizes e a → TypeForks L a (e '' A ∪ B) (e '' A) →
      ∃ (n : ℕ) (E : Setoid (Fin n → N)) (c : Quotient E),
        (∅ : Set N).Definable L {x : Fin n ⊕ Fin n → N | E (x ∘ Sum.inl) (x ∘ Sum.inr)} ∧
          IsAlgebraicClass L (e '' A ∪ Set.range a) E c ∧ IsAlgebraicClass L (e '' A ∪ B) E c ∧
            ¬ IsAlgebraicClass L (e '' A) E c

/-- The **pregeometry** of the type `p` over `A` is **trivial** (J. Baldwin, J. Freitag and
S. Mutchnik, Definition 4.12): if `X` and `Y` are sets of realizations of `p`, and if a realization
`a` of `p` depends over `A` on `X ∪ Y`, then it depends over `A` on `X` or on `Y`. Here `a` depends
over `A` on `X` if the type of `a` over `A` and the entries of all members of `X` forks over `A`. -/
def HasTrivialPregeometry {A : Set M} (p : CompleteType L A α) : Prop :=
  ∀ (N : Type (max u v w u₁)) [L.Structure N] (e : M ↪ₑ[L] N) (a : α → N) (X Y : Set (α → N)),
    p.Realizes e a → (∀ x ∈ X ∪ Y, p.Realizes e x) →
      TypeForks L a (e '' A ∪ {y | ∃ x ∈ X ∪ Y, ∃ k, y = x k}) (e '' A) →
        TypeForks L a (e '' A ∪ {y | ∃ x ∈ X, ∃ k, y = x k}) (e '' A) ∨
          TypeForks L a (e '' A ∪ {y | ∃ x ∈ Y, ∃ k, y = x k}) (e '' A)

/-! ### The SU-rank, and ω-stable theories -/

variable (L) in
/-- The type of the tuple `a` over the set `C` has **SU-rank at least `n`**. This is defined by
recursion on `n`. Every type has rank at least `0`. A type has rank at least `n + 1` if it has a
forking extension of rank at least `n`: in an elementary extension `N` of the model there are a set
`B` that contains `C` and a tuple `a'` with the same type as `a` over `C` such that the type of `a'`
over `B` forks over `C` and has rank at least `n`. (Definition 13.5.) -/
def SURankGE : ℕ → ∀ {M : Type (max u v)} [L.Structure M], (α → M) → Set M → Prop
  | 0, _, _, _, _ => True
  | n + 1, M, _, a, C => ∃ (N : Type (max u v)) (_ : L.Structure N) (e : M ↪ₑ[L] N) (a' : α → N)
      (B : Set N), e '' C ⊆ B ∧ SameTypeOver L (e '' C) a' (e ∘ a) ∧ TypeForks L a' B (e '' C) ∧
        SURankGE n a' B

/-- The theory `T` is **of finite SU-rank**: some number bounds the SU-rank of all elements of
models of `T` over the empty set. Then the rank of the `m`-tuples is bounded as well, for every `m`,
by the Lascar inequalities. -/
def HasBoundedSURank (T : L.Theory) : Prop :=
  ∃ n, ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T] (a : Fin 1 → M),
    ¬ SURankGE L n a ∅

/-- The theory `T` is **ω-stable**: for every countable set `A` in a model `M` of `T` and every `n`,
there are only countably many complete types over `A` in `n` variables. Here `L[[A]]` is the
language `L` with a constant for each element of `A`, and a complete type over `A` is a complete
type of the theory of `M` in this language, in the sense of Mathlib. -/
def IsOmegaStable (T : L.Theory) : Prop :=
  ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T] (A : Set M), A.Countable →
    ∀ n : ℕ, Countable ((L[[A]].completeTheory M).CompleteType (Fin n))

/-! ### The definitions agree with those of the library -/

theorem typeForks_iff {a : α → M} {B C : Set M} : TypeForks L a B C ↔ L.TypeForks a B C := Iff.rfl

theorem isSupersimple_iff {T : L.Theory} : IsSupersimple T ↔ T.IsSupersimple := Iff.rfl

theorem isIndiscernible_iff {A : Set M} {a : ℕ → α → M} :
    IsIndiscernible L A a ↔ L.IsIndiscernibleSeq A a :=
  isIndiscernibleSeq_iff_sameTypeOver.symm

theorem isMorleySequence_iff {A : Set M} {a : ℕ → α → M} :
    IsMorleySequence L A a ↔ L.IsMorleySequenceOver A a :=
  and_congr isIndiscernible_iff Iff.rfl

theorem isEnough_iff {A : Set M} {p : CompleteType L A α} {n : ℕ} : IsEnough p n ↔ p.IsBound n := by
  simp only [IsEnough, isIndiscernible_iff, isMorleySequence_iff]
  rfl

theorem fMb_eq {A : Set M} (p : CompleteType L A α) : FMb p = p.fMb := by
  simp only [FMb, isEnough_iff]
  rfl

theorem isAlgebraicClass_iff {D : Set M} {S : L.ImaginarySort M} {c : Quotient S.rel} :
    IsAlgebraicClass L D S.rel c ↔ (⟨S, c⟩ : L.Imaginary M) ∈ L.aclEq D := Iff.rfl

theorem hasAlgebraicForking_iff_library {A : Set M} {p : CompleteType L A α} :
    HasAlgebraicForking p ↔ p.HasAlgebraicForking := by
  refine forall₃_congr fun N _ e => forall₄_congr fun a B _ _ => ?_
  constructor
  · rintro ⟨n, E, c, hE, h₁, h₂, h₃⟩ heq
    exact h₃ (isAlgebraicClass_iff (S := ⟨n, E, hE⟩).2
      (heq.subset ⟨isAlgebraicClass_iff.1 h₁, isAlgebraicClass_iff.1 h₂⟩))
  · intro hne
    by_contra! hno
    refine hne (Set.Subset.antisymm ?_ (Set.subset_inter (aclEq_mono Set.subset_union_left)
      (aclEq_mono Set.subset_union_left)))
    rintro ⟨⟨n, E, hE⟩, c⟩ ⟨h₁, h₂⟩
    exact hno n E c hE h₁ h₂

theorem hasTrivialPregeometry_iff {A : Set M} {p : CompleteType L A α} :
    HasTrivialPregeometry p ↔ p.HasTrivialPregeometry := by
  have key {N : Type (max u v w u₁)} (X : Set (α → N)) :
      {y | ∃ x ∈ X, ∃ k, y = x k} = ⋃ x ∈ X, Set.range x := by
    ext y
    simp [eq_comm]
  simp only [HasTrivialPregeometry, key]
  rfl

theorem suRankGE_iff {n : ℕ} {M : Type (max u v)} [L.Structure M] {a : α → M} {C : Set M} :
    SURankGE L n a C ↔ L.SURankGE n a C := by
  induction n generalizing M with
  | zero => exact Iff.rfl
  | succ n ih =>
    simp only [SURankGE, Language.SURankGE, ih]
    rfl

theorem hasBoundedSURank_iff {T : L.Theory} : HasBoundedSURank T ↔ T.HasBoundedSURank := by
  simp only [HasBoundedSURank, suRankGE_iff]
  rfl

theorem isOmegaStable_iff {T : L.Theory} : IsOmegaStable T ↔ T.IsOmegaStable := Iff.rfl

/-- If the type of `x` is regular in the sense of the library, then it is regular in the sense of
`P0112.Challenge`. We need this only for the example. -/
theorem isRegular_of_library {L : Language.{0, 0}} {M : Type} [L.Structure M] {α : Type} {A : Set M}
    {p : CompleteType L A α} (h : p.IsRegular) {x : α → M} (hx : p.Realizes (.refl L M) x) :
    IsRegular L A x := by
  have hx' {N : Type} [L.Structure N] (e : M ↪ₑ[L] N) : p.Realizes e (e ∘ x) := hx.comp e
  refine ⟨?_, fun N _ e D y z hD hy hz h₁ h₂ => h.not_typeForks N e D y z hD
    ((hx' e).of_sameTypeOver fun φ => (hy φ).symm) ((hx' e).of_sameTypeOver fun φ => (hz φ).symm)
    h₁ h₂⟩
  obtain ⟨k, hk⟩ := h.exists_notMem_acl M (.refl L M) x hx
  refine ⟨k, fun S hS hxS hfin => hk (mem_acl_iff.2 ⟨S, ?_, hfin, hxS⟩)⟩
  rwa [show (ElementaryEmbedding.refl L M) '' A = A from Set.image_id A]

/-! ### Regular types

The main step of the proof is `FirstOrder.Language.HasWitness.of_two_of_isRegularSet` in
`Formalized.P0112.RegularTypes`. It is about a small model `C` in a monster model. Here we derive
from it the second theorem, which is about a set in an arbitrary model. -/

open Cardinal Set

/-- An isomorphism preserves and reflects that a formula forks. -/
theorem forks_equiv_iff {N : Type (max u v w)} [L.Structure N] (g : M ≃[L] N)
    {φ : L.Formula (α ⊕ β)} {b : β → M} {C : Set M} :
    φ.Forks (g ∘ b) (g '' C) ↔ φ.Forks b C := by
  constructor
  · rintro ⟨N₁, _, e, r, n, ψ, d, hd, hφ⟩
    refine ⟨N₁, inferInstance, e.comp g.toElementaryEmbedding, r, n, ψ, d, fun l => ?_, hφ⟩
    have := hd l
    rwa [← image_comp] at this
  · rintro ⟨N₁, _, e, r, n, ψ, d, hd, hφ⟩
    let e' := e.comp g.symm.toElementaryEmbedding
    have h (x : M) : e' (g x) = e x := congrArg e (g.symm_apply_apply x)
    have hb : e' ∘ g ∘ b = e ∘ b := funext fun i => h (b i)
    have hC : e' '' (g '' C) = e '' C := by rw [← image_comp]; exact image_congr fun x _ => h x
    exact ⟨N₁, inferInstance, e', r, n, ψ, d, by rwa [hC], by rwa [hb]⟩

/-- Independence is preserved and reflected by elementary embeddings into a structure in the
universe of the monster models. -/
theorem forkIndep_image_iff [Nonempty M] {N : Type (max u v w)} [L.Structure N] (f : M ↪ₑ[L] N)
    {A B C : Set M} : L.ForkIndep (f '' C) (f '' A) (f '' B) ↔ L.ForkIndep C A B := by
  obtain ⟨M', _, ⟨g⟩⟩ := exists_equiv_of_universe (L := L) M
  have : Nonempty M' := Nonempty.map g inferInstance
  have key {n m : ℕ} (φ : L.Formula (Fin n ⊕ Fin m)) (b : Fin m → M) :
      φ.Forks (f ∘ b) (f '' C) ↔ φ.Forks b C := by
    rw [← forks_equiv_iff g, ← Formula.forks_comp_iff (f.comp g.symm.toElementaryEmbedding)]
    congr! 1
    · ext x
      simp
    · ext x
      simp
  constructor
  · intro h n m φ a b ha hb hφ hf
    refine h φ (f ∘ a) (f ∘ b) (fun i => mem_image_of_mem f (ha i)) (fun i => ?_) ?_
      ((key φ b).2 hf)
    · rw [← image_union]
      exact mem_image_of_mem f (hb i)
    · rwa [← Sum.comp_elim, f.map_formula]
  · intro h n m φ a b ha hb hφ hf
    choose a' ha' haa' using ha
    rw [← image_union] at hb
    choose b' hb' hbb' using hb
    obtain rfl : f ∘ a' = a := funext haa'
    obtain rfl : f ∘ b' = b := funext hbb'
    rw [← Sum.comp_elim, f.map_formula] at hφ
    exact h φ a' b' ha' hb' hφ ((key φ b').1 hf)

/-- Two realizations of a complete type over `A` have the same type over `A`. -/
theorem sameTypeOver_of_realizes {A : Set M} {p : CompleteType L A α} {N : Type*} [L.Structure N]
    {e : M ↪ₑ[L] N} {a b : α → N} (ha : p.Realizes e a) (hb : p.Realizes e b) :
    L.SameTypeOver (e '' A) a b := by
  intro φ
  choose σ hσ hσ' using fun c : e '' A => c.2
  let ψ : L.Formula (α ⊕ A) := φ.relabel (Sum.map id fun c => ⟨σ c, hσ c⟩)
  have key (x : α → N) :
      ψ.Realize (Sum.elim x fun c : A => e c) ↔ φ.Realize (Sum.elim x fun c : e '' A => (c : N)) := by
    rw [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id,
      show (fun c : A => e c) ∘ (fun c : e '' A => (⟨σ c, hσ c⟩ : A)) = fun c : e '' A => (c : N) from
        funext hσ']
  rw [← key, ← key]
  rcases p.mem_or_not_mem ψ with h | h
  · exact iff_of_true (ha _ h) (hb _ h)
  · exact iff_of_false (Formula.realize_not.1 (ha _ h)) (Formula.realize_not.1 (hb _ h))

/-- **Independent realizations of regular types in a monster model**, over an arbitrary small set.
The library has this over a small model. -/
theorem hasWitness_of_two {𝕄 : Type w} [L.Structure 𝕄] {κ : Cardinal.{w}} [BigMonster L κ 𝕄]
    [RegularUncountable κ] [IsSimpleIn L 𝕄] {A : Set 𝕄} [SmallerThan κ A] {γ : Type u₁}
    [SmallerThan κ γ] {ι : Type u₂} [Finite ι] {b : γ → 𝕄} (π : γ → ι)
    (hb : L.IndepFam A fun i => b '' (π ⁻¹' {i}))
    (hreg : ∀ i, L.IsRegularSet κ A (b '' (π ⁻¹' {i}))) (h : L.HasWitness 2 A b) (m : ℕ) :
    L.HasWitness m A b := by
  obtain ⟨C, _, _, hAC, hC⟩ := exists_isModelSet_forkIndep L A (range b)
  have hu : (⋃ i, b '' (π ⁻¹' {i})) = range b := by
    rw [← image_iUnion, ← preimage_iUnion, iUnion_of_singleton, preimage_univ, image_univ]
  rw [← hasWitness_iff_of_forkIndep hAC (ForkIndep.symm hC)] at h ⊢
  refine HasWitness.of_two_of_isRegularSet π ?_ (fun i => ?_) h m
  · have := hb.ascend (D := C) (by rw [hu]; exact ForkIndep.symm hC)
    rwa [union_eq_right.2 hAC] at this
  · exact (hreg i).of_forkIndep hAC ((ForkIndep.symm hC).mono_left (image_subset_range _ _))

/-- Regular types in the sense of `P0112.Challenge` are regular in a monster model in the sense of
the library. -/
theorem IsRegular.isRegularSet [Nonempty M] {α : Type w} {A : Set M} {x : α → M}
    (h : IsRegular L A x) {𝕄 : Type (max u v w)} [L.Structure 𝕄] {κ : Cardinal.{max u v w}}
    [BigMonster L κ 𝕄] [RegularUncountable κ] (g : M ↪ₑ[L] 𝕄) [SmallerThan κ (g '' A)] :
    L.IsRegularSet κ (g '' A) (range (g ∘ x)) where
  not_forkIndep_self hself := by
    -- some entry is not algebraic, so it has infinitely many conjugates
    obtain ⟨k, hk⟩ := h.1
    have hx : g (x k) ∉ L.acl 𝕄 (g '' A) := fun hx =>
      have ⟨S, hS, hfin, hxS⟩ := mem_acl_iff.1 (g.mem_acl_image_iff.1 hx)
      hk S hS hxS hfin
    have hinf : {c | ∃ σ : 𝕄 ≃[L] 𝕄, (∀ a ∈ g '' A, σ a = a) ∧ σ (g (x k)) = c}.Infinite :=
      fun hf => hx (((BigMonster.isMonster (L := L) (𝕄 := 𝕄)).mem_acl_iff_finite_orbit
        RegularUncountable.aleph0_lt.le (SmallerThan.mk_lt κ _)).2 hf)
    let c := hinf.natEmbedding
    -- the formula `v = c` divides
    let φ : L.Formula (Fin 1 ⊕ Fin 1) := (Term.var (.inl 0)).equal (Term.var (.inr 0))
    have hφ (y z : 𝕄) : φ.Realize (Sum.elim (fun _ => y) fun _ => z) ↔ y = z := by
      simp [φ, Formula.realize_equal]
    refine hself φ (fun _ => g (x k)) (fun _ => g (x k)) (fun _ => ⟨k, rfl⟩)
      (fun _ => .inr ⟨k, rfl⟩) ((hφ _ _).2 rfl) ?_
    refine Formula.Divides.forks (Formula.divides_iff_exists_conjOver.2
      ⟨2, fun i _ => c i, fun i => ?_, fun s hs ⟨y, hy⟩ => ?_⟩)
    · obtain ⟨σ, hσ, h'⟩ := (c i).2
      exact ⟨σ, hσ, funext fun _ => h'⟩
    · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 hs
      have h₁ := hy i (by simp)
      have h₂ := hy j (by simp)
      rw [show y = fun _ => y 0 from funext fun k => by rw [Subsingleton.elim k 0], hφ] at h₁ h₂
      exact hij (c.injective (Subtype.ext (h₁.symm.trans h₂)))
  forkIndep D _ hD τ hτ h₁ h₂ := by
    rw [← range_comp] at h₂ ⊢
    have hun : g '' A ∪ D = D := union_eq_right.2 hD
    rw [forkIndep_range_iff, hun] at h₁ h₂
    exact forkIndep_range_iff.2 (h.2 𝕄 g D (g ∘ x) (τ ∘ g ∘ x) hD (fun _ => Iff.rfl)
      (ConjOver.sameTypeOver ⟨τ, hτ, rfl⟩).symm h₁ (not_not.1 h₂))

/-- If one term is not enough, then no finite number of terms is. -/
theorem not_isBound_of_isRegular {T : L.Theory} (hT : T.IsSimple) [Nonempty M] [M ⊨ T]
    {A : Set M} {n : ℕ} {α : Fin n → Type w} {b : ∀ i, α i → M}
    (hb : ∀ i, ¬ TypeForks L (b i) (A ∪ {x | ∃ j ≠ i, ∃ k, x = b j k}) A)
    (hreg : ∀ i, IsRegular L A (b i)) {p : CompleteType L A (Σ i, α i)}
    (hp : p.Realizes (.refl L M) fun q => b q.1 q.2) (h : ¬ p.IsBound 1) (m : ℕ) :
    ¬ p.IsBound m := by
  simp only [CompleteType.IsBound, not_forall] at h
  obtain ⟨N, _, e, a, ha, hind, hmor, hfork⟩ := h
  have : Nonempty N := Nonempty.map e inferInstance
  -- we go to a monster model
  obtain ⟨𝕄, _, f, κ, _, _, _, _⟩ := exists_elementaryEmbedding_bigMonster.{u, v, w, w} (L := L) N
    (e '' A) (Σ i, α i)
  let g : M ↪ₑ[L] 𝕄 := f.comp e
  have himage : g '' A = f '' (e '' A) := image_comp f e A
  have : SmallerThan κ (g '' A) := by rwa [himage]
  have : Nonempty 𝕄 := Nonempty.map f inferInstance
  have : 𝕄 ⊨ T := (g.theory_model_iff T).1 inferInstance
  have := hT.isSimpleIn (𝕄 := 𝕄)
  -- there the sequence is a `2`-witness for the type of the tuple `b'` that consists of the `bᵢ`
  let b' : (Σ i, α i) → 𝕄 := g ∘ fun q => b q.1 q.2
  have hw : L.HasWitness 2 (g '' A) b' := by
    refine HasWitness.of_conjOver (a := f ∘ a 0) ?_ (conjOver_iff_sameTypeOver.2
      (sameTypeOver_of_realizes (e := g) ((ha 0).comp f) (hp.comp g)))
    rw [himage]
    have hind' := (isIndiscernibleSeq_comp_iff f).2 hind
    refine ⟨fun i => f ∘ a i, hind', fun i => hind'.conjOver 0 i, fun i hi => ?_, fun hall => ?_⟩
    · rw [range_comp, ← image_entries_elementaryEmbedding,
        FirstOrder.Language.forkIndep_image_iff]
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · have h₀ : HasExistenceIn L 𝕄 := inferInstance
        have := h₀.forkIndep_empty (f '' (e '' A)) (f '' range (a 0))
        rw [← image_empty f, FirstOrder.Language.forkIndep_image_iff] at this
        convert this
        simp
      · rw [forkIndep_range_iff]
        convert hfork using 4
        ext x
        simp [eq_comm]
    · refine hmor (isMorleySequenceOver_iff.2 ⟨hind, fun i => ?_⟩)
      have := hall i
      rwa [range_comp, ← image_entries_elementaryEmbedding,
        FirstOrder.Language.forkIndep_image_iff] at this
  -- the blocks of `b'` are independent and have regular types
  have hblock (i : Fin n) : b' '' (Sigma.fst ⁻¹' {i}) = range (g ∘ b i) := by
    ext y
    constructor
    · rintro ⟨⟨_, k⟩, rfl, rfl⟩
      exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨⟨i, k⟩, rfl, rfl⟩
  have hfam : L.IndepFam (g '' A) fun i => b' '' (Sigma.fst ⁻¹' {i}) := by
    simp only [hblock]
    have (i : Fin n) : SmallerThan κ (α i) :=
      .of_injective (fun k => (⟨i, k⟩ : Σ i, α i)) sigma_mk_injective
    refine IndepFam.of_forall_ne fun i => ?_
    have h₁ := (forkIndep_image_iff g).2 (forkIndep_range_iff.2 (hb i))
    rw [← range_comp] at h₁
    refine h₁.mono_right ?_
    refine iUnion₂_subset fun j hj => ?_
    rintro _ ⟨k, rfl⟩
    exact ⟨_, ⟨j, hj, k, rfl⟩, rfl⟩
  -- so there is an `(m + 1)`-witness
  obtain ⟨c, hc₁, hc₂, hc₃, hc₄⟩ := hasWitness_of_two Sigma.fst hfam
    (fun i => by rw [hblock]; exact (hreg i).isRegularSet g) hw (m + 1)
  intro hm
  refine (forkIndep_range_iff.1 (hc₃ m m.lt_succ_self)) ?_
  have := hm 𝕄 g c (fun i => (hp.comp g).of_sameTypeOver (hc₂ i).sameTypeOver) hc₁
    (fun h => hc₄ (isMorleySequenceOver_iff.1 h).2)
  convert this using 2
  ext x
  simp [mem_entries, eq_comm]

/-! ### The theorems -/

theorem fMb_eq_one_or_eq_top {T : L.Theory} (hT : IsSupersimple T) [Nonempty M] [M ⊨ T] {A : Set M}
    (p : CompleteType L A α) : FMb p = 1 ∨ FMb p = ⊤ := by
  rw [fMb_eq]
  exact question_4_14 L hT p

theorem fMb_eq_one_or_eq_top_of_isRegular {T : L.Theory} (hT : T.IsSimple) [Nonempty M] [M ⊨ T]
    {A : Set M} {n : ℕ} {α : Fin n → Type w} (b : ∀ i, α i → M)
    (hb : ∀ i, ¬ TypeForks L (b i) (A ∪ {x | ∃ j ≠ i, ∃ k, x = b j k}) A)
    (hreg : ∀ i, IsRegular L A (b i)) (p : CompleteType L A (Σ i, α i))
    (hp : p.Realizes (.refl L M) fun q => b q.1 q.2) : FMb p = 1 ∨ FMb p = ⊤ := by
  rw [fMb_eq]
  by_cases h : p.IsBound 1
  · exact .inl (by exact_mod_cast CompleteType.fMb_eq_iff.2 ⟨⟨le_rfl, h⟩, fun m hm => hm.1⟩)
  · exact .inr (CompleteType.fMb_eq_top_iff.2 fun m _ => not_isBound_of_isRegular hT hb hreg hp h m)

theorem hasAlgebraicForking_iff {T : L.Theory} (hT : IsSupersimple T) (hT' : HasBoundedSURank T)
    [Nonempty M] [M ⊨ T] {A : Set M} (p : CompleteType L A α) :
    HasAlgebraicForking p ↔ FMb p = 1 := by
  rw [hasAlgebraicForking_iff_library, fMb_eq]
  exact hasAlgebraicForking_iff_fMb_eq_one hT (hasBoundedSURank_iff.1 hT') p

theorem exists_isRegular_not_hasAlgebraicForking :
    ∃ (L : Language.{0, 0}) (T : L.Theory) (M : Type) (_ : L.Structure M) (_ : Nonempty M)
      (_ : M ⊨ T) (x : Fin 1 → M) (p : CompleteType L (∅ : Set M) (Fin 1)),
      T.IsComplete ∧ IsOmegaStable T ∧ IsSupersimple T ∧ p.Realizes (.refl L M) x ∧
        IsRegular L ∅ x ∧ FMb p = 1 ∧ ¬ HasTrivialPregeometry p ∧ ¬ HasAlgebraicForking p := by
  have hx : Space.genericType.Realizes (.refl Space.lang Space.Std)
      (fun _ => Finsupp.single (Sum.inr 0) 1) := fun _ hφ => hφ
  refine ⟨Space.lang, Space.theory, Space.Std, inferInstance, inferInstance, inferInstance, _,
    Space.genericType, completeTheory.isComplete _ _, Space.isOmegaStable,
    Space.isOmegaStable.isSupersimple, hx, isRegular_of_library Space.isRegular_genericType hx, ?_,
    ?_, ?_⟩
  · rw [fMb_eq]
    exact Space.fMb_genericType
  · rw [hasTrivialPregeometry_iff]
    exact Space.not_hasTrivialPregeometry_genericType
  · rw [hasAlgebraicForking_iff_library]
    exact Space.not_hasAlgebraicForking_genericType

end P0112
