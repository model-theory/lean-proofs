module

public import Formalized.Common.Hyperimaginary.Forking
public import Formalized.P0041

/-!
# A simple 1-based theory that does not eliminate hyperimaginaries

The theorems of `P0041.Challenge` with their proofs. This file has three parts: the definitions of
`P0041.Challenge` that are written for that file, word for word; proofs that they agree with the
definitions of the library in `Formalized.Common.Hyperimaginary`; and the theorems, which are proved
in `Formalized.P0041`. The other definitions of `P0041.Challenge` are those of the library, in
`Formalized.Common.Forking`, `Formalized.Common.Monster`, `Formalized.Common.Monster.Types`,
`Formalized.Common.Hyperimaginary` and the library TauCeti. The comparison of the two files checks
that they are the same.

The second part also has a theorem that is not needed for the proof: for tuples of elements,
independence as it is defined here is the usual notion of nonforking
(`P0041.independent_iff_not_forksOver`).
-/

@[expose] public section

open Cardinal FirstOrder FirstOrder.Language

namespace P0041

/-! ### The definitions of `P0041.Challenge` -/

/-- The hyperimaginaries of a structure `M` in `Type 1` that are given by small tuples. -/
abbrev Hyp (L : Language.{0, 0}) (M : Type 1) [L.Structure M] := Hyperimaginary.{0, 0, 1, 0} L M

variable {L : Language.{0, 0}} {M : Type 1} [L.Structure M]

/-- The image of the hyperimaginary `e` under the automorphism `σ`: if `e` is the class of `a`, then
the image is the class of `σ a`. (`Quotient.out` chooses a representative `a` of the class. The
image does not depend on the choice, because automorphisms preserve sets that are type-definable
without parameters.) -/
noncomputable def image (σ : M ≃[L] M) (e : Hyp L M) : Hyp L M :=
  Hyperimaginary.of e.sort (σ ∘ e.cls.out)

/-- The hyperimaginary `e` is **eliminable**: it is interdefinable with a sequence `s` of
imaginaries, that is, an automorphism fixes `e` if and only if it fixes all members of `s`.
(D. Palacín and F. O. Wagner, Definition 2.2.) -/
def IsEliminable (e : Hyp L M) : Prop :=
  ∃ (I : Type) (s : I → Hyp L M), (∀ i, (s i).IsImaginary) ∧
    ∀ σ : M ≃[L] M, image σ e = e ↔ ∀ i, image σ (s i) = s i

/-- The theory `T` **eliminates hyperimaginaries**: in its monster models, all hyperimaginaries are
eliminable. -/
def EliminatesHyperimaginaries (T : L.Theory) : Prop :=
  ∀ 𝕄 : Theory.ModelType.{0, 0, 1} T, L.IsMonster univ.{0, 1} 𝕄 → ∀ e : Hyp L 𝕄, IsEliminable e

/-! ### 1-based theories -/

/-- The automorphism `σ` fixes each member of the set `A` of hyperimaginaries. -/
def FixesAll (σ : M ≃[L] M) (A : Set (Hyp L M)) : Prop := ∀ e ∈ A, image σ e = e

/-- The **bounded closure** of the set `A` of hyperimaginaries: all hyperimaginaries that have only
a small number of conjugates over `A`. (E. Casanovas, Definition 15.8.) -/
def bdd (A : Set (Hyp L M)) : Set (Hyp L M) :=
  {e | Small.{0} {e' | ∃ σ : M ≃[L] M, FixesAll σ A ∧ image σ e = e'}}

/-- The sequence `b₀, b₁, …` of families of hyperimaginaries is **indiscernible** over `S`: any two
finite subsequences `b_{i₁}, …, b_{iₙ}` and `b_{j₁}, …, b_{jₙ}`, with increasing indices, are
conjugate by an automorphism over `S`. (E. Casanovas, Definition 16.1.) -/
def IndiscernibleOver (S : Set (Hyp L M)) {B : Set (Hyp L M)} (b : ℕ → B → Hyp L M) : Prop :=
  ∀ (n : ℕ) (i j : Fin n ↪o ℕ),
    ∃ σ : M ≃[L] M, FixesAll σ S ∧ ∀ m x, image σ (b (i m) x) = b (j m) x

/-- The type of `A` over `S ∪ B` **does not divide** over `S`: for each sequence `b` that is
indiscernible over `S` and starts with `B` there is a set `A'` such that `A'` together with any
member of the sequence has the same type over `S` as `A` together with `B`. Here the automorphism
`τ n` over `S` maps `A` to `A'` and `B` to `bₙ`. (E. Casanovas, Definition 16.5, Remark 16.7.) -/
def NotDivides (A S B : Set (Hyp L M)) : Prop :=
  ∀ b : ℕ → B → Hyp L M, (∀ e, b 0 e = e) → IndiscernibleOver S b →
    ∃ τ : ℕ → M ≃[L] M, ∀ n, FixesAll (τ n) S ∧ (∀ e : B, image (τ n) e = b n e) ∧
      ∀ e ∈ A, image (τ n) e = image (τ 0) e

/-- `A` and `B` are **independent** over `S`: the type of `A` over `S ∪ B` does not fork over `S`.
That is, for each small set `B' ⊇ B` there is a set with the same type over `S ∪ B` as `A` whose
type over `S ∪ B'` does not divide over `S`. (In simple theories this is the independence of
E. Casanovas, Definition 16.5, because there a type forks if and only if it divides.) -/
def Independent (A S B : Set (Hyp L M)) : Prop :=
  ∀ B' : Set (Hyp L M), Small.{0} B' → B ⊆ B' →
    ∃ σ : M ≃[L] M, FixesAll σ (S ∪ B) ∧ NotDivides (image σ '' A) S B'

/-- The simple theory `T` is **1-based**: in its monster models, any two small sets `A` and `B` of
hyperimaginaries are independent over the intersection of their bounded closures. (For types see
F. O. Wagner, *Some remarks on one-basedness*, J. Symb. Log. 69 (2004), arXiv:1904.06054v1,
Section 1 and Remark 4.) -/
def IsOneBased (T : L.Theory) : Prop :=
  ∀ 𝕄 : Theory.ModelType.{0, 0, 1} T, L.IsMonster univ.{0, 1} 𝕄 →
    ∀ A B : Set (Hyp L 𝕄), Small.{0} A → Small.{0} B → Independent A (bdd A ∩ bdd B) B

/-! ### They agree with the definitions of the library

In the library the image of a hyperimaginary under an automorphism is defined as a map on the
classes, and the other definitions are the same with this image. -/

theorem image_eq_map (σ : M ≃[L] M) (e : Hyp L M) : image σ e = e.map σ :=
  (Hyperimaginary.map_eq_of σ e).symm

theorem isEliminable_iff (e : Hyp L M) : IsEliminable e ↔ Hyperimaginary.IsEliminable e := by
  simp only [IsEliminable, image_eq_map]
  rfl

theorem eliminatesHyperimaginaries_iff (T : L.Theory) :
    EliminatesHyperimaginaries T ↔ T.EliminatesHyperimaginaries := by
  simp only [EliminatesHyperimaginaries, isEliminable_iff]
  rfl

theorem fixesAll_iff (σ : M ≃[L] M) (A : Set (Hyp L M)) :
    FixesAll σ A ↔ FirstOrder.Language.FixesAll σ A := by
  simp only [FixesAll, image_eq_map]
  rfl

theorem bdd_eq (A : Set (Hyp L M)) : bdd A = FirstOrder.Language.bdd A := by
  simp only [bdd, image_eq_map, fixesAll_iff]
  rfl

theorem indiscernibleOver_iff (S : Set (Hyp L M)) {B : Set (Hyp L M)} (b : ℕ → B → Hyp L M) :
    IndiscernibleOver S b ↔ FirstOrder.Language.IndiscernibleOver S b := by
  simp only [IndiscernibleOver, image_eq_map, fixesAll_iff]
  rfl

theorem notDivides_iff (A S B : Set (Hyp L M)) :
    NotDivides A S B ↔ FirstOrder.Language.NotDivides A S B := by
  simp only [NotDivides, image_eq_map, fixesAll_iff, indiscernibleOver_iff]
  rfl

theorem independent_iff (A S B : Set (Hyp L M)) :
    Independent A S B ↔ FirstOrder.Language.Independent A S B := by
  have h (σ : M ≃[L] M) : image σ '' A = Hyperimaginary.map σ '' A :=
    Set.image_congr fun e _ => image_eq_map σ e
  simp only [Independent, fixesAll_iff, notDivides_iff, h]
  rfl

theorem isOneBased_iff (T : L.Theory) : IsOneBased T ↔ T.IsOneBased := by
  simp only [IsOneBased, independent_iff, bdd_eq]
  rfl

/-- **Independence is nonforking.** Let `a` be a small tuple of elements of a monster model. The set
of its members is independent of `B` over `S` if and only if the type of `a` over `S ∪ B` does not
fork over `S`, that is, if it does not imply a disjunction of finitely many formulas each of which
divides over `S`. Here `B` is a small set of hyperimaginaries, and `S` is contained in the bounded
closure of a small set, like the sets `bdd A ∩ bdd B` in the definition of 1-based theories. -/
theorem independent_iff_not_forksOver {𝕄 : Type 1} [L.Structure 𝕄] [Nonempty 𝕄]
    [Small.{0} L.Symbols] (h : L.IsMonster univ.{0, 1} 𝕄) {A S B : Set (Hyp L 𝕄)} [Small.{0} A]
    [Small.{0} B] (hS : S ⊆ bdd A) {α : Type} (a : α → 𝕄) :
    Independent (Hyperimaginary.ofElem '' Set.range a) S B ↔ ¬ ForksOver S B a :=
  (independent_iff _ S B).trans
    (h.independent_iff_not_forksOver_of_subset_bdd (hS.trans (bdd_eq A).subset))

/-! ### The theorems -/

theorem exists_simple_oneBased_not_eliminable :
    ∃ (L : Language.{0, 0}) (T : L.Theory), Countable L.Symbols ∧ T.IsComplete ∧
      (∀ (n : ℕ) (φ : L.Formula (Fin n)), ∃ ψ : L.Formula (Fin n), ψ.IsQF ∧ φ ⇔[T] ψ) ∧
      T.IsSimple ∧ IsOneBased T ∧
      (∃ 𝕄 : Theory.ModelType.{0, 0, 1} T, Infinite 𝕄 ∧ L.IsMonster univ.{0, 1} 𝕄) ∧
      ∀ 𝕄 : Theory.ModelType.{0, 0, 1} T, L.IsMonster univ.{0, 1} 𝕄 →
        ∃ E : HyperSort.{0, 0, 1, 0} L 𝕄, Nonempty (Unique E.Index) ∧ #(Quotient E.rel) = 𝔠 ∧
          ∀ a : E.Index → 𝕄, ¬ IsEliminable (Hyperimaginary.of E a) := by
  obtain ⟨L, T, hL, hT, hQE, hS, h1, hM, hE⟩ := exists_isSimple_isOneBased_not_isEliminable
  refine ⟨L, T, hL, hT, fun _ φ => (T.isQFEquivalent_iff φ).1
    ((Theory.hasQuantifierElimination_iff T).1 hQE φ), hS, (isOneBased_iff T).2 h1, hM, ?_⟩
  simpa only [isEliminable_iff] using hE

theorem not_all_simple_eliminate :
    ¬ ∀ (L : Language.{0, 0}) (T : L.Theory), T.IsComplete → T.IsSimple →
      EliminatesHyperimaginaries T := by
  simpa only [eliminatesHyperimaginaries_iff] using not_forall_isSimple_eliminatesHyperimaginaries

theorem not_all_oneBased_eliminate :
    ¬ ∀ (L : Language.{0, 0}) (T : L.Theory), T.IsComplete → T.IsSimple → IsOneBased T →
      EliminatesHyperimaginaries T := by
  simpa only [eliminatesHyperimaginaries_iff, isOneBased_iff] using
    not_forall_isOneBased_eliminatesHyperimaginaries

end P0041
