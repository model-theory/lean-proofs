module

public import Formalized.P0111
import Formalized.Common.Indiscernible

/-!
# A countably categorical simple theory that is not low

The theorems of `P0111.Challenge` with their proofs. The definitions of simple, NTP₂ and NSOP₁
theories, of monster models and of hyperimaginaries are those of the library
(`Formalized/Common/Forking.lean`, `Formalized/Common/Monster.lean`,
`Formalized/Common/Hyperimaginary.lean`) and of TauCeti, word for word. For low theories the
statement file has its own, shorter definitions; they are repeated here, and `P0111.isLow_iff` shows
that they say the same as the definition of the library (`Formalized/P0111/Low.lean`), where an
infinite set of formulas is consistent if one tuple in an elementary extension satisfies all of
them. The same is done for the definitions in the namespace `P0111` that are about hyperimaginaries.
-/

@[expose] public section

open Cardinal FirstOrder FirstOrder.Language

universe u v w u₁ u₂

namespace P0111

/-! ### The definitions of `P0111.Challenge` -/

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {α : Type u₁} {β : Type u₂}

variable (L) in
/-- The sequence `b₀, b₁, …` of tuples in `M` is **indiscernible** (over the empty set): for all
numbers `i₁ < … < iₙ` and `j₁ < … < jₙ`, the tuple that consists of `b_{i₁}, …, b_{iₙ}` and the
tuple that consists of `b_{j₁}, …, b_{jₙ}` satisfy the same formulas without parameters. In Lean `q`
is a pair of the number `q.1` of a term and the index `q.2` of an entry of this term. -/
def IsIndiscernible (b : ℕ → β → M) : Prop :=
  ∀ (n : ℕ) (i j : Fin n → ℕ), StrictMono i → StrictMono j → ∀ φ : L.Formula (Fin n × β),
    φ.Realize (fun q => b (i q.1) q.2) ↔ φ.Realize (fun q => b (j q.1) q.2)

/-- The set of the formulas `φ(x; b₀), φ(x; b₁), …` is **consistent**: any finitely many of them
have a common solution in `M`. By compactness this is the case if and only if all of them have a
common solution in some elementary extension of `M`. -/
def IsConsistent (φ : L.Formula (α ⊕ β)) (b : ℕ → β → M) : Prop :=
  ∀ s : Finset ℕ, ∃ a : α → M, ∀ i ∈ s, φ.Realize (Sum.elim a (b i))

/-- The set of the formulas `φ(x; b₀), φ(x; b₁), …` is **`k`-inconsistent**: no `k` of them have a
common solution in `M`. -/
def IsKInconsistent (k : ℕ) (φ : L.Formula (α ⊕ β)) (b : ℕ → β → M) : Prop :=
  ∀ s : Finset ℕ, s.card = k → ¬ ∃ a : α → M, ∀ i ∈ s, φ.Realize (Sum.elim a (b i))

/-- The theory `T` is **low**: for every formula `φ(x; y)` in finitely many variables there is a
number `k` such that, for every indiscernible sequence `b₀, b₁, …` in a model of `T`, the set of the
formulas `φ(x; b₀), φ(x; b₁), …` is `k`-inconsistent if it is not consistent. (I. Ben-Yaacov,
A. Pillay and E. Vassiliev, Definition 2.1.) -/
def IsLow (T : L.Theory) : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), ∃ k : ℕ,
    ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T] (b : ℕ → Fin n → M),
      IsIndiscernible L b → ¬ IsConsistent φ b → IsKInconsistent k φ b

/-! They agree with the definitions of the library. -/

/-- The statement file defines indiscernible sequences without parameters. -/
theorem isIndiscernible_iff {b : ℕ → β → M} :
    IsIndiscernible L b ↔ L.IsIndiscernibleSeq ∅ b :=
  isIndiscernibleSeq_empty_iff.symm

/-- The two definitions of low theories agree, by compactness. -/
theorem isLow_iff {T : L.Theory} : IsLow T ↔ T.IsLow := by
  refine forall₃_congr fun m n φ => exists_congr fun k => ?_
  refine forall_congr' fun M => forall₄_congr fun _ _ _ b => ?_
  exact imp_congr isIndiscernible_iff
    (imp_congr (not_congr Formula.isConsistentAlong_iff.symm) Iff.rfl)

/-! ### Hyperimaginaries in monster models -/

section Hyperimaginaries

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
(D. Palacín and F. O. Wagner, arXiv:1006.5526v5, Definition 2.2.) -/
def IsEliminable (e : Hyp L M) : Prop :=
  ∃ (I : Type) (s : I → Hyp L M), (∀ i, (s i).IsImaginary) ∧
    ∀ σ : M ≃[L] M, image σ e = e ↔ ∀ i, image σ (s i) = s i

/-- The theory `T` **eliminates hyperimaginaries**: in its monster models, all hyperimaginaries are
eliminable. -/
def EliminatesHyperimaginaries (T : L.Theory) : Prop :=
  ∀ 𝕄 : Theory.ModelType.{0, 0, 1} T, L.IsMonster univ.{0, 1} 𝕄 → ∀ e : Hyp L 𝕄, IsEliminable e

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

/-! ### Ample theories -/

/-- The simple theory `T` is **`n`-ample**: some monster model of `T` contains a small set `A` and
small tuples `a₀, …, aₙ` of hyperimaginaries with the following properties.

* `aₙ` and `a₀` are not independent over `A`.
* For `1 ≤ i < n`, `aₙ` is independent from `a₀, …, aᵢ₋₁` over `A, aᵢ`.
* For `i < n`, the intersection of `bdd (A, a₀, …, aᵢ₋₁, aᵢ)` and `bdd (A, a₀, …, aᵢ₋₁, aᵢ₊₁)` is
  `bdd (A, a₀, …, aᵢ₋₁)`.

Only the set of the members of a tuple matters here. So the tuples `aᵢ` are sets, and only the sets
`aᵢ` with `i ≤ n` are used. (This is the definition of A. Pillay, as it is explained in D. Palacín
and F. O. Wagner, *Ample thoughts*, J. Symb. Log. 78 (2013), arXiv:1104.0179v5, Remark 4.2. In the
variant that is used there, Definition 4.1, the second condition is stronger. So a theory that is
not `n`-ample here is not `n`-ample in that sense either.) -/
def IsAmple (T : L.Theory) (n : ℕ) : Prop :=
  ∃ 𝕄 : Theory.ModelType.{0, 0, 1} T, L.IsMonster univ.{0, 1} 𝕄 ∧
    ∃ (A : Set (Hyp L 𝕄)) (a : ℕ → Set (Hyp L 𝕄)), Small.{0} A ∧ (∀ i, Small.{0} (a i)) ∧
      ¬ Independent (a n) A (a 0) ∧
      (∀ i, 1 ≤ i → i < n → Independent (a n) (A ∪ a i) (⋃ j < i, a j)) ∧
      ∀ i < n, bdd ((A ∪ ⋃ j < i, a j) ∪ a i) ∩ bdd ((A ∪ ⋃ j < i, a j) ∪ a (i + 1)) =
        bdd (A ∪ ⋃ j < i, a j)

/-! ### Canonical bases -/

variable (L M) in
/-- The sort of the elements of `M`: tuples with one entry, modulo equality. The last field is a
proof that equality is type-definable: it is defined by one formula. -/
def elementSort : HyperSort.{0, 0, 1, 0} L M where
  Index := PUnit
  rel := ⟨Eq, eq_equivalence⟩
  typeDefinable := by
    refine ⟨{_}, fun Y hY => ?_, (Set.sInter_singleton _).symm⟩
    rw [Set.mem_singleton_iff.1 hY, Set.empty_definable_iff]
    refine ⟨(Term.var (Sum.inl PUnit.unit)).equal (Term.var (Sum.inr PUnit.unit)), ?_⟩
    ext x
    refine Iff.trans ?_ (Formula.realize_equal ..).symm
    exact ⟨fun h => congrFun h PUnit.unit, fun h => funext fun _ => h⟩

/-- The element `x`, regarded as a hyperimaginary. -/
def element (x : M) : Hyp L M := Hyperimaginary.of (elementSort L M) fun _ => x

/-- The set `C` of hyperimaginaries is **definably closed**: it contains all hyperimaginaries that
are fixed by all automorphisms over `C`. -/
def IsDefinablyClosed (C : Set (Hyp L M)) : Prop :=
  ∀ e : Hyp L M, (∀ σ : M ≃[L] M, FixesAll σ C → image σ e = e) → e ∈ C

/-- The tuples `x` and `y` have the same **Lascar strong type** over the set `C` of
hyperimaginaries: they are equivalent with respect to every equivalence relation on tuples that is
invariant under the automorphisms over `C` and has only a small number of classes. -/
def SameLascarType (C : Set (Hyp L M)) (x y : α → M) : Prop :=
  ∀ E : Setoid (α → M), (∀ σ : M ≃[L] M, FixesAll σ C → ∀ x y, E x y → E (σ ∘ x) (σ ∘ y)) →
    Small.{0} (Quotient E) → E x y

/-- The set `C` of hyperimaginaries has the properties that are required of the canonical base of
the tuple `a` over the set `B`, apart from minimality: it is a definably closed subset of `bdd B`,
`a` is independent from `B` over `C`, and all realizations of the type of `a` over `C` have the same
Lascar strong type over `C`. -/
structure IsBase (C : Set (Hyp L M)) (a : α → M) (B : Set (Hyp L M)) : Prop where
  /-- It is a subset of the bounded closure of `B`. -/
  subset_bdd : C ⊆ bdd B
  /-- It is definably closed. -/
  isDefinablyClosed : IsDefinablyClosed C
  /-- The tuple `a` is independent from `B` over `C`. -/
  independent : Independent (element '' Set.range a) C B
  /-- The type of `a` over `C` is a Lascar strong type. -/
  sameLascarType : ∀ σ : M ≃[L] M, FixesAll σ C → SameLascarType C a (σ ∘ a)

/-- The set `C` is the **canonical base** `Cb(a/B)`: it is the smallest set with the properties in
`P0111.IsBase`. (D. Palacín and F. O. Wagner, arXiv:1006.5526v5, Section 3.) -/
structure IsCanonicalBase (C : Set (Hyp L M)) (a : α → M) (B : Set (Hyp L M)) : Prop
    extends IsBase C a B where
  /-- It is contained in every other set with these properties. -/
  subset_of_isBase : ∀ C' : Set (Hyp L M), IsBase C' a B → C ⊆ C'

/-- A hyperimaginary is **quasi-finitary** if it is bounded over a finite set of elements. -/
def IsQuasiFinitary (e : Hyp L M) : Prop := ∃ F : Set M, F.Finite ∧ e ∈ bdd (element '' F)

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

theorem isAmple_iff (T : L.Theory) (n : ℕ) : IsAmple T n ↔ T.IsAmple n := by
  simp only [IsAmple, independent_iff, bdd_eq]
  rfl

theorem element_eq (x : M) : (element x : Hyp L M) = Hyperimaginary.ofElem x := rfl

theorem isDefinablyClosed_iff (C : Set (Hyp L M)) :
    IsDefinablyClosed C ↔ FirstOrder.Language.IsDefinablyClosed C := by
  simp only [IsDefinablyClosed, image_eq_map, fixesAll_iff]
  rfl

theorem sameLascarType_iff (C : Set (Hyp L M)) (x y : α → M) :
    SameLascarType C x y ↔ SameLascarTypeOver C x y := by
  simp only [SameLascarType, fixesAll_iff]
  rfl

theorem isBase_iff (C : Set (Hyp L M)) (a : α → M) (B : Set (Hyp L M)) :
    IsBase C a B ↔ IsBaseOver C a B := by
  have h : (element '' Set.range a : Set (Hyp L M)) = Hyperimaginary.ofElem '' Set.range a := rfl
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    rw [bdd_eq] at h₁
    rw [isDefinablyClosed_iff] at h₂
    rw [independent_iff, h] at h₃
    exact ⟨h₁, h₂, h₃, fun σ hσ => (sameLascarType_iff ..).1 (h₄ σ ((fixesAll_iff σ C).2 hσ))⟩
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    rw [← bdd_eq] at h₁
    rw [← isDefinablyClosed_iff] at h₂
    rw [← h, ← independent_iff] at h₃
    exact ⟨h₁, h₂, h₃, fun σ hσ => (sameLascarType_iff ..).2 (h₄ σ ((fixesAll_iff σ C).1 hσ))⟩

theorem isCanonicalBase_iff (C : Set (Hyp L M)) (a : α → M) (B : Set (Hyp L M)) :
    IsCanonicalBase C a B ↔ IsCanonicalBaseOver C a B := by
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨(isBase_iff ..).1 h₁, fun C' h => h₂ C' ((isBase_iff ..).2 h)⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨(isBase_iff ..).2 h₁, fun C' h => h₂ C' ((isBase_iff ..).1 h)⟩

theorem isQuasiFinitary_iff (e : Hyp L M) :
    IsQuasiFinitary e ↔ FirstOrder.Language.IsQuasiFinitary e := by
  simp only [IsQuasiFinitary, bdd_eq]
  rfl

end Hyperimaginaries

/-! ### The theorems -/

/-- If the sequences of the theorem exist for a graph, then its theory is not low. -/
theorem not_isLow_of_sequences (G : SimpleGraph ℕ) : letI := G.structure
    (∀ k₀ : ℕ, ∃ k ≥ k₀, ∃ y : ℕ → ℕ, Function.Injective y ∧
      Language.graph.IsIndiscernibleSeq ∅ (fun j (_ : Fin 1) => y j) ∧
      (∀ s : Finset ℕ, s.card = k → ∃ x, ∀ j ∈ s, G.Adj x (y j)) ∧
      ∀ s : Finset ℕ, s.card = k + 1 → ¬ ∃ x, ∀ j ∈ s, G.Adj x (y j)) →
    ¬ IsLow (Language.graph.completeTheory ℕ) ∧
      ∀ k₀ : ℕ, ∃ k ≥ k₀, ∃ y : ℕ → ℕ, Function.Injective y ∧
        IsIndiscernible Language.graph (fun j (_ : Fin 1) => y j) ∧
        (∀ s : Finset ℕ, s.card = k → ∃ x, ∀ j ∈ s, G.Adj x (y j)) ∧
        ∀ s : Finset ℕ, s.card = k + 1 → ¬ ∃ x, ∀ j ∈ s, G.Adj x (y j) := by
  intro h₃
  let _ := G.structure
  have hy : ∀ k₀ : ℕ, ∃ k ≥ k₀, ∃ y : ℕ → ℕ, Function.Injective y ∧
      IsIndiscernible Language.graph (fun j (_ : Fin 1) => y j) ∧
      (∀ s : Finset ℕ, s.card = k → ∃ x, ∀ j ∈ s, G.Adj x (y j)) ∧
      ∀ s : Finset ℕ, s.card = k + 1 → ¬ ∃ x, ∀ j ∈ s, G.Adj x (y j) := fun k₀ =>
    let ⟨k, hk, y, hy, hi, h⟩ := h₃ k₀
    ⟨k, hk, y, hy, isIndiscernible_iff.2 hi, h⟩
  refine ⟨fun h => ?_, hy⟩
  -- the formula "`x` and `y` are adjacent" is not low
  obtain ⟨k₀, hk₀⟩ := h 1 1 edge
  obtain ⟨k, hk, y, -, hi, h, h'⟩ := hy k₀
  refine hk₀ ℕ (fun j _ => y j) hi (fun hc => ?_) (Finset.range k₀) (Finset.card_range k₀) ?_
  · obtain ⟨x, hx⟩ := hc (Finset.range (k + 1))
    exact h' _ (Finset.card_range _) ⟨x 0, hx⟩
  · obtain ⟨x, hx⟩ := h (Finset.range k) (Finset.card_range k)
    exact ⟨fun _ => x, fun j hj => hx j (Finset.range_mono hk hj)⟩

/-- **The example.** There is a graph `G` on the natural numbers whose theory is countably
categorical and simple, but not low, for the following reason. For every `k₀` there are `k ≥ k₀` and
an indiscernible sequence `y₀, y₁, …` of pairwise different vertices such that any `k` of them have
a common neighbour, but no `k + 1` of them do. The vertices `yⱼ` are regarded as tuples of length
`1`. -/
theorem exists_graph : ∃ G : SimpleGraph ℕ, letI := G.structure
    aleph0.{0}.Categorical (Language.graph.completeTheory ℕ) ∧
      (Language.graph.completeTheory ℕ).IsSimple ∧ ¬ IsLow (Language.graph.completeTheory ℕ) ∧
      ∀ k₀ : ℕ, ∃ k ≥ k₀, ∃ y : ℕ → ℕ, Function.Injective y ∧
        IsIndiscernible Language.graph (fun j (_ : Fin 1) => y j) ∧
        (∀ s : Finset ℕ, s.card = k → ∃ x, ∀ j ∈ s, G.Adj x (y j)) ∧
        ∀ s : Finset ℕ, s.card = k + 1 → ¬ ∃ x, ∀ j ∈ s, G.Adj x (y j) := by
  obtain ⟨G, h₁, h₂, h₃⟩ := main
  exact ⟨G, h₁, h₂, not_isLow_of_sequences G h₃⟩

/-- **The answer to the question of Casanovas and Wagner is no.** Not all complete, countably
categorical, simple theories in countable languages are low. -/
theorem not_all_simple_isLow :
    ¬ ∀ (L : Language.{0, 0}) (T : L.Theory), L.card ≤ ℵ₀ → T.IsComplete →
      aleph0.{0}.Categorical T → T.IsSimple → IsLow T := fun h =>
  not_forall_isLow fun L T h₁ h₂ h₃ h₄ => isLow_iff.1 (h L T h₁ h₂ h₃ h₄)

/-- **The answer to the first question in footnote 19 of Day and Mutchnik is no.** Not all complete,
countably categorical NSOP₁ theories in countable languages are low. -/
theorem not_all_nsop1_isLow :
    ¬ ∀ (L : Language.{0, 0}) (T : L.Theory), L.card ≤ ℵ₀ → T.IsComplete →
      aleph0.{0}.Categorical T → T.IsNSOP1 → IsLow T := fun h =>
  not_forall_isLow_of_isNSOP1 fun L T h₁ h₂ h₃ h₄ => isLow_iff.1 (h L T h₁ h₂ h₃ h₄)

/-- **The answer to the second question in footnote 19 of Day and Mutchnik is no.** Not all
complete, countably categorical NTP₂ theories in countable languages are low. -/
theorem not_all_ntp2_isLow :
    ¬ ∀ (L : Language.{0, 0}) (T : L.Theory), L.card ≤ ℵ₀ → T.IsComplete →
      aleph0.{0}.Categorical T → T.IsNTP2 → IsLow T := fun h =>
  not_forall_isLow_of_isNTP2 fun L T h₁ h₂ h₃ h₄ => isLow_iff.1 (h L T h₁ h₂ h₃ h₄)

/-- **Canonical bases, ampleness and hyperimaginaries.** There is a graph `G` on the natural numbers
with the following properties. Let `T` be its theory.

* `T` and `G` have all properties in the theorem `P0111.exists_graph`.
* `T` has monster models, and in every monster model there are elements `a` and `b` and a countable
  set `B` with `b ∈ B` such that no quasi-finitary hyperimaginary `b' ∈ bdd B` with `b ∈ bdd b'`
  satisfies `Cb(a/b') ⊆ bdd (Cb(a/B))`. Moreover, the canonical base `Cb(a/B)` exists for every
  element `a` and every small set `B` of hyperimaginaries.
* `T` is not `3`-ample, and it eliminates hyperimaginaries. -/
theorem exists_graph_all : ∃ G : SimpleGraph ℕ, letI := G.structure
    (aleph0.{0}.Categorical (Language.graph.completeTheory ℕ) ∧
      (Language.graph.completeTheory ℕ).IsSimple ∧ ¬ IsLow (Language.graph.completeTheory ℕ) ∧
      ∀ k₀ : ℕ, ∃ k ≥ k₀, ∃ y : ℕ → ℕ, Function.Injective y ∧
        IsIndiscernible Language.graph (fun j (_ : Fin 1) => y j) ∧
        (∀ s : Finset ℕ, s.card = k → ∃ x, ∀ j ∈ s, G.Adj x (y j)) ∧
        ∀ s : Finset ℕ, s.card = k + 1 → ¬ ∃ x, ∀ j ∈ s, G.Adj x (y j)) ∧
    ((∃ 𝕄 : (Language.graph.completeTheory ℕ).ModelType.{0, 0, 1},
        Language.graph.IsMonster univ.{0, 1} 𝕄) ∧
      ∀ 𝕄 : (Language.graph.completeTheory ℕ).ModelType.{0, 0, 1},
        Language.graph.IsMonster univ.{0, 1} 𝕄 →
          (∃ (a b : 𝕄) (B : Set 𝕄), B.Countable ∧ b ∈ B ∧
            ∀ b' : Hyp Language.graph 𝕄, IsQuasiFinitary b' → b' ∈ bdd (element '' B) →
              element b ∈ bdd {b'} → ∀ C C', IsCanonicalBase C (fun _ : Fin 1 => a) {b'} →
                IsCanonicalBase C' (fun _ : Fin 1 => a) (element '' B) → ¬ C ⊆ bdd C') ∧
          ∀ (a : 𝕄) (B : Set (Hyp Language.graph 𝕄)), Small.{0} B →
            ∃ C, IsCanonicalBase C (fun _ : Fin 1 => a) B) ∧
    ¬ IsAmple (Language.graph.completeTheory ℕ) 3 ∧
      EliminatesHyperimaginaries (Language.graph.completeTheory ℕ) := by
  obtain ⟨G, ⟨h₁, h₂, h₃⟩, h₄, h₅, h₆⟩ := main_all
  refine ⟨G, ⟨h₁, h₂, not_isLow_of_sequences G h₃⟩, ?_, ?_, ?_⟩
  · simp only [isCanonicalBase_iff, isQuasiFinitary_iff, bdd_eq]
    exact h₄
  · rwa [isAmple_iff]
  · rwa [eliminatesHyperimaginaries_iff]

end P0111
