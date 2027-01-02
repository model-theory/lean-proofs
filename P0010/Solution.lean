module

public import Formalized.P0010.General.DefinableField.Theorem
public import Formalized.P0010.General.DimensionTwo
public import Formalized.P0010.General.FieldTheorem
public import Formalized.P0010.General.Theorem

/-!
# Castle and Hasson's theorem, conjectured by Peterzil: another proof

Castle and Hasson's theorem (announced in *Strongly minimal relics of T-convex fields*, Model Theory
5 (2026), page 184; their proof has not yet appeared); another proof. These are the theorems of
`P0010.Challenge` with their proofs. The definitions of ranks, of locally modular structures
and of interpretations are repeated here. They are proved to say the same as those of the library,
which are in `Formalized/Common/Trichotomy/Defs.lean` and `Formalized/P0010/General/Defs.lean`. The
definitions of o-minimal and strongly minimal structures, of interpretable groups, of finite
correspondences and of the dimension are those of the library PaperLib and of the files
`Formalized/Common/DefinableGroup.lean`, `Formalized/Common/InterpGroupOver.lean`,
`Formalized/P0010/General/Defs.lean` and `Formalized/P0010/General/Dimension.lean`. The proofs come
from the files `Theorem`, `FieldTheorem`, `DefinableField/Theorem` and `DimensionTwo` in the folder
`Formalized/P0010/General`. The comparison of the two files checks that the definitions here and
those in `P0010.Challenge` are the same.
-/

@[expose] public section

open Set FirstOrder

universe u v u' v' w w' w''

namespace P0010

/-- For a set `Y` of `m`-tuples: there are infinitely many `x₀` such that there are infinitely many
`x₁` such that … such that `(x₀, …, xₘ₋₁)` belongs to `Y`. For `m = 0` this says that `Y` is not
empty. (`Fin.cons a y` is the tuple with the first entry `a` that goes on with the tuple `y`.) -/
def IteratedInfinite {M : Type w} : ∀ {m : ℕ}, Set (Fin m → M) → Prop
  | 0, Y => Y.Nonempty
  | _ + 1, Y => {a : M | IteratedInfinite {y | (Fin.cons a y : Fin _ → M) ∈ Y}}.Infinite

/-- The **rank** of the set `S` of tuples is at least `m`: for some choice `σ` of `m` coordinates
there are infinitely many `x₀` such that there are infinitely many `x₁` such that … such that
`(x₀, …, xₘ₋₁)` is the tuple of these coordinates of an element of `S`. -/
def RankGE {M : Type w} {α : Type*} (m : ℕ) (S : Set (α → M)) : Prop :=
  ∃ σ : Fin m → α, IteratedInfinite ((fun x : α → M => x ∘ σ) '' S)

/-- The rank of the set `S` of tuples is `m`. For a definable set `S` in a strongly minimal
structure this is the Morley rank: in both cases the rank is at least `m` if and only if, in some
elementary extension, `S` has a point with `m` coordinates that are algebraically independent over
the parameters of `S`. -/
def HasRank {M : Type w} {α : Type*} (m : ℕ) (S : Set (α → M)) : Prop :=
  RankGE m S ∧ ¬ RankGE (m + 1) S

/-- The strongly minimal structure `M` is **locally modular**: there is no definable family of plane
curves `C_s = {P | (s, P) ∈ C}`, for `s` in `S`, such that the set `S` of parameters has rank `2`,
all sets `C_s` have rank `1`, and for every `s` in `S` there are only finitely many `s'` in `S` for
which `C_s ∩ C_{s'}` is infinite. (B. Castle, *Zilber's restricted trichotomy in characteristic
zero*, J. Amer. Math. Soc. 37 (2024), arXiv:2209.00730v1, Definition 2.28 and Remark 2.29. The
definition by the modular law for algebraically closed sets is equivalent, see M. Bays, *Geometric
stability theory*, Theorem 3.12.) -/
def IsLocallyModular (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  ¬ ∃ (k : ℕ) (S : Set (Fin k → M)) (C : Set (Fin k ⊕ Fin 2 → M)),
    (univ : Set M).Definable L S ∧ (univ : Set M).Definable L C ∧ HasRank 2 S ∧
    (∀ s ∈ S, HasRank 1 {P : Fin 2 → M | Sum.elim s P ∈ C}) ∧
    ∀ s ∈ S, {s' ∈ S | {P : Fin 2 → M | Sum.elim s P ∈ C ∧ Sum.elim s' P ∈ C}.Infinite}.Finite

/-! ### Interpretations -/

/-- The structure `M` for the language `L'` is **interpreted** in the structure `R` for the language
`L`: there is a map `proj` of a set `carrier` of tuples from `R` onto `M` such that for every
relation on `M` that is definable in `M`, the corresponding relation on `carrier` is definable in
`R`. So `M` is an `R`-relic. (B. Castle, *The o-minimal Zilber conjecture in dimension greater than
2*, after Theorem 1: a structure "whose definable sets are all interpretable sets in `R`".)

For the set `M` itself and for the diagonal of `M × M` this says that `carrier` and the relation
`proj u = proj v` on `carrier` are definable in `R`. -/
structure InducedReduct (L : Language.{u, v}) (R : Type w) [L.Structure R]
    (L' : Language.{u', v'}) (M : Type w') [L'.Structure M] where
  /-- The length of the tuples that represent the elements of `M`. -/
  n : ℕ
  /-- The set of the tuples that represent the elements of `M`. -/
  carrier : Set (Fin n → R)
  /-- The element of `M` that a tuple represents. Outside of `carrier` the values do not matter. -/
  proj : (Fin n → R) → M
  /-- Every element of `M` is represented by a tuple. -/
  surjOn : SurjOn proj carrier univ
  /-- The relations that are definable in `M` are definable in `R`. -/
  definable : ∀ (k : ℕ) (S : Set (Fin k → M)), (univ : Set M).Definable L' S →
    (univ : Set R).Definable L {z : Fin k × Fin n → R |
      (∀ i, (fun j => z (i, j)) ∈ carrier) ∧ (fun i => proj fun j => z (i, j)) ∈ S}

/-- The ring `F` is **interpretable** in the structure `U`: there is a map `proj` of a definable set
`carrier` of tuples from `U` onto `F` such that the equality, the addition and the multiplication of
`F` are definable relations on `carrier`. -/
structure InterpRing (L : Language.{u, v}) (U : Type w) [L.Structure U] (F : Type w') [Ring F] where
  /-- The length of the tuples that represent the elements of the ring. -/
  n : ℕ
  /-- The set of the tuples that represent the elements of the ring. -/
  carrier : Set (Fin n → U)
  /-- The element that a tuple represents. Outside of `carrier` the values do not matter. -/
  proj : (Fin n → U) → F
  /-- Every element of the ring is represented by a tuple. -/
  surjOn : SurjOn proj carrier univ
  /-- The set of the representing tuples is definable. -/
  definable_carrier : (univ : Set U).Definable L carrier
  /-- That two tuples represent the same element is a definable relation. -/
  definable_eq : (univ : Set U).Definable L {z : Fin n ⊕ Fin n → U |
    (z ∘ Sum.inl ∈ carrier ∧ z ∘ Sum.inr ∈ carrier) ∧ proj (z ∘ Sum.inl) = proj (z ∘ Sum.inr)}
  /-- The addition is definable. -/
  definable_add : (univ : Set U).Definable L {z : (Fin n ⊕ Fin n) ⊕ Fin n → U |
    (z ∘ Sum.inl ∘ Sum.inl ∈ carrier ∧ z ∘ Sum.inl ∘ Sum.inr ∈ carrier ∧ z ∘ Sum.inr ∈ carrier) ∧
      proj (z ∘ Sum.inl ∘ Sum.inl) + proj (z ∘ Sum.inl ∘ Sum.inr) = proj (z ∘ Sum.inr)}
  /-- The multiplication is definable. -/
  definable_mul : (univ : Set U).Definable L {z : (Fin n ⊕ Fin n) ⊕ Fin n → U |
    (z ∘ Sum.inl ∘ Sum.inl ∈ carrier ∧ z ∘ Sum.inl ∘ Sum.inr ∈ carrier ∧ z ∘ Sum.inr ∈ carrier) ∧
      proj (z ∘ Sum.inl ∘ Sum.inl) * proj (z ∘ Sum.inl ∘ Sum.inr) = proj (z ∘ Sum.inr)}

/-- The universe of an interpretable ring `F` is a **strongly minimal set**: it is infinite, and for
every definable family of subsets there is a number `k` such that every member of the family has at
most `k` elements or its complement has at most `k` elements. Here the member of the family that
belongs to the parameter `c` consists of the elements that are represented by a tuple `x` with
`(x, c) ∈ S`. (The definition for structures above is the same condition for the set `M`.) -/
def InterpRing.IsStronglyMinimal {L : Language.{u, v}} {U : Type w} [L.Structure U] {F : Type w'}
    [Ring F] (D : InterpRing L U F) : Prop :=
  Infinite F ∧ ∀ (m : ℕ) (S : Set (Fin D.n ⊕ Fin m → U)), (univ : Set U).Definable L S →
    ∃ k : ℕ, ∀ c : Fin m → U,
      (D.proj '' {x | x ∈ D.carrier ∧ Sum.elim x c ∈ S}).encard ≤ k ∨
        (D.proj '' {x | x ∈ D.carrier ∧ Sum.elim x c ∈ S})ᶜ.encard ≤ k

/-- The relation `Γ` between the elements of an interpretable ring `F` and the elements of the
structure `U` is **interpretable** in `U`: the set of all pairs of a tuple that represents an
element `x` of `F` and of an element `y` of `U` with `(x, y) ∈ Γ` is definable. -/
def InterpRing.IsDefinableRel {L : Language.{u, v}} {U : Type w} [L.Structure U] {F : Type w'}
    [Ring F] (D : InterpRing L U F) (Γ : Set (F × U)) : Prop :=
  (univ : Set U).Definable L {z : Fin D.n ⊕ Fin 1 → U |
    z ∘ Sum.inl ∈ D.carrier ∧ (D.proj (z ∘ Sum.inl), z (Sum.inr 0)) ∈ Γ}

/-! ### The definitions agree with those of the library -/

/-- An interpretation as defined above is one in the sense of the library. -/
def InducedReduct.toLibrary {L : Language.{u, v}} {R : Type w} [L.Structure R]
    {L' : Language.{u', v'}} {M : Type w'} [L'.Structure M] (I : InducedReduct L R L' M) :
    Trichotomy.InducedReduct L R L' M where
  n := I.n
  carrier := I.carrier
  proj := I.proj
  surjOn := I.surjOn
  definable := I.definable

/-- An interpretation of a ring as defined above is one in the sense of the library. -/
def InterpRing.toLibrary {L : Language.{u, v}} {U : Type w} [L.Structure U] {F : Type w'} [Ring F]
    (D : InterpRing L U F) : Trichotomy.InterpRing L U F where
  n := D.n
  carrier := D.carrier
  proj := D.proj
  surjOn := D.surjOn
  definable_carrier := D.definable_carrier
  definable_eq := D.definable_eq
  definable_add := D.definable_add
  definable_mul := D.definable_mul

/-- An interpretation of a ring in the sense of the library is one as defined above. -/
def InterpRing.ofLibrary {L : Language.{u, v}} {U : Type w} [L.Structure U] {F : Type w'} [Ring F]
    (D : Trichotomy.InterpRing L U F) : InterpRing L U F where
  n := D.n
  carrier := D.carrier
  proj := D.proj
  surjOn := D.surjOn
  definable_carrier := D.definable_carrier
  definable_eq := D.definable_eq
  definable_add := D.definable_add
  definable_mul := D.definable_mul

/-- The two definitions of rings with a strongly minimal universe agree. -/
theorem InterpRing.isStronglyMinimal_ofLibrary {L : Language.{u, v}} {U : Type w} [L.Structure U]
    {F : Type w'} [Ring F] (D : Trichotomy.InterpRing L U F) :
    (ofLibrary D).IsStronglyMinimal ↔ D.IsStronglyMinimal := Iff.rfl

/-- The two definitions of interpretable relations agree. -/
theorem InterpRing.isDefinableRel_ofLibrary {L : Language.{u, v}} {U : Type w} [L.Structure U]
    {F : Type w'} [Ring F] (D : Trichotomy.InterpRing L U F) (Γ : Set (F × U)) :
    (ofLibrary D).IsDefinableRel Γ ↔ D.IsDefinableRel Γ := Iff.rfl

theorem iteratedInfinite_iff {M : Type w} :
    ∀ {m : ℕ} (Y : Set (Fin m → M)), IteratedInfinite Y ↔ Trichotomy.IteratedInfinite Y
  | 0, _ => Iff.rfl
  | m + 1, Y => by simp only [IteratedInfinite, Trichotomy.IteratedInfinite, iteratedInfinite_iff]

theorem hasRank_iff {M : Type w} {α : Type*} {m : ℕ} {S : Set (α → M)} :
    HasRank m S ↔ Trichotomy.HasRank m S := by
  simp only [HasRank, Trichotomy.HasRank, RankGE, Trichotomy.RankGE, iteratedInfinite_iff]

/-- The two definitions of locally modular structures agree. -/
theorem isLocallyModular_iff {L : Language.{u, v}} {M : Type w} [L.Structure M] :
    IsLocallyModular L M ↔ Trichotomy.IsLocallyModular L M := by
  simp only [IsLocallyModular, Trichotomy.IsLocallyModular, hasRank_iff]

/-! ### The theorems -/

variable {L : Language.{u, v}} {L' : Language.{u', v'}} {M : Type w'} [L'.Structure M]

theorem interprets_field_on_interval {U : Type w} [LinearOrder U] [L.Structure U] [L.IsOMinimal U]
    (hlt : (univ : Set U).Definable L {z : Fin 2 → U | z 0 < z 1})
    (hM : L'.IsStronglyMinimal M) (I : InducedReduct L U L' M) (hlm : ¬ IsLocallyModular L' M) :
    ∃ (J : Set U) (_ : Field J), J.IsOpenIntervalOrRay ∧ IsStrictOrderedRing J ∧ IsRealClosed J ∧
      (univ : Set U).Definable L {z : Fin 3 → U | ∃ x y : J, z = ![↑x, ↑y, ↑(x + y)]} ∧
      (univ : Set U).Definable L {z : Fin 3 → U | ∃ x y : J, z = ![↑x, ↑y, ↑(x * y)]} ∧
      ∃ D : InterpRing L' M (QuadraticAlgebra J (-1) 0), D.IsStronglyMinimal ∧
        (univ : Set U).Definable L {z : (Fin D.n × Fin I.n) ⊕ Fin 2 → U |
          (∀ i, (fun j => z (.inl (i, j))) ∈ I.carrier) ∧
          (fun i => I.proj fun j => z (.inl (i, j))) ∈ D.carrier ∧
          ∃ x y : J, z (.inr 0) = x ∧ z (.inr 1) = y ∧
            D.proj (fun i => I.proj fun j => z (.inl (i, j))) = ⟨x, y⟩} ∧
        ∃ Γ : Set (QuadraticAlgebra J (-1) 0 × M), D.IsDefinableRel Γ ∧
          IsFiniteCorrespondence Γ := by
  obtain ⟨J, f, h₁, h₂, h₃, h₄, h₅, D, hD, h₆, Γ, hΓ, hΓ'⟩ :=
    exists_stronglyMinimal_field_of_isOMinimal hlt hM I.toLibrary (mt isLocallyModular_iff.2 hlm)
  exact ⟨J, f, h₁, h₂, h₃, h₄, h₅, .ofLibrary D, (InterpRing.isStronglyMinimal_ofLibrary D).2 hD,
    h₆, Γ, (InterpRing.isDefinableRel_ofLibrary D Γ).2 hΓ, hΓ'⟩

theorem interprets_field_adjoin_i {R : Type w} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [L.Structure R] [L.IsOMinimal R]
    (hlt : (univ : Set R).Definable L {z : Fin 2 → R | z 0 < z 1})
    (hadd : (univ : Set R).Definable L {z : Fin 3 → R | z 0 + z 1 = z 2})
    (hmul : (univ : Set R).Definable L {z : Fin 3 → R | z 0 * z 1 = z 2})
    (hM : L'.IsStronglyMinimal M) (I : InducedReduct L R L' M) (hlm : ¬ IsLocallyModular L' M) :
    IsRealClosed R ∧ ∃ D : InterpRing L' M (QuadraticAlgebra R (-1) 0), D.IsStronglyMinimal ∧
      (univ : Set R).Definable L {z : (Fin D.n × Fin I.n) ⊕ Fin 2 → R |
        (∀ i, (fun j => z (.inl (i, j))) ∈ I.carrier) ∧
        (fun i => I.proj fun j => z (.inl (i, j))) ∈ D.carrier ∧
        D.proj (fun i => I.proj fun j => z (.inl (i, j))) = ⟨z (.inr 0), z (.inr 1)⟩} ∧
      ∃ Γ : Set (QuadraticAlgebra R (-1) 0 × M), D.IsDefinableRel Γ ∧
        IsFiniteCorrespondence Γ := by
  obtain ⟨h₁, D, hD, h₂, Γ, hΓ, hΓ'⟩ :=
    exists_stronglyMinimal_field hlt hadd hmul hM I.toLibrary (mt isLocallyModular_iff.2 hlm)
  exact ⟨h₁, .ofLibrary D, (InterpRing.isStronglyMinimal_ofLibrary D).2 hD, h₂, Γ,
    (InterpRing.isDefinableRel_ofLibrary D Γ).2 hΓ, hΓ'⟩

theorem exists_definable_ringEquiv {R : Type w} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [L.Structure R] [L.IsOMinimal R]
    (hlt : (univ : Set R).Definable L {z : Fin 2 → R | z 0 < z 1})
    (hadd : (univ : Set R).Definable L {z : Fin 3 → R | z 0 + z 1 = z 2})
    (hmul : (univ : Set R).Definable L {z : Fin 3 → R | z 0 * z 1 = z 2})
    (I : InducedReduct L R L' M) {F : Type w''} [Field F] [IsAlgClosed F] (D : InterpRing L' M F) :
    ∃ θ : F ≃+* QuadraticAlgebra R (-1) 0,
      (univ : Set R).Definable L {z : (Fin D.n × Fin I.n) ⊕ Fin 2 → R |
        (∀ i, (fun j => z (.inl (i, j))) ∈ I.carrier) ∧
        (fun i => I.proj fun j => z (.inl (i, j))) ∈ D.carrier ∧
        θ (D.proj fun i => I.proj fun j => z (.inl (i, j))) = ⟨z (.inr 0), z (.inr 1)⟩} :=
  exists_ringEquiv_of_isAlgClosed_of_inducedReduct hlt hadd hmul I.toLibrary D.toLibrary

theorem dimension_eq_two {R : Type w} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [L.Structure R] [L.IsOMinimal R]
    (hlt : (univ : Set R).Definable L {z : Fin 2 → R | z 0 < z 1})
    (hadd : (univ : Set R).Definable L {z : Fin 3 → R | z 0 + z 1 = z 2})
    (hmul : (univ : Set R).Definable L {z : Fin 3 → R | z 0 * z 1 = z 2})
    (hM : L'.IsStronglyMinimal M) (I : InducedReduct L R L' M) (hlm : ¬ IsLocallyModular L' M) :
    (∃ A : Set (Fin I.n → R), (univ : Set R).Definable L A ∧ A ⊆ I.carrier ∧
      BijOn I.proj A univ) ∧
    ∀ A : Set (Fin I.n → R), (univ : Set R).Definable L A → A ⊆ I.carrier →
      BijOn I.proj A univ → HasDim 2 A :=
  hasDim_two hlt hadd hmul hM I.toLibrary (mt isLocallyModular_iff.2 hlm)

theorem interprets_stronglyMinimal_group {U : Type w} [LinearOrder U] [L.Structure U]
    [L.IsOMinimal U] (hlt : (univ : Set U).Definable L {z : Fin 2 → U | z 0 < z 1})
    (hM : L'.IsStronglyMinimal M) (I : InducedReduct L U L' M) (hlm : ¬ IsLocallyModular L' M) :
    ∃ (Γ : Type w) (_ : Group Γ) (D : L'.InterpGroup M Γ), D.IsStronglyMinimal :=
  exists_stronglyMinimal_interpGroup_of_isOMinimal hlt hM I.toLibrary
    (mt isLocallyModular_iff.2 hlm)

end P0010
