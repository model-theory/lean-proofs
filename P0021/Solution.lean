module

public import Formalized.P0021
public import TauCeti.ModelTheory.Definability.Basic

/-!
# Zilber's trichotomy for structures interpretable in algebraically closed valued fields: the proofs

The definitions are those of `Challenge.lean`, word for word, except for strongly minimal
structures: their definition is the one of the library PaperLib, and the comparison of the two files
checks that it is the same. The second part of this file proves that the definitions mean the same
as those of the library, which are in `Formalized/Common/Trichotomy/Defs.lean` and in TauCeti. There
the additional relation symbol of the language of valued fields says that `y = a x` for an element
`a` of the valuation ring. The same sets are definable (`P0021.definableIn_iff`). The theorems then
follow from `P0021.exists_infinite_interpRing`, `P0021.exists_embedding`,
`P0021.exists_field_isomorphism` and `P0021.exists_field_of_not_oneBased`.
-/

@[expose] public section

open Set FirstOrder

universe u v u' v' w w' w₁ u₂ v₂ w₂

namespace P0021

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

/-! ### Valued fields as structures -/

/-- The relation symbol for the valuation ring. It has one argument. -/
inductive ValuationRingRel : ℕ → Type
  | mem : ValuationRingRel 1

/-- The **language of valued fields**: the language of rings with one more symbol, for the valuation
ring. In Lean this is the union (`sum`) of the language of rings with the language that has this
relation symbol and no function symbols. (Kowalski and Randriambololona, Section 1.) -/
abbrev valuedFieldLang : Language := Language.ring.sum ⟨fun _ => Empty, ValuationRingRel⟩

/-- The field `K` with the valuation ring `O` as a structure: the symbols `+`, `·`, `-`, `0`, `1` of
the language of rings have their usual meaning (`compatibleRingOfRing`), and the additional symbol
says that an element of `K` belongs to `O`. -/
@[instance_reducible]
def valuedField {K : Type u} [Field K] (O : ValuationSubring K) : valuedFieldLang.Structure K :=
  letI := Ring.compatibleRingOfRing K
  letI : Language.Structure ⟨fun _ => Empty, ValuationRingRel⟩ K :=
    { funMap := fun f => f.elim
      RelMap := fun | .mem, x => x 0 ∈ O }
  Language.sumStructure _ _ K

/-- The set `S` of tuples from `K` is **definable in the valued field** `K` with the valuation ring
`O`, with parameters from `K`. (`letI := valuedField O` names the structure on `K` that is
meant.) -/
def DefinableIn {K : Type u} [Field K] (O : ValuationSubring K) {α : Type*} (S : Set (α → K)) :
    Prop :=
  letI := valuedField O
  (univ : Set K).Definable valuedFieldLang S

/-! ### Interpretations -/

/-- The structure `M` for the language `L` is **interpreted** in the valued field `K` with the
valuation ring `O`: there is a map `proj` of a set `carrier` of tuples from `K` onto `M` such that
for every relation on `M` that is definable in `M`, the corresponding relation on `carrier` is
definable in the valued field. (Castle, Hasson and Ye, Section 1, call `M` a relic of the valued
field: "the universe `M`, and all `M`-definable subsets of powers of `M`, are interpretable sets".)

For the set `M` itself and for the diagonal of `M × M` this says that `carrier` and the relation
`proj a = proj b` on `carrier` are definable. So the universe of `M` is the quotient of a definable
set by a definable equivalence relation. It is enough to know the condition for the universe, the
equality and the functions and relations of the language `L`, because definable relations are given
by formulas. -/
structure InterpretedIn {K : Type u} [Field K] (O : ValuationSubring K) (L : Language.{u', v'})
    (M : Type w') [L.Structure M] where
  /-- The length of the tuples that represent the elements of `M`. -/
  n : ℕ
  /-- The set of the tuples that represent the elements of `M`. -/
  carrier : Set (Fin n → K)
  /-- The element of `M` that a tuple represents. Outside of `carrier` the values do not matter. -/
  proj : (Fin n → K) → M
  /-- Every element of `M` is represented by a tuple. -/
  surjOn : SurjOn proj carrier univ
  /-- The relations that are definable in `M` are definable in the valued field. -/
  definable : ∀ (k : ℕ) (S : Set (Fin k → M)), (univ : Set M).Definable L S →
    DefinableIn O {z : Fin k × Fin n → K |
      (∀ i, (fun j => z (i, j)) ∈ carrier) ∧ (fun i => proj fun j => z (i, j)) ∈ S}

/-- The ring `F` is **interpretable** in the structure `M`: there is a map `proj` of a definable set
`carrier` of tuples from `M` onto `F` such that the equality, the addition and the multiplication of
`F` are definable relations on `carrier`. -/
structure InterpRing (L : Language.{u, v}) (M : Type w) [L.Structure M] (F : Type w') [Ring F] where
  /-- The length of the tuples that represent the elements of the ring. -/
  n : ℕ
  /-- The set of the tuples that represent the elements of the ring. -/
  carrier : Set (Fin n → M)
  /-- The element that a tuple represents. Outside of `carrier` the values do not matter. -/
  proj : (Fin n → M) → F
  /-- Every element of the ring is represented by a tuple. -/
  surjOn : SurjOn proj carrier univ
  /-- The set of the representing tuples is definable. -/
  definable_carrier : (univ : Set M).Definable L carrier
  /-- That two tuples represent the same element is a definable relation. -/
  definable_eq : (univ : Set M).Definable L {z : Fin n ⊕ Fin n → M |
    (z ∘ Sum.inl ∈ carrier ∧ z ∘ Sum.inr ∈ carrier) ∧ proj (z ∘ Sum.inl) = proj (z ∘ Sum.inr)}
  /-- The addition is definable. -/
  definable_add : (univ : Set M).Definable L {z : (Fin n ⊕ Fin n) ⊕ Fin n → M |
    (z ∘ Sum.inl ∘ Sum.inl ∈ carrier ∧ z ∘ Sum.inl ∘ Sum.inr ∈ carrier ∧ z ∘ Sum.inr ∈ carrier) ∧
      proj (z ∘ Sum.inl ∘ Sum.inl) + proj (z ∘ Sum.inl ∘ Sum.inr) = proj (z ∘ Sum.inr)}
  /-- The multiplication is definable. -/
  definable_mul : (univ : Set M).Definable L {z : (Fin n ⊕ Fin n) ⊕ Fin n → M |
    (z ∘ Sum.inl ∘ Sum.inl ∈ carrier ∧ z ∘ Sum.inl ∘ Sum.inr ∈ carrier ∧ z ∘ Sum.inr ∈ carrier) ∧
      proj (z ∘ Sum.inl ∘ Sum.inl) * proj (z ∘ Sum.inl ∘ Sum.inr) = proj (z ∘ Sum.inr)}

/-! ### Definable maps to the field and to the residue field -/

section

variable {K : Type u} [Field K] {O : ValuationSubring K} {L : Language.{u', v'}} {M : Type w'}
  [L.Structure M] {F : Type w}

/-- The universe of `M` has a **definable embedding in a power of `K`**: for some `n` there is an
injective map `e` from the universe of `M` to `Kⁿ` that is definable in the valued field `K`. That
`e` is definable means that the set of all pairs `(a, b)` of a tuple `a` that represents an element
`x` of `M` and of the tuple `b = e(x)` is definable. -/
def InterpretedIn.EmbedsInField (I : InterpretedIn O L M) : Prop :=
  ∃ (n : ℕ) (e : M → Fin n → K), Function.Injective e ∧
    DefinableIn O {z : Fin I.n ⊕ Fin n → K |
      z ∘ Sum.inl ∈ I.carrier ∧ e (I.proj (z ∘ Sum.inl)) = z ∘ Sum.inr}

/-- The universe of `M` has a **definable embedding in a power of the residue field** `k`: for some
`n` there is an injective map `e` from the universe of `M` to `kⁿ` that is definable in the valued
field `K`. Here `b` is a tuple of elements of `O` whose residues are the entries of `e(x)`. -/
def InterpretedIn.EmbedsInResidueField (I : InterpretedIn O L M) : Prop :=
  ∃ (n : ℕ) (e : M → Fin n → IsLocalRing.ResidueField O), Function.Injective e ∧
    DefinableIn O {z : Fin I.n ⊕ Fin n → K |
      z ∘ Sum.inl ∈ I.carrier ∧ ∃ h : ∀ i, z (Sum.inr i) ∈ O,
        e (I.proj (z ∘ Sum.inl)) = fun i => IsLocalRing.residue O ⟨z (Sum.inr i), h i⟩}

/-- Let `M` be interpreted in the valued field `K`, and let the ring `F` be interpreted in `M`. An
element of `F` is represented by a tuple of elements of `M`, and each of these is represented by a
tuple from `K`. So the tuple `z` of tuples from `K` **represents** the element `x` of `F` if all
tuples in `z` represent elements of `M` and the tuple of these elements represents `x`. -/
def InterpretedIn.Represents [Ring F] (I : InterpretedIn O L M) (D : InterpRing L M F)
    (z : Fin D.n × Fin I.n → K) (x : F) : Prop :=
  (∀ i, (fun j => z (i, j)) ∈ I.carrier) ∧
    (fun i => I.proj fun j => z (i, j)) ∈ D.carrier ∧ D.proj (fun i => I.proj fun j => z (i, j)) = x

/-- The map `e` from the interpreted ring `F` to `K` is **definable in the valued field** `K`: the
set of all pairs of a tuple that represents an element `x` of `F` and of `e(x)` is definable. -/
def InterpretedIn.IsDefinableToField [Ring F] (I : InterpretedIn O L M) (D : InterpRing L M F)
    (e : F → K) : Prop :=
  DefinableIn O {z : (Fin D.n × Fin I.n) ⊕ Fin 1 → K |
    ∃ x, I.Represents D (z ∘ Sum.inl) x ∧ e x = z (Sum.inr 0)}

/-- The map `e` from the interpreted ring `F` to the residue field is **definable in the valued
field** `K`: the set of all pairs of a tuple that represents an element `x` of `F` and of an element
of `O` whose residue is `e(x)` is definable. -/
def InterpretedIn.IsDefinableToResidueField [Ring F] (I : InterpretedIn O L M)
    (D : InterpRing L M F) (e : F → IsLocalRing.ResidueField O) : Prop :=
  DefinableIn O {z : (Fin D.n × Fin I.n) ⊕ Fin 1 → K |
    ∃ x, I.Represents D (z ∘ Sum.inl) x ∧
      ∃ h : z (Sum.inr 0) ∈ O, e x = IsLocalRing.residue O ⟨z (Sum.inr 0), h⟩}

/-- Let the ring `F` be interpreted in `M`. The set `S` of tuples from `F` is **definable in `M`**
if the set of the tuples from `M` that represent the elements of `S` is definable in `M`. -/
def InterpRing.IsDefinable [Ring F] (D : InterpRing L M F) {m : ℕ} (S : Set (Fin m → F)) : Prop :=
  (univ : Set M).Definable L {z : Fin m × Fin D.n → M |
    (∀ i, (fun j => z (i, j)) ∈ D.carrier) ∧ (fun i => D.proj fun j => z (i, j)) ∈ S}

/-- The set `S` of tuples from the field `F` is **definable in the field** `F`, with parameters from
`F`, by a formula of the language of rings, whose symbols have their usual meaning. -/
def DefinableInField [Field F] {m : ℕ} (S : Set (Fin m → F)) : Prop :=
  letI := Ring.compatibleRingOfRing F
  (univ : Set F).Definable Language.ring S

end

/-! ### Structures that are not 1-based -/

/-- The structure `S` is a **definable set in the structure `N` with the induced structure**. The
set may be the quotient of a definable set of tuples by a definable equivalence relation. So there
is a map `proj` of a set `carrier` of tuples from `N` onto `S`, and a relation on `S` is definable
in the structure `S` if and only if the corresponding relation on `carrier` is definable in `N`. -/
structure InducedStructure (L : Language.{u, v}) (N : Type w) [L.Structure N]
    (L' : Language.{u', v'}) (S : Type w') [L'.Structure S] where
  /-- The length of the tuples that represent the elements of `S`. -/
  n : ℕ
  /-- The set of the tuples that represent the elements of `S`. -/
  carrier : Set (Fin n → N)
  /-- The element of `S` that a tuple represents. Outside of `carrier` the values do not matter. -/
  proj : (Fin n → N) → S
  /-- Every element of `S` is represented by a tuple. -/
  surjOn : SurjOn proj carrier univ
  /-- The relations on `S` that are definable in `S` are those that are definable in `N`. -/
  definable_iff : ∀ (k : ℕ) (X : Set (Fin k → S)), (univ : Set S).Definable L' X ↔
    (univ : Set N).Definable L {z : Fin k × Fin n → N |
      (∀ i, (fun j => z (i, j)) ∈ carrier) ∧ (fun i => proj fun j => z (i, j)) ∈ X}

/-- The structure `N` is **1-based**: in every elementary extension `N₁` of `N` every strongly
minimal set `S`, possibly a quotient, is locally modular with the induced structure. For structures
of finite Morley rank this is the usual notion (B. Castle, *Zilber's restricted trichotomy in
characteristic zero*, Fact 2.30 and Definition 2.31).

Here the set `S` counts as strongly minimal if the induced structure is strongly minimal. Every
strongly minimal set in the usual sense, that is, every infinite definable set such that in `N₁` and
in its elementary extensions all definable subsets are finite or cofinite, has this property. If the
Morley rank is finite, then the converse is true as well.

The sizes of `N₁`, `L'` and `S` are parameters of the definition, like `u`, `v` and `w`. The theorem
below is true for all sizes. -/
def IsOneBased (L : Language.{u, v}) (N : Type w) [L.Structure N] : Prop :=
  ∀ (N₁ : Type w₁) [L.Structure N₁], Nonempty (N ↪ₑ[L] N₁) →
    ∀ (L' : Language.{u₂, v₂}) (S : Type w₂) [L'.Structure S],
      Nonempty (InducedStructure L N₁ L' S) → L'.IsStronglyMinimal S → IsLocallyModular L' S

/-! ### The definitions above mean the same as those of the library -/

section

open FirstOrder.Language TauCeti

/-- Let `M` be a structure for the languages `L₁` and `L₂`. If the functions and the relations that
the symbols of `L₁` stand for are definable in `L₂`, then so are all relations that are definable in
`L₁`. -/
theorem definable_of_symbols {L₁ L₂ : Language} {M : Type*} [L₁.Structure M] [L₂.Structure M]
    (hf : ∀ (n : ℕ) (f : L₁.Functions n),
      (univ : Set M).DefinableFun L₂ fun x : Fin n → M => Structure.funMap f x)
    (hr : ∀ (n : ℕ) (r : L₁.Relations n),
      (univ : Set M).Definable L₂ {x : Fin n → M | Structure.RelMap r x})
    {α : Type*} {S : Set (α → M)} (hS : (univ : Set M).Definable L₁ S) :
    (univ : Set M).Definable L₂ S := by
  obtain ⟨φ, rfl⟩ := hS
  -- The terms define functions that are definable in `L₂`.
  have ht {β : Type _} (t : L₁[[(univ : Set M)]].Term β) :
      (univ : Set M).DefinableFun L₂ fun v : β → M => t.realize v := by
    induction t with
    | var i => exact .proj L₂
    | @func n f ts ih =>
      rcases f with f | c
      · exact .comp (g := fun v i => (ts i).realize v) ih (hf n f)
      · cases n with
        | zero => exact L₂.definableFun_const _ (mem_univ _)
        | succ n => exact isEmptyElim c
  -- The formulas define relations that are definable in `L₂`, by induction on the formula.
  have key {n : ℕ} (ψ : L₁[[(univ : Set M)]].BoundedFormula α n) : (univ : Set M).Definable L₂
      {w : α ⊕ Fin n → M | ψ.Realize (w ∘ Sum.inl) (w ∘ Sum.inr)} := by
    induction ψ with
    | falsum => exact definable_empty
    | equal t₁ t₂ =>
      convert (ht t₁).ofPred_eq (ht t₂) using 1
      ext w
      rw [mem_ofPred_eq, mem_ofPred_eq, ← Sum.elim_comp_inl_inr w]
      rfl
    | rel r ts =>
      rcases r with r | r
      · convert (hr _ r).preimage_map (F := fun w i => (ts i).realize w) fun i => ht (ts i) using 1
        ext w
        rw [mem_preimage, mem_ofPred_eq, mem_ofPred_eq, ← Sum.elim_comp_inl_inr w]
        rfl
      · exact r.elim
    | imp _ _ h₁ h₂ => exact h₁.ofPred_imp h₂
    | @all n ψ h =>
      refine Definable.ofPred_forall
        (p := fun w x => ψ.Realize (w ∘ Sum.inl) (Fin.snoc (w ∘ Sum.inr) x)) ?_
      convert h.preimage_comp (Sum.elim (Sum.inl ∘ Sum.inl)
        (Fin.snoc (α := fun _ => (α ⊕ Fin n) ⊕ Unit) (Sum.inl ∘ Sum.inr) (Sum.inr ()))) using 1
      ext w
      rw [mem_preimage, mem_ofPred_eq, mem_ofPred_eq]
      refine iff_of_eq (congrArg _ (funext fun i => ?_))
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  convert (key φ).preimage_comp (Sum.elim id Fin.elim0) using 1
  ext v
  exact iff_of_eq (congrArg (BoundedFormula.Realize φ v) (Subsingleton.elim _ _))

variable {K : Type u} [Field K] (O : ValuationSubring K)

/-- The same sets are definable with the symbol for the valuation ring and with the relation symbol
of TauCeti, which says that `y = a x` for an element `a` of the valuation ring. -/
theorem definableIn_iff {α : Type*} {S : Set (α → K)} :
    DefinableIn O S ↔ (letI := O.valStructure; (univ : Set K).Definable valLang S) := by
  let i₀ := Ring.compatibleRingOfRing K
  let i₁ := valuedField O
  let i₂ := O.valStructure
  have h₁ : (LHom.sumInl : Language.ring →ᴸ valuedFieldLang).IsExpansionOn K :=
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  constructor
  · refine definable_of_symbols (fun n f => ?_) fun n r => ?_
    · rcases f with f | f
      · refine (congrArg _ ?_).mp (.of_empty (.fun_symbol (L := valLang) (Sum.inl f)))
        exact O.valStructure_funMap f
      · exact f.elim
    · rcases r with r | r
      · exact r.elim
      · cases r with
        | mem =>
          have h : (univ : Set K).Definable valLang {x : Fin 2 → K | Structure.RelMap valDvd x} :=
            .mono (empty_definable_iff.2 ⟨valDvd.formula Term.var, rfl⟩) (empty_subset _)
          convert h.preimage_map (F := fun (x : Fin 1 → K) => ![1, x 0]) ?_ using 1
          · ext x
            exact (ValuationSubring.valStructure_relMap_valDvd_one_iff O (x 0)).symm
          · exact Fin.forall_fin_two.2 ⟨valLang.definableFun_const _ (mem_univ _), .proj _⟩
  · refine definable_of_symbols (fun n f => ?_) fun n r => ?_
    · rcases f with f | f
      · refine (congrArg _ ?_).mp (.of_empty (.fun_symbol (L := valuedFieldLang) (Sum.inl f)))
        exact (O.valStructure_funMap f).symm
      · exact f.elim
    · rcases r with r | r
      · exact r.elim
      · cases r with
        | dvd =>
          have hO : (univ : Set K).Definable valuedFieldLang {x : Fin 1 → K | x 0 ∈ O} :=
            .mono (empty_definable_iff.2
              ⟨Relations.formula (L := valuedFieldLang) (Sum.inr .mem) Term.var, rfl⟩)
              (empty_subset _)
          have hmul : (univ : Set K).Definable valuedFieldLang
              {w : Fin 2 ⊕ Unit → K | w (Sum.inr ()) * w (Sum.inl 0) = w (Sum.inl 1)} := by
            refine .mono (.map_expansion (L := Language.ring) (empty_definable_iff.2
              ⟨(Term.var (Sum.inr ()) * Term.var (Sum.inl 0) :
                Language.ring.Term (Fin 2 ⊕ Unit)).equal (Term.var (Sum.inl 1)), ?_⟩)
              LHom.sumInl) (empty_subset _)
            ext w
            simp
          refine (congrArg _ (Set.ext fun x => ?_)).mp (Definable.ofPred_exists
            (p := fun x a => a ∈ O ∧ a * x 0 = x 1)
            ((hO.preimage_comp fun _ => Sum.inr ()).inter hmul))
          exact (O.valStructure_relMap_valDvd_iff_exists x).symm

end

/-- An interpretation as defined above is one in the sense of the library. -/
def InterpretedIn.inducedReduct {K : Type u} [Field K] {O : ValuationSubring K}
    {L : Language.{u', v'}} {M : Type w'} [L.Structure M] (I : InterpretedIn O L M) :
    letI := O.valStructure; Trichotomy.InducedReduct TauCeti.valLang K L M :=
  letI := O.valStructure
  { n := I.n
    carrier := I.carrier
    proj := I.proj
    surjOn := I.surjOn
    definable := fun k S hS => (definableIn_iff O).1 (I.definable k S hS) }

/-- An interpretation of a ring in the sense of the library is one as defined above. -/
def InterpRing.ofLibrary {L : Language.{u, v}} {M : Type w} [L.Structure M] {F : Type w'} [Ring F]
    (D : Trichotomy.InterpRing L M F) : InterpRing L M F where
  n := D.n
  carrier := D.carrier
  proj := D.proj
  surjOn := D.surjOn
  definable_carrier := D.definable_carrier
  definable_eq := D.definable_eq
  definable_add := D.definable_add
  definable_mul := D.definable_mul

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

/-- The two definitions of 1-based structures agree. -/
theorem isOneBased_iff {L : Language.{u, v}} {N : Type w} [L.Structure N] :
    IsOneBased.{u, v, w, w₁, u₂, v₂, w₂} L N ↔ OneBased.{u, v, w, w₁, u₂, v₂, w₂} L N :=
  ⟨fun h N₁ _ hN L' S _ Q hQ hS => isLocallyModular_iff.1 <| h N₁ hN L' S
    ⟨{ n := Q.n
       carrier := Q.carrier
       proj := Q.proj
       surjOn := Q.surjOn
       definable_iff := fun k X => ⟨Q.definable k X, hQ k X⟩ }⟩ hS,
  fun h N₁ _ hN L' S _ ⟨Q⟩ hS => isLocallyModular_iff.2 <| h N₁ hN L' S
    { n := Q.n
      carrier := Q.carrier
      proj := Q.proj
      surjOn := Q.surjOn
      definable := fun k X => (Q.definable_iff k X).1 } (fun k X => (Q.definable_iff k X).2) hS⟩

section

variable {K : Type u} [Field K] {O : ValuationSubring K} {L : Language.{u', v'}} {M : Type w'}
  [L.Structure M] (I : InterpretedIn O L M) {F : Type w}

theorem embedsInField_iff : I.EmbedsInField ↔ EmbedsInField O I.inducedReduct :=
  exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ => definableIn_iff O

theorem embedsInResidueField_iff :
    I.EmbedsInResidueField ↔ EmbedsInResidueField O I.inducedReduct :=
  exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ => definableIn_iff O

theorem isDefinableToField_iff [Ring F] (D : Trichotomy.InterpRing L M F) (e : F → K) :
    I.IsDefinableToField (.ofLibrary D) e ↔ IsDefinableToField O I.inducedReduct D e :=
  definableIn_iff O

theorem isDefinableToResidueField_iff [Ring F] (D : Trichotomy.InterpRing L M F)
    (e : F → IsLocalRing.ResidueField O) : I.IsDefinableToResidueField (.ofLibrary D) e ↔
      IsDefinableToResidueField O I.inducedReduct D e :=
  definableIn_iff O

end

/-! ### The theorems -/

variable {K : Type u} [Field K] [IsAlgClosed K] (O : ValuationSubring K) {L : Language.{u', v'}}
  {M : Type w'} [L.Structure M]

theorem interprets_infinite_field (hO : O ≠ ⊤) (hM : L.IsStronglyMinimal M)
    (I : InterpretedIn O L M) (hlm : ¬ IsLocallyModular L M) :
    ∃ (F : Type w') (_ : Field F) (_ : Infinite F), Nonempty (InterpRing L M F) :=
  let ⟨F, i, i', ⟨D⟩⟩ := exists_infinite_interpRing O hO hM I.inducedReduct
    (mt isLocallyModular_iff.2 hlm)
  ⟨F, i, i', ⟨.ofLibrary D⟩⟩

theorem exists_embedding_field_or_residueField (hO : O ≠ ⊤) (hM : L.IsStronglyMinimal M)
    (I : InterpretedIn O L M) (hlm : ¬ IsLocallyModular L M) :
    ∃ n : ℕ,
      (∃ e : M → Fin n → K, Function.Injective e ∧
        DefinableIn O {z : Fin I.n ⊕ Fin n → K |
          z ∘ Sum.inl ∈ I.carrier ∧ e (I.proj (z ∘ Sum.inl)) = z ∘ Sum.inr}) ∨
      ∃ e : M → Fin n → IsLocalRing.ResidueField O, Function.Injective e ∧
        DefinableIn O {z : Fin I.n ⊕ Fin n → K |
          z ∘ Sum.inl ∈ I.carrier ∧ ∃ h : ∀ i, z (Sum.inr i) ∈ O,
            e (I.proj (z ∘ Sum.inl)) = fun i => IsLocalRing.residue O ⟨z (Sum.inr i), h i⟩} := by
  simp only [definableIn_iff]
  exact exists_embedding O hO hM I.inducedReduct (mt isLocallyModular_iff.2 hlm)

theorem interprets_field_or_residueField (hO : O ≠ ⊤) (hM : L.IsStronglyMinimal M)
    (I : InterpretedIn O L M) (hlm : ¬ IsLocallyModular L M) :
    ∃ (F : Type w') (_ : Field F) (_ : Infinite F) (D : InterpRing L M F),
      (I.EmbedsInField → ∃ e : F ≃+* K, I.IsDefinableToField D e) ∧
      (I.EmbedsInResidueField →
        ∃ e : F ≃+* IsLocalRing.ResidueField O, I.IsDefinableToResidueField D e) ∧
      ∀ (m : ℕ) (S : Set (Fin m → F)), D.IsDefinable S → DefinableInField S := by
  obtain ⟨F, i, i', D, h₁, h₂, h₃⟩ :=
    exists_field_isomorphism O hO hM I.inducedReduct (mt isLocallyModular_iff.2 hlm)
  exact ⟨F, i, i', .ofLibrary D,
    fun h => (h₁ ((embedsInField_iff I).1 h)).imp fun e => (isDefinableToField_iff I D e).2,
    fun h => (h₂ ((embedsInResidueField_iff I).1 h)).imp fun e =>
      (isDefinableToResidueField_iff I D e).2, h₃⟩

theorem interprets_field_or_residueField_of_not_isOneBased (hO : O ≠ ⊤) (I : InterpretedIn O L M)
    (hM : ¬ IsOneBased L M) :
    ∃ (F : Type w') (_ : Field F) (_ : Infinite F) (D : InterpRing L M F),
      (∃ e : F ≃+* K, I.IsDefinableToField D e) ∨
        ∃ e : F ≃+* IsLocalRing.ResidueField O, I.IsDefinableToResidueField D e := by
  obtain ⟨F, i, i', D, h⟩ :=
    exists_field_of_not_oneBased O hO I.inducedReduct (mt isOneBased_iff.2 hM)
  exact ⟨F, i, i', .ofLibrary D, h.imp (Exists.imp fun e => (isDefinableToField_iff I D e).2)
    (Exists.imp fun e => (isDefinableToResidueField_iff I D e).2)⟩

end P0021
