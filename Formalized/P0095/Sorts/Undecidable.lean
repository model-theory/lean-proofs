module

public import Formalized.P0095.Sorts.Quotient
import PaperLib.ModelTheory.Interpretation.PiecewiseComplexity
import PaperLib.ModelTheory.SequentialTheory.TheoryTN

/-!
# P0095: undecidability from a model that is interpreted in a structure

In `Formalized.P0095.Arithmetic` we show the following. Let `U` be an essentially undecidable theory
with finitely many axioms in a finite language, for example Robinson's arithmetic. If a structure
that is isomorphic to a model `N` of `U` is definable in the structure `M` with parameters, then the
theory of `M` is undecidable (`P0095.isUndecidable_completeTheory_of_definable`). There the universe
of the copy of `N` is a definable subset of `M`.

Here the universe of the copy is a definable subset of a definable quotient `X` of a power of `M`
(`P0095.IsDefinableQuotient`). So an element of `N` is represented by tuples of elements of `M`, and
in general by more than one tuple. The theory of `M` is undecidable in this case, too
(`P0095.isUndecidable_completeTheory_of_isDefinableSet`). In particular, this holds if a structure
that is isomorphic to `(ℕ, +, ·)` is definable in `X`
(`P0095.DefinesNatOver.isUndecidable_completeTheory`).

## The proof

We reduce the general case to the special case. Consider the following sets of tuples of elements of
`M`: the set of all tuples that represent elements of `N`, the set of all pairs of tuples that
represent the same element, and the sets of all tuples of representatives that correspond to the
graphs of the functions of `N` and to the relations of `N`. They are finitely many definable sets.
Let `L''` be the finite language with one relation symbol for each of them
(`P0095.indexedLanguage`). So `M` is also a structure for `L''`, and all relations of this structure
are definable in the given structure on `M`.

In the language `L''` we can say, by a finite set `U'` of sentences, that these relations define a
model of `U`: the domain is not empty, the equality is an equivalence relation, the relations for
the functions define functions on the classes, and so on, and the axioms of `U` hold in the
quotient. This is an interpretation of `U` in `U'` whose formulas are atomic
(`P0095.atomicInterpretation`). So `U'` is essentially undecidable, because `U` is. Hence the
special case can be applied to the theory `U'` and its model `M`, whose universe is all of `M`.

The facts on interpretations and on the computability of the translation of formulas are taken from
PaperLib (<https://github.com/google-deepmind/formal-papers>).
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set

universe u v w w'

namespace P0095

/-! ### A language with one relation symbol for each of finitely many sets -/

section IndexedLanguage

variable {J : Type} (α : J → Type)

/-- The language that has, for every `j` in `J`, one relation symbol whose number of arguments is
the number of elements of the finite type `α j`. It has no function symbols. -/
def indexedLanguage : Language.{0, 0} where
  Functions _ := Empty
  Relations n := {j : J // Nat.card (α j) = n}

/-- The language has no function symbols. -/
instance : IsEmpty (Σ m, (indexedLanguage α).Functions m) := ⟨fun p => p.2.elim⟩

/-- The language is finite if `J` is finite. -/
instance [Finite J] : Finite (Σ m, (indexedLanguage α).Relations m) :=
  Finite.of_equiv J (Equiv.sigmaFiberEquiv fun j => Nat.card (α j)).symm

variable {α} [∀ j, Finite (α j)]

/-- Let `S j` be a set of tuples of elements of `M` that are indexed by `α j`, for every `j` in `J`.
These sets are the relations of a structure on `M`. -/
@[instance_reducible]
noncomputable def indexedStructure {M : Type w} (S : ∀ j, Set (α j → M)) :
    (indexedLanguage α).Structure M where
  funMap f := f.elim
  RelMap r v := (fun a => v (finCongr r.2 (Finite.equivFin (α r.1) a))) ∈ S r.1

/-- The atomic formula which says that a tuple of variables that is indexed by `α j` belongs to the
set `S j`. -/
noncomputable def indexedAtom (j : J) {γ : Type} (x : α j → γ) :
    (indexedLanguage α).BoundedFormula γ 0 :=
  let r : (indexedLanguage α).Relations (Nat.card (α j)) := ⟨j, rfl⟩
  r.boundedFormula fun i => .var (.inl (x ((Finite.equivFin (α j)).symm i)))

/-- In the structure whose relations are the sets `S j`, the atomic formula says what it should. -/
theorem realize_indexedAtom {M : Type w} (S : ∀ j, Set (α j → M)) (j : J) {γ : Type}
    (x : α j → γ) (v : γ → M) (xs : Fin 0 → M) :
    letI := indexedStructure S
    (indexedAtom j x).Realize v xs ↔ (fun a => v (x a)) ∈ S j := by
  let _ := indexedStructure S
  refine BoundedFormula.realize_rel.trans (iff_of_eq (congrArg (· ∈ S j) (funext fun a => ?_)))
  simp

end IndexedLanguage

/-! ### An interpretation with atomic formulas -/

section AtomicInterpretation

variable (L' : Language.{0, 0}) (d : ℕ)

/-- The names of the relations that describe an interpretation of structures for the language `L'`:
a name for the domain, a name for the equality, one name for every function symbol of `L'` and one
name for every relation symbol of `L'`. -/
abbrev AtomIndex : Type := Option (Option ((Σ m, L'.Functions m) ⊕ (Σ m, L'.Relations m)))

/-- The places of the relations that describe an interpretation in which an element is represented
by a tuple of length `d`. For example, the graph of a function of two variables corresponds to a
relation with `(2 + 1) * d` places. -/
abbrev AtomVar : AtomIndex L' → Type
  | none => Fin d
  | some none => Fin d ⊕ Fin d
  | some (some (.inl p)) => (Σ _ : Fin p.1, Fin d) ⊕ Fin d
  | some (some (.inr p)) => Σ _ : Fin p.1, Fin d

/-- Every relation has finitely many places. -/
instance (j : AtomIndex L') : Finite (AtomVar L' d j) :=
  match j with
  | none => inferInstanceAs (Finite (Fin d))
  | some none => inferInstanceAs (Finite (Fin d ⊕ Fin d))
  | some (some (.inl p)) => inferInstanceAs (Finite ((Σ _ : Fin p.1, Fin d) ⊕ Fin d))
  | some (some (.inr p)) => inferInstanceAs (Finite (Σ _ : Fin p.1, Fin d))

/-- The interpretation of structures for the language `L'` that is given by atomic formulas in the
language with these relations. An element is represented by a tuple of length `d`, and there are no
parameters. -/
noncomputable def atomicInterpretation :
    (indexedLanguage (AtomVar L' d)).PiecewiseInterpretation L' where
  numPieces := 1
  dim _ := d
  paramDim := 0
  paramFormula := ⊤
  domFormula _ := indexedAtom (α := AtomVar L' d) none Sum.inr
  eqFormula _ _ := indexedAtom (α := AtomVar L' d) (some none) Sum.inr
  funFormula {m} f _ _ := indexedAtom (α := AtomVar L' d) (some (some (.inl ⟨m, f⟩))) Sum.inr
  relFormula {m} r _ := indexedAtom (α := AtomVar L' d) (some (some (.inr ⟨m, r⟩))) Sum.inr

variable {L' d}

/-- Let `π` be a map from tuples of length `d` to the structure `N` for `L'`, and suppose that the
sets `S j` are the domain of `π`, the relation `π x = π y`, and the relations that correspond to the
functions and relations of `N`. Then the interpretation with atomic formulas interprets `N` in the
structure on `M` that is given by the sets `S j`. -/
theorem interpretsAt_atomicInterpretation {M : Type w} {S : ∀ j, Set (AtomVar L' d j → M)}
    {N : Type w'} [L'.Structure N] {π : (Fin d → M) → N} (hdom : ∀ b, ∃ x ∈ S none, π x = b)
    (heq : ∀ x y : Fin d → M, x ∈ S none → y ∈ S none → (Sum.elim x y ∈ S (some none) ↔ π x = π y))
    (hfun : ∀ {m : ℕ} (f : L'.Functions m) (x : Fin m → Fin d → M) (y : Fin d → M),
      (∀ i, x i ∈ S none) → y ∈ S none →
        (Sum.elim (fun p : Σ _ : Fin m, Fin d => x p.1 p.2) y ∈ S (some (some (.inl ⟨m, f⟩))) ↔
          Structure.funMap f (fun i => π (x i)) = π y))
    (hrel : ∀ {m : ℕ} (r : L'.Relations m) (x : Fin m → Fin d → M), (∀ i, x i ∈ S none) →
      ((fun p : Σ _ : Fin m, Fin d => x p.1 p.2) ∈ S (some (some (.inr ⟨m, r⟩))) ↔
        Structure.RelMap r fun i => π (x i))) (w : Fin 0 → M) :
    letI := indexedStructure S
    (atomicInterpretation L' d).InterpretsAt M N w fun x => π x.2 := by
  let _ := indexedStructure S
  have hmem (x : (atomicInterpretation L' d).PieceTuple M) :
      x ∈ (atomicInterpretation L' d).domSet M w ↔ x.2 ∈ S none :=
    realize_indexedAtom S none _ _ _
  refine ⟨fun b => ?_, fun {x y} hx hy => ?_, fun {m} f x y hx hy => ?_, fun {m} r x hx => ?_⟩
  · obtain ⟨x, hx, hxb⟩ := hdom b
    exact ⟨⟨(0 : Fin 1), x⟩, (hmem _).2 hx, hxb⟩
  · exact (realize_indexedAtom S (some none) _ _ _).trans
      (heq x.2 y.2 ((hmem x).1 hx) ((hmem y).1 hy))
  · exact (realize_indexedAtom S (some (some (.inl ⟨m, f⟩))) _ _ _).trans
      (hfun f (fun i => (x i).2) y.2 (fun i => (hmem _).1 (hx i)) ((hmem y).1 hy))
  · exact (realize_indexedAtom S (some (some (.inr ⟨m, r⟩))) _ _ _).trans
      (hrel r (fun i => (x i).2) fun i => (hmem _).1 (hx i))

end AtomicInterpretation

/-! ### Undecidable theories -/

section Undecidable

/-- **Undecidability from an interpreted model.** Let `U` be a theory with finitely many axioms in a
finite language. Suppose that `U` is essentially undecidable: it is satisfiable, and every
satisfiable theory in the same language that contains `U` is undecidable. Let `X` be a quotient of a
power of the structure `M` by a definable equivalence relation. If a structure that is isomorphic to
a model `N` of `U` is definable in `X` with parameters, then the theory of `M` is undecidable. Here
the isomorphism is an injective map `e` from `N` to `X`, and its image, the images of the graphs of
the functions of `N` and the images of the relations of `N` are definable. The symbols of both
languages are numbered in a computable way. The theorem also asks for two different elements of `N`.
This is no restriction, because the theory of a finite structure in a finite language is decidable.
-/
theorem isUndecidable_completeTheory_of_isDefinableSet {L L' : Language.{0, 0}}
    [ComputableLanguage L] [ComputableLanguage L'] [Finite (Σ m, L'.Functions m)]
    [Finite (Σ m, L'.Relations m)] {U : L'.Theory} (hU : U.IsEssentiallyUndecidable)
    (hUfin : U.Finite) {M : Type w} [L.Structure M] {X : Type*} [DefinableSpace L M X]
    [IsDefinableQuotient L M X] {N : Type w'} [L'.Structure N] [Nontrivial N] (hN : N ⊨ U)
    {e : N → X} (he : Function.Injective e) (hdom : L.IsDefinableSet M (range e))
    (hfun : ∀ {m : ℕ} (f : L'.Functions m), L.IsDefinableSet M
      {v : Fin m ⊕ Fin 1 → X | ∃ a, v = Sum.elim (e ∘ a) fun _ => e (Structure.funMap f a)})
    (hrel : ∀ {m : ℕ} (r : L'.Relations m), L.IsDefinableSet M
      {v : Fin m → X | ∃ a, v = e ∘ a ∧ Structure.RelMap r a}) :
    (L.completeTheory M).IsUndecidable := by
  let d := quotientDim L M X
  let π : (Fin d → M) → X := quotientMap L M X
  have hπ : L.DefinableMap M π := definableMap_quotientMap L M X
  have : Nonempty M := by
    obtain ⟨a, b, hab⟩ := exists_pair_ne N
    obtain ⟨x, hx⟩ := quotientMap_surjective L M X (e a)
    obtain ⟨y, hy⟩ := quotientMap_surjective L M X (e b)
    by_contra! h
    exact hab (he (hx.symm.trans ((congrArg _ (Subsingleton.elim x y)).trans hy)))
  -- The sets of tuples of elements of `M` that represent the structure `N`.
  let S : ∀ j, Set (AtomVar L' d j → M)
    | none => {x : Fin d → M | π x ∈ range e}
    | some none => {x : Fin d ⊕ Fin d → M | π (x ∘ Sum.inl) = π (x ∘ Sum.inr)}
    | some (some (.inl p)) => {x : (Σ _ : Fin p.1, Fin d) ⊕ Fin d → M |
        (Sum.elim (fun j => π fun i => x (.inl ⟨j, i⟩)) fun _ => π fun i => x (.inr i)) ∈
          {v : Fin p.1 ⊕ Fin 1 → X |
            ∃ a, v = Sum.elim (e ∘ a) fun _ => e (Structure.funMap p.2 a)}}
    | some (some (.inr p)) => {x : (Σ _ : Fin p.1, Fin d) → M |
        (fun j => π fun i => x ⟨j, i⟩) ∈
          {v : Fin p.1 → X | ∃ a, v = e ∘ a ∧ Structure.RelMap p.2 a}}
  have hS (j : AtomIndex L') : (univ : Set M).Definable L (S j) := by
    refine definableMap_iff_definable.1 ?_
    rcases j with _ | _ | p | p
    · exact hdom.comp hπ
    · exact IsDefinableQuotient.eq (hπ.comp (g := fun x : Fin d ⊕ Fin d → M => x ∘ Sum.inl)
        (.pi fun i => .apply _)) (hπ.comp (g := fun x : Fin d ⊕ Fin d → M => x ∘ Sum.inr)
          (.pi fun i => .apply _))
    · refine (hfun p.2).comp (g := fun x : (Σ _ : Fin p.1, Fin d) ⊕ Fin d → M =>
        Sum.elim (fun j => π fun i => x (.inl ⟨j, i⟩)) fun _ => π fun i => x (.inr i)) (.pi ?_)
      rintro (j | j)
      · exact hπ.comp (.pi fun i => .apply _)
      · exact hπ.comp (.pi fun i => .apply _)
    · exact (hrel p.2).comp (g := fun x : (Σ _ : Fin p.1, Fin d) → M =>
        fun j => π fun i => x ⟨j, i⟩) (.pi fun j => hπ.comp (.pi fun i => .apply _))
  -- The structure `N` is interpreted in the structure on `M` that has these sets as relations.
  let _ : (indexedLanguage (AtomVar L' d)).Structure M := indexedStructure S
  let _ : ComputableLanguage (indexedLanguage (AtomVar L' d)) := .ofFinite _
  let I := atomicInterpretation L' d
  have hinv (b : N) : Function.invFun e (e b) = b := Function.leftInverse_invFun he b
  have hI (w : Fin 0 → M) : I.InterpretsAt M N w fun x => Function.invFun e (π x.2) := by
    refine interpretsAt_atomicInterpretation (S := S) (π := fun x => Function.invFun e (π x))
      (fun b => ?_) (fun x y hx hy => ?_) (fun f x y hx hy => ?_) (fun r x hx => ?_) w
    · obtain ⟨x, hx⟩ := quotientMap_surjective L M X (e b)
      exact ⟨x, ⟨b, hx.symm⟩, (congrArg _ hx).trans (hinv b)⟩
    · obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      change π x = π y ↔ Function.invFun e (π x) = Function.invFun e (π y)
      rw [← ha, ← hb, hinv, hinv, he.eq_iff]
    · choose a ha using hx
      obtain ⟨b, hb⟩ := hy
      change (∃ a', (Sum.elim (fun j => π (x j)) fun _ => π y) =
        Sum.elim (e ∘ a') fun _ => e (Structure.funMap f a')) ↔
          Structure.funMap f (fun i => Function.invFun e (π (x i))) = Function.invFun e (π y)
      simp only [← ha, ← hb, hinv]
      constructor
      · rintro ⟨a', h⟩
        obtain rfl : a = a' := funext fun i => he (congrFun h (.inl i))
        exact (he (congrFun h (.inr 0))).symm
      · rintro rfl
        exact ⟨a, rfl⟩
    · choose a ha using hx
      change (∃ a', (fun j => π (x j)) = e ∘ a' ∧ Structure.RelMap r a') ↔
        Structure.RelMap r fun i => Function.invFun e (π (x i))
      simp only [← ha, hinv]
      constructor
      · rintro ⟨a', h, h'⟩
        obtain rfl : a = a' := funext fun i => he (congrFun h i)
        exact h'
      · exact fun h => ⟨a, rfl, h⟩
  -- The finite theory `U'` says that these relations define a model of `U`.
  let U' : (indexedLanguage (AtomVar L' d)).Theory := I.validityTheory ∪ I.translateSentence '' U
  have hMU : M ⊨ U' := by
    refine (Theory.model_iff _).2 ?_
    rintro σ (hσ | ⟨τ, hτ, rfl⟩)
    · exact ((I.models_validityTheory_iff M).2
        ⟨⟨Fin.elim0, fun h => h⟩, fun w _ => (hI w).validAt⟩).realize_of_mem σ hσ
    · exact (I.realize_translateSentence_iff (π := fun _ x => Function.invFun e (π x.2))
        (fun w _ => hI w) ⟨Fin.elim0, fun h => h⟩ τ).2 (hN.realize_of_mem τ hτ)
  have hU' : U'.IsEssentiallyUndecidable :=
    ⟨Theory.Model.isSatisfiable M, fun V hUV hV => hU.undecidable_of_piecewiseInterprets hV
      ⟨I, fun σ hσ => Theory.models_sentence_of_mem (hUV (.inl hσ)),
        fun σ hσ => Theory.models_sentence_of_mem (hUV (.inr ⟨σ, hσ, rfl⟩))⟩⟩
  -- The structure on `M` is definable in `M`.
  refine isUndecidable_completeTheory_of_definable hU' (I.validityTheory_finite.union
    (hUfin.image _)) (N := M) hMU (e := id) Function.injective_id ?_ (fun f => f.elim)
    fun {m} r => ?_
  · convert (Set.definable_univ : (univ : Set M).Definable L (univ : Set (Fin 1 → M))) using 1
    exact eq_univ_of_forall fun v => ⟨v 0, funext fun i => congrArg v (Subsingleton.elim i 0)⟩
  · obtain ⟨j, rfl⟩ := r
    convert (hS j).preimage_comp (Finite.equivFin (AtomVar L' d j)) using 1
    ext v
    exact ⟨fun ⟨a, ha, h⟩ => ha ▸ h, fun h => ⟨v, rfl, h⟩⟩

/-- If a structure that is isomorphic to `(ℕ, +, ·)` is definable with parameters in a quotient `X`
of a power of the structure `M` by a definable equivalence relation, then the theory of `M` is
undecidable. The symbols of the language are numbered in a computable way. -/
theorem DefinesNatOver.isUndecidable_completeTheory {L : Language.{0, 0}} [ComputableLanguage L]
    {M : Type w} [L.Structure M] {X : Type*} [DefinableSpace L M X] [IsDefinableQuotient L M X]
    (h : DefinesNatOver L M X) : (L.completeTheory M).IsUndecidable := by
  obtain ⟨e, he, hdom, hadd, hmul⟩ := h
  have hQ : Arithmetic.robinsonQ.IsEssentiallyUndecidable :=
    Theory.isEssentiallyUndecidable_of_interprets_theoryR (Theory.Model.isSatisfiable ℕ)
      ⟨_, Arithmetic.robinsonQ_interpretsVia_theoryR⟩
  have : Finite (Σ m, Language.arithmetic.Functions m) :=
    Finite.of_injective (β := Language.arithmetic.Symbols) Sum.inl Sum.inl_injective
  have : Finite (Σ m, Language.arithmetic.Relations m) :=
    Finite.of_injective (β := Language.arithmetic.Symbols) Sum.inr Sum.inr_injective
  -- The image of the graph of a binary operation, as a set of triples in two forms.
  have hop {op : ℕ → ℕ → ℕ} (hop : L.IsDefinableSet M
      {v : Fin 3 → X | ∃ a b, v 0 = e a ∧ v 1 = e b ∧ v 2 = e (op a b)}) :
      L.IsDefinableSet M {v : Fin 2 ⊕ Fin 1 → X |
        ∃ a : Fin 2 → ℕ, v = Sum.elim (e ∘ a) fun _ => e (op (a 0) (a 1))} := by
    have h₁ : L.IsDefinableSet M {v : Fin 2 ⊕ Fin 1 → X |
        ∃ a b, v (.inl 0) = e a ∧ v (.inl 1) = e b ∧ v (.inr 0) = e (op a b)} :=
      hop.comp (g := fun v : Fin 2 ⊕ Fin 1 → X => ![v (.inl 0), v (.inl 1), v (.inr 0)])
        (by fun_prop)
    convert h₁ using 1
    ext v
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a 0, a 1, rfl, rfl, rfl⟩
    · rintro ⟨a, b, ha, hb, hab⟩
      refine ⟨![a, b], funext ?_⟩
      rintro (i | i)
      · fin_cases i
        · exact ha
        · exact hb
      · fin_cases i
        exact hab
  -- The value of a constant.
  have hconst (b : X) : L.IsDefinableSet M
      {v : Fin 0 ⊕ Fin 1 → X | ∃ a : Fin 0 → ℕ, v = Sum.elim (e ∘ a) fun _ => b} := by
    have h₁ : L.IsDefinableSet M {v : Fin 0 ⊕ Fin 1 → X | v (.inr 0) = b} :=
      IsDefinableQuotient.eq (by fun_prop) (by fun_prop)
    convert h₁ using 1
    ext v
    refine ⟨fun ⟨a, ha⟩ => congrFun ha (.inr 0), fun hv => ⟨Fin.elim0, funext ?_⟩⟩
    rintro (i | i)
    · exact i.elim0
    · fin_cases i
      exact hv
  refine isUndecidable_completeTheory_of_isDefinableSet hQ Arithmetic.robinsonQ_finite
    Nat.models_robinsonQ he hdom (fun f => ?_) fun r => ?_
  · match f with
    | .inl .zero => exact hconst (e 0)
    | .inl .one => exact hconst (e 1)
    | .inl .add => exact hop hadd
    | .inl .mul => exact hop hmul
  · match r with
    | .inr .le =>
      have hle : L.IsDefinableSet M {v : Fin 2 → X | ∃ z : X, ∃ a b : ℕ,
          z = e a ∧ v 0 = e b ∧ v 1 = e (a + b)} :=
        IsDefinableQuotient.exists_elem (hadd.comp
          (g := fun x : (Fin 2 → X) × X => ![x.2, x.1 0, x.1 1]) (by fun_prop))
      convert hle using 1
      ext v
      constructor
      · rintro ⟨a, rfl, ha : a 0 ≤ a 1⟩
        exact ⟨_, a 1 - a 0, a 0, rfl, rfl, congrArg e (Nat.sub_add_cancel ha).symm⟩
      · rintro ⟨_, a, b, -, hb, hab⟩
        refine ⟨![b, a + b], funext fun i => ?_, Nat.le_add_left b a⟩
        fin_cases i
        · exact hb
        · exact hab

end Undecidable

end P0095
