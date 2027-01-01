module

public import Formalized.P0128.LimitsGeneric
public import Formalized.P0128.Pseudofinite
import Formalized.P0128.LimitsExistence
import Mathlib.FieldTheory.Finiteness

/-!
# P0128: generic alternating maps to a space of finite dimension

Let `K` be a finite field, let `r` and `w` be natural numbers, and let
`T = P0128.altTheory K r w` be the theory of all generic alternating maps `C : V^(r+1) → K^w`, that
is, the set of all sentences that are true in all of them. (The definition of "generic" is
`P0128.IsGenericMap`. In the paper the number of variables is `k = r + 1`.)

**Theorem** (`P0128.main_limits_finite`). Let `r ≥ 1` and `w ≥ 1`.
1. `T` is finitely axiomatizable if and only if `r = 1`, that is `k = 2`, and `w ≥ 2`.
2. `T` is pseudofinite if and only if `r = 1` and `w = 1`.

This is Theorem 7.1 of the paper for `w < ∞`. The case `w = ∞` is in
`Formalized.P0128.LimitsTwoSorts`.

The consequences of `T` are the sentences in `T` (`P0128.altTheory_models_iff`). The theory has a
model for all `r` and `w`, because there are generic maps (`P0128.exists_isGenericMap`). The spaces
`V` lie in the lowest universe. The language is finite, so by the theorem of Löwenheim and Skolem
this is no restriction.

**The language** `P0128.altLang K r w` is finite. It has a constant `0`, a binary function symbol
`+`, a function symbol for the multiplication by `c`, for every `c` in `K`, and a relation symbol
for each of the conditions `C(x₁, …, x_{r+1})ᵢ = c`. So the structure is the space `V` with the `w`
components of `C`. For `r = 1` this is, up to the names of the symbols, the language
`P0128.mixedLang K w 0` for spaces with `w` alternating forms, and `T` is the theory of the infinite
spaces with `w` forms that satisfy (S) (`P0128.model_altTheory_one_iff`).

**The proof.** The sentence `φ_d` (`P0128.altApprox K r w d`) says that the structure is a space
`V ≠ 0` with an alternating map, that `(G_d)` is true, and that there are at least `d` elements. A
structure is a model of `T` if and only if it is a generic map (`P0128.model_altTheory_iff`), and if
and only if all `φ_d` are true in it. So by compactness every sentence of `T` follows from one of
the `φ_d`.

* For `r ≥ 2` every `φ_d` is true in a structure that is not a model of `T`
  (`P0128.exists_genericUpTo_not_isGenericMap`), so `T` is not finitely axiomatizable.
* If `r ≥ 1` and `w ≥ 2`, or if `r ≥ 2`, then `φ_d` has no finite model for large `d`
  (`P0128.GenericUpTo.finrank_le`), so `T` is not pseudofinite.
* For `r = 1` the statement `(G_w)` implies all others and, for `w ≥ 2` and `V ≠ 0`, that `V` is
  infinite. For `r = w = 1` every `φ_d` has a finite model. Both follow from the results on spaces
  with forms.
-/

@[expose] public noncomputable section

namespace P0128

open FirstOrder Language Structure Cardinal Module

/-! ### Finitely axiomatizable and pseudofinite theories -/

section Notions

variable {L : Language.{0, 0}}

/-- A theory is **finitely axiomatizable** if there is a finite set of sentences with the same
consequences. -/
def IsFinitelyAxiomatizable (T : L.Theory) : Prop :=
  ∃ T' : L.Theory, T'.Finite ∧ ∀ ψ : L.Sentence, T' ⊨ᵇ ψ ↔ T ⊨ᵇ ψ

/-- A theory is **pseudofinite** if each of its consequences is true in some finite (nonempty)
structure. -/
def IsPseudofiniteTheory (T : L.Theory) : Prop :=
  ∀ ψ : L.Sentence, T ⊨ᵇ ψ → ∃ (M : Type) (_ : L.Structure M), Finite M ∧ Nonempty M ∧ M ⊨ ψ

/-- **Compactness.** Let `φ₀, φ₁, …` be sentences such that every structure in which all of them are
true is a model of `T`. Then for every consequence `ψ` of `T` there is a number `d` such that `ψ` is
true in all structures in which `φ₀, …, φ_d` are true. -/
theorem exists_forall_le {T : L.Theory} {φ : ℕ → L.Sentence}
    (h : ∀ (M : Type) [L.Structure M] [Nonempty M], (∀ d, M ⊨ φ d) → M ⊨ T) {ψ : L.Sentence}
    (hψ : T ⊨ᵇ ψ) :
    ∃ d, ∀ (M : Type) [L.Structure M] [Nonempty M], (∀ i ≤ d, M ⊨ φ i) → M ⊨ ψ := by
  have h₁ : Set.range φ ⊨ᵇ ψ := Theory.models_sentence_iff.2 fun M => by
    have : M ⊨ T := h M fun d => Theory.realize_sentence_of_mem (Set.range φ) ⟨d, rfl⟩
    exact hψ.realize_sentence M
  obtain ⟨T₀, hT₀, h₂⟩ := Theory.models_iff_finset_models.1 h₁
  choose! f hf using fun χ (hχ : χ ∈ T₀) => hT₀ hχ
  refine ⟨T₀.sup f, fun M _ _ hM => ?_⟩
  have : M ⊨ (T₀ : L.Theory) := (Theory.model_iff _).2 fun χ hχ =>
    hf χ hχ ▸ hM _ (Finset.le_sup (f := f) hχ)
  exact h₂.realize_sentence M

/-- Let `φ₀, φ₁, …` be sentences that together imply `T`. If for every `d` there is a structure in
which `φ₀, …, φ_d` are true and which is not a model of `T`, then `T` is not finitely
axiomatizable. -/
theorem not_isFinitelyAxiomatizable {T : L.Theory} {φ : ℕ → L.Sentence}
    (h : ∀ (M : Type) [L.Structure M] [Nonempty M], (∀ d, M ⊨ φ d) → M ⊨ T)
    (h' : ∀ d, ∃ (M : Type) (_ : L.Structure M), Nonempty M ∧ (∀ i ≤ d, M ⊨ φ i) ∧ ¬ M ⊨ T) :
    ¬ IsFinitelyAxiomatizable T := by
  rintro ⟨T', hT', hT⟩
  choose! f hf using fun χ (hχ : χ ∈ T') =>
    exists_forall_le h ((hT χ).1 (Theory.models_sentence_of_mem hχ))
  obtain ⟨M, _, _, hM, hMT⟩ := h' (hT'.toFinset.sup f)
  have : M ⊨ T' := (Theory.model_iff _).2 fun χ hχ => hf χ hχ M fun i hi =>
    hM i (hi.trans (Finset.le_sup (f := f) (hT'.mem_toFinset.2 hχ)))
  exact hMT ((Theory.model_iff _).2 fun ψ hψ =>
    ((hT ψ).2 (Theory.models_sentence_of_mem hψ)).realize_sentence M)

/-- Let `φ₀, φ₁, …` be sentences that together imply `T`. If for every `d` there is a finite
structure in which `φ₀, …, φ_d` are true, then `T` is pseudofinite. -/
theorem isPseudofiniteTheory {T : L.Theory} {φ : ℕ → L.Sentence}
    (h : ∀ (M : Type) [L.Structure M] [Nonempty M], (∀ d, M ⊨ φ d) → M ⊨ T)
    (h' : ∀ d, ∃ (M : Type) (_ : L.Structure M), Finite M ∧ Nonempty M ∧ ∀ i ≤ d, M ⊨ φ i) :
    IsPseudofiniteTheory T := fun ψ hψ => by
  obtain ⟨d, hd⟩ := exists_forall_le h hψ
  obtain ⟨M, _, h₁, h₂, hM⟩ := h' d
  exact ⟨M, _, h₁, h₂, hd M hM⟩

end Notions

/-! ### The language -/

/-- The relation symbols: `form i c` stands for the condition `C(x₁, …, x_{r+1})ᵢ = c`. -/
inductive AltRel (K : Type) (r w : ℕ) : ℕ → Type
  | form (i : Fin w) (c : K) : AltRel K r w (r + 1)

/-- The language of the spaces `V` over `K` with an alternating map `C : V^(r+1) → K^w`: the symbols
`0` and `+`, a function symbol for the multiplication by each `c` in `K`, and a relation symbol for
each of the conditions `C(x₁, …, x_{r+1})ᵢ = c`. -/
def altLang (K : Type) (r w : ℕ) : Language.{0, 0} := ⟨MixedFunc K, AltRel K r w⟩

variable {K : Type} {r w : ℕ}

/-- If `K` is finite, then the language has only finitely many symbols. -/
instance [Finite K] : Finite (altLang K r w).Symbols :=
  Finite.of_surjective (fun s : Bool ⊕ K ⊕ (Fin w × K) => (match s with
    | .inl true => .inl ⟨0, .zero⟩
    | .inl false => .inl ⟨2, .add⟩
    | .inr (.inl c) => .inl ⟨1, .smul c⟩
    | .inr (.inr q) => .inr ⟨r + 1, .form q.1 q.2⟩ : (altLang K r w).Symbols)) (by
      rintro (⟨_, _ | _ | c⟩ | ⟨_, ⟨i, c⟩⟩)
      exacts [⟨.inl true, rfl⟩, ⟨.inl false, rfl⟩, ⟨.inr (.inl c), rfl⟩,
        ⟨.inr (.inr (i, c)), rfl⟩])

/-- The function symbols have their usual meaning in the space `V`. -/
structure InterpretsSpace (r w : ℕ) (V : Type) [Field K] [AddCommGroup V] [Module K V]
    [(altLang K r w).Structure V] : Prop where
  funMap_zero : ∀ x : Fin 0 → V, funMap (L := altLang K r w) MixedFunc.zero x = 0
  funMap_add : ∀ x : Fin 2 → V, funMap (L := altLang K r w) MixedFunc.add x = x 0 + x 1
  funMap_smul : ∀ c (x : Fin 1 → V), funMap (L := altLang K r w) (MixedFunc.smul c) x = c • x 0

/-- The structure on the vector space `V` is the one that belongs to the alternating map `C`: the
function symbols have their usual meaning, and the relation symbols stand for the conditions
`C(x₁, …, x_{r+1})ᵢ = c`. -/
structure RepresentsAlt [Field K] {V : Type} [AddCommGroup V] [Module K V]
    [(altLang K r w).Structure V] (C : V [⋀^Fin (r + 1)]→ₗ[K] (Fin w → K)) : Prop
    extends InterpretsSpace (K := K) r w V where
  relMap_form : ∀ i c (x : Fin (r + 1) → V),
    RelMap (L := altLang K r w) (AltRel.form i c) x ↔ C x i = c

/-- The structure that belongs to an alternating map `C : V^(r+1) → K^w`. -/
@[instance_reducible]
def altStructure [Field K] {V : Type} [AddCommGroup V] [Module K V]
    (C : V [⋀^Fin (r + 1)]→ₗ[K] (Fin w → K)) : (altLang K r w).Structure V where
  funMap := fun f => match f with
    | .zero => fun _ => 0
    | .add => fun x => x 0 + x 1
    | .smul c => fun x => c • x 0
  RelMap := fun R => match R with
    | .form i c => fun x => C x i = c

/-- This structure belongs to `C`. -/
theorem representsAlt_altStructure [Field K] {V : Type} [AddCommGroup V] [Module K V]
    (C : V [⋀^Fin (r + 1)]→ₗ[K] (Fin w → K)) :
    letI := altStructure C
    RepresentsAlt C :=
  letI := altStructure C
  { funMap_zero := fun _ => rfl
    funMap_add := fun _ => rfl
    funMap_smul := fun _ _ => rfl
    relMap_form := fun _ _ _ => Iff.rfl }

/-- The structure is determined by `C`. -/
theorem RepresentsAlt.eq_altStructure [Field K] {V : Type} [AddCommGroup V] [Module K V]
    [S : (altLang K r w).Structure V] {C : V [⋀^Fin (r + 1)]→ₗ[K] (Fin w → K)}
    (h : RepresentsAlt C) : S = altStructure C := by
  refine Structure.ext ?_ ?_
  · funext n f x
    change MixedFunc K n at f
    cases f with
    | zero => exact h.funMap_zero x
    | add => exact h.funMap_add x
    | smul c => exact h.funMap_smul c x
  · funext n R x
    change AltRel K r w n at R
    cases R with
    | form i c => exact propext (h.relMap_form i c x)

/-! ### The sentences -/

section Sentences

variable {α M : Type} [(altLang K r w).Structure M]

variable (K r w) in
/-- The language of the vector spaces over `K`, without forms and functionals, is a part of the
language `altLang K r w`. -/
def spaceHom : mixedLang K 0 0 →ᴸ altLang K r w where
  onFunction := fun _ f => f
  onRelation := fun _ R => match R with
    | .form i _ => i.elim0
    | .func j _ => j.elim0

/-- The models of the axioms for vector spaces are the vector spaces `V ≠ 0`. -/
theorem realize_spaceAxiom [Field K] [Finite K] :
    M ⊨ (spaceHom K r w).onSentence (mixedAxiom K 0 0) ↔
      ∃ (_ : AddCommGroup M) (_ : Module K M), InterpretsSpace (K := K) r w M ∧ Nontrivial M := by
  let _ := (spaceHom K r w).reduct M
  rw [LHom.realize_onSentence, ← Theory.model_singleton_iff, ← mixedTheory, model_mixedTheory_iff]
  constructor
  · rintro ⟨_, _, F, hF, hM, -⟩
    exact ⟨_, _, ⟨hF.funMap_zero, hF.funMap_add, hF.funMap_smul⟩, hM⟩
  · rintro ⟨_, _, h, hM⟩
    refine ⟨_, _, ⟨⟨fun i => i.elim0, fun i => i.elim0⟩, fun j => j.elim0⟩,
      ⟨h.funMap_zero, h.funMap_add, h.funMap_smul, fun i => i.elim0, fun j => j.elim0⟩, hM,
      fun a l hal => ?_⟩
    exact (hal.elim (fun h => h (Subsingleton.elim _ _)) fun h => h (Subsingleton.elim _ _)).elim

instance : Add ((altLang K r w).Term α) := ⟨fun s t => .func MixedFunc.add ![s, t]⟩

instance : SMul K ((altLang K r w).Term α) := ⟨fun c t => .func (MixedFunc.smul c) ![t]⟩

/-- The formula `C(t₁, …, t_{r+1})ᵢ = c`. -/
def altEq (i : Fin w) (c : K) (t : Fin (r + 1) → (altLang K r w).Term α) :
    (altLang K r w).Formula α :=
  Relations.formula (L := altLang K r w) (AltRel.form i c) t

theorem realize_altEq (i : Fin w) (c : K) (t : Fin (r + 1) → (altLang K r w).Term α) (v : α → M) :
    (altEq i c t).Realize v ↔
      RelMap (L := altLang K r w) (AltRel.form i c) fun l => (t l).realize v :=
  Formula.realize_rel

theorem realize_update (x : Fin (r + 1) → (altLang K r w).Term α) (j : Fin (r + 1))
    (t : (altLang K r w).Term α) (v : α → M) :
    (fun l => (Function.update x j t l).realize v) =
      Function.update (fun l => (x l).realize v) j (t.realize v) :=
  funext fun l => Function.apply_update (fun _ s => Term.realize v s) x j t l

theorem realize_cons (t : (altLang K r w).Term α) (x : Fin r → (altLang K r w).Term α)
    (v : α → M) :
    (fun l => (Fin.cons (α := fun _ => (altLang K r w).Term α) t x l).realize v) =
      Fin.cons (t.realize v) fun l => (x l).realize v :=
  funext (Fin.cases rfl fun _ => rfl)

variable [Field K]

theorem InterpretsSpace.realize_add [AddCommGroup M] [Module K M]
    (h : InterpretsSpace (K := K) r w M) (s t : (altLang K r w).Term α) (v : α → M) :
    (s + t).realize v = s.realize v + t.realize v :=
  h.funMap_add _

theorem InterpretsSpace.realize_smul [AddCommGroup M] [Module K M]
    (h : InterpretsSpace (K := K) r w M) (c : K) (t : (altLang K r w).Term α) (v : α → M) :
    (c • t).realize v = c • t.realize v :=
  h.funMap_smul _ _

variable [Finite K]

variable (K r) in
/-- The axioms for the component `Cᵢ` of an alternating map. There is one block of quantifiers, over
`x₁, …, x_{r+1}, y, z`. The axioms are: there is exactly one `c` with `C(x)ᵢ = c`; the function is
linear in each variable; and it is zero if two of the arguments are equal. -/
def altFormAxiom (i : Fin w) : (altLang K r w).Sentence :=
  let x (l : Fin (r + 1)) : (altLang K r w).Term (Empty ⊕ (Fin (r + 1) ⊕ Bool)) :=
    .var (.inr (.inl l))
  let y (b : Bool) : (altLang K r w).Term (Empty ⊕ (Fin (r + 1) ⊕ Bool)) := .var (.inr (.inr b))
  Formula.iAlls (Fin (r + 1) ⊕ Bool) (
    (Formula.iSup fun c : K => altEq i c x) ⊓
    (Formula.iInf fun c : {c : K × K // c.1 ≠ c.2} => ∼(altEq i c.1.1 x ⊓ altEq i c.1.2 x)) ⊓
    (Formula.iInf fun q : Fin (r + 1) × K × K =>
      (altEq i q.2.1 (Function.update x q.1 (y true))).imp
        ((altEq i q.2.2 (Function.update x q.1 (y false))).imp
          (altEq i (q.2.1 + q.2.2) (Function.update x q.1 (y true + y false))))) ⊓
    (Formula.iInf fun q : Fin (r + 1) × K × K =>
      (altEq i q.2.2 (Function.update x q.1 (y true))).imp
        (altEq i (q.2.1 * q.2.2) (Function.update x q.1 (q.2.1 • y true)))) ⊓
    (Formula.iInf fun q : {q : Fin (r + 1) × Fin (r + 1) // q.1 ≠ q.2} =>
      ((x q.1.1).equal (x q.1.2)).imp (altEq i 0 x)))

/-- What these axioms say. -/
theorem InterpretsSpace.realize_altFormAxiom [AddCommGroup M] [Module K M]
    (h : InterpretsSpace (K := K) r w M) (i : Fin w)
    {R : K → (Fin (r + 1) → M) → Prop}
    (hR : ∀ c x, RelMap (L := altLang K r w) (AltRel.form i c) x ↔ R c x) :
    M ⊨ altFormAxiom K r i ↔ ∀ (x : Fin (r + 1) → M) (y z : M),
      (∃ c, R c x) ∧ (∀ c d, c ≠ d → ¬ (R c x ∧ R d x)) ∧
      (∀ j c d, R c (Function.update x j y) → R d (Function.update x j z) →
        R (c + d) (Function.update x j (y + z))) ∧
      (∀ j c d, R d (Function.update x j y) → R (c * d) (Function.update x j (c • y))) ∧
      ∀ p q, p ≠ q → x p = x q → R 0 x := by
  refine Formula.realize_iAlls.trans ?_
  simp only [Formula.realize_inf, Formula.realize_iSup, Formula.realize_iInf, Formula.realize_not,
    Formula.realize_imp, Formula.realize_equal, realize_altEq, realize_update, h.realize_add,
    h.realize_smul, Term.realize_var, Sum.elim_inr, hR, Subtype.forall, Prod.forall, and_assoc]
  constructor
  · intro H x y z
    simpa using H (Sum.elim x fun b => bif b then y else z)
  · intro H v
    exact H (v ∘ Sum.inl) (v (.inr true)) (v (.inr false))

/-- If these axioms are true, then the relations belong to an alternating map. -/
theorem InterpretsSpace.exists_representsAlt [AddCommGroup M] [Module K M]
    (h : InterpretsSpace (K := K) r w M) (H : ∀ i : Fin w, M ⊨ altFormAxiom K r i) :
    ∃ C : M [⋀^Fin (r + 1)]→ₗ[K] (Fin w → K), RepresentsAlt C := by
  have H' i := (h.realize_altFormAxiom i fun _ _ => Iff.rfl).1 (H i)
  choose B hB using fun i x => (H' i x 0 0).1
  have hB' (i c x) : RelMap (L := altLang K r w) (AltRel.form i c) x ↔ B i x = c :=
    ⟨fun hc => by_contra fun hne => (H' i x 0 0).2.1 _ _ hne ⟨hB i x, hc⟩, fun hc => hc ▸ hB i x⟩
  simp only [hB'] at H'
  refine ⟨{ toFun := fun x i => B i x
            map_update_add' := ?_
            map_update_smul' := ?_
            map_eq_zero_of_eq' := fun x p q hx hpq => funext fun i =>
              (H' i x 0 0).2.2.2.2 p q hpq hx }, { h with relMap_form := fun i c x => hB' i c x }⟩
  · intro inst x j y z
    obtain rfl : inst = instDecidableEqFin _ := Subsingleton.elim _ _
    exact funext fun i => (H' i x y z).2.2.1 j _ _ rfl rfl
  · intro inst x j c y
    obtain rfl : inst = instDecidableEqFin _ := Subsingleton.elim _ _
    exact funext fun i => (H' i x y 0).2.2.2.1 j c _ rfl

/-- These axioms are true for alternating maps. -/
theorem RepresentsAlt.realize_altFormAxiom [AddCommGroup M] [Module K M]
    {C : M [⋀^Fin (r + 1)]→ₗ[K] (Fin w → K)} (h : RepresentsAlt C) (i : Fin w) :
    M ⊨ altFormAxiom K r i := by
  refine (h.toInterpretsSpace.realize_altFormAxiom i (h.relMap_form i)).2 fun x y z =>
    ⟨⟨_, rfl⟩, fun c d hcd hc => hcd (hc.1.symm.trans hc.2), ?_, ?_, ?_⟩
  · rintro j c d rfl rfl
    simp
  · rintro j c d rfl
    simp
  · intro p q hpq hx
    rw [C.map_eq_zero_of_eq x hx hpq]
    rfl

variable (K r w) in
/-- The axiom for a space `V ≠ 0` with an alternating map `V^(r+1) → K^w`. -/
def altAxiom : (altLang K r w).Sentence :=
  (spaceHom K r w).onSentence (mixedAxiom K 0 0) ⊓ Formula.iInf (altFormAxiom K r)

/-- The models of this axiom are the spaces `V ≠ 0` with an alternating map. -/
theorem realize_altAxiom : M ⊨ altAxiom K r w ↔ ∃ (_ : AddCommGroup M) (_ : Module K M)
    (C : M [⋀^Fin (r + 1)]→ₗ[K] (Fin w → K)), RepresentsAlt C ∧ Nontrivial M := by
  rw [altAxiom, Sentence.realize_inf, realize_spaceAxiom]
  have : M ⊨ Formula.iInf (altFormAxiom K r (w := w)) ↔ ∀ i, M ⊨ altFormAxiom K r i :=
    Formula.realize_iInf
  rw [this]
  constructor
  · rintro ⟨⟨_, _, h, hM⟩, H⟩
    obtain ⟨C, hC⟩ := h.exists_representsAlt H
    exact ⟨_, _, C, hC, hM⟩
  · rintro ⟨_, _, C, hC, hM⟩
    exact ⟨⟨_, _, hC.toInterpretsSpace, hM⟩, hC.realize_altFormAxiom⟩

instance (E : Type) [AddCommGroup E] [Module K E] [Finite E] :
    Finite (E [⋀^Fin r]→ₗ[K] (Fin w → K)) :=
  Finite.of_injective _ DFunLike.coe_injective

variable (K r w) in
/-- The sentence says: for all injective linear maps `a` from the finite space `E` to `V` and all
alternating maps `δ : E^r → K^w` there is an `x` in `V` with
`C(x, a(c₁), …, a(c_r)) = δ(c₁, …, c_r)` for all `cᵢ` in `E`. The map `a` is given by a tuple of
elements that is indexed by `E`. -/
def genericSentence (E : Type) [AddCommGroup E] [Module K E] [Finite E] :
    (altLang K r w).Sentence :=
  let a (e : E) : (altLang K r w).Term (Empty ⊕ E) := .var (.inr e)
  Formula.iAlls E (
    ((Formula.iInf fun q : E × E => (a (q.1 + q.2)).equal (a q.1 + a q.2)) ⊓
      (Formula.iInf fun q : K × E => (a (q.1 • q.2)).equal (q.1 • a q.2)) ⊓
      (Formula.iInf fun q : {q : E × E // q.1 ≠ q.2} => ∼((a q.1.1).equal (a q.1.2)))).imp
    (Formula.iInf fun δ : E [⋀^Fin r]→ₗ[K] (Fin w → K) =>
      Formula.iExs Unit (Formula.iInf fun q : (Fin r → E) × Fin w =>
        altEq q.2 (δ q.1 q.2) (Fin.cons (.var (.inr ())) fun j => .var (.inl (.inr (q.1 j)))))))

/-- What this sentence says. -/
theorem RepresentsAlt.realize_genericSentence [AddCommGroup M] [Module K M]
    {C : M [⋀^Fin (r + 1)]→ₗ[K] (Fin w → K)} (h : RepresentsAlt C) (E : Type) [AddCommGroup E]
    [Module K E] [Finite E] :
    M ⊨ genericSentence K r w E ↔ ∀ a : E →ₗ[K] M, Function.Injective a →
      ∀ δ : E [⋀^Fin r]→ₗ[K] (Fin w → K), ∃ x : M, ∀ c : Fin r → E,
        C (Fin.cons x (a ∘ c)) = δ c := by
  refine Formula.realize_iAlls.trans ?_
  simp only [Formula.realize_inf, Formula.realize_iInf, Formula.realize_not, Formula.realize_iExs,
    Formula.realize_imp, Formula.realize_equal, realize_altEq, realize_cons, h.realize_add,
    h.realize_smul, Term.realize_var, Sum.elim_inr, Sum.elim_inl, h.relMap_form, Subtype.forall,
    Prod.forall, and_assoc]
  constructor
  · intro H a ha δ
    obtain ⟨x, hx⟩ := H a ⟨map_add a, map_smul a, fun c d hcd => ha.ne hcd⟩ δ
    exact ⟨x (), fun c => funext fun i => hx c i⟩
  · rintro H v ⟨h₁, h₂, h₃⟩ δ
    obtain ⟨x, hx⟩ := H { toFun := v, map_add' := h₁, map_smul' := h₂ }
      (fun c d hcd => by_contra fun hne => h₃ c d hne hcd) δ
    exact ⟨fun _ => x, fun c i => congrFun (hx c) i⟩

variable (K r w) in
/-- The sentence `φ_d`: the structure is a space `V ≠ 0` with an alternating map `V^(r+1) → K^w`,
the statement `(G_d)` is true, and there are at least `d` elements. -/
def altApprox (d : ℕ) : (altLang K r w).Sentence :=
  altAxiom K r w ⊓ (Formula.iInf fun m : Fin (d + 1) => genericSentence K r w (Fin m → K)) ⊓
    Sentence.cardGe (altLang K r w) d

/-- What `φ_d` says. -/
theorem RepresentsAlt.realize_altApprox [AddCommGroup M] [Module K M] [Nontrivial M]
    {C : M [⋀^Fin (r + 1)]→ₗ[K] (Fin w → K)} (h : RepresentsAlt C) (d : ℕ) :
    M ⊨ altApprox K r w d ↔ GenericUpTo C d ∧ (d : Cardinal) ≤ #M := by
  have h₁ : M ⊨ altAxiom K r w := realize_altAxiom.2 ⟨_, _, C, h, inferInstance⟩
  have h₂ : M ⊨ (Formula.iInf fun m : Fin (d + 1) => genericSentence K r w (Fin m → K)) ↔
      ∀ m : Fin (d + 1), M ⊨ genericSentence K r w (Fin m → K) := Formula.realize_iInf
  rw [altApprox, Sentence.realize_inf, Sentence.realize_inf, Sentence.realize_cardGe, h₂,
    and_iff_right h₁, genericUpTo_iff]
  refine and_congr_left fun _ => ⟨fun H m hm => ?_, fun H m => ?_⟩
  · exact (h.realize_genericSentence _).1 (H ⟨m, Nat.lt_succ_of_le hm⟩)
  · exact (h.realize_genericSentence _).2 (H m (Nat.le_of_lt_succ m.2))

/-- What `φ_d` says about an arbitrary structure. -/
theorem exists_of_realize_altApprox {d : ℕ} (h : M ⊨ altApprox K r w d) :
    ∃ (_ : AddCommGroup M) (_ : Module K M) (C : M [⋀^Fin (r + 1)]→ₗ[K] (Fin w → K)),
      RepresentsAlt C ∧ Nontrivial M ∧ GenericUpTo C d ∧ (d : Cardinal) ≤ #M := by
  have h₁ := h
  rw [altApprox, Sentence.realize_inf, Sentence.realize_inf, realize_altAxiom] at h₁
  obtain ⟨⟨⟨_, _, C, hC, _⟩, -⟩, -⟩ := h₁
  exact ⟨_, _, C, hC, inferInstance, (hC.realize_altApprox d).1 h⟩

end Sentences

/-! ### The theory of the generic maps -/

section Theory

variable (K r w) in
/-- **The theory of all generic alternating maps** `V^(r+1) → K^w`: the set of all sentences that
are true in all of them. -/
def altTheory [Field K] : (altLang K r w).Theory :=
  {φ | ∀ (V : Type) [AddCommGroup V] [Module K V] (C : V [⋀^Fin (r + 1)]→ₗ[K] (Fin w → K)),
    IsGenericMap C → letI := altStructure C; V ⊨ φ}

variable [Field K] [Finite K] {M : Type} [(altLang K r w).Structure M]

/-- The sentences `φ_d` belong to the theory. -/
theorem altApprox_mem (d : ℕ) : altApprox K r w d ∈ altTheory K r w := by
  intro V _ _ C hC
  let _ := altStructure C
  have := hC.infinite
  exact ((representsAlt_altStructure C).realize_altApprox d).2
    ⟨(isGenericMap_iff.1 hC).2 d, natCast_le_aleph0.trans (aleph0_le_mk V)⟩

/-- The structure of an alternating map is a model of the theory if and only if the map is
generic. -/
theorem RepresentsAlt.model_altTheory_iff [AddCommGroup M] [Module K M]
    {C : M [⋀^Fin (r + 1)]→ₗ[K] (Fin w → K)} (h : RepresentsAlt C) :
    M ⊨ altTheory K r w ↔ IsGenericMap C := by
  constructor
  · intro hM
    have H (d : ℕ) : M ⊨ altApprox K r w d := (Theory.model_iff _).1 hM _ (altApprox_mem d)
    have : Nontrivial M := by
      obtain ⟨_, _, _, _, h, -⟩ := exists_of_realize_altApprox (H 0)
      exact h
    refine isGenericMap_iff.2 ⟨infinite_iff.2 (aleph0_le.2 fun d => ?_), fun d => ?_⟩
    exacts [((h.realize_altApprox d).1 (H d)).2, ((h.realize_altApprox d).1 (H d)).1]
  · intro hC
    refine (Theory.model_iff _).2 fun ψ hψ => ?_
    have := hψ M C hC
    rwa [← h.eq_altStructure] at this

/-- **The models of the theory** are the generic alternating maps. -/
theorem model_altTheory_iff : M ⊨ altTheory K r w ↔ ∃ (_ : AddCommGroup M) (_ : Module K M)
    (C : M [⋀^Fin (r + 1)]→ₗ[K] (Fin w → K)), RepresentsAlt C ∧ IsGenericMap C := by
  constructor
  · intro hM
    obtain ⟨_, _, C, hC, -⟩ :=
      exists_of_realize_altApprox ((Theory.model_iff _).1 hM _ (altApprox_mem (K := K) 0))
    exact ⟨_, _, C, hC, hC.model_altTheory_iff.1 hM⟩
  · rintro ⟨_, _, C, hC, h⟩
    exact hC.model_altTheory_iff.2 h

/-- A structure in which all sentences `φ_d` are true is a model of the theory. -/
theorem model_altTheory_of_forall [Nonempty M] (h : ∀ d, M ⊨ altApprox K r w d) :
    M ⊨ altTheory K r w := by
  obtain ⟨_, _, C, hC, _, -⟩ := exists_of_realize_altApprox (h 0)
  have H d := (hC.realize_altApprox d).1 (h d)
  exact hC.model_altTheory_iff.2
    (isGenericMap_iff.2 ⟨infinite_iff.2 (aleph0_le.2 fun d => (H d).2), fun d => (H d).1⟩)

/-- The theory contains all its consequences. -/
theorem altTheory_models_iff (ψ : (altLang K r w).Sentence) :
    altTheory K r w ⊨ᵇ ψ ↔ ψ ∈ altTheory K r w := by
  refine ⟨fun h V _ _ C hC => ?_, Theory.models_sentence_of_mem⟩
  let _ := altStructure C
  have : V ⊨ altTheory K r w := (representsAlt_altStructure C).model_altTheory_iff.2 hC
  exact h.realize_sentence V

/-- **For two variables this is the theory of `w` forms**, up to the names of the symbols
(Lemma 2.1): the structure of an alternating map `C : V² → K^w` is a model of
`P0128.altTheory K 1 w` if and only if the structure of the space `V` with the components of `C` is
a model of the theory `P0128.infiniteMixedTheory K w 0` of the infinite spaces with `w` alternating
forms that satisfy (S). -/
theorem model_altTheory_one_iff {V : Type} [AddCommGroup V] [Module K V]
    (C : V [⋀^Fin (1 + 1)]→ₗ[K] (Fin w → K)) :
    (letI := altStructure C; V ⊨ altTheory K 1 w) ↔
      letI := mixedStructure (m := 0) ⟨componentForms C, fun j => j.elim0⟩
      V ⊨ infiniteMixedTheory K w 0 := by
  let F : MixedForms K (Fin w) (Fin 0) V := ⟨componentForms C, fun j => j.elim0⟩
  let _ := altStructure C
  let _ := mixedStructure F
  have hF := representsMixed_mixedStructure F
  -- the zero vector and the values of the forms can be read off from the structure
  obtain ⟨o, ho, ho'⟩ : ∃ o : V, o = 0 ∧
      funMap (L := mixedLang K w 0) MixedFunc.zero (![] : Fin 0 → V) = o := ⟨0, rfl, rfl⟩
  have hB (i : Fin w) (x y : V) : RelMap (L := mixedLang K w 0)
      (MixedRel.form i ((componentForms C).B i x y)) ![x, y] := (hF.relMap_form i _ _).2 rfl
  rw [(representsAlt_altStructure C).model_altTheory_iff, isGenericMap_iff_separates,
    model_infiniteMixedTheory_iff]
  constructor
  · rintro ⟨h, hS⟩
    refine ⟨_, _, F, hF, fun a l hal => ?_, h⟩
    simpa [F] using hS a (hal.resolve_right fun hl => hl (Subsingleton.elim _ _))
  · rintro ⟨_, _, F', hF', hS, h⟩
    refine ⟨h, fun a ha => ?_⟩
    have ha' : a ≠ fun _ => o := fun h => ha (h.trans (funext fun _ => ho))
    rw [← ho', hF'.funMap_zero] at ha'
    obtain ⟨x, hx⟩ := hS a 0 (.inl ha')
    refine ⟨x, fun h => hx ?_⟩
    rw [Finset.univ_eq_empty (α := Fin 0), Finset.sum_empty, add_zero, ← h]
    exact Finset.sum_congr rfl fun i _ => (hF'.relMap_form i _ _).1 (hB i x (a i))

/-! ### The theorem -/

/-- For three or more variables the theory is not finitely axiomatizable (Proposition 7.3). -/
theorem not_isFinitelyAxiomatizable_altTheory (hr : 2 ≤ r) (hw : 1 ≤ w) :
    ¬ IsFinitelyAxiomatizable (altTheory K r w) := by
  have : Nonempty (Fin w) := ⟨⟨0, hw⟩⟩
  refine not_isFinitelyAxiomatizable (φ := altApprox K r w)
    (fun M _ _ => model_altTheory_of_forall) fun d => ?_
  obtain ⟨C, hC, hC'⟩ := exists_genericUpTo_not_isGenericMap (K := K) (W := Fin w → K) hr d
  let _ := altStructure C
  have h := representsAlt_altStructure C
  exact ⟨ℕ →₀ K, _, inferInstance, fun i hi => (h.realize_altApprox i).2
    ⟨hC.mono hi, natCast_le_aleph0.trans (aleph0_le_mk _)⟩,
    fun hM => hC' (h.model_altTheory_iff.1 hM)⟩

/-- For `(k, w) ≠ (2, 1)` the theory is not pseudofinite (Proposition 7.2). -/
theorem not_isPseudofiniteTheory_altTheory (h : 1 ≤ r ∧ 2 ≤ w ∨ 2 ≤ r ∧ 1 ≤ w) :
    ¬ IsPseudofiniteTheory (altTheory K r w) := by
  intro H
  let d := max (r + 2) (Nat.card K ^ (2 * r) + 1)
  obtain ⟨M, _, _, _, hM⟩ := H _ (Theory.models_sentence_of_mem (altApprox_mem d))
  obtain ⟨_, _, C, hC, _, hd, hd'⟩ := exists_of_realize_altApprox hM
  have h₁ : finrank K M ≤ 2 * r := (hd.mono (le_max_left _ _)).finrank_le (by
    refine h.imp (fun h => ⟨h.1, by simpa using h.2⟩) fun h => ⟨h.1, ?_⟩
    have : Nonempty (Fin w) := ⟨⟨0, h.2⟩⟩
    infer_instance)
  have h₂ : Nat.card M = Nat.card K ^ finrank K M := Module.natCard_eq_pow_finrank
  have h₃ : Nat.card K ^ finrank K M ≤ Nat.card K ^ (2 * r) :=
    Nat.pow_le_pow_right Nat.card_pos h₁
  rw [← Nat.cast_card, Nat.cast_le] at hd'
  have h₄ : Nat.card K ^ (2 * r) + 1 ≤ d := le_max_right _ _
  omega

/-- For two variables and `2 ≤ w < ∞` the theory is finitely axiomatizable: one of the sentences
`φ_d` is enough. This is the main theorem for `w` forms without functionals. -/
theorem isFinitelyAxiomatizable_altTheory (hw : 2 ≤ w) :
    IsFinitelyAxiomatizable (altTheory K 1 w) := by
  have key (M : Type) [(altLang K 1 w).Structure M] [Nonempty M] :
      M ⊨ altApprox K 1 w w ↔ M ⊨ altTheory K 1 w := by
    refine ⟨fun hM => ?_, fun hM => (Theory.model_iff _).1 hM _ (altApprox_mem w)⟩
    obtain ⟨_, _, C, hC, _, hd, -⟩ := exists_of_realize_altApprox hM
    have : Nontrivial (Fin w) := Fin.nontrivial_iff_two_le.2 hw
    exact hC.model_altTheory_iff.2
      (isGenericMap_iff_separates.2 ⟨hd.separates.infinite, hd.separates⟩)
  refine ⟨{altApprox K 1 w w}, Set.finite_singleton _, fun ψ => ⟨fun h => ?_, fun h => ?_⟩⟩ <;>
    refine Theory.models_sentence_iff.2 fun M => ?_
  · have : M ⊨ ({altApprox K 1 w w} : (altLang K 1 w).Theory) :=
      Theory.model_singleton_iff.2 ((key M).2 M.is_model)
    exact h.realize_sentence M
  · have : M ⊨ altTheory K 1 w := (key M).1 (Theory.model_singleton_iff.1 M.is_model)
    exact h.realize_sentence M

/-- For one form in two variables there are finite structures in which any finite part of the axioms
is true. -/
theorem exists_finite_realize_altApprox (d : ℕ) :
    ∃ (M : Type) (_ : (altLang K 1 1).Structure M), Finite M ∧ Nonempty M ∧
      (∀ i ≤ d, M ⊨ altApprox K 1 1 i) ∧ ¬ M ⊨ altTheory K 1 1 := by
  obtain ⟨V, _, _, F, _, _, hd, hF⟩ :=
    exists_finite_mixedForms (K := K) (n := 1) (m := 0) (.inr ⟨rfl, rfl⟩) d
  obtain ⟨C, hC⟩ := exists_componentForms_eq F.toForms
  have hS : (componentForms C).Separates := by
    rw [hC]
    intro a ha
    simpa using hF a 0 (.inl ha)
  let _ := altStructure C
  have h := representsAlt_altStructure C
  refine ⟨V, _, inferInstance, inferInstance, fun i hi => (h.realize_altApprox i).2
    ⟨.of_separates hS i, (Nat.cast_le.2 hi).trans hd⟩, fun hM => ?_⟩
  exact not_finite_iff_infinite.2 (h.model_altTheory_iff.1 hM).infinite inferInstance

/-- **Theorem** (Theorem 7.1 of the paper for `w < ∞`). Let `K` be a finite field, let `r ≥ 1` and
`w ≥ 1`, and let `T` be the theory of all generic alternating maps `V^(r+1) → K^w`.

1. `T` is finitely axiomatizable if and only if `r = 1` (that is, there are two variables) and
   `w ≥ 2`.
2. `T` is pseudofinite if and only if `r = 1` and `w = 1`. -/
theorem main_limits_finite (K : Type) [Field K] [Finite K] {r w : ℕ} (hr : 1 ≤ r) (hw : 1 ≤ w) :
    (IsFinitelyAxiomatizable (altTheory K r w) ↔ r = 1 ∧ 2 ≤ w) ∧
      (IsPseudofiniteTheory (altTheory K r w) ↔ r = 1 ∧ w = 1) := by
  refine ⟨⟨fun h => ?_, ?_⟩, ⟨fun h => ?_, ?_⟩⟩
  · by_contra hne
    by_cases hr' : 2 ≤ r
    · exact not_isFinitelyAxiomatizable_altTheory hr' hw h
    · obtain rfl : r = 1 := by omega
      obtain rfl : w = 1 := by omega
      refine not_isFinitelyAxiomatizable (φ := altApprox K 1 1)
        (fun M _ _ => model_altTheory_of_forall) (fun d => ?_) h
      obtain ⟨M, _, -, h₂, h₃, h₄⟩ := exists_finite_realize_altApprox (K := K) d
      exact ⟨M, _, h₂, h₃, h₄⟩
  · rintro ⟨rfl, h⟩
    exact isFinitelyAxiomatizable_altTheory h
  · by_contra hne
    exact not_isPseudofiniteTheory_altTheory (by omega) h
  · rintro ⟨rfl, rfl⟩
    refine isPseudofiniteTheory (φ := altApprox K 1 1)
      (fun M _ _ => model_altTheory_of_forall) fun d => ?_
    obtain ⟨M, _, h₁, h₂, h₃, -⟩ := exists_finite_realize_altApprox (K := K) d
    exact ⟨M, _, h₁, h₂, h₃⟩

end Theory

end P0128
