module

public import Formalized.Common.Indiscernible
public import Formalized.Common.SameType
public import TauCeti.ModelTheory.QuantifierElimination
public import Mathlib.ModelTheory.Types
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Finite.Lattice

/-!
# Types in finite relational languages with quantifier elimination

Let `T` be a theory with quantifier elimination in a finite relational language.

* `FirstOrder.Language.atomicType`: the atomic type of a family of elements, that is, the equations
  and the relations between its members.
* `FirstOrder.Language.Theory.HasQuantifierElimination.sameType_of_atomicType_eq`: in models of `T`
  the atomic type of a family determines its type.
* `FirstOrder.Language.Theory.HasQuantifierElimination.finite_completeType`: there are only finitely
  many complete types of `k`-tuples.
* `FirstOrder.Language.IsIndiscernibleSeq.atomicType_eq`: the atomic type of an indiscernible
  sequence is determined by the atomic type of its first `K` terms, if no relation symbol has more
  than `K` places.
* `FirstOrder.Language.Theory.HasQuantifierElimination.finite_indiscernibleTypes`: so there are only
  finitely many types of indiscernible sequences of tuples of a given finite length. This is Lemma
  6.6 of J. Baldwin, J. Freitag and S. Mutchnik, *Simple homogeneous structures and indiscernible
  sequence invariants*, arXiv:2405.08211.
-/

@[expose] public section

universe u v w w' w₁ w₂ u₁ u₂

open Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {α : Type u₁} {γ : Type u₂} {M : Type w₁} {N : Type w₂}
  [L.Structure M] [L.Structure N]

variable (L) in
/-- The **atomic type** of a family `x` of elements: the equations `x i = x j` and the relations
`R (x (f 0), …, x (f (n - 1)))` that are true. -/
def atomicType (x : α → M) :
    (α → α → Prop) × ((R : Σ n, L.Relations n) → (Fin R.1 → α) → Prop) :=
  (fun i j => x i = x j, fun R f => Structure.RelMap R.2 (x ∘ f))

/-- In a relational language every term is a variable. -/
theorem Term.exists_eq_var [L.IsRelational] (t : L.Term (α ⊕ Fin 0)) :
    ∃ i : α, t = Term.var (Sum.inl i) := by
  cases t with
  | var i =>
    rcases i with i | i
    · exact ⟨i, rfl⟩
    · exact i.elim0
  | func f _ => exact isEmptyElim f

/-- In a relational language the atomic type of a family determines which quantifier-free formulas
it satisfies. -/
theorem BoundedFormula.IsQF.realize_iff_of_atomicType_eq [L.IsRelational] {φ : L.Formula α}
    (hφ : φ.IsQF) {x : α → M} {y : α → N} (h : L.atomicType x = L.atomicType y) :
    φ.Realize x ↔ φ.Realize y := by
  have h₁ (i j : α) : x i = x j ↔ y i = y j := iff_of_eq (congrFun₂ (congrArg Prod.fst h) i j)
  have h₂ {n : ℕ} (R : L.Relations n) (f : Fin n → α) :
      Structure.RelMap R (x ∘ f) ↔ Structure.RelMap R (y ∘ f) :=
    iff_of_eq (congrFun₂ (congrArg Prod.snd h) ⟨n, R⟩ f)
  induction hφ with
  | falsum => exact Iff.rfl
  | of_isAtomic hφ =>
    cases hφ with
    | equal t₁ t₂ =>
      obtain ⟨i, rfl⟩ := t₁.exists_eq_var
      obtain ⟨j, rfl⟩ := t₂.exists_eq_var
      exact h₁ i j
    | rel R ts =>
      choose f hf using fun i => (ts i).exists_eq_var
      obtain rfl : ts = fun i => Term.var (Sum.inl (f i)) := funext hf
      exact h₂ R f
  | imp _ _ ih₁ ih₂ => exact imp_congr ih₁ ih₂

/-- Families with the same type have the same atomic type. -/
theorem SameType.atomicType_eq {x : α → M} {y : α → N} (h : L.SameType x y) :
    L.atomicType x = L.atomicType y := by
  refine Prod.ext (funext₂ fun i j => propext h.eq_iff) (funext₂ fun R f => propext ?_)
  have := h (R.2.formula fun i => Term.var (f i))
  rwa [Formula.realize_rel, Formula.realize_rel] at this

/-- If every formula in the variables `x₀, …, xₙ₋₁`, for every number `n`, is equivalent modulo `T`
to a formula without quantifiers, then `T` has quantifier elimination. -/
theorem Theory.hasQuantifierElimination_of_forall_fin {T : L.Theory}
    (h : ∀ (n : ℕ) (φ : L.Formula (Fin n)), ∃ ψ : L.Formula (Fin n), ψ.IsQF ∧ φ ⇔[T] ψ) :
    HasQuantifierElimination.{w} T := by
  refine (hasQuantifierElimination_iff_finite_isQFEquivalent T).2 fun {β} _ φ => ?_
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin β
  exact (isQFEquivalent_relabel_equiv_iff e).1 ((isQFEquivalent_iff T _).2 (h k (φ.relabel e)))

/-- Two families in models of `T` have the same complete type if and only if they satisfy the same
formulas. -/
theorem Theory.typeOf_eq_typeOf_iff_sameType {T : L.Theory} [Nonempty M] [Nonempty N] [M ⊨ T]
    [N ⊨ T] {x : α → M} {y : α → N} : T.typeOf x = T.typeOf y ↔ L.SameType x y := by
  refine ⟨fun h φ => ?_, fun h => SetLike.ext fun φ => ?_⟩
  · rw [← CompleteType.formula_mem_typeOf (T := T), h, CompleteType.formula_mem_typeOf]
  · rw [CompleteType.mem_typeOf, CompleteType.mem_typeOf]
    exact h _

namespace Theory.HasQuantifierElimination

variable {T : L.Theory}

/-- Let `T` be a theory with quantifier elimination in a relational language. In models of `T` the
atomic type of a family determines its type. -/
theorem sameType_of_atomicType_eq [L.IsRelational] (hT : HasQuantifierElimination.{w} T)
    [Nonempty M] [Nonempty N] [M ⊨ T] [N ⊨ T] {x : α → M} {y : α → N}
    (h : L.atomicType x = L.atomicType y) : L.SameType x y := by
  intro φ
  obtain ⟨ψ, hψ, hφψ⟩ :=
    ((hasQuantifierElimination_iff_universe.1 hT).isQFEquivalent φ).exists_representative
  exact hφψ.realize_iff.trans ((hψ.realize_iff_of_atomicType_eq h).trans hφψ.realize_iff.symm)

/-- A theory with quantifier elimination in a finite relational language has only finitely many
complete types of `k`-tuples. -/
theorem finite_completeType [L.IsRelational] [Finite (Σ n, L.Relations n)]
    (hT : HasQuantifierElimination.{w} T) [Finite α] : Finite (T.CompleteType α) := by
  choose M x hx using fun p : T.CompleteType α => exists_modelType_is_realized_in T p
  refine Finite.of_injective (fun p => L.atomicType (x p)) fun p q hpq => ?_
  rw [← hx p, ← hx q]
  exact typeOf_eq_typeOf_iff_sameType.2 (hT.sameType_of_atomicType_eq hpq)

end Theory.HasQuantifierElimination

/-! ### Indiscernible sequences -/

/-- Let `a₀, a₁, …` be an indiscernible sequence of tuples, and let `n ≤ K`. Any `n` entries of
these tuples have the same type as some `n` entries of the first `K` tuples. The choice of these
entries does not depend on the sequence. -/
theorem exists_forall_sameType {n K : ℕ} (hn : n ≤ K) (f : Fin n → ℕ × γ) :
    ∃ g : Fin n → Fin K × γ, ∀ {M : Type w} [L.Structure M] {a : ℕ → γ → M},
      L.IsIndiscernibleSeq ∅ a →
        L.SameType (fun i => a (f i).1 (f i).2) fun i => a (g i).1 (g i).2 := by
  classical
  let s : Finset ℕ := Finset.univ.image fun i => (f i).1
  have hs : s.card ≤ K := Finset.card_image_le.trans (by simpa using hn)
  have h (i : Fin n) : ∃ j, s.orderEmbOfFin rfl j = (f i).1 := by
    have : (f i).1 ∈ Set.range (s.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    exact this
  choose j hj using h
  refine ⟨fun i => (Fin.castLE hs (j i), (f i).2), fun {M} _ a ha => ?_⟩
  have h₁ := (isIndiscernibleSeq_empty_iff.1 ha _ (s.orderEmbOfFin rfl) (fun i => (i : ℕ))
    (s.orderEmbOfFin rfl).strictMono Fin.val_strictMono).comp fun i : Fin n => (j i, (f i).2)
  simpa only [Function.comp_def, hj, Fin.val_castLE] using h₁

/-- Suppose that no relation symbol has more than `K` places, where `2 ≤ K`. Then the atomic type of
an indiscernible sequence is determined by the atomic type of its first `K` terms. -/
theorem IsIndiscernibleSeq.atomicType_eq {M N : Type w} [L.Structure M] [L.Structure N] {K : ℕ}
    (hK : 2 ≤ K) (hL : ∀ R : Σ n, L.Relations n, R.1 ≤ K) {a : ℕ → γ → M} {b : ℕ → γ → N}
    (ha : L.IsIndiscernibleSeq ∅ a) (hb : L.IsIndiscernibleSeq ∅ b)
    (h : (L.atomicType fun p : Fin K × γ => a p.1 p.2) = L.atomicType fun p => b p.1 p.2) :
    (L.atomicType fun p : ℕ × γ => a p.1 p.2) = L.atomicType fun p => b p.1 p.2 := by
  refine Prod.ext (funext₂ fun p q => ?_) (funext₂ fun R f => ?_)
  · obtain ⟨g, hg⟩ := exists_forall_sameType.{u, v, w} (L := L) hK ![p, q]
    exact (propext ((hg ha).eq_iff (i := 0) (j := 1))).trans
      ((congrFun₂ (congrArg Prod.fst h) (g 0) (g 1)).trans
        (propext ((hg hb).eq_iff (i := 0) (j := 1))).symm)
  · obtain ⟨g, hg⟩ := exists_forall_sameType.{u, v, w} (L := L) (hL R) f
    exact (congrFun₂ (congrArg Prod.snd (hg ha).atomicType_eq) R id).trans
      ((congrFun₂ (congrArg Prod.snd h) R g).trans
        (congrFun₂ (congrArg Prod.snd (hg hb).atomicType_eq) R id).symm)

/-- The types of all indiscernible sequences of tuples `γ → M` in the model `M` of `T`. -/
def Theory.indiscernibleTypes (T : L.Theory) (γ : Type u₂) (M : Type w) [L.Structure M] [Nonempty M]
    [M ⊨ T] : Set (T.CompleteType (ℕ × γ)) :=
  {p | ∃ a : ℕ → γ → M, L.IsIndiscernibleSeq ∅ a ∧ T.typeOf (fun x : ℕ × γ => a x.1 x.2) = p}

/-- **Finitely many types of indiscernible sequences.** Let `T` be a theory with quantifier
elimination in a finite relational language, and let `γ` be finite. Then the indiscernible sequences
of tuples `γ → M` in a model `M` of `T` have only finitely many types. -/
theorem Theory.HasQuantifierElimination.finite_indiscernibleTypes [L.IsRelational]
    [Finite (Σ n, L.Relations n)] {T : L.Theory} (hT : HasQuantifierElimination.{w'} T)
    (γ : Type u₂) [Finite γ] (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T] :
    (T.indiscernibleTypes γ M).Finite := by
  obtain ⟨K, hK⟩ := Set.Finite.bddAbove (Set.finite_range (Sigma.fst : (Σ n, L.Relations n) → ℕ))
  choose a ha hap using fun p : T.indiscernibleTypes γ M => p.2
  refine Finite.of_injective
    (fun p => L.atomicType fun x : Fin (max 2 K) × γ => a p x.1 x.2) fun p q hpq => ?_
  rw [Subtype.ext_iff, ← hap p, ← hap q, typeOf_eq_typeOf_iff_sameType]
  exact hT.sameType_of_atomicType_eq ((ha p).atomicType_eq (le_max_left _ _)
    (fun R => (hK (Set.mem_range_self R)).trans (le_max_right _ _)) (ha q) hpq)

end FirstOrder.Language
