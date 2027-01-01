module

public import Formalized.P0027.Calculus
public import Formalized.P0027.Defs
public import Mathlib.ModelTheory.Encoding
import PaperLib.ModelTheory.Arithmetic.GodelCoding

/-!
# P0027: arithmetically closed families and definability

An arithmetically closed family is defined with formulas: it contains every set that is definable in
the standard model from finitely many of its members. In the proof of Shelah's theorem we use the
four closure properties of `P0027.PrimrecClosed` instead. This file shows that this is the same.

* `P0027.arithClosed_iff_primrecClosed`: a family `S` is arithmetically closed if and only if it
  contains the primitive recursive sets and is closed under complements, under intersections of two
  sets, and under the operations `A ↦ {n | V n v for some v ∈ A}` for primitive recursive relations
  `V`.
* `P0027.arithClosed_arithClosure`, `P0027.subset_arithClosure` and
  `P0027.ArithClosed.arithClosure_subset`: the arithmetic closure of a family `C` is the smallest
  arithmetically closed family that contains `C`.
* `P0027.countable_arithClosure`: the arithmetic closure of a countable family is countable.

The proof has two parts. A family with the four closure properties contains every definable set, by
induction on formulas (`P0027.in_formula`). Conversely, the family of all sets that are definable
from members of `C` has the four closure properties, because the graph of every primitive recursive
function is definable in the standard model. This is a well-known theorem of Gödel, which we take
from PaperLib.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set Encodable

namespace P0027

/-! ### Definable sets belong to the family -/

section

variable {C S : Set (Set ℕ)}

/-- The values of the terms are primitive recursive functions of the variables. -/
theorem primrec_realize_term {n : ℕ}
    (t : ((Lₐ.sum (setLang C))[[(univ : Set ℕ)]]).Term (Fin 1 ⊕ Fin n)) :
    Primrec fun p : (Fin 1 → ℕ) × (Fin n → ℕ) => t.realize (Sum.elim p.1 p.2) := by
  induction t with
  | var i =>
    rcases i with i | i
    · exact Primrec.fin_app.comp Primrec.fst (Primrec.const i)
    · exact Primrec.fin_app.comp Primrec.snd (Primrec.const i)
  | @func l f ts ih =>
    rcases f with ((f | f) | f) | c
    · cases f with
      | zero => exact (Primrec.const 0).of_eq fun p => rfl
      | one => exact (Primrec.const 1).of_eq fun p => rfl
      | add => exact (Primrec.nat_add.comp (ih 0) (ih 1)).of_eq fun p => rfl
      | mul => exact (Primrec.nat_mul.comp (ih 0) (ih 1)).of_eq fun p => rfl
    · exact f.elim
    · exact f.elim
    · cases l with
      | zero => exact (Primrec.const (c.1 : ℕ)).of_eq fun p => rfl
      | succ l => exact c.elim

theorem primrec_snoc {n : ℕ} : Primrec fun q : ((Fin 1 → ℕ) × (Fin n → ℕ)) × ℕ =>
    (Fin.snoc (α := fun _ => ℕ) q.1.2 q.2 : Fin (n + 1) → ℕ) := by
  refine Primrec.fin_curry.2 (Primrec₂.swap (Primrec.fin_curry₁.2 fun i => ?_))
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact Primrec.snd.of_eq fun q => by simp
  · exact (Primrec.fin_app.comp (Primrec.snd.comp Primrec.fst) (Primrec.const j)).of_eq
      fun q => by simp

variable [PrimrecClosed S]

/-- Let `S` be a family with the four closure properties, and let `C ⊆ S`. Then every relation that
is definable in the standard model from members of `C` belongs to `S`. The proof is by induction on
the formula. -/
theorem in_formula (hC : C ⊆ S) {n : ℕ}
    (φ : ((Lₐ.sum (setLang C))[[(univ : Set ℕ)]]).BoundedFormula (Fin 1) n) :
    In S fun p : (Fin 1 → ℕ) × (Fin n → ℕ) => φ.Realize p.1 p.2 := by
  induction φ with
  | @falsum n =>
    have h : In S fun _ : (Fin 1 → ℕ) × (Fin n → ℕ) => (0 : ℕ) = 0 :=
      In.prim (Primrec.eq.comp (Primrec.const 0) (Primrec.const 0))
    exact h.not.congr fun p => by simp [BoundedFormula.Realize]
  | equal t₁ t₂ =>
    exact In.prim (Primrec.eq.comp (primrec_realize_term t₁) (primrec_realize_term t₂))
  | @rel n l R ts =>
    rcases R with ((R | R) | R) | R
    · exact R.elim
    · cases R
      exact (In.prim (Primrec.nat_le.comp (primrec_realize_term (ts 0))
        (primrec_realize_term (ts 1)))).congr fun p => Iff.rfl
    · obtain ⟨A, rfl⟩ := R
      exact (In.comp (in_mem.2 (hC A.2)) (primrec_realize_term (ts 0))).congr fun p => Iff.rfl
    · exact R.elim
  | imp f₁ f₂ h₁ h₂ => exact In.imp h₁ h₂
  | @all n f ih =>
    exact In.all (P := fun (p : (Fin 1 → ℕ) × (Fin n → ℕ)) (x : ℕ) =>
        f.Realize p.1 (Fin.snoc p.2 x))
      (In.comp ih (f := fun q : ((Fin 1 → ℕ) × (Fin n → ℕ)) × ℕ =>
          (q.1.1, Fin.snoc q.1.2 q.2))
        ((Primrec.fst.comp Primrec.fst).pair primrec_snoc))

/-- A family with the four closure properties that contains `C` also contains the arithmetic closure
of `C`. -/
theorem PrimrecClosed.arithClosure_subset (hC : C ⊆ S) : arithClosure C ⊆ S := by
  rintro B ⟨φ, hφ⟩
  have h1 : Primrec fun n : ℕ =>
      ((fun _ => n : Fin 1 → ℕ), (fun i => i.elim0 : Fin 0 → ℕ)) :=
    (Primrec.fin_curry.2 (Primrec₂.swap (Primrec.fin_curry₁.2 fun _ => Primrec.id))).pair
      (Primrec.const _)
  refine in_mem.1 ((In.comp (in_formula hC φ) h1).congr fun n => ?_)
  have h2 : ((fun _ => n : Fin 1 → ℕ) ∈ {x : Fin 1 → ℕ | x 0 ∈ B}) ↔ φ.Realize fun _ => n := by
    rw [hφ]; exact Iff.rfl
  refine h2.trans (Iff.of_eq ?_)
  exact congrArg (BoundedFormula.Realize φ (fun _ => n)) (Subsingleton.elim _ _)

end

/-! ### The closure properties of the definable sets -/

/-- The graph of a primitive recursive function is definable in the standard model. -/
theorem definable_graph {f : ℕ → ℕ} (hf : Primrec f) :
    (∅ : Set ℕ).Definable Lₐ {x : Fin 2 → ℕ | f (x 0) = x 1} := by
  obtain ⟨φ, -, hφ⟩ := FirstOrder.Arithmetic.exists_isOrderSigma1_graph_of_primrec hf
  refine empty_definable_iff.2 ⟨φ.toFormula.relabel (Sum.elim Empty.elim id), ?_⟩
  ext x
  rw [mem_ofPred_eq, mem_ofPred_eq, Formula.realize_relabel, BoundedFormula.realize_toFormula,
    ← hφ]
  refine Iff.of_eq (congrArg₂ _ (Subsingleton.elim _ _) (funext fun i => ?_))
  fin_cases i <;> rfl

variable {C : Set (Set ℕ)}

theorem definable_graph_comp (C : Set (Set ℕ)) {f : ℕ → ℕ} (hf : Primrec f) {α : Type}
    (i j : α) : (univ : Set ℕ).Definable (Lₐ.sum (setLang C)) {x : α → ℕ | f (x i) = x j} :=
  (((definable_graph hf).mono (empty_subset _)).map_expansion LHom.sumInl).preimage_comp ![i, j]

/-- The arithmetic closure of a family is closed under the operations `A ↦ {n | ∃ v ∈ A, V n v}` for
primitive recursive relations `V`. -/
theorem image_mem_arithClosure {V : ℕ → ℕ → Prop} (hV : PrimrecRel V) {A : Set ℕ}
    (hA : A ∈ arithClosure C) : {n | ∃ v ∈ A, V n v} ∈ arithClosure C := by
  classical
  let f : ℕ → ℕ := fun w => if V w.unpair.1 w.unpair.2 then 1 else 0
  have hf : Primrec f := Primrec.ite (hV.comp (Primrec.fst.comp Primrec.unpair)
    (Primrec.snd.comp Primrec.unpair)) (Primrec.const 1) (Primrec.const 0)
  -- the variables are `n`, the code `w` of the pair `(n, v)`, the number `v`, and `1`
  have h1 := definable_graph_comp C (Primrec.fst.comp Primrec.unpair)
    (.inr 0 : Fin 1 ⊕ Fin 3) (.inl 0)
  have h2 := definable_graph_comp C (Primrec.snd.comp Primrec.unpair)
    (.inr 0 : Fin 1 ⊕ Fin 3) (.inr 1)
  have h3 := definable_graph_comp C hf (.inr 0 : Fin 1 ⊕ Fin 3) (.inr 2)
  have h4 := definable_graph_comp C (Primrec.const 1) (.inr 0 : Fin 1 ⊕ Fin 3) (.inr 2)
  have h5 : (univ : Set ℕ).Definable (Lₐ.sum (setLang C))
      {x : Fin 1 ⊕ Fin 3 → ℕ | x (.inr 1) ∈ A} :=
    Definable.preimage_comp (fun _ : Fin 1 => (Sum.inr 1 : Fin 1 ⊕ Fin 3)) hA
  refine (congrArg ((univ : Set ℕ).Definable (Lₐ.sum (setLang C))) (Set.ext fun x => ?_)).mp
    ((h1.inter h2).inter ((h3.inter h4).inter h5)).exists_of_finite
  constructor
  · rintro ⟨u, ⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩
    simp only [mem_ofPred_eq, Sum.elim_inr, Sum.elim_inl] at h1 h2 h3 h4 h5
    refine ⟨u 1, h5, ?_⟩
    by_contra h
    rw [← h1, ← h2] at h
    simp only [f, h, ite_false] at h3
    omega
  · rintro ⟨v, hv, hVv⟩
    refine ⟨![Nat.pair (x 0) v, v, 1], ?_⟩
    simp [f, hv, hVv]

/-- The arithmetic closure of a family has the four closure properties. -/
instance (C : Set (Set ℕ)) : PrimrecClosed (arithClosure C) where
  prim := fun A hA => by
    have h : (univ : Set ℕ) ∈ arithClosure C := by simp [arithClosure, Definable₁]
    refine (congrArg (· ∈ arithClosure C) (Set.ext fun n => ?_)).mp
      (image_mem_arithClosure (V := fun n _ => n ∈ A) (hA.comp Primrec.fst) h)
    exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨0, mem_univ _, h⟩⟩
  compl := fun _ hA => Definable.compl hA
  inter := fun _ hA _ hB => Definable.inter hA hB
  image := fun _ hV _ hA => image_mem_arithClosure hV hA

/-! ### The result -/

/-- Every member of `C` belongs to the arithmetic closure of `C`. -/
theorem subset_arithClosure (C : Set (Set ℕ)) : C ⊆ arithClosure C := by
  intro A hA
  let r : (setLang C).Relations 1 := ⟨⟨A, hA⟩, rfl⟩
  have h : (∅ : Set ℕ).Definable (setLang C) {x : Fin 1 → ℕ | x 0 ∈ A} :=
    empty_definable_iff.2 ⟨r.formula₁ (Term.var 0), Set.ext fun x =>
      (Formula.realize_rel₁ (R := r) (t := Term.var 0) (v := x)).symm⟩
  exact (h.mono (empty_subset _)).map_expansion LHom.sumInr

/-- **The two descriptions of arithmetically closed families.** A family `S` of sets of natural
numbers is arithmetically closed if and only if it contains the primitive recursive sets and is
closed under complements, under intersections of two sets, and under the operations
`A ↦ {n | ∃ v ∈ A, V n v}` for primitive recursive relations `V`. -/
theorem arithClosed_iff_primrecClosed {S : Set (Set ℕ)} : ArithClosed S ↔ PrimrecClosed S := by
  refine ⟨fun h => ?_, fun h => PrimrecClosed.arithClosure_subset subset_rfl⟩
  have : arithClosure S = S := Subset.antisymm h (subset_arithClosure S)
  exact this ▸ (inferInstance : PrimrecClosed (arithClosure S))

theorem ArithClosed.primrecClosed {S : Set (Set ℕ)} (hS : ArithClosed S) : PrimrecClosed S :=
  arithClosed_iff_primrecClosed.1 hS

theorem PrimrecClosed.arithClosed {S : Set (Set ℕ)} (hS : PrimrecClosed S) : ArithClosed S :=
  arithClosed_iff_primrecClosed.2 hS

/-- The arithmetic closure of a family is arithmetically closed. -/
theorem arithClosed_arithClosure (C : Set (Set ℕ)) : ArithClosed (arithClosure C) :=
  PrimrecClosed.arithClosed inferInstance

/-- The arithmetic closure of `C` is contained in every arithmetically closed family that contains
`C`. -/
theorem ArithClosed.arithClosure_subset {S : Set (Set ℕ)} (hS : ArithClosed S) (h : C ⊆ S) :
    arithClosure C ⊆ S :=
  have := hS.primrecClosed
  PrimrecClosed.arithClosure_subset h

/-- The arithmetic closure of a countable family is countable, because there are only countably many
formulas. -/
theorem countable_arithClosure (hC : C.Countable) : (arithClosure C).Countable := by
  have := hC.to_subtype
  have h1 : Countable (setLang C).Symbols := by
    refine Function.Injective.countable (β := C)
      (f := fun s => match s with | .inl ⟨_, f⟩ => f.elim | .inr ⟨_, r⟩ => r.1) ?_
    rintro (⟨_, f⟩ | ⟨n, r, rfl⟩) (⟨_, f'⟩ | ⟨n', r', rfl⟩) h
    · exact f.elim
    · exact f.elim
    · exact f'.elim
    · simp only at h
      rw [h]
  have h2 : Countable (Lₐ.sum (setLang C)).Symbols := by
    rw [← Cardinal.mk_le_aleph0_iff] at h1 ⊢
    change (Lₐ.sum (setLang C)).card ≤ Cardinal.aleph0
    rw [card_sum, Cardinal.add_le_aleph0, Cardinal.lift_le_aleph0, Cardinal.lift_le_aleph0]
    exact ⟨by rw [card_arithmetic]; exact Cardinal.ofNat_le_aleph0, h1⟩
  refine (countable_range fun φ : ((Lₐ.sum (setLang C))[[(univ : Set ℕ)]]).Formula (Fin 1) =>
    {n : ℕ | φ.Realize fun _ => n}).mono ?_
  rintro B ⟨φ, hφ⟩
  refine ⟨φ, Set.ext fun n => ?_⟩
  exact (Set.ext_iff.1 hφ fun _ => n).symm

end P0027
