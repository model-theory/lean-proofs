module

public import Formalized.Common.NSOP1.Basic
public import Formalized.P0086.Tame.ResidueSort
import Formalized.Common.Monster.Size
import Formalized.P0086.General.Rows
import Formalized.P0086.General.SaturatedEmbedding

/-!
# P0086: elementary subfields

Let `(U, W)` be a valued field. A subfield `A₁` of `U` is *elementary* if formulas have the same
meaning in `A₁` and in `U` (`P0086.Tame.IsElementarySubfield`). The set of the elements of an
elementary substructure is an elementary subfield (`P0086.Tame.exists_subfield_eq_of_isModelSet`).
Elementary subfields of tame fields are tame. The residue fields of elementarily equivalent
valued fields are elementarily equivalent (`P0086.Tame.elementarilyEquivalent_residueField`).
-/

@[expose] public section

open Cardinal FirstOrder FirstOrder.Language IsLocalRing TauCeti ValuationSubring

universe w

namespace P0086.Tame

variable {U : Type w} [Field U] {W : ValuationSubring U}

/-- The subfield `A₁` of the valued field `(U, W)` is **elementary**: formulas have the same meaning
in `A₁` and in `U`. -/
def IsElementarySubfield (W : ValuationSubring U) (A₁ : Subfield U) : Prop :=
  ∀ (n : ℕ) (φ : valLang.Formula (Fin n)) (x : Fin n → A₁),
    (W.comap A₁.subtype).Realize φ x ↔ W.Realize φ (A₁.subtype ∘ x)

/-- **Elementary substructures of valued fields are subfields.** -/
theorem exists_subfield_eq_of_isModelSet {S : Set U}
    (hS : letI := W.valStructure; IsModelSet valLang S) :
    ∃ A₁ : Subfield U, (A₁ : Set U) = S ∧ IsElementarySubfield W A₁ := by
  let := W.valStructure
  let := Ring.compatibleRingOfRing U
  have hS' := hS
  obtain ⟨S, rfl⟩ := hS.exists_eq
  -- the set is closed under the operations of the ring
  have hfun {n : ℕ} (f : Language.ring.Functions n) (x : Fin n → U) (hx : ∀ j, x j ∈ S) :
      Structure.funMap f x ∈ S := by
    have h1 := S.toSubstructure.fun_mem (Sum.inl f : valLang.Functions n) x hx
    rwa [valStructure_funMap] at h1
  have hinv (x : U) (hx : x ∈ S) : x⁻¹ ∈ S := by
    rcases eq_or_ne x 0 with rfl | hx0
    · rwa [inv_zero]
    obtain ⟨φ, hφ⟩ := exists_realize_iff_valuation_eq W
      (MvPolynomial.X (Sum.inl ()) * MvPolynomial.X (Sum.inr ()) - 1 :
        MvPolynomial (Unit ⊕ Unit) ℤ) 0
    have hφ' (y z : Unit → U) : φ.Realize (Sum.elim y z) ↔ y () * z () = 1 := by
      refine (hφ _).trans ?_
      rw [map_sub, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, map_one, map_zero, map_zero,
        W.valuation.zero_iff, sub_eq_zero]
      rfl
    obtain ⟨y, hy, hy1⟩ := hS'.exists_realize φ (b := fun _ => x) (fun _ => hx)
      (a := fun _ => x⁻¹) ((hφ' _ _).2 (inv_mul_cancel₀ hx0))
    rw [← eq_inv_of_mul_eq_one_left ((hφ' _ _).1 hy1)]
    exact hy ()
  let A₁ : Subfield U :=
    { carrier := S
      zero_mem' := by simpa using hfun Ring.zeroFunc ![] fun j => j.elim0
      one_mem' := by simpa using hfun Ring.oneFunc ![] fun j => j.elim0
      add_mem' := fun {x y} hx hy => by
        simpa using hfun Ring.addFunc ![x, y] fun j => by fin_cases j; exacts [hx, hy]
      mul_mem' := fun {x y} hx hy => by
        simpa using hfun Ring.mulFunc ![x, y] fun j => by fin_cases j; exacts [hx, hy]
      neg_mem' := fun {x} hx => by
        simpa using hfun Ring.negFunc ![x] fun j => by fin_cases j; exact hx
      inv_mem' := hinv }
  refine ⟨A₁, rfl, fun n φ x => ?_⟩
  let := (W.comap A₁.subtype).valStructure
  refine ((W.comapEmbedding A₁.subtype).isElementary_of_exists (fun n φ x a h => ?_) φ x).symm
  -- the test of Tarski and Vaught
  let g : Empty ⊕ Fin (n + 1) → Unit ⊕ Fin n := Sum.elim Empty.elim
    (Fin.lastCases (Sum.inl ()) Sum.inr)
  have hg (y : Unit → U) (z : Fin n → U) : (φ.toFormula.relabel g).Realize (Sum.elim y z) ↔
      φ.Realize default (Fin.snoc z (y ()) : Fin (n + 1) → U) := by
    rw [Formula.realize_relabel, BoundedFormula.realize_toFormula]
    refine iff_of_eq (congrArg₂ (fun v w => BoundedFormula.Realize φ v w)
      (funext fun e => e.elim) (funext fun j => ?_))
    refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [g]
  obtain ⟨y, hy, hy1⟩ := hS'.exists_realize (φ.toFormula.relabel g)
    (b := (W.comapEmbedding A₁.subtype) ∘ x) (fun j => (x j).2) (a := fun _ => a) ((hg _ _).2 h)
  exact ⟨⟨y (), hy ()⟩, (hg _ _).1 hy1⟩

/-- Small sets in saturated valued fields lie in small elementary subfields. -/
theorem exists_isElementarySubfield {κ : Cardinal.{w}}
    (hU : letI := W.valStructure; valLang.IsSaturated κ U) (hκ : ℵ₀ < κ) {S : Set U}
    (hS : #S < κ) : ∃ A₁ : Subfield U, S ⊆ A₁ ∧ #A₁ < κ ∧ IsElementarySubfield W A₁ := by
  let := W.valStructure
  obtain ⟨N, hSN, hN⟩ := hU.exists_elementarySubstructure hκ
    ((lift_le_aleph0.2 card_valLang_le).trans_lt (aleph0_lt_lift.2 hκ)) hS
  obtain ⟨A₁, h1, h2⟩ := exists_subfield_eq_of_isModelSet (W := W) (S := N) ⟨N, rfl⟩
  refine ⟨A₁, h1 ▸ hSN, ?_, h2⟩
  have h3 : #(A₁ : Set U) = #(N : Set U) := by rw [h1]
  exact h3.trans_lt hN

namespace IsElementarySubfield

variable {A₁ : Subfield U} (hA : IsElementarySubfield W A₁)

include hA

/-- Formulas in any family of variables have the same meaning in an elementary subfield. -/
theorem realize_iff {α : Type*} (φ : valLang.Formula α) (x : α → A₁) :
    (W.comap A₁.subtype).Realize φ x ↔ W.Realize φ (A₁.subtype ∘ x) := by
  let := W.valStructure
  let := (W.comap A₁.subtype).valStructure
  let f : A₁ ↪ₑ[valLang] U := ⟨A₁.subtype, fun {n} φ x => (hA n φ x).symm⟩
  exact (f.map_formula φ x).symm

theorem elementarilyEquivalent : @ElementarilyEquivalent valLang A₁ U
    (W.comap A₁.subtype).valStructure W.valStructure := by
  let := W.valStructure
  let := (W.comap A₁.subtype).valStructure
  let f : A₁ ↪ₑ[valLang] U := ⟨A₁.subtype, fun {n} φ x => (hA n φ x).symm⟩
  exact f.elementarilyEquivalent

/-- Elementary subfields of tame fields are tame. -/
theorem isTame (hW : W.IsTame) : (W.comap A₁.subtype).IsTame :=
  hW.of_elementarilyEquivalent (@ElementarilyEquivalent.symm valLang A₁ U
    (W.comap A₁.subtype).valStructure W.valStructure hA.elementarilyEquivalent)

/-- The values of an elementary subfield are closed under division. -/
theorem exists_valuation_eq (y : U) (n : ℕ) (c : A₁) (hn : n ≠ 0)
    (hy : W.valuation (y ^ n) = W.valuation (c : U)) :
    ∃ c' : A₁, W.valuation y = W.valuation (c' : U) := by
  let := W.valStructure
  let := (W.comap A₁.subtype).valStructure
  obtain ⟨φ, hφ⟩ := exists_realize_iff_valuation_eq W
    (MvPolynomial.X (Sum.inr ()) ^ n) (MvPolynomial.X (Sum.inl ()) : MvPolynomial (Unit ⊕ Unit) ℤ)
  have hφ' (c z : Unit → U) : φ.Realize (Sum.elim c z) ↔
      W.valuation (z () ^ n) = W.valuation (c ()) := by
    refine (hφ _).trans ?_
    rw [map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    rfl
  -- a root of the value of `c` in `A₁`
  have h1 : W.Realize (φ.iExs Unit) (A₁.subtype ∘ fun _ => c) :=
    Formula.realize_iExs.2 ⟨fun _ => y, (hφ' _ _).2 hy⟩
  obtain ⟨z, hz⟩ := Formula.realize_iExs.1 ((hA.realize_iff (φ.iExs Unit) fun _ => c).2 h1)
  have h2 := (hA.realize_iff φ (Sum.elim (fun _ => c) z)).1 hz
  rw [Sum.comp_elim] at h2
  have h3 := (hφ' _ _).1 h2
  refine ⟨z (), (pow_left_inj₀ zero_le zero_le hn).1 ?_⟩
  rw [← map_pow, ← map_pow, hy]
  exact h3.symm

end IsElementarySubfield

/-- The residue fields of elementarily equivalent valued fields are elementarily equivalent. -/
theorem elementarilyEquivalent_residueField {K : Type w} [Field K] {V : ValuationSubring K}
    (h : @ElementarilyEquivalent valLang K U V.valStructure W.valStructure) :
    letI := Ring.compatibleRingOfRing (ResidueField V)
    letI := Ring.compatibleRingOfRing (ResidueField W)
    Language.ring.ElementarilyEquivalent (ResidueField V) (ResidueField W) := by
  let := Ring.compatibleRingOfRing (ResidueField V)
  let := Ring.compatibleRingOfRing (ResidueField W)
  let := V.valStructure
  let := W.valStructure
  refine elementarilyEquivalent_iff.2 fun σ => ?_
  obtain ⟨χ, hχ⟩ := exists_realize_iff_of_forall_mem.{w} (α := Empty) σ
  have h1 := hχ K V default fun a => a.elim
  have h2 := hχ U W default fun a => a.elim
  have h3 : V.Realize χ default ↔ W.Realize χ default := h.realize_sentence χ
  rw [Subsingleton.elim (fun a => residueOr V ((default : Empty → K) a)) default] at h1
  rw [Subsingleton.elim (fun a => residueOr W ((default : Empty → U) a)) default] at h2
  rw [Sentence.Realize, Sentence.Realize]
  convert h1.symm.trans (h3.trans h2)

end P0086.Tame
