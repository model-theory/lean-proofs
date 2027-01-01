module

public import Formalized.P0036.DualNumber
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Formalized.Common.RingHomTerm
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.CharP.MixedCharZero
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.FieldTheory.Perfect
import Mathlib.ModelTheory.Algebra.Field.IsAlgClosed
import Mathlib.RingTheory.Smooth.Field

/-!
# The models of the theory of the ring of dual numbers

Let `T` be the theory of the ring `ℂ[ε]` of dual numbers over the complex numbers. We show that
every model of `T` is isomorphic to a ring `K[ε]`, where `K` is an algebraically closed field of
characteristic zero (`P0036.exists_equiv_dualNumber`).

Let `M` be a model. The elements with square zero form an ideal, and the residue field `K` is the
quotient. A sentence `φ` is true in `K` if and only if the sentence is true in `M` that is obtained
from `φ` by replacing each equation `s = t` by `(s - t)² = 0` (`P0036.modSquareZero`). The same
holds for `ℂ` and `ℂ[ε]`. So `K` and `ℂ` satisfy the same sentences, and therefore `K` is
algebraically closed of characteristic zero. A field of characteristic zero is formally smooth over
the rational numbers. So the homomorphism `M → K` has a section `s`, which is a homomorphism. Let
`e` be a generator of the ideal. Then `x + yε ↦ s(x) + s(y) e` is an isomorphism from `K[ε]` to
`M`.
-/

@[expose] public section

universe w

open FirstOrder FirstOrder.Language FirstOrder.Ring TrivSqZeroExt

namespace P0036

/-! ### The ring-theoretic part -/

/-- Let `F` be a field of characteristic zero and let `π : M → F` be a surjective homomorphism of
commutative rings. Suppose that the kernel consists of the elements with square zero, that the
product of two such elements is zero, that they are the multiples of one element `e ≠ 0`, and that
all other elements of `M` are units. Then `M` is isomorphic to the ring of dual numbers over `F`. -/
theorem nonempty_ringEquiv_dualNumber {M F : Type w} [CommRing M] [Field F] [CharZero F]
    (π : M →+* F) (hπ : Function.Surjective π) (hker : ∀ x, π x = 0 ↔ x * x = 0)
    (hsq : ∀ x y : M, x * x = 0 → y * y = 0 → x * y = 0)
    (hunit : ∀ x : M, x * x ≠ 0 → ∃ y, x * y = 1) {e : M} (he : e ≠ 0) (he' : e * e = 0)
    (hgen : ∀ x : M, x * x = 0 → ∃ y, x = y * e) : Nonempty (M ≃+* DualNumber F) := by
  -- `M` is an algebra over the rational numbers
  obtain ⟨_⟩ : Nonempty (Algebra ℚ M) := by
    refine (EqualCharZero.nonempty_algebraRat_iff M).2 fun I hI => ⟨fun a b hab => ?_⟩
    have hle (x : M) (hx : x ∈ I) : π x = 0 := by
      rw [hker]
      by_contra hxx
      obtain ⟨y, hy⟩ := hunit x hxx
      exact hI ((Ideal.eq_top_iff_one I).2 (hy ▸ I.mul_mem_right y hx))
    have h : ((a : M) - b) ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_natCast, map_natCast, hab, sub_self]
    have := hle _ h
    rw [map_sub, map_natCast, map_natCast, sub_eq_zero] at this
    exact_mod_cast this
  -- `F` is formally smooth over the rational numbers, so `π` has a section
  have : Algebra.FormallySmooth ℚ F := by
    obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ F
    have := hs.isAlgebraic_field
    have : Algebra.IsSeparable (IntermediateField.adjoin ℚ (Set.range ((↑) : s → F))) F :=
      inferInstance
    exact .of_algebraicIndependent_of_isSeparable hs.1
  let π' : M →ₐ[ℚ] F := π.toRatAlgHom
  have hnil : IsNilpotent (RingHom.ker (π' : M →+* F)) := by
    refine ⟨2, ?_⟩
    rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
    exact fun x hx y hy => hsq x y ((hker x).1 hx) ((hker y).1 hy)
  let s : F →ₐ[ℚ] M := Algebra.FormallySmooth.liftOfSurjective (.id ℚ F) π' hπ hnil
  have hs (x : F) : π (s x) = x := Algebra.FormallySmooth.liftOfSurjective_apply _ π' hπ hnil x
  let f : DualNumber F →ₐ[ℚ] M := DualNumber.lift ⟨(s, e), he', fun _ => Commute.all _ _⟩
  have hf (z : DualNumber F) : f z = s z.fst + s z.snd * e := rfl
  have hπe : π e = 0 := (hker e).2 he'
  refine ⟨(RingEquiv.ofBijective f ⟨(injective_iff_map_eq_zero f).2 fun z hz => ?_, fun x => ?_⟩
    ).symm⟩
  · rw [hf] at hz
    have h₁ : z.fst = 0 := by
      have := congrArg π hz
      rwa [map_add, map_mul, hs, hπe, mul_zero, add_zero, map_zero] at this
    rw [h₁, map_zero, zero_add] at hz
    refine TrivSqZeroExt.ext h₁ ?_
    by_contra h₂
    obtain ⟨y, hy⟩ := hunit (s z.snd) fun h => h₂ (by rw [← hs z.snd, (hker _).2 h]; rfl)
    refine he ?_
    rw [← one_mul e, ← hy, mul_right_comm, hz, zero_mul]
  · obtain ⟨y, hy⟩ := hgen (x - s (π x)) ((hker _).1 (by rw [map_sub, hs, sub_self]))
    have h : (y - s (π y)) * e = 0 :=
      hsq _ _ ((hker _).1 (by rw [map_sub, hs, sub_self])) he'
    refine ⟨inl (π x) + inr (π y), ?_⟩
    rw [hf]
    simp only [fst_add, snd_add, fst_inl, fst_inr, snd_inl, snd_inr, add_zero, zero_add]
    rw [sub_mul, sub_eq_zero] at h
    rw [← h, ← hy, add_sub_cancel]

/-! ### Equations modulo elements with square zero -/

/-- Replace each equation `s = t` in a formula by `(s - t)² = 0`. -/
def modSquareZero {α : Type*} :
    ∀ {n : ℕ}, Language.ring.BoundedFormula α n → Language.ring.BoundedFormula α n
  | _, .falsum => .falsum
  | _, .equal s t => ((s + -t) * (s + -t)).bdEqual 0
  | _, .rel R _ => nomatch R
  | _, .imp φ ψ => .imp (modSquareZero φ) (modSquareZero ψ)
  | _, .all φ => .all (modSquareZero φ)

/-- Let `π : M → F` be a surjective homomorphism of commutative rings whose kernel consists of the
elements with square zero. The new formula is true of a tuple in `M` if and only if the old one is
true of the image in `F`. -/
theorem realize_modSquareZero {M F α : Type*} [CommRing M] [CommRing F] [CompatibleRing M]
    [CompatibleRing F] (π : M →+* F) (hπ : Function.Surjective π)
    (hker : ∀ x, π x = 0 ↔ x * x = 0) {n : ℕ} (φ : Language.ring.BoundedFormula α n) (v : α → M)
    (xs : Fin n → M) : (modSquareZero φ).Realize v xs ↔ φ.Realize (π ∘ v) (π ∘ xs) := by
  induction φ with
  | falsum => exact Iff.rfl
  | equal s t =>
    rw [modSquareZero, BoundedFormula.realize_bdEqual, realize_mul, realize_add, realize_neg,
      realize_zero, ← hker, map_add, map_neg, map_realize_term, map_realize_term, ← sub_eq_add_neg,
      sub_eq_zero]
    change _ ↔ s.realize _ = t.realize _
    rw [← Sum.comp_elim]
    rfl
  | rel R _ => exact nomatch R
  | imp φ ψ hφ hψ =>
    rw [modSquareZero, BoundedFormula.realize_imp, BoundedFormula.realize_imp, hφ, hψ]
  | all φ hφ =>
    rw [modSquareZero, BoundedFormula.realize_all, BoundedFormula.realize_all, hπ.forall]
    refine forall_congr' fun a => ?_
    rw [hφ, Fin.comp_snoc]

/-- The ring `K[ε]` over a field `K` and the field `K` itself: an application of
`P0036.realize_modSquareZero`. -/
theorem realize_modSquareZero_dualNumber {K : Type*} [Field K] [CompatibleRing K]
    (φ : Language.ring.Sentence) : DualNumber K ⊨ modSquareZero φ ↔ K ⊨ φ := by
  refine (realize_modSquareZero (fstHom ℤ K K).toRingHom fst_surjective (fun x => ?_) φ _ _).trans
    ?_
  · have := fst_eq_fst_iff (z := x) (z' := 0)
    rwa [sub_zero, fst_zero] at this
  · rw [Sentence.Realize, Formula.Realize]
    exact iff_of_eq (congrArg₂ _ (Subsingleton.elim _ _) (Subsingleton.elim _ _))

/-! ### Three sentences that are true in the rings of dual numbers -/

section Sentences

open BoundedFormula

/-- The product of any two elements with square zero is zero. -/
def productSentence : Language.ring.Sentence :=
  ∀' ∀' (((&0 * &0) =' 0) ⟹ (((&1 * &1) =' 0) ⟹ ((&0 * &1) =' 0)))

/-- Every element with a nonzero square is a unit. -/
def unitSentence : Language.ring.Sentence :=
  ∀' (∼((&0 * &0) =' 0) ⟹ ∃' ((&0 * &1) =' 1))

/-- The elements with square zero are the multiples of a nonzero element with square zero. -/
def generatorSentence : Language.ring.Sentence :=
  ∃' (∼(&0 =' 0) ⊓ (((&0 * &0) =' 0) ⊓ ∀' (((&1 * &1) =' 0) ⟹ ∃' (&1 =' (&2 * &0)))))

variable {M : Type*} [CommRing M] [CompatibleRing M]

theorem realize_productSentence : M ⊨ productSentence ↔
    ∀ x y : M, x * x = 0 → y * y = 0 → x * y = 0 := by
  simp [productSentence, Sentence.Realize, Formula.Realize, Fin.snoc]

theorem realize_unitSentence : M ⊨ unitSentence ↔ ∀ x : M, x * x ≠ 0 → ∃ y, x * y = 1 := by
  simp [unitSentence, Sentence.Realize, Formula.Realize, Fin.snoc]

theorem realize_generatorSentence : M ⊨ generatorSentence ↔
    ∃ e : M, e ≠ 0 ∧ e * e = 0 ∧ ∀ x : M, x * x = 0 → ∃ y, x = y * e := by
  simp [generatorSentence, Sentence.Realize, Formula.Realize, Fin.snoc]

end Sentences

/-! ### The structure of the models -/

section Models

variable {M : Type w} [S : Language.ring.Structure M]

/-- A structure in which all sentences are true that hold in `ℂ[ε]` is a commutative ring. -/
theorem exists_commRing (h : ∀ φ : Language.ring.Sentence, DualNumber ℂ ⊨ φ → M ⊨ φ) :
    ∃ (_ : CommRing M) (C : CompatibleRing M), C.toStructure = S := by
  let _ := addOfRingStructure M
  let _ := mulOfRingStructure M
  let _ := negOfRingStructure M
  let _ := zeroOfRingStructure M
  let _ := oneOfRingStructure M
  let C := compatibleRingOfRingStructure M
  have hax (ax : Field.FieldAxiom) (hax : ax.toProp (DualNumber ℂ)) : ax.toProp M :=
    (Field.FieldAxiom.realize_toSentence_iff_toProp ax).1
      (h _ ((Field.FieldAxiom.realize_toSentence_iff_toProp ax).2 hax))
  exact ⟨CommRing.ofMinimalAxioms (hax .addAssoc add_assoc) (hax .zeroAdd zero_add)
    (hax .negAddCancel neg_add_cancel) (hax .mulAssoc mul_assoc) (hax .mulComm mul_comm)
    (hax .oneMul one_mul) (hax .leftDistrib mul_add), C, rfl⟩

/-- **The models of the theory of `ℂ[ε]`.** A structure in which all sentences are true that hold in
`ℂ[ε]` is isomorphic to a ring `K[ε]` of dual numbers, where `K` is an algebraically closed field of
characteristic zero. -/
theorem exists_equiv_dualNumber (h : ∀ φ : Language.ring.Sentence, DualNumber ℂ ⊨ φ → M ⊨ φ) :
    ∃ (K : Type w) (_ : Field K), IsAlgClosed K ∧ CharZero K ∧
      Nonempty (M ≃[Language.ring] DualNumber K) := by
  obtain ⟨_, _, rfl⟩ := exists_commRing h
  have hsq (z : DualNumber ℂ) : z * z = 0 ↔ z.fst = 0 := by
    have := fst_eq_fst_iff (z := z) (z' := 0)
    rw [sub_zero, fst_zero] at this
    exact this.symm
  have hprod := realize_productSentence.1 (h _ (realize_productSentence.2 fun z w hz hw => by
    rw [hsq] at hz hw
    ext <;> simp [hz, hw]))
  have hunit := realize_unitSentence.1 (h _ (realize_unitSentence.2 fun z hz =>
    ⟨z⁻¹, TrivSqZeroExt.mul_inv_cancel ((hsq z).not.1 hz)⟩))
  obtain ⟨e, he, he', hgen⟩ := realize_generatorSentence.1 (h _ (realize_generatorSentence.2
    ⟨inr 1, fun h => one_ne_zero (congrArg snd h), by ext <;> simp, fun z hz =>
      ⟨inl z.snd, by ext <;> simp [(hsq z).1 hz]⟩⟩))
  -- the ideal of the elements with square zero
  let I : Ideal M :=
    { carrier := {x | x * x = 0}
      add_mem' := fun {x y} (hx : x * x = 0) (hy : y * y = 0) => by
        change (x + y) * (x + y) = 0
        linear_combination hx + hy + 2 * hprod x y hx hy
      zero_mem' := mul_zero 0
      smul_mem' := fun a x (hx : x * x = 0) => by
        change a * x * (a * x) = 0
        linear_combination a ^ 2 * hx }
  have hI (x : M) : x ∈ I ↔ x * x = 0 := Iff.rfl
  have : I.IsMaximal := by
    refine Ideal.isMaximal_iff.2 ⟨fun h1 => he ?_, fun J x _ hx hxJ => ?_⟩
    · rw [hI, one_mul] at h1
      rw [← one_mul e, h1, zero_mul]
    · obtain ⟨y, hy⟩ := hunit x hx
      exact hy ▸ J.mul_mem_right y hxJ
  let _ : Field (M ⧸ I) := Ideal.Quotient.field I
  let _ : CompatibleRing (M ⧸ I) := compatibleRingOfRing _
  let _ : CompatibleRing ℂ := compatibleRingOfRing ℂ
  have hker (x : M) : Ideal.Quotient.mk I x = 0 ↔ x * x = 0 := Ideal.Quotient.eq_zero_iff_mem
  -- the residue field satisfies the same sentences as `ℂ`
  have hF (φ : Language.ring.Sentence) (hφ : ℂ ⊨ φ) : (M ⧸ I) ⊨ φ := by
    have := (realize_modSquareZero (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective hker φ
      default default).1 (h _ ((realize_modSquareZero_dualNumber φ).2 hφ))
    rw [Sentence.Realize, Formula.Realize]
    convert this using 1
  have : (M ⧸ I) ⊨ Theory.ACF 0 := ⟨fun φ hφ => hF φ (Theory.realize_sentence_of_mem _ hφ)⟩
  have := Field.isAlgClosed_of_model_ACF 0 (M ⧸ I)
  have := Field.charP_of_model_fieldOfChar 0 (M ⧸ I)
  have := CharP.charP_to_charZero (M ⧸ I)
  obtain ⟨E⟩ := nonempty_ringEquiv_dualNumber (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    hker hprod hunit he he' hgen
  exact ⟨M ⧸ I, inferInstance, ‹_›, ‹_›, ⟨languageEquivEquivRingEquiv.symm E⟩⟩

end Models

end P0036
