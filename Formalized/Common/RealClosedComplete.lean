module

public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Mathlib.ModelTheory.Semantics
import Formalized.Common.DefinableRelations
import Formalized.Common.ElementaryTransfer
import Formalized.Common.Monster
import Formalized.Common.OrderedFieldExtension
import Formalized.Common.SaturatedDefinable
import Formalized.Vendor.PaperLib.ModelTheory.RealClosedSigns
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Cardinal
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.OfFn
import PaperLib.FieldTheory.IsRealClosed.Basic

/-!
# Real closed fields are elementarily equivalent

Any two real closed fields satisfy the same sentences in the language of rings
(`FirstOrder.Language.elementarilyEquivalent_ring_of_isRealClosed`). This is the theorem of Tarski.

PaperLib has this theorem too, as a consequence of quantifier elimination
(`FirstOrder.OrderedRing.elementarilyEquivalent_ring_real_of_isRealClosed`). But the files of
PaperLib on this subject cannot be imported together with the saturated structures of TauCeti, which
we use in many places, because both define `FirstOrder.Language.IsSaturated`. So this file gives
another proof. It uses only the algebraic part of the proof in PaperLib
(`PaperLib.IsRealClosed.exists_sign_aeval_eq`).

The proof goes back and forth between saturated extensions of the two fields: if two tuples give the
same signs to all polynomials with integer coefficients, then they satisfy the same formulas.
-/

@[expose] public section

open Set Cardinal FirstOrder.Ring

universe w w₁ w₂

namespace FirstOrder.Language

/-! ### Back and forth -/

section BackAndForth

/-- Every family of conditions on the signs of polynomials with integer coefficients at the points
`(a, y)` is satisfied by an element `y` if every finite part of it is. -/
private def SignSaturated (M : Type w) [Field M] [LinearOrder M] : Prop :=
  ∀ (k : ℕ) (a : Fin k → M) (s : MvPolynomial (Fin k ⊕ Fin 1) ℤ → SignType),
    (∀ J : Finset (MvPolynomial (Fin k ⊕ Fin 1) ℤ), ∃ y : M, ∀ P ∈ J,
      SignType.sign (MvPolynomial.aeval (Sum.elim a ![y]) P) = s P) →
    ∃ y : M, ∀ P, SignType.sign (MvPolynomial.aeval (Sum.elim a ![y]) P) = s P

/-- The two tuples give the same signs to all polynomials with integer coefficients. -/
private def SameSigns {M₁ : Type w₁} {M₂ : Type w₂} [Field M₁] [LinearOrder M₁] [Field M₂]
    [LinearOrder M₂] {n : ℕ} (a₁ : Fin n → M₁) (a₂ : Fin n → M₂) : Prop :=
  ∀ P : MvPolynomial (Fin n) ℤ,
    SignType.sign (MvPolynomial.aeval a₁ P) = SignType.sign (MvPolynomial.aeval a₂ P)

private theorem snoc_eq_sumElim {M : Type w} {n : ℕ} (a : Fin n → M) (y : M) :
    (Fin.snoc a y : Fin (n + 1) → M) = Sum.elim a ![y] ∘ finSumFinEquiv.symm := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [Fin.snoc_last, Function.comp_apply, finSumFinEquiv_symm_last]
    rfl
  · rw [Fin.snoc_castSucc, Function.comp_apply, finSumFinEquiv_symm_apply_castSucc]
    rfl

variable {M₁ : Type w₁} {M₂ : Type w₂} [Field M₁] [LinearOrder M₁] [IsStrictOrderedRing M₁]
  [IsRealClosed M₁] [Field M₂] [LinearOrder M₂] [IsStrictOrderedRing M₂] [IsRealClosed M₂]

private theorem SameSigns.exists_snoc (h : SignSaturated M₂) {n : ℕ} {a₁ : Fin n → M₁}
    {a₂ : Fin n → M₂} (ha : SameSigns a₁ a₂) (y₁ : M₁) :
    ∃ y₂ : M₂, SameSigns (Fin.snoc a₁ y₁ : Fin (n + 1) → M₁) (Fin.snoc a₂ y₂) := by
  obtain ⟨y₂, hy₂⟩ := h n a₂ (fun P => SignType.sign (MvPolynomial.aeval (Sum.elim a₁ ![y₁]) P))
    fun J => by
      obtain ⟨y₂, hy₂⟩ := PaperLib.IsRealClosed.exists_sign_aeval_eq ha
        (fun i => (J.equivFin.symm i : MvPolynomial (Fin n ⊕ Fin 1) ℤ)) y₁
      refine ⟨y₂, fun P hP => ?_⟩
      have h₁ := hy₂ (J.equivFin ⟨P, hP⟩)
      have h₂ : (J.equivFin.symm (J.equivFin ⟨P, hP⟩) : MvPolynomial (Fin n ⊕ Fin 1) ℤ) = P :=
        congrArg Subtype.val (J.equivFin.symm_apply_apply ⟨P, hP⟩)
      rwa [h₂] at h₁
  refine ⟨y₂, fun P => ?_⟩
  have h₁ := hy₂ (MvPolynomial.rename finSumFinEquiv.symm P)
  rw [MvPolynomial.aeval_rename, MvPolynomial.aeval_rename] at h₁
  rw [snoc_eq_sumElim, snoc_eq_sumElim]
  exact h₁.symm

/-- The polynomial that belongs to a term. -/
private noncomputable def termPoly {n : ℕ} :
    Language.ring.Term (Empty ⊕ Fin n) → MvPolynomial (Fin n) ℤ
  | .var (.inl e) => e.elim
  | .var (.inr i) => MvPolynomial.X i
  | .func .add ts => termPoly (ts 0) + termPoly (ts 1)
  | .func .mul ts => termPoly (ts 0) * termPoly (ts 1)
  | .func .neg ts => -termPoly (ts 0)
  | .func .zero _ => 0
  | .func .one _ => 1

private theorem realize_eq_aeval_termPoly {M : Type w} [Field M] [CompatibleRing M] {n : ℕ}
    (a : Fin n → M) (t : Language.ring.Term (Empty ⊕ Fin n)) :
    t.realize (Sum.elim default a) = MvPolynomial.aeval a (termPoly t) := by
  induction t with
  | var x =>
    rcases x with e | i
    · exact e.elim
    · simp [termPoly]
  | func f ts ih =>
    rw [Term.realize_func]
    cases f
    · exact (CompatibleRing.funMap_add _).trans (by rw [ih, ih, termPoly, map_add])
    · exact (CompatibleRing.funMap_mul _).trans (by rw [ih, ih, termPoly, map_mul])
    · exact (CompatibleRing.funMap_neg _).trans (by rw [ih, termPoly, map_neg])
    · exact (CompatibleRing.funMap_zero _).trans (by rw [termPoly, map_zero])
    · exact (CompatibleRing.funMap_one _).trans (by rw [termPoly, map_one])

variable [CompatibleRing M₁] [CompatibleRing M₂]

private theorem SameSigns.realize_iff (h₁ : SignSaturated M₁) (h₂ : SignSaturated M₂) {n : ℕ}
    (φ : Language.ring.BoundedFormula Empty n) {a₁ : Fin n → M₁} {a₂ : Fin n → M₂}
    (ha : SameSigns a₁ a₂) : φ.Realize default a₁ ↔ φ.Realize default a₂ := by
  induction φ with
  | falsum => exact Iff.rfl
  | equal t₁ t₂ =>
    have h := ha (termPoly t₁ - termPoly t₂)
    simp only [BoundedFormula.Realize, realize_eq_aeval_termPoly]
    rw [← sub_eq_zero, ← map_sub, ← sign_eq_zero_iff, h, sign_eq_zero_iff, map_sub, sub_eq_zero]
  | rel r => exact isEmptyElim r
  | imp φ ψ ih₁ ih₂ => exact imp_congr (ih₁ ha) (ih₂ ha)
  | all φ ih =>
    constructor
    · intro h y₂
      obtain ⟨y₁, hy₁⟩ := SameSigns.exists_snoc h₁ (fun P => (ha P).symm) y₂
      exact (ih fun P => (hy₁ P).symm).1 (h y₁)
    · intro h y₁
      obtain ⟨y₂, hy₂⟩ := SameSigns.exists_snoc h₂ ha y₁
      exact (ih hy₂).2 (h y₂)

end BackAndForth

/-! ### Saturated extensions -/

section Extension

/-- The language with a relation symbol for every relation on `K`. -/
private def allRel (K : Type w) : Language.{0, w} :=
  ⟨fun _ => Empty, fun n => {_S : Set (Fin n → K) // True}⟩

private instance (K : Type w) : (allRel K).Structure K where
  funMap f := f.elim
  RelMap r v := v ∈ r.1

private theorem definable_allRel {K : Type w} {α : Type} [Finite α] (S : Set (α → K)) :
    (allRel K).IsDefinableSetOver (∅ : Set K) S := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  let r : (allRel K).Relations n := ⟨{v | v ∘ e ∈ S}, trivial⟩
  refine isDefinableSetOver_iff_definable.2 (empty_definable_iff.2
    ⟨r.formula fun i => .var (e.symm i), ?_⟩)
  ext v
  change v ∈ S ↔ (r.formula fun i => .var (e.symm i)).Realize v
  rw [Formula.realize_rel]
  change v ∈ S ↔ (fun i => v (e.symm i)) ∘ e ∈ S
  refine iff_of_eq (congrArg (· ∈ S) (funext fun a => ?_))
  simp

variable (K : Type w) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]
  [CompatibleRing K]

/-- Every real closed field has an elementary extension that satisfies all finitely satisfiable
families of conditions on the signs of polynomials with integer coefficients. -/
private theorem exists_signSaturated : ∃ (M : Type w) (_ : Field M) (_ : LinearOrder M)
    (_ : IsStrictOrderedRing M) (_ : CompatibleRing M),
      IsRealClosed M ∧ (K ≅[Language.ring] M) ∧ SignSaturated M := by
  -- a saturated extension for the language of all relations
  let : (allRel K).IsOrdered := ⟨⟨{v | v 0 ≤ v 1}, trivial⟩⟩
  have : (allRel K).OrderedStructure K := ⟨fun x => Iff.rfl⟩
  have hfun (f : (Fin 2 → K) → K) : (∅ : Set K).DefinableFun (allRel K) f := by
    refine definableOver_iff_definableFun.1 (.of_graph ?_)
    exact DefinableOver.comp (definable_allRel {z : Fin 2 ⊕ Unit → K |
      f (fun i => z (.inl i)) = z (.inr ())})
      (g := fun (p : (Fin 2 → K) × K) => Sum.elim p.1 fun _ => p.2)
      (.sumElim .fst (.pi fun _ => .snd))
  have : DefinableField (allRel K) K := ⟨hfun _, hfun _⟩
  obtain ⟨M, _, ⟨j⟩, hM⟩ := exists_isMonster.{0, w, w, w} (L := allRel K) K
    (Order.succ (max ℵ₀ (allRel K).card))
  obtain ⟨_, _, _, _, _, jadd, jmul⟩ := j.exists_orderedField
  let : CompatibleRing M := compatibleRingOfRing M
  let J : K →+* M :=
    { toFun := j
      map_zero' := by
        have h := jadd 0 0
        rwa [add_zero, left_eq_add] at h
      map_one' := by
        have h := jmul 1 1
        rw [mul_one] at h
        have h₀ := jadd 0 0
        rw [add_zero, left_eq_add] at h₀
        have h₁ : j 1 ≠ 0 := by
          rw [← h₀]
          exact fun h₃ => one_ne_zero (j.injective h₃)
        exact (mul_eq_left₀ h₁).1 h.symm
      map_add' := jadd
      map_mul' := jmul }
  have hpow {X : Type _} [PlotSpace (allRel K) M X] {f : X → M}
      (hf : (allRel K).DefinableOver (range j) f) (n : ℕ) :
      (allRel K).DefinableOver (range j) fun x => f x ^ n := by
    induction n with
    | zero => simpa only [pow_zero] using DefinableOver.one
    | succ n ih => simpa only [pow_succ] using ih.mul hf
  refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · -- the extension is real closed
    refine .of_linearOrderedField (fun {x} hx => ?_) fun {f} hf => ?_
    · refine j.forall_of_forall (P := fun x => 0 ≤ x → ∃ y, x = y * y) (by fun_prop)
        (fun a ha => ?_) x hx
      have h₁ : 0 ≤ a := by
        by_contra h
        obtain ⟨b, hb⟩ := IsRealClosed.nonneg_iff_isSquare.1 (neg_nonneg.2 (not_le.1 h).le)
        have h₂ : 0 ≤ J (-a) := by rw [hb, map_mul]; exact mul_self_nonneg _
        rw [map_neg, neg_nonneg] at h₂
        have h₃ : J a = 0 := le_antisymm h₂ ha
        exact h ((map_eq_zero J).1 h₃).ge
      obtain ⟨b, hb⟩ := IsRealClosed.nonneg_iff_isSquare.1 h₁
      exact ⟨j b, by rw [← jmul, ← hb]⟩
    · have key := j.forall_of_forall_comp (α := Fin (f.natDegree + 1))
        (P := fun c => c (Fin.last _) ≠ 0 → ∃ x, ∑ i, c i * x ^ (i : ℕ) = 0)
        (.imp (.not (.eq (.apply _) .zero)) (.exists_elem (.eq (.sum fun i => .mul
          ((DefinableOver.apply i).comp .fst) (hpow .snd _)) .zero)))
        (fun c hc => ?_) fun i => f.coeff i
      · obtain ⟨x, hx⟩ := key (by
          beta_reduce
          rw [Fin.val_last]
          exact Polynomial.leadingCoeff_ne_zero.2 (by rintro rfl; simp at hf))
        refine ⟨x, ?_⟩
        rw [Polynomial.IsRoot, Polynomial.eval_eq_sum_range, Finset.sum_range]
        exact hx
      · -- the statement for `K`
        let p : Polynomial K := Polynomial.ofFn (f.natDegree + 1) c
        have hlt : p.natDegree < f.natDegree + 1 := Polynomial.ofFn_natDegree_lt (by omega) c
        have hcoeff : ∀ i : Fin (f.natDegree + 1), p.coeff i = c i := fun i =>
          Polynomial.ofFn_coeff_eq_val_of_lt c i.2
        have hdeg : p.natDegree = f.natDegree := by
          refine le_antisymm (Nat.lt_succ_iff.1 hlt) (Polynomial.le_natDegree_of_ne_zero ?_)
          have h₁ := hcoeff (Fin.last _)
          rw [Fin.val_last] at h₁
          rw [h₁]
          exact fun h => hc ((congrArg J h).trans (map_zero J))
        obtain ⟨x, hx⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree (f := p) (hdeg ▸ hf)
        rw [Polynomial.IsRoot, Polynomial.eval_eq_sum_range' hlt, Finset.sum_range] at hx
        refine ⟨j x, ?_⟩
        have h₁ := congrArg J hx
        simp only [map_sum, map_mul, map_pow, map_zero, hcoeff] at h₁
        exact h₁
  · -- the extension is elementary in the language of rings
    have hfun' {n : ℕ} (f : Language.ring.Functions n) :
        (allRel K).DefinableOver (range j) fun v : Fin n → M => Structure.funMap f v := by
      cases f
      · exact (congrArg _ (funext fun v => (CompatibleRing.funMap_add v).symm)).mp
          (DefinableOver.add (.apply (0 : Fin 2)) (.apply 1))
      · exact (congrArg _ (funext fun v => (CompatibleRing.funMap_mul v).symm)).mp
          (DefinableOver.mul (.apply (0 : Fin 2)) (.apply 1))
      · exact (congrArg _ (funext fun v => (CompatibleRing.funMap_neg v).symm)).mp
          (DefinableOver.neg (.apply (0 : Fin 1)))
      · exact (congrArg _ (funext fun v => (CompatibleRing.funMap_zero v).symm)).mp
          DefinableOver.zero
      · exact (congrArg _ (funext fun v => (CompatibleRing.funMap_one v).symm)).mp
          DefinableOver.one
    have key {n : ℕ} (φ : Language.ring.BoundedFormula Empty n) (xs : Fin n → K) :
        φ.Realize default (j ∘ xs) ↔ φ.Realize default xs := by
      induction φ with
      | falsum => exact Iff.rfl
      | equal t₁ t₂ =>
        have h (t : Language.ring.Term (Empty ⊕ Fin _)) :
            t.realize (Sum.elim default (j ∘ xs)) = J (t.realize (Sum.elim default xs)) := by
          rw [realize_eq_aeval_termPoly, realize_eq_aeval_termPoly]
          exact (MvPolynomial.comp_aeval_apply _ J.toIntAlgHom _).symm
        simp only [BoundedFormula.Realize, h]
        exact J.injective.eq_iff
      | rel r => exact isEmptyElim r
      | imp φ ψ ih₁ ih₂ => exact imp_congr (ih₁ xs) (ih₂ xs)
      | all φ ih =>
        constructor
        · intro h x
          have h₁ := h (j x)
          rw [← Fin.comp_snoc] at h₁
          exact (ih _).1 h₁
        · intro h
          refine j.forall_of_forall (P := fun x => φ.Realize default (Fin.snoc (j ∘ xs) x)) ?_ ?_
          · refine (definableOver_realize hfun' (fun r => isEmptyElim r) φ).comp
              (g := fun x : M => (default, Fin.snoc (j ∘ xs) x)) (.prodMk (.pi fun e => e.elim)
                (.pi fun i => ?_))
            refine Fin.lastCases ?_ (fun i => ?_) i
            · simpa only [Fin.snoc_last] using DefinableOver.id
            · simp only [Fin.snoc_castSucc]
              exact .const (((allRel K).dcl M).le_closure _ ⟨xs i, rfl⟩)
          · intro a
            rw [← Fin.comp_snoc]
            exact (ih _).2 (h a)
    refine elementarilyEquivalent_iff.2 fun φ => ?_
    have h := key φ default
    rw [Subsingleton.elim (j ∘ (default : Fin 0 → K)) default] at h
    exact h.symm
  · -- saturation
    intro k a s h
    have hdef (P : MvPolynomial (Fin k ⊕ Fin 1) ℤ) : (allRel K).DefinableOver (univ : Set M)
        fun x : Fin 1 → M => MvPolynomial.aeval (Sum.elim a x) P := by
      induction P using MvPolynomial.induction_on with
      | C z =>
        simp only [MvPolynomial.algHom_C]
        exact .const (((allRel K).dcl M).le_closure _ (mem_univ _))
      | add P Q hP hQ => simpa only [map_add] using hP.add hQ
      | mul_X P i hP =>
        simp only [map_mul, MvPolynomial.aeval_X]
        refine hP.mul ?_
        rcases i with i | i
        · exact .const (((allRel K).dcl M).le_closure _ (mem_univ _))
        · exact .apply i
    have hsign (P : MvPolynomial (Fin k ⊕ Fin 1) ℤ) (σ : SignType) :
        (allRel K).DefinableOver (univ : Set M) fun x : Fin 1 → M =>
          SignType.sign (MvPolynomial.aeval (Sum.elim a x) P) = σ := by
      cases σ
      · simp only [SignType.zero_eq_zero, sign_eq_zero_iff]
        exact .eq (hdef P) .zero
      · simp only [SignType.neg_eq_neg_one, sign_eq_neg_one_iff]
        exact .lt (hdef P) .zero
      · simp only [SignType.pos_eq_one, sign_eq_one_iff]
        exact .lt .zero (hdef P)
    have hκ : ℵ₀ < Order.succ (max ℵ₀ (allRel K).card) :=
      (le_max_left _ _).trans_lt (Order.lt_succ _)
    have hγ : #(ULift.{w} (MvPolynomial (Fin k ⊕ Fin 1) ℤ)) <
        Order.succ (max ℵ₀ (allRel K).card) := by
      refine lt_of_le_of_lt ?_ hκ
      rw [mk_uLift, lift_le_aleph0]
      refine MvPolynomial.cardinalMk_le_max.trans (max_le (max_le ?_ ?_) le_rfl)
      · exact mk_le_aleph0
      · exact mk_le_aleph0
    obtain ⟨x, hx⟩ := hM.isSaturated.exists_forall_mem hκ.le hγ (n := 1)
      (S := fun P => {x | SignType.sign (MvPolynomial.aeval (Sum.elim a x) P.down) = s P.down})
      (fun P => definableOver_iff_definable.1 (hsign _ _)) fun T => by
        classical
        obtain ⟨y, hy⟩ := h (T.image ULift.down)
        exact ⟨![y], fun P hP => hy _ (Finset.mem_image_of_mem _ hP)⟩
    refine ⟨x 0, fun P => ?_⟩
    have h₁ : ![x 0] = x := funext fun i => by rw [Subsingleton.elim i 0]; rfl
    rw [h₁]
    exact hx ⟨P⟩

end Extension

/-- **Tarski's transfer principle.** Any two real closed fields are elementarily equivalent in the
language of rings. -/
theorem elementarilyEquivalent_ring_of_isRealClosed (K₁ : Type w₁) (K₂ : Type w₂) [Field K₁]
    [IsRealClosed K₁] [CompatibleRing K₁] [Field K₂] [IsRealClosed K₂] [CompatibleRing K₂] :
    K₁ ≅[Language.ring] K₂ := by
  let := IsRealClosed.linearOrder K₁
  let := IsRealClosed.linearOrder K₂
  have := IsRealClosed.isStrictOrderedRing K₁
  have := IsRealClosed.isStrictOrderedRing K₂
  obtain ⟨M₁, _, _, _, _, _, e₁, h₁⟩ := exists_signSaturated K₁
  obtain ⟨M₂, _, _, _, _, _, e₂, h₂⟩ := exists_signSaturated K₂
  refine e₁.trans (ElementarilyEquivalent.trans (elementarilyEquivalent_iff.2 fun φ => ?_) e₂.symm)
  refine SameSigns.realize_iff h₁ h₂ φ (a₁ := default) (a₂ := default) fun P => ?_
  -- the constants are integers
  obtain ⟨z, rfl⟩ := MvPolynomial.C_surjective (Fin 0) P
  rw [MvPolynomial.algHom_C, MvPolynomial.algHom_C, eq_intCast, eq_intCast, sign_intCast,
    sign_intCast]

end FirstOrder.Language
