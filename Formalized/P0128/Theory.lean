module

public import Mathlib.ModelTheory.Types
public import TauCeti.ModelTheory.QuantifierElimination
public import Formalized.Common.DividingLines
public import Formalized.Common.SameType
public import Formalized.P0128.Language
import Formalized.P0128.Existence
import TauCeti.ModelTheory.QuantifierElimination.Embeddings
import Formalized.Vendor.PaperLib.ModelTheory.RyllNardzewski

/-!
# P0128: the theory is complete and countably categorical and has quantifier elimination

Let `T = P0128.theory p n` be the theory of all vector spaces `V ≠ 0` over the field with `p`
elements with `n` alternating bilinear forms that satisfy (S), where `p` is a prime and `n ≥ 2`.
Isometric finite tuples in two models of `T` satisfy the same formulas
(`P0128.Isometric.realize_iff`). This is a back-and-forth argument: by the extension property, every
extension of one of the tuples by one element is isometric to an extension of the other tuple. This
has the following consequences (Proposition 3.2 and Corollary 3.3 of the paper).

* `P0128.hasQuantifierElimination_theory`: `T` has quantifier elimination.
* `P0128.isComplete_theory`: `T` is complete.
* `P0128.nonempty_equiv`: any two countable models of `T` are isomorphic.
* `P0128.infinite_of_model`: all models of `T` are infinite.
* `P0128.hasIndependenceProperty_formFormula`: the formula `Rᵢ(x, y)` has the independence property.
-/

@[expose] public noncomputable section

namespace P0128

open FirstOrder Language Structure

universe w

variable {p n : ℕ} [Fact p.Prime]

/-! ### Terms and formulas -/

section Terms

variable {V W : Type*} [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
  [(lang n).Structure V] [(lang n).Structure W] {F : Forms (ZMod p) (Fin n) V}
  {H : Forms (ZMod p) (Fin n) W} {ι : Type*} [Fintype ι]

variable (p) in
open Classical in
/-- The coefficients of a term `t`: its value at the tuple `v` is `∑ j, coeff t j • v j`. -/
def coeff : (lang n).Term ι → ι → ZMod p
  | .var j => Pi.single j 1
  | .func Func.zero _ => 0
  | .func Func.add ts => coeff (ts 0) + coeff (ts 1)

/-- The value of a term is a linear combination. -/
theorem Interprets.realize_term (h : Represents F) (t : (lang n).Term ι) (v : ι → V) :
    t.realize v = ∑ j, coeff p t j • v j := by
  classical
  induction t with
  | var j => simp [coeff, Pi.single_apply]
  | func f ts ih =>
    match f, ts, ih with
    | .zero, ts, ih => exact (h.funMap_zero _).trans (by simp [coeff])
    | .add, ts, ih =>
      refine (h.funMap_add _).trans ?_
      rw [ih, ih]
      simp [coeff, add_smul, Finset.sum_add_distrib]

/-- Every linear combination is the value of a term. -/
theorem coeff_surjective : Function.Surjective (coeff (n := n) (ι := ι) p) := by
  classical
  let S : AddSubmonoid (ι → ZMod p) :=
    { carrier := Set.range (coeff (n := n) p)
      zero_mem' := ⟨0, rfl⟩
      add_mem' := by
        rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
        exact ⟨s + t, rfl⟩ }
  intro c
  change c ∈ S
  rw [← Finset.univ_sum_single c]
  refine S.sum_mem fun j _ => ?_
  have : Pi.single j (c j) = (c j).val • (Pi.single j 1 : ι → ZMod p) := by
    rw [← Pi.single_smul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  rw [this]
  exact S.nsmul_mem ⟨.var j, by rw [coeff]⟩ _

/-- A term whose value is a given linear combination. -/
def linTerm (c : ι → ZMod p) : (lang n).Term ι := (coeff_surjective c).choose

theorem Interprets.realize_linTerm (h : Represents F) (c : ι → ZMod p) (v : ι → V) :
    (linTerm (n := n) c).realize v = ∑ j, c j • v j := by
  rw [h.realize_term, linTerm, (coeff_surjective c).choose_spec]

end Terms

/-! ### Isometric tuples satisfy the same formulas -/

section Formulas

variable {V W : Type*} [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
  {F : Forms (ZMod p) (Fin n) V} {H : Forms (ZMod p) (Fin n) W} {ι : Type*} [Fintype ι]

/-- Two tuples are isometric if the same linear combinations are zero, and if the relations `Rᵢ`
hold for the same pairs of linear combinations. -/
theorem Isometric.of_forall {v : ι → V} {w : ι → W}
    (h₁ : ∀ c : ι → ZMod p, ∑ j, c j • v j = 0 ↔ ∑ j, c j • w j = 0)
    (h₂ : ∀ i (c d : ι → ZMod p), F.B i (∑ j, c j • v j) (∑ j, d j • v j) = 1 ↔
      H.B i (∑ j, c j • w j) (∑ j, d j • w j) = 1) : Isometric F H v w := by
  classical
  refine ⟨h₁, fun i j k => ?_⟩
  have key : ∀ c : ZMod p, c * F.B i (v j) (v k) = 1 ↔ c * H.B i (w j) (w k) = 1 := fun c => by
    have := h₂ i (Pi.single j c) (Pi.single k 1)
    simpa [Pi.single_apply, ite_smul] using this
  by_cases h0 : F.B i (v j) (v k) = 0
  · by_contra hne
    have := (key (H.B i (w j) (w k))⁻¹).2 (inv_mul_cancel₀ fun h => hne (h0.trans h.symm))
    simp [h0] at this
  · exact (inv_mul_eq_one₀ h0).1 ((key _).1 (inv_mul_cancel₀ h0))

/-- The one-step extension for tuples that consist of two parts. -/
theorem Isometric.exists_snoc [Infinite W] (hH : H.Separates) {m : ℕ} {v : ι → V} {w : ι → W}
    {xs : Fin m → V} {ys : Fin m → W} (h : Isometric F H (Sum.elim v xs) (Sum.elim w ys)) (b : V) :
    ∃ c : W, Isometric F H (Sum.elim v (Fin.snoc xs b : Fin (m + 1) → V))
      (Sum.elim w (Fin.snoc ys c : Fin (m + 1) → W)) := by
  obtain ⟨c, hc⟩ := h.exists_extend hH b
  refine ⟨c, ?_⟩
  convert hc.comp (Sum.elim (Sum.inl ∘ Sum.inl)
    (Fin.snoc (Sum.inl ∘ Sum.inr) (Sum.inr ()))) using 1
  · ext (j | j)
    · rfl
    · induction j using Fin.lastCases <;> simp
  · ext (j | j)
    · rfl
    · induction j using Fin.lastCases <;> simp

variable [(lang n).Structure V] [(lang n).Structure W]

/-- Isometric tuples in two infinite spaces with (S) satisfy the same formulas. A tuple consists of
values for the free variables and of values for the bound variables. -/
theorem Isometric.realize_boundedFormula_iff [Infinite V] [Infinite W] (hF : Represents F)
    (hH : Represents H) (hF' : F.Separates) (hH' : H.Separates) {m : ℕ}
    (φ : (lang n).BoundedFormula ι m) {v : ι → V} {w : ι → W} {xs : Fin m → V} {ys : Fin m → W}
    (h : Isometric F H (Sum.elim v xs) (Sum.elim w ys)) : φ.Realize v xs ↔ φ.Realize w ys := by
  induction φ with
  | falsum => exact Iff.rfl
  | equal s t =>
    have := h.sum_eq_sum_iff (coeff p s) (coeff p t)
    rwa [← hF.realize_term, ← hF.realize_term, ← hH.realize_term, ← hH.realize_term] at this
  | rel r ts =>
    match r, ts with
    | .form i, ts =>
      refine (hF.relMap_form i _).trans (Iff.trans ?_ (hH.relMap_form i _).symm)
      simp only [hF.realize_term, hH.realize_term, h.form_sum]
  | imp _ _ ih₁ ih₂ => exact imp_congr (ih₁ h) (ih₂ h)
  | all _ ih =>
    refine ⟨fun hx y => ?_, fun hy x => ?_⟩
    · obtain ⟨x, hxy⟩ := h.symm.exists_snoc hF' y
      exact (ih hxy.symm).1 (hx x)
    · obtain ⟨y, hxy⟩ := h.exists_snoc hH' x
      exact (ih hxy).2 (hy y)

/-- **Isometric tuples in two models satisfy the same formulas.** (Proposition 3.2 of the paper) -/
theorem Isometric.sameType [Infinite V] [Infinite W] (hF : Represents F) (hH : Represents H)
    (hF' : F.Separates) (hH' : H.Separates) {v : ι → V} {w : ι → W} (h : Isometric F H v w) :
    (lang n).SameType v w := fun φ => by
  refine Isometric.realize_boundedFormula_iff hF hH hF' hH' φ ?_
  have := h.comp (Sum.elim id Fin.elim0)
  convert this using 1 <;> ext (j | j)
  exacts [rfl, j.elim0, rfl, j.elim0]

variable (p n ι) in
open Classical in
/-- Finitely many formulas without quantifiers that decide whether two tuples are isometric. They
say that a linear combination of the variables is zero, or that `Rᵢ` holds for two linear
combinations. -/
def isometryFormulas : Finset ((lang n).Formula ι) :=
  (Finset.univ.image fun c : ι → ZMod p => (linTerm c).equal (linTerm (0 : ι → ZMod p))) ∪
    Finset.univ.image fun q : Fin n × (ι → ZMod p) × (ι → ZMod p) =>
      (formSymb q.1).formula₂ (linTerm q.2.1) (linTerm q.2.2)

/-- Tuples that satisfy the same formulas from the finite set `P0128.isometryFormulas` are
isometric. -/
theorem Isometric.of_isometryFormulas (hF : Represents F) (hH : Represents H) {v : ι → V}
    {w : ι → W} (h : ∀ φ ∈ isometryFormulas p n ι, φ.Realize v ↔ φ.Realize w) :
    Isometric F H v w := by
  classical
  refine Isometric.of_forall (fun c => ?_) fun i c d => ?_
  · have := h ((linTerm c).equal (linTerm (0 : ι → ZMod p))) (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ c)))
    simpa [Formula.realize_equal, hF.realize_linTerm, hH.realize_linTerm] using this
  · have := h ((formSymb i).formula₂ (linTerm c) (linTerm d)) (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨(i, c, d), Finset.mem_univ _, rfl⟩))
    rw [Formula.realize_rel₂, Formula.realize_rel₂] at this
    rw [← hF.realize_linTerm c v, ← hF.realize_linTerm d v, ← hH.realize_linTerm c w,
      ← hH.realize_linTerm d w]
    exact (hF.relMap_form i ![_, _]).symm.trans (this.trans (hH.relMap_form i ![_, _]))

/-- Tuples that satisfy the same formulas are isometric. -/
theorem _root_.FirstOrder.Language.SameType.isometric (hF : Represents F) (hH : Represents H)
    {v : ι → V} {w : ι → W} (h : (lang n).SameType v w) : Isometric F H v w :=
  Isometric.of_isometryFormulas hF hH fun φ _ => h φ

end Formulas

/-! ### Quantifier elimination, completeness and categoricity -/

section Complete

open Theory

/-- The space that belongs to a model. For `n ≥ 2` it is infinite. (Corollary 2.2 (a) of the
paper) -/
theorem exists_forms (hn : 2 ≤ n) {M : Type*} [(lang n).Structure M] (hM : M ⊨ theory p n) :
    ∃ (_ : AddCommGroup M) (_ : Module (ZMod p) M) (F : Forms (ZMod p) (Fin n) M),
      Represents F ∧ F.Separates ∧ Infinite M := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  obtain ⟨_, _, F, hF, _, hF'⟩ := model_theory_iff.1 hM
  exact ⟨_, _, F, hF, hF', hF'.infinite⟩

/-- **All models are infinite.** -/
theorem infinite_of_model (hn : 2 ≤ n) {M : Type*} [(lang n).Structure M] (hM : M ⊨ theory p n) :
    Infinite M := by
  obtain ⟨_, _, _, _, _, h⟩ := exists_forms hn hM
  exact h

/-- The images of a tuple of a common substructure are isometric. -/
theorem Isometric.of_embeddings {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [(lang n).Structure V] [(lang n).Structure W]
    {F : Forms (ZMod p) (Fin n) V} {H : Forms (ZMod p) (Fin n) W} (hF : Represents F)
    (hH : Represents H) {A : Type*} [(lang n).Structure A] (f : A ↪[lang n] V) (g : A ↪[lang n] W)
    {ι : Type*} [Fintype ι] (a : ι → A) : Isometric F H (f ∘ a) (g ∘ a) := by
  have hf (c : ι → ZMod p) : ∑ j, c j • (f ∘ a) j = f ((linTerm (n := n) c).realize a) := by
    rw [← hF.realize_linTerm, HomClass.realize_term]
  have hg (c : ι → ZMod p) : ∑ j, c j • (g ∘ a) j = g ((linTerm (n := n) c).realize a) := by
    rw [← hH.realize_linTerm, HomClass.realize_term]
  refine Isometric.of_forall (fun c => ?_) fun i c d => ?_
  · have hf0 := hf 0
    have hg0 := hg 0
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero] at hf0 hg0
    rw [hf, hg, hf0, hg0, f.injective.eq_iff, g.injective.eq_iff]
  · rw [hf, hf, hg, hg]
    exact ((hF.relMap_form i (f ∘ ![_, _])).symm.trans (f.map_rel (formSymb i) _)).trans
      ((g.map_rel (formSymb i) _).symm.trans (hH.relMap_form i (g ∘ ![_, _])))

/-- The theory has **quantifier elimination**. -/
theorem hasQuantifierElimination_theory (hn : 2 ≤ n) :
    HasQuantifierElimination.{w} (theory p n) := by
  refine (hasQuantifierElimination_iff_finite_isQFEquivalent _).2 fun {α} _ φ =>
    (isQFEquivalent_iff_realize_iff_of_embeddings φ).2 fun {M N A} _ _ _ hM hN _ _ f g a => ?_
  obtain ⟨_, _, F, hF, hF', _⟩ := exists_forms hn hM
  obtain ⟨_, _, H, hH, hH', _⟩ := exists_forms hn hN
  have := Fintype.ofFinite α
  exact (Isometric.of_embeddings hF hH f g a).sameType hF hH hF' hH' φ

/-- **Every space with `n` forms is a subspace of a model.** If the space is countable, for example
if it is finite, then the model can be chosen countable. (Compare Lemma 3.1 of the paper.) -/
theorem exists_model_of_forms {V : Type w} [AddCommGroup V] [Module (ZMod p) V]
    (F : Forms (ZMod p) (Fin n) V) :
    ∃ (M : Type w) (_ : AddCommGroup M) (_ : Module (ZMod p) M) (_ : (lang n).Structure M)
      (H : Forms (ZMod p) (Fin n) M) (f : V →ₗ[ZMod p] M), Represents H ∧ H.Separates ∧
        M ⊨ theory p n ∧ (Countable V → Countable M) ∧ Function.Injective f ∧
          ∀ i x y, H.B i (f x) (f y) = F.B i x y := by
  obtain ⟨M, _, _, H, f, hH, _, hM, hf, hf'⟩ := F.exists_extension
  exact ⟨M, inferInstance, inferInstance, formStructure H, H, f, represents_formStructure H, hH,
    model_formStructure hH, hM inferInstance, hf, hf'⟩

/-- The theory has a model. -/
theorem exists_model (p n : ℕ) [Fact p.Prime] :
    ∃ (M : Type) (_ : (lang n).Structure M), Countable M ∧ Nonempty M ∧ M ⊨ theory p n := by
  obtain ⟨M, _, _, h, _, _, _, _, hM, hc, _⟩ := exists_model_of_forms (p := p) (n := n)
    (V := PUnit) ⟨fun _ => 0, fun _ _ => rfl⟩
  exact ⟨M, h, hc inferInstance, ⟨0⟩, hM⟩

/-- Two tuples without entries are isometric. -/
theorem isometric_of_isEmpty {V W : Type*} [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W]
    [Module (ZMod p) W] {F : Forms (ZMod p) (Fin n) V} {H : Forms (ZMod p) (Fin n) W} {ι : Type*}
    [Fintype ι] [IsEmpty ι] (v : ι → V) (w : ι → W) : Isometric F H v w :=
  ⟨fun c => by simp, fun _ j => isEmptyElim j⟩

/-- In any two models the tuples without entries satisfy the same formulas. -/
theorem sameType_of_isEmpty (hn : 2 ≤ n) {M N : Type*} [(lang n).Structure M]
    [(lang n).Structure N] (hM : M ⊨ theory p n) (hN : N ⊨ theory p n) {ι : Type*} [Finite ι]
    [IsEmpty ι] (v : ι → M) (w : ι → N) : (lang n).SameType v w := by
  obtain ⟨_, _, F, hF, hF', _⟩ := exists_forms hn hM
  obtain ⟨_, _, H, hH, hH', _⟩ := exists_forms hn hN
  have := Fintype.ofFinite ι
  exact (isometric_of_isEmpty v w).sameType hF hH hF' hH'

/-- The theory is **complete**. -/
theorem isComplete_theory (hn : 2 ≤ n) : (theory p n).IsComplete := by
  refine IsComplete.isComplete_iff_models_elementarily_equivalent.2 ⟨?_, fun M N => ?_⟩
  · obtain ⟨M, _, _, _, hM⟩ := exists_model p n
    exact Model.isSatisfiable M
  · exact elementarilyEquivalent_iff.2 fun φ => sameType_of_isEmpty hn M.is_model N.is_model _ _ φ

/-- Tuples in models of a theory that satisfy the same formulas have the same complete type. -/
private theorem typeOf_eq_of_sameType {L : Language} {T : L.Theory} {ι : Type*} {M N : Type*}
    [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N] [M ⊨ T] [N ⊨ T] {v : ι → M}
    {w : ι → N} (h : L.SameType v w) : T.typeOf v = T.typeOf w :=
  SetLike.ext fun φ => by
    rw [CompleteType.mem_typeOf, CompleteType.mem_typeOf]
    exact h _

/-- There are only finitely many types of `k`-tuples, because the type of a tuple is determined by
the linear equations that it satisfies and by the values of the forms at its entries. -/
theorem finite_completeType (hn : 2 ≤ n) (k : ℕ) :
    Finite ((theory p n).CompleteType (Fin k)) := by
  have h : ∀ q : (theory p n).CompleteType (Fin k),
      ∃ d : Set (Fin k → ZMod p) × (Fin n → Fin k → Fin k → ZMod p),
        ∃ (M : (theory p n).ModelType) (_ : AddCommGroup M) (_ : Module (ZMod p) M)
          (F : Forms (ZMod p) (Fin n) M) (v : Fin k → M), Represents F ∧ F.Separates ∧
            (theory p n).typeOf v = q ∧ d.1 = {c | ∑ j, c j • v j = 0} ∧
              ∀ i j j', d.2 i j j' = F.B i (v j) (v j') := by
    intro q
    obtain ⟨M, v, hv⟩ := exists_modelType_is_realized_in _ q
    obtain ⟨_, _, F, hF, hF', _⟩ := exists_forms hn M.is_model
    exact ⟨({c | ∑ j, c j • v j = 0}, fun i j j' => F.B i (v j) (v j')), M, _, _, F, v, hF, hF',
      hv, rfl, fun _ _ _ => rfl⟩
  choose d hd using h
  refine Finite.of_injective d fun q q' hqq' => ?_
  obtain ⟨M, _, _, F, v, hF, hF', rfl, h₁, h₂⟩ := hd q
  obtain ⟨N, _, _, H, w, hH, hH', rfl, h₃, h₄⟩ := hd q'
  have := infinite_of_model hn M.is_model
  have := infinite_of_model hn N.is_model
  rw [hqq'] at h₁ h₂
  refine typeOf_eq_of_sameType (Isometric.sameType hF hH hF' hH' ⟨fun c => ?_, fun i j j' => ?_⟩)
  · exact Set.ext_iff.1 (h₁.symm.trans h₃) c
  · exact (h₂ i j j').symm.trans (h₄ i j j')

/-- **Any two countable models are isomorphic.** The two models may lie in different universes. -/
theorem nonempty_equiv (hn : 2 ≤ n) {M N : Type*} [(lang n).Structure M] [(lang n).Structure N]
    [Countable M] [Countable N] (hM : M ⊨ theory p n) (hN : N ⊨ theory p n) :
    Nonempty (M ≃[lang n] N) := by
  have := infinite_of_model hn hM
  have := infinite_of_model hn hN
  obtain ⟨e, -⟩ := PaperLib.ModelTheory.exists_equiv_extending_of_finite_completeType
    (finite_completeType hn) (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N)
    (typeOf_eq_of_sameType (T := theory p n) (sameType_of_isEmpty hn hM hN _ _))
  exact ⟨e⟩

/-- The theory is **countably categorical**, in the sense of Mathlib. -/
theorem categorical_theory (hn : 2 ≤ n) : Cardinal.aleph0.{w}.Categorical (theory p n) := by
  intro M N hM hN
  have : Countable M := Cardinal.mk_le_aleph0_iff.1 hM.le
  have : Countable N := Cardinal.mk_le_aleph0_iff.1 hN.le
  exact nonempty_equiv hn M.is_model N.is_model

end Complete

/-! ### The independence property -/

/-- The formula `Rᵢ(x, y)`. -/
def formFormula (i : Fin n) : (lang n).Formula (Fin 1 ⊕ Fin 1) :=
  (formSymb i).formula₂ (.var (Sum.inl 0)) (.var (Sum.inr 0))

/-- The formula `Rᵢ(x, y)` has the **independence property**: the values of `Bᵢ` at linearly
independent vectors can be prescribed. (Corollary 3.3 of the paper) -/
theorem hasIndependenceProperty_formFormula (hn : 2 ≤ n) (i : Fin n) :
    (theory p n).HasIndependenceProperty (formFormula i) := by
  classical
  intro m
  -- a model with `m` linearly independent vectors `v j`
  obtain ⟨M, _, _, h, F, f, hF, hF', hM, -, hf, -⟩ := exists_model_of_forms (p := p) (n := n)
    (V := Fin m → ZMod p) ⟨fun _ => 0, fun _ _ => rfl⟩
  have := infinite_of_model hn hM
  let v : Fin m → M := fun j => f (Pi.single j 1)
  have hv : ∀ c : Fin m → ZMod p, ∑ j, c j • v j = 0 → ∀ j, c j = 0 := fun c hc j => by
    have h₁ : f (∑ j, c j • Pi.single j 1) = 0 := by simpa only [map_sum, map_smul] using hc
    have h₂ := congrFun (hf (h₁.trans (map_zero f).symm)) j
    simpa [Finset.sum_apply, Pi.single_apply] using h₂
  refine ⟨M, h, inferInstance, hM, fun j _ => v j, fun I => ?_⟩
  obtain ⟨x, hx⟩ := (hF'.infinite_values v (fun _ j => if j ∈ I then 1 else 0)
    fun i' c hc => Finset.sum_eq_zero fun j _ => by rw [hv c hc j, zero_mul]).nonempty
  refine ⟨fun _ => x, fun j => ?_⟩
  rw [formFormula, Formula.realize_rel₂]
  refine (hF.relMap_form i ![_, _]).trans ?_
  change F.B i x (v j) = 1 ↔ _
  rw [hx i j]
  split_ifs with h <;> simp [h]

/-- The theory has the independence property. -/
theorem not_isNIP_theory (hn : 2 ≤ n) : ¬ (theory p n).IsNIP := fun h =>
  h 1 1 _ (hasIndependenceProperty_formFormula hn ⟨0, by omega⟩)

/-- The theory is not stable. -/
theorem not_isStable_theory (hn : 2 ≤ n) : ¬ (theory p n).IsStable := fun h =>
  not_isNIP_theory hn h.isNIP

end P0128
