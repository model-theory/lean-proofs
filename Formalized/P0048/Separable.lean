module

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import Mathlib.FieldTheory.SeparablyGenerated
import Mathlib.FieldTheory.TranscendentalSeparable
import TauCeti.FieldTheory.Separable.GeometricallyReduced

/-!
# P0048: separable extensions and linear independence over the field of `p`-th powers

Let `F` be a field of characteristic `p`. We say that a finite family of elements of `F` is
*independent over the `p`-th powers* if it is linearly independent over the subfield `F ^ p`
(`P0048.LinearIndependentPow`). A homomorphism `F → P` of fields is *separable* if it preserves
this property (`P0048.IsSeparableHom`). By the criterion of S. Mac Lane this means that the
extension is separable in the usual sense, that is, geometrically reduced
(`P0048.isSeparableHom_algebraMap_iff`). The advantage of this definition is that it speaks only
about equations between finitely many elements. So it can be used in ultraproducts.

* `P0048.IsSeparableHom.of_forall_mem_span`: let `B → E → P` be homomorphisms such that `B → P` is
  separable and every element of `E` is a linear combination of elements of `B` whose coefficients
  are `p`-th powers. Then `E → P` is separable.
* `P0048.IsSeparableHom.of_isSeparable`: this is the case if `E` is separable algebraic over `B`.
-/

@[expose] public section

open Finset

namespace P0048

/-- A finite family of elements of a field of characteristic `p` is linearly independent over the
subfield of the `p`-th powers. -/
def LinearIndependentPow (p : ℕ) {ι F : Type*} [Fintype ι] [Field F] (x : ι → F) : Prop :=
  ∀ c : ι → F, ∑ i, c i ^ p * x i = 0 → ∀ i, c i = 0

/-- A homomorphism of fields of characteristic `p` is *separable* if it preserves the linear
independence over the subfields of the `p`-th powers. -/
def IsSeparableHom (p : ℕ) {F P : Type*} [Field F] [Field P] (f : F →+* P) : Prop :=
  ∀ (n : ℕ) (x : Fin n → F), LinearIndependentPow p x → LinearIndependentPow p fun i => f (x i)

section Basic

variable {p : ℕ} {F P Q : Type*} [Field F] [Field P] [Field Q]

theorem LinearIndependentPow.comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] {x : ι → F}
    (hx : LinearIndependentPow p x) (e : κ ≃ ι) : LinearIndependentPow p fun i => x (e i) := by
  intro c hc i
  have h := hx (fun i => c (e.symm i)) (by
    rw [← hc, ← e.sum_comp]
    simp) (e i)
  simpa using h

theorem IsSeparableHom.linearIndependentPow {f : F →+* P} (hf : IsSeparableHom p f) {ι : Type*}
    [Fintype ι] {x : ι → F} (hx : LinearIndependentPow p x) :
    LinearIndependentPow p fun i => f (x i) := by
  have h := (hf _ _ (hx.comp_equiv (Fintype.equivFin ι).symm)).comp_equiv (Fintype.equivFin ι)
  simpa using h

/-- The independence of the images implies the independence. -/
theorem LinearIndependentPow.of_map {ι : Type*} [Fintype ι] {x : ι → F} (f : F →+* P)
    (hx : LinearIndependentPow p fun i => f (x i)) : LinearIndependentPow p x := by
  intro c hc i
  refine f.injective ((hx (fun i => f (c i)) ?_ i).trans (map_zero f).symm)
  have := congrArg f hc
  simpa [map_sum] using this

theorem IsSeparableHom.comp {g : P →+* Q} {f : F →+* P} (hg : IsSeparableHom p g)
    (hf : IsSeparableHom p f) : IsSeparableHom p (g.comp f) :=
  fun n x hx => hg n _ (hf n x hx)

theorem IsSeparableHom.of_comp {g : P →+* Q} {f : F →+* P} (h : IsSeparableHom p (g.comp f)) :
    IsSeparableHom p f :=
  fun n x hx => .of_map g (h n x hx)

end Basic

section Matrix

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [CharP F p]

/-- Independence over the `p`-th powers in terms of the module structure. -/
theorem linearIndependentPow_iff {ι : Type*} [Fintype ι] {x : ι → F} :
    LinearIndependentPow p x ↔ LinearIndependent (frobenius F p).fieldRange x := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h g hg i
    choose c hc using fun i => (g i).2
    have := h c (by
      rw [← hg]
      exact sum_congr rfl fun i _ => congrArg (· * x i) (hc i)) i
    refine Subtype.ext ((hc i).symm.trans ?_)
    rw [this, map_zero]
    rfl
  · intro h c hc i
    have := h (fun i => ⟨c i ^ p, c i, rfl⟩) hc i
    exact (pow_eq_zero_iff (Fact.out : p.Prime).ne_zero).1 (congrArg Subtype.val this)

/-- Let the elements `x i` belong to the span of a set `s` over the subfield of the `p`-th powers.
Then they are linear combinations of a finite independent family in `s`. -/
theorem exists_eq_sum_pow_mul {ι : Type*} [Finite ι] {s : Set F} {x : ι → F}
    (hx : ∀ i, x i ∈ Submodule.span (frobenius F p).fieldRange s) :
    ∃ (m : ℕ) (β : Fin m → F), (∀ j, β j ∈ s) ∧ LinearIndependentPow p β ∧
      ∃ c : ι → Fin m → F, ∀ i, x i = ∑ j, c i j ^ p * β j := by
  classical
  obtain ⟨b, hbs, hb, hli⟩ := exists_linearIndependent (frobenius F p).fieldRange s
  have hx' : ∀ i, x i ∈ Submodule.span (frobenius F p).fieldRange (Set.range ((↑) : b → F)) := by
    intro i
    rw [Subtype.range_coe, hb]
    exact hx i
  choose l hl using fun i => (Finsupp.mem_span_range_iff_exists_finsupp).1 (hx' i)
  have := Fintype.ofFinite ι
  let T : Finset b := univ.biUnion fun i => (l i).support
  let e : Fin T.card ≃ T := T.equivFin.symm
  choose c hc using fun (i : ι) (y : b) => (l i y).2
  refine ⟨T.card, fun j => (e j : b), fun j => hbs (e j : b).2, ?_, fun i j => c i (e j), ?_⟩
  · refine linearIndependentPow_iff.2 (hli.comp (fun j => ((e j : T) : b)) ?_)
    exact Subtype.val_injective.comp e.injective
  · intro i
    rw [← hl i, Finsupp.sum_of_support_subset _ (s := T)
      (subset_biUnion_of_mem (fun i => (l i).support) (mem_univ i)) _ (by simp),
      ← sum_coe_sort T, ← e.sum_comp]
    exact sum_congr rfl fun j _ => congrArg (· * ((e j : b) : F)) (hc i (e j)).symm

/-- Linear combinations of an independent family are independent if and only if the rows of the
coefficients are. -/
theorem linearIndependentPow_iff_of_eq_sum {ι κ : Type*} [Fintype ι] [Fintype κ] {x : ι → F}
    {β : κ → F} (hβ : LinearIndependentPow p β) {c : ι → κ → F}
    (hx : ∀ i, x i = ∑ j, c i j ^ p * β j) :
    LinearIndependentPow p x ↔ LinearIndependent F c := by
  have key : ∀ d : ι → F, ∑ i, d i ^ p * x i = ∑ j, (∑ i, d i * c i j) ^ p * β j := by
    intro d
    simp only [hx, mul_sum, sum_pow_char, sum_mul, mul_pow]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
  rw [Fintype.linearIndependent_iff]
  refine forall_congr' fun d => imp_congr_left ?_
  rw [key]
  constructor
  · intro h
    funext j
    simpa using hβ _ h j
  · intro h
    refine sum_eq_zero fun j _ => ?_
    have : ∑ i, d i * c i j = 0 := by simpa using congrFun h j
    rw [this, zero_pow (Fact.out : p.Prime).ne_zero, zero_mul]

end Matrix

/-- Linear independence of rows is preserved by extensions of fields. -/
theorem linearIndependent_map {E P ι κ : Type*} [Field E] [Field P] [Fintype ι] (f : E →+* P)
    {c : ι → κ → E} (hc : LinearIndependent E c) : LinearIndependent P fun i j => f (c i j) := by
  let := f.toAlgebra
  rw [Fintype.linearIndependent_iff] at hc ⊢
  intro d hd i
  let b := Module.Basis.ofVectorSpace E P
  refine b.ext_elem fun l => ?_
  rw [map_zero]
  refine hc (fun i => b.repr (d i) l) (funext fun j => ?_) i
  have h₁ : ∑ i, c i j • d i = 0 := by
    have h₂ : ∑ i, d i * f (c i j) = 0 := by simpa using congrFun hd j
    rw [← h₂]
    exact sum_congr rfl fun i _ => (Algebra.smul_def (c i j) (d i)).trans (mul_comm _ _)
  have h₃ : ∑ i, c i j * b.repr (d i) l = 0 := by
    simpa [_root_.sum_apply] using congrArg (fun z => b.repr z l) h₁
  rw [Finset.sum_apply, Pi.zero_apply, ← h₃]
  exact sum_congr rfl fun i _ => mul_comm _ _

section Criterion

variable {p : ℕ} [Fact p.Prime] {B E P : Type*} [Field B] [Field E] [Field P]

/-- Let `B → E → P` be homomorphisms of fields such that `B → P` is separable, and suppose that
every element of `E` is a linear combination of elements of `B` whose coefficients are `p`-th
powers. Then `E → P` is separable. -/
theorem IsSeparableHom.of_forall_mem_span [CharP E p] {i : B →+* E} {f : E →+* P}
    (h : IsSeparableHom p (f.comp i))
    (hE : ∀ x : E, x ∈ Submodule.span (frobenius E p).fieldRange (Set.range i)) :
    IsSeparableHom p f := by
  have : CharP P p := charP_of_injective_ringHom f.injective p
  intro n x hx
  obtain ⟨m, β, hβ, hβ', c, hc⟩ := exists_eq_sum_pow_mul fun k => hE (x k)
  choose b hb using hβ
  have h₁ : LinearIndependentPow p fun j => f (β j) := by
    have h₂ : LinearIndependentPow p b := .of_map i (by simpa only [hb] using hβ')
    have := h m b h₂
    simpa only [RingHom.comp_apply, hb] using this
  refine (linearIndependentPow_iff_of_eq_sum h₁ (c := fun i j => f (c i j)) fun k => ?_).2
    (linearIndependent_map f ((linearIndependentPow_iff_of_eq_sum hβ' hc).1 hx))
  rw [hc]
  simp [map_sum]

end Criterion

section MacLane

variable {p : ℕ} [Fact p.Prime] {F P : Type*} [Field F] [Field P] [Algebra F P] [CharP F p]

/-- **Mac Lane's criterion.** -/
theorem isSeparableHom_algebraMap_iff :
    IsSeparableHom p (algebraMap F P) ↔ Algebra.IsGeometricallyReduced F P := by
  classical
  have : CharP P p := charP_of_injective_algebraMap (algebraMap F P).injective p
  have hp : p.Prime := Fact.out
  constructor
  · intro h
    -- Linear independence over `F` is preserved by the `p`-th power.
    have H : ∀ s : Finset P, LinearIndepOn F _root_.id (s : Set P) →
        LinearIndepOn F (· ^ p) (s : Set P) := by
      intro s hs
      rw [LinearIndepOn, Fintype.linearIndependent_iff] at hs ⊢
      intro a ha y
      obtain ⟨m, β, -, hβ, c, hc⟩ := exists_eq_sum_pow_mul (p := p) (s := Set.univ) (x := a)
        fun y => Submodule.subset_span (Set.mem_univ _)
      have h₁ : ∑ j, (∑ y, c y j • (y : P)) ^ p * algebraMap F P (β j) = 0 := by
        rw [← ha]
        simp only [sum_pow_char, sum_mul, hc, sum_smul]
        rw [sum_comm]
        refine sum_congr rfl fun y _ => sum_congr rfl fun j _ => ?_
        simp only [Algebra.smul_def, map_mul, map_pow, mul_pow]
        ring
      have h₂ := h m β hβ _ h₁
      rw [hc]
      refine sum_eq_zero fun j _ => ?_
      rw [hs (fun y => c y j) (h₂ j) y, zero_pow hp.ne_zero, zero_mul]
    rw [TauCeti.isGeometricallyReduced_iff_isTranscendentalSeparable]
    refine ⟨fun L hL => ?_⟩
    obtain ⟨s, hs, hsep⟩ :=
      exists_isTranscendenceBasis_and_isSeparable_of_linearIndepOn_pow_of_essFiniteType (k := F)
        (K := L) p hp fun s hs => by
          have h₁ : LinearIndepOn F _root_.id ((s.map ⟨L.val, L.val.injective⟩ : Finset P) :
              Set P) := by
            rw [coe_map]
            exact (LinearIndepOn.map_injOn hs L.val.toLinearMap L.val.injective.injOn).id_image
          have h₂ := H _ h₁
          rw [coe_map] at h₂
          have h₃ : LinearIndepOn F ((fun x : P => x ^ p) ∘ L.val) (s : Set L) :=
            LinearIndepOn.comp_of_image h₂ L.val.injective.injOn
          exact LinearIndependent.of_comp L.val.toLinearMap h₃
    exact ⟨s, hs, hsep⟩
  · intro h n x hx c hc
    let b := Module.Basis.ofVectorSpace F P
    let T : Finset (Module.Basis.ofVectorSpaceIndex F P) :=
      univ.biUnion fun i => (b.repr (c i)).support
    have hT : ∀ i, c i = ∑ l ∈ T, b.repr (c i) l • b l := fun i => by
      conv_lhs => rw [← b.linearCombination_repr (c i), Finsupp.linearCombination_apply]
      exact Finsupp.sum_of_support_subset _
        (subset_biUnion_of_mem (fun i => (b.repr (c i)).support) (mem_univ i)) _ (by simp)
    have h₁ : LinearIndepOn F (fun l => b l ^ p) (T : Set _) := by
      have h₂ : LinearIndepOn F _root_.id (b '' (T : Set _)) :=
        (b.linearIndependent.linearIndepOn (s := (T : Set _))).id_image
      exact LinearIndepOn.comp_of_image
        (TauCeti.linearIndepOn_pow_of_isGeometricallyReduced p h₂) b.injective.injOn
    have h₂ : ∑ l ∈ T, (∑ i, b.repr (c i) l ^ p * x i) • b l ^ p = 0 := by
      rw [← hc]
      simp only [sum_smul]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      conv_rhs => rw [hT i, sum_pow_char, sum_mul]
      refine sum_congr rfl fun l _ => ?_
      simp only [Algebra.smul_def, map_mul, map_pow, mul_pow]
      ring
    have h₃ := linearIndepOn_finset_iff.1 h₁ _ h₂
    intro i
    rw [hT i]
    refine sum_eq_zero fun l hl => ?_
    rw [hx (fun i => b.repr (c i) l) (h₃ l hl) i, zero_smul]

end MacLane

section Algebraic

variable {p : ℕ} [Fact p.Prime] {B E P : Type*} [Field B] [Field E] [Field P] [Algebra B E]
  [CharP B p]

/-- An element that is separable algebraic over `B` is a linear combination of elements of `B`
whose coefficients are `p`-th powers. -/
theorem mem_span_of_isSeparable [CharP E p] {x : E} (hx : IsSeparable B x) :
    x ∈ Submodule.span (frobenius E p).fieldRange (Set.range (algebraMap B E)) := by
  have h₁ : x ∈ IntermediateField.adjoin B {x ^ p} := by
    rw [← IntermediateField.adjoin_simple_eq_adjoin_pow_expChar_of_isSeparable B E hx p]
    exact IntermediateField.mem_adjoin_simple_self B x
  rw [← IntermediateField.mem_toSubalgebra,
    IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (hx.isIntegral.pow p).isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at h₁
  obtain ⟨f, hf⟩ := h₁
  have h₂ : x = ∑ i ∈ range (f.natDegree + 1), algebraMap B E (f.coeff i) * (x ^ i) ^ p := by
    conv_lhs => rw [← hf]
    change Polynomial.aeval (x ^ p) f = _
    rw [Polynomial.aeval_eq_sum_range]
    exact sum_congr rfl fun i _ => by rw [Algebra.smul_def, ← pow_mul, ← pow_mul, mul_comm p]
  rw [h₂]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [mul_comm]
  exact Submodule.smul_mem _ (⟨(x ^ i) ^ p, x ^ i, rfl⟩ : (frobenius E p).fieldRange)
    (Submodule.subset_span ⟨_, rfl⟩)

/-- Let `E` be a separable algebraic extension of `B`. If `B → E → P` is separable, then `E → P` is
separable. -/
theorem IsSeparableHom.of_isSeparable [Algebra.IsSeparable B E] {f : E →+* P}
    (h : IsSeparableHom p (f.comp (algebraMap B E))) : IsSeparableHom p f := by
  have : CharP E p := charP_of_injective_algebraMap (algebraMap B E).injective p
  exact h.of_forall_mem_span fun x => mem_span_of_isSeparable (Algebra.IsSeparable.isSeparable B x)

/-- Separable algebraic extensions are separable. -/
theorem isSeparableHom_algebraMap [Algebra.IsSeparable B E] :
    IsSeparableHom p (algebraMap B E) :=
  isSeparableHom_algebraMap_iff.2
    ((TauCeti.isGeometricallyReduced_iff_isTranscendentalSeparable B E).2 inferInstance)

/-- In a separable extension every algebraic element is separable. -/
theorem IsSeparableHom.isSeparable (h : IsSeparableHom p (algebraMap B E)) {x : E}
    (hx : IsAlgebraic B x) : IsSeparable B x := by
  have h₁ : Algebra.IsAlgebraic B (IntermediateField.adjoin B {x}) :=
    IntermediateField.isAlgebraic_adjoin_simple hx.isIntegral
  have h₂ : IsSeparableHom p (algebraMap B (IntermediateField.adjoin B {x})) :=
    .of_comp (g := algebraMap (IntermediateField.adjoin B {x}) E) h
  refine (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable B E).1
    ((Algebra.isSeparable_iff_isTranscendentalSeparable_and_isAlgebraic _ _).2 ⟨?_, h₁⟩)
  exact (TauCeti.isGeometricallyReduced_iff_isTranscendentalSeparable _ _).1
    (isSeparableHom_algebraMap_iff.1 h₂)

end Algebraic

end P0048
