module

public import Formalized.Common.ContinuousLogic.Monster
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Randomizations

Let `U` be a structure of continuous logic, and let `P` be a probability measure on `Ω`. The
measurable maps from `Ω` to `U` with finitely many values are regarded as random elements of `U`.
They form a structure in a new language, which has a relation symbol `𝔼[φ]` for every formula `φ`.
The value of `𝔼[φ]` at a tuple `c` of random elements is the expected value of `φ` at `c`, that is,
the integral of the function `ω ↦ φ(c(ω))`.

* `ContinuousLogic.randomization L`: the language of randomizations.
* `ContinuousLogic.RandomElement P U`: the structure of the random elements of `U`.
* `ContinuousLogic.Formula.expect φ`: the formula `𝔼[φ]`, for every formula `φ` with finitely many
  free variables.

If the measure has no atoms, then this structure is a version of the standard model of the
*randomization* `Tᴿ` of the theory `T` of `U`. Randomizations were introduced by H. J. Keisler, and
in continuous logic they were studied by I. Ben Yaacov and H. J. Keisler, and by I. Ben Yaacov. In
these papers the structure is completed with respect to the metric `𝔼[d(x, y)]`, and it has a second
sort, whose elements are events or random variables with values in `[0, 1]`.

This makes no difference for the notions that we consider. Let `𝒞` be a monster model of `Tᴿ` in the
usual sense that extends the completed structure. Then the main sort of `𝒞` is a monster model in
our sense, it is an elementary extension of our structure, and it has the same types, the same
invariant types and the same Morley sequences as `𝒞`, in variables of the main sort. This has the
following reasons, which are not used in the proofs.

* Our structure is dense in the completed structure, and all formulas are uniformly continuous. So
  the completed structure is an elementary extension of our structure.
* By quantifier elimination in `Tᴿ`, every formula of `Tᴿ` in variables of the main sort is a
  uniform limit of continuous combinations of the formulas `𝔼[φ]`. So the types of tuples of random
  elements are the same in both languages.
* The elements of the second sort are not needed as parameters. The random variables are uniform
  limits of linear combinations of indicator functions of events, and if `a` and `b` are different
  elements of `U`, then every event is determined by the random element that has the value `a` on
  the event and the value `b` outside. The same argument applies to the random elements with values
  in an elementary submodel of `U`. If `U` has only one element, then so has the main sort, and
  there is nothing to show.

We do not identify random elements that are equal almost everywhere. All formulas have the same
values at such elements. Therefore an elementary map from our structure to a monster model is in
general not injective.
-/

@[expose] public section

open FirstOrder Set MeasureTheory

universe u v w w₁

namespace ContinuousLogic

/-- The language of randomizations. It has a relation symbol `𝔼[φ]` for every formula `φ`. -/
def randomization (L : Language.{u, v}) : Language.{0, max u v 1} :=
  ⟨fun _ => Empty, fun n => Formula L (Fin n)⟩

/-- The random elements of `U`: the measurable maps from `Ω` to `U` with finitely many values. -/
def RandomElement {Ω : Type w₁} [MeasurableSpace Ω] (_P : Measure Ω) (U : Type w) :
    Type (max w₁ w) :=
  SimpleFunc Ω U

variable {L : Language.{u, v}} {Ω : Type w₁} [MeasurableSpace Ω] {P : Measure Ω} {U : Type w}
  [Structure L U]

namespace RandomElement

instance : FunLike (RandomElement P U) Ω U := inferInstanceAs (FunLike (SimpleFunc Ω U) Ω U)

omit [Structure L U] in
@[ext]
theorem ext {f g : RandomElement P U} (h : ∀ ω, f ω = g ω) : f = g := SimpleFunc.ext h

variable (P) in
/-- The element `a` of `U`, regarded as a random element. -/
def const (a : U) : RandomElement P U := SimpleFunc.const Ω a

omit [Structure L U] in
@[simp]
theorem const_apply (a : U) (ω : Ω) : const P a ω = a := rfl

/-- A finite tuple of random elements, regarded as a random tuple. -/
def tuple {ι : Type*} [Finite ι] (f : ι → RandomElement P U) : SimpleFunc Ω (ι → U) where
  toFun ω i := f i ω
  measurableSet_fiber' c := by
    have : (fun ω i => f i ω) ⁻¹' {c} = ⋂ i, f i ⁻¹' {c i} := by
      ext ω
      simp [funext_iff]
    rw [this]
    exact MeasurableSet.iInter fun i => SimpleFunc.measurableSet_fiber (f i) _
  finite_range' := (Finite.pi fun i => SimpleFunc.finite_range (f i)).subset <| by
    rintro _ ⟨ω, rfl⟩ i -
    exact mem_range_self ω

omit [Structure L U] in
@[simp]
theorem tuple_apply {ι : Type*} [Finite ι] (f : ι → RandomElement P U) (ω : Ω) :
    tuple f ω = fun i => f i ω := rfl

/-- The random elements of `U` form a structure, in which the value of `𝔼[φ]` is the expected value
of `φ`. -/
noncomputable instance [Nonempty U] [IsProbabilityMeasure P] :
    Structure (randomization L) (RandomElement P U) where
  funMap f _ := f.elim
  relMap φ c := ∫ ω, Formula.realize φ (fun i => c i ω) ∂P
  bounded φ := by
    obtain ⟨C, hC⟩ := Formula.exists_abs_realize_le (N := U) φ
    refine ⟨C, fun c => ?_⟩
    have := norm_integral_le_of_norm_le_const (μ := P)
      (f := fun ω => Formula.realize (N := U) φ fun i => c i ω)
      (Filter.Eventually.of_forall fun ω => hC fun i => c i ω)
    simpa using this

instance [Nonempty U] : Nonempty (RandomElement P U) := ⟨const P (Classical.arbitrary U)⟩

end RandomElement

variable {β : Type*} [Finite β]

/-- The formula `𝔼[φ]`. -/
noncomputable def Formula.expect (φ : Formula L β) : Formula (randomization L) β :=
  .rel (φ.relabel (Finite.equivFin β) : Formula L (Fin (Nat.card β)))
    fun i => .var ((Finite.equivFin β).symm i)

/-- The value of `𝔼[φ]` at a tuple of random elements is the expected value of `φ`. -/
theorem Formula.realize_expect [Nonempty U] [IsProbabilityMeasure P] (φ : Formula L β)
    (c : β → RandomElement P U) : φ.expect.realize c = ∫ ω, φ.realize (fun i => c i ω) ∂P := by
  change ∫ ω, (φ.relabel (Finite.equivFin β)).realize
    (fun i => c ((Finite.equivFin β).symm i) ω) ∂P = _
  simp [Function.comp_def]

/-- An automorphism of `U` acts on the random elements. -/
def RandomElement.map (g : Equiv.Perm U) : Equiv.Perm (RandomElement P U) where
  toFun f := SimpleFunc.map g f
  invFun f := SimpleFunc.map g.symm f
  left_inv f := RandomElement.ext fun ω => g.symm_apply_apply (f ω)
  right_inv f := RandomElement.ext fun ω => g.apply_symm_apply (f ω)

omit [Structure L U] in
@[simp]
theorem RandomElement.map_apply (g : Equiv.Perm U) (f : RandomElement P U) (ω : Ω) :
    RandomElement.map g f ω = g (f ω) := rfl

/-- The action of an automorphism of `U` on the random elements is an automorphism. -/
theorem RandomElement.isAutomorphism_map [Nonempty U] [IsProbabilityMeasure P] {g : Equiv.Perm U}
    (hg : IsAutomorphism L g) :
    IsAutomorphism (randomization L) (RandomElement.map (P := P) g) where
  map_fun f := f.elim
  map_rel φ c := integral_congr_ae (Filter.Eventually.of_forall fun ω =>
    hg.realize (φ : Formula L (Fin _)) fun i => c i ω)

end ContinuousLogic
