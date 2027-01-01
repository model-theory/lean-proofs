module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Order.Filter.FilterProduct
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.Order.Filter.Germ
public import TauCeti.Order.Filter.Germ.RingHom
import TauCeti.Order.Filter.Germ.RingTheory

/-!
# Ultrapowers of valued fields

Let `D` be an ultrafilter on a set `ι`. The germs at `D` of the functions from `ι` to a field `A`
form a field `Filter.Germ D A`, the ultrapower of `A`. This file extends a valuation ring, the
automorphisms and the values of polynomials from `A` to the ultrapower.

## Main definitions and results

* `ValuationSubring.germ`: the valuation ring of the ultrapower that is given by a valuation ring
  `V` of `A`. It consists of the germs of the functions with `f i ∈ V` for almost all `i`.
* `ValuationSubring.valuation_germ_le_iff` and `ValuationSubring.valuation_germ_lt_iff`: the values
  of germs are compared almost everywhere.
* `RingEquiv.mapGerm`: the isomorphism of ultrapowers that is induced by an isomorphism of rings.
* `Filter.Germ.aeval_coe_eq`: the value of a polynomial at a tuple of germs is the germ of the
  values.
* `Filter.Germ.constRingHom`: the embedding of a ring into its ultrapower.
* `Filter.Germ.isAlgClosed`: the ultrapower of an algebraically closed field is algebraically
  closed.
-/

@[expose] public section

open Filter

variable {ι : Type*}

/-! ### Rings of germs -/

/-- The isomorphism of rings of germs that is induced by an isomorphism of rings. -/
def RingEquiv.mapGerm {A B : Type*} [Semiring A] [Semiring B] (σ : A ≃+* B) (l : Filter ι) :
    l.Germ A ≃+* l.Germ B :=
  .ofRingHom ((σ : A →+* B).mapGerm l) ((σ.symm : B →+* A).mapGerm l)
    (RingHom.ext fun x => x.inductionOn fun f => by simp [Function.comp_def])
    (RingHom.ext fun x => x.inductionOn fun f => by simp [Function.comp_def])

@[simp]
theorem RingEquiv.mapGerm_coe {A B : Type*} [Semiring A] [Semiring B] (σ : A ≃+* B) (l : Filter ι)
    (f : ι → A) : σ.mapGerm l (f : l.Germ A) = ((fun i => σ (f i) : ι → B) : l.Germ B) :=
  RingHom.mapGerm_coe (σ : A →+* B) l f

namespace Filter.Germ

/-- The value of a polynomial at a tuple of germs is the germ of the values. -/
theorem aeval_coe_eq {R A σ : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] (l : Filter ι)
    (w : σ → ι → A) (P : MvPolynomial σ R) :
    MvPolynomial.aeval (fun j => (w j : l.Germ A)) P =
      ((fun i => MvPolynomial.aeval (fun j => w j i) P : ι → A) : l.Germ A) := by
  have h1 : MvPolynomial.aeval (fun j => (w j : l.Germ A)) P =
      coeAlgHom (R := R) l (MvPolynomial.aeval w P) := by
    simpa only [coeAlgHom_apply] using
      (MvPolynomial.comp_aeval_apply (f := w) (coeAlgHom (R := R) l) P).symm
  have h2 (i : ι) : MvPolynomial.aeval w P i = MvPolynomial.aeval (fun j => w j i) P :=
    MvPolynomial.comp_aeval_apply (f := w) (Pi.evalAlgHom R (fun _ : ι => A) i) P
  rw [h1, coeAlgHom_apply, funext h2]

/-- The map that sends an element of a ring to the germ of the constant function. -/
def constRingHom (A : Type*) [Semiring A] (l : Filter ι) : A →+* l.Germ A :=
  (coeRingHom l).comp (Pi.constRingHom ι A)

@[simp]
theorem constRingHom_apply {A : Type*} [Semiring A] (l : Filter ι) (a : A) :
    constRingHom A l a = (a : l.Germ A) :=
  rfl

/-- The characteristic of a ring passes to its ultrapowers. -/
instance charP {A : Type*} [Ring A] {l : Filter ι} [l.NeBot] (p : ℕ) [CharP A p] :
    CharP (l.Germ A) p :=
  charP_of_injective_ringHom (f := constRingHom A l) (fun _ _ h => const_inj.1 h) p

/-- The ultrapower of an algebraically closed field is algebraically closed. -/
instance isAlgClosed {A : Type*} [Field A] [IsAlgClosed A] {D : Ultrafilter ι} :
    IsAlgClosed ((D : Filter ι).Germ A) :=
  TauCeti.isAbsolutelyIntegrallyClosed_iff_isAlgClosed.1 inferInstance

end Filter.Germ

/-! ### The valuation ring of an ultrapower -/

namespace ValuationSubring

variable {A : Type*} [Field A] (V : ValuationSubring A) (D : Ultrafilter ι)

/-- The valuation ring of the ultrapower of `A` that is given by a valuation ring `V` of `A`: the
germs of the functions `f` with `f i ∈ V` for almost all `i`. -/
def germ : ValuationSubring ((D : Filter ι).Germ A) where
  carrier := {x | x.LiftPred (· ∈ V)}
  mul_mem' {x y} := x.inductionOn₂ y fun f g hf hg => by
    filter_upwards [hf, hg] with i hf hg using V.mul_mem _ _ hf hg
  one_mem' := Eventually.of_forall fun _ => V.one_mem
  add_mem' {x y} := x.inductionOn₂ y fun f g hf hg => by
    filter_upwards [hf, hg] with i hf hg using V.add_mem _ _ hf hg
  zero_mem' := Eventually.of_forall fun _ => V.zero_mem
  neg_mem' {x} := x.inductionOn fun f hf => by
    filter_upwards [hf] with i hf using V.neg_mem _ hf
  mem_or_inv_mem' x := x.inductionOn fun f =>
    Ultrafilter.eventually_or.1 (Eventually.of_forall fun i => V.mem_or_inv_mem (f i))

variable {D}

@[simp]
theorem coe_mem_germ_iff {f : ι → A} :
    (f : (D : Filter ι).Germ A) ∈ V.germ D ↔ ∀ᶠ i in D, f i ∈ V :=
  Iff.rfl

/-- The values of germs are compared almost everywhere. -/
theorem valuation_germ_le_iff {f g : ι → A} :
    (V.germ D).valuation (f : (D : Filter ι).Germ A) ≤ (V.germ D).valuation g ↔
      ∀ᶠ i in D, V.valuation (f i) ≤ V.valuation (g i) := by
  simp only [valuation_le_iff]
  constructor
  · rintro ⟨⟨a, ha⟩, h⟩
    revert ha h
    refine a.inductionOn fun a ha h => ?_
    filter_upwards [ha, Germ.coe_eq.1 h] with i ha h using ⟨⟨a i, ha⟩, h⟩
  · intro h
    classical
    choose! a ha using fun i => id (α := (∃ a : V, (a : A) * g i = f i) → ∃ a : V, _) id
    exact ⟨⟨((fun i => (a i : A) : ι → A) : (D : Filter ι).Germ A),
      Eventually.of_forall fun i => (a i).2⟩, Germ.coe_eq.2 (h.mono fun i hi => ha i hi)⟩

/-- The values of germs are compared almost everywhere. -/
theorem valuation_germ_lt_iff {f g : ι → A} :
    (V.germ D).valuation (f : (D : Filter ι).Germ A) < (V.germ D).valuation g ↔
      ∀ᶠ i in D, V.valuation (f i) < V.valuation (g i) := by
  simp only [← not_le, valuation_germ_le_iff, Ultrafilter.eventually_not]

end ValuationSubring
