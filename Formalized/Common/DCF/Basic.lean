module

public import Formalized.Common.DCF.Defs
public import Mathlib.ModelTheory.Algebra.Ring.FreeCommRing
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Tactic.Ring

/-!
# Differential rings as first-order structures

A commutative ring with a derivation `δ` is a structure in the language `diffLang` of differential
rings, by `FirstOrder.Language.diffStructure δ`. This file relates homomorphisms and terms of this
language to algebra.

* `FirstOrder.Language.diffEmbedding`: an injective ring homomorphism that commutes with the
  derivations is an embedding of structures.
* `FirstOrder.Language.diffRingHom`: conversely, an embedding of structures is a ring homomorphism,
  and it commutes with the derivations (`FirstOrder.Language.diffRingHom_deriv`).
* `FirstOrder.Language.exists_diffStructure_eq_of_embedding`: a structure that embeds into a
  differential ring is itself a differential ring.
* `FirstOrder.Language.Term.deriv`: the term `δ t`, and `FirstOrder.Language.Term.ofPoly`: the value
  of a polynomial with integer coefficients at terms.
-/

@[expose] public section

namespace FirstOrder.Language

open Structure

variable {R S : Type*} [CommRing R] [CommRing S]

/-- A symbol of the language of rings, as a symbol of the language of differential rings. -/
abbrev ringFunc {n : ℕ} (f : Language.ring.Functions n) : diffLang.Functions n := Sum.inl f

/-- The symbol for the derivation, as a symbol of the language of differential rings. -/
abbrev derivFunc : diffLang.Functions 1 := Sum.inr DerivFunc.deriv

/-- A structure in the language of differential rings is given by the derivation `δ` if its symbols
are interpreted by the operations of the ring and by `δ`. -/
theorem eq_diffStructure (δ : Derivation ℤ R R) (T : diffLang.Structure R)
    (add : ∀ x y : R, funMap (ringFunc Ring.addFunc) ![x, y] = x + y)
    (mul : ∀ x y : R, funMap (ringFunc Ring.mulFunc) ![x, y] = x * y)
    (neg : ∀ x : R, funMap (ringFunc Ring.negFunc) ![x] = -x)
    (zero : funMap (ringFunc Ring.zeroFunc) ![] = (0 : R))
    (one : funMap (ringFunc Ring.oneFunc) ![] = (1 : R))
    (deriv : ∀ x : R, funMap derivFunc ![x] = δ x) :
    T = diffStructure δ := by
  refine Structure.ext ?_ ?_
  · funext n f x
    rcases f with f | f
    · cases f with
      | add => rw [show x = ![x 0, x 1] from List.ofFn_inj.1 rfl]; exact add _ _
      | mul => rw [show x = ![x 0, x 1] from List.ofFn_inj.1 rfl]; exact mul _ _
      | neg => rw [show x = ![x 0] from List.ofFn_inj.1 rfl]; exact neg _
      | zero => rw [show x = ![] from Subsingleton.elim _ _]; exact zero
      | one => rw [show x = ![] from Subsingleton.elim _ _]; exact one
    · cases f with
      | deriv => rw [show x = ![x 0] from List.ofFn_inj.1 rfl]; exact deriv _
  · funext n r
    rcases r with r | r <;> exact r.elim

/-! ### Homomorphisms -/

section Hom

variable (δ : Derivation ℤ R R) (δ' : Derivation ℤ S S)

/-- An injective ring homomorphism that commutes with the derivations is an embedding of structures
in the language of differential rings. -/
def diffEmbedding (f : R →+* S) (hf : Function.Injective f) (h : ∀ x, δ' (f x) = f (δ x)) :
    @Embedding diffLang R S (diffStructure δ) (diffStructure δ') :=
  letI := diffStructure δ
  letI := diffStructure δ'
  { toFun := f
    inj' := hf
    map_fun' := fun {n} g x => by
      rcases g with g | g
      · cases g with
        | add => exact map_add f _ _
        | mul => exact map_mul f _ _
        | neg => exact map_neg f _
        | zero => exact map_zero f
        | one => exact map_one f
      · cases g with
        | deriv => exact (h _).symm
    map_rel' := fun {n} r => by rcases r with r | r <;> exact r.elim }

@[simp]
theorem coe_diffEmbedding (f : R →+* S) (hf : Function.Injective f)
    (h : ∀ x, δ' (f x) = f (δ x)) (x : R) :
    letI := diffStructure δ
    letI := diffStructure δ'
    diffEmbedding δ δ' f hf h x = f x := rfl

variable {δ δ'}

/-- An embedding of differential rings, as structures, is a ring homomorphism. -/
def diffRingHom (f : @Embedding diffLang R S (diffStructure δ) (diffStructure δ')) : R →+* S :=
  letI := diffStructure δ
  letI := diffStructure δ'
  { toFun := f
    map_one' := f.map_fun (ringFunc Ring.oneFunc) ![]
    map_mul' := fun x y => f.map_fun (ringFunc Ring.mulFunc) ![x, y]
    map_zero' := f.map_fun (ringFunc Ring.zeroFunc) ![]
    map_add' := fun x y => f.map_fun (ringFunc Ring.addFunc) ![x, y] }

@[simp]
theorem coe_diffRingHom (f : @Embedding diffLang R S (diffStructure δ) (diffStructure δ')) (x : R) :
    letI := diffStructure δ
    letI := diffStructure δ'
    diffRingHom f x = f x := rfl

theorem diffRingHom_injective
    (f : @Embedding diffLang R S (diffStructure δ) (diffStructure δ')) :
    Function.Injective (diffRingHom f) :=
  letI := diffStructure δ
  letI := diffStructure δ'
  f.injective

theorem diffRingHom_deriv (f : @Embedding diffLang R S (diffStructure δ) (diffStructure δ'))
    (x : R) : δ' (diffRingHom f x) = diffRingHom f (δ x) :=
  letI := diffStructure δ
  letI := diffStructure δ'
  (f.map_fun derivFunc ![x]).symm

end Hom

/-- A structure that embeds into a differential ring is a differential ring. -/
theorem exists_diffStructure_eq_of_embedding {A : Type*} [T : diffLang.Structure A]
    {δ : Derivation ℤ R R} (f : @Embedding diffLang A R T (diffStructure δ)) :
    ∃ (_ : CommRing A) (δA : Derivation ℤ A A), T = diffStructure δA := by
  let := diffStructure δ
  have hadd (x y : A) : f (funMap (ringFunc Ring.addFunc) ![x, y]) =
      f x + f y := f.map_fun _ _
  have hmul (x y : A) : f (funMap (ringFunc Ring.mulFunc) ![x, y]) =
      f x * f y := f.map_fun _ _
  have hneg (x : A) : f (funMap (ringFunc Ring.negFunc) ![x]) = - f x :=
    f.map_fun _ _
  have hzero : f (funMap (ringFunc Ring.zeroFunc) ![]) = 0 := f.map_fun _ _
  have hone : f (funMap (ringFunc Ring.oneFunc) ![]) = 1 := f.map_fun _ _
  have hderiv (x : A) : f (funMap derivFunc ![x]) =
      δ (f x) := f.map_fun _ _
  let : Add A := ⟨fun x y => funMap (ringFunc Ring.addFunc) ![x, y]⟩
  let : Mul A := ⟨fun x y => funMap (ringFunc Ring.mulFunc) ![x, y]⟩
  let : Neg A := ⟨fun x => funMap (ringFunc Ring.negFunc) ![x]⟩
  let : Zero A := ⟨funMap (ringFunc Ring.zeroFunc) ![]⟩
  let : One A := ⟨funMap (ringFunc Ring.oneFunc) ![]⟩
  replace hadd (x y : A) : f (x + y) = f x + f y := hadd x y
  replace hmul (x y : A) : f (x * y) = f x * f y := hmul x y
  replace hneg (x : A) : f (-x) = - f x := hneg x
  replace hzero : f (0 : A) = 0 := hzero
  replace hone : f (1 : A) = 1 := hone
  let : CommRing A := CommRing.ofMinimalAxioms
    (fun x y z => f.injective (by simp only [hadd]; ring))
    (fun x => f.injective (by simp only [hadd, hzero]; ring))
    (fun x => f.injective (by simp only [hadd, hneg, hzero]; ring))
    (fun x y z => f.injective (by simp only [hmul]; ring))
    (fun x y => f.injective (by simp only [hmul]; ring))
    (fun x => f.injective (by simp only [hmul, hone]; ring))
    (fun x y z => f.injective (by simp only [hadd, hmul]; ring))
  let d : A →+ A := AddMonoidHom.mk'
    (fun x => funMap derivFunc ![x]) fun x y =>
      f.injective ((hderiv _).trans (by rw [hadd, map_add, hadd, hderiv, hderiv]))
  let δA : Derivation ℤ A A := Derivation.mk' d.toIntLinearMap fun x y => f.injective <| by
    refine (hderiv _).trans ?_
    rw [hmul, δ.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hadd, hmul, hmul]
    exact congrArg₂ _ (congrArg _ (hderiv y).symm) (congrArg _ (hderiv x).symm)
  exact ⟨inferInstance, δA, eq_diffStructure δA T (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    rfl rfl fun _ => rfl⟩

/-! ### Terms -/

section Term

variable {α β : Type*}

/-- The term `δ t`. -/
def Term.deriv (t : diffLang.Term α) : diffLang.Term α := func derivFunc ![t]

/-- The term `f(s)` for a polynomial `f` with integer coefficients and a family `s` of terms. -/
noncomputable def Term.ofPoly (f : FreeCommRing β) (s : β → diffLang.Term α) : diffLang.Term α :=
  ((LHom.sumInl : Language.ring →ᴸ diffLang).onTerm (Ring.termOfFreeCommRing f)).subst s

/-- The value of `δ t` in a structure. -/
theorem Term.realize_deriv {M : Type*} [diffLang.Structure M] (t : diffLang.Term α) (v : α → M) :
    t.deriv.realize v = funMap derivFunc ![t.realize v] := by
  rw [Term.deriv, Term.realize_func]
  exact congrArg _ (funext fun i => by rw [Subsingleton.elim i 0]; rfl)

/-- The value of `f(s)` in a structure whose ring operations are those of a commutative ring. -/
theorem Term.realize_ofPoly [Ring.CompatibleRing R] [diffLang.Structure R]
    [(LHom.sumInl : Language.ring →ᴸ diffLang).IsExpansionOn R] (f : FreeCommRing β)
    (s : β → diffLang.Term α) (v : α → R) :
    (Term.ofPoly f s).realize v = FreeCommRing.lift (fun b => (s b).realize v) f := by
  rw [Term.ofPoly, Term.realize_subst, LHom.realize_onTerm, Ring.realize_termOfFreeCommRing]

/-- The ring operations of the structure `diffStructure δ` are those of the ring. -/
theorem isExpansionOn_diffStructure (δ : Derivation ℤ R R) :
    letI := Ring.compatibleRingOfRing R
    letI := diffStructure δ
    (LHom.sumInl : Language.ring →ᴸ diffLang).IsExpansionOn R :=
  letI := Ring.compatibleRingOfRing R
  letI := diffStructure δ
  ⟨fun _ _ => rfl, fun r => r.elim⟩

variable (δ : Derivation ℤ R R)

@[simp]
theorem realize_deriv (t : diffLang.Term α) (v : α → R) :
    letI := diffStructure δ
    t.deriv.realize v = δ (t.realize v) :=
  letI := diffStructure δ
  Term.realize_deriv t v

@[simp]
theorem realize_iterate_deriv (t : diffLang.Term α) (v : α → R) (n : ℕ) :
    letI := diffStructure δ
    (Term.deriv^[n] t).realize v = δ^[n] (t.realize v) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', realize_deriv, ih]

@[simp]
theorem realize_ofPoly (f : FreeCommRing β) (s : β → diffLang.Term α) (v : α → R) :
    letI := diffStructure δ
    (Term.ofPoly f s).realize v = FreeCommRing.lift (fun b => (s b).realize v) f :=
  letI := Ring.compatibleRingOfRing R
  letI := diffStructure δ
  haveI := isExpansionOn_diffStructure δ
  Term.realize_ofPoly f s v

end Term

end FirstOrder.Language
