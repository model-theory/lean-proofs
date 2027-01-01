module

public import Mathlib.ModelTheory.Algebra.Ring.Basic

/-!
# Ring homomorphisms and terms of the language of rings

A ring homomorphism is a homomorphism of structures in the language of rings
(`FirstOrder.Ring.homOfRingHom`). Hence the values of terms commute with ring homomorphisms
(`FirstOrder.Ring.map_realize_term`).
-/

@[expose] public section

namespace FirstOrder.Ring

open Language

variable {R S : Type*} [CommRing R] [CommRing S] [CompatibleRing R] [CompatibleRing S]

/-- A ring homomorphism, as a homomorphism of structures in the language of rings. -/
def homOfRingHom (f : R →+* S) : R →[Language.ring] S where
  toFun := f
  map_fun' {n} g x := by cases g <;> simp
  map_rel' r := by cases r

@[simp]
theorem coe_homOfRingHom (f : R →+* S) : ⇑(homOfRingHom f) = f := rfl

/-- The value of a term of the language of rings commutes with ring homomorphisms. -/
theorem map_realize_term {G α : Type*} [FunLike G R S] [RingHomClass G R S] (f : G)
    (t : Language.ring.Term α) (v : α → R) : f (t.realize v) = t.realize fun i => f (v i) :=
  (HomClass.realize_term (homOfRingHom (f : R →+* S))).symm

end FirstOrder.Ring
