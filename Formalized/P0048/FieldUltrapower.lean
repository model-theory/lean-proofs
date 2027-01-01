module

public import Formalized.P0048.ElementaryExtension
public import Formalized.P0048.Separable
public import Mathlib.Order.Filter.FilterProduct
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Formalized.Common.RingHomTerm
import Mathlib.ModelTheory.Ultraproducts

/-!
# P0048: ultrapowers of fields

Let `D` be an ultrafilter on a set `ι`, and let `U` be a field. The ultrapower of `U` is the field
of germs of functions from `ι` to `U`.

* `P0048.exists_compatibleRing_germ`: the theorem of J. Łoś for the language of rings.
* `P0048.IsElementaryExtension.germ`: if `U` is an elementary extension of `K`, then so is the
  ultrapower of `U`.
* `P0048.exists_ringHom_germ`: homomorphisms to `U` that are defined on larger and larger subrings
  of `P` give a homomorphism from `P` to the ultrapower of `U`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Ring Filter

universe u v

namespace P0048

/-- **Łoś's theorem for the ultrapower of a field.** -/
theorem exists_compatibleRing_germ {ι : Type*} {U : Type*} [Field U] [CompatibleRing U]
    (D : Ultrafilter ι) : ∃ _ : CompatibleRing ((D : Filter ι).Germ U),
      ∀ {α : Type v} (φ : Language.ring.Formula α) (x : α → ι → U),
        φ.Realize (fun a => ((x a : ι → U) : (D : Filter ι).Germ U)) ↔
          ∀ᶠ t in (D : Filter ι), φ.Realize fun a => x a t := by
  let := compatibleRingOfRing ((D : Filter ι).Germ U)
  let e : (D : Filter ι).Product (fun _ : ι => U) ≃[Language.ring] (D : Filter ι).Germ U :=
    { Equiv.refl _ with
      map_fun' := fun {n} f x => by
        obtain ⟨y, rfl⟩ : ∃ y : Fin n → ι → U,
            x = fun i => (Quotient.mk _ (y i) : (D : Filter ι).Product fun _ : ι => U) :=
          ⟨fun i => (x i).out, funext fun i => (Quotient.out_eq _).symm⟩
        refine (Ultraproduct.funMap_cast (u := D) f y).trans ?_
        cases f <;> simp <;> rfl
      map_rel' := fun r => by cases r }
  refine ⟨this, fun φ x => ?_⟩
  rw [← Ultraproduct.realize_formula_cast]
  exact (StrongHomClass.realize_formula e φ)

/-- **The ultrapower of an elementary extension is an elementary extension.** -/
theorem IsElementaryExtension.germ {K U : Type u} [Field K] [Field U] [Algebra K U]
    (h : IsElementaryExtension K U) {ι : Type u} (D : Ultrafilter ι)
    [Algebra K ((D : Filter ι).Germ U)] (hK : ∀ a, algebraMap K ((D : Filter ι).Germ U) a =
      ((fun _ => algebraMap K U a : ι → U) : (D : Filter ι).Germ U)) :
    IsElementaryExtension K ((D : Filter ι).Germ U) := by
  obtain ⟨_, _, j, hj⟩ := h
  obtain ⟨_, hD⟩ := exists_compatibleRing_germ.{0} (U := U) D
  refine ⟨inferInstance, inferInstance, ⟨algebraMap K _, fun {n} φ x => ?_⟩, fun _ => rfl⟩
  rw [show algebraMap K ((D : Filter ι).Germ U) ∘ x =
    fun a => ((fun _ => j (x a) : ι → U) : (D : Filter ι).Germ U) from
    funext fun a => (hK _).trans (by rw [hj]), hD, eventually_const]
  exact j.map_formula φ x

/-- **Homomorphisms to an ultrapower.** Let homomorphisms `h t` from subrings `A t` of `P` to `U` be
given, such that every element of `P` belongs to almost all `A t`. Then they define a homomorphism
from `P` to the ring of germs. -/
theorem exists_ringHom_germ {ι P U : Type*} [CommRing P] [CommRing U] (l : Filter ι)
    (A : ι → Subring P) (h : ∀ t, A t →+* U) (hA : ∀ x, ∀ᶠ t in l, x ∈ A t) :
    ∃ g : P →+* l.Germ U, ∀ x (v : ι → U), (∀ᶠ t in l, ∀ hx : x ∈ A t, h t ⟨x, hx⟩ = v t) →
      g x = (v : l.Germ U) := by
  classical
  let w (x : P) (t : ι) : U := if hx : x ∈ A t then h t ⟨x, hx⟩ else 0
  have hw : ∀ {x t} (hx : x ∈ A t), w x t = h t ⟨x, hx⟩ := fun hx => dite_eq_left hx
  have hmul : ∀ x y, (w (x * y) : l.Germ U) = (w x : l.Germ U) * (w y : l.Germ U) := fun x y => by
    refine Germ.coe_eq.2 ?_
    filter_upwards [hA x, hA y] with t hx hy
    rw [hw (mul_mem hx hy), hw hx, hw hy, ← map_mul]
    rfl
  have hadd : ∀ x y, (w (x + y) : l.Germ U) = (w x : l.Germ U) + (w y : l.Germ U) := fun x y => by
    refine Germ.coe_eq.2 ?_
    filter_upwards [hA x, hA y] with t hx hy
    rw [hw (add_mem hx hy), hw hx, hw hy, ← map_add]
    rfl
  refine ⟨{ toFun := fun x => (w x : l.Germ U)
            map_one' := Germ.coe_eq.2 (.of_forall fun t => (hw (one_mem _)).trans (map_one (h t)))
            map_zero' :=
              Germ.coe_eq.2 (.of_forall fun t => (hw (zero_mem _)).trans (map_zero (h t)))
            map_mul' := hmul
            map_add' := hadd }, fun x v hv => Germ.coe_eq.2 ?_⟩
  filter_upwards [hA x, hv] with t hx hv
  rw [hw hx, hv]

/-- Independence over the `p`-th powers holds in an ultrapower if it holds almost everywhere. -/
theorem linearIndependentPow_germ {ι κ U : Type*} [Fintype κ] [Field U] (p : ℕ)
    {D : Ultrafilter ι} {x : κ → ι → U}
    (h : ∀ᶠ t in (D : Filter ι), LinearIndependentPow p fun i => x i t) :
    LinearIndependentPow p fun i => ((x i : ι → U) : (D : Filter ι).Germ U) := by
  intro c hc i
  choose c' hc' using fun i => Quotient.exists_rep (c i)
  have hc₁ : c = fun i => ((c' i : ι → U) : (D : Filter ι).Germ U) := funext fun i => (hc' i).symm
  subst hc₁
  have h₁ : ∀ᶠ t in (D : Filter ι), ∑ i, c' i t ^ p * x i t = 0 := by
    have h₂ : ((∑ i, c' i ^ p * x i : ι → U) : (D : Filter ι).Germ U) = ((0 : ι → U) : _) := by
      refine Eq.trans ?_ hc
      exact (map_sum (Germ.coeRingHom (D : Filter ι)) _ _).trans
        (Finset.sum_congr rfl fun i _ => rfl)
    filter_upwards [Germ.coe_eq.1 h₂] with t ht
    simpa using ht
  refine Germ.coe_eq.2 ?_
  filter_upwards [h, h₁] with t ht ht'
  exact ht _ ht' i

/-- **Separable homomorphisms to an ultrapower.** Let homomorphisms `h S` to `U` be given on
subrings `A S` of `P` that contain the finite subsets `S` of `P`. Suppose that `h S` preserves the
independence over the `p`-th powers for families in `S`. Then the homomorphism from `P` to the
ultrapower of `U` that they define is separable. -/
theorem isSeparableHom_germ {P U : Type*} [Field P] [Field U] (p : ℕ) {D : Ultrafilter (Finset P)}
    (hD : (D : Filter (Finset P)) ≤ atTop) {A : Finset P → Subring P} {h : ∀ S, A S →+* U}
    (hA : ∀ S : Finset P, (S : Set P) ⊆ A S) {g : P →+* (D : Filter (Finset P)).Germ U}
    (hg : ∀ x (v : Finset P → U), (∀ᶠ S in (D : Filter (Finset P)), ∀ hx : x ∈ A S,
      h S ⟨x, hx⟩ = v S) → g x = (v : (D : Filter (Finset P)).Germ U))
    (hh : ∀ S n (x : Fin n → A S), (∀ i, (x i : P) ∈ S) →
      LinearIndependentPow p (fun i => (x i : P)) → LinearIndependentPow p fun i => h S (x i)) :
    IsSeparableHom p g := by
  classical
  intro n x hx
  let v (i : Fin n) (S : Finset P) : U := if hi : x i ∈ A S then h S ⟨x i, hi⟩ else 0
  have hvS : ∀ (i : Fin n) (S : Finset P) (hx : x i ∈ A S), v i S = h S ⟨x i, hx⟩ :=
    fun i S hx => dite_eq_left hx
  have hv : ∀ i, g (x i) = ((v i : Finset P → U) : (D : Filter (Finset P)).Germ U) := fun i =>
    hg _ _ (.of_forall fun S hx => (hvS i S hx).symm)
  rw [funext hv]
  refine linearIndependentPow_germ p ?_
  filter_upwards [hD (eventually_ge_atTop (Finset.univ.image x))] with S hS
  have hxS : ∀ i, x i ∈ S := fun i => hS (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  refine (iff_of_eq (congrArg _ (funext fun i => ?_))).1
    (hh S n (fun i => ⟨x i, hA S (hxS i)⟩) hxS hx)
  exact (hvS i S (hA S (hxS i))).symm

end P0048
