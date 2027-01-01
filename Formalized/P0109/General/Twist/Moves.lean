module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Group

/-!
# Twist moves

Let `a₁, …, a_N` be elements of a group, let `I` be a set of indices, let `p` be the product of the
`aᵢ` with `i ∈ I` in increasing order, and let `t` be a further element. The *twist move* `(I, t)`
replaces

* `aᵢ` by `t aᵢ t⁻¹` for `i ∈ I`,
* `aⱼ` by `⁅t, rⱼ⁆ aⱼ ⁅t, rⱼ⁆⁻¹` for `j ∉ I`, where `rⱼ` is the product of the `aᵢ` with
  `i ∈ I` and `i > j`.

It multiplies the product `a₁ ⋯ a_N` by the commutator `⁅t, p⁆` from the left (`prod_twist`). So the
product does not change if `t` commutes with `p`.

The point is that this can be applied in a central extension `q : E → G`. Conjugation by a lift of
an element of `G` is an automorphism of `E` that does not depend on the lift (`centralConj`). Fix
lifts `b̂ᵢ ∈ E` of elements `bᵢ ∈ G`. For `x₁, …, x_N ∈ G` the elements `xᵢ bᵢ xᵢ⁻¹` have the
lifts `x̂ᵢ b̂ᵢ x̂ᵢ⁻¹`, which do not depend on the lifts `x̂ᵢ`. Let `liftProd` be the product of
these lifts. A twist move of the `xᵢ` with an element `t` such that `t` and `p` have commuting lifts
changes neither the product of the `xᵢ bᵢ xᵢ⁻¹` nor `liftProd` (`prod_conj_twistMove`,
`liftProd_twistMove`).

If the twist moves act transitively on the tuples `x` with a given product, then `liftProd` is a
function of the product, and this gives a section of the central extension.

For the free group of a surface with a boundary these moves are the twist flows on the space of
representations; see W. M. Goldman, *Invariant functions on Lie groups and Hamiltonian flows of
surface group representations*, Invent. Math. 85 (1986).
-/

@[expose] public section

open scoped commutatorElement

namespace P0109.Twist

variable {G : Type*} [Group G] {N : ℕ}

/-- The product of the elements `a i` with `i ∈ I`, in increasing order. -/
def subProd (I : Fin N → Prop) [DecidablePred I] (a : Fin N → G) : G :=
  (List.ofFn fun i => if I i then a i else 1).prod

/-- The product of the elements `a i` with `i ∈ I` and `j < i`, in increasing order. -/
def tailProd (I : Fin N → Prop) [DecidablePred I] (a : Fin N → G) (j : Fin N) : G :=
  subProd (fun i => I i ∧ j < i) a

/-- The factor by which the twist move `(I, t)` conjugates the element with the index `j`. -/
def twistFactor (I : Fin N → Prop) [DecidablePred I] (t : G) (a : Fin N → G) (j : Fin N) : G :=
  if I j then t else ⁅t, tailProd I a j⁆

/-- The twist move `(I, t)`. -/
def twist (I : Fin N → Prop) [DecidablePred I] (t : G) (a : Fin N → G) (j : Fin N) : G :=
  twistFactor I t a j * a j * (twistFactor I t a j)⁻¹

section

variable (I : Fin (N + 1) → Prop) [DecidablePred I] (t : G) (a : Fin (N + 1) → G)

theorem subProd_succ :
    subProd I a = (if I 0 then a 0 else 1) * subProd (fun i => I i.succ) fun i => a i.succ := by
  simp [subProd, List.ofFn_succ]

theorem tailProd_zero : tailProd I a 0 = subProd (fun i => I i.succ) fun i => a i.succ := by
  simp [tailProd, subProd, List.ofFn_succ]

theorem tailProd_succ (j : Fin N) :
    tailProd I a j.succ = tailProd (fun i => I i.succ) (fun i => a i.succ) j := by
  simp [tailProd, subProd, List.ofFn_succ]

theorem twist_succ (j : Fin N) :
    twist I t a j.succ = twist (fun i => I i.succ) t (fun i => a i.succ) j := by
  simp only [twist, twistFactor, tailProd_succ]

end

/-- A twist move with `t` multiplies the product of all elements by the commutator of `t` and the
product of the elements with an index in `I`. -/
theorem prod_twist (I : Fin N → Prop) [DecidablePred I] (t : G) (a : Fin N → G) :
    (List.ofFn (twist I t a)).prod = ⁅t, subProd I a⁆ * (List.ofFn a).prod := by
  induction N with
  | zero => simp [subProd]
  | succ N ih =>
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons, subProd_succ]
    simp only [twist_succ]
    rw [ih, twist, twistFactor, tailProd_zero]
    by_cases h : I 0 <;> simp only [h, ite_true, ite_false] <;>
      simp only [commutatorElement_def] <;> group

/-- A twist move with an element that commutes with the product of the elements with an index in `I`
does not change the product of all elements. -/
theorem prod_twist_of_commute {I : Fin N → Prop} [DecidablePred I] {t : G} {a : Fin N → G}
    (h : Commute t (subProd I a)) : (List.ofFn (twist I t a)).prod = (List.ofFn a).prod := by
  rw [prod_twist, commutatorElement_eq_one_iff_commute.2 h, one_mul]

section Map

variable {H : Type*} [Group H] (q : H →* G) (I : Fin N → Prop) [DecidablePred I]

theorem map_subProd (a : Fin N → H) : q (subProd I a) = subProd I fun i => q (a i) := by
  simp only [subProd, map_list_prod, List.map_ofFn]
  congr 2
  ext i
  by_cases h : I i <;> simp [h]

theorem map_twistFactor (t : H) (a : Fin N → H) (j : Fin N) :
    q (twistFactor I t a j) = twistFactor I (q t) (fun i => q (a i)) j := by
  by_cases h : I j <;> simp [twistFactor, h, map_commutatorElement, tailProd, map_subProd]

end Map

/-! ### Central extensions -/

section Central

variable {E : Type*} [Group E] {q : E →* G}

/-- Let `q : E → G` be surjective with a central kernel. Conjugation by a lift of an element of
`G` is an automorphism of `E` that does not depend on the lift. -/
noncomputable def centralConj (hq : Function.Surjective q) (hZ : q.ker ≤ Subgroup.center E) :
    G →* MulAut E :=
  q.liftOfSurjective hq ⟨MulAut.conj, fun e he => by
    have h := Subgroup.mem_center_iff.1 (hZ he)
    rw [MonoidHom.mem_ker]
    ext f
    simp [← h f]⟩

variable (hq : Function.Surjective q) (hZ : q.ker ≤ Subgroup.center E)

theorem centralConj_apply (e f : E) : centralConj hq hZ (q e) f = e * f * e⁻¹ := by
  have h := q.liftOfRightInverse_comp_apply (Function.surjInv hq) (Function.rightInverse_surjInv hq)
    ⟨MulAut.conj, fun e he => by
      have h := Subgroup.mem_center_iff.1 (hZ he)
      rw [MonoidHom.mem_ker]
      ext f
      simp [← h f]⟩ e
  exact congrArg (fun φ : MulAut E => φ f) h

theorem map_centralConj (g : G) (f : E) : q (centralConj hq hZ g f) = g * q f * g⁻¹ := by
  obtain ⟨e, rfl⟩ := hq g
  rw [centralConj_apply]
  simp

/-- The product of the lifts `x̂ᵢ b̂ᵢ x̂ᵢ⁻¹` of the elements `xᵢ bᵢ xᵢ⁻¹`. -/
noncomputable def liftProd (b : Fin N → E) (x : Fin N → G) : E :=
  (List.ofFn fun i => centralConj hq hZ (x i) (b i)).prod

/-- The twist move `(I, t)` in the coordinates `x`: the elements are `aᵢ = xᵢ bᵢ xᵢ⁻¹`. -/
def twistMove (I : Fin N → Prop) [DecidablePred I] (t : G) (b x : Fin N → G) (j : Fin N) : G :=
  twistFactor I t (fun i => x i * b i * (x i)⁻¹) j * x j

theorem map_twistMove {H : Type*} [Group H] (f : G →* H) (I : Fin N → Prop) [DecidablePred I]
    (t : G) (b x : Fin N → G) (j : Fin N) :
    f (twistMove I t b x j) = twistMove I (f t) (fun i => f (b i)) (fun i => f (x i)) j := by
  simp only [twistMove, map_mul, map_twistFactor, map_inv]

theorem conj_twistMove (I : Fin N → Prop) [DecidablePred I] (t : G) (b x : Fin N → G) (j : Fin N) :
    twistMove I t b x j * b j * (twistMove I t b x j)⁻¹ =
      twist I t (fun i => x i * b i * (x i)⁻¹) j := by
  simp only [twistMove, twist, mul_inv_rev, mul_assoc]

/-- A twist move with an element that commutes with the product of the `xᵢ bᵢ xᵢ⁻¹`, `i ∈ I`, does
not change the product of all `xᵢ bᵢ xᵢ⁻¹`. -/
theorem prod_conj_twistMove {I : Fin N → Prop} [DecidablePred I] {t : G} {b x : Fin N → G}
    (h : Commute t (subProd I fun i => x i * b i * (x i)⁻¹)) :
    (List.ofFn fun j => twistMove I t b x j * b j * (twistMove I t b x j)⁻¹).prod =
      (List.ofFn fun j => x j * b j * (x j)⁻¹).prod := by
  simp only [conj_twistMove]
  exact prod_twist_of_commute h

theorem map_liftProd (b : Fin N → E) (x : Fin N → G) :
    q (liftProd hq hZ b x) = (List.ofFn fun i => x i * q (b i) * (x i)⁻¹).prod := by
  simp only [liftProd, map_list_prod, List.map_ofFn]
  congr 2
  ext i
  exact map_centralConj hq hZ _ _

/-- **Twist moves do not change the lift.** Let `p` be the product of the elements
`xᵢ q(b̂ᵢ) xᵢ⁻¹`, `i ∈ I`, and suppose that lifts of `t` and `p` to `E` commute. Then the twist
move `(I, t)` does not change the product of the canonical lifts. -/
theorem liftProd_twistMove {I : Fin N → Prop} [DecidablePred I] {t : G} {b : Fin N → E}
    {x : Fin N → G}
    (h : ∀ e f : E, q e = t → q f = subProd I (fun i => x i * q (b i) * (x i)⁻¹) →
      Commute e f) :
    liftProd hq hZ b (twistMove I t (fun i => q (b i)) x) = liftProd hq hZ b x := by
  obtain ⟨e, rfl⟩ := hq t
  let a : Fin N → E := fun i => centralConj hq hZ (x i) (b i)
  have ha : ∀ i, q (a i) = x i * q (b i) * (x i)⁻¹ := fun i => map_centralConj hq hZ _ _
  have hc : Commute e (subProd I a) := h _ _ rfl (by rw [map_subProd]; simp only [ha])
  rw [liftProd, liftProd, ← prod_twist_of_commute hc]
  congr 2
  ext j
  have h₁ : twistFactor I (q e) (fun i => x i * q (b i) * (x i)⁻¹) j =
      q (twistFactor I e a j) := by
    rw [map_twistFactor]
    simp only [ha]
  rw [twistMove, h₁, map_mul, MulAut.mul_apply, centralConj_apply]
  rfl

end Central

end P0109.Twist
