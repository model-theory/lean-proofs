module

public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Algebra.Ring.Action.Group
public import Mathlib.Algebra.Ring.Aut
public import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# P0086: groups of automorphisms with finite orbits

Let `G` be a group of automorphisms of a field `A`. We say that an automorphism `κ` is a *limit* of
`G` (`P0086.IsLimitOf`) if on every finite set it agrees with an element of `G`. If the orbits of
`G` are finite, then these limits have the properties that one knows from Galois theory. We prove
them without separability and without topologies.

## Main results

* `P0086.exists_mem_forall_apply_eq`: *density*. A homomorphism `θ` that fixes the fixed points of
  `G` agrees with an element of `G` on every finite tuple with a finite orbit.
* `P0086.exists_isLimitOf`: *compactness*. If a map `θ` agrees with elements of `G` on all finite
  subsets of `S`, then there is a limit of `G` that agrees with `θ` on `S`.
-/

@[expose] public section

open MulAction Filter

namespace P0086

variable {A : Type*} [Field A] {G : Subgroup (RingAut A)}

/-- An automorphism `κ` is a *limit* of the group `G` if on every finite set it agrees with an
element of `G`. -/
def IsLimitOf (G : Subgroup (RingAut A)) (κ : RingAut A) : Prop :=
  ∀ X : Set A, X.Finite → ∃ g ∈ G, ∀ y ∈ X, g y = κ y

theorem isLimitOf_of_mem {g : RingAut A} (hg : g ∈ G) : IsLimitOf G g := fun _ _ =>
  ⟨g, hg, fun _ _ => rfl⟩

theorem IsLimitOf.exists_apply_eq {κ : RingAut A} (h : IsLimitOf G κ) (y : A) :
    ∃ g ∈ G, g y = κ y := by
  obtain ⟨g, hg, hy⟩ := h {y} (Set.finite_singleton y)
  exact ⟨g, hg, hy y rfl⟩

theorem IsLimitOf.apply_eq_self {κ : RingAut A} (h : IsLimitOf G κ) {y : A}
    (hy : ∀ g ∈ G, g y = y) : κ y = y := by
  obtain ⟨g, hg, hgy⟩ := h.exists_apply_eq y
  rw [← hgy, hy g hg]

/-! ### Density -/

/-- **Density.** Let `G` be a group of automorphisms of the field `A` that maps the subfield `S` to
itself, and let `θ` be an endomorphism of `A` that fixes all elements of `S` that are fixed by `G`.
Let `x` be a finite tuple in `S` whose orbit is finite. Then `θ` agrees with an element of `G` on
the entries of `x`. -/
theorem exists_mem_forall_apply_eq {S : Subfield A} (hS : ∀ g ∈ G, ∀ y ∈ S, g y ∈ S)
    {θ : A →+* A} (hθ : ∀ y ∈ S, (∀ g ∈ G, g y = y) → θ y = y) {κ : Type*} [Finite κ] {x : κ → A}
    (hxS : ∀ i, x i ∈ S) (hx : (orbit G x).Finite) : ∃ g ∈ G, ∀ i, g (x i) = θ (x i) := by
  classical
  have := Fintype.ofFinite κ
  -- the linear form with the coefficients `y i`
  let E {R : Type _} [CommRing R] (y : κ → R) : MvPolynomial κ R :=
    ∑ i, MvPolynomial.C (y i) * MvPolynomial.X i
  have hE {R R' : Type _} [CommRing R] [CommRing R'] (φ : R →+* R') (y : κ → R) :
      MvPolynomial.map φ (E y) = E (φ ∘ y) := by simp [E]
  have hcoeff (y : κ → A) (i : κ) : (E y).coeff (Finsupp.single i 1) = y i := by
    rw [show (E y).coeff (Finsupp.single i 1) = ∑ j, y j * if j = i then 1 else 0 by
      simp [E, MvPolynomial.coeff_X, Finsupp.single_left_inj]]
    simp
  have hinj : Function.Injective (E : (κ → A) → MvPolynomial κ A) := fun y z h => funext fun i => by
    rw [← hcoeff y, h, hcoeff]
  -- the product of the linear polynomials for the elements of the orbit
  let P : Polynomial (MvPolynomial κ A) :=
    ∏ y ∈ hx.toFinset, (Polynomial.X - Polynomial.C (E y))
  have hmem {y : κ → A} (hy : y ∈ hx.toFinset) : ∃ g ∈ G, ∀ i, g (x i) = y i := by
    obtain ⟨g, rfl⟩ := hx.mem_toFinset.1 hy
    exact ⟨g, g.2, fun i => rfl⟩
  have hPG (g : RingAut A) (hg : g ∈ G) : P.map (MvPolynomial.map (g : A →+* A)) = P := by
    rw [Polynomial.map_prod]
    refine Finset.prod_nbij (fun y => (⟨g, hg⟩ : G) • y) (fun y hy => ?_)
      (MulAction.injective _).injOn (fun y hy => ?_) fun y hy => ?_
    · exact hx.mem_toFinset.2 (mem_orbit_of_mem_orbit _ (hx.mem_toFinset.1 hy))
    · exact ⟨(⟨g, hg⟩ : G)⁻¹ • y, hx.mem_toFinset.2 (mem_orbit_of_mem_orbit _
        (hx.mem_toFinset.1 hy)), smul_inv_smul _ _⟩
    · rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      congr 2
      exact hE _ _
  have hPS : ∃ Q : Polynomial (MvPolynomial κ S), Q.map (MvPolynomial.map S.subtype) = P := by
    have hyS (y : hx.toFinset) (i : κ) : (y : κ → A) i ∈ S := by
      obtain ⟨g, hg, hgy⟩ := hmem y.2
      exact hgy i ▸ hS g hg _ (hxS i)
    refine ⟨∏ y ∈ hx.toFinset.attach,
      (Polynomial.X - Polynomial.C (E fun i => (⟨(y : κ → A) i, hyS y i⟩ : S))), ?_⟩
    change _ = ∏ y ∈ hx.toFinset, (Polynomial.X - Polynomial.C (E y))
    rw [Polynomial.map_prod, ← Finset.prod_attach hx.toFinset]
    refine Finset.prod_congr rfl fun y _ => ?_
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    congr 2
    exact hE _ _
  have hPθ : P.map (MvPolynomial.map θ) = P := by
    ext i m
    rw [Polynomial.coeff_map, MvPolynomial.coeff_map]
    refine hθ _ ?_ fun g hg => ?_
    · obtain ⟨Q, hQ⟩ := hPS
      rw [← hQ]
      simp [Polynomial.coeff_map, MvPolynomial.coeff_map]
    · have h := congrArg (fun Q => (Q.coeff i).coeff m) (hPG g hg)
      simpa [Polynomial.coeff_map, MvPolynomial.coeff_map] using h
  have h0 : P.eval (E x) = 0 := by
    rw [Polynomial.eval_prod]
    refine Finset.prod_eq_zero (hx.mem_toFinset.2 (mem_orbit_self x)) ?_
    simp
  have h1 : P.eval (E (θ ∘ x)) = 0 := by
    have h2 := congrArg (MvPolynomial.map θ) h0
    rwa [map_zero, ← Polynomial.eval_map_apply, hPθ, hE] at h2
  rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h1
  obtain ⟨y, hy, hy0⟩ := h1
  rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hy0
  obtain ⟨g, hg, hgy⟩ := hmem hy
  exact ⟨g, hg, fun i => (hgy i).trans (congrFun (hinj hy0) i).symm⟩

/-! ### Compactness -/

/-- **Compactness.** Let `G` be a group of automorphisms of the field `A` with finite orbits. If the
map `θ` agrees with elements of `G` on all finite subsets of `S`, then there is a limit of `G` that
agrees with `θ` on `S`. -/
theorem exists_isLimitOf (hfin : ∀ y : A, (orbit G y).Finite) {S : Set A} {θ : A → A}
    (h : ∀ X : Set A, X.Finite → X ⊆ S → ∃ g ∈ G, ∀ y ∈ X, g y = θ y) :
    ∃ κ : RingAut A, IsLimitOf G κ ∧ ∀ y ∈ S, κ y = θ y := by
  classical
  have h' (X : Finset A) : ∃ g ∈ G, ∀ y ∈ X, y ∈ S → g y = θ y := by
    obtain ⟨g, hg, hgX⟩ := h (X ∩ S) (X.finite_toSet.inter_of_left S) Set.inter_subset_right
    exact ⟨g, hg, fun y hy hyS => hgX y ⟨hy, hyS⟩⟩
  choose g hgG hg using h'
  let D : Ultrafilter (Finset A) := Ultrafilter.of atTop
  have hD (y : A) : ∀ᶠ X : Finset A in (D : Filter (Finset A)), y ∈ X :=
    Ultrafilter.of_le atTop ((eventually_ge_atTop {y}).mono fun X hX =>
      Finset.singleton_subset_iff.1 hX)
  have hlim (g' : Finset A → RingAut A) (hg' : ∀ X, g' X ∈ G) (y : A) :
      ∃ z, ∀ᶠ X in (D : Filter (Finset A)), g' X y = z := by
    have h1 : ∀ᶠ X in (D : Filter (Finset A)), ∃ z ∈ orbit G y, g' X y = z :=
      .of_forall fun X => ⟨_, ⟨⟨g' X, hg' X⟩, rfl⟩, rfl⟩
    obtain ⟨z, -, hz⟩ := (Ultrafilter.eventually_exists_mem_iff (hfin y)).1 h1
    exact ⟨z, hz⟩
  choose κ hκ using hlim g hgG
  choose κ' hκ' using hlim (fun X => (g X)⁻¹) fun X => G.inv_mem (hgG X)
  refine ⟨{ toFun := κ, invFun := κ', left_inv := fun y => ?_, right_inv := fun y => ?_,
            map_mul' := fun y z => ?_, map_add' := fun y z => ?_ }, fun X hX => ?_, fun y hy => ?_⟩
  · obtain ⟨X, h1, h2⟩ := ((hκ y).and (hκ' (κ y))).exists
    rw [← h2, ← h1]
    exact (g X).symm_apply_apply y
  · obtain ⟨X, h1, h2⟩ := ((hκ' y).and (hκ (κ' y))).exists
    rw [← h2, ← h1]
    exact (g X).apply_symm_apply y
  · obtain ⟨X, h1, h2, h3⟩ := ((hκ (y * z)).and ((hκ y).and (hκ z))).exists
    rw [← h1, ← h2, ← h3, map_mul]
  · obtain ⟨X, h1, h2, h3⟩ := ((hκ (y + z)).and ((hκ y).and (hκ z))).exists
    rw [← h1, ← h2, ← h3, map_add]
  · obtain ⟨Y, hY⟩ := ((eventually_all_finite hX).2 fun y _ => hκ y).exists
    exact ⟨g Y, hgG Y, hY⟩
  · obtain ⟨X, h1, h2⟩ := ((hκ y).and (hD y)).exists
    exact h1.symm.trans (hg X y h2 hy)

end P0086
