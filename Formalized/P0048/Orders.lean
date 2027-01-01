module

public import Formalized.P0048.ElementaryExtension
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import TauCeti.Algebra.Order.Ring.Ordering.Space
import Formalized.P0048.OrderedAmalgam
import Formalized.P0048.Transfer
import Mathlib.Algebra.MvPolynomial.CommRing
import PaperLib.FieldTheory.IsRealClosed.Ultraproduct
import TauCeti.Algebra.Order.Ring.Ordering.RealClosure

/-!
# P0048: orders of bounded fields

Let `d i` be finitely many nonzero elements of a field `K` such that every element of `K` becomes a
square if it is multiplied by one of them. Then an order of `K` is determined by the elements `d i`
that are positive, so `K` has only finitely many orders. The same elements have this property in
every elementary extension `U` of `K`. Hence restriction is a bijection between the orders of `U`
and the orders of `K`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Ring Filter TauCeti

universe u

namespace P0048

/-- If `x * d` is a square, then `x` and `d` have the same sign for all orders. -/
theorem mem_cone_iff_of_isSquare {K : Type*} [Field K] (P : OrderingSpace K) {x d : K} (hx : x ≠ 0)
    (hd : d ≠ 0) (h : IsSquare (x * d)) : x ∈ P.cone ↔ d ∈ P.cone := by
  have key : ∀ {a b : K}, a ≠ 0 → IsSquare (a * b) → a ∈ P.cone → b ∈ P.cone := by
    rintro a b ha ⟨w, hw⟩ haP
    have hsq : (w / a) * (w / a) ∈ P.cone :=
      P.isPreordering.sumSq_le (Subsemiring.mem_sumSq.2 (IsSumSq.mul_self _))
    have h₁ : b = a * ((w / a) * (w / a)) := by
      field_simp
      rw [pow_two, ← hw]
      ring
    exact h₁ ▸ mul_mem haP hsq
  exact ⟨key hx h, key hd (by rwa [mul_comm])⟩

/-- The elements `d i` represent all classes of nonzero elements modulo squares. -/
structure IsSquareClasses {K : Type*} [Field K] {r : ℕ} (d : Fin r → K) : Prop where
  /-- The representatives are not zero. -/
  ne_zero : ∀ i, d i ≠ 0
  /-- Every element belongs to one of the classes. -/
  exists_isSquare : ∀ x, ∃ i, IsSquare (x * d i)

/-- An order is determined by the signs of the representatives. -/
theorem IsSquareClasses.eq_of_forall_mem_iff {K : Type*} [Field K] {r : ℕ} {d : Fin r → K}
    (hd : IsSquareClasses d) {P Q : OrderingSpace K} (h : ∀ i, d i ∈ P.cone ↔ d i ∈ Q.cone) :
    P = Q := by
  refine OrderingSpace.eq_of_cone_le fun x hx => ?_
  rcases eq_or_ne x 0 with rfl | hx0
  · exact zero_mem _
  obtain ⟨i, hi⟩ := hd.exists_isSquare x
  exact (mem_cone_iff_of_isSquare Q hx0 (hd.ne_zero i) hi).2
    ((h i).1 ((mem_cone_iff_of_isSquare P hx0 (hd.ne_zero i) hi).1 hx))

/-- There are finitely many orders if there are finitely many square classes. -/
theorem IsSquareClasses.finite_orderingSpace {K : Type*} [Field K] {r : ℕ} {d : Fin r → K}
    (hd : IsSquareClasses d) : Finite (OrderingSpace K) :=
  Finite.of_injective (fun P : OrderingSpace K => {i | d i ∈ P.cone}) fun _ _ h =>
    hd.eq_of_forall_mem_iff fun i => Set.ext_iff.1 h i

/-- The elements that are positive for an order `P` are those in the class of a positive
representative. -/
theorem IsSquareClasses.mem_cone_iff {K : Type*} [Field K] {r : ℕ} {d : Fin r → K}
    (hd : IsSquareClasses d) (P : OrderingSpace K) (x : K) :
    x ∈ P.cone ↔ ∃ i, d i ∈ P.cone ∧ IsSquare (x * d i) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · obtain ⟨i, hi⟩ := hd.exists_isSquare 1
    refine iff_of_true (zero_mem _) ⟨i, ?_, by rw [zero_mul]; exact IsSquare.zero⟩
    exact (mem_cone_iff_of_isSquare P one_ne_zero (hd.ne_zero i) hi).1 (one_mem _)
  · constructor
    · intro hx
      obtain ⟨i, hi⟩ := hd.exists_isSquare x
      exact ⟨i, (mem_cone_iff_of_isSquare P hx0 (hd.ne_zero i) hi).1 hx, hi⟩
    · rintro ⟨i, hi, hi'⟩
      exact (mem_cone_iff_of_isSquare P hx0 (hd.ne_zero i) hi').2 hi

variable {K U : Type u} [Field K] [Field U] [Algebra K U]

/-- The representatives stay representatives in elementary extensions. -/
theorem IsSquareClasses.map (h : IsElementaryExtension K U) {r : ℕ} {d : Fin r → K}
    (hd : IsSquareClasses d) : IsSquareClasses fun i => algebraMap K U (d i) := by
  refine ⟨fun i => (map_ne_zero _).2 (hd.ne_zero i), fun x => ?_⟩
  obtain ⟨_, _, j, hj⟩ := h
  obtain ⟨y, hy⟩ := forall_exists_solution (γ := Unit) (β := Unit) (T := Unit) j (algebraMap K U) hj
    (fun _ => ∏ i, (MvPolynomial.X (Sum.inl ()) * MvPolynomial.C (d i) -
      MvPolynomial.X (Sum.inr ()) * MvPolynomial.X (Sum.inr ()))) (fun x => by
        obtain ⟨i, w, hw⟩ := hd.exists_isSquare (x ())
        refine ⟨fun _ => w, fun _ => ?_⟩
        rw [map_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hw])) fun _ => x
  have := hy ()
  rw [MvPolynomial.eval₂_prod] at this
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 this
  refine ⟨i, y (), ?_⟩
  simpa [sub_eq_zero, MvPolynomial.eval₂_sub] using hi

/-- **Extension of orders.** Every order of `K` extends to every elementary extension of `K`. -/
theorem IsElementaryExtension.exists_comap_eq (h : IsElementaryExtension K U)
    (P : OrderingSpace K) : ∃ Q : OrderingSpace U, OrderingSpace.comap (algebraMap K U) Q = P := by
  obtain ⟨_, _, j, hj⟩ := h
  obtain ⟨ι, D, v, f, -, hf, -⟩ := exists_ultrapower j
  obtain ⟨R, _, _, hR⟩ := OrderingSpace.exists_isRealClosure P
  have := hR.isRealClosed
  let g : U →+* (D : Filter ι).Germ R := (germMap (D : Filter ι) (algebraMap K R)).comp f
  have hg : g.comp (algebraMap K U) = (germConst (D : Filter ι) R).comp (algebraMap K R) := by
    ext a
    change germMap _ _ (f (algebraMap K U a)) = _
    rw [hj, hf]
    rfl
  refine ⟨OrderingSpace.comap g default, ?_⟩
  rw [← OrderingSpace.comap_comp_apply, hg, OrderingSpace.comap_comp_apply]
  exact hR.comap_eq _

/-- **Orders of models.** Let `M ⊆ M'` be elementary extensions of `K`, and let `K` have only
finitely many square classes. Then every order of `M` extends to `M'`. -/
theorem IsSquareClasses.exists_comap_eq {r : ℕ} {d : Fin r → K} (hd : IsSquareClasses d)
    {M M' : Type u} [Field M] [Field M'] [Algebra K M] [Algebra K M'] [Algebra M M']
    [IsScalarTower K M M'] (hM : IsElementaryExtension K M) (hM' : IsElementaryExtension K M')
    (P : OrderingSpace M) :
    ∃ Q : OrderingSpace M', OrderingSpace.comap (algebraMap M M') Q = P := by
  obtain ⟨Q, hQ⟩ := hM'.exists_comap_eq (OrderingSpace.comap (algebraMap K M) P)
  refine ⟨Q, (hd.map hM).eq_of_forall_mem_iff fun i => ?_⟩
  rw [OrderingSpace.mem_comap_cone, ← IsScalarTower.algebraMap_apply,
    ← OrderingSpace.mem_comap_cone, hQ, OrderingSpace.mem_comap_cone]

/-- If an order of a field `R` extends to an extension `M'` of a subfield `M`, then `M'` embeds into
a real closed field in which the elements of `M` that are squares in `R` are squares. -/
theorem exists_realClosed_of_comap_eq {M M' R : Type u} [Field M] [Field M'] [Field R]
    [Algebra M M'] [Algebra M R] [IsRealClosed R] {Q : OrderingSpace M'}
    (hQ : OrderingSpace.comap (algebraMap M M') Q = OrderingSpace.comap (algebraMap M R) default) :
    ∃ (V : Type u) (_ : Field V) (_ : IsRealClosed V) (ε : M' →+* V),
      ∀ x : M, IsSquare (algebraMap M R x) → IsSquare (ε (algebraMap M M' x)) := by
  obtain ⟨V, _, _, hV⟩ := OrderingSpace.exists_isRealClosure Q
  refine ⟨V, inferInstance, hV.isRealClosed, algebraMap M' V, fun x hx => ?_⟩
  refine hV.mem_cone_iff.1 (OrderingSpace.mem_comap_cone.1 ?_)
  rw [hQ]
  exact OrderingSpace.mem_comap_cone.2 ((OrderingSpace.mem_cone_iff_isSquare _).2 hx)

end P0048
