module

public import Formalized.P0102.V4.Plucker
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Pi

/-!
# The Plücker height of a subspace

Let `K` be a globally valued field and `U` a subspace of a coordinate space `K ^ ι`, of dimension
`r`. The Plücker height of `U` is the height of the tuple of all minors of size `r` of a matrix
whose columns are a basis of `U`. It does not depend on the basis: if two matrices have independent
columns with the same span, then one is the other times an invertible matrix `C`, and all minors
are multiplied by `det C`. For `U = 0` there is one minor, the empty determinant, and the height
is `0`.

* `P0102.GVFHeight.subHeight U`: the Plücker height of `U`, defined with one basis.
* `P0102.GVFHeight.plucker_eq_of_span_le`: it does not depend on the basis.
* `P0102.GVFHeight.subHeight_eq_plucker`: it is the Plücker height of every matrix whose columns
  are a basis of `U`.
* `P0102.GVFHeight.subHeight_nonneg`: it is not negative.
* `P0102.GVFHeight.subHeight_map_of_injective`: for an injective linear map `f`, the images of a
  basis of `U` give the Plücker height of `f(U)`.
* `P0102.GVFHeight.subHeight_map_funLeft_of_surjective`: it does not change if coordinates are
  repeated.
* `P0102.GVFHeight.subHeight_map_mulRight`: the space of the tuples `(c i * v j)` for `c` in `U`
  and a fixed tuple `v` has the height `h(U) + r h(v)`. A minor of its basis matrix is a minor of
  the basis matrix of `U` times a product of `r` entries of `v`.
-/

@[expose] public section

universe w

namespace P0102

/-- The linear map that sends a tuple `c` to the tuple of all products `c i * v j`. -/
def mulRight {K : Type*} [CommSemiring K] {ι κ : Type*} (v : κ → K) :
    (ι → K) →ₗ[K] (ι × κ → K) where
  toFun c p := c p.1 * v p.2
  map_add' c c' := funext fun p => add_mul (c p.1) (c' p.1) (v p.2)
  map_smul' a c := funext fun p => mul_assoc a (c p.1) (v p.2)

/-- The map `mulRight v` is injective for `v ≠ 0`. -/
theorem mulRight_injective {K : Type*} [Field K] {ι κ : Type*} {v : κ → K} (hv : v ≠ 0) :
    Function.Injective (mulRight v : (ι → K) →ₗ[K] (ι × κ → K)) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
  exact fun c c' h => funext fun i => mul_right_cancel₀ hj (congrFun h (i, j))

namespace GVFHeight

variable {e : ℝ} {K : Type w} [Field K] (H : GVFHeight e K) {ι κ : Type*} [Finite ι] [Finite κ]

/-- The Plücker height of a subspace of a coordinate space: the height of the tuple of the
maximal minors of a matrix whose columns are a basis of the subspace. -/
noncomputable def subHeight (U : Submodule K (ι → K)) : ℝ :=
  H.plucker (Matrix.of fun i (j : Fin (Module.finrank K U)) => (Module.finBasis K U j : ι → K) i)

/-- Let `Y` and `Y'` have the same number of columns, and let the columns of `Y'` be linearly
independent. If they are in the span of the columns of `Y`, then `Y` and `Y'` have the same
Plücker height. -/
theorem plucker_eq_of_span_le {r : ℕ} {Y Y' : Matrix ι (Fin r) K}
    (hY' : LinearIndependent K Y'.col)
    (h : Submodule.span K (Set.range Y'.col) ≤ Submodule.span K (Set.range Y.col)) :
    H.plucker Y' = H.plucker Y := by
  choose c hc using fun j => (Submodule.mem_span_range_iff_exists_fun K).1
    (h (Submodule.subset_span (Set.mem_range_self j)))
  obtain rfl : Y' = Y * (Matrix.of c).transpose := by
    ext i j
    have := congrFun (hc j) i
    simpa [Matrix.mul_apply, mul_comm] using this.symm
  refine H.plucker_mul Y fun h0 => minors_ne_zero hY' (funext fun f => ?_)
  have h1 : (Y * (Matrix.of c).transpose).submatrix f id =
      Y.submatrix f id * (Matrix.of c).transpose := rfl
  rw [minors, h1, Matrix.det_mul, h0, mul_zero, Pi.zero_apply]

/-- The Plücker height of a subspace is the Plücker height of every matrix whose columns are a
basis of the subspace. -/
theorem subHeight_eq_plucker {r : ℕ} (Y : Matrix ι (Fin r) K) (hY : LinearIndependent K Y.col) :
    H.subHeight (Submodule.span K (Set.range Y.col)) = H.plucker Y := by
  have h (n : ℕ) (hn : n = r)
      (b : Module.Basis (Fin n) K (Submodule.span K (Set.range Y.col))) :
      H.plucker (Matrix.of fun i j => (b j : ι → K) i) = H.plucker Y := by
    subst hn
    refine H.plucker_eq_of_span_le (b.linearIndependent.map' _ (Submodule.ker_subtype _)) ?_
    exact Submodule.span_le.2 (Set.range_subset_iff.2 fun j => (b j).2)
  exact h _ (by rw [finrank_span_eq_card hY, Fintype.card_fin]) _

/-- The matrix of the basis in the definition of the Plücker height has independent columns. -/
theorem linearIndependent_col_finBasis (U : Submodule K (ι → K)) : LinearIndependent K
    (Matrix.of fun i (j : Fin (Module.finrank K U)) => (Module.finBasis K U j : ι → K) i).col :=
  (Module.finBasis K U).linearIndependent.map' _ (Submodule.ker_subtype _)

/-- The Plücker height of a subspace is not negative. -/
theorem subHeight_nonneg (U : Submodule K (ι → K)) : 0 ≤ H.subHeight U :=
  H.height_nonneg (minors_ne_zero (linearIndependent_col_finBasis U))

/-- The Plücker height of the zero space is `0`. -/
theorem subHeight_bot : H.subHeight (⊥ : Submodule K (ι → K)) = 0 := by
  have h := H.subHeight_eq_plucker (0 : Matrix ι (Fin 0) K) linearIndependent_empty_type
  rw [Set.range_eq_empty, Submodule.span_empty] at h
  rw [h]
  exact H.height_of_unique (by simp [minors])

/-- The Plücker height of the image of `U` under an injective linear map `f`: the images of a
basis of `U` are a basis of the image. -/
theorem subHeight_map_of_injective {f : (ι → K) →ₗ[K] (κ → K)} (hf : Function.Injective f)
    (U : Submodule K (ι → K)) : H.subHeight (U.map f) =
      H.plucker (Matrix.of fun i (j : Fin (Module.finrank K U)) =>
        f (Module.finBasis K U j) i) := by
  have h1 : LinearIndependent K (Matrix.of fun i (j : Fin (Module.finrank K U)) =>
      f (Module.finBasis K U j) i).col :=
    (linearIndependent_col_finBasis U).map' f (LinearMap.ker_eq_bot.2 hf)
  have h2 := congrArg (Submodule.map (f ∘ₗ U.subtype)) (Module.finBasis K U).span_eq
  rw [Submodule.map_span, ← Set.range_comp, Submodule.map_comp, Submodule.map_top,
    Submodule.range_subtype] at h2
  rw [← H.subHeight_eq_plucker _ h1, ← h2]
  rfl

/-- The Plücker height does not change if coordinates are repeated. -/
theorem subHeight_map_funLeft_of_surjective {g : κ → ι} (hg : Function.Surjective g)
    (U : Submodule K (ι → K)) :
    H.subHeight (U.map (LinearMap.funLeft K K g)) = H.subHeight U := by
  rw [H.subHeight_map_of_injective (LinearMap.funLeft_injective_of_surjective K K g hg)]
  exact H.height_comp_of_surjective hg.comp_left
    (minors (Matrix.of fun i (j : Fin (Module.finrank K U)) =>
      (Module.finBasis K U j : ι → K) i))

/-- The space of the tuples `(c i * v j)` for `c` in `U` has the Plücker height
`h(U) + dim U * h(v)`. -/
theorem subHeight_map_mulRight (U : Submodule K (ι → K)) {v : κ → K} (hv : v ≠ 0) :
    H.subHeight (U.map (mulRight v)) = H.subHeight U + Module.finrank K U * H.height v := by
  have h1 : (fun q : Fin (Module.finrank K U) → κ => ∏ t, v (q t)) ≠ 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
    exact Function.ne_iff.2 ⟨fun _ => j, Finset.prod_ne_zero_iff.2 fun _ _ => hj⟩
  rw [H.subHeight_map_of_injective (mulRight_injective hv), ← H.height_prod_pi hv, subHeight,
    plucker, plucker, ← H.height_prod (minors_ne_zero (linearIndependent_col_finBasis U)) h1,
    ← H.height_comp_equiv (Equiv.arrowProdEquivProdArrow (Fin _) (fun _ => ι) fun _ => κ)]
  congr 1
  funext f
  simp only [minors, Function.comp_apply]
  rw [mul_comm, ← Matrix.det_mul_column]
  congr 1
  ext i j
  exact mul_comm _ _

end GVFHeight

end P0102
