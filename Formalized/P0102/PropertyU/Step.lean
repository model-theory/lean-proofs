module

public import Formalized.P0102.PropertyU.Subspace
public import Formalized.P0102.PropertyU.CauchyBinet

/-!
# The Plücker heights of the kernel and of the image of a matrix on a subspace

Let `U` be a subspace of `K ^ ι` and `Θ` a matrix whose rows are lists of at most `c` roots of
unity (`P0102.IsListRow`). Then

`h(U ∩ ker Θ) + h(Θ U) ≤ h(U) + ρ log c * dim (Θ U)`

for the Plücker heights. Proof: take a basis of `U` that begins with a basis of `U ∩ ker Θ`, and
let `E` be the matrix of its columns. Put the identity matrix above `Θ`. In the product of this
matrix with `E`, the rows of `Θ` vanish on the first columns. So a minor with `dim (U ∩ ker Θ)`
rows from the identity and `dim (Θ U)` rows from `Θ` is the product of a minor of a basis of
`U ∩ ker Θ` and a minor of a basis of `Θ U`. By `P0102.GVFHeight.height_minors_mul_le` the family
of these products has height at most `h(U) + ρ log (c ^ dim (Θ U))`, and its height is the sum of
the two Plücker heights.

* `P0102.exists_basis_ker_map`: a basis of `U` that begins with a basis of the kernel of a linear
  map on `U`, such that the images of the other elements are a basis of the image of `U`.
* `P0102.isListRow_fromRows_one`: the rows of the matrix with the identity above `Θ` are lists of
  the same entries and of the entry `1`.
* `P0102.minors_fromRows_one_mul`: the minors of the product as products of two minors.
* `P0102.GVFHeight.height_eq_zero_of_forall_pow_eq_one`: a tuple of roots of unity has height `0`.
* `P0102.GVFHeight.subHeight_ker_add_subHeight_map_le`: the inequality.
* `P0102.GVFHeight.subHeight_map_funLeft_le`: the Plücker height does not grow under a
  projection to a set of coordinates.
-/

@[expose] public section

universe w

namespace P0102

/-! ### A basis adapted to the kernel -/

/-- A subspace `U` of finite dimension has a basis that begins with a basis `u₀` of the kernel of
`f` on `U`, and the images of its other elements `u₁` are a basis of `f(U)`. -/
theorem exists_basis_ker_map {K V V' : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup V'] [Module K V'] (f : V →ₗ[K] V') (U : Submodule K V) [FiniteDimensional K U] :
    ∃ (u₀ : Fin (Module.finrank K ↥(U ⊓ LinearMap.ker f)) → V)
      (u₁ : Fin (Module.finrank K (U.map f)) → V),
      (LinearIndependent K u₀ ∧ Submodule.span K (Set.range u₀) = U ⊓ LinearMap.ker f) ∧
      (LinearIndependent K (f ∘ u₁) ∧ Submodule.span K (Set.range (f ∘ u₁)) = U.map f) ∧
      LinearIndependent K (Sum.elim u₀ u₁) ∧
        Submodule.span K (Set.range (Sum.elim u₀ u₁)) = U := by
  have hfin : FiniteDimensional K ↥(U ⊓ LinearMap.ker f) :=
    Submodule.finiteDimensional_of_le inf_le_left
  let b₀ := Module.finBasis K ↥(U ⊓ LinearMap.ker f)
  let b₁ := Module.finBasis K (U.map f)
  choose u₁ hu₁ hfu₁ using fun j => Submodule.mem_map.1 (b₁ j).2
  have h1 : f ∘ u₁ = fun j => (b₁ j : V') := funext hfu₁
  have hs₀ : Submodule.span K (Set.range fun j => (b₀ j : V)) = U ⊓ LinearMap.ker f := by
    have := congrArg (Submodule.map (U ⊓ LinearMap.ker f).subtype) b₀.span_eq
    rwa [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype] at this
  have hs₁ : Submodule.span K (Set.range (f ∘ u₁)) = U.map f := by
    have := congrArg (Submodule.map (U.map f).subtype) b₁.span_eq
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype] at this
    rwa [h1]
  have hi₀ : LinearIndependent K fun j => (b₀ j : V) :=
    b₀.linearIndependent.map' _ (Submodule.ker_subtype _)
  have hi₁ : LinearIndependent K (f ∘ u₁) := by
    rw [h1]
    exact b₁.linearIndependent.map' _ (Submodule.ker_subtype _)
  refine ⟨fun j => b₀ j, u₁, ⟨hi₀, hs₀⟩, ⟨hi₁, hs₁⟩, ?_, ?_⟩
  · refine hi₀.sum_type (hi₁.of_comp f) ?_
    rw [hs₀]
    exact (Submodule.range_ker_disjoint hi₁).symm.mono_left inf_le_right
  · have hU : Submodule.span K (Set.range u₁) ≤ U :=
      Submodule.span_le.2 (Set.range_subset_iff.2 hu₁)
    have h2 : U.map f ≤ (Submodule.span K (Set.range u₁)).map f := by
      rw [Submodule.map_span, ← Set.range_comp, hs₁]
    rw [Set.Sum.elim_range, Submodule.span_union, hs₀]
    refine le_antisymm (sup_le inf_le_left hU) ?_
    calc U ≤ (Submodule.span K (Set.range u₁) ⊔ LinearMap.ker f) ⊓ U :=
          le_inf ((LinearMap.map_le_map_iff f).1 h2) le_rfl
      _ = U ⊓ LinearMap.ker f ⊔ Submodule.span K (Set.range u₁) := by
          rw [sup_inf_assoc_of_le _ hU, inf_comm, sup_comm]

/-! ### The matrix with the identity above `Θ` -/

/-- If the rows of `Θ` are lists of entries of `w`, then the rows of the matrix with the identity
above `Θ` are lists of entries of `w` with the additional entry `1`. A row of the identity has the
length `1`. -/
theorem isListRow_fromRows_one {K : Type*} [Semiring K] {ι τ ρ : Type*} [DecidableEq ι]
    {w : τ → K} {Θ : Matrix ρ ι K} {c : ℕ} (hΘ : ∀ i, IsListRow w c (Θ i)) (x : ι ⊕ ρ) :
    IsListRow (fun o : Option τ => o.elim 1 w) (Sum.elim (fun _ => 1) (fun _ => c) x)
      (Matrix.fromRows (1 : Matrix ι ι K) Θ x) := by
  rcases x with i | i
  · refine ⟨[(i, none)], le_rfl, fun j => ?_⟩
    by_cases h : i = j <;> simp [h]
  · obtain ⟨L, hL, hrow⟩ := hΘ i
    refine ⟨L.map (Prod.map id some), by simpa using hL, fun j => ?_⟩
    simp [hrow, List.filter_map, Function.comp_def]

/-- Let the matrix `E` consist of the columns of `E₀` and of `E₁`, with `Θ * E₀ = 0`. In the
product of `E` with the matrix that has the identity above `Θ`, a minor with `r₀` rows `f₀` of the
identity and `r₁` rows `f₁` of `Θ` is the product of the minor of `E₀` with the rows `f₀` and the
minor of `Θ * E₁` with the rows `f₁`. -/
theorem minors_fromRows_one_mul {K : Type*} [CommRing K] {ι ρ : Type*} [Fintype ι] [DecidableEq ι]
    {r₀ r₁ : ℕ} (Θ : Matrix ρ ι K) (E₀ : Matrix ι (Fin r₀) K) (E₁ : Matrix ι (Fin r₁) K)
    (h : Θ * E₀ = 0) (f₀ : Fin r₀ → ι) (f₁ : Fin r₁ → ρ) :
    minors (Matrix.fromRows (1 : Matrix ι ι K) Θ *
        (Matrix.fromCols E₀ E₁).submatrix id finSumFinEquiv.symm)
        (Sum.map f₀ f₁ ∘ finSumFinEquiv.symm) = minors E₀ f₀ * minors (Θ * E₁) f₁ := by
  have h1 : Matrix.fromRows (1 : Matrix ι ι K) Θ *
      (Matrix.fromCols E₀ E₁).submatrix id finSumFinEquiv.symm =
        (Matrix.fromBlocks E₀ E₁ 0 (Θ * E₁)).submatrix id finSumFinEquiv.symm := by
    have h2 : Matrix.fromRows (1 : Matrix ι ι K) Θ * Matrix.fromCols E₀ E₁ =
        Matrix.fromBlocks E₀ E₁ 0 (Θ * E₁) := by
      rw [Matrix.fromRows_mul_fromCols, Matrix.one_mul, Matrix.one_mul, h]
    rw [← h2]
    rfl
  have h3 : (Matrix.fromBlocks E₀ E₁ 0 (Θ * E₁)).submatrix (Sum.map f₀ f₁) id =
      Matrix.fromBlocks (E₀.submatrix f₀ id) (E₁.submatrix f₀ id) 0
        ((Θ * E₁).submatrix f₁ id) := by
    ext (i | i) (j | j) <;> rfl
  have h4 : ((Matrix.fromBlocks E₀ E₁ 0 (Θ * E₁)).submatrix id finSumFinEquiv.symm).submatrix
      (Sum.map f₀ f₁ ∘ finSumFinEquiv.symm) id =
        ((Matrix.fromBlocks E₀ E₁ 0 (Θ * E₁)).submatrix (Sum.map f₀ f₁) id).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm := rfl
  rw [minors, h1, h4, Matrix.det_submatrix_equiv_self, h3, Matrix.det_fromBlocks_zero₂₁]
  rfl

/-! ### The inequality -/

namespace GVFHeight

variable {e : ℝ} {K : Type w} [Field K] (H : GVFHeight e K)

/-- The height of a tuple of roots of unity is `0`. -/
theorem height_eq_zero_of_forall_pow_eq_one {τ : Type*} [Finite τ] [Nonempty τ] {w : τ → K}
    (hw : ∀ t, ∃ N : ℕ, 0 < N ∧ w t ^ N = 1) : H.height w = 0 := by
  have := Fintype.ofFinite τ
  choose N hN hwN using hw
  have h0 : w ≠ 0 := by
    obtain ⟨t⟩ := ‹Nonempty τ›
    intro h
    have := hwN t
    simp [h, (hN t).ne'] at this
  have h1 : (fun t => w t ^ ∏ s, N s) = 1 := funext fun t => by
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem N (Finset.mem_univ t)
    simp [hm, pow_mul, hwN]
  have h2 := H.height_pow h0 (∏ s, N s)
  rw [h1, height_one, eq_comm, mul_eq_zero, Nat.cast_eq_zero] at h2
  exact h2.resolve_left (Finset.prod_pos fun t _ => hN t).ne'

/-- For a matrix `Θ` whose rows are lists of at most `c` roots of unity and a subspace `U`:
`h(U ∩ ker Θ) + h(Θ U) ≤ h(U) + ρ log c * dim (Θ U)`. -/
theorem subHeight_ker_add_subHeight_map_le {ι τ ρ : Type*} [Fintype ι] [Finite τ] [Finite ρ]
    {w : τ → K} (hw : ∀ t, ∃ N : ℕ, 0 < N ∧ w t ^ N = 1) (U : Submodule K (ι → K))
    (Θ : Matrix ρ ι K) (c : ℕ) (hΘ : ∀ i, IsListRow w c (Θ i)) :
    H.subHeight (U ⊓ LinearMap.ker Θ.mulVecLin) + H.subHeight (U.map Θ.mulVecLin) ≤
      H.subHeight U + H.rho * Real.log c * Module.finrank K (U.map Θ.mulVecLin) := by
  classical
  -- the matrices of the two parts of the basis, and the matrix of the whole basis
  obtain ⟨u₀, u₁, ⟨hi₀, hs₀⟩, ⟨hi₁, hs₁⟩, hi, hs⟩ := exists_basis_ker_map Θ.mulVecLin U
  let E₀ := Matrix.of fun i j => u₀ j i
  let E₁ := Matrix.of fun i j => u₁ j i
  let E := (Matrix.fromCols E₀ E₁).submatrix id finSumFinEquiv.symm
  have hE : E.col = Sum.elim u₀ u₁ ∘ finSumFinEquiv.symm := by
    ext j i
    change Matrix.fromCols E₀ E₁ i (finSumFinEquiv.symm j) =
      Sum.elim u₀ u₁ (finSumFinEquiv.symm j) i
    rcases finSumFinEquiv.symm j with j | j <;> rfl
  have hiE : LinearIndependent K E.col := by
    rw [hE]
    exact hi.comp _ finSumFinEquiv.symm.injective
  have hsE : Submodule.span K (Set.range E.col) = U := by
    rw [hE, finSumFinEquiv.symm.surjective.range_comp, hs]
  have hE₀ : Θ * E₀ = 0 := by
    ext i j
    have h1 : u₀ j ∈ U ⊓ LinearMap.ker Θ.mulVecLin :=
      hs₀ ▸ Submodule.subset_span (Set.mem_range_self j)
    exact congrFun (LinearMap.mem_ker.1 h1.2) i
  -- the three Plücker heights
  have e₀ : H.subHeight (U ⊓ LinearMap.ker Θ.mulVecLin) = H.plucker E₀ :=
    (congrArg H.subHeight hs₀).symm.trans (H.subHeight_eq_plucker E₀ hi₀)
  have e₁ : H.subHeight (U.map Θ.mulVecLin) = H.plucker (Θ * E₁) :=
    (congrArg H.subHeight hs₁).symm.trans (H.subHeight_eq_plucker (Θ * E₁) hi₁)
  have e₂ : H.subHeight U = H.plucker E :=
    (congrArg H.subHeight hsE).symm.trans (H.subHeight_eq_plucker E hiE)
  -- the list of coefficients with the additional entry `1` has height `0`
  have hw' : ∀ o : Option τ, ∃ N : ℕ, 0 < N ∧ (o.elim 1 w : K) ^ N = 1 := by
    rintro (_ | t)
    exacts [⟨1, one_pos, one_pow 1⟩, hw t]
  have hw0 : (fun o : Option τ => (o.elim 1 w : K)) ≠ 0 := fun h => one_ne_zero (congrFun h none)
  -- the products of the minors are minors of a product
  have key := H.height_minors_mul_le hw0 (Matrix.fromRows (1 : Matrix ι ι K) Θ) _
    (isListRow_fromRows_one hΘ) E hiE
    (fun f : (Fin _ → ι) × (Fin _ → ρ) => Sum.map f.1 f.2 ∘ finSumFinEquiv.symm)
    (c ^ Module.finrank K (U.map Θ.mulVecLin)) fun f => by
      rw [Fin.prod_univ_add]
      simp
  simp only [E, minors_fromRows_one_mul Θ E₀ E₁ hE₀] at key
  rw [H.height_eq_zero_of_forall_pow_eq_one hw', mul_zero, zero_add,
    H.height_prod (minors_ne_zero (Y := E₀) hi₀) (minors_ne_zero (Y := Θ * E₁) hi₁),
    Nat.cast_pow, Real.log_pow] at key
  rw [e₀, e₁, e₂]
  refine key.trans_eq ?_
  ring

/-- The Plücker height does not grow under a map of coordinate spaces that selects and repeats
coordinates. -/
theorem subHeight_map_funLeft_le {ι κ : Type*} [Finite ι] [Finite κ] (g : κ → ι)
    (U : Submodule K (ι → K)) :
    H.subHeight (U.map (LinearMap.funLeft K K g)) ≤ H.subHeight U := by
  classical
  have := Fintype.ofFinite ι
  have h1 : (Matrix.mulVecLin (Matrix.of fun j i => if g j = i then (1 : K) else 0)) =
      LinearMap.funLeft K K g := by
    ext x j
    simp [Matrix.mulVec, dotProduct, LinearMap.funLeft_apply]
  have h2 := H.subHeight_ker_add_subHeight_map_le (w := fun _ : Unit => (1 : K))
    (fun _ => ⟨1, one_pos, one_pow 1⟩) U
    (Matrix.of fun j i => if g j = i then (1 : K) else 0) 1
    fun j => ⟨[(g j, ())], le_rfl, fun i => by by_cases h : g j = i <;> simp [h]⟩
  rw [h1, Nat.cast_one, Real.log_one, mul_zero, zero_mul, add_zero] at h2
  exact (le_add_of_nonneg_left (H.subHeight_nonneg _)).trans h2

end GVFHeight

end P0102
