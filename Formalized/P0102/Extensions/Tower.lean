module

public import Formalized.P0102.Extensions.Defs
public import Formalized.P0102.Extensions.Wedge
public import Formalized.P0102.AlgebraicClosure
public import Formalized.P0102.V4.Easy
public import Mathlib.RingTheory.Algebraic.Cardinality
public import Mathlib.RingTheory.Localization.Cardinality
public import Mathlib.Algebra.Polynomial.Cardinal

/-!
# Towers of extensions of a countable globally valued field

Let `K` be a countable algebraically closed globally valued field. This file contains the
extensions of `K` in which the short vectors of Siegel's lemma are found.

* `P0102.GVFHeight.Ext H`: a countable algebraically closed globally valued field that extends
  the field `K` with the height `H`.
* `P0102.GVFHeight.exists_ext_lift`: the statement `P0102.HasPlaneLift`, with the algebraic closure
  of the field of rational functions as the extension.
* `P0102.GVFHeight.exists_ext_lifts`: for vectors `u` and `v_1, …, v_n` there are an extension and
  elements `x_j` such that every vector `v_j + x_j u` has a height of at most
  `h(u ∧ v_j) - λ + (1 / 2 + log 2) ρ`, if `λ` is a lower bound for the heights of the nonzero
  vectors of the planes that are spanned by `u` and `v_j`, in all extensions.
-/

@[expose] public section

universe w

open Cardinal

namespace P0102

open scoped Matrix

/-! ### Countable fields -/

/-- The field of rational functions over a countable field is countable. -/
theorem countable_ratFunc (K : Type w) [Field K] [Countable K] : Countable (RatFunc K) := by
  have h : #K ≤ ℵ₀ := mk_le_aleph0_iff.2 inferInstance
  refine mk_le_aleph0_iff.1 ?_
  exact (IsLocalization.cardinalMk_le (L := RatFunc K) (nonZeroDivisors (Polynomial K))).trans
    (Polynomial.cardinalMk_le_max.trans (max_le h le_rfl))

/-- The algebraic closure of a countable field is countable. -/
theorem countable_algebraicClosure (K : Type w) [Field K] [Countable K] :
    Countable (AlgebraicClosure K) := by
  have h : #K ≤ ℵ₀ := mk_le_aleph0_iff.2 inferInstance
  refine mk_le_aleph0_iff.1 ?_
  exact (Algebra.IsAlgebraic.cardinalMk_le_max K (AlgebraicClosure K)).trans (max_le h le_rfl)

/-! ### Linear algebra over an extension -/

section LinearAlgebra

variable {K : Type*} {F : Type*} [Field K] [Field F] {ι : Type*} {r : ℕ}

/-- Linearly independent columns remain linearly independent over a larger field. -/
theorem linearIndependent_col_map [Finite ι] (g : K →+* F) {Y : Matrix ι (Fin r) K}
    (hY : LinearIndependent K Y.col) : LinearIndependent F (Y.map g).col := by
  rw [linearIndependent_col_iff] at hY ⊢
  obtain ⟨f, hf⟩ := Function.ne_iff.1 hY
  refine Function.ne_iff.2 ⟨f, ?_⟩
  have h : minors (Y.map g) f = g (minors Y f) := (RingHom.map_det g _).symm
  rw [h]
  exact (map_ne_zero g).2 hf

/-- The image of a vector of the column space lies in the column space over the larger field. -/
theorem comp_mem_range_mulVecLin (g : K →+* F) {Y : Matrix ι (Fin r) K} {z : ι → K}
    (hz : z ∈ LinearMap.range Y.mulVecLin) : g ∘ z ∈ LinearMap.range (Y.map g).mulVecLin := by
  obtain ⟨t, rfl⟩ := hz
  exact ⟨g ∘ t, funext fun i => (RingHom.map_mulVec g Y t i).symm⟩

/-- The column space of `Y * C` lies in the column space of `Y`. -/
theorem range_mulVecLin_mul_le (Y : Matrix ι (Fin r) K) (C : Matrix (Fin r) (Fin r) K) :
    LinearMap.range (Y * C).mulVecLin ≤ LinearMap.range Y.mulVecLin := by
  rintro _ ⟨t, rfl⟩
  exact ⟨C.mulVec t, Matrix.mulVec_mulVec t Y C⟩

/-- The columns of a matrix lie in its column space. -/
theorem col_mem_range_mulVecLin (Y : Matrix ι (Fin r) K) (j : Fin r) :
    Y.col j ∈ LinearMap.range Y.mulVecLin := by
  classical
  exact ⟨Pi.single j 1, Matrix.mulVec_single_one Y j⟩

/-- Linearly independent vectors of the column space of `Y`, as many as `Y` has columns, are the
columns of a matrix `Y * C` with an invertible matrix `C`. -/
theorem exists_mul_eq_of_mem_range [Finite ι] {Y B : Matrix ι (Fin r) K}
    (hB : LinearIndependent K B.col) (h : ∀ j, B.col j ∈ LinearMap.range Y.mulVecLin) :
    ∃ C : Matrix (Fin r) (Fin r) K, C.det ≠ 0 ∧ Y * C = B := by
  have := Fintype.ofFinite ι
  choose t ht using h
  have h1 : Y * (Matrix.of fun i j => t j i) = B := by
    ext i j
    have h2 := congrFun (ht j) i
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using h2
  refine ⟨Matrix.of fun i j => t j i, fun hdet => ?_, h1⟩
  obtain ⟨s, hs, hs0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have h3 : B.mulVec s = B.mulVec 0 := by
    rw [← h1, ← Matrix.mulVec_mulVec, hs0, Matrix.mulVec_zero, Matrix.mulVec_zero]
  exact hs (Matrix.mulVec_injective_iff.2 hB h3)

/-- A nonzero vector of the column space of `Y` is the first column of a matrix `Y * C` with an
invertible matrix `C`. -/
theorem exists_mul_col_zero {Y : Matrix ι (Fin (r + 1)) K} {z : ι → K} (hz0 : z ≠ 0)
    (hz : z ∈ LinearMap.range Y.mulVecLin) :
    ∃ C : Matrix (Fin (r + 1)) (Fin (r + 1)) K, C.det ≠ 0 ∧ (Y * C).col 0 = z := by
  obtain ⟨t, rfl⟩ := hz
  have ht : t ≠ 0 := by
    rintro rfl
    exact hz0 (map_zero _)
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 ht
  refine ⟨((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) K).updateCol i₀ t).submatrix id
    (Equiv.swap 0 i₀), ?_, ?_⟩
  · rw [Matrix.det_permute', ← Matrix.cramer_apply, Matrix.cramer_one]
    exact mul_ne_zero (by
      obtain h | h := Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap 0 i₀)) <;> simp [h]) hi₀
  · funext i
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- Two vectors `u` and `v` with `u ∧ v ≠ 0` are linearly independent. -/
theorem linearIndependent_pair_of_wedge_ne_zero {u v : ι → K}
    (h : (fun ab : ι × ι => u ab.1 * v ab.2 - u ab.2 * v ab.1) ≠ 0) :
    LinearIndependent K ![u, v] := by
  obtain ⟨ab, hab⟩ := Function.ne_iff.1 h
  have hab' : u ab.1 * v ab.2 - u ab.2 * v ab.1 ≠ 0 := hab
  refine LinearIndependent.pair_iff.2 fun s t hst => ?_
  have h1 : s * u ab.1 + t * v ab.1 = 0 := congrFun hst ab.1
  have h2 : s * u ab.2 + t * v ab.2 = 0 := congrFun hst ab.2
  have h3 : s * (u ab.1 * v ab.2 - u ab.2 * v ab.1) = 0 := by
    linear_combination v ab.2 * h1 - v ab.1 * h2
  have h4 : t * (u ab.1 * v ab.2 - u ab.2 * v ab.1) = 0 := by
    linear_combination u ab.1 * h2 - u ab.2 * h1
  exact ⟨(mul_eq_zero.1 h3).resolve_right hab', (mul_eq_zero.1 h4).resolve_right hab'⟩

/-- Two linearly independent vectors remain linearly independent over a larger field. -/
theorem linearIndependent_pair_map [Finite ι] (g : K →+* F) {u v : ι → K}
    (h : LinearIndependent K ![u, v]) : LinearIndependent F ![g ∘ u, g ∘ v] := by
  have h1 : (Matrix.of ![u, v])ᵀ.col = ![u, v] := rfl
  have h2 : (((Matrix.of ![u, v])ᵀ).map g).col = ![g ∘ u, g ∘ v] := by
    funext j
    fin_cases j <;> rfl
  rw [← h2]
  exact linearIndependent_col_map g (h1 ▸ h)

end LinearAlgebra

namespace GVFHeight

variable {e : ℝ} {K : Type w} [Field K]

/-! ### Extensions -/

/-- A countable algebraically closed globally valued field that extends the field `K` with the
height `H`. -/
structure Ext (H : GVFHeight e K) where
  /-- The larger field. -/
  F : Type w
  [field : Field F]
  [countable : Countable F]
  [isAlgClosed : IsAlgClosed F]
  /-- The height of the larger field. -/
  height : GVFHeight e F
  /-- The embedding. -/
  hom : K →+* F
  toFun_hom : ∀ {n : ℕ} (x : Fin n → K), height.toFun (hom ∘ x) = H.toFun x

attribute [instance] Ext.field Ext.countable Ext.isAlgClosed

namespace Ext

variable {H : GVFHeight e K}

/-- The field itself as an extension. -/
abbrev refl [Countable K] [IsAlgClosed K] (H : GVFHeight e K) : Ext H :=
  ⟨K, H, RingHom.id K, fun _ => rfl⟩

/-- An extension of an extension. -/
abbrev trans (X : Ext H) (X' : Ext X.height) : Ext H :=
  ⟨X'.F, X'.height, X'.hom.comp X.hom, fun x => (X'.toFun_hom (X.hom ∘ x)).trans (X.toFun_hom x)⟩

theorem height_hom (X : Ext H) {ι : Type*} [Finite ι] (x : ι → K) :
    X.height.height (X.hom ∘ x) = H.height x :=
  height_comp_ringHom X.toFun_hom x

theorem rho_eq (X : Ext H) : X.height.rho = H.rho :=
  H.rho_eq_of_ringHom X.toFun_hom

theorem plucker_map (X : Ext H) {ι : Type*} [Finite ι] {r : ℕ} (Y : Matrix ι (Fin r) K) :
    X.height.plucker (Y.map X.hom) = H.plucker Y :=
  GVFHeight.plucker_map X.toFun_hom Y

end Ext

/-- Every countable globally valued field has a countable algebraically closed extension. -/
theorem nonempty_ext [Countable K] (H : GVFHeight e K) : Nonempty (Ext H) := by
  obtain ⟨H', hH'⟩ := H.exists_algebraicClosure
  have := countable_algebraicClosure K
  exact ⟨⟨AlgebraicClosure K, H', algebraMap K (AlgebraicClosure K), hH'⟩⟩

/-- Lifting in rank 2, with a countable algebraically closed extension: if `lam` is a lower bound
for the heights of the nonzero vectors of the plane that is spanned by `u` and `w`, then some
extension contains an element `x` with `h(w + x u) ≤ h(u ∧ w) - lam + (1 / 2 + log 2) ρ`. -/
theorem exists_ext_lift (hL : HasPlaneLift.{w}) [Countable K] [IsAlgClosed K] (H : GVFHeight e K)
    {m : ℕ} (u w : Fin m → K) (huw : LinearIndependent K ![u, w]) (lam : ℝ)
    (hlam : ∀ a b : K, (a, b) ≠ 0 → lam ≤ H.height (a • u + b • w)) :
    ∃ (X : Ext H) (x : X.F), X.height.height (fun i => X.hom (w i) + x * X.hom (u i)) ≤
      H.plucker (Matrix.of ![u, w])ᵀ - lam + (1 / 2 + Real.log 2) * H.rho := by
  obtain ⟨H', hH', hle⟩ := hL H u w huw lam hlam
  have := countable_ratFunc K
  obtain ⟨X⟩ := nonempty_ext H'
  refine ⟨⟨X.F, X.height, X.hom.comp (algebraMap K (RatFunc K)),
    fun x => (X.toFun_hom _).trans (hH' x)⟩, X.hom RatFunc.X, ?_⟩
  refine le_of_eq_of_le ?_ hle
  rw [← X.height_hom]
  congr 1
  funext i
  simp

/-- Lifting in rank 2 for several planes with a common vector `u`. -/
theorem exists_ext_lifts (hL : HasPlaneLift.{w}) (n : ℕ) :
    ∀ {K : Type w} [Field K] [Countable K] [IsAlgClosed K] (H : GVFHeight e K) {m : ℕ}
      (u : Fin m → K) (v : Fin n → Fin m → K) (lam : ℝ),
      (∀ j, LinearIndependent K ![u, v j]) →
      (∀ (X : Ext H) (j : Fin n) (a b : X.F), (a, b) ≠ 0 →
        lam ≤ X.height.height (a • (X.hom ∘ u) + b • (X.hom ∘ v j))) →
      ∃ (X : Ext H) (x : Fin n → X.F), ∀ j,
        X.height.height (fun i => X.hom (v j i) + x j * X.hom (u i)) ≤
          H.plucker (Matrix.of ![u, v j])ᵀ - lam + (1 / 2 + Real.log 2) * H.rho := by
  induction n with
  | zero => exact fun H _ u v lam _ _ => ⟨Ext.refl H, Fin.elim0, fun j => j.elim0⟩
  | succ n ih =>
    intro K _ _ _ H m u v lam hli hlam
    obtain ⟨X₁, x₀, h₀⟩ := exists_ext_lift hL H u (v 0) (hli 0) lam
      fun a b hab => hlam (Ext.refl H) 0 a b hab
    obtain ⟨X₂, x', h'⟩ := ih X₁.height (X₁.hom ∘ u) (fun j => X₁.hom ∘ v j.succ) lam
      (fun j => linearIndependent_pair_map X₁.hom (hli j.succ))
      (fun X j a b hab => hlam (X₁.trans X) j.succ a b hab)
    refine ⟨X₁.trans X₂, Fin.cons (X₂.hom x₀) x', fun j => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) j
    · refine le_of_eq_of_le ?_ h₀
      have h1 : (fun i => X₂.hom (X₁.hom (v 0 i)) + X₂.hom x₀ * X₂.hom (X₁.hom (u i))) =
          X₂.hom ∘ fun i => X₁.hom (v 0 i) + x₀ * X₁.hom (u i) :=
        funext fun i => ((map_add X₂.hom _ _).trans (congrArg _ (map_mul X₂.hom _ _))).symm
      exact (congrArg X₂.height.height h1).trans (X₂.height_hom _)
    · refine (h' j).trans_eq ?_
      have h1 : (Matrix.of ![X₁.hom ∘ u, X₁.hom ∘ v j.succ])ᵀ =
          ((Matrix.of ![u, v j.succ])ᵀ).map X₁.hom := by
        ext i l
        fin_cases l <;> rfl
      rw [h1, X₁.plucker_map, X₁.rho_eq]

end GVFHeight

end P0102
