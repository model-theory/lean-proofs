module

public import Formalized.P0096.GeneralType.Stable
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Local coordinates for the function field arc estimate

For a finite set in a valuation ring pick a tuple with Jacobian of
maximal absolute value. Cramer's rule gives integral partials of the set.
For prime divisors the uniformizer construction even gives integral
partials of the entire valuation ring. Translating individual coordinates
by one makes them units without changing the partial derivatives.

The argument for independence adapts the proof of `Coord.algebraicIndependent`
in Formalized/P0096/GeneralType/Deriv.lean (Apache-2.0).
-/

@[expose] public section

namespace P0096.ArcCover

variable {Ω : Type} [Field Ω] [CharZero Ω] {F : Subfield Ω} {d : ℕ}
    {t u : Fin d → Ω} {δ D : Fin d → Ω → Ω}

/-- A dual family of derivations of the right size is a coordinate system. -/
theorem coord_of_dual (hC : Coord F ⊤ t δ) (hD : ∀ i, IsDer F ⊤ (D i))
    (hdual : ∀ i j, D i (u j) = if i = j then 1 else 0) : Coord F ⊤ u D := by
  have hi : AlgebraicIndependent F u := by
    refine algebraicIndependent_of_transcendental fun s _ i hi h1 ↦ ?_
    have h2 := (hD i).eq_zero hC.le (S := u '' s) (fun _ _ ↦ Subfield.mem_top _) (by
      rintro _ ⟨j, hj, rfl⟩
      rw [hdual, ite_eq_right]
      rintro rfl
      exact hi hj) (Subfield.mem_top _) h1
    rw [hdual] at h2
    simp at h2
  exact ⟨hC.le, fun _ ↦ Subfield.mem_top _, fun x hx ↦
      isAlgebraic_of_independent hi (fun _ ↦ hC.alg _ (Subfield.mem_top _)) (hC.alg x hx),
    hD, fun _ _ _ ↦ Subfield.mem_top _, hdual⟩

/-- A nonsingular change of variables gives new partial derivatives. -/
theorem coord_of_jac (hC : Coord F ⊤ t δ) (h : jac δ u ≠ 0) :
    ∃ D, Coord F ⊤ u D := by
  let A := Matrix.of fun i j ↦ δ i (u j)
  let D : Fin d → Ω → Ω := fun i x ↦ ∑ l, δ l x * A⁻¹ i l
  refine ⟨D, coord_of_dual hC (fun i ↦ IsDer.sum_smul hC.der (A⁻¹ i)) ?_⟩
  intro i j
  have hinv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.2 h)
  have h1 := congrFun (congrFun hinv i) j
  rw [Matrix.mul_apply, Matrix.one_apply] at h1
  exact (Finset.sum_congr rfl fun l _ ↦ mul_comm _ _).trans h1

/-- Replacing a coordinate gives the numerator for the corresponding partial. -/
theorem jac_update (hC : Coord F ⊤ t δ) (hD : Coord F ⊤ u D) (i : Fin d) (x : Ω) :
    jac δ (Function.update u i x) = D i x * jac δ u := by
  let A := Matrix.of fun k j ↦ δ k (u j)
  have he : (Matrix.of fun k j ↦ δ k ((Function.update u i x) j)) =
      A.updateCol i (fun k ↦ ∑ j, D j x • A k j) := by
    ext k j
    by_cases hj : j = i
    · subst j
      rw [Matrix.of_apply, Function.update_self, Matrix.updateCol_self]
      exact hD.chain (hC.der k) (Subfield.mem_top _)
    · rw [Matrix.of_apply, Function.update_of_ne hj, Matrix.updateCol_ne hj]
      rfl
  rw [jac, he, Matrix.det_updateCol_sum]
  rfl

/-- Coordinates can be put inside the valuation ring by inverting entries. -/
theorem exists_in_ring (hC : Coord F ⊤ t δ) (O : ValuationSubring Ω) :
    ∃ u : Fin d → Ω, (∀ i, u i ∈ O) ∧ jac δ u ≠ 0 := by
  classical
  let u : Fin d → Ω := fun i ↦ if t i ∈ O then t i else (t i)⁻¹
  let a : Fin d → Ω := fun i ↦ if t i ∈ O then 1 else -(1 / t i ^ 2)
  have hu : ∀ i, u i ∈ O := fun i ↦ by
    unfold u
    split_ifs with h
    · exact h
    · exact (O.mem_or_inv_mem _).resolve_left h
  have ha : ∀ i, a i ≠ 0 := fun i ↦ by
    have ht : t i ≠ 0 := hC.algebraicIndependent.ne_zero i
    unfold a
    split_ifs <;> simp [ht]
  have he : (Matrix.of fun i j ↦ δ i (u j)) = Matrix.diagonal a := by
    ext i j
    rw [Matrix.of_apply, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst j
      rw [ite_eq_left rfl]
      unfold u a
      split_ifs <;> simp [hC.dual, (hC.der i).inv (hC.mem i)
        (hC.algebraicIndependent.ne_zero i)]
    · rw [ite_eq_right h]
      unfold u
      split_ifs <;> simp [hC.dual, h, (hC.der i).inv (hC.mem j)
        (hC.algebraicIndependent.ne_zero j)]
  refine ⟨u, hu, ?_⟩
  rw [jac, he, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.2 fun i _ ↦ ha i

/-- Finite control of derivatives for an arbitrary valuation, without any
hypothesis on the rank or residue field of the valuation. -/
theorem finite_coord (hC : Coord F ⊤ t δ) (O : ValuationSubring Ω)
    (s : Finset Ω) (hs : ∀ x ∈ s, x ∈ O) :
    ∃ (u : Fin d → Ω) (D : Fin d → Ω → Ω), Coord F ⊤ u D ∧
      (∀ i, u i ∈ O) ∧ (∀ i x, x ∈ s → D i x ∈ O) := by
  classical
  have hV : IsValRing (⊤ : Subfield Ω) O.toSubring :=
    ⟨fun _ _ ↦ Subfield.mem_top _, fun x _ ↦ O.mem_or_inv_mem x⟩
  obtain ⟨w, hw, hw0⟩ := exists_in_ring hC O
  let S := s ∪ Finset.univ.image w
  have hS : ∀ x ∈ S, x ∈ O := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact hs x h
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
      exact hw i
  let J : (Fin d → S) → Ω := fun z ↦ jac δ fun i ↦ (z i : Ω)
  let T := (Finset.univ.image J).erase 0
  have hT : T.Nonempty := by
    let z : Fin d → S := fun i ↦ ⟨w i, Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
    exact ⟨J z, Finset.mem_erase.2 ⟨hw0, Finset.mem_image_of_mem J (Finset.mem_univ z)⟩⟩
  obtain ⟨b, hb, hm⟩ := hV.exists_max hT fun _ hx ↦
    ⟨Subfield.mem_top _, (Finset.mem_erase.1 hx).1⟩
  obtain ⟨hb0, hb'⟩ := Finset.mem_erase.1 hb
  obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hb'
  let u : Fin d → Ω := fun i ↦ (z i : Ω)
  obtain ⟨D, hD⟩ := coord_of_jac (u := u) hC hb0
  refine ⟨u, D, hD, fun i ↦ hS _ (z i).2, fun i x hx ↦ ?_⟩
  have hv : ∀ j, Function.update u i x j ∈ S := by
    intro j
    by_cases h : j = i
    · rw [h, Function.update_self]
      exact Finset.mem_union_left _ hx
    · rw [Function.update_of_ne h]
      exact (z j).2
  let v : Fin d → S := fun j ↦ ⟨_, hv j⟩
  have hq : J v * (J z)⁻¹ ∈ O := by
    by_cases h : J v = 0
    · rw [h, zero_mul]
      exact O.toSubring.zero_mem
    · exact hm _ (Finset.mem_erase.2 ⟨h, Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩)
  change jac δ (Function.update u i x) * (jac δ u)⁻¹ ∈ O at hq
  rwa [jac_update hC hD, mul_inv_cancel_right₀ (show jac δ u ≠ 0 from hb0)] at hq

/-- Change each coordinate to a unit while keeping the same partial derivatives. -/
theorem unit_coord (hD : Coord F ⊤ u D) (O : ValuationSubring Ω) (hu : ∀ i, u i ∈ O) :
    ∃ y : Fin d → Ω, Coord F ⊤ y D ∧
      ∀ j, y j ≠ 0 ∧ y j ∈ O ∧ (y j)⁻¹ ∈ O := by
  classical
  have hV : IsValRing (⊤ : Subfield Ω) O.toSubring :=
    ⟨fun _ _ ↦ Subfield.mem_top _, fun x _ ↦ O.mem_or_inv_mem x⟩
  obtain ⟨κ, _, ρ, hρ⟩ := hV.exists_residue
  let u' : Fin d → O.toSubring := fun j ↦ ⟨u j, hu j⟩
  let y : Fin d → O.toSubring := fun j ↦ if ρ (u' j) = 0 then u' j + 1 else u' j
  have hy : ∀ j, ρ (y j) ≠ 0 := fun j ↦ by
    unfold y
    split_ifs with h
    · rw [map_add, h, map_one, zero_add]
      exact one_ne_zero
    · exact h
  refine ⟨fun j ↦ (y j : Ω), coord_of_dual hD hD.der ?_, fun j ↦ ?_⟩
  · intro i j
    rw [← hD.dual i j]
    unfold y
    split_ifs
    · change D i (u j + 1) = _
      rw [(hD.der i).add _ (hD.mem j) _ (Subfield.mem_top _), (hD.der i).one, add_zero]
    · rfl
  · exact ⟨fun h ↦ hy j ((hρ _).2 (Or.inl h)), (y j).2,
      by_contra fun h ↦ hy j ((hρ _).2 (Or.inr h))⟩

/-- At a prime divisor one may control the full ring. -/
theorem divisor_coord (hC : Coord F ⊤ t δ)
    (hFG : ∃ S : Finset Ω, ⊤ = F ⊔ Subfield.closure S)
    (O : ValuationSubring Ω) (hO : IsPrimeDiv F ⊤ d O.toSubring) :
    ∃ (u : Fin d → Ω) (D : Fin d → Ω → Ω), Coord F ⊤ u D ∧
      (∀ i, u i ∈ O) ∧ ∀ i x, x ∈ O → D i x ∈ O := by
  obtain ⟨n, rfl, w, hw⟩ := hO.res
  obtain ⟨π, hπ⟩ := hO.val.exists_uniformizer hO.const hO.ne hw hC hFG
  obtain ⟨D, hD, hDV⟩ := hO.val.stable_coord hO.const hO.ne hw hC hFG hπ
  refine ⟨Fin.snoc w π, D, hD, fun i ↦ ?_, hDV⟩
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [Fin.snoc_last]
    exact hπ.mem
  · rw [Fin.snoc_castSucc]
    exact hw.1 j

/-- A local choice of coordinates for evaluating a cotangent tensor.
The normalization to units allows the dual basis to be rescaled to a
logarithmic frame. -/
theorem exists_local_frame (hC : Coord F ⊤ t δ)
    (hFG : ∃ S : Finset Ω, ⊤ = F ⊔ Subfield.closure S)
    (O : ValuationSubring Ω) (_hF : ∀ x ∈ F, x ∈ O)
    (s : Finset Ω) (hs : ∀ x ∈ s, x ∈ O) :
    ∃ (y : Fin d → Ω) (D : Fin d → Ω → Ω), Coord F ⊤ y D ∧
      (∀ i, y i ≠ 0 ∧ y i ∈ O ∧ (y i)⁻¹ ∈ O) ∧ (∀ i x, x ∈ s → D i x ∈ O) ∧
      (IsPrimeDiv F ⊤ d O.toSubring → ∀ i x, x ∈ O → D i x ∈ O) := by
  by_cases hO : IsPrimeDiv F ⊤ d O.toSubring
  · obtain ⟨u, D, hD, hu, hDV⟩ := divisor_coord hC hFG O hO
    obtain ⟨y, hy, hyO⟩ := unit_coord hD O hu
    exact ⟨y, D, hy, hyO, fun i x hx ↦ hDV i x (hs x hx), fun _ ↦ hDV⟩
  · obtain ⟨u, D, hD, hu, hDs⟩ := finite_coord hC O s hs
    obtain ⟨y, hy, hyO⟩ := unit_coord hD O hu
    exact ⟨y, D, hy, hyO, hDs, fun h ↦ absurd h hO⟩

end P0096.ArcCover
