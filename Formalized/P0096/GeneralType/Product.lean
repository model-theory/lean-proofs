module

public import Formalized.P0096.GeneralType.Curve
public import Formalized.P0096.GeneralType.Mono
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# P0096: extensions of general type inside the function field of a power of a curve

Let `k` be a field of characteristic zero, let `z j` be algebraically independent over `k`, and let
`(y j)² = (z j)¹⁰ - 1`. The field `k(z, y)` is the function field of a power of the curve
`y² = z¹⁰ - 1`. Let `E` be an extension of general type of `k` inside `k(z, y)`, of transcendence
degree `d`. Then `E` lies in the function field of a product of at most `d` of the factors.

The proof uses regular pluricanonical forms. Let `t` be a transcendence basis of `E`. Some minor
`J` of the matrix of the partial derivatives of `t` with respect to `z` is not zero. Let `Δ` be the
set of the indices of its rows. If `g` is the coefficient of a regular `m`-canonical form on `E`,
then `g * J ^ m` lies in every valuation ring of `k(z, y)` that contains the function field `M` of
the product of all factors except one with an index outside `Δ`. So `g * J ^ m` is algebraic over
`M`, and it belongs to `M`. Hence it belongs to the function field of the product over `Δ`, and the
quotients of regular forms belong to this field, too.

## Main statements

* `P0096.mem_fldS_of_isAlgebraic`: a criterion for an element to lie in the function field of the
  product over `Δ`.
* `P0096.stable_power`: derivations preserve the valuation rings over `M`.
* `P0096.support_isGeneralType`.
-/

@[expose] public section

namespace P0096

open Polynomial

/-- A matrix with a left inverse has a nonzero minor of maximal size. -/
theorem exists_minor {K : Type*} [Field K] {d N : ℕ} {A : Matrix (Fin N) (Fin d) K}
    {B : Matrix (Fin d) (Fin N) K} (h : B * A = 1) :
    ∃ c : Fin d → Fin N, (A.submatrix c id).det ≠ 0 := by
  have h1 : d ≤ Module.finrank K (Submodule.span K (Set.range A.row)) := by
    rw [Matrix.finrank_span_range_row]
    calc d = (1 : Matrix (Fin d) (Fin d) K).rank := by rw [Matrix.rank_one, Fintype.card_fin]
      _ = (B * A).rank := by rw [h]
      _ ≤ A.rank := Matrix.rank_mul_le_right B A
  obtain ⟨f, hf, -, hfi⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range A.row)
  choose c hc using fun i : Fin d ↦ hf (Fin.castLE h1 i)
  refine ⟨c, ?_⟩
  have h2 : LinearIndependent K (A.submatrix c id).row := by
    have h3 : (A.submatrix c id).row = fun i ↦ f (Fin.castLE h1 i) := by
      funext i
      rw [← hc i]
      rfl
    rw [h3]
    exact hfi.comp _ (Fin.castLE_injective h1)
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_row_iff_isUnit.1 h2)).ne_zero

variable {Ω : Type} [Field Ω] {k : Subfield Ω} {N : ℕ} {z y : Fin N → Ω}

/-! ### The function fields of the products -/

section Fields

variable [CharZero Ω] (hz : AlgebraicIndependent k z) (hy : ∀ j, y j ^ 2 = z j ^ 10 - 1)

omit [CharZero Ω] in
theorem fldS_insert (S : Set (Fin N)) (j : Fin N) :
    fldS k z y (insert j S) = fldS k z y S ⊔ Subfield.closure {y j, z j} := by
  rw [fldS, fldS, sup_assoc, ← Subfield.closure_union, Set.image_insert_eq, Set.image_insert_eq]
  congr 2
  ext x
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

include hz hy

omit [CharZero Ω] in
theorem transcendental_fldS {S : Set (Fin N)} {j : Fin N} (hj : j ∉ S) :
    Transcendental (fldS k z y S) (z j) := fun h ↦
  transcendental_of_algebraicIndependent hz hj (isAlgebraic_trans
    (sup_le_sup_left (Subfield.closure_mono Set.subset_union_left) k) (isAlgebraic_fldS hy S) h)

omit hz in
theorem linDisj_fldS {S : Set (Fin N)} {j : Fin N} {L : Subfield Ω} (hL : fldS k z y S ≤ L)
    (hj : Transcendental L (z j)) : LinDisj (fldS k z y S) (fldS k z y (insert j S)) L := by
  have h1 := (genPt_curve (F := L) L.one_mem one_ne_zero (by norm_num : 0 < 10) hj
    (by rw [one_mul]; exact hy j)).linDisj hL fun i ↦ by
      fin_cases i
      · exact Subfield.neg_mem _ (Subfield.one_mem _)
      · exact Subfield.one_mem _
  rw [Set.range_const] at h1
  rw [fldS_insert]
  exact h1

/-- An element of the function field of the full power that is algebraic over the function field of
the product of all factors except `j`, for every `j ∉ Δ`, belongs to the function field of the
product of the factors in `Δ`. -/
theorem mem_fldS_of_isAlgebraic {Δ : Finset (Fin N)} {x : Ω} (hx : x ∈ fldS k z y Set.univ)
    (h : ∀ j ∉ Δ, IsAlgebraic (fldS k z y {j}ᶜ) x) : x ∈ fldS k z y (Δ : Set (Fin N)) := by
  classical
  have hins : ∀ j : Fin N, insert j ({j}ᶜ : Set (Fin N)) = Set.univ := fun j ↦ by
    ext i
    simp [em]
  have h1 : ∀ j ∉ Δ, x ∈ fldS k z y {j}ᶜ := by
    intro j hj
    let M := fldS k z y {j}ᶜ
    have h2 : ∀ a ∈ M ⊔ Subfield.closure {x}, IsAlgebraic M a := fun a ha ↦
      isAlgebraic_sup_closure (by rintro _ rfl; exact h j hj) ha
    have h3 : Transcendental ↥(M ⊔ Subfield.closure {x}) (z j) := fun h4 ↦
      transcendental_fldS hz hy (S := {j}ᶜ) (by simp) (isAlgebraic_trans le_sup_left h2 h4)
    have h4 := linDisj_fldS hy (S := {j}ᶜ) le_sup_left h3
    rw [hins] at h4
    exact h4.mem_of_mem hx (mem_sup_closure rfl)
  have h2 : ∀ P : Finset (Fin N), Disjoint P Δ → x ∈ fldS k z y (P : Set (Fin N))ᶜ := by
    intro P
    induction P using Finset.induction_on with
    | empty =>
      intro _
      rwa [Finset.coe_empty, Set.compl_empty]
    | insert j P hj ih =>
      intro hP
      rw [Finset.disjoint_insert_left] at hP
      have h3 : fldS k z y ((insert j P : Finset (Fin N)) : Set (Fin N))ᶜ ≤ fldS k z y {j}ᶜ :=
        fldS_mono (Set.compl_subset_compl.2 (by simp))
      have h4 := linDisj_fldS hy h3 (transcendental_fldS hz hy (S := {j}ᶜ) (j := j) (by simp))
      refine h4.mem_of_mem ?_ (h1 j hP.1)
      refine fldS_mono ?_ (ih hP.2)
      intro i hi
      by_cases hij : i = j
      · exact Or.inl hij
      · refine Or.inr fun h5 ↦ ?_
        rcases Finset.mem_insert.1 (Finset.mem_coe.1 h5) with h6 | h6
        · exact hij h6
        · exact hi h6
  have h3 := h2 Δᶜ disjoint_compl_left
  rwa [Finset.coe_compl, compl_compl] at h3

end Fields

/-! ### Derivations -/

section Derivations

variable [CharZero Ω] (hz : AlgebraicIndependent k z) (hy : ∀ j, y j ^ 2 = z j ^ 10 - 1)

theorem squarefree_pow (M : Subfield Ω) : Squarefree (X ^ 10 - 1 : M[X]) ∧
    Squarefree (1 - X ^ 10 : M[X]) := by
  have h1 : Squarefree (X ^ 10 - 1 : M[X]) := by
    have h2 := (separable_X_pow_sub_C (F := M) (n := 10) 1 (by norm_num) one_ne_zero).squarefree
    rwa [C_1] at h2
  refine ⟨h1, ?_⟩
  have h2 : Associated (X ^ 10 - 1 : M[X]) (1 - X ^ 10) := ⟨-1, by push_cast; ring⟩
  exact h2.squarefree_iff.1 h1

include hz hy

theorem exists_coord_power : ∃ D : Fin N → Ω → Ω, Coord k (fldS k z y Set.univ) z D := by
  refine exists_coord (k_le_fldS _) (fun j ↦ z_mem_fldS (Set.mem_univ j)) hz fun x hx ↦ ?_
  have h1 := isAlgebraic_fldS hy Set.univ x hx
  rwa [Set.image_univ] at h1

omit hz [CharZero Ω] in
theorem y_ne_zero (hz' : ∀ j, Transcendental k (z j)) (j : Fin N) : y j ≠ 0 := by
  intro h
  have h1 := hy j
  rw [h, zero_pow two_ne_zero] at h1
  refine hz' j (IsAlgebraic.of_pow (n := 10) (by norm_num) ?_)
  rw [show z j ^ 10 = 1 by linear_combination -h1]
  exact isAlgebraic_one

variable {D : Fin N → Ω → Ω} (hD : Coord k (fldS k z y Set.univ) z D)

include hD

omit hz in
theorem der_eq_zero {i j : Fin N} (hij : i ≠ j) : D i (z j) = 0 ∧ D i (y j) = 0 := by
  have h1 : D i (z j) = 0 := by rw [hD.dual, ite_eq_right hij]
  refine ⟨h1, ?_⟩
  have hzE : z j ∈ fldS k z y Set.univ := z_mem_fldS (Set.mem_univ j)
  refine (hD.der i).eq_zero (k_le_fldS _) (S := {z j}) (Set.singleton_subset_iff.2 hzE)
    (by rintro _ rfl; exact h1) (y_mem_fldS (Set.mem_univ j)) ?_
  refine IsAlgebraic.of_pow (n := 2) (by norm_num) ?_
  rw [hy j]
  have h2 : z j ∈ k ⊔ Subfield.closure {z j} := mem_sup_closure rfl
  exact isAlgebraic_algebraMap (⟨_, Subfield.sub_mem _ (Subfield.pow_mem _ h2 10)
    (Subfield.one_mem _)⟩ : ↥(k ⊔ Subfield.closure {z j}))

/-- The partial derivatives preserve the function fields of the products of the factors. -/
theorem der_mem_fldS (i : Fin N) (S : Set (Fin N)) :
    ∀ x ∈ fldS k z y S, D i x ∈ fldS k z y S := by
  have hzt : ∀ j, Transcendental k (z j) := fun j ↦ hz.transcendental j
  refine (hD.der i).maps_sup_closure (fldS_mono (Set.subset_univ S)) ?_
  rintro _ (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
  · rw [hD.dual]
    split_ifs
    · exact Subfield.one_mem _
    · exact Subfield.zero_mem _
  · by_cases hij : i = j
    · subst hij
      have hyE : y i ∈ fldS k z y Set.univ := y_mem_fldS (Set.mem_univ i)
      have hzE : z i ∈ fldS k z y Set.univ := z_mem_fldS (Set.mem_univ i)
      have h1 := (hD.der i).pow hyE 2
      have h2 : D i (z i) = 1 := by rw [hD.dual, ite_eq_left rfl]
      rw [hy i, (hD.der i).sub (Subfield.pow_mem _ hzE 10) (Subfield.one_mem _),
        (hD.der i).pow hzE, (hD.der i).one, h2] at h1
      push_cast at h1
      have h3 : D i (y i) = 5 * z i ^ 9 / y i := by
        have h4 := y_ne_zero hy hzt i
        field_simp
        linear_combination (-1 / 2 : Ω) * h1
      change D i (y i) ∈ fldS k z y S
      rw [h3]
      exact Subfield.div_mem _ (Subfield.mul_mem _ (natCast_mem (fldS k z y S) 5)
        (Subfield.pow_mem _ (z_mem_fldS hj) 9)) (y_mem_fldS hj)
    · change D i (y j) ∈ fldS k z y S
      rw [(der_eq_zero hy hD hij).2]
      exact Subfield.zero_mem _

/-- A valuation ring that contains the function field of the product of all factors except `j` is
preserved by the partial derivatives in the directions of the other factors. -/
theorem stable_power {V : Subring Ω} (hV : IsValRing (fldS k z y Set.univ) V) {i j : Fin N}
    (hij : i ≠ j) (hM : ∀ x ∈ fldS k z y {j}ᶜ, x ∈ V) : ∀ v ∈ V, D i v ∈ V := by
  let M := fldS k z y {j}ᶜ
  have hE : fldS k z y Set.univ = M ⊔ Subfield.closure {y j, z j} := by
    rw [← fldS_insert]
    congr 1
    ext i
    simp [em]
  obtain ⟨hz0, hy0⟩ := der_eq_zero hy hD hij
  have hzt : Transcendental M (z j) := transcendental_fldS hz hy (by simp)
  have hDM : ∀ x ∈ M, D i x ∈ V := fun x hx ↦ hM _ (der_mem_fldS hz hy hD i _ x hx)
  have hder := hD.der i
  have hzE : z j ∈ fldS k z y Set.univ := z_mem_fldS (Set.mem_univ j)
  have hyE : y j ∈ fldS k z y Set.univ := y_mem_fldS (Set.mem_univ j)
  by_cases hzV : z j ∈ V
  · rw [hE] at hV hder
    refine hV.stable_curve hzt (squarefree_pow M).1 (by rw [hy j]; simp) hM hzV hder hDM ?_ ?_
    · rw [hz0]
      exact V.zero_mem
    · rw [hy0]
      exact V.zero_mem
  · -- the points at infinity
    have hz0' : z j ≠ 0 := by
      intro h1
      rw [h1] at hzV
      exact hzV V.zero_mem
    have hsV : (z j)⁻¹ ∈ V := (hV.total _ hzE).resolve_left hzV
    have hs : Transcendental M (z j)⁻¹ := fun h2 ↦ hzt (by simpa using h2.inv)
    have hE' : fldS k z y Set.univ =
        M ⊔ Subfield.closure {y j * (z j)⁻¹ ^ 5, (z j)⁻¹} := by
      refine le_antisymm ?_ (sup_closure_le.2 ⟨fldS_mono (Set.subset_univ _), ?_⟩)
      · rw [hE]
        have h1 : (z j)⁻¹ ∈ M ⊔ Subfield.closure {y j * (z j)⁻¹ ^ 5, (z j)⁻¹} :=
          mem_sup_closure (by simp)
        have h2 : y j * (z j)⁻¹ ^ 5 ∈ M ⊔ Subfield.closure {y j * (z j)⁻¹ ^ 5, (z j)⁻¹} :=
          mem_sup_closure (by simp)
        have h3 := Subfield.inv_mem _ h1
        rw [inv_inv] at h3
        refine sup_closure_le.2 ⟨le_sup_left, ?_⟩
        rintro x (rfl | rfl)
        · have h4 := Subfield.mul_mem _ h2 (Subfield.pow_mem _ h3 5)
          have h5 : y j * (z j)⁻¹ ^ 5 * z j ^ 5 = y j := by
            rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hz0', one_pow, mul_one]
          rwa [h5] at h4
        · exact h3
      · rintro x (rfl | rfl)
        · exact Subfield.mul_mem _ hyE (Subfield.pow_mem _ (Subfield.inv_mem _ hzE) 5)
        · exact Subfield.inv_mem _ hzE
    have hs0 : D i (z j)⁻¹ = 0 := by
      rw [hder.inv hzE hz0', hz0, zero_div, neg_zero]
    have hw0 : D i (y j * (z j)⁻¹ ^ 5) = 0 := by
      rw [hder.mul _ hyE _ (Subfield.pow_mem _ (Subfield.inv_mem _ hzE) 5),
        hder.pow (Subfield.inv_mem _ hzE), hs0, hy0]
      ring
    rw [hE'] at hV hder
    refine hV.stable_curve hs (squarefree_pow M).2 ?_ hM hsV hder hDM ?_ ?_
    · rw [mul_pow, hy j]
      simp only [map_sub, map_one, map_pow, aeval_X]
      field_simp
    · rw [hs0]
      exact V.zero_mem
    · rw [hw0]
      exact V.zero_mem

end Derivations

/-! ### Regular forms -/

/-- Algebraically independent elements of a subfield of a valuation ring have algebraically
independent residues. -/
theorem resInd_of_subfield {F M : Subfield Ω} (hF : F ≤ M) {V : Subring Ω} (hM : ∀ x ∈ M, x ∈ V)
    {n : ℕ} {w : Fin n → Ω} (hw : ∀ i, w i ∈ M) (hwi : AlgebraicIndependent F w) :
    ResInd F V w := by
  refine ⟨fun i ↦ hM _ (hw i), fun p hp ↦ ⟨fun h1 ↦ ?_, hM _ (M.inv_mem (aeval_mem hF hw p))⟩⟩
  exact hp (algebraicIndependent_iff.1 hwi p h1)

section Forms

variable [CharZero Ω] (hz : AlgebraicIndependent k z) (hy : ∀ j, y j ^ 2 = z j ^ 10 - 1)
  {D : Fin N → Ω → Ω} (hD : Coord k (fldS k z y Set.univ) z D) {E : Subfield Ω}
  (hE : E ≤ fldS k z y Set.univ) {d : ℕ} {t : Fin d → Ω} {δ : Fin d → Ω → Ω} (hC : Coord k E t δ)
  {e : ℕ} {s : Fin e → Ω} (hN : d + e = N)
  (hs : ∀ i, IsAlgebraic ↥(E ⊔ Subfield.closure (Set.range s)) (z i))

include hz hE hN hs

omit [CharZero Ω] in
/-- The restriction of a valuation ring over `M` to `E` is a prime divisor or trivial. -/
theorem isPrimeDiv_inf_power {V : Subring Ω} (hV : IsValRing (fldS k z y Set.univ) V) {j : Fin N}
    (hM : ∀ x ∈ fldS k z y {j}ᶜ, x ∈ V) (hkE : k ≤ E)
    (halg : d = 0 → ∀ x ∈ E, IsAlgebraic k x) (hne : ∃ x ∈ E, x ∉ V) :
    IsPrimeDiv k E d (V ⊓ E.toSubring) := by
  have hkV : ∀ x ∈ k, x ∈ V := fun x hx ↦ hM x (k_le_fldS _ hx)
  obtain ⟨x, hxE, hxV⟩ := hne
  rcases d with _ | n
  · refine absurd (hV.mem_of_isIntegral (B := k.toSubring) hkV (hE hxE) ?_) hxV
    exact (halg rfl x hxE).isIntegral
  refine ⟨hV.inf hE, fun x hx ↦ ⟨hkV x hx, hkE hx⟩, ⟨x, hxE, fun h ↦ hxV h.1⟩, n, rfl, ?_⟩
  obtain rfl : N = (n + e) + 1 := by omega
  have h1 : ResInd k V (z ∘ j.succAbove) := resInd_of_subfield (k_le_fldS _) hM
    (fun i ↦ z_mem_fldS (Fin.succAbove_ne j i)) (hz.comp _ Fin.succAbove_right_injective)
  obtain ⟨w, hwE, hw⟩ := exists_resInd hV hkV hE h1 (s := s) fun i ↦ hs _
  exact ⟨w, hw.inf hkE hwE⟩

include hy hD hC

/-- The coefficient of a regular form in the directions `c` is algebraic over the function field of
the product of all factors except `j`, if `j` does not occur in `c`. -/
theorem form_isAlgebraic (c : Fin d → Fin N) {j : Fin N} (hj : ∀ i, c i ≠ j) {m : ℕ} {g : Ω}
    (hg : RegForm k E δ m g) :
    IsAlgebraic (fldS k z y {j}ᶜ) (g * jac (fun i ↦ D (c i)) t ^ m) := by
  let E' := fldS k z y Set.univ
  have hJ : ∀ u : Fin d → Ω, (∀ i, u i ∈ E') → jac (fun i ↦ D (c i)) u ∈ E' := fun u hu ↦
    jac_mem (V := E'.toSubring) fun i l ↦ hD.maps _ _ (hu l)
  have hxE : g * jac (fun i ↦ D (c i)) t ^ m ∈ E' :=
    E'.mul_mem (hE hg.1) (E'.pow_mem (hJ t fun i ↦ hE (hC.mem i)) m)
  have hME : fldS k z y {j}ᶜ ≤ E' := fldS_mono (Set.subset_univ _)
  have h1 : IsIntegral (fldS k z y {j}ᶜ).toSubring (g * jac (fun i ↦ D (c i)) t ^ m) := by
    refine isIntegral_of_forall (E := E') (S := (fldS k z y {j}ᶜ : Set Ω)) hME (fun x hx ↦ hx) hxE
      fun V hV hMV ↦ ?_
    have hM : ∀ x ∈ fldS k z y {j}ᶜ, x ∈ V := fun x hx ↦ hMV hx
    have hst : ∀ u : Fin d → Ω, (∀ i, u i ∈ V) → jac (fun i ↦ D (c i)) u ∈ V := fun u hu ↦
      jac_mem fun i l ↦ stable_power hz hy hD hV (hj i) hM _ (hu l)
    by_cases hne : ∃ x ∈ E, x ∉ V
    · obtain ⟨h, hh, u, hu, hgu⟩ := hg.2 _ (isPrimeDiv_inf_power hz hE hN hs hV hM hC.le (by
        rintro rfl x hx
        have h2 := hC.alg x hx
        rwa [Set.range_eq_empty, Subfield.closure_empty, sup_bot_eq] at h2) hne)
      have h2 : jac (fun i ↦ D (c i)) u = jac (fun i ↦ D (c i)) t * jac δ u :=
        hC.jac_chain (fun i ↦ (hD.der (c i)).mono le_rfl hE) fun i ↦ (hu i).2
      have h3 : g * jac (fun i ↦ D (c i)) t ^ m = h * jac (fun i ↦ D (c i)) u ^ m := by
        rw [h2, hgu]
        ring
      rw [h3]
      exact V.mul_mem hh.1 (V.pow_mem (hst u fun i ↦ (hu i).1) m)
    · push Not at hne
      exact V.mul_mem (hne g hg.1) (V.pow_mem (hst t fun i ↦ hne _ (hC.mem i)) m)
  obtain ⟨p, hp, hpx⟩ := h1
  exact ⟨p, hp.ne_zero, hpx⟩

end Forms

/-- An extension `E` of general type of `k` inside the function field of a power of the curve
`y² = z¹⁰ - 1` lies in the function field of a product of at most `d` of the factors, if `E` is
algebraic over a field that is generated by `d` elements over `k`. -/
theorem support_isGeneralType [CharZero Ω] (k : Subfield Ω) {N : ℕ} (z y : Fin N → Ω)
    (hz : AlgebraicIndependent k z) (hy : ∀ j, y j ^ 2 = z j ^ 10 - 1) (E : Subfield Ω)
    (hE : E ≤ k ⊔ Subfield.closure (Set.range z ∪ Set.range y)) (hG : IsGeneralType k E)
    (T : Finset Ω) (hT : ∀ x ∈ E, IsAlgebraic ↥(k ⊔ Subfield.closure (T : Set Ω)) x) :
    ∃ Δ : Finset (Fin N), Δ.card ≤ T.card ∧ E ≤ k ⊔ Subfield.closure (z '' Δ ∪ y '' Δ) := by
  classical
  have huniv : k ⊔ Subfield.closure (Set.range z ∪ Set.range y) = fldS k z y Set.univ := by
    rw [fldS, Set.image_univ, Set.image_univ]
  rw [huniv] at hE
  obtain ⟨-, d, t, δ, hC, m, -, halg⟩ := hG
  obtain ⟨D, hD⟩ := exists_coord_power hz hy
  have htE : ∀ i, t i ∈ fldS k z y Set.univ := fun i ↦ hE (hC.mem i)
  -- a transcendence basis that contains `t`
  obtain ⟨T', hT'z, hT'i, hT'alg⟩ := exists_algebraicIndependent_subset
    (k ⊔ Subfield.closure (Set.range t)) (Finset.univ.image z)
  obtain ⟨s, hsT, hsi⟩ := exists_enum T'
  replace hsi := hsi _ hT'i
  have hsE : ∀ i, s i ∈ fldS k z y Set.univ := by
    intro i
    have h1 : s i ∈ (T' : Set Ω) := hsT ▸ Set.mem_range_self i
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (hT'z h1)
    rw [← hj]
    exact z_mem_fldS (Set.mem_univ j)
  have hzalg : ∀ i, IsAlgebraic
      ↥((k ⊔ Subfield.closure (Set.range t)) ⊔ Subfield.closure (Set.range s)) (z i) := by
    intro i
    rw [hsT]
    exact hT'alg _ (Finset.mem_image_of_mem z (Finset.mem_univ i))
  have hti : AlgebraicIndependent k (Fin.append t s) := by
    have h1 := algebraicIndependent_append (F := k) (M := k ⊔ Subfield.closure (Set.range t))
      le_sup_left (fun i ↦ mem_sup_closure (Set.mem_range_self i)) hC.algebraicIndependent hsi
    have h2 := h1.comp (Sum.swap ∘ finSumFinEquiv.symm)
      (Sum.swap_leftInverse.injective.comp finSumFinEquiv.symm.injective)
    convert h2 using 1
    funext i
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i <;> simp
  have hmem : ∀ i, Fin.append t s i ∈ fldS k z y Set.univ := fun i ↦ by
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
    · rw [Fin.append_left]
      exact htE i
    · rw [Fin.append_right]
      exact hsE i
  have hle : (k ⊔ Subfield.closure (Set.range t)) ⊔ Subfield.closure (Set.range s) ≤
      k ⊔ Subfield.closure (Set.range (Fin.append t s)) := by
    refine sup_closure_le.2 ⟨sup_closure_le.2 ⟨le_sup_left, ?_⟩, ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact mem_sup_closure ⟨Fin.castAdd _ i, Fin.append_left _ _ i⟩
    · rintro _ ⟨i, rfl⟩
      exact mem_sup_closure ⟨Fin.natAdd _ i, Fin.append_right _ _ i⟩
  obtain ⟨δ', hC'⟩ := exists_coord (F := k) (k_le_fldS _) hmem hti fun x hx ↦ by
    let K := k ⊔ Subfield.closure (Set.range (Fin.append t s))
    have h1 : ∀ a ∈ K ⊔ Subfield.closure (Set.range z), IsAlgebraic K a := fun a ha ↦
      isAlgebraic_sup_closure (by rintro _ ⟨i, rfl⟩; exact isAlgebraic_mono hle (hzalg i)) ha
    have h2 := isAlgebraic_fldS hy Set.univ x hx
    rw [Set.image_univ] at h2
    exact isAlgebraic_trans le_sup_left h1 (isAlgebraic_mono (sup_le_sup_right le_sup_left _) h2)
  have hN : d + T'.card = N := hC'.card_eq hD
  -- a minor that is not zero
  obtain ⟨c, hc⟩ := exists_minor (A := Matrix.of fun i j ↦ D i (t j))
    (B := Matrix.of fun a i ↦ δ' (Fin.castAdd _ a) (z i)) (by
      ext a b
      have h1 := hD.chain (hC'.der (Fin.castAdd _ a)) (htE b)
      have h2 := hC'.dual (Fin.castAdd _ a) (Fin.castAdd _ b)
      rw [Fin.append_left] at h2
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp only [Matrix.of_apply]
      rw [Finset.sum_congr rfl fun i _ ↦ mul_comm (δ' _ (z i)) (D i (t b)), ← h1, h2]
      congr 1
      simp)
  have hJ : jac (fun i ↦ D (c i)) t ≠ 0 := hc
  let Δ := Finset.univ.image c
  have hform : ∀ g, RegForm k E δ m g →
      g * jac (fun i ↦ D (c i)) t ^ m ∈ fldS k z y (Δ : Set (Fin N)) := by
    intro g hg
    have hJE : jac (fun i ↦ D (c i)) t ∈ fldS k z y Set.univ :=
      jac_mem (V := (fldS k z y Set.univ).toSubring) fun i l ↦ hD.maps _ _ (htE l)
    refine mem_fldS_of_isAlgebraic hz hy
      (Subfield.mul_mem _ (hE hg.1) (Subfield.pow_mem _ hJE m)) fun j hj ↦ ?_
    have hcj : ∀ i, c i ≠ j := by
      rintro i rfl
      exact hj (Finset.mem_image_of_mem c (Finset.mem_univ i))
    refine form_isAlgebraic hz hy hD hE hC (s := s) hN (fun i ↦ isAlgebraic_mono ?_ (hzalg i)) c
      hcj hg
    exact sup_le_sup_right (sup_closure_le.2 ⟨hC.le, hC.range_subset⟩) _
  have hff : formField k E δ m ≤ fldS k z y (Δ : Set (Fin N)) := by
    refine sup_closure_le.2 ⟨k_le_fldS _, ?_⟩
    rintro _ ⟨g, g', hg, hg', h0, rfl⟩
    have h1 : g / g' = (g * jac (fun i ↦ D (c i)) t ^ m) / (g' * jac (fun i ↦ D (c i)) t ^ m) :=
      (mul_div_mul_right _ _ (pow_ne_zero m hJ)).symm
    rw [h1]
    exact Subfield.div_mem _ (hform g hg) (hform g' hg')
  refine ⟨Δ, ?_, fun x hx ↦ mem_fldS_of_isAlgebraic hz hy (hE hx) fun j hj ↦ ?_⟩
  · obtain ⟨r, hrT, -⟩ := exists_enum T
    refine (Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])).trans
      (card_le_of_isAlgebraic (s := r) hC.algebraicIndependent fun i ↦ ?_)
    rw [hrT]
    exact hT _ (hC.mem i)
  · refine isAlgebraic_mono (hff.trans (fldS_mono ?_)) (halg x hx)
    intro i hi hij
    rw [Set.mem_singleton_iff] at hij
    exact hj (hij ▸ hi)

end P0096
