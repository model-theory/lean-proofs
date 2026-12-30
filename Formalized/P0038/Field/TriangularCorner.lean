module

public import Formalized.P0038.Field.TriangularRank
public import Formalized.Vendor.ClareLabMath.B0177.Rank.Corner
public import Formalized.Vendor.ClareLabMath.B0177.Rank.NullQuotient
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Evaluations in the corner of a regular ring

Let `T` be the triangular ring of a bimodule `N` over the division rings `P` and `Q`, with the
diagonal idempotents `e` and `f`, and let `T → U` be a homomorphism to a von Neumann regular ring
with a faithful Sylvester matrix rank whose values are multiples of `1 / 2`. Suppose that the
images of `e` and `f` have rank `1 / 2`, and that the image of some `s` in `N` has the same rank.
Then the corner `e U e` is a division ring, and `s` has an inverse `v` in `f U e`. The map
`b ↦ b v` is an evaluation of `N` in this division ring which sends `s` to `1`. If the image of a
square matrix `d` of size `n` is singular, then the rank of `d` in `U` is smaller than `n / 2`.
-/

@[expose] public section

namespace P0038

open MulOpposite Matrix B0177

universe u

namespace Triangular

section Idempotents

variable {U : Type u} [Ring U] (σ : SylvesterRank U)

/-- The rank is superadditive on orthogonal idempotents. -/
theorem rankOf_add_rankOf_le {a b : U} (ha : a * a = a) (hb : b * b = b) (hab : a * b = 0)
    (hba : b * a = 0) : σ.rankOf a + σ.rankOf b ≤ σ.rankOf (a + b) := by
  let A : RM U 1 1 := Matrix.of fun _ _ => a
  let B : RM U 1 1 := Matrix.of fun _ _ => b
  have h : fromBlocks A 0 0 B =
      fromRows A B * (Matrix.of fun _ _ => a + b : RM U 1 1) * fromCols A B := by
    ext (i | i) (j | j) <;> simp [Matrix.mul_apply, A, B, mul_add, ha, hb, hab, hba]
  rw [SylvesterRank.rankOf, SylvesterRank.rankOf, SylvesterRank.rankOf, ← σ.rankOn_fin,
    ← σ.rankOn_fin (Matrix.of fun _ _ => b), ← σ.rankOn_fromBlocks_zero, ← σ.rankOn_fin, h]
  exact (σ.rankOn_mul_le_left _ _).trans (σ.rankOn_mul_le_right _ _)

variable {σ} (hσ : σ.IsFaithful)
include hσ

theorem eq_zero_of_rankOf_le {a : U} (h : σ.rankOf a ≤ 0) : a = 0 :=
  congrFun (congrFun (hσ (Matrix.of fun _ _ => a : RM U 1 1)
    (le_antisymm h (σ.rank_nonneg _))) 0) 0

/-- An idempotent below another one of at most the same rank is equal to it. -/
theorem eq_of_rankOf_le {g h : U} (hg : g * g = g) (hh : h * h = h) (hgh : g * h = g)
    (hhg : h * g = g) (hle : σ.rankOf h ≤ σ.rankOf g) : g = h := by
  have h₁ := rankOf_add_rankOf_le σ (a := g) (b := h - g) hg
    (by rw [mul_sub, sub_mul, sub_mul, hh, hgh, hhg, hg, sub_self, sub_zero])
    (by rw [mul_sub, hgh, hg, sub_self]) (by rw [sub_mul, hhg, hg, sub_self])
  rw [add_sub_cancel] at h₁
  exact (sub_eq_zero.1 (eq_zero_of_rankOf_le hσ (a := h - g) (by linarith))).symm

/-- If the rank has values in the multiples of `1 / 2`, then nonzero elements have rank at least
`1 / 2`. -/
theorem half_le_rankOf (hd : σ.HasDenominator 2) {a : U} (ha : a ≠ 0) : 1 / 2 ≤ σ.rankOf a := by
  by_contra! h
  obtain ⟨z, hz⟩ := hd (Matrix.of fun _ _ => a : RM U 1 1)
  have hz' : 2 * σ.rankOf a = z := hz
  have hz₁ : (z : ℝ) < 1 := by linarith
  have hz₂ : z ≤ 0 := by
    have : z < 1 := by exact_mod_cast hz₁
    omega
  refine ha (eq_zero_of_rankOf_le hσ ?_)
  have : (z : ℝ) ≤ 0 := by exact_mod_cast hz₂
  linarith

/-- The corner of an idempotent of rank `1 / 2` in a regular ring has no singular elements except
zero. -/
theorem isUnit_or_eq_zero_corner (hU : IsVonNeumannRegular U) (hd : σ.HasDenominator 2) {e : U}
    (he : IsIdempotentElem e) (hr : σ.rankOf e ≤ 1 / 2) (a : he.Corner) : IsUnit a ∨ a = 0 := by
  by_cases h0 : a = 0
  · exact Or.inr h0
  obtain ⟨h₁, h₂⟩ := (Subsemigroup.mem_corner_iff he).1 a.2
  obtain ⟨b, hb⟩ := hU a.1
  have ha : 1 / 2 ≤ σ.rankOf a.1 := half_le_rankOf hσ hd fun h => h0 (Subtype.ext h)
  have hbe : e * b * e ∈ Subsemigroup.corner e :=
    mem_corner he (by rw [← mul_assoc, ← mul_assoc, he.eq]) (by rw [mul_assoc, he.eq])
  have hab : a.1 * (e * b * e) * a.1 = a.1 := by
    rw [mul_assoc e, ← mul_assoc a.1, h₂, mul_assoc a.1, mul_assoc b, h₁, ← mul_assoc, hb]
  have hl : a.1 * (e * b * e) = e := by
    refine eq_of_rankOf_le hσ ?_ he.eq ?_ ?_ (hr.trans (ha.trans ?_))
    · rw [← mul_assoc, hab]
    · rw [mul_assoc, mul_assoc (e * b), he.eq]
    · rw [← mul_assoc, h₁]
    · conv_lhs => rw [← hab]
      exact σ.rankOf_mul_le _ _
  have hr' : (e * b * e) * a.1 = e := by
    refine eq_of_rankOf_le hσ ?_ he.eq ?_ ?_ (hr.trans (ha.trans ?_))
    · rw [mul_assoc, ← mul_assoc a.1, hab]
    · rw [mul_assoc, h₂]
    · rw [← mul_assoc, ← mul_assoc, ← mul_assoc, he.eq]
    · conv_lhs => rw [← hab, mul_assoc]
      exact σ.rankOf_mul_le_right _ _
  exact Or.inl ⟨⟨a, ⟨_, hbe⟩, Subtype.ext hl, Subtype.ext hr'⟩, rfl⟩

end Idempotents

section Singular

variable {L : Type u} [DivisionRing L] {n : ℕ} {M : Matrix (Fin n) (Fin n) L}

/-- A singular square matrix over a division ring has a nonzero row in its left kernel. -/
theorem exists_vecMul_eq_zero (hM : ¬ IsUnit M) : ∃ x ≠ 0, x ᵥ* M = 0 := by
  by_contra! h
  have hinj : Function.Injective M.vecMulLinear :=
    (injective_iff_map_eq_zero _).2 fun x hx => by_contra fun h0 => h x h0 hx
  choose Y hY using fun i => LinearMap.injective_iff_surjective.1 hinj (Pi.single i 1)
  have hYM : (Matrix.of Y : Matrix (Fin n) (Fin n) L) * M = 1 := by
    ext i j
    rw [Matrix.mul_apply_eq_vecMul]
    exact (congrFun (hY i) j).trans Matrix.one_eq_pi_single.symm
  exact hM ⟨⟨M, Matrix.of Y, mul_eq_one_comm.1 hYM, hYM⟩, rfl⟩

/-- A Sylvester matrix rank on a division ring is smaller than the size on singular matrices. -/
theorem rank_add_one_le (τ : SylvesterRank L) (hM : ¬ IsUnit M) : τ.rank M + 1 ≤ n := by
  obtain ⟨x, hx, hxM⟩ := exists_vecMul_eq_zero hM
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  let y := (x i)⁻¹ • x
  have hyi : y i = 1 := inv_mul_cancel₀ hi
  have hyM : y ᵥ* M = 0 := by rw [Matrix.smul_vecMul, hxM, smul_zero]
  let G : RM L n n := vecMulVec (Pi.single i 1) y
  have hG : G * G = G := by
    rw [vecMulVec_mul_vecMulVec, dotProduct_single, hyi, mul_one, one_smul]
  have hGM : M = (1 - G) * M := by
    rw [Matrix.sub_mul, Matrix.one_mul, vecMulVec_mul, hyM, vecMulVec_zero, sub_zero]
  have h₁ : (1 : RM L 1 1) = (Matrix.of fun _ => y : RM L 1 n) * G *
      (Matrix.of fun j _ => (Pi.single i 1 : Fin n → L) j : RM L n 1) := by
    ext a b
    rw [Subsingleton.elim a b]
    simp [Matrix.mul_apply, G, vecMulVec_apply, Pi.single_apply, hyi]
  have h₂ : 1 ≤ τ.rank G := by
    rw [← τ.rank_one, h₁]
    exact (τ.rank_mul_le_left _ _).trans (τ.rank_mul_le_right _ _)
  have h₃ := τ.rank_add_rank_one_sub G hG
  have h₄ : τ.rank M ≤ τ.rank (1 - G) := by
    conv_lhs => rw [hGM]
    exact τ.rank_mul_le_left _ _
  linarith

end Singular

section Corner

variable {P Q N : Type u} [DivisionRing P] [DivisionRing Q] [AddCommGroup N] [Module P N]
  [Module Qᵐᵒᵖ N]

theorem inl_mul_inr (p : P) (q : Q) (b : N) :
    (TrivSqZeroExt.inl (p, q) * TrivSqZeroExt.inr b : Triangular P Q N) =
      TrivSqZeroExt.inr (p • b) :=
  TrivSqZeroExt.inl_mul_inr _ _

theorem inr_mul_inl (p : P) (q : Q) (b : N) :
    (TrivSqZeroExt.inr b * TrivSqZeroExt.inl (p, q) : Triangular P Q N) =
      TrivSqZeroExt.inr (op q • b) :=
  TrivSqZeroExt.inr_mul_inl _ _

theorem inl_mul_inl (p p' : P) (q q' : Q) :
    (TrivSqZeroExt.inl (p, q) * TrivSqZeroExt.inl (p', q') : Triangular P Q N) =
      TrivSqZeroExt.inl (p * p', q * q') :=
  TrivSqZeroExt.inl_mul_inl _ _ _

/-- Let `f` be a homomorphism of the triangular ring of `N` to a von Neumann regular ring `U` with a
faithful Sylvester matrix rank whose values are multiples of `1 / 2`. Suppose that the images of the
two diagonal idempotents have rank at most `1 / 2` and that the image of `s` has rank at least
`1 / 2`. Then there is an evaluation of `N` in a division ring that sends `s` to `1`, such that a
square matrix over `N` of size `n` with a singular image has rank less than `n / 2` in `U`. -/
theorem exists_evaluation_corner {U : Type u} [Ring U] {σ : SylvesterRank U}
    (hU : IsVonNeumannRegular U) (hσ : σ.IsFaithful) (hd : σ.HasDenominator 2)
    (f : Triangular P Q N →+* U) (hl : σ.rankOf (f (TrivSqZeroExt.inl (1, 0))) ≤ 1 / 2)
    (hr : σ.rankOf (f (TrivSqZeroExt.inl (0, 1))) ≤ 1 / 2) {s : N}
    (hs : 1 / 2 ≤ σ.rankOf (f (TrivSqZeroExt.inr s))) :
    ∃ (L : Type u) (_ : DivisionRing L) (ν : Evaluation P Q N L), ν.symb s = 1 ∧
      ∀ (n : ℕ) (d : Matrix (Fin n) (Fin n) N), ¬ IsUnit (d.map ν.symb) →
        σ.rank ((d.map TrivSqZeroExt.inr : Matrix (Fin n) (Fin n) (Triangular P Q N)).map f) <
          n / 2 := by
  let a : P →+ U :=
    { toFun p := f (TrivSqZeroExt.inl (p, 0))
      map_zero' := map_zero f
      map_add' p p' := by
        rw [← map_add, ← TrivSqZeroExt.inl_add, Prod.mk_add_mk, add_zero] }
  let c : Q →+ U :=
    { toFun q := f (TrivSqZeroExt.inl (0, q))
      map_zero' := map_zero f
      map_add' q q' := by
        rw [← map_add, ← TrivSqZeroExt.inl_add, Prod.mk_add_mk, add_zero] }
  let u : N →+ U :=
    { toFun b := f (TrivSqZeroExt.inr b)
      map_zero' := map_zero f
      map_add' b b' := by rw [← map_add, ← TrivSqZeroExt.inr_add] }
  have haa (p p' : P) : a p * a p' = a (p * p') :=
    (map_mul f _ _).symm.trans (congrArg f ((inl_mul_inl _ _ _ _).trans (by rw [mul_zero])))
  have hcc (q q' : Q) : c q * c q' = c (q * q') :=
    (map_mul f _ _).symm.trans (congrArg f ((inl_mul_inl _ _ _ _).trans (by rw [mul_zero])))
  have hau (p : P) (b : N) : a p * u b = u (p • b) :=
    (map_mul f _ _).symm.trans (congrArg f (inl_mul_inr _ _ _))
  have huc (q : Q) (b : N) : u b * c q = u (op q • b) :=
    (map_mul f _ _).symm.trans (congrArg f (inr_mul_inl _ _ _))
  have hEu (b : N) : a 1 * u b = u b := by rw [hau, one_smul]
  have huF (b : N) : u b * c 1 = u b := by rw [huc, op_one, one_smul]
  have he : IsIdempotentElem (a 1) := by rw [IsIdempotentElem, haa, one_mul]
  -- the inverse of the image of `s`
  obtain ⟨v, hvE, hFv, hsvs⟩ : ∃ v, v * a 1 = v ∧ c 1 * v = v ∧ u s * v * u s = u s := by
    obtain ⟨w, hw⟩ := hU (u s)
    refine ⟨c 1 * w * a 1, ?_, ?_, ?_⟩
    · rw [mul_assoc, haa, one_mul]
    · rw [← mul_assoc, ← mul_assoc, hcc, one_mul]
    · rw [mul_assoc, mul_assoc _ (a 1), hEu, ← mul_assoc, ← mul_assoc, huF, hw]
  have hsv : u s * v = a 1 := by
    refine eq_of_rankOf_le hσ ?_ he.eq ?_ ?_ (hl.trans (hs.trans ?_))
    · rw [← mul_assoc, hsvs]
    · rw [mul_assoc, hvE]
    · rw [← mul_assoc, hEu]
    · conv_lhs => rw [show f (TrivSqZeroExt.inr s) = u s from rfl, ← hsvs]
      exact σ.rankOf_mul_le _ _
  have hvs : v * u s = c 1 := by
    refine eq_of_rankOf_le hσ ?_ (by rw [hcc, one_mul]) ?_ ?_ (hr.trans (hs.trans ?_))
    · rw [mul_assoc, ← mul_assoc (u s), hsvs]
    · rw [mul_assoc, huF]
    · rw [← mul_assoc, hFv]
    · conv_lhs => rw [show f (TrivSqZeroExt.inr s) = u s from rfl, ← hsvs, mul_assoc]
      exact σ.rankOf_mul_le_right _ _
  have hvu (b : N) : u b * v * u s = u b := by rw [mul_assoc, hvs, huF]
  -- the corner is a division ring
  have hE : σ.rankOf (a 1) = 1 / 2 := by
    refine le_antisymm hl (hs.trans ?_)
    rw [show f (TrivSqZeroExt.inr s) = a 1 * u s from (hEu s).symm]
    exact σ.rankOf_mul_le _ _
  have hpos : 0 < σ.rankOf (cornerVal he 1) := by
    rw [cornerVal_one, hE]
    norm_num
  have : Nontrivial he.Corner := by
    refine ⟨⟨1, 0, fun h => hpos.ne' ?_⟩⟩
    rw [h, map_zero, σ.rankOf_zero]
  let : DivisionRing he.Corner :=
    DivisionRing.ofIsUnitOrEqZero (isUnit_or_eq_zero_corner hσ hU hd he hl)
  let ν : Evaluation P Q N he.Corner :=
    { left :=
        { toFun p := ⟨a p, mem_corner he (by rw [haa, one_mul]) (by rw [haa, mul_one])⟩
          map_one' := rfl
          map_mul' p p' := Subtype.ext (haa p p').symm
          map_zero' := Subtype.ext (map_zero a)
          map_add' p p' := Subtype.ext (map_add a p p') }
      right :=
        { toFun q := ⟨u s * c q * v, mem_corner he (by rw [← mul_assoc, ← mul_assoc, hEu])
            (by rw [mul_assoc, hvE])⟩
          map_one' := Subtype.ext (by
            change u s * c 1 * v = a 1
            rw [huF, hsv])
          map_mul' q q' := Subtype.ext (by
            change u s * c (q * q') * v = u s * c q * v * (u s * c q' * v)
            rw [← mul_assoc, ← mul_assoc, mul_assoc _ v, hvs, mul_assoc _ _ (c 1), hcc, mul_one,
              mul_assoc _ (c q), hcc])
          map_zero' := Subtype.ext (by
            change u s * c 0 * v = 0
            rw [map_zero, mul_zero, zero_mul])
          map_add' q q' := Subtype.ext (by
            change u s * c (q + q') * v = u s * c q * v + u s * c q' * v
            rw [map_add, mul_add, add_mul]) }
      symb :=
        { toFun b := ⟨u b * v, mem_corner he (by rw [← mul_assoc, hEu]) (by rw [mul_assoc, hvE])⟩
          map_zero' := Subtype.ext (by
            change u 0 * v = 0
            rw [map_zero, zero_mul])
          map_add' b b' := Subtype.ext (by
            change u (b + b') * v = u b * v + u b' * v
            rw [map_add, add_mul]) }
      symb_smul := fun p b => Subtype.ext (by
        change u (p • b) * v = a p * (u b * v)
        rw [← mul_assoc, hau])
      symb_op_smul := fun q b => Subtype.ext (by
        change u (op q • b) * v = u b * v * (u s * c q * v)
        rw [← mul_assoc, ← mul_assoc, hvu, huc]) }
  refine ⟨he.Corner, inferInstance, ν, Subtype.ext hsv, fun n d h => ?_⟩
  have h₁ := rank_add_one_le (σ.comapScaled (cornerVal he) hpos) h
  rw [SylvesterRank.comapScaled_rank, cornerVal_one, hE] at h₁
  have h₂ : (d.map TrivSqZeroExt.inr : Matrix (Fin n) (Fin n) (Triangular P Q N)).map f =
      ((d.map ν.symb).map (cornerVal he)) * Matrix.diagonal fun _ => u s := by
    ext i j
    rw [Matrix.mul_diagonal]
    exact (hvu (d i j)).symm
  have h₃ := σ.rank_mul_le_left ((d.map ν.symb).map (cornerVal he)) (Matrix.diagonal fun _ => u s)
  rw [← h₂] at h₃
  linarith

end Corner

end Triangular

end P0038
