module

public import Formalized.P0038.Field.TriangularCorner
public import Formalized.Vendor.ClareLabMath.B0177.Realization.Denominators
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Field.ULift

/-!
# A division ring in which only hollow matrices are singular

Let `P` and `Q` be division rings of characteristic zero, `N` a `(P, Q)`-bimodule and `s` a nonzero
element of `N`. There is an evaluation of `N` in a division ring `L` that sends `s` to `1`, whose
image generates `L`, and under which only hollow square matrices over `N` become singular.

The proof uses the Sylvester matrix rank on the triangular ring of `N` from
`Formalized.P0038.Field.TriangularRank`. A theorem on Sylvester matrix ranks on algebras over a
field gives a homomorphism of the triangular ring to a von Neumann regular ring with a faithful
rank that induces the given one and whose values are again multiples of `1 / 2`. The corner of this
ring at the image of the first diagonal idempotent is a division ring that contains `L`.
-/

@[expose] public section

namespace P0038

open MulOpposite Matrix B0177 Triangular

universe u

variable {P Q N : Type u} [DivisionRing P] [DivisionRing Q] [AddCommGroup N] [Module P N]
  [Module Qᵐᵒᵖ N]

/-- An evaluation that sends some element to `1` restricts to an evaluation in the division ring
that its image generates. -/
theorem Evaluation.exists_restrict {L : Type u} [DivisionRing L] (ν : Evaluation P Q N L) {s : N}
    (hs : ν.symb s = 1) :
    ∃ ν' : Evaluation P Q N (Subfield.closure (Set.range ν.symb)),
      (∀ b, (ν'.symb b : L) = ν.symb b) ∧ Subfield.closure (Set.range ν'.symb) = ⊤ := by
  have hν (b : N) : ν.symb b ∈ Subfield.closure (Set.range ν.symb) :=
    Subfield.subset_closure ⟨b, rfl⟩
  have hl (p : P) : ν.left p ∈ Subfield.closure (Set.range ν.symb) := by
    have := ν.symb_smul p s
    rw [hs, mul_one] at this
    exact this ▸ hν _
  have hr (q : Q) : ν.right q ∈ Subfield.closure (Set.range ν.symb) := by
    have := ν.symb_op_smul q s
    rw [hs, one_mul] at this
    exact this ▸ hν _
  let ν' : Evaluation P Q N (Subfield.closure (Set.range ν.symb)) :=
    { left := ν.left.codRestrict _ hl
      right := ν.right.codRestrict _ hr
      symb := ν.symb.codRestrict _ hν
      symb_smul := fun p b => Subtype.ext (ν.symb_smul p b)
      symb_op_smul := fun q b => Subtype.ext (ν.symb_op_smul q b) }
  refine ⟨ν', fun b => rfl, eq_top_iff.2 fun x _ => ?_⟩
  have h : Subfield.closure (Set.range ν.symb) ≤
      (Subfield.closure (Set.range ν'.symb)).map (Subfield.closure (Set.range ν.symb)).subtype := by
    refine Subfield.closure_le.2 ?_
    rintro _ ⟨b, rfl⟩
    exact ⟨ν'.symb b, Subfield.subset_closure ⟨b, rfl⟩, rfl⟩
  obtain ⟨y, hy, hyx⟩ := h x.2
  rwa [← Subtype.ext hyx]

/-- A singular matrix over a division ring stays singular over every larger division ring. -/
theorem Triangular.not_isUnit_map {K L : Type u} [DivisionRing K] [DivisionRing L] (g : K →+* L)
    {n : ℕ} {M : Matrix (Fin n) (Fin n) K} (hM : ¬ IsUnit M) : ¬ IsUnit (M.map g) := by
  rintro ⟨V, hV⟩
  obtain ⟨x, hx, hxM⟩ := exists_vecMul_eq_zero hM
  have h : (g ∘ x) ᵥ* M.map g = 0 := by
    ext j
    exact (g.map_vecMul M x j).symm.trans (by rw [hxM]; exact map_zero g)
  have h' : g ∘ x = 0 := by
    have := congrArg (· ᵥ* (V⁻¹ : (Matrix (Fin n) (Fin n) L)ˣ).val) h
    rwa [← hV, Matrix.vecMul_vecMul, V.mul_inv, Matrix.vecMul_one, Matrix.zero_vecMul] at this
  exact hx (funext fun i => g.injective ((congrFun h' i).trans (map_zero g).symm))

/-- Let `N` be a bimodule over division rings `P` and `Q` of characteristic zero, and `s` a nonzero
element of `N`. There is an evaluation of `N` in a division ring that sends `s` to `1`, whose image
generates the division ring, and under which only hollow square matrices over `N` are singular. -/
theorem exists_evaluation {P Q N : Type u} [DivisionRing P] [DivisionRing Q] [CharZero P]
    [CharZero Q] [AddCommGroup N] [Module P N] [Module Qᵐᵒᵖ N] [SMulCommClass P Qᵐᵒᵖ N] {s : N}
    (hs : s ≠ 0) :
    ∃ (L : Type u) (_ : DivisionRing L) (ν : Evaluation P Q N L), ν.symb s = 1 ∧
      Subfield.closure (Set.range ν.symb) = ⊤ ∧
      ∀ (n : ℕ) (d : Matrix (Fin n) (Fin n) N), ¬ IsUnit (d.map ν.symb) → IsHollow P Q d := by
  let : Module ℚ N := Module.compHom N (algebraMap ℚ P)
  let : Algebra (ULift.{u} ℚ) (Triangular P Q N) := ULift.algebra' ℚ _
  obtain ⟨U, _, _, σ, f, hU, hσ, hf, hd⟩ := exists_algebra_denominators (ULift.{u} ℚ)
    (Triangular P Q N) Triangular.rank
  have hd : σ.HasDenominator 2 := hd 2 rank_hasDenominator
  have h (x : Triangular P Q N) : σ.rankOf (f.toRingHom x) = cost (Matrix.of fun _ _ => x :
      Matrix (Fin 1) (Fin 1) (Triangular P Q N)) / 2 :=
    hf (Matrix.of fun _ _ => x : RM (Triangular P Q N) 1 1)
  obtain ⟨L, _, ν, hν, hL⟩ := exists_evaluation_corner hU hσ hd f.toRingHom (s := s)
    (by
      rw [h]
      have := cost_inl_left_le (P := P) (Q := Q) (N := N)
      gcongr
      exact_mod_cast this)
    (by
      rw [h]
      have := cost_inl_right_le (P := P) (Q := Q) (N := N)
      gcongr
      exact_mod_cast this)
    (by
      rw [h]
      have := one_le_cost_inr (P := P) (Q := Q) hs
      gcongr
      exact_mod_cast this)
  obtain ⟨ν', h₁, h₂⟩ := ν.exists_restrict hν
  refine ⟨_, inferInstance, ν', Subtype.ext ((h₁ s).trans hν), h₂, fun n d hd' => ?_⟩
  have h₃ : ¬ IsUnit (d.map ν.symb) := by
    have := not_isUnit_map (Subfield.closure (Set.range ν.symb)).subtype hd'
    rwa [Matrix.map_map, show (Subfield.closure (Set.range ν.symb)).subtype ∘ ν'.symb = ν.symb from
      funext h₁] at this
  have h₄ := hL n d h₃
  rw [hf, rank_eq] at h₄
  refine isHollow_of_cost_lt ?_
  have : (cost (d.map TrivSqZeroExt.inr : Matrix (Fin n) (Fin n) (Triangular P Q N)) : ℝ) < n := by
    linarith
  exact_mod_cast this

end P0038
