module

public import Formalized.P0102.PropertyU.Statement
public import Formalized.P0102.V4.MatrixLemma
import Formalized.P0102.V4.PropertyU

/-!
# Property (U) with a constant implies property (U)

Let `K` be an algebraically closed globally valued field with an element of positive height, and
suppose that `K` has property (U) with a constant `c`: the points `x` over `K` satisfy only
`h(B(x)) < c * h(B(z)) + ε`. Suppose also that every globally valued field embeds into one in
which the defects of all ranks are finite. Then `K` has property (U).

The proof. Let `z`, `B`, `g` be given, and `δ > 0`. Enlarge the field of `z` to a field `U` with
finite defects. Take `γ` in `K` with `h(B(z)) + δ < ht γ < h(B(z)) + 2 δ` and put `κ = (γ, 1)`. The
matrix lemma (`P0102.GVFHeight.exists_matrices`) for the tuples `κ` and `B(z)` gives, for suitable
`n = k N`, a matrix `M` over `U` and `λ ≠ 0` such that `M` maps the monomials of `κ` to
`λ B(z) ^ n`, and the height of `M` is less than `n δ`. Let `z'` be `z` together with the entries
of `M` and `λ`. Property (U) with the constant `c` for `z'` and the tuple of the entries of `M`
gives a point over `K` at which the matrix `M'` has height less than `c n δ + δ` and the same
equations hold; here we may assume `c ≥ 0`. The converse of the matrix lemma
(`P0102.GVFHeight.height_sub_height_le`), over `K`, gives
`h(B(x)) ≤ ht γ + (h(M') + ρ log (1 + k)) / n < h(B(z)) + (4 + c) δ`. The constant `c` multiplies
only `δ`.

* `P0102.GVFHeight.PropertyUc.finite`: property (U) with a constant, for arbitrary finite index
  types.
* `P0102.GVFHeight.PropertyUc.exists_specialization`: the step that uses property (U) with a
  constant.
* `P0102.GVFHeight.PropertyUc.propertyU`: the statement.
-/

@[expose] public section

open MvPolynomial

universe w

namespace P0102

namespace GVFHeight

variable {e : ℝ} {K : Type w} [Field K] {H : GVFHeight e K}

/-- Property (U) with a constant for tuples and families of polynomials that are indexed by
arbitrary finite types. -/
theorem PropertyUc.finite {c : ℝ} (hU : H.PropertyUc c) {σ ι : Type*} [Finite σ] [Finite ι]
    {L : Type w} [Field L] (H' : GVFHeight e L) (f : K →+* L)
    (hf : ∀ {n : ℕ} (x : Fin n → K), H'.toFun (f ∘ x) = H.toFun x) (z : σ → L)
    (B : ι → MvPolynomial σ K) (g : MvPolynomial σ K) {ε : ℝ} (hε : 0 < ε)
    (hg : g.eval₂ f z ≠ 0) (hB : ∃ i, (B i).eval₂ f z ≠ 0) :
    ∃ x : σ → K, (∀ p : MvPolynomial σ K, p.eval₂ f z = 0 → p.eval x = 0) ∧ g.eval x ≠ 0 ∧
      H.height (fun i => (B i).eval x) < c * H'.height (fun i => (B i).eval₂ f z) + ε := by
  let es := Finite.equivFin σ
  let ei := (Finite.equivFin ι).symm
  have h1 (p : MvPolynomial σ K) : (rename es p).eval₂ f (z ∘ es.symm) = p.eval₂ f z := by
    rw [eval₂_rename]
    exact congrArg (fun y => p.eval₂ f y) (funext fun i => congrArg z (es.symm_apply_apply i))
  obtain ⟨i₀, hi₀⟩ := hB
  obtain ⟨x, hx, hgx, -, hlt⟩ := hU L H' f hf _ _ (z ∘ es.symm) (fun i => rename es (B (ei i)))
    (rename es g) ε hε (by rwa [h1]) ⟨ei.symm i₀, by rwa [h1, ei.apply_symm_apply]⟩
  have h2 (p : MvPolynomial σ K) : (rename es p).eval x = p.eval (x ∘ es) := eval_rename _ _ _
  refine ⟨x ∘ es, fun p hp => ?_, by rwa [← h2], ?_⟩
  · rw [← h2]
    exact hx _ ((h1 p).trans hp)
  · simp only [h1, h2] at hlt
    rw [← H.height_comp_equiv ei, ← H'.height_comp_equiv ei]
    exact hlt

/-- The step of the proof that uses property (U) with a constant. Let `z` be a tuple in an
extension `L` of `K`, let `B` be a tuple of polynomials and `b` a tuple over `K`, and let `M ≠ 0`
be a matrix over `L` with `M b = λ B(z) ^ [d]`, `λ ≠ 0`. Then there are a point `x` over `K` of
the locus of `z` and a matrix `M'` over `K` with `M' b = λ' B(x) ^ [d]`, `λ' ≠ 0`, such that the
height of `M'` is less than `c h(M) + δ`. -/
theorem PropertyUc.exists_specialization {c : ℝ} (hU : H.PropertyUc c) {L : Type w} [Field L]
    (H' : GVFHeight e L) (f : K →+* L)
    (hf : ∀ {n : ℕ} (x : Fin n → K), H'.toFun (f ∘ x) = H.toFun x) {q s d : ℕ} {κ : Type*}
    [Fintype κ] (z : Fin q → L) (g : MvPolynomial (Fin q) K) (hg : g.eval₂ f z ≠ 0)
    (B : Fin s → MvPolynomial (Fin q) K) (b : κ → K) {M : Matrix (Fin s) κ L} (hM0 : M ≠ 0)
    {lam : L} (hlam : lam ≠ 0)
    (hM : M.mulVec (fun o => f (b o)) = fun i => lam * (B i).eval₂ f z ^ d) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ x : Fin q → K, (∀ P : MvPolynomial (Fin q) K, P.eval₂ f z = 0 → P.eval x = 0) ∧
      g.eval x ≠ 0 ∧ ∃ (M' : Matrix (Fin s) κ K) (lam' : K), lam' ≠ 0 ∧
        M'.mulVec b = (fun i => lam' * (B i).eval x ^ d) ∧
        H.height (fun t : Fin s × κ => M' t.1 t.2) <
          c * H'.height (fun t : Fin s × κ => M t.1 t.2) + δ := by
  let σ := Fin q ⊕ ((Fin s × κ) ⊕ Unit)
  let y : σ → L := Sum.elim z (Sum.elim (fun t => M t.1 t.2) fun _ => lam)
  let XM (t : Fin s × κ) : MvPolynomial σ K := X (Sum.inr (Sum.inl t))
  let Xl : MvPolynomial σ K := X (Sum.inr (Sum.inr ()))
  let g' : MvPolynomial σ K := rename Sum.inl g * Xl
  let E (i : Fin s) : MvPolynomial σ K :=
    ∑ o, XM (i, o) * C (b o) - Xl * rename Sum.inl (B i) ^ d
  -- the values at the point `y`
  have h1 (P : MvPolynomial (Fin q) K) : (rename Sum.inl P).eval₂ f y = P.eval₂ f z :=
    eval₂_rename _ _ _ _
  have h2 (i : Fin s) : (E i).eval₂ f y = 0 := by
    have h := congrFun hM i
    simp only [Matrix.mulVec, dotProduct] at h
    simp only [E, XM, Xl, eval₂_sub, eval₂_sum, eval₂_mul, eval₂_X, eval₂_C, eval₂_pow, h1]
    exact sub_eq_zero.2 h
  have h3 : g'.eval₂ f y ≠ 0 := by
    simp only [g', Xl, eval₂_mul, eval₂_X, h1]
    exact mul_ne_zero hg hlam
  have h4 (t : Fin s × κ) : (XM t).eval₂ f y = M t.1 t.2 := eval₂_X _ _ _
  have h5 : ∃ t, (XM t).eval₂ f y ≠ 0 := by
    by_contra! hc
    exact hM0 (Matrix.ext fun i o => (h4 (i, o)).symm.trans (hc (i, o)))
  obtain ⟨x, hx, hgx, hlt⟩ := hU.finite H' f hf y XM g' hδ h3 h5
  -- the values at the point `x`
  have k1 (P : MvPolynomial (Fin q) K) : (rename Sum.inl P).eval x = P.eval (x ∘ Sum.inl) :=
    eval_rename _ _ _
  simp only [g', Xl, map_mul, eval_X, k1, mul_ne_zero_iff] at hgx
  refine ⟨x ∘ Sum.inl, fun P hP => ?_, hgx.1, Matrix.of fun i o => x (Sum.inr (Sum.inl (i, o))),
    x (Sum.inr (Sum.inr ())), hgx.2, ?_, ?_⟩
  · rw [← k1]
    exact hx _ ((h1 P).trans hP)
  · funext i
    have h := hx _ (h2 i)
    simp only [E, XM, Xl, map_sub, map_sum, map_mul, map_pow, eval_X, eval_C, k1] at h
    exact sub_eq_zero.1 h
  · simp only [h4, XM, eval_X] at hlt
    exact hlt

/-- Over an algebraically closed globally valued field with an element of positive height,
property (U) with a constant implies property (U), if every globally valued field embeds into one
with finite defects. -/
theorem PropertyUc.propertyU [IsAlgClosed K] {c : ℝ} (hU : H.PropertyUc c)
    (hpos : ∃ x, 0 < H.ht x)
    (hbig : ∀ (L : Type w) [Field L] (H' : GVFHeight e L),
      ∃ (U : Type w) (_ : Field U) (_ : IsAlgClosed U) (H'' : GVFHeight e U) (g : L →+* U),
        (∀ {n : ℕ} (x : Fin n → L), H''.toFun (g ∘ x) = H'.toFun x) ∧
          ∀ r : ℕ, 1 ≤ r → ∃ c, H''.DefectLE r c) : H.PropertyU := by
  intro L _ H' f hf q s z B g ε hε hg hB
  obtain ⟨x₀, hx₀⟩ := hpos
  obtain ⟨i₀, hi₀⟩ := hB
  -- the field `U` with finite defects
  obtain ⟨U, _, _, H'', g₀, hg₀, hfin⟩ := hbig L H'
  let f' : K →+* U := g₀.comp f
  have hf' {n : ℕ} (x : Fin n → K) : H''.toFun (f' ∘ x) = H.toFun x :=
    (hg₀ (f ∘ x)).trans (hf x)
  have h1 (p : MvPolynomial (Fin q) K) : p.eval₂ f' (g₀ ∘ z) = g₀ (p.eval₂ f z) :=
    (eval₂_comp_left g₀ f z p).symm
  have hh : H''.height (fun i => (B i).eval₂ f' (g₀ ∘ z)) =
      H'.height (fun i => (B i).eval₂ f z) := by
    simp only [h1]
    exact (H''.height_fin _).trans ((hg₀ _).trans (H'.height_fin _).symm)
  have hBU : (fun i => (B i).eval₂ f' (g₀ ∘ z)) ≠ 0 :=
    Function.ne_iff.2 ⟨i₀, by rw [h1]; exact (map_ne_zero g₀).2 hi₀⟩
  have hβ : 0 ≤ H'.height (fun i => (B i).eval₂ f z) :=
    H'.height_nonneg (Function.ne_iff.2 ⟨i₀, hi₀⟩)
  set β : ℝ := H'.height (fun i => (B i).eval₂ f z)
  -- the number `δ` and the tuple `κ`
  have hc : 0 < max c 0 + 4 := by positivity
  set δ : ℝ := ε / (max c 0 + 4) with hδ'
  have hδ : 0 < δ := div_pos hε hc
  have hεδ : ε = (max c 0 + 4) * δ := by rw [hδ']; field_simp
  obtain ⟨γ, hγ1, hγ2⟩ := H.exists_ht_mem_Ioo hx₀ (add_nonneg hβ hδ.le)
    (show β + δ < β + 2 * δ by linarith)
  have hγ0 : γ ≠ 0 := by
    rintro rfl
    rw [H.ht_zero] at hγ1
    linarith
  let κ : Fin (1 + 1) → K := ![γ, 1]
  have hκ (i : Fin (1 + 1)) : κ i ≠ 0 := by
    fin_cases i
    · exact hγ0
    · exact one_ne_zero
  have hκK : H.height κ = H.ht γ := H.height_fin _
  have hκU : H''.height (fun i => f' (κ i)) = H.ht γ := (H''.height_fin _).trans (hf' κ)
  -- the matrix over `U`
  obtain ⟨k, N, hk, hN, hall⟩ := H''.exists_matrices hfin (p := 1) (m := fun _ => 1)
    (s := fun _ => s) (fun _ i => f' (κ i)) (fun _ i => (map_ne_zero f').2 (hκ i))
    (fun _ i => (B i).eval₂ f' (g₀ ∘ z)) (fun _ => hBU) hδ
  obtain ⟨M, lam, hlam, hM, hu⟩ := hall 0
  have hM0 : M ≠ 0 := matrix_ne_zero_of_mulVec hM hlam (i := i₀) (by
    rw [h1]
    exact (map_ne_zero g₀).2 hi₀)
  -- the point over `K`
  obtain ⟨x, hx, hgx, M', lam', hlam', hM', hlt⟩ :=
    hU.exists_specialization H'' f' hf' (g₀ ∘ z) (g * B i₀)
      (by rw [eval₂_mul, h1, h1]
          exact mul_ne_zero ((map_ne_zero g₀).2 hg) ((map_ne_zero g₀).2 hi₀))
      B (monomialVec κ k N) hM0 hlam
      (by rw [← hM]; exact congrArg M.mulVec (funext fun o => map_monomialVec f' κ k N o)) hδ
  rw [map_mul, mul_ne_zero_iff] at hgx
  refine ⟨x, fun p hp => hx p (by rw [h1, hp, map_zero]), hgx.1, ⟨i₀, hgx.2⟩, ?_⟩
  -- the estimates
  have hlow := H.height_sub_height_le hκ (c := fun i => (B i).eval x)
    (Function.ne_iff.2 ⟨i₀, hgx.2⟩) hk hN hlam' hM'
  have hrho : H''.rho = H.rho := H.rho_eq_of_ringHom hf'
  have hR : 0 ≤ H.rho * Real.log (1 + (1 : ℕ) * k) :=
    mul_nonneg H.rho_nonneg (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
  have hn : (1 : ℝ) ≤ k * N := by exact_mod_cast Nat.mul_pos hk hN
  have hn0 : (0 : ℝ) < k * N := one_pos.trans_le hn
  have hMh : 0 ≤ H''.height (fun t : Fin s × Option (Fin 1 × Fin k) => M t.1 t.2) :=
    H''.height_nonneg fun h => hM0 (Matrix.ext fun i o => congrFun h (i, o))
  rw [hrho, hh, hκU, max_eq_right (by linarith), zero_add, div_lt_iff₀ hn0] at hu
  rw [hκK, le_div_iff₀ hn0] at hlow
  have h2 : c * H''.height (fun t : Fin s × Option (Fin 1 × Fin k) => M t.1 t.2) ≤
      max c 0 * (δ * (k * N)) := by
    refine (mul_le_mul_of_nonneg_right (le_max_left c 0) hMh).trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith) (le_max_right c 0)
  have h3 : δ ≤ δ * (k * N) := le_mul_of_one_le_right hδ.le hn
  have h4 : (H.height (fun i => (B i).eval x) - H.ht γ) * (k * N) <
      (max c 0 + 2) * δ * (k * N) := by linarith
  have h5 := lt_of_mul_lt_mul_right h4 hn0.le
  linarith

end GVFHeight

end P0102
