module

public import Formalized.P0102.FunctionField.Restriction
public import Formalized.P0102.FunctionField.Frobenius
public import Formalized.P0102.StandardFields
public import Mathlib.FieldTheory.PurelyInseparable.Basic

/-!
# The defects of the fields `k(t)^alg` in positive characteristic

Let `k` be a field of characteristic `p > 0`. In the globally valued field `k(t)^alg`, where `t`
has the height `1`, every subspace of dimension `r` of `(k(t)^alg)^m` has, for every `ε > 0`, a
basis whose heights have a sum of at most the Plücker height of the subspace plus `ε`
(`P0102.heightAlgFun_defectLE`). For `k = 𝔽_p` this is the half on function fields of
Proposition 2.8 of the paper on P0102: the standard fields `𝔽_p(t)^alg[1]` have the defect `0`
(`P0102.defectLE_of_toStr_eq_stdF`).

The proof. Let `Y` be a matrix whose columns form a basis of the subspace. For large `b` the
`p ^ b`-th powers of the entries of `Y` are separable over `k(t)`, so they lie in a finite separable
extension `E` of `k(t)`. For subspaces that are defined over `E` there are bases whose heights have
a sum of at most the Plücker height plus a number that depends only on `E`, `m` and `r`
(`P0102.exists_forall_colSum_le`); this rests on the theorem of Birkhoff and Grothendieck for
`k(t)`. The matrices of the `p ^ b`-th powers of the entries of `Y` all have entries in `E`, and
the Frobenius map removes the error (`P0102.GVFHeight.DefectLE.of_frobenius`).

The paper proves the statement with the theorem of Riemann and Roch for vector bundles on the curve
with function field `E`, and it uses the Frobenius map in the same way.
-/

@[expose] public section

universe u

namespace P0102

open GVFHeight FirstOrder GaugedLogic

/-- In `k(t)^alg`, for a field `k` of characteristic `p`, the `p ^ b`-th powers of finitely many
elements are separable over `k(t)` for all large `b`. -/
theorem exists_forall_isSeparable_pow (k : Type u) [Field k] (p : ℕ) [ExpChar (AlgFun k) p]
    {ι : Type*} [Finite ι] (y : ι → AlgFun k) :
    ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ i, IsSeparable (RatFunc k) (y i ^ p ^ b) := by
  have := Fintype.ofFinite ι
  have : ExpChar (separableClosure (RatFunc k) (AlgFun k)) p :=
    RingHom.expChar _
      (algebraMap (separableClosure (RatFunc k) (AlgFun k)) (AlgFun k)).injective p
  have h1 (i : ι) : ∃ n : ℕ, IsSeparable (RatFunc k) (y i ^ p ^ n) := by
    obtain ⟨n, s, hs⟩ := IsPurelyInseparable.pow_mem
      (separableClosure (RatFunc k) (AlgFun k)) p (y i)
    exact ⟨n, mem_separableClosure_iff.1 (hs ▸ s.2)⟩
  choose n hn using h1
  refine ⟨Finset.univ.sup n, fun b hb i => ?_⟩
  have h2 : n i ≤ b := (Finset.le_sup (Finset.mem_univ i)).trans hb
  have h3 : y i ^ p ^ b = (y i ^ p ^ n i) ^ p ^ (b - n i) := by
    rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' h2]
  rw [h3]
  exact mem_separableClosure_iff.1 (pow_mem (mem_separableClosure_iff.2 (hn i)) _)

/-- Let `k` be a field of characteristic `p > 0`. In the globally valued field `k(t)^alg` every
subspace of dimension `r` has, for every `ε > 0`, a basis whose heights have a sum of at most the
Plücker height of the subspace plus `ε`. -/
theorem heightAlgFun_defectLE (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (r : ℕ) :
    (heightAlgFun k).DefectLE r 0 := by
  have : CharP (AlgFun k) p :=
    charP_of_injective_algebraMap (algebraMap k (AlgFun k)).injective p
  have : ExpChar (AlgFun k) p := ExpChar.prime Fact.out
  refine DefectLE.of_frobenius _ p (Fact.out : p.Prime).one_lt fun m Y hY => ?_
  obtain ⟨b₀, hb₀⟩ := exists_forall_isSeparable_pow k p fun q : Fin m × Fin r => Y q.1 q.2
  let E := IntermediateField.adjoin (RatFunc k)
    (Set.range fun q : Fin m × Fin r => Y q.1 q.2 ^ p ^ b₀)
  have : FiniteDimensional (RatFunc k) E :=
    IntermediateField.finiteDimensional_adjoin fun y _ => Algebra.IsIntegral.isIntegral y
  have : Algebra.IsSeparable (RatFunc k) E := by
    rw [IntermediateField.isSeparable_adjoin_iff_isSeparable]
    rintro _ ⟨q, rfl⟩
    exact hb₀ b₀ le_rfl q
  obtain ⟨c, hc⟩ := exists_forall_colSum_le k E m r
  refine ⟨c, fun b₁ => ⟨b₀ + b₁, Nat.le_add_left _ _, ?_⟩⟩
  have hmem (i : Fin m) (j : Fin r) : Y i j ^ p ^ (b₀ + b₁) ∈ E := by
    have h0 : Y i j ^ p ^ b₀ ∈ E := IntermediateField.subset_adjoin _ _ ⟨(i, j), rfl⟩
    rw [pow_add, pow_mul]
    exact pow_mem h0 _
  let Y' : Matrix (Fin m) (Fin r) E := Matrix.of fun i j => ⟨Y i j ^ p ^ (b₀ + b₁), hmem i j⟩
  have h1 : Y'.map (algebraMap E (AlgFun k)) = Y.map (· ^ p ^ (b₀ + b₁)) := rfl
  have h2 : LinearIndependent (AlgFun k) (Y.map (· ^ p ^ (b₀ + b₁))).col := by
    have h3 : Y.map (· ^ p ^ (b₀ + b₁)) = Y.map (iterateFrobenius (AlgFun k) p (b₀ + b₁)) :=
      Matrix.ext fun i j => (iterateFrobenius_def ..).symm
    rw [h3, linearIndependent_col_iff, minors_map]
    obtain ⟨f, hf⟩ := Function.ne_iff.1 (minors_ne_zero hY)
    exact Function.ne_iff.2 ⟨f, (map_ne_zero _).2 hf⟩
  rw [← h1] at h2 ⊢
  exact hc Y' h2

/-- The defect of the field `𝔽_p(t)^alg[1]` in rank `r` is `0`. -/
theorem heightStdF_defectLE (p : ℕ) [Fact p.Prime] (r : ℕ) : (heightStdF p).DefectLE r 0 :=
  heightAlgFun_defectLE (ZMod p) p r

/-- Equal structures are isomorphic. -/
theorem exists_emb_surjective {e : ℝ} {M N : Str.{0, 0, 0} (moduli e)}
    (h : M = N) : ∃ f : Emb gvf M N, Function.Surjective f := by
  subst h
  exact ⟨Emb.refl gvf M, fun x => ⟨x, rfl⟩⟩

/-- If two fields with global heights give the same structure, then they have the same defects. -/
theorem GVFHeight.DefectLE.of_toStr_eq {e : ℝ} {K L : Type} [Field K] [Field L]
    {H : GVFHeight e K} {H' : GVFHeight e L} (h : H.toStr = H'.toStr) {r : ℕ} {c : ℝ}
    (hL : H'.DefectLE r c) : H.DefectLE r c := by
  obtain ⟨f, hf⟩ := exists_emb_surjective h
  let φ : K →+* L := ringHomOfEmb f
  have hφ : ∀ {n : ℕ} (x : Fin n → K), H'.toFun (φ ∘ x) = H.toFun x := toFun_ringHomOfEmb f
  have hsurj : Function.Surjective φ := hf
  intro m Y hY ε hε
  have hY' : LinearIndependent L (Y.map φ).col := by
    rw [linearIndependent_col_iff, minors_map φ Y]
    obtain ⟨g, hg⟩ := Function.ne_iff.1 (minors_ne_zero hY)
    exact Function.ne_iff.2 ⟨g, (map_ne_zero _).2 hg⟩
  obtain ⟨C', hC', hle⟩ := hL m (Y.map φ) hY' ε hε
  choose C hC using fun i j => hsurj (C' i j)
  have h1 : (Matrix.of C).map φ = C' := Matrix.ext hC
  refine ⟨Matrix.of C, fun h0 => hC' ?_, ?_⟩
  · rw [← h1, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
  · rw [← h1, ← Matrix.map_mul, plucker_map hφ] at hle
    refine le_trans (le_of_eq ?_) hle
    exact Finset.sum_congr rfl fun j _ => (height_comp_ringHom hφ _).symm

/-- The half on function fields of Proposition 2.8 of the paper on P0102: a globally valued field
that is the standard field `𝔽_p(t)^alg[1]` has a defect of at most `ρ r log r` in rank `r`. Here
`ρ = 0`, and the defect is `0`. -/
theorem defectLE_of_toStr_eq_stdF {e : ℝ} {K : Type} [Field K] (h : GVFHeight e K) (p : ℕ)
    [Fact p.Prime] (he : 0 ≤ e) (hS : h.toStr = stdF p he) (r : ℕ) :
    h.DefectLE r (h.rho * r * Real.log r) := by
  have h1 : ((heightStdF p).ofLE he).DefectLE r 0 := heightStdF_defectLE p r
  have h2 : h.DefectLE r 0 := h1.of_toStr_eq hS
  refine h2.mono (mul_nonneg (mul_nonneg h.rho_nonneg (Nat.cast_nonneg r)) ?_)
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · exact Real.log_nonneg (by exact_mod_cast hr)

end P0102
