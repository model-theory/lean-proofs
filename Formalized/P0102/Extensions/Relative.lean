module

public import Formalized.P0102.Extensions.Finite
public import Formalized.P0102.UltraproductField

/-!
# An extension with short bases for all subspaces over the small field

Assume the statement `P0102.HasPlaneLift` on planes. Then every globally valued field `L`, of any
cardinality, has an algebraically closed extension `U` such that every subspace of dimension `r`
of a space `L ^ m` has, for every `ε > 0`, a basis over `U` whose heights have a sum of at most
the Plücker height plus `c_r ρ + ε` (`P0102.GVFHeight.exists_extension_relative`).

The field `U` is an ultraproduct. Its index set consists of the pairs of a finite set `T` of
matrices over `L` and a natural number `n`. The factor of `(T, n)` is an extension of a countable
subfield of `L` that contains the entries of the matrices of `T`, with bases for their column
spaces up to `1 / (n + 1)`. The ultrafilter contains the sets of all pairs above a given pair.
An element `a` of `L` is mapped to the class of the family that is `a` in the factors whose
subfield contains `a`, and `0` in the others. The entries of the bases are bounded because every
vector of a basis has an entry `1`.
-/

@[expose] public section

universe w

open FirstOrder GaugedLogic MvPolynomial Filter Topology

namespace P0102

open scoped Matrix

/-! ### Two polynomial identities for matrices -/

section Poly

/-- The variables for the entries of three matrices `Y`, `Q` and `B`. -/
abbrev PolyVar (m r : ℕ) : Type := (Fin m × Fin r) ⊕ (Fin r × Fin m) ⊕ (Fin m × Fin r)

/-- The matrix of the variables for `Y`. -/
noncomputable def polyY (m r : ℕ) : Matrix (Fin m) (Fin r) (MvPolynomial (PolyVar m r) ℤ) :=
  Matrix.of fun a k => X (Sum.inl (a, k))

/-- The matrix of the variables for `Q`. -/
noncomputable def polyQ (m r : ℕ) : Matrix (Fin r) (Fin m) (MvPolynomial (PolyVar m r) ℤ) :=
  Matrix.of fun k a => X (Sum.inr (Sum.inl (k, a)))

/-- The matrix of the variables for `B`. -/
noncomputable def polyB (m r : ℕ) : Matrix (Fin m) (Fin r) (MvPolynomial (PolyVar m r) ℤ) :=
  Matrix.of fun a k => X (Sum.inr (Sum.inr (a, k)))

/-- The values of the variables at three matrices. -/
def assign {m r : ℕ} {R : Type*} (Y : Matrix (Fin m) (Fin r) R) (Q : Matrix (Fin r) (Fin m) R)
    (B : Matrix (Fin m) (Fin r) R) : PolyVar m r → R :=
  Sum.elim (fun q => Y q.1 q.2) (Sum.elim (fun q => Q q.1 q.2) fun q => B q.1 q.2)

theorem aeval_relation {m r : ℕ} {R : Type*} [CommRing R] (Y : Matrix (Fin m) (Fin r) R)
    (Q : Matrix (Fin r) (Fin m) R) (B : Matrix (Fin m) (Fin r) R) (a : Fin m) (b : Fin r) :
    aeval (assign Y Q B) ((polyY m r * (polyQ m r * polyB m r) - polyB m r) a b) =
      (Y * (Q * B) - B) a b := by
  simp [polyY, polyQ, polyB, assign, Matrix.mul_apply, map_sum]

theorem aeval_det {m r : ℕ} {R : Type*} [CommRing R] (Y : Matrix (Fin m) (Fin r) R)
    (Q : Matrix (Fin r) (Fin m) R) (B : Matrix (Fin m) (Fin r) R) :
    aeval (assign Y Q B) (polyQ m r * polyB m r).det = (Q * B).det := by
  rw [AlgHom.map_det]
  congr 1
  ext k l
  simp [polyQ, polyB, assign, Matrix.mul_apply, map_sum]

end Poly

/-- The index set of the ultraproduct: the pairs of a finite set of matrices and a natural
number. -/
abbrev Index (L : Type w) : Type w := Finset (Mat L) × ℕ

namespace GVFHeight

variable {e : ℝ} {L : Type w} [Field L]

theorem Ext.ht_hom {H : GVFHeight e L} (X : Ext H) (x : L) : X.height.ht (X.hom x) = H.ht x :=
  (H.toEmb X.height X.hom X.toFun_hom).gauge_apply x

/-- An algebraically closed globally valued field has an algebraically closed extension in which
all subspaces over the small field have bases with small sums of heights. -/
theorem exists_extension_relative_of_isAlgClosed (hL : HasPlaneLift.{w}) [IsAlgClosed L]
    (H : GVFHeight e L) :
    ∃ (U : Type w) (_ : Field U) (_ : IsAlgClosed U) (H' : GVFHeight e U) (g : L →+* U),
      (∀ {n : ℕ} (x : Fin n → L), H'.toFun (g ∘ x) = H.toFun x) ∧
      ∀ (m r : ℕ) (Y : Matrix (Fin m) (Fin r) L), LinearIndependent L Y.col →
        ∀ ε : ℝ, 0 < ε →
        ∃ C : Matrix (Fin r) (Fin r) U, C.det ≠ 0 ∧
          H'.colSum (Y.map g * C) ≤ H.plucker Y + siegelConst r * H.rho + ε := by
  classical
  -- the factors
  have hstage (j : Index L) :=
    exists_stage hL H j.1 (ε := 1 / ((j.2 : ℝ) + 1)) (by positivity)
  choose K₀ _ i E hX using hstage
  have hX' (j : Index L) (m r : ℕ) (Y : Matrix (Fin m) (Fin r) L)
      (h : (⟨m, r, Y⟩ : Mat L) ∈ j.1) :
      ∃ Y₀ : Matrix (Fin m) (Fin r) (K₀ j), Y₀.map (i j) = Y ∧
        (LinearIndependent L Y.col → ∃ B, (E j).height.IsGoodBasis (Y₀.map (E j).hom)
          (H.plucker Y + siegelConst r * H.rho + 1 / ((j.2 : ℝ) + 1)) B) :=
    hX j ⟨m, r, Y⟩ h
  -- the ultrafilter
  let D : Ultrafilter (Index L) := Ultrafilter.of atTop
  have hD (t : Mat L) (n : ℕ) : ∀ᶠ j in (D : Filter (Index L)), t ∈ j.1 ∧ n ≤ j.2 := by
    have h1 : {j : Index L | (({t} : Finset (Mat L)), n) ≤ j} ∈
        (atTop : Filter (Index L)) := mem_atTop _
    have h2 : ∀ᶠ j in (D : Filter (Index L)), (({t} : Finset (Mat L)), n) ≤ j :=
      Ultrafilter.of_le atTop h1
    exact h2.mono fun j hj => ⟨Finset.singleton_subset_iff.1 hj.1, hj.2⟩
  have hel (a : L) : ∀ᶠ j in (D : Filter (Index L)), a ∈ Set.range (i j) :=
    (hD ⟨1, 1, Matrix.of fun _ _ => a⟩ 0).mono fun j hj => by
      obtain ⟨Y₀, hY₀, -⟩ := hX' j 1 1 _ hj.1
      exact ⟨Y₀ 0 0, congrFun (congrFun hY₀ 0) 0⟩
  -- the images of the elements of `L` in the factors
  let p (j : Index L) (a : L) : (E j).F :=
    if h : a ∈ Set.range (i j) then (E j).hom h.choose else 0
  have hp (j : Index L) (b : K₀ j) : p j (i j b) = (E j).hom b := by
    have h : i j b ∈ Set.range (i j) := ⟨b, rfl⟩
    simp only [p, h, ↓reduceDIte]
    exact congrArg _ ((i j).injective h.choose_spec)
  have hht (j : Index L) (a : L) : (E j).height.ht (p j a) ≤ H.ht a := by
    by_cases h : a ∈ Set.range (i j)
    · obtain ⟨b, rfl⟩ := h
      rw [hp, (E j).ht_hom, comap_ht]
    · simp only [p, h, ↓reduceDIte]
      rw [ht_zero]
      exact H.ht_nonneg a
  let seq (a : L) : BddSeq (fun j => (E j).height.toStr) D :=
    ⟨fun j => p j a, H.ht a, .of_forall fun j => hht j a⟩
  -- identities between elements of `L` hold for their classes
  have haeval {k : ℕ} (a : Fin k → L) (P : MvPolynomial (Fin k) ℤ) (hP : aeval a P = 0) :
      aeval (fun s => Ultraproduct.mk (seq (a s))) P = 0 := by
    rw [aeval_mk_eq_zero_iff]
    filter_upwards [eventually_all.2 fun s => hel (a s)] with j hj
    choose b hb using hj
    have h1 : (fun s => (seq (a s)).eval j) = fun s => (E j).hom (b s) :=
      funext fun s => (congrArg (p j) (hb s)).symm.trans (hp j (b s))
    have h2 : aeval (fun s => (E j).hom (b s)) P = (E j).hom (aeval b P) :=
      (comp_aeval_apply b (E j).hom.toIntAlgHom P).symm
    have h3 : i j (aeval b P) = aeval a P := by
      rw [← funext hb]
      exact comp_aeval_apply b (i j).toIntAlgHom P
    rw [h1, h2, (i j).injective (h3.trans (hP.trans (map_zero _).symm)), map_zero]
  let g : L →+* Ultraproduct (fun j => (E j).height.toStr) D :=
    { toFun := fun a => Ultraproduct.mk (seq a)
      map_one' := by
        have h := haeval ![(1 : L)] (X 0 - 1) (by simp)
        rw [map_sub, aeval_X, map_one] at h
        exact sub_eq_zero.1 h
      map_mul' := fun x y => by
        have h := haeval ![x, y, x * y] (X 0 * X 1 - X 2) (by simp)
        rw [map_sub, map_mul, aeval_X, aeval_X, aeval_X] at h
        exact (sub_eq_zero.1 h).symm
      map_zero' := by
        have h := haeval ![(0 : L)] (X 0) (by simp)
        rw [aeval_X] at h
        exact h
      map_add' := fun x y => by
        have h := haeval ![x, y, x + y] (X 0 + X 1 - X 2) (by simp)
        rw [map_sub, map_add, aeval_X, aeval_X, aeval_X] at h
        exact (sub_eq_zero.1 h).symm }
  have hg {n : ℕ} (x : Fin n → L) :
      (GVFHeight.ultraproduct (fun j => (E j).height) D).toFun (g ∘ x) = H.toFun x := by
    have h1 := tendsto_toFun_mk (H := fun j => (E j).height) (D := D) fun k => seq (x k)
    refine tendsto_nhds_unique h1 (Tendsto.congr' ?_ tendsto_const_nhds)
    filter_upwards [eventually_all.2 fun k => hel (x k)] with j hj
    choose b hb using hj
    have h2 : (fun k => (seq (x k)).eval j) = (E j).hom ∘ b :=
      funext fun k => (congrArg (p j) (hb k)).symm.trans (hp j (b k))
    rw [h2, (E j).toFun_hom, comap_toFun]
    exact congrArg _ (funext hb).symm
  refine ⟨_, _, isAlgClosed_ultraproduct, GVFHeight.ultraproduct (fun j => (E j).height) D, g,
    hg, fun m r Y hY ε hε => ?_⟩
  -- the bases in the factors
  obtain ⟨Q, hQ⟩ := exists_mul_eq_one hY
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  have key (j : Index L) (hj : (⟨m, r, Y⟩ : Mat L) ∈ j.1) :
      ∃ B, (E j).height.IsGoodBasis (Y.map (p j))
        (H.plucker Y + siegelConst r * H.rho + 1 / ((j.2 : ℝ) + 1)) B := by
    obtain ⟨Y₀, hY₀, h⟩ := hX' j m r Y hj
    obtain ⟨B, hB⟩ := h hY
    have h1 : Y₀.map (E j).hom = Y.map (p j) := by
      ext a b
      rw [Matrix.map_apply, Matrix.map_apply, ← hY₀]
      exact (hp j _).symm
    exact ⟨B, h1 ▸ hB⟩
  let Bj (j : Index L) : Matrix (Fin m) (Fin r) (E j).F :=
    if h : (⟨m, r, Y⟩ : Mat L) ∈ j.1 then (key j h).choose else 0
  have hBj (j : Index L) (h : (⟨m, r, Y⟩ : Mat L) ∈ j.1) :
      (E j).height.IsGoodBasis (Y.map (p j))
        (H.plucker Y + siegelConst r * H.rho + 1 / ((j.2 : ℝ) + 1)) (Bj j) := by
    simp only [Bj, h, ↓reduceDIte]
    exact (key j h).choose_spec
  have hbd (a : Fin m) (b : Fin r) : ∀ᶠ j in (D : Filter (Index L)),
      (E j).height.ht (Bj j a b) ≤ H.plucker Y + siegelConst r * H.rho + 1 :=
    (hD ⟨m, r, Y⟩ 0).mono fun j hj => ((hBj j hj.1).ht_le a b).trans (by
      have h1 : (0 : ℝ) ≤ j.2 := Nat.cast_nonneg _
      have h2 : 1 / ((j.2 : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      linarith)
  let seqB (a : Fin m) (b : Fin r) : BddSeq (fun j => (E j).height.toStr) D :=
    ⟨fun j => Bj j a b, _, hbd a b⟩
  let Bm : Matrix (Fin m) (Fin r) (Ultraproduct (fun j => (E j).height.toStr) D) :=
    Matrix.of fun a b => Ultraproduct.mk (seqB a b)
  let A : PolyVar m r → BddSeq (fun j => (E j).height.toStr) D :=
    assign (Matrix.of fun a k => seq (Y a k)) (Matrix.of fun k a => seq (Q k a))
      (Matrix.of fun a b => seqB a b)
  have hA : (fun s => Ultraproduct.mk (A s)) = assign (Y.map g) (Q.map g) Bm := by
    funext s
    rcases s with q | q | q <;> rfl
  have hAj (j : Index L) :
      (fun s => (A s).eval j) = assign (Y.map (p j)) (Q.map (p j)) (Bj j) := by
    funext s
    rcases s with q | q | q <;> rfl
  have hG : ∀ᶠ j in (D : Filter (Index L)),
      (⟨m, r, Y⟩ : Mat L) ∈ j.1 ∧ (⟨r, m, Q⟩ : Mat L) ∈ j.1 ∧ N ≤ j.2 :=
    ((hD ⟨m, r, Y⟩ N).and (hD ⟨r, m, Q⟩ 0)).mono fun j h => ⟨h.1.1, h.2.1, h.1.2⟩
  have hfact (j : Index L) (h1 : (⟨m, r, Y⟩ : Mat L) ∈ j.1)
      (h2 : (⟨r, m, Q⟩ : Mat L) ∈ j.1) : Q.map (p j) * Y.map (p j) = 1 := by
    obtain ⟨Y₀, hY₀, -⟩ := hX' j m r Y h1
    obtain ⟨Q₀, hQ₀, -⟩ := hX' j r m Q h2
    have e1 : Y.map (p j) = Y₀.map (E j).hom := by
      ext a b
      rw [Matrix.map_apply, Matrix.map_apply, ← hY₀]
      exact hp j _
    have e2 : Q.map (p j) = Q₀.map (E j).hom := by
      ext a b
      rw [Matrix.map_apply, Matrix.map_apply, ← hQ₀]
      exact hp j _
    have e3 : Q₀ * Y₀ = 1 := by
      refine Matrix.map_injective (i j).injective ?_
      beta_reduce
      rw [Matrix.map_mul, hY₀, hQ₀, hQ, Matrix.map_one _ (map_zero _) (map_one _)]
    rw [e1, e2, ← Matrix.map_mul, e3, Matrix.map_one _ (map_zero _) (map_one _)]
  -- the basis in the ultraproduct
  have hrel : Y.map g * (Q.map g * Bm) = Bm := by
    rw [← sub_eq_zero]
    ext a b
    have h0 : aeval (fun s => Ultraproduct.mk (A s))
        ((polyY m r * (polyQ m r * polyB m r) - polyB m r) a b) = 0 := by
      rw [aeval_mk_eq_zero_iff]
      filter_upwards [hG] with j hj
      rw [hAj j, aeval_relation]
      obtain ⟨⟨C, hC, hYC⟩, -, -⟩ := hBj j hj.1
      rw [← hYC, ← Matrix.mul_assoc (Q.map (p j)), hfact j hj.1 hj.2.1, Matrix.one_mul,
        sub_self]
      rfl
    rw [hA, aeval_relation] at h0
    exact h0
  have hdet : (Q.map g * Bm).det ≠ 0 := by
    intro h0
    have h1 : aeval (fun s => Ultraproduct.mk (A s)) (polyQ m r * polyB m r).det = 0 := by
      rw [hA, aeval_det]
      exact h0
    rw [aeval_mk_eq_zero_iff] at h1
    obtain ⟨j, hj, h2⟩ := (hG.and h1).exists
    rw [hAj j, aeval_det] at h2
    obtain ⟨⟨C, hC, hYC⟩, -, -⟩ := hBj j hj.1
    rw [← hYC, ← Matrix.mul_assoc, hfact j hj.1 hj.2.1, Matrix.one_mul] at h2
    exact hC h2
  refine ⟨Q.map g * Bm, hdet, ?_⟩
  rw [hrel]
  have h1 : Tendsto (fun j => ∑ b, (E j).height.height fun a => Bj j a b) D
      (𝓝 (∑ b, (GVFHeight.ultraproduct (fun j => (E j).height) D).height fun a => Bm a b)) :=
      by
    refine tendsto_finsetSum _ fun b _ => ?_
    have h2 := tendsto_toFun_mk (H := fun j => (E j).height) (D := D) fun a => seqB a b
    simp only [height_fin]
    exact h2
  refine le_of_tendsto h1 ?_
  filter_upwards [hG] with j hj
  refine (hBj j hj.1).2.1.trans ?_
  have h3 : 1 / ((j.2 : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hj.2.2)
  linarith

/-- Every globally valued field has an algebraically closed extension in which all subspaces over
the small field have bases with small sums of heights. -/
theorem exists_extension_relative (hL : HasPlaneLift.{w}) (H : GVFHeight e L) :
    ∃ (U : Type w) (_ : Field U) (_ : IsAlgClosed U) (H' : GVFHeight e U) (g : L →+* U),
      (∀ {n : ℕ} (x : Fin n → L), H'.toFun (g ∘ x) = H.toFun x) ∧
      ∀ (m r : ℕ) (Y : Matrix (Fin m) (Fin r) L), LinearIndependent L Y.col →
        ∀ ε : ℝ, 0 < ε →
        ∃ C : Matrix (Fin r) (Fin r) U, C.det ≠ 0 ∧
          H'.colSum (Y.map g * C) ≤ H.plucker Y + siegelConst r * H.rho + ε := by
  obtain ⟨H₁, hH₁⟩ := H.exists_algebraicClosure
  obtain ⟨U, _, hU, H', g, hg, h⟩ := exists_extension_relative_of_isAlgClosed hL H₁
  refine ⟨U, _, hU, H', g.comp (algebraMap L (AlgebraicClosure L)),
    fun x => (hg _).trans (hH₁ x), fun m r Y hY ε hε => ?_⟩
  obtain ⟨C, hC, hle⟩ := h m r (Y.map (algebraMap L (AlgebraicClosure L)))
    (linearIndependent_col_map _ hY) ε hε
  rw [plucker_map hH₁, rho_eq_of_ringHom _ hH₁] at hle
  exact ⟨C, hC, hle⟩

end GVFHeight

end P0102
