module

public import Formalized.P0102.Extensions.Chain

/-!
# An extension with small defects, for any constants

Let `c r` be real numbers, and suppose `P0102.BigLift.HasLift e c`: every subspace of dimension `r`
over a countable algebraically closed globally valued field has, for every `ε > 0`, a basis over a
countable algebraically closed extension whose heights have a sum of at most the Plücker height
plus `ρ c_r + ε`. Then every globally valued field has an algebraically closed extension whose
defect in every rank `r` is at most `ρ c_r` (`P0102.BigLift.exists_extension_defectLE_of_lift`).
`Formalized.P0102.BigLift.Main` applies this to `c r = r log r`.

The steps: finitely many subspaces at once (`exists_ext_forall`, `exists_stage`); an ultraproduct
gives one extension for all subspaces over the given field (`exists_extension_relative`); the
union of a chain of such extensions (`Lim`, `limHeight`, `defectLE_lim`).

**Why there are two.** The proofs are those of `Formalized.P0102.Extensions.Finite`,
`Formalized.P0102.Extensions.Relative` and `Formalized.P0102.Extensions.Chain`, word for word, with
the hypothesis `HasLift e c` in the place of the one fact that those files use: the bound
`P0102.GVFHeight.exists_ext_colSum_le` with the constants `P0102.siegelConst r`, which follows from
the statement `P0102.HasPlaneLift` on planes. The theorems there are the case
`c = siegelConst` of the theorems here. They are not derived from these, because this file needs
the definitions of those files (`GVFHeight.Obj`, `GVFHeight.IsGoodBasis`, `Mat`, `Index`, the
polynomials `polyY`, `polyQ`, `polyB`), and the chain and its union there are definitions that
depend on a proof of `HasPlaneLift`, not theorems. To have the proof once, the general statements
would have to come before `Extensions.Finite`, with those definitions.
-/

@[expose] public section

universe w

namespace P0102.BigLift

open GVFHeight FirstOrder GaugedLogic MvPolynomial Filter Topology

open scoped Matrix

variable {e : ℝ}

/-- The lifting property with the constants `c r`: every subspace of dimension `r` over a countable
algebraically closed globally valued field has, for every `ε > 0`, a basis over a countable
algebraically closed extension whose heights have a sum of at most the Plücker height plus
`ρ c_r + ε`. -/
def HasLift (e : ℝ) (c : ℕ → ℝ) : Prop :=
  ∀ (K : Type w) [Field K] [Countable K] [IsAlgClosed K] (H : GVFHeight e K) (m r : ℕ)
    (Y : Matrix (Fin m) (Fin r) K), LinearIndependent K Y.col → ∀ ε : ℝ, 0 < ε →
    ∃ (X : Ext H) (C : Matrix (Fin r) (Fin r) X.F), C.det ≠ 0 ∧
      X.height.colSum (Y.map X.hom * C) ≤ H.plucker Y + H.rho * c r + ε

variable {K : Type w} [Field K]

/-- Finitely many subspaces over a countable algebraically closed globally valued field have
bases with small sums of heights over one countable algebraically closed extension. -/
theorem exists_ext_forall {c : ℕ → ℝ} (hL : HasLift.{w} e c) [Countable K] [IsAlgClosed K]
    (H : GVFHeight e K) (T : Finset (Mat K)) {ε : ℝ} (hε : 0 < ε) :
    ∃ X : Ext H, ∀ t ∈ T, LinearIndependent K t.2.2.col →
      ∃ B, X.height.IsGoodBasis (t.2.2.map X.hom)
        (H.plucker t.2.2 + H.rho * c t.2.1 + ε) B := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨Ext.refl H, fun t ht => absurd ht (Finset.notMem_empty t)⟩
  | insert t T _ ih =>
    obtain ⟨X₁, h₁⟩ := ih
    have key : ∃ X₂ : Ext X₁.height, LinearIndependent K t.2.2.col →
        ∃ B, X₂.height.IsGoodBasis (t.2.2.map (X₁.trans X₂).hom)
          (H.plucker t.2.2 + H.rho * c t.2.1 + ε) B := by
      obtain ⟨m, r, Y⟩ := t
      by_cases hLI : LinearIndependent K Y.col
      swap
      · exact ⟨Ext.refl _, fun h => absurd h hLI⟩
      obtain _ | r := r
      · refine ⟨Ext.refl _, fun _ => ⟨Y.map (X₁.trans (Ext.refl _)).hom, ⟨1, by simp, ?_⟩, ?_,
          fun j => j.elim0⟩⟩
        · ext i j
          exact j.elim0
        · obtain ⟨X₀, C₀, -, h0⟩ := hL K H m 0 Y hLI ε hε
          simpa only [colSum, Finset.univ_eq_empty, Finset.sum_empty] using h0
      · obtain ⟨X₂, C, hC, hle⟩ := hL _ X₁.height m (r + 1) (Y.map X₁.hom)
          (linearIndependent_col_map X₁.hom hLI) ε hε
        rw [X₁.plucker_map, X₁.rho_eq] at hle
        refine ⟨X₂, fun _ => exists_isGoodBasis ?_ hC hle⟩
        exact linearIndependent_col_map X₂.hom (linearIndependent_col_map X₁.hom hLI)
    obtain ⟨X₂, h₂⟩ := key
    refine ⟨X₁.trans X₂, fun s hs hLI => ?_⟩
    rcases Finset.mem_insert.1 hs with rfl | hs
    · exact h₂ hLI
    · obtain ⟨B, hB⟩ := h₁ s hs hLI
      exact ⟨B.map X₂.hom, hB.map X₂.toFun_hom⟩

/-- For finitely many matrices over an algebraically closed globally valued field `L` there are a
countable algebraically closed subfield that contains their entries, and an extension of this
subfield in which their column spaces have bases with small sums of heights. -/
theorem exists_stage {c : ℕ → ℝ} (hL : HasLift.{w} e c) {L : Type w} [Field L] [IsAlgClosed L]
    (H : GVFHeight e L) (T : Finset (Mat L)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K₀ : Type w) (_ : Field K₀) (i : K₀ →+* L) (X : Ext (H.comap i)), ∀ t ∈ T,
      ∃ Y₀ : Matrix (Fin t.1) (Fin t.2.1) K₀, Y₀.map i = t.2.2 ∧
        (LinearIndependent L t.2.2.col → ∃ B, X.height.IsGoodBasis (Y₀.map X.hom)
          (H.plucker t.2.2 + H.rho * c t.2.1 + ε) B) := by
  classical
  have hA : (⋃ t ∈ T, Set.range fun p : Fin t.1 × Fin t.2.1 => t.2.2 p.1 p.2).Countable :=
    Set.Countable.biUnion T.countable_toSet fun t _ => Set.countable_range _
  obtain ⟨K₀, _, _, _, i, hi, -⟩ := H.exists_countable_isAlgClosed hA
  have hi' (t : Mat L) (ht : t ∈ T) (a : Fin t.1) (b : Fin t.2.1) : ∃ y, i y = t.2.2 a b :=
    hi (Set.mem_biUnion ht ⟨(a, b), rfl⟩)
  let pull (t : Mat L) : Mat K₀ :=
    if ht : t ∈ T then ⟨t.1, t.2.1, Matrix.of fun a b => (hi' t ht a b).choose⟩ else ⟨0, 0, 0⟩
  obtain ⟨X, hX⟩ := exists_ext_forall hL (H.comap i) (T.image pull) hε
  refine ⟨K₀, _, i, X, fun t ht => ?_⟩
  have hp : pull t = ⟨t.1, t.2.1, Matrix.of fun a b => (hi' t ht a b).choose⟩ := by
    simp only [pull, ht, ↓reduceDIte]
  have hmap : (Matrix.of fun a b => (hi' t ht a b).choose).map i = t.2.2 := by
    ext a b
    exact (hi' t ht a b).choose_spec
  refine ⟨_, hmap, fun hLI => ?_⟩
  have h1 := hX (pull t) (Finset.mem_image_of_mem _ ht)
  rw [hp] at h1
  have hf : ∀ {n : ℕ} (x : Fin n → K₀), H.toFun (i ∘ x) = (H.comap i).toFun x := fun _ => rfl
  have h2 : (H.comap i).plucker (Matrix.of fun a b => (hi' t ht a b).choose) =
      H.plucker t.2.2 := by
    rw [← plucker_map hf, hmap]
  have h3 : (H.comap i).rho = H.rho := (rho_eq_of_ringHom _ hf).symm
  rw [h2, h3] at h1
  refine h1 ?_
  rw [linearIndependent_col_iff] at hLI ⊢
  obtain ⟨f, hf'⟩ := Function.ne_iff.1 hLI
  refine Function.ne_iff.2 ⟨f, fun h0 => hf' ?_⟩
  have h4 : minors t.2.2 f =
      i (minors (Matrix.of fun a b => (hi' t ht a b).choose) f) :=
    (congrArg (fun M => minors M f) hmap).symm.trans (RingHom.map_det i _).symm
  rw [h4, h0]
  exact map_zero i

variable {L : Type w} [Field L]

/-- An algebraically closed globally valued field has an algebraically closed extension in which
all subspaces over the small field have bases with small sums of heights. -/
theorem exists_extension_relative_of_isAlgClosed {c : ℕ → ℝ} (hL : HasLift.{w} e c)
    [IsAlgClosed L] (H : GVFHeight e L) :
    ∃ (U : Type w) (_ : Field U) (_ : IsAlgClosed U) (H' : GVFHeight e U) (g : L →+* U),
      (∀ {n : ℕ} (x : Fin n → L), H'.toFun (g ∘ x) = H.toFun x) ∧
      ∀ (m r : ℕ) (Y : Matrix (Fin m) (Fin r) L), LinearIndependent L Y.col →
        ∀ ε : ℝ, 0 < ε →
        ∃ C : Matrix (Fin r) (Fin r) U, C.det ≠ 0 ∧
          H'.colSum (Y.map g * C) ≤ H.plucker Y + H.rho * c r + ε := by
  classical
  -- the factors
  have hstage (j : Index L) :=
    exists_stage hL H j.1 (ε := 1 / ((j.2 : ℝ) + 1)) (by positivity)
  choose K₀ _ i E hX using hstage
  have hX' (j : Index L) (m r : ℕ) (Y : Matrix (Fin m) (Fin r) L)
      (h : (⟨m, r, Y⟩ : Mat L) ∈ j.1) :
      ∃ Y₀ : Matrix (Fin m) (Fin r) (K₀ j), Y₀.map (i j) = Y ∧
        (LinearIndependent L Y.col → ∃ B, (E j).height.IsGoodBasis (Y₀.map (E j).hom)
          (H.plucker Y + H.rho * c r + 1 / ((j.2 : ℝ) + 1)) B) :=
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
        (H.plucker Y + H.rho * c r + 1 / ((j.2 : ℝ) + 1)) B := by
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
        (H.plucker Y + H.rho * c r + 1 / ((j.2 : ℝ) + 1)) (Bj j) := by
    simp only [Bj, h, ↓reduceDIte]
    exact (key j h).choose_spec
  have hbd (a : Fin m) (b : Fin r) : ∀ᶠ j in (D : Filter (Index L)),
      (E j).height.ht (Bj j a b) ≤ H.plucker Y + H.rho * c r + 1 :=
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
theorem exists_extension_relative {c : ℕ → ℝ} (hL : HasLift.{w} e c) (H : GVFHeight e L) :
    ∃ (U : Type w) (_ : Field U) (_ : IsAlgClosed U) (H' : GVFHeight e U) (g : L →+* U),
      (∀ {n : ℕ} (x : Fin n → L), H'.toFun (g ∘ x) = H.toFun x) ∧
      ∀ (m r : ℕ) (Y : Matrix (Fin m) (Fin r) L), LinearIndependent L Y.col →
        ∀ ε : ℝ, 0 < ε →
        ∃ C : Matrix (Fin r) (Fin r) U, C.det ≠ 0 ∧
          H'.colSum (Y.map g * C) ≤ H.plucker Y + H.rho * c r + ε := by
  obtain ⟨H₁, hH₁⟩ := H.exists_algebraicClosure
  obtain ⟨U, _, hU, H', g, hg, h⟩ := exists_extension_relative_of_isAlgClosed hL H₁
  refine ⟨U, _, hU, H', g.comp (algebraMap L (AlgebraicClosure L)),
    fun x => (hg _).trans (hH₁ x), fun m r Y hY ε hε => ?_⟩
  obtain ⟨C, hC, hle⟩ := h m r (Y.map (algebraMap L (AlgebraicClosure L)))
    (linearIndependent_col_map _ hY) ε hε
  rw [plucker_map hH₁, rho_eq_of_ringHom _ hH₁] at hle
  exact ⟨C, hC, hle⟩

/-- An algebraically closed extension in which all subspaces over the small field have bases with
small sums of heights. -/
structure Next (c : ℕ → ℝ) (B : Obj.{w} e) where
  /-- The larger field. -/
  C : Obj.{w} e
  /-- The embedding. -/
  hom : B.F →+* C.F
  toFun_hom : ∀ {n : ℕ} (x : Fin n → B.F), C.height.toFun (hom ∘ x) = B.height.toFun x
  good : ∀ (m r : ℕ) (Y : Matrix (Fin m) (Fin r) B.F), LinearIndependent B.F Y.col →
    ∀ ε : ℝ, 0 < ε → ∃ D : Matrix (Fin r) (Fin r) C.F, D.det ≠ 0 ∧
      C.height.colSum (Y.map hom * D) ≤ B.height.plucker Y + B.height.rho * c r + ε

/-- Every globally valued field has such an extension. -/
theorem nonempty_next {c : ℕ → ℝ} (hL : HasLift.{w} e c) (B : Obj.{w} e) : Nonempty (Next c B) := by
  obtain ⟨U, _, _, H', g, hg, h⟩ := exists_extension_relative hL B.height
  exact ⟨⟨⟨U, H'⟩, g, hg, h⟩⟩

section Chain

variable {c : ℕ → ℝ} (hL : HasLift.{w} e c) (B₀ : Obj.{w} e)

/-- The chain of extensions that starts with `B₀`. -/
noncomputable def chain : ℕ → Obj.{w} e
  | 0 => B₀
  | n + 1 => (Classical.choice (nonempty_next hL (chain n))).C

/-- The step from a field of the chain to the next one. -/
noncomputable def chainNext (n : ℕ) : Next c (chain hL B₀ n) :=
  Classical.choice (nonempty_next hL (chain hL B₀ n))

/-- The embedding of a field of the chain into the next one. -/
noncomputable def step (n : ℕ) : (chain hL B₀ n).F →+* (chain hL B₀ (n + 1)).F :=
  (chainNext hL B₀ n).hom

/-- The step of the chain respects the heights. -/
theorem toFun_step (n : ℕ) {k : ℕ} (x : Fin k → (chain hL B₀ n).F) :
    (chain hL B₀ (n + 1)).height.toFun (step hL B₀ n ∘ x) = (chain hL B₀ n).height.toFun x :=
  (chainNext hL B₀ n).toFun_hom x

/-- A subspace over a field of the chain has, for every `ε > 0`, a basis over the next field whose
heights have a sum of at most the Plücker height plus `ρ c_r + ε`. -/
theorem good_step (n m r : ℕ) (Y : Matrix (Fin m) (Fin r) (chain hL B₀ n).F)
    (hY : LinearIndependent (chain hL B₀ n).F Y.col) (ε : ℝ) (hε : 0 < ε) :
    ∃ D : Matrix (Fin r) (Fin r) (chain hL B₀ (n + 1)).F, D.det ≠ 0 ∧
      (chain hL B₀ (n + 1)).height.colSum (Y.map (step hL B₀ n) * D) ≤
        (chain hL B₀ n).height.plucker Y + (chain hL B₀ n).height.rho * c r + ε :=
  (chainNext hL B₀ n).good m r Y hY ε hε

/-- The embedding of a field of the chain into a later one. -/
noncomputable def trans (i j : ℕ) (h : i ≤ j) : (chain hL B₀ i).F →+* (chain hL B₀ j).F :=
  Nat.leRecOn h (fun {k} φ => (step hL B₀ k).comp φ) (RingHom.id _)

/-- The embedding of a field of the chain into itself is the identity. -/
theorem trans_self (i : ℕ) : trans hL B₀ i i le_rfl = RingHom.id _ :=
  Nat.leRecOn_self _

/-- The embedding into the next field is the embedding followed by the step. -/
theorem trans_succ {i j : ℕ} (h : i ≤ j) :
    trans hL B₀ i (j + 1) (Nat.le_succ_of_le h) = (step hL B₀ j).comp (trans hL B₀ i j h) :=
  Nat.leRecOn_succ h _

/-- The embeddings of the chain are compatible. -/
theorem trans_trans {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (x : (chain hL B₀ i).F) :
    trans hL B₀ j k hjk (trans hL B₀ i j hij x) = trans hL B₀ i k (hij.trans hjk) x := by
  induction k, hjk using Nat.le_induction with
  | base =>
    rw [trans_self]
    rfl
  | succ k hjk ih =>
    rw [trans_succ hL B₀ hjk, trans_succ hL B₀ (hij.trans hjk)]
    exact congrArg (step hL B₀ k) ih

/-- The embeddings of the chain respect the heights. -/
theorem trans_toFun {i j : ℕ} (h : i ≤ j) {n : ℕ} (y : Fin n → (chain hL B₀ i).F) :
    (chain hL B₀ j).height.toFun (trans hL B₀ i j h ∘ y) = (chain hL B₀ i).height.toFun y := by
  induction j, h using Nat.le_induction with
  | base =>
    rw [trans_self]
    rfl
  | succ j h ih =>
    rw [trans_succ hL B₀ h]
    exact (toFun_step hL B₀ j (trans hL B₀ i j h ∘ y)).trans ih

/-- The chain is a directed system. -/
instance : DirectedSystem (fun n => (chain hL B₀ n).F) (trans hL B₀ · · ·) where
  map_self i x := by
    rw [trans_self]
    rfl
  map_map _ _ _ hij hjk x := trans_trans hL B₀ hij hjk x

/-- The union of the chain. -/
abbrev Lim : Type w := DirectLimit (fun n => (chain hL B₀ n).F) (trans hL B₀)

/-- The embedding of a field of the chain into the union. -/
noncomputable def of (i : ℕ) : (chain hL B₀ i).F →+* Lim hL B₀ where
  toFun x := ⟦⟨i, x⟩⟧
  map_one' := (DirectLimit.one_def (f := trans hL B₀) i).symm
  map_mul' x y :=
    (DirectLimit.mul_def (G := fun n => (chain hL B₀ n).F) (f := trans hL B₀) i x y).symm
  map_zero' := (DirectLimit.zero_def (f := trans hL B₀) i).symm
  map_add' x y :=
    (DirectLimit.add_def (G := fun n => (chain hL B₀ n).F) (f := trans hL B₀) i x y).symm

/-- The embeddings into the union are compatible with those of the chain. -/
theorem of_trans {i j : ℕ} (h : i ≤ j) (x : (chain hL B₀ i).F) :
    of hL B₀ j (trans hL B₀ i j h x) = of hL B₀ i x :=
  (DirectLimit.eq_of_le (F := fun n => (chain hL B₀ n).F) (f := trans hL B₀) ⟨i, x⟩ j h).symm

/-- The embeddings into the union are compatible with the steps. -/
theorem of_step (i : ℕ) (x : (chain hL B₀ i).F) :
    of hL B₀ (i + 1) (step hL B₀ i x) = of hL B₀ i x := by
  have h := of_trans hL B₀ (Nat.le_succ_of_le (le_refl i)) x
  rw [trans_succ hL B₀ (le_refl i), trans_self] at h
  exact h

/-- Every element of the union lies in a field of the chain. -/
theorem exists_of (z : Lim hL B₀) : ∃ (i : ℕ) (x : (chain hL B₀ i).F), z = of hL B₀ i x :=
  by
  obtain ⟨i, x, rfl⟩ := DirectLimit.exists_eq_mk _ z
  exact ⟨i, x, rfl⟩

/-- Finitely many elements of the union lie in one field of the chain. -/
theorem exists_subset_range_of (s : Set (Lim hL B₀)) (hs : s.Finite) :
    ∃ i, s ⊆ Set.range (of hL B₀ i) := by
  classical
  choose n x hx using fun z : Lim hL B₀ => exists_of hL B₀ z
  refine ⟨hs.toFinset.sup n, fun z hz => ?_⟩
  have h : n z ≤ hs.toFinset.sup n := Finset.le_sup (hs.mem_toFinset.2 hz)
  exact ⟨trans hL B₀ (n z) _ h (x z), (of_trans hL B₀ h (x z)).trans (hx z).symm⟩

/-- The height of a tuple of the union: its height in a field of the chain that contains it. -/
noncomputable def limFun {n : ℕ} (x : Fin n → Lim hL B₀) : ℝ :=
  open Classical in
  if hx : ∃ (i : ℕ) (y : Fin n → (chain hL B₀ i).F), x = of hL B₀ i ∘ y then
    (chain hL B₀ hx.choose).height.toFun hx.choose_spec.choose
  else 0

/-- On a tuple of a field of the chain, the height of the union is the height of that field. -/
theorem limFun_of (i : ℕ) {n : ℕ} (y : Fin n → (chain hL B₀ i).F) :
    limFun hL B₀ (of hL B₀ i ∘ y) = (chain hL B₀ i).height.toFun y := by
  have hx : ∃ (i' : ℕ) (y' : Fin n → (chain hL B₀ i').F), of hL B₀ i ∘ y = of hL B₀ i' ∘ y' :=
    ⟨i, y, rfl⟩
  unfold limFun
  rw [dite_eq_left hx]
  have heq : of hL B₀ i ∘ y = of hL B₀ hx.choose ∘ hx.choose_spec.choose :=
    hx.choose_spec.choose_spec
  generalize hx.choose_spec.choose = y' at heq ⊢
  generalize hx.choose = i' at y' heq ⊢
  have key : trans hL B₀ i (max i i') (le_max_left _ _) ∘ y =
      trans hL B₀ i' (max i i') (le_max_right _ _) ∘ y' :=
    funext fun c => (of hL B₀ (max i i')).injective (by
      rw [Function.comp, Function.comp, of_trans, of_trans]
      exact congrFun heq c)
  rw [← trans_toFun hL B₀ (le_max_right i i') y', ← key, trans_toFun]

/-- The height of the union of the chain. -/
noncomputable def limHeight : GVFHeight e (Lim hL B₀) :=
  ofLocal (limFun hL B₀) fun s hs => by
    obtain ⟨i, hi⟩ := exists_subset_range_of hL B₀ s hs
    exact ⟨(chain hL B₀ i).F, inferInstance, (chain hL B₀ i).height, of hL B₀ i, hi,
      fun x => limFun_of hL B₀ i x⟩

/-- The embedding of a field of the chain into the union respects the heights. -/
theorem limHeight_of (i : ℕ) {n : ℕ} (y : Fin n → (chain hL B₀ i).F) :
    (limHeight hL B₀).toFun (of hL B₀ i ∘ y) = (chain hL B₀ i).height.toFun y :=
  limFun_of hL B₀ i y

/-- The union of the chain is algebraically closed. -/
theorem isAlgClosed_lim : IsAlgClosed (Lim hL B₀) := by
  refine IsAlgClosed.of_exists_root _ fun p _ hp => ?_
  obtain ⟨i, hi⟩ := exists_subset_range_of hL B₀ (p.coeffs : Set _) p.coeffs.finite_toSet
  obtain ⟨q, rfl⟩ := (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeffs_subset_range _).2 hi)
  have hq : q.degree ≠ 0 := by
    have h := Polynomial.degree_pos_of_irreducible hp
    rw [Polynomial.degree_map_eq_of_injective (of hL B₀ i).injective] at h
    exact h.ne'
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root q hq
  exact ⟨of hL B₀ i z, by
    rw [Polynomial.eval_map, Polynomial.eval₂_hom, show q.eval z = 0 from hz, map_zero]⟩

/-- The defect of the union of the chain in rank `r` is at most `c_r ρ`. -/
theorem defectLE_lim (r : ℕ) :
    (limHeight hL B₀).DefectLE r ((limHeight hL B₀).rho * c r) := by
  intro m Y hY ε hε
  obtain ⟨i, hi⟩ := exists_subset_range_of hL B₀
    (Set.range fun p : Fin m × Fin r => Y p.1 p.2) (Set.finite_range _)
  choose Y₀ hY₀ using fun a b => hi ⟨(a, b), rfl⟩
  have hmap : (Matrix.of Y₀).map (of hL B₀ i) = Y := by
    ext a b
    exact hY₀ a b
  have hLI : LinearIndependent (chain hL B₀ i).F (Matrix.of Y₀).col := by
    rw [linearIndependent_col_iff] at hY ⊢
    obtain ⟨f, hf⟩ := Function.ne_iff.1 hY
    refine Function.ne_iff.2 ⟨f, fun h0 => hf ?_⟩
    have h4 : minors Y f = of hL B₀ i (minors (Matrix.of Y₀) f) :=
      (congrArg (fun M => minors M f) hmap).symm.trans (RingHom.map_det (of hL B₀ i) _).symm
    rw [h4, h0]
    exact map_zero _
  obtain ⟨D, hD, hle⟩ := good_step hL B₀ i m r (Matrix.of Y₀) hLI ε hε
  refine ⟨D.map (of hL B₀ (i + 1)), ?_, ?_⟩
  · have h1 : (D.map (of hL B₀ (i + 1))).det = of hL B₀ (i + 1) D.det :=
      (RingHom.map_det _ D).symm
    rw [h1]
    exact (map_ne_zero _).2 hD
  · have h1 : Y * D.map (of hL B₀ (i + 1)) =
        ((Matrix.of Y₀).map (step hL B₀ i) * D).map (of hL B₀ (i + 1)) := by
      rw [Matrix.map_mul, ← hmap]
      congr 1
      ext a b
      exact (of_step hL B₀ i (Y₀ a b)).symm
    have h2 : (limHeight hL B₀).colSum
        (((Matrix.of Y₀).map (step hL B₀ i) * D).map (of hL B₀ (i + 1))) =
        (chain hL B₀ (i + 1)).height.colSum ((Matrix.of Y₀).map (step hL B₀ i) * D) :=
      Finset.sum_congr rfl fun j _ => height_comp_ringHom (limHeight_of hL B₀ (i + 1)) _
    rw [h1, h2, ← hmap, plucker_map (limHeight_of hL B₀ i),
      rho_eq_of_ringHom _ (limHeight_of hL B₀ i)]
    exact hle

end Chain

/-- If subspaces over countable algebraically closed globally valued fields have bases in
extensions with the constants `c r`, then every globally valued field has an algebraically closed
extension whose defect in every rank `r` is at most `ρ c_r`. -/
theorem exists_extension_defectLE_of_lift {c : ℕ → ℝ} (h : HasLift.{w} e c)
    {L : Type w} [Field L] (H : GVFHeight e L) :
    ∃ (U : Type w) (_ : Field U) (_ : IsAlgClosed U) (H' : GVFHeight e U) (g : L →+* U),
      (∀ {n : ℕ} (x : Fin n → L), H'.toFun (g ∘ x) = H.toFun x) ∧
        ∀ r : ℕ, H'.DefectLE r (H'.rho * c r) := by
  obtain ⟨U₁, _, _, H₁, g₁, hg₁, -⟩ := exists_extension_relative h H
  exact ⟨Lim h ⟨U₁, H₁⟩, inferInstance, isAlgClosed_lim h ⟨U₁, H₁⟩, limHeight h ⟨U₁, H₁⟩,
    (of h ⟨U₁, H₁⟩ 0).comp g₁, fun x => (limHeight_of h ⟨U₁, H₁⟩ 0 _).trans (hg₁ x),
    defectLE_lim h ⟨U₁, H₁⟩⟩

end P0102.BigLift
