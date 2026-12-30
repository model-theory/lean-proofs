module

public import Formalized.P0102.BigLift.Cost
public import Formalized.P0102.BigLift.Forms
public import Mathlib.Algebra.MvPolynomial.Division

/-!
# Hilbert functions with heights

This file is Proposition 3 in Step 3 of the proof that is described in
`Formalized.P0102.BigLift.Main`. The definitions are in `Formalized.P0102.BigLift.Forms`: `S =
K[z_1, …, z_r]`, the linear forms `ℓ_i = ∑ j, Y i j * z_j`, the space `N_D(I) = annSpace Y I D`, its
dimension `rk_I(D)` and its height `a_I(D)`.

* `exists_aeval_linForm_eq`, `span_monForm`: if `Y` has rank `r`, every form of degree `M` is a
  form in the `ℓ_i`, and the monomials of degree `D` in the `ℓ_i` span the forms of degree `D`.
* `annRank_eq_finrank`, `annRank_bot`, `annRank_eq_zero`, `annHeight_zero`: the first facts on the
  Hilbert function `rk_I(D)` and on the height `a_I(D)`.
* `multMatrix`: the matrix `Θ` whose rows are the coefficients of the forms `x ^ α' * Gt a`.
  `map_multMatrix_annSpace`: `Θ N_D(I) = (a)_a ⊗ N_{D - M}(I : G)`.
  `annSpace_inf_ker_multMatrix`: `N_D(I) ∩ ker Θ = N_D(I + (G))` for a homogeneous ideal `I`.
* `annRank_eq_add`: `rk_I(D) = rk_{I : G}(D - M) + rk_{I + (G)}(D)` for a homogeneous ideal `I`.
* `P0102.BigLift.annHeight_ge` (Proposition 3), from the two facts on `Θ` and the Plücker
  inequality (Proposition 2, `Formalized.P0102.BigLift.Cost`).
-/

@[expose] public section

universe w

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

namespace P0102.BigLift

variable {e : ℝ} {K : Type w} [Field K] {m r : ℕ}

/-! ### Forms in the linear forms -/

/-- The value of a form of degree `D` at the linear forms, as a combination of the monomials in
the linear forms. -/
theorem aeval_linForm_eq_sum (Y : Matrix (Fin m) (Fin r) K) {D : ℕ} [Fintype (Mon m D)]
    {P : MvPolynomial (Fin m) K} (hP : P.IsHomogeneous D) :
    aeval (linForm Y) P = ∑ α : Mon m D, P.coeff (monExp α) • monForm Y α := by
  conv_lhs => rw [eq_sum_monomial hP]
  simp [aeval_linForm_monomial]

/-- The coordinate `α` of the tuple of a linear form `n` is `n (ℓ ^ α)`. -/
theorem evalMon_apply (Y : Matrix (Fin m) (Fin r) K) (D : ℕ)
    (n : Module.Dual K (MvPolynomial (Fin r) K)) (α : Mon m D) :
    evalMon Y D n α = n (monForm Y α) := rfl

/-- A linear form on `S` at the value of a form of degree `D`. -/
theorem sum_coeff_mul_evalMon (Y : Matrix (Fin m) (Fin r) K) {D : ℕ} [Fintype (Mon m D)]
    {P : MvPolynomial (Fin m) K} (hP : P.IsHomogeneous D)
    (n : Module.Dual K (MvPolynomial (Fin r) K)) :
    ∑ α : Mon m D, P.coeff (monExp α) * evalMon Y D n α = n (aeval (linForm Y) P) := by
  rw [aeval_linForm_eq_sum Y hP, map_sum]
  simp [evalMon_apply]

/-- Every form of degree `M` in `z` is a form of degree `M` in the linear forms `ℓ_i`, if `Y` has
rank `r`. -/
theorem exists_aeval_linForm_eq {Y : Matrix (Fin m) (Fin r) K} (hY : LinearIndependent K Y.col)
    {M : ℕ} {G : MvPolynomial (Fin r) K} (hG : G.IsHomogeneous M) :
    ∃ Gt : MvPolynomial (Fin m) K, Gt.IsHomogeneous M ∧ aeval (linForm Y) Gt = G := by
  obtain ⟨g, hg⟩ := Y.mulVecLin.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (Matrix.mulVec_injective_iff.2 hY))
  have hZ : LinearMap.toMatrix' g * Y = 1 := by
    rw [← LinearMap.toMatrix'_id, ← hg, LinearMap.toMatrix'_comp, Matrix.toMatrix'_mulVecLin]
  set Z := LinearMap.toMatrix' g
  refine ⟨aeval (fun j => ∑ i, C (Z j i) * X i) G, ?_, ?_⟩
  · simpa using hG.aeval (fun j => ∑ i, C (Z j i) * X i)
      fun j => IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X (Z j i) i
  · rw [← AlgHom.comp_apply, comp_aeval]
    have h : (fun j => aeval (linForm Y) (∑ i, C (Z j i) * X i)) =
        (X : Fin r → MvPolynomial (Fin r) K) := by
      funext j
      simp only [map_sum, map_mul, aeval_C, aeval_X, linForm, algebraMap_eq, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [← mul_assoc, ← C_mul, ← Finset.sum_mul, ← map_sum, ← Matrix.mul_apply, hZ,
        Matrix.one_apply]
      simp
    rw [h, aeval_X_left_apply]

/-- The monomials of degree `D` in the linear forms span the forms of degree `D`, if `Y` has rank
`r`. -/
theorem span_monForm {Y : Matrix (Fin m) (Fin r) K} (hY : LinearIndependent K Y.col) (D : ℕ) :
    Submodule.span K (Set.range (monForm Y (D := D))) = homogeneousSubmodule (Fin r) K D := by
  have := Fintype.ofFinite (Mon m D)
  refine le_antisymm (Submodule.span_le.2 ?_) fun G hG => ?_
  · rintro _ ⟨α, rfl⟩
    exact monForm_isHomogeneous Y α
  · obtain ⟨Gt, hGt, rfl⟩ := exists_aeval_linForm_eq hY hG
    rw [aeval_linForm_eq_sum Y hGt]
    exact Submodule.sum_mem _ fun α _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩)

/-! ### The dimension -/

/-- Let `b` be a finite family that spans a subspace `T`, and let `W` be the part of `T` in the
kernel of a linear map `q`. The tuples of the values at `b` of the linear forms that vanish on `W`
form a space whose dimension is the dimension of `q T`. -/
theorem finrank_map_pi_dualAnnihilator {V V' ι : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup V'] [Module K V'] [Finite ι] (b : ι → V) (W T : Submodule K V)
    (hb : Submodule.span K (Set.range b) = T) (q : V →ₗ[K] V')
    (hq : LinearMap.ker q ⊓ T = W) :
    Module.finrank K (W.dualAnnihilator.map (LinearMap.pi fun i => Module.Dual.eval K V (b i))) =
      Module.finrank K (T.map q) := by
  have hfin : FiniteDimensional K T := by
    rw [← hb]
    exact FiniteDimensional.span_of_finite K (Set.finite_range b)
  have hbT : ∀ i, b i ∈ T := fun i => hb ▸ Submodule.subset_span ⟨i, rfl⟩
  set W' : Submodule K T := W.comap T.subtype with hW'
  set evT : Module.Dual K T →ₗ[K] (ι → K) :=
    LinearMap.pi fun i => Module.Dual.eval K T ⟨b i, hbT i⟩ with hevT
  have h1 : Function.Injective evT := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro φ hφ
    have h : T ≤ (LinearMap.ker φ).map T.subtype := by
      refine hb.ge.trans (Submodule.span_le.2 ?_)
      rintro _ ⟨i, rfl⟩
      exact ⟨⟨b i, hbT i⟩, congrFun (LinearMap.mem_ker.1 hφ) i, rfl⟩
    ext x
    obtain ⟨y, hy, hyx⟩ := h x.2
    rw [Subtype.ext (hyx : (y : V) = x)] at hy
    exact hy
  have h2 : W.dualAnnihilator.map (LinearMap.pi fun i => Module.Dual.eval K V (b i)) =
      W'.dualAnnihilator.map evT := by
    have h : (LinearMap.pi fun i => Module.Dual.eval K V (b i)) = evT ∘ₗ T.dualRestrict := rfl
    rw [h, Submodule.map_comp]
    congr 1
    ext φ
    constructor
    · rintro ⟨ψ, hψ, rfl⟩
      rw [Submodule.mem_dualAnnihilator]
      exact fun x hx => (Submodule.mem_dualAnnihilator ψ).1 hψ x hx
    · intro hφ
      refine ⟨Subspace.dualLift T φ, (Submodule.mem_dualAnnihilator _).2 fun x hx => ?_,
        Subspace.dualRestrict_leftInverse T φ⟩
      have hxT : x ∈ T := (hq.ge hx).2
      rw [Subspace.dualLift_of_mem hxT]
      exact (Submodule.mem_dualAnnihilator φ).1 hφ ⟨x, hxT⟩ hx
  have h3 : Module.finrank K (W'.dualAnnihilator.map evT) =
      Module.finrank K W'.dualAnnihilator :=
    (Submodule.equivMapOfInjective evT h1 _).finrank_eq.symm
  have h4 := Subspace.finrank_add_finrank_dualAnnihilator_eq W'
  have h5 := (q.domRestrict T).finrank_range_add_finrank_ker
  have h6 : LinearMap.ker (q.domRestrict T) = W' := by
    rw [LinearMap.ker_domRestrict, hW', ← hq, Submodule.comap_inf, Submodule.comap_subtype_self,
      inf_top_eq]
  rw [LinearMap.range_domRestrict, h6] at h5
  rw [h2, h3]
  omega

/-- The Hilbert function `rk_I(D)` is the dimension of the image of the forms of degree `D` in
`S / I`, if `Y` has rank `r`. -/
theorem annRank_eq_finrank {Y : Matrix (Fin m) (Fin r) K} (hY : LinearIndependent K Y.col)
    (I : Ideal (MvPolynomial (Fin r) K)) (D : ℕ) :
    annRank Y I D = Module.finrank K
      ((homogeneousSubmodule (Fin r) K D).map (Ideal.Quotient.mkₐ K I).toLinearMap) := by
  refine finrank_map_pi_dualAnnihilator (monForm Y (D := D)) _ _ (span_monForm hY D) _ ?_
  ext x
  simp [Ideal.Quotient.eq_zero_iff_mem]

/-- The number of the monomials of degree `D` is the dimension of the forms of degree `D`. -/
theorem finrank_homogeneousSubmodule (n D : ℕ) :
    Module.finrank K (homogeneousSubmodule (Fin n) K D) = Nat.card (Mon n D) := by
  have := Fintype.ofFinite (Mon n D)
  rw [← span_monomial_monExp, finrank_span_eq_card (linearIndependent_monomial_monExp n D),
    Nat.card_eq_fintype_card]

/-- For the ideal `0` the Hilbert function is the number of the monomials of degree `D`. -/
theorem annRank_bot {Y : Matrix (Fin m) (Fin r) K} (hY : LinearIndependent K Y.col) (D : ℕ) :
    annRank Y ⊥ D = Nat.card (Mon r D) := by
  have h := finrank_map_pi_dualAnnihilator (monForm Y (D := D))
    ((⊥ : Ideal (MvPolynomial (Fin r) K)).restrictScalars K ⊓ homogeneousSubmodule (Fin r) K D) _
    (span_monForm hY D) LinearMap.id (by simp)
  rw [Submodule.map_id, finrank_homogeneousSubmodule] at h
  exact h

/-- An ideal that contains all variables contains all forms of positive degree. -/
theorem mem_of_isHomogeneous_of_forall_X_mem {I : Ideal (MvPolynomial (Fin r) K)}
    (hI : ∀ j, (X j : MvPolynomial (Fin r) K) ∈ I) {D : ℕ} (hD : 1 ≤ D)
    {f : MvPolynomial (Fin r) K} (hf : f.IsHomogeneous D) : f ∈ I := by
  rw [← support_sum_monomial_coeff f]
  refine I.sum_mem fun d hd => ?_
  have hd' : d.degree = D :=
    (DFunLike.congr_fun Finsupp.degree_eq_weight_one d).trans (hf (mem_support_iff.1 hd))
  obtain ⟨j, hj⟩ : ∃ j, d j ≠ 0 := by
    by_contra h
    have : d = 0 := Finsupp.ext fun j => not_not.1 fun hj => h ⟨j, hj⟩
    rw [this, map_zero] at hd'
    omega
  exact I.mem_of_dvd (X_dvd_monomial.2 (Or.inr hj)) (hI j)

/-- If `I` contains all variables, then `rk_I(D) = 0` for `D ≥ 1`. -/
theorem annRank_eq_zero (Y : Matrix (Fin m) (Fin r) K) {I : Ideal (MvPolynomial (Fin r) K)}
    (hI : ∀ j, (X j : MvPolynomial (Fin r) K) ∈ I) {D : ℕ} (hD : 1 ≤ D) : annRank Y I D = 0 := by
  have h : annSpace Y I D = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro _ ⟨n, hn, rfl⟩
    funext α
    exact (Submodule.mem_dualAnnihilator n).1 hn _
      ⟨mem_of_isHomogeneous_of_forall_X_mem hI hD (monForm_isHomogeneous Y α),
        monForm_isHomogeneous Y α⟩
  rw [annRank, h, finrank_bot]

/-- In degree `0` the height `a_I` is `0`. -/
theorem annHeight_zero (H : GVFHeight e K) (Y : Matrix (Fin m) (Fin r) K)
    (I : Ideal (MvPolynomial (Fin r) K)) : annHeight H Y I 0 = 0 := by
  have : Unique (Mon m 0) :=
    { default := ⟨0, by simp⟩
      uniq := fun α => Subtype.ext (funext fun i =>
        Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)).trans_eq α.2)) }
  by_cases h : annSpace Y I 0 = ⊥
  · rw [annHeight, h, H.subHeight_bot]
  · have h1 : annSpace Y I 0 = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
      rw [Module.finrank_pi, Fintype.card_unique]
      exact Nat.one_le_iff_ne_zero.2 fun h0 => h (Submodule.finrank_eq_zero.1 h0)
    set Z : Matrix (Mon m 0) (Fin 1) K := fun _ _ => 1 with hZ
    have h2 : LinearIndependent K Z.col :=
      linearIndependent_unique_iff.2 fun h0 => one_ne_zero (congrFun h0 default)
    have h3 : Submodule.span K (Set.range Z.col) = ⊤ := by
      refine Submodule.eq_top_iff'.2 fun v => ?_
      have : v = v default • Z.col 0 := by
        funext α
        rw [Unique.eq_default α]
        exact (mul_one _).symm
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    rw [annHeight, h1, ← h3, H.subHeight_eq_plucker Z h2]
    exact H.height_of_unique (by rw [minors, Matrix.det_unique]; exact one_ne_zero)

/-! ### The matrix of Proposition 3 -/

/-- The matrix `Θ` of Proposition 3: its row `(α', a)` has the coefficients of `x ^ α' * Gt a`. -/
noncomputable def multMatrix (M D : ℕ) (A : Finset K) (Gt : K → MvPolynomial (Fin m) K) :
    Matrix (Mon m (D - M) × A) (Mon m D) K :=
  fun p α => (monomial (monExp p.1) (1 : K) * Gt p.2).coeff (monExp α)

/-- A linear form `φ` is a linear form on the image of `μ` if it vanishes on the kernel of `μ`. -/
theorem exists_dual_comp_eq {V V₁ : Type*} [AddCommGroup V] [Module K V] [AddCommGroup V₁]
    [Module K V₁] (μ : V₁ →ₗ[K] V) (g : Module.Dual K V₁)
    (h : LinearMap.ker μ ≤ LinearMap.ker g) : ∃ φ : Module.Dual K V, φ ∘ₗ μ = g := by
  obtain ⟨ρ, hρ⟩ := ((LinearMap.ker μ).liftQ μ le_rfl).exists_leftInverse_of_injective
    (Submodule.ker_liftQ_eq_bot' _ μ rfl)
  refine ⟨(LinearMap.ker μ).liftQ g h ∘ₗ ρ, LinearMap.ext fun x => ?_⟩
  have h1 : ρ (μ x) = (LinearMap.ker μ).mkQ x := LinearMap.congr_fun hρ ((LinearMap.ker μ).mkQ x)
  simp [h1]

section

variable {Y : Matrix (Fin m) (Fin r) K} {I : Ideal (MvPolynomial (Fin r) K)} {M D : ℕ}
  {G : MvPolynomial (Fin r) K} {A : Finset K} {Gt : K → MvPolynomial (Fin m) K}

/-- The matrix `Θ` at the tuple of a linear form `n` that vanishes on `I_D`: the entry `(α', a)`
is `a * n (G * ℓ ^ α')`. -/
theorem multMatrix_mulVecLin_evalMon [Fintype (Mon m D)] (hMD : M ≤ D)
    (hG : G.IsHomogeneous M) (hGt : ∀ a ∈ A, (Gt a).IsHomogeneous M)
    (h : ∀ a ∈ A, aeval (linForm Y) (Gt a) - C a * G ∈ I)
    {n : Module.Dual K (MvPolynomial (Fin r) K)}
    (hn : n ∈ (I.restrictScalars K ⊓ homogeneousSubmodule (Fin r) K D).dualAnnihilator) :
    (multMatrix M D A Gt).mulVecLin (evalMon Y D n) =
      mulRight (fun a : A => (a : K)) (evalMon Y (D - M) (n ∘ₗ LinearMap.mulLeft K G)) := by
  funext p
  have hP : (monomial (monExp p.1) (1 : K) * Gt p.2).IsHomogeneous D := by
    have := (isHomogeneous_monomial (1 : K) (degree_monExp p.1)).mul (hGt p.2 p.2.2)
    rwa [Nat.sub_add_cancel hMD] at this
  have h1 : (multMatrix M D A Gt).mulVecLin (evalMon Y D n) p =
      n (monForm Y p.1 * aeval (linForm Y) (Gt p.2)) := by
    rw [← aeval_linForm_monomial, ← map_mul, ← sum_coeff_mul_evalMon Y hP n]
    rfl
  have h2 : monForm Y p.1 * (aeval (linForm Y) (Gt p.2) - C (p.2 : K) * G) ∈
      I.restrictScalars K ⊓ homogeneousSubmodule (Fin r) K D := by
    refine ⟨I.mul_mem_left _ (h p.2 p.2.2), ?_⟩
    have ha : (aeval (linForm Y) (Gt p.2)).IsHomogeneous M := by
      simpa using (hGt p.2 p.2.2).aeval (linForm Y) (linForm_isHomogeneous Y)
    have hc : (C (p.2 : K) * G).IsHomogeneous M := by
      simpa using (isHomogeneous_C (Fin r) (p.2 : K)).mul hG
    have := (monForm_isHomogeneous Y p.1).mul (ha.sub hc)
    rwa [Nat.sub_add_cancel hMD] at this
  have h3 := (Submodule.mem_dualAnnihilator n).1 hn _ h2
  rw [mul_sub, map_sub, sub_eq_zero] at h3
  rw [h1, h3]
  have h4 : monForm Y p.1 * (C (p.2 : K) * G) = (p.2 : K) • (G * monForm Y p.1) := by
    rw [smul_eq_C_mul]
    ring
  rw [h4, map_smul, smul_eq_mul, mul_comm]
  rfl

/-- If `n` vanishes on `I_D`, then `n (G ·)` vanishes on `(I : G)_{D - M}`. -/
theorem comp_mulLeft_mem_dualAnnihilator (hMD : M ≤ D) (hG : G.IsHomogeneous M)
    {n : Module.Dual K (MvPolynomial (Fin r) K)}
    (hn : n ∈ (I.restrictScalars K ⊓ homogeneousSubmodule (Fin r) K D).dualAnnihilator) :
    n ∘ₗ LinearMap.mulLeft K G ∈
      ((colon I G).restrictScalars K ⊓ homogeneousSubmodule (Fin r) K (D - M)).dualAnnihilator := by
  refine (Submodule.mem_dualAnnihilator _).2 fun f hf => ?_
  refine (Submodule.mem_dualAnnihilator n).1 hn _ ⟨mem_colon.1 hf.1, ?_⟩
  have := hG.mul ((mem_homogeneousSubmodule _ f).1 hf.2)
  rwa [Nat.add_sub_cancel' hMD] at this

/-- Every linear form that vanishes on `(I : G)_{D - M}` is `n (G ·)` on the forms of degree
`D - M`, for a linear form `n` that vanishes on `I_D`. -/
theorem exists_comp_mulLeft_eq (I : Ideal (MvPolynomial (Fin r) K)) (D M : ℕ)
    (G : MvPolynomial (Fin r) K) {n' : Module.Dual K (MvPolynomial (Fin r) K)}
    (hn' : n' ∈ ((colon I G).restrictScalars K ⊓
      homogeneousSubmodule (Fin r) K (D - M)).dualAnnihilator) :
    ∃ n ∈ (I.restrictScalars K ⊓ homogeneousSubmodule (Fin r) K D).dualAnnihilator,
      ∀ f : MvPolynomial (Fin r) K, f.IsHomogeneous (D - M) → n (G * f) = n' f := by
  set W := I.restrictScalars K ⊓ homogeneousSubmodule (Fin r) K D with hW
  set T := homogeneousSubmodule (Fin r) K (D - M) with hT
  obtain ⟨φ, hφ⟩ := exists_dual_comp_eq (W.mkQ ∘ₗ LinearMap.mulLeft K G ∘ₗ T.subtype)
    (n' ∘ₗ T.subtype) (by
      intro f hf
      have h1 : G * (f : MvPolynomial (Fin r) K) ∈ W := by
        simpa using hf
      exact (Submodule.mem_dualAnnihilator n').1 hn' _ ⟨mem_colon.2 h1.1, f.2⟩)
  refine ⟨φ ∘ₗ W.mkQ, (Submodule.mem_dualAnnihilator _).2 fun x hx => ?_, fun f hf => ?_⟩
  · simp [(Submodule.Quotient.mk_eq_zero W).2 hx]
  · exact LinearMap.congr_fun hφ ⟨f, hf⟩

/-- For a homogeneous ideal `I` and a form `G` of degree `M ≤ D`, a form of degree `D` in
`I + (G)` is the sum of a form in `I` and of a product of `G` with a form. -/
theorem exists_eq_add_mul_of_mem_sup (hI : I.IsHomogeneous (homogeneousSubmodule (Fin r) K))
    (hMD : M ≤ D) (hG : G.IsHomogeneous M) {x : MvPolynomial (Fin r) K}
    (hx : x ∈ I ⊔ Ideal.span {G}) (hxD : x.IsHomogeneous D) :
    ∃ i ∈ I, i.IsHomogeneous D ∧ ∃ f : MvPolynomial (Fin r) K, f.IsHomogeneous (D - M) ∧
      x = i + G * f := by
  obtain ⟨i, hi, y, hy, rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨f, rfl⟩ := Ideal.mem_span_singleton'.1 hy
  refine ⟨_, hI D hi, (mem_homogeneousSubmodule _ _).1 (Submodule.coe_mem _),
    (DirectSum.decompose (homogeneousSubmodule (Fin r) K) f (D - M) : _),
    (mem_homogeneousSubmodule _ _).1 (Submodule.coe_mem _), ?_⟩
  have h1 := DirectSum.decompose_of_mem_same (homogeneousSubmodule (Fin r) K)
    ((mem_homogeneousSubmodule _ _).2 hxD)
  rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add] at h1
  have h2 := DirectSum.coe_decompose_mul_add_of_left_mem (homogeneousSubmodule (Fin r) K)
    (i := M) (j := D - M) (b := f) ((mem_homogeneousSubmodule M G).2 hG)
  rw [Nat.add_sub_cancel' hMD] at h2
  rw [mul_comm f G, h2] at h1
  rw [mul_comm f G]
  exact h1.symm

/-- The image of `N_D(I)` under `Θ` is `(a)_a ⊗ N_{D - M}(I : G)`. -/
theorem map_multMatrix_annSpace [Fintype (Mon m D)] (hMD : M ≤ D)
    (hG : G.IsHomogeneous M) (hGt : ∀ a ∈ A, (Gt a).IsHomogeneous M)
    (h : ∀ a ∈ A, aeval (linForm Y) (Gt a) - C a * G ∈ I) :
    (annSpace Y I D).map (multMatrix M D A Gt).mulVecLin =
      (annSpace Y (colon I G) (D - M)).map (mulRight fun a : A => (a : K)) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_, ⟨n, hn, rfl⟩, rfl⟩
    rw [multMatrix_mulVecLin_evalMon hMD hG hGt h hn]
    exact Submodule.mem_map_of_mem
      (Submodule.mem_map_of_mem (comp_mulLeft_mem_dualAnnihilator hMD hG hn))
  · rintro _ ⟨_, ⟨n', hn', rfl⟩, rfl⟩
    obtain ⟨n, hn, hnn'⟩ := exists_comp_mulLeft_eq I D M G hn'
    refine ⟨evalMon Y D n, Submodule.mem_map_of_mem hn, ?_⟩
    rw [multMatrix_mulVecLin_evalMon hMD hG hGt h hn]
    congr 1
    funext α
    exact hnn' _ (monForm_isHomogeneous Y α)

/-- The part of `N_D(I)` in the kernel of `Θ` is `N_D(I + (G))`. -/
theorem annSpace_inf_ker_multMatrix [Fintype (Mon m D)] (hY : LinearIndependent K Y.col)
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin r) K)) (hMD : M ≤ D)
    (hG : G.IsHomogeneous M) (hA : ∃ a ∈ A, a ≠ 0) (hGt : ∀ a ∈ A, (Gt a).IsHomogeneous M)
    (h : ∀ a ∈ A, aeval (linForm Y) (Gt a) - C a * G ∈ I) :
    annSpace Y I D ⊓ LinearMap.ker (multMatrix M D A Gt).mulVecLin =
      annSpace Y (I ⊔ Ideal.span {G}) D := by
  have hv : (fun a : A => (a : K)) ≠ 0 := by
    obtain ⟨a, ha, ha0⟩ := hA
    exact fun h0 => ha0 (congrFun h0 ⟨a, ha⟩)
  refine le_antisymm ?_ ?_
  · rintro _ ⟨⟨n, hn, rfl⟩, h0⟩
    refine Submodule.mem_map_of_mem ((Submodule.mem_dualAnnihilator _).2 fun x hx => ?_)
    have h0 := LinearMap.mem_ker.1 h0
    rw [multMatrix_mulVecLin_evalMon hMD hG hGt h hn] at h0
    have h1 : evalMon Y (D - M) (n ∘ₗ LinearMap.mulLeft K G) = 0 :=
      mulRight_injective hv (h0.trans (map_zero _).symm)
    have h2 : homogeneousSubmodule (Fin r) K (D - M) ≤
        LinearMap.ker (n ∘ₗ LinearMap.mulLeft K G) := by
      rw [← span_monForm hY, Submodule.span_le]
      rintro _ ⟨α, rfl⟩
      exact congrFun h1 α
    obtain ⟨i, hi, hiD, f, hf, rfl⟩ := exists_eq_add_mul_of_mem_sup hI hMD hG hx.1 hx.2
    rw [map_add, (Submodule.mem_dualAnnihilator n).1 hn i ⟨hi, hiD⟩, zero_add]
    exact h2 hf
  · rintro _ ⟨n, hn, rfl⟩
    have hn' : n ∈ (I.restrictScalars K ⊓ homogeneousSubmodule (Fin r) K D).dualAnnihilator :=
      (Submodule.mem_dualAnnihilator _).2 fun x hx =>
        (Submodule.mem_dualAnnihilator n).1 hn x ⟨Ideal.mem_sup_left hx.1, hx.2⟩
    refine ⟨Submodule.mem_map_of_mem hn', LinearMap.mem_ker.2 ?_⟩
    rw [multMatrix_mulVecLin_evalMon hMD hG hGt h hn']
    have h1 : evalMon Y (D - M) (n ∘ₗ LinearMap.mulLeft K G) = 0 := by
      funext α
      refine (Submodule.mem_dualAnnihilator n).1 hn _
        ⟨Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self G)), ?_⟩
      have := hG.mul (monForm_isHomogeneous Y α)
      rwa [Nat.add_sub_cancel' hMD] at this
    rw [h1, map_zero]

end

/-! ### The Hilbert function is additive, and Proposition 3 -/

/-- The dimension of a subspace is the dimension of its image plus the dimension of its part in
the kernel. -/
theorem finrank_eq_finrank_map_add {V V' : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup V'] [Module K V'] (f : V →ₗ[K] V') (U : Submodule K V)
    [FiniteDimensional K U] :
    Module.finrank K U =
      Module.finrank K (U.map f) + Module.finrank K (U ⊓ LinearMap.ker f : Submodule K V) := by
  have h := (f.domRestrict U).finrank_range_add_finrank_ker
  have h1 : Module.finrank K (LinearMap.ker (f.domRestrict U)) =
      Module.finrank K (U ⊓ LinearMap.ker f : Submodule K V) := by
    rw [LinearMap.ker_domRestrict, ← Submodule.map_comap_subtype]
    exact (Submodule.equivMapOfInjective _ U.subtype_injective _).finrank_eq
  rw [LinearMap.range_domRestrict, h1] at h
  exact h.symm

/-- The space `(v_j)_j ⊗ U` has the dimension of `U`, if `v ≠ 0`. -/
theorem finrank_map_mulRight {ι κ : Type*} {v : κ → K} (hv : v ≠ 0) (U : Submodule K (ι → K)) :
    Module.finrank K (U.map (mulRight v)) = Module.finrank K U :=
  (Submodule.equivMapOfInjective _ (mulRight_injective hv) U).finrank_eq.symm

/-- For a homogeneous ideal the Hilbert function is additive:
`rk_I(D) = rk_{I : G}(D - M) + rk_{I + (G)}(D)`. -/
theorem annRank_eq_add {Y : Matrix (Fin m) (Fin r) K} (hY : LinearIndependent K Y.col)
    {I : Ideal (MvPolynomial (Fin r) K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin r) K))
    {M D : ℕ} (hMD : M ≤ D) {G : MvPolynomial (Fin r) K} (hG : G.IsHomogeneous M) :
    annRank Y I D = annRank Y (colon I G) (D - M) + annRank Y (I ⊔ Ideal.span {G}) D := by
  have := Fintype.ofFinite (Mon m D)
  obtain ⟨Gt, hGt, hGt'⟩ := exists_aeval_linForm_eq hY hG
  have h1 : ∀ a ∈ ({1} : Finset K), ((fun _ : K => Gt) a).IsHomogeneous M := fun _ _ => hGt
  have h2 : ∀ a ∈ ({1} : Finset K), aeval (linForm Y) ((fun _ : K => Gt) a) - C a * G ∈ I := by
    intro a ha
    rw [Finset.mem_singleton.1 ha, hGt', map_one, one_mul, sub_self]
    exact I.zero_mem
  have hv : (fun a : ({1} : Finset K) => (a : K)) ≠ 0 :=
    fun h0 => one_ne_zero (congrFun h0 ⟨1, Finset.mem_singleton_self 1⟩)
  have h3 := finrank_eq_finrank_map_add (multMatrix M D {1} fun _ => Gt).mulVecLin
    (annSpace Y I D)
  rw [map_multMatrix_annSpace hMD hG h1 h2, annSpace_inf_ker_multMatrix hY hI hMD hG
    ⟨1, Finset.mem_singleton_self 1, one_ne_zero⟩ h1 h2, finrank_map_mulRight hv] at h3
  exact h3

/-- The cost of the matrix `Θ` is the cost of the family of the forms `Gt a`. -/
theorem matCost_multMatrix {H : GVFHeight e K} (R : H.Repr) {M D : ℕ} [Fintype (Mon m D)]
    [Nonempty (Mon m (D - M))] (hMD : M ≤ D) {A : Finset K} {Gt : K → MvPolynomial (Fin m) K}
    (hGt : ∀ a ∈ A, (Gt a).IsHomogeneous M) :
    matCost R (multMatrix M D A Gt) = polyCost R (fun a : A => Gt a) := by
  have h1 : ∀ (v : R.Ω) (p : Mon m (D - M) × A),
      locNorm (R.abv v) (multMatrix M D A Gt p) = polyNorm (R.abv v) (Gt p.2) := by
    intro v p
    have hP : (monomial (monExp p.1) (1 : K) * Gt p.2).IsHomogeneous D := by
      have := (isHomogeneous_monomial (1 : K) (degree_monExp p.1)).mul (hGt p.2 p.2.2)
      rwa [Nat.sub_add_cancel hMD] at this
    rw [← polyNorm_monomial_mul (R.abv v) (monExp p.1) (Gt p.2)]
    exact locNorm_coeff (R.abv v) _ monExp monExp_injective fun d hd =>
      exists_monExp_eq
        ((DFunLike.congr_fun Finsupp.degree_eq_weight_one d).trans (hP (mem_support_iff.1 hd)))
  unfold matCost polyCost matNorm
  simp_rw [h1]
  congr 1
  funext v
  congr 1
  exact Function.Surjective.iSup_comp (f := (Prod.snd : Mon m (D - M) × A → A))
    Prod.snd_surjective fun a : A => polyNorm (R.abv v) (Gt a)

/-- **Proposition 3.** Let `I` be a homogeneous ideal, let `G` be a form of degree `M` and let
`Gt a`, for the elements `a` of a finite set `A`, be forms of degree `M` in `m` variables whose
values at the linear forms are `a * G` modulo `I`. Then
`a_I(D) ≥ a_{I + (G)}(D) + a_{I : G}(D - M) + rk_{I : G}(D - M) * (h(A) - cost Gt)`. -/
theorem annHeight_ge {H : GVFHeight e K} (R : H.Repr) {Y : Matrix (Fin m) (Fin r) K}
    (hY : LinearIndependent K Y.col) {I : Ideal (MvPolynomial (Fin r) K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin r) K)) {M D : ℕ} (hMD : M ≤ D)
    {G : MvPolynomial (Fin r) K} (hG : G.IsHomogeneous M) (A : Finset K)
    (hA : ∃ a ∈ A, a ≠ 0) (Gt : K → MvPolynomial (Fin m) K)
    (hGt : ∀ a ∈ A, (Gt a).IsHomogeneous M)
    (h : ∀ a ∈ A, aeval (linForm Y) (Gt a) - C a * G ∈ I) :
    annHeight H Y (I ⊔ Ideal.span {G}) D + annHeight H Y (colon I G) (D - M) +
        annRank Y (colon I G) (D - M) *
          (H.height (fun a : A => (a : K)) - polyCost R (fun a : A => Gt a)) ≤
      annHeight H Y I D := by
  have := Fintype.ofFinite (Mon m D)
  have hv : (fun a : A => (a : K)) ≠ 0 := by
    obtain ⟨a, ha, ha0⟩ := hA
    exact fun h0 => ha0 (congrFun h0 ⟨a, ha⟩)
  have h1 := map_multMatrix_annSpace (Y := Y) hMD hG hGt h
  have h2 := annSpace_inf_ker_multMatrix hY hI hMD hG hA hGt h
  have h3 : Module.finrank K ((annSpace Y I D).map (multMatrix M D A Gt).mulVecLin) =
      annRank Y (colon I G) (D - M) := by
    rw [h1, finrank_map_mulRight hv, annRank]
  by_cases hΘ : multMatrix M D A Gt = 0
  · have h5 : annSpace Y (I ⊔ Ideal.span {G}) D = annSpace Y I D := by
      rw [← h2, hΘ]
      simp
    have h6 : annRank Y (colon I G) (D - M) = 0 := by
      rw [← h3, hΘ]
      simp
    have h7 : annSpace Y (colon I G) (D - M) = ⊥ := Submodule.finrank_eq_zero.1 h6
    simp [annHeight, h5, h6, h7, H.subHeight_bot]
  · have : Nonempty (Mon m (D - M)) := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      exact hΘ (funext fun p => (hne.false p.1).elim)
    have h4 := subHeight_ker_add_subHeight_map_le_cost R (annSpace Y I D) _ hΘ
    rw [h2, h3, h1, H.subHeight_map_mulRight _ hv, matCost_multMatrix R hMD hGt] at h4
    simp only [annHeight, annRank] at h4 ⊢
    linarith

end P0102.BigLift
