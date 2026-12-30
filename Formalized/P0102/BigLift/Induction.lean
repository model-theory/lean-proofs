module

public import Formalized.P0102.BigLift.Duality
public import Formalized.P0102.BigLift.Weights
public import Formalized.P0102.BigLift.Symmetric
public import Formalized.P0102.Places.Main
public import Mathlib.Algebra.MvPolynomial.Cardinal

/-!
# The sum of the successive minima

This file is Step 5 of the proof that is described in `Formalized.P0102.BigLift.Main`.

Let `ν_1 ≤ … ≤ ν_r` be real numbers `≥ 0`, and `Y` a matrix of rank `r`. The hypothesis
`P0102.BigLift.MinHyp H Y ν` says that every vector `Y c` over a countable extension, with last
nonzero coefficient `c k`, has height at least `ν k`.

* `P0102.BigLift.annHeight_ge_minWeight` (Proposition 8): under this hypothesis, for every
  homogeneous ideal `I` and every `ε > 0` there is `C` with
  `a_I(D) ≥ w_I(D) - (ε D + C) rk_I(D)` for all `D`. The proof is a Noetherian induction on `I`.
  If `I` contains all variables, there is nothing to show. If `I` is not prime, then `G G' ∈ I`
  for two forms outside `I`, and Proposition 3 with the family `{1}` and Lemma 7 (i) reduce `I` to
  `I : G` and `I + (G)` (`step_of_not_isPrime`). If `I` is prime, the duality (Proposition 1) is
  applied to the field `P0102.BigLift.degZero`: the quotients of two forms of the same degree at
  the tuple `(ℓ_i / ℓ_{i₀})` of the field of fractions of `K[z] / I`. By the hypothesis it has no
  height with a small value at this tuple, so there is a certificate
  (`P0102.BigLift.exists_certificate`), and Proposition 3 and Lemma 7 (ii) reduce `I` to
  `I + (G)` and to smaller degrees (`step_of_isPrime`).
* `P0102.BigLift.sum_minima_le` (Theorem 9): the sum of the `ν k` is at most the Plücker height of
  `Y` plus `ρ r log r`. This is Proposition 8 for the ideal `0`, with Lemma 7 (iii) and
  Proposition 4, for a large degree.
-/

@[expose] public section

universe w

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

namespace P0102.BigLift

variable {e : ℝ} {K : Type w} [Field K]

section field
variable {L : Type w} [Field L] {m : ℕ}

/-- A form of degree `M` at a multiple `μ w` of a tuple is `μ ^ M` times its value at `w`. -/
theorem eval₂_mul_left (g : K →+* L) (μ : L) (w : Fin m → L) {M : ℕ}
    {P : MvPolynomial (Fin m) K} (hP : P.IsHomogeneous M) :
    P.eval₂ g (fun i => μ * w i) = μ ^ M * P.eval₂ g w := by
  rw [eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h : ∑ i, d i = M := by
    rw [hP.degree_eq_sum_deg_support hd]
    exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by simpa using hi).symm
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h]
  ring

/-- The quotients `P(u) / Q(u)` of two forms of the same degree over `K`. -/
def degZero (g : K →+* L) (u : Fin m → L) : Subfield L where
  carrier := {s | ∃ (M : ℕ) (P Q : MvPolynomial (Fin m) K), P.IsHomogeneous M ∧
    Q.IsHomogeneous M ∧ Q.eval₂ g u ≠ 0 ∧ s * Q.eval₂ g u = P.eval₂ g u}
  mul_mem' := by
    rintro s s' ⟨M, P, Q, hP, hQ, h0, h⟩ ⟨M', P', Q', hP', hQ', h0', h'⟩
    refine ⟨M + M', P * P', Q * Q', hP.mul hP', hQ.mul hQ', ?_, ?_⟩
    · rw [eval₂_mul]; exact mul_ne_zero h0 h0'
    · rw [eval₂_mul, eval₂_mul, ← h, ← h']; ring
  one_mem' := ⟨0, 1, 1, isHomogeneous_one _ _, isHomogeneous_one _ _, by simp, by simp⟩
  add_mem' := by
    rintro s s' ⟨M, P, Q, hP, hQ, h0, h⟩ ⟨M', P', Q', hP', hQ', h0', h'⟩
    refine ⟨M + M', P * Q' + Q * P', Q * Q', (hP.mul hQ').add (hQ.mul hP'), hQ.mul hQ', ?_, ?_⟩
    · rw [eval₂_mul]; exact mul_ne_zero h0 h0'
    · rw [eval₂_add, eval₂_mul, eval₂_mul, eval₂_mul, ← h, ← h']; ring
  zero_mem' := ⟨0, 0, 1, isHomogeneous_zero _ _ _, isHomogeneous_one _ _, by simp, by simp⟩
  neg_mem' := by
    rintro s ⟨M, P, Q, hP, hQ, h0, h⟩
    exact ⟨M, -P, Q, hP.neg, hQ, h0, by rw [eval₂_neg, ← h]; ring⟩
  inv_mem' := by
    rintro s ⟨M, P, Q, hP, hQ, h0, h⟩
    rcases eq_or_ne s 0 with rfl | hs
    · exact ⟨M, P, Q, hP, hQ, h0, by simpa using h⟩
    · have hP0 : P.eval₂ g u ≠ 0 := by rw [← h]; exact mul_ne_zero hs h0
      exact ⟨M, Q, P, hQ, hP, hP0, by rw [← h]; field_simp⟩

/-- The elements of `K` are quotients of forms of degree `0`. -/
theorem algebraMap_mem_degZero (g : K →+* L) (u : Fin m → L) (a : K) : g a ∈ degZero g u :=
  ⟨0, C a, 1, isHomogeneous_C _ _, isHomogeneous_one _ _, by simp, by simp⟩

/-- If one entry of `u` is `1`, then the value of a form at `u` is a quotient of two forms of the
same degree. -/
theorem eval₂_mem_degZero (g : K →+* L) {u : Fin m → L} {i₀ : Fin m} (h1 : u i₀ = 1) {M : ℕ}
    {P : MvPolynomial (Fin m) K} (hP : P.IsHomogeneous M) : P.eval₂ g u ∈ degZero g u :=
  ⟨M, P, X i₀ ^ M, hP, by simpa using (isHomogeneous_X K i₀).pow M, by simp [h1], by simp [h1]⟩

end field

/-- The field of fractions of `K[z] / I` is countable, if `K` is. -/
theorem countable_fractionRing [Countable K] (r : ℕ) (I : Ideal (MvPolynomial (Fin r) K)) :
    Countable (FractionRing (MvPolynomial (Fin r) K ⧸ I)) := by
  have h1 : Countable (MvPolynomial (Fin r) K) :=
    Cardinal.mk_le_aleph0_iff.1 (cardinalMk_le_max_lift.trans (by simp))
  have h2 : Countable (MvPolynomial (Fin r) K ⧸ I) :=
    (Ideal.Quotient.mk_surjective (I := I)).countable
  exact (IsLocalization.mk'_surjective (nonZeroDivisors (MvPolynomial (Fin r) K ⧸ I))
    (S := FractionRing (MvPolynomial (Fin r) K ⧸ I))).countable
    (f := fun p : _ × _ => IsLocalization.mk' _ p.1 p.2)

/-- The hypothesis (Min): every vector `Y c` over a countable extension, with last nonzero
coefficient `c k`, has height at least `ν k`. -/
def MinHyp (H : GVFHeight e K) {m r : ℕ} (Y : Matrix (Fin m) (Fin r) K) (ν : Fin r → ℝ) : Prop :=
  ∀ (F : Type w) [Field F] [Countable F] (H' : GVFHeight e F) (f : K →+* F),
    (∀ {n : ℕ} (x : Fin n → K), H'.toFun (f ∘ x) = H.toFun x) →
    ∀ (c : Fin r → F) (k : Fin r), c k ≠ 0 → (∀ j, k < j → c j = 0) →
      ν k ≤ H'.height ((Y.map f).mulVec c)

/-- The certificate of Case 3, for a homomorphism `φ` from `K[z]` to a countable field with
kernel `I`. Let `ℓ_{i₀} ∉ I` and `u = (φ ℓ_i / φ ℓ_{i₀})`. The field of the quotients of forms of
the same degree at `u` contains the `c_j = φ z_j / φ ℓ_{i₀}`, and `u = Y c`. By the hypothesis on
the minima no height on it has `h(u) ≤ ν_k - ε`, so the duality gives forms `Gt a`. -/
theorem exists_certificate_aux {H : GVFHeight e K} (R : H.Repr) {m r : ℕ}
    {Y : Matrix (Fin m) (Fin r) K} (hY : LinearIndependent K Y.col) {ν : Fin r → ℝ}
    (hmin : MinHyp H Y ν) (I : Ideal (MvPolynomial (Fin r) K)) (k : Fin r)
    (hkI : (X k : MvPolynomial (Fin r) K) ∉ I)
    (hk : ∀ j, k < j → (X j : MvPolynomial (Fin r) K) ∈ I) {ε : ℝ} (hε : 0 < ε)
    {L : Type w} [Field L] [Countable L] (φ : MvPolynomial (Fin r) K →+* L)
    (hφ : ∀ p, φ p = 0 ↔ p ∈ I) :
    ∃ (M : ℕ) (A : Finset K) (Gt : K → MvPolynomial (Fin m) K) (G : MvPolynomial (Fin r) K),
      1 ≤ M ∧ (∃ a ∈ A, a ≠ 0) ∧ (∀ a ∈ A, (Gt a).IsHomogeneous M) ∧ G.IsHomogeneous M ∧ G ∉ I ∧
      (∀ a ∈ A, aeval (linForm Y) (Gt a) - C a * G ∈ I) ∧
      M * (ν k - ε) + polyCost R (fun a : A => Gt a) < H.height (fun a : A => (a : K)) := by
  classical
  let g : K →+* L := φ.comp C
  have hφa : ∀ P : MvPolynomial (Fin m) K,
      φ (aeval (linForm Y) P) = P.eval₂ g (fun i => φ (linForm Y i)) := fun P => by
    rw [aeval_def, hom_eval₂]; rfl
  choose Xt hXt hXt' using fun j : Fin r => exists_aeval_linForm_eq hY (isHomogeneous_X K j)
  -- one of the linear forms does not lie in `I`
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, φ (linForm Y i₀) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hkI ((hφ _).1 ?_)
    have h1 := hφa (Xt k)
    rw [hXt' k] at h1
    have h2 : (fun i => φ (linForm Y i)) = fun i => (0 : L) * (0 : L) := by
      funext i; rw [hcon i, zero_mul]
    rw [h1, h2, eval₂_mul_left g 0 (fun _ => 0) (hXt k)]
    simp
  set lam : L := φ (linForm Y i₀) with hlam
  let u : Fin m → L := fun i => lam⁻¹ * φ (linForm Y i)
  have hu1 : u i₀ = 1 := inv_mul_cancel₀ hi₀
  have key : ∀ {M : ℕ} {P : MvPolynomial (Fin m) K}, P.IsHomogeneous M →
      φ (aeval (linForm Y) P) = lam ^ M * P.eval₂ g u := fun {M P} hP => by
    rw [hφa, ← eval₂_mul_left g lam u hP]
    congr 1
    funext i
    simp only [u]
    rw [mul_inv_cancel_left₀ hi₀]
  have hX : ∀ j, (Xt j).eval₂ g u = lam⁻¹ * φ (X j) := fun j => by
    have := key (hXt j)
    rw [hXt' j, pow_one] at this
    rw [this, inv_mul_cancel_left₀ hi₀]
  let F : Subfield L := degZero g u
  let f : K →+* F := g.codRestrict F (algebraMap_mem_degZero g u)
  let u' : Fin m → F := fun i =>
    ⟨u i, by simpa using eval₂_mem_degZero g hu1 (isHomogeneous_X K i)⟩
  let c : Fin r → F := fun j => ⟨(Xt j).eval₂ g u, eval₂_mem_degZero g hu1 (hXt j)⟩
  have hsub : ∀ P : MvPolynomial (Fin m) K, ((P.eval₂ f u' : F) : L) = P.eval₂ g u := fun P =>
    hom_eval₂ P f F.subtype u'
  have hu : ∀ s : F, ∃ (M : ℕ) (P Q : MvPolynomial (Fin m) K), P.IsHomogeneous M ∧
      Q.IsHomogeneous M ∧ Q.eval₂ f u' ≠ 0 ∧ s * Q.eval₂ f u' = P.eval₂ f u' := fun s => by
    obtain ⟨M, P, Q, hP, hQ, h0, h⟩ := s.2
    refine ⟨M, P, Q, hP, hQ, fun h' => h0 ?_, Subtype.ext ?_⟩
    · rw [← hsub, h']; rfl
    · rw [Subfield.coe_mul, hsub, hsub]; exact h
  have hu0 : u' ≠ 0 := fun h => by
    have := congrArg (fun x : F => (x : L)) (congrFun h i₀)
    simp [u', hu1] at this
  rcases exists_height_or_certificate R f u' hu hu0 (ν k - ε) with
    ⟨H', hH', hle⟩ | ⟨M, A, G, c', hM, hA, hG, hc', hGc, hcost⟩
  · exfalso
    have hck : c k ≠ 0 := fun h => by
      have := congrArg (fun x : F => (x : L)) h
      simp only [c, hX] at this
      exact hkI ((hφ _).1 (by simpa [hi₀] using this))
    have hcj : ∀ j, k < j → c j = 0 := fun j hj => Subtype.ext (by
      simp only [c, hX]
      rw [(hφ _).2 (hk j hj)]; simp)
    have hv : (Y.map f).mulVec c = u' := by
      funext i
      refine Subtype.ext ?_
      change F.subtype (∑ j, f (Y i j) * c j) = lam⁻¹ * φ (linForm Y i)
      rw [map_sum, linForm, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_mul]
      change g (Y i j) * (Xt j).eval₂ g u = lam⁻¹ * (g (Y i j) * _)
      rw [hX]; ring
    have := hmin F H' f hH' c k hck hcj
    rw [hv] at this
    linarith
  · obtain ⟨a₀, ha₀, ha₀0⟩ := hA
    have hφG : ∀ a ∈ A, φ (aeval (linForm Y) (G a)) = lam ^ M * ((c' : L) * g a) := fun a ha => by
      rw [key (hG a ha), ← hsub, hGc a ha]; rfl
    refine ⟨M, A, G, C a₀⁻¹ * aeval (linForm Y) (G a₀), hM, ⟨a₀, ha₀, ha₀0⟩, hG, ?_, ?_, ?_, hcost⟩
    · have hl : ∀ i, (linForm Y i).IsHomogeneous 1 := fun i =>
        IsHomogeneous.sum _ _ _ fun j _ => by
          simpa using (isHomogeneous_C (Fin r) (Y i j)).mul (isHomogeneous_X K j)
      simpa using (isHomogeneous_C (Fin r) a₀⁻¹).mul ((hG a₀ ha₀).aeval (linForm Y) hl)
    · rw [← hφ, map_mul, hφG a₀ ha₀]
      have h1 : (c' : L) ≠ 0 := fun h => hc' (Subtype.ext h)
      have h2 : g a₀ ≠ 0 := (map_ne_zero g).2 ha₀0
      have h3 : φ (C a₀⁻¹) ≠ 0 := (map_ne_zero g).2 (inv_ne_zero ha₀0)
      exact mul_ne_zero h3 (mul_ne_zero (pow_ne_zero _ hi₀) (mul_ne_zero h1 h2))
    · intro a ha
      rw [← hφ, map_sub, map_mul, map_mul, hφG a ha, hφG a₀ ha₀]
      have h2 : g a₀ ≠ 0 := (map_ne_zero g).2 ha₀0
      change _ - g a * (g a₀⁻¹ * _) = 0
      rw [map_inv₀]
      field_simp
      ring

/-- **The certificate of Case 3.** Let `I` be a prime ideal and `z_k` the last variable outside
`I`. Under the hypothesis on the minima there are a form `G ∉ I` of a degree `M ≥ 1` and forms
`Gt a` of degree `M` in `m` variables, for the elements `a` of a finite set `A`, whose values at the
linear forms are `a * G` modulo `I`, with `M (ν_k - ε) + cost Gt < h(A)`. -/
theorem exists_certificate [Countable K] {H : GVFHeight e K} (R : H.Repr) {m r : ℕ}
    {Y : Matrix (Fin m) (Fin r) K} (hY : LinearIndependent K Y.col) {ν : Fin r → ℝ}
    (hmin : MinHyp H Y ν) (I : Ideal (MvPolynomial (Fin r) K)) [I.IsPrime] (k : Fin r)
    (hkI : (X k : MvPolynomial (Fin r) K) ∉ I)
    (hk : ∀ j, k < j → (X j : MvPolynomial (Fin r) K) ∈ I) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (A : Finset K) (Gt : K → MvPolynomial (Fin m) K) (G : MvPolynomial (Fin r) K),
      1 ≤ M ∧ (∃ a ∈ A, a ≠ 0) ∧ (∀ a ∈ A, (Gt a).IsHomogeneous M) ∧ G.IsHomogeneous M ∧ G ∉ I ∧
      (∀ a ∈ A, aeval (linForm Y) (Gt a) - C a * G ∈ I) ∧
      M * (ν k - ε) + polyCost R (fun a : A => Gt a) < H.height (fun a : A => (a : K)) := by
  have := countable_fractionRing r I
  refine exists_certificate_aux R hY hmin I k hkI hk hε
    ((algebraMap (MvPolynomial (Fin r) K ⧸ I) (FractionRing (MvPolynomial (Fin r) K ⧸ I))).comp
      (Ideal.Quotient.mk I)) fun p => ?_
  rw [RingHom.comp_apply, map_eq_zero_iff _ (IsFractionRing.injective _ _),
    Ideal.Quotient.eq_zero_iff_mem]

section induction
variable {H : GVFHeight e K} {m r : ℕ} {Y : Matrix (Fin m) (Fin r) K}

/-- Finitely many degrees are covered by a large constant: there is `C ≥ C₀` such that the bound
`w_I(D) - (ε D + C') rk_I(D) ≤ a_I(D)` holds for all `C' ≥ C` and all `D < s`. -/
theorem exists_const_lt (H : GVFHeight e K) (hY : LinearIndependent K Y.col) (ν : Fin r → ℝ)
    (I : Ideal (MvPolynomial (Fin r) K)) {ε : ℝ} (hε : 0 ≤ ε) (C₀ : ℝ) (s : ℕ) :
    ∃ C, C₀ ≤ C ∧ ∀ C', C ≤ C' → ∀ D < s,
      minWeight ν I D - (ε * D + C') * annRank Y I D ≤ annHeight H Y I D := by
  induction s with
  | zero => exact ⟨C₀, le_rfl, fun _ _ D hD => absurd hD (Nat.not_lt_zero _)⟩
  | succ s ih =>
    obtain ⟨C, hC, h⟩ := ih
    refine ⟨max C |minWeight ν I s - annHeight H Y I s|, hC.trans (le_max_left _ _),
      fun C' hC' D hD => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hD with hD | rfl
    · exact h C' ((le_max_left _ _).trans hC') D hD
    · rcases Nat.eq_zero_or_pos (annRank Y I D) with h0 | h0
      · rw [minWeight_eq_zero hY ν h0, h0]
        simpa [annHeight] using H.subHeight_nonneg (annSpace Y I D)
      · have h1 : (1 : ℝ) ≤ annRank Y I D := by exact_mod_cast h0
        have h2 : |minWeight ν I D - annHeight H Y I D| ≤ C' := (le_max_right _ _).trans hC'
        have h3 : 0 ≤ ε * D := by positivity
        have h4 := le_abs_self (minWeight ν I D - annHeight H Y I D)
        have h5 := abs_nonneg (minWeight ν I D - annHeight H Y I D)
        nlinarith [mul_nonneg (add_nonneg h3 (h5.trans h2)) (sub_nonneg.2 h1)]

/-- One step of Case 2: the bounds for `I : G` in degree `D - s` and for `I + (G)` in degree `D`
give the bound for `I` in degree `D`. -/
theorem step_of_not_isPrime (R : H.Repr) (hY : LinearIndependent K Y.col) {ν : Fin r → ℝ}
    (h0 : ∀ k, 0 ≤ ν k) {I : Ideal (MvPolynomial (Fin r) K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin r) K)) {s D : ℕ} (hsD : s ≤ D)
    {G : MvPolynomial (Fin r) K} (hG : G.IsHomogeneous s)
    {Gt : MvPolynomial (Fin m) K} (hGt : Gt.IsHomogeneous s) (hGt' : aeval (linForm Y) Gt = G)
    {ε C₁ C₂ : ℝ} (hε : 0 ≤ ε)
    (h1 : minWeight ν (colon I G) (D - s) -
        (ε * (D - s : ℕ) + C₁) * annRank Y (colon I G) (D - s) ≤
      annHeight H Y (colon I G) (D - s))
    (h2 : minWeight ν (I ⊔ Ideal.span {G}) D - (ε * D + C₂) * annRank Y (I ⊔ Ideal.span {G}) D ≤
      annHeight H Y (I ⊔ Ideal.span {G}) D) :
    minWeight ν I D - (ε * D + (max C₁ C₂ + s * (⨆ k, ν k) +
        |polyCost R (fun _ : ({1} : Finset K) => Gt)|)) * annRank Y I D ≤ annHeight H Y I D := by
  have h3 := annHeight_ge R hY hI hsD hG {1} ⟨1, by simp, one_ne_zero⟩ (fun _ => Gt)
    (fun _ _ => hGt) (fun a ha => by
      rw [Finset.mem_singleton.1 ha, hGt']; simp)
  have h4 : H.height (fun a : ({1} : Finset K) => (a : K)) = 0 := by
    have : Unique ({1} : Finset K) :=
      ⟨⟨⟨1, by simp⟩⟩, fun a => Subtype.ext (Finset.mem_singleton.1 a.2)⟩
    exact H.height_of_unique (by simp [this.default_eq (⟨1, by simp⟩ : ({1} : Finset K))])
  have h5 := minWeight_le_add hY ν hI hsD hG
  have h6 := annRank_eq_add hY hI hsD hG
  rw [h4] at h3
  set c := polyCost R (fun _ : ({1} : Finset K) => Gt)
  set r₁ : ℝ := (annRank Y (colon I G) (D - s) : ℝ)
  set r₂ : ℝ := (annRank Y (I ⊔ Ideal.span {G}) D : ℝ)
  have h7 : (annRank Y I D : ℝ) = r₁ + r₂ := by rw [h6]; push_cast; rfl
  have hr₁ : 0 ≤ r₁ := Nat.cast_nonneg _
  have hr₂ : 0 ≤ r₂ := Nat.cast_nonneg _
  have hs : 0 ≤ (s : ℝ) * ⨆ k, ν k := mul_nonneg (Nat.cast_nonneg _) (Real.iSup_nonneg h0)
  have h8 : ((D - s : ℕ) : ℝ) ≤ D := by exact_mod_cast Nat.sub_le D s
  have h1' : minWeight ν (colon I G) (D - s) - (ε * D + C₁) * r₁ ≤
      annHeight H Y (colon I G) (D - s) := by
    nlinarith [mul_nonneg (mul_nonneg hε (sub_nonneg.2 h8)) hr₁]
  rw [h7]
  nlinarith [le_max_left C₁ C₂, le_max_right C₁ C₂, le_abs_self c, neg_abs_le c, abs_nonneg c,
    mul_nonneg hr₁ (sub_nonneg.2 (le_max_left C₁ C₂)),
    mul_nonneg hr₂ (sub_nonneg.2 (le_max_right C₁ C₂)), mul_nonneg hs hr₂,
    mul_nonneg (abs_nonneg c) hr₂, mul_nonneg (sub_nonneg.2 (le_abs_self c)) hr₁,
    mul_nonneg (add_nonneg (abs_nonneg c) (abs_nonneg c)) hr₁,
    mul_nonneg hr₁ (add_nonneg (abs_nonneg c) (sub_nonneg.2 (neg_abs_le c)))]

/-- One step of Case 3: the bounds for `I` in degree `D - M` and for `I + (G)` in degree `D` give
the bound for `I` in degree `D`, with the same constant. -/
theorem step_of_isPrime (R : H.Repr) (hY : LinearIndependent K Y.col) {ν : Fin r → ℝ}
    (hν : Monotone ν) {I : Ideal (MvPolynomial (Fin r) K)} [I.IsPrime]
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin r) K)) (k : Fin r)
    (hk : ∀ j, k < j → (X j : MvPolynomial (Fin r) K) ∈ I) {M D : ℕ} (hMD : M ≤ D)
    (A : Finset K) (hA : ∃ a ∈ A, a ≠ 0) (Gt : K → MvPolynomial (Fin m) K)
    (hGt : ∀ a ∈ A, (Gt a).IsHomogeneous M)
    {ε : ℝ} (hcert : M * (ν k - ε) + polyCost R (fun a : A => Gt a) <
      H.height (fun a : A => (a : K)))
    {G : MvPolynomial (Fin r) K} (hG : G.IsHomogeneous M) (hGI : G ∉ I)
    (h : ∀ a ∈ A, aeval (linForm Y) (Gt a) - C a * G ∈ I) {C₁ C₂ : ℝ} (hC : C₁ ≤ C₂)
    (h1 : minWeight ν I (D - M) - (ε * (D - M : ℕ) + C₂) * annRank Y I (D - M) ≤
      annHeight H Y I (D - M))
    (h2 : minWeight ν (I ⊔ Ideal.span {G}) D - (ε * D + C₁) * annRank Y (I ⊔ Ideal.span {G}) D ≤
      annHeight H Y (I ⊔ Ideal.span {G}) D) :
    minWeight ν I D - (ε * D + C₂) * annRank Y I D ≤ annHeight H Y I D := by
  have h3 := annHeight_ge R hY hI hMD hG A hA Gt hGt h
  have h6 := annRank_eq_add hY hI hMD hG
  have h5 := minWeight_le_add_of_isPrime hY hν hI hMD hG hGI k hk
  rw [colon_eq_of_isPrime hGI] at h3 h6
  set r₁ : ℝ := (annRank Y I (D - M) : ℝ)
  set r₂ : ℝ := (annRank Y (I ⊔ Ideal.span {G}) D : ℝ)
  have h7 : (annRank Y I D : ℝ) = r₁ + r₂ := by rw [h6]; push_cast; rfl
  have hr₁ : 0 ≤ r₁ := Nat.cast_nonneg _
  have hr₂ : 0 ≤ r₂ := Nat.cast_nonneg _
  have h8 : ((D - M : ℕ) : ℝ) = D - M := Nat.cast_sub hMD
  rw [h8] at h1
  rw [h7]
  nlinarith [mul_nonneg (sub_nonneg.2 hC) hr₂, mul_nonneg hr₁ (sub_nonneg.2 hcert.le)]

/-- **Proposition 8.** Let `ν` be nondecreasing and `≥ 0`, and let every vector `Y c` over an
extension, with last nonzero coefficient `c k`, have height at least `ν k`. Then for every
homogeneous ideal `I` and every `ε > 0` there is `C` with `w_I(D) - (ε D + C) rk_I(D) ≤ a_I(D)` for
all `D`. -/
theorem annHeight_ge_minWeight [Countable K] (H : GVFHeight e K) {m r : ℕ}
    {Y : Matrix (Fin m) (Fin r) K} (hY : LinearIndependent K Y.col) {ν : Fin r → ℝ}
    (hν : Monotone ν) (h0 : ∀ k, 0 ≤ ν k) (hmin : MinHyp H Y ν)
    (I : Ideal (MvPolynomial (Fin r) K)) (hI : I.IsHomogeneous (homogeneousSubmodule (Fin r) K))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ D : ℕ, minWeight ν I D - (ε * D + C) * annRank Y I D ≤ annHeight H Y I D := by
  classical
  obtain ⟨R⟩ := H.nonempty_repr
  revert hI ε
  refine IsNoetherian.induction (P := fun I : Ideal (MvPolynomial (Fin r) K) =>
    I.IsHomogeneous (homogeneousSubmodule (Fin r) K) → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, ∀ D : ℕ, minWeight ν I D - (ε * D + C) * annRank Y I D ≤ annHeight H Y I D) ?_ I
  intro (I : Ideal (MvPolynomial (Fin r) K)) ih hI ε hε
  -- Case 1: all variables lie in `I`
  by_cases hall : ∀ j, (X j : MvPolynomial (Fin r) K) ∈ I
  · refine ⟨0, fun D => ?_⟩
    rcases Nat.eq_zero_or_pos D with rfl | hD
    · rw [minWeight_zero, annHeight_zero]; simp
    · rw [minWeight_eq_zero hY ν (annRank_eq_zero Y hall hD), annRank_eq_zero Y hall hD]
      simpa [annHeight] using H.subHeight_nonneg (annSpace Y I D)
  by_cases hprime : Ideal.IsPrime I
  · -- Case 3: `I` is prime
    push Not at hall
    have hne : (Finset.univ.filter fun j => (X j : MvPolynomial (Fin r) K) ∉ I).Nonempty :=
      hall.imp fun j hj => by simpa using hj
    set k := (Finset.univ.filter fun j => (X j : MvPolynomial (Fin r) K) ∉ I).max' hne with hk
    have hkI : (X k : MvPolynomial (Fin r) K) ∉ I :=
      (Finset.mem_filter.1 (Finset.max'_mem _ hne)).2
    have hkj : ∀ j, k < j → (X j : MvPolynomial (Fin r) K) ∈ I := fun j hj => by
      by_contra hjI
      exact absurd (Finset.le_max' _ j (by simpa using hjI)) (not_le.2 hj)
    obtain ⟨M, A, Gt, G, hM, hA, hGt, hG, hGI, hGtG, hcert⟩ :=
      exists_certificate R hY hmin I k hkI hkj hε
    obtain ⟨C₁, hC₁⟩ := ih (I ⊔ Ideal.span {G})
      (lt_iff_le_and_exists_mem_notMem.2 ⟨le_sup_left, G,
        Ideal.mem_sup_right (Ideal.subset_span rfl), hGI⟩) (sup_span_isHomogeneous hI hG) ε hε
    obtain ⟨C, hC, hsmall⟩ := exists_const_lt H hY ν I hε.le C₁ M
    refine ⟨C, fun D => ?_⟩
    induction D using Nat.strong_induction_on with
    | _ D ihD =>
      rcases lt_or_ge D M with hD | hD
      · exact hsmall C le_rfl D hD
      · exact step_of_isPrime R hY hν hI k hkj hD A hA Gt hGt hcert hG hGI hGtG hC
          (ihD (D - M) (by omega)) (hC₁ D)
  · -- Case 2: `I` is not prime
    have hne : I ≠ ⊤ := fun h => hall fun j => h ▸ Submodule.mem_top
    obtain ⟨G, G', ⟨s, hG⟩, -, hGG', hGI, hG'I⟩ : ∃ x y : MvPolynomial (Fin r) K,
        SetLike.IsHomogeneousElem (homogeneousSubmodule (Fin r) K) x ∧
        SetLike.IsHomogeneousElem (homogeneousSubmodule (Fin r) K) y ∧ x * y ∈ I ∧ x ∉ I ∧
          y ∉ I := by
      by_contra hcon
      refine hprime (hI.isPrime_of_homogeneous_mem_or_mem hne fun {x y} hx hy hxy => ?_)
      by_contra h
      exact hcon ⟨x, y, hx, hy, hxy, (not_or.1 h).1, (not_or.1 h).2⟩
    have hG : G.IsHomogeneous s := (mem_homogeneousSubmodule s G).1 hG
    obtain ⟨Gt, hGt, hGt'⟩ := exists_aeval_linForm_eq hY hG
    obtain ⟨C₁, hC₁⟩ := ih (colon I G)
      (lt_iff_le_and_exists_mem_notMem.2 ⟨le_colon I G, G', mem_colon.2 hGG', hG'I⟩)
      (colon_isHomogeneous hI hG) ε hε
    obtain ⟨C₂, hC₂⟩ := ih (I ⊔ Ideal.span {G})
      (lt_iff_le_and_exists_mem_notMem.2 ⟨le_sup_left, G,
        Ideal.mem_sup_right (Ideal.subset_span rfl), hGI⟩) (sup_span_isHomogeneous hI hG) ε hε
    obtain ⟨C, hC, hsmall⟩ := exists_const_lt H hY ν I hε.le (max C₁ C₂ + s * (⨆ k, ν k) +
        |polyCost R (fun _ : ({1} : Finset K) => Gt)|) s
    refine ⟨C, fun D => ?_⟩
    rcases lt_or_ge D s with hD | hD
    · exact hsmall C le_rfl D hD
    · have h1 := step_of_not_isPrime R hY h0 hI hD hG hGt hGt' hε.le (hC₁ (D - s)) (hC₂ D)
      have h2 : (0 : ℝ) ≤ annRank Y I D := Nat.cast_nonneg _
      nlinarith [mul_nonneg (sub_nonneg.2 hC) h2]

end induction

/-- **Theorem 9.** Let `ν` be nondecreasing, and let every vector `Y c` over a countable extension,
with last nonzero coefficient `c k`, have height at least `ν k`. Then the sum of the `ν k` is at
most the Plücker height of `Y` plus `ρ r log r`. -/
theorem sum_minima_le [Countable K] (H : GVFHeight e K) {m r : ℕ}
    (Y : Matrix (Fin m) (Fin r) K) (hY : LinearIndependent K Y.col) (ν : Fin r → ℝ)
    (hν : Monotone ν) (h0 : ∀ k, 0 ≤ ν k) (hmin : MinHyp H Y ν) :
    ∑ k, ν k ≤ H.plucker Y + H.rho * r * Real.log r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have h := H.height_nonneg (GVFHeight.minors_ne_zero hY)
    simpa [GVFHeight.plucker] using h
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨C, hC⟩ := annHeight_ge_minWeight H hY hν h0 hmin ⊥ (Ideal.IsHomogeneous.bot _)
    (δ / (2 * r)) (by positivity)
  obtain ⟨D, hD⟩ := exists_nat_gt (2 * |C| * r / δ)
  have hD0 : (0 : ℝ) < D := lt_of_le_of_lt (by positivity) hD
  have : Nonempty (Mon r D) := ⟨⟨Pi.single ⟨0, hr⟩ D, by simp⟩⟩
  have hN : (0 : ℝ) < Nat.card (Mon r D) := Nat.cast_pos.2 Nat.card_pos
  have h1 := (hC D).trans (annHeight_bot_le H hY D)
  rw [minWeight_bot ν D hr, annRank_bot hY] at h1
  set N : ℝ := (Nat.card (Mon r D) : ℝ)
  set S : ℝ := ∑ k, ν k
  set B : ℝ := H.plucker Y + H.rho * r * Real.log r
  have h2 : (S - B) * (D * N / r) ≤ (δ / (2 * r) * D + C) * N := by linarith
  have h3 : S - B ≤ (δ / (2 * r) * D + C) * N / (D * N / r) :=
    (le_div_iff₀ (by positivity)).2 h2
  have h4 : (δ / (2 * r) * D + C) * N / (D * N / r) = δ / 2 + C * r / D := by
    field_simp
  have h5 : C * r / D ≤ δ / 2 := by
    rw [div_le_iff₀ hD0]
    have h6 : 2 * |C| * r < D * δ := (div_lt_iff₀ hδ).1 hD
    nlinarith [le_abs_self C, hr'.le]
  linarith

end P0102.BigLift
