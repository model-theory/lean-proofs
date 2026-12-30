module

public import Formalized.P0102.PropertyU.Subspace
public import Mathlib.RingTheory.GradedAlgebra.Radical
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.RingTheory.Ideal.Colon

/-!
# Forms in the coordinates of a subspace: the definitions

This file has the notation for Steps 3 and 4 of the proof that is described in
`Formalized.P0102.BigLift.Main`. Let `Y` be an `m × r` matrix over `K` and `S = K[z_1, …, z_r]`. The
linear forms `ℓ_i = ∑ j, Y i j * z_j` are the coordinates of the column space of `Y`. For an ideal
`I` of `S` and a degree `D`:

* `P0102.BigLift.Mon n D` is the type of the monomials of degree `D` in `n` variables, as tuples of
  exponents, and `monExp α` is such a tuple as a function with finite support;
* `P0102.BigLift.annSpace Y I D` is the space `N_D(I)` of the tuples `(n (ℓ ^ α))`, indexed by the
  monomials `α` of degree `D` in `m` variables, for the linear forms `n` on `S` that vanish on the
  forms of degree `D` in `I`;
* `P0102.BigLift.annRank Y I D` is its dimension `rk_I(D)` (the Hilbert function of `S / I`, if `Y`
  has rank `r`: `annRank_eq_finrank` in `Formalized.P0102.BigLift.Hilbert`), and
  `P0102.BigLift.annHeight H Y I D` is its Plücker height `a_I(D)`;
* `P0102.BigLift.colon I G` is the ideal `I : G`.

The file has only the definitions and their first properties: a form is the sum of its terms
(`eq_sum_monomial`), the sum of the exponents of one variable over all monomials of degree `D`
(`card_mul_sum_mon`; the other files call this number `κ_D`), the monomials in the `ℓ_i` are forms
(`monForm_isHomogeneous`), and `I : G` and `I + (G)` are homogeneous for a homogeneous ideal `I` and
a form `G`. The statements on `rk_I(D)` and `a_I(D)` are in `Formalized.P0102.BigLift.Hilbert`
(Proposition 3) and `Formalized.P0102.BigLift.Symmetric` (Proposition 4).
-/

@[expose] public section

universe w

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

namespace P0102.BigLift

variable {e : ℝ} {K : Type w} [Field K]

/-- The monomials of degree `D` in `n` variables, as tuples of exponents. -/
abbrev Mon (n D : ℕ) : Type := {α : Fin n → ℕ // ∑ i, α i = D}

/-- There are finitely many monomials of a degree. -/
instance (n D : ℕ) : Finite (Mon n D) :=
  Finite.of_injective (fun (α : Mon n D) (i : Fin n) =>
      (⟨α.1 i, Nat.lt_succ_of_le ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)).trans_eq α.2)⟩ : Fin (D + 1)))
    fun _ _ h => Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i))

variable {m r : ℕ}

/-- The exponents of a monomial of degree `D`, as a function with finite support. -/
noncomputable def monExp {n D : ℕ} (α : Mon n D) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm α.1

/-- Different monomials have different exponents. -/
theorem monExp_injective {n D : ℕ} : Function.Injective (monExp : Mon n D → Fin n →₀ ℕ) :=
  fun _ _ h => Subtype.ext (Finsupp.equivFunOnFinite.symm.injective h)

/-- A monomial of degree `D` has degree `D`. -/
theorem degree_monExp {n D : ℕ} (α : Mon n D) : (monExp α).degree = D := by
  rw [Finsupp.degree_eq_sum]
  exact α.2

/-- Every tuple of exponents of degree `D` is a monomial of degree `D`. -/
theorem exists_monExp_eq {n D : ℕ} {d : Fin n →₀ ℕ} (hd : d.degree = D) :
    ∃ α : Mon n D, monExp α = d :=
  ⟨⟨d, by rw [← hd, Finsupp.degree_eq_sum]⟩, Finsupp.ext fun _ => rfl⟩

/-- A form of degree `D` is the sum of its terms, indexed by the monomials of degree `D`. -/
theorem eq_sum_monomial {n D : ℕ} [Fintype (Mon n D)] {P : MvPolynomial (Fin n) K}
    (hP : P.IsHomogeneous D) :
    P = ∑ α : Mon n D, P.coeff (monExp α) • monomial (monExp α) (1 : K) := by
  classical
  have h1 : ∑ α : Mon n D, P.coeff (monExp α) • monomial (monExp α) (1 : K) =
      ∑ d ∈ Finset.univ.map ⟨monExp (n := n) (D := D), monExp_injective⟩,
        monomial d (P.coeff d) := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp [smul_monomial]
  rw [h1]
  conv_lhs => rw [← support_sum_monomial_coeff P]
  refine Finset.sum_subset (fun d hd => ?_) fun d _ hd => ?_
  · obtain ⟨α, rfl⟩ := exists_monExp_eq
      ((DFunLike.congr_fun Finsupp.degree_eq_weight_one d).trans (hP (mem_support_iff.1 hd)))
    exact Finset.mem_map_of_mem _ (Finset.mem_univ α)
  · rw [notMem_support_iff.1 hd, monomial_zero]

/-- The monomials of degree `D` are linearly independent. -/
theorem linearIndependent_monomial_monExp (n D : ℕ) :
    LinearIndependent K fun α : Mon n D => monomial (monExp α) (1 : K) := by
  have h := (basisMonomials (Fin n) K).linearIndependent.comp _ (monExp_injective (D := D))
  simpa [Function.comp_def] using h

/-- The monomials of degree `D` span the forms of degree `D`. -/
theorem span_monomial_monExp (n D : ℕ) :
    Submodule.span K (Set.range fun α : Mon n D => monomial (monExp α) (1 : K)) =
      homogeneousSubmodule (Fin n) K D := by
  have := Fintype.ofFinite (Mon n D)
  refine le_antisymm (Submodule.span_le.2 ?_) fun P hP => ?_
  · rintro _ ⟨α, rfl⟩
    exact isHomogeneous_monomial 1 (degree_monExp α)
  · rw [eq_sum_monomial ((mem_homogeneousSubmodule D P).1 hP)]
    exact Submodule.sum_mem _ fun α _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩)

/-- The sum of the exponents of one variable over all monomials does not depend on the variable. -/
theorem sum_mon_apply (D : ℕ) [Fintype (Mon r D)] (i j : Fin r) :
    ∑ β : Mon r D, β.1 i = ∑ β : Mon r D, β.1 j := by
  let σ : Mon r D ≃ Mon r D :=
    { toFun := fun β =>
        ⟨β.1 ∘ Equiv.swap i j, (Equiv.sum_comp (Equiv.swap i j) β.1).trans β.2⟩
      invFun := fun β =>
        ⟨β.1 ∘ Equiv.swap i j, (Equiv.sum_comp (Equiv.swap i j) β.1).trans β.2⟩
      left_inv := fun β => Subtype.ext (funext fun k => by simp)
      right_inv := fun β => Subtype.ext (funext fun k => by simp) }
  rw [← Equiv.sum_comp σ]
  exact Finset.sum_congr rfl fun β _ => by simp [σ]

/-- The sum over all monomials of the exponent of one variable, times the number of the variables,
is the degree times the number of the monomials. -/
theorem card_mul_sum_mon (D : ℕ) [Fintype (Mon r D)] (j : Fin r) :
    r * ∑ β : Mon r D, β.1 j = D * Fintype.card (Mon r D) := by
  have h : ∑ i : Fin r, ∑ β : Mon r D, β.1 i = ∑ β : Mon r D, D := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun β _ => β.2
  rw [Finset.sum_congr rfl fun i _ => sum_mon_apply D i j] at h
  simpa [mul_comm] using h

/-- The linear form `ℓ_i = ∑ j, Y i j * z_j`. -/
noncomputable def linForm (Y : Matrix (Fin m) (Fin r) K) (i : Fin m) : MvPolynomial (Fin r) K :=
  ∑ j, C (Y i j) * X j

/-- The monomial `ℓ ^ α` in the linear forms. -/
noncomputable def monForm (Y : Matrix (Fin m) (Fin r) K) {D : ℕ} (α : Mon m D) :
    MvPolynomial (Fin r) K :=
  ∏ i, linForm Y i ^ α.1 i

/-- The linear forms are forms of degree `1`. -/
theorem linForm_isHomogeneous (Y : Matrix (Fin m) (Fin r) K) (i : Fin m) :
    (linForm Y i).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X (Y i j) j

/-- The value of the monomial `x ^ α` at the linear forms is `ℓ ^ α`. -/
theorem aeval_linForm_monomial (Y : Matrix (Fin m) (Fin r) K) {D : ℕ} (α : Mon m D) :
    aeval (linForm Y) (monomial (monExp α) (1 : K)) = monForm Y α := by
  rw [aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ fun i => pow_zero _]
  rfl

/-- The monomial `ℓ ^ α` is a form of degree `D`. -/
theorem monForm_isHomogeneous (Y : Matrix (Fin m) (Fin r) K) {D : ℕ} (α : Mon m D) :
    (monForm Y α).IsHomogeneous D := by
  rw [← aeval_linForm_monomial]
  simpa using (isHomogeneous_monomial (1 : K) (degree_monExp α)).aeval (linForm Y)
    (linForm_isHomogeneous Y)

/-- The values of a linear form on `S` at the monomials of degree `D` in the linear forms. -/
noncomputable def evalMon (Y : Matrix (Fin m) (Fin r) K) (D : ℕ) :
    Module.Dual K (MvPolynomial (Fin r) K) →ₗ[K] (Mon m D → K) :=
  LinearMap.pi fun α => Module.Dual.eval K _ (monForm Y α)

/-- The space `N_D(I)`: the tuples of the values at the monomials of degree `D` in the linear forms
`ℓ_i`, for the linear forms on `S` that vanish on the forms of degree `D` in `I`. -/
noncomputable def annSpace (Y : Matrix (Fin m) (Fin r) K) (I : Ideal (MvPolynomial (Fin r) K))
    (D : ℕ) : Submodule K (Mon m D → K) :=
  ((I.restrictScalars K ⊓ homogeneousSubmodule (Fin r) K D).dualAnnihilator).map (evalMon Y D)

/-- The Hilbert function `rk_I(D)`: the dimension of `N_D(I)`. -/
noncomputable def annRank (Y : Matrix (Fin m) (Fin r) K) (I : Ideal (MvPolynomial (Fin r) K))
    (D : ℕ) : ℕ :=
  Module.finrank K (annSpace Y I D)

/-- The height `a_I(D)`: the Plücker height of `N_D(I)`. -/
noncomputable def annHeight (H : GVFHeight e K) (Y : Matrix (Fin m) (Fin r) K)
    (I : Ideal (MvPolynomial (Fin r) K)) (D : ℕ) : ℝ :=
  H.subHeight (annSpace Y I D)

/-- The ideal `I : G` of the polynomials `f` with `G * f ∈ I`. -/
noncomputable def colon (I : Ideal (MvPolynomial (Fin r) K)) (G : MvPolynomial (Fin r) K) :
    Ideal (MvPolynomial (Fin r) K) :=
  Submodule.colon I {G}

/-- Membership in `I : G`. -/
theorem mem_colon {I : Ideal (MvPolynomial (Fin r) K)} {G f : MvPolynomial (Fin r) K} :
    f ∈ colon I G ↔ G * f ∈ I := by
  rw [colon, Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]

/-- The ideal `I : G` contains `I`. -/
theorem le_colon (I : Ideal (MvPolynomial (Fin r) K)) (G : MvPolynomial (Fin r) K) :
    I ≤ colon I G :=
  fun _ hf => mem_colon.2 (I.mul_mem_left G hf)

/-- For a prime ideal `I` and `G ∉ I`, the ideal `I : G` is `I`. -/
theorem colon_eq_of_isPrime {I : Ideal (MvPolynomial (Fin r) K)} [I.IsPrime]
    {G : MvPolynomial (Fin r) K} (hG : G ∉ I) : colon I G = I :=
  le_antisymm
    (fun _ hf => (Ideal.IsPrime.mem_or_mem inferInstance (mem_colon.1 hf)).resolve_left hG)
    (le_colon I G)

/-- For a homogeneous ideal `I` and a form `G`, the ideal `I : G` is homogeneous. -/
theorem colon_isHomogeneous {I : Ideal (MvPolynomial (Fin r) K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin r) K)) {M : ℕ}
    {G : MvPolynomial (Fin r) K} (hG : G.IsHomogeneous M) :
    (colon I G).IsHomogeneous (homogeneousSubmodule (Fin r) K) := by
  intro i f hf
  have h := hI (M + i) (mem_colon.1 hf)
  rw [DirectSum.coe_decompose_mul_add_of_left_mem (homogeneousSubmodule (Fin r) K)
    ((mem_homogeneousSubmodule M G).2 hG)] at h
  exact mem_colon.2 h

/-- For a homogeneous ideal `I` and a form `G`, the ideal `I + (G)` is homogeneous. -/
theorem sup_span_isHomogeneous {I : Ideal (MvPolynomial (Fin r) K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin r) K)) {M : ℕ}
    {G : MvPolynomial (Fin r) K} (hG : G.IsHomogeneous M) :
    (I ⊔ Ideal.span {G}).IsHomogeneous (homogeneousSubmodule (Fin r) K) :=
  hI.sup (Ideal.homogeneous_span _ _ fun x hx =>
    ⟨M, by rw [Set.mem_singleton_iff.1 hx]; exact (mem_homogeneousSubmodule M G).2 hG⟩)

end P0102.BigLift
