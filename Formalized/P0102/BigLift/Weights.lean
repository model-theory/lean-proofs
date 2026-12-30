module

public import Formalized.P0102.BigLift.Hilbert
public import Mathlib.Algebra.MvPolynomial.Division

/-!
# Monomial bases of least weight

This file is Step 4 of the proof that is described in `Formalized.P0102.BigLift.Main`. It is linear
algebra and commutative algebra, and does not use heights.

For real numbers `ν_1, …, ν_r` the weight of the monomial `z ^ β` is `∑ j, β j * ν j`, and
`P0102.BigLift.minWeight ν I D` is the number `w_I(D)`: the least sum of the weights of a set of
monomials of degree `D` that is a basis of the forms of degree `D` modulo `I`
(`P0102.BigLift.IsMonBasis`). Such a basis has `rk_I(D)` elements (`IsMonBasis.card`).

* `P0102.BigLift.exists_basis_exchange_span` (Lemma 6): in a basis, vectors that are combinations
  of other vectors can be replaced by one of these each.
* `P0102.BigLift.minWeight_le_add` (Lemma 7 (i)) and `P0102.BigLift.minWeight_le_add_of_isPrime`
  (Lemma 7 (ii)): `w_I(D) ≤ w_{I : G}(D - M) + w_{I + (G)}(D) + c rk_{I : G}(D - M)` for a form `G`
  of degree `M`, with `c = M max ν` in general, and with `c = M ν_k` if `I` is prime and contains
  the variables after `z_k`. Both come from `minWeight_le_add_of_span`.
* `P0102.BigLift.minWeight_bot` (Lemma 7 (iii)): `w_0(D) = κ_D ∑ k, ν k`.
-/

@[expose] public section

universe w

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

namespace P0102.BigLift

variable {K : Type w} [Field K] {m r : ℕ}

/-- The monomial `z ^ β`. -/
noncomputable def zMon {D : ℕ} (β : Mon r D) : MvPolynomial (Fin r) K :=
  monomial (monExp β) 1

/-- The monomials of the set `B` are a basis of the forms of degree `D` modulo `I`. -/
def IsMonBasis (I : Ideal (MvPolynomial (Fin r) K)) (D : ℕ) (B : Set (Mon r D)) : Prop :=
  LinearIndependent K (fun β : B => Ideal.Quotient.mk I (zMon (β : Mon r D))) ∧
    ∀ β : Mon r D, Ideal.Quotient.mk I (zMon β) ∈
      Submodule.span K (Set.range fun β : B => Ideal.Quotient.mk I (zMon (β : Mon r D)))

/-- The weight of a monomial. -/
def weight (ν : Fin r → ℝ) {D : ℕ} (β : Mon r D) : ℝ := ∑ j, β.1 j * ν j

/-- The least weight of a monomial basis of the forms of degree `D` modulo `I`. -/
noncomputable def minWeight (ν : Fin r → ℝ) (I : Ideal (MvPolynomial (Fin r) K)) (D : ℕ) : ℝ :=
  sInf {x | ∃ B : Set (Mon r D), IsMonBasis I D B ∧ x = ∑ᶠ β ∈ B, weight ν β}

/-! ### The exchange of basis vectors -/

section exchange

variable {V : Type*} [AddCommGroup V] [Module K V]

/-- A linearly independent family stays linearly independent if one member is replaced by a
vector outside the span of the other members. -/
theorem linearIndependent_update {J : Type*} [DecidableEq J] {f : J → V}
    (hf : LinearIndependent K f) (j : J) {y : V}
    (hy : y ∉ Submodule.span K (f '' {j}ᶜ)) : LinearIndependent K (Function.update f j y) := by
  rw [← linearIndependent_equiv (Equiv.optionSubtypeNe j)]
  have h : Function.update f j y ∘ Equiv.optionSubtypeNe j =
      fun o : Option {b // b ≠ j} => o.casesOn' y (fun b => f b) := by
    funext o
    cases o with
    | none => simp
    | some b => simp [b.2]
  rw [h, linearIndependent_option']
  refine ⟨hf.comp _ Subtype.val_injective, ?_⟩
  have hr : Set.range (fun b : {b // b ≠ j} => f b) = f '' {j}ᶜ := by
    ext z
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨b, b.2, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
  rwa [hr]

/-- The span of a family does not change if one member is replaced by a vector of the span
that lies outside the span of the other members. -/
theorem span_range_update {J : Type*} [DecidableEq J] {f : J → V} (j : J) {y : V}
    (hy : y ∉ Submodule.span K (f '' {j}ᶜ)) (hy' : y ∈ Submodule.span K (Set.range f)) :
    Submodule.span K (Set.range (Function.update f j y)) = Submodule.span K (Set.range f) := by
  have hr : Set.range f = insert (f j) (f '' {j}ᶜ) := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      by_cases h : i = j
      · subst h
        exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ ⟨i, h, rfl⟩
    · rintro (rfl | ⟨i, -, rfl⟩) <;> exact ⟨_, rfl⟩
  have hW : Submodule.span K (f '' {j}ᶜ) ≤
      Submodule.span K (Set.range (Function.update f j y)) := by
    refine Submodule.span_mono ?_
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨i, Function.update_of_ne hi _ _⟩
  have hyU : y ∈ Submodule.span K (Set.range (Function.update f j y)) :=
    Submodule.subset_span ⟨j, Function.update_self ..⟩
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨i, rfl⟩
    by_cases h : i = j
    · subst h
      rw [Function.update_self]
      exact hy'
    · rw [Function.update_of_ne h]
      exact Submodule.subset_span ⟨i, rfl⟩
  · rw [hr] at hy' ⊢
    obtain ⟨c, z, hz, hyz⟩ := Submodule.mem_span_insert.1 hy'
    have hc : c ≠ 0 := by
      rintro rfl
      exact hy (by simpa [hyz] using hz)
    rintro _ (rfl | hi)
    · have h : f j = c⁻¹ • (y - z) := by simp [hyz, smul_smul, hc]
      rw [h]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hyU (hW hz))
    · exact hW (Submodule.subset_span hi)

/-- **Lemma 6**, in the form for a basis of a subspace: if the family of the `v i` and the `w j` is
linearly independent, every `v i` lies in the span of the vectors `x i k`, and these lie in the
span of the family, then one can replace every `v i` by one of the `x i k` without a change of the
span. -/
theorem exists_basis_exchange_span {ι κ : Type*} [Finite ι] {τ : ι → Type*} (v : ι → V)
    (w : κ → V) (x : ∀ i, τ i → V) (hli : LinearIndependent K (Sum.elim v w))
    (hx : ∀ i, v i ∈ Submodule.span K (Set.range (x i)))
    (hP : ∀ i t, x i t ∈ Submodule.span K (Set.range (Sum.elim v w))) :
    ∃ k : ∀ i, τ i, LinearIndependent K (Sum.elim (fun i => x i (k i)) w) ∧
      Submodule.span K (Set.range (Sum.elim (fun i => x i (k i)) w)) =
        Submodule.span K (Set.range (Sum.elim v w)) := by
  classical
  have := Fintype.ofFinite ι
  have hne : ∀ i, Nonempty (τ i) := by
    intro i
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : v i = 0 := by simpa [Set.range_eq_empty] using hx i
    exact hli.ne_zero (Sum.inl i) h0
  have key : ∀ s : Finset ι, ∃ k : ∀ i, τ i,
      LinearIndependent K (Sum.elim (fun i => if i ∈ s then x i (k i) else v i) w) ∧
      Submodule.span K (Set.range (Sum.elim (fun i => if i ∈ s then x i (k i) else v i) w)) =
        Submodule.span K (Set.range (Sum.elim v w)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun i => (hne i).some, by simpa using hli, by simp⟩
    | insert a s ha ih =>
      obtain ⟨k, hk1, hk2⟩ := ih
      set f := Sum.elim (fun i => if i ∈ s then x i (k i) else v i) w with hf
      have hfa : f (Sum.inl a) = v a := by simp [hf, ha]
      have hva : v a ∉ Submodule.span K (f '' {Sum.inl a}ᶜ) := by
        rw [← hfa]
        exact hk1.notMem_span_image (by simp)
      obtain ⟨t, ht⟩ : ∃ t, x a t ∉ Submodule.span K (f '' {Sum.inl a}ᶜ) := by
        by_contra h
        push Not at h
        exact hva (Submodule.span_le.2 (by rintro _ ⟨t, rfl⟩; exact h t) (hx a))
      have hup : Sum.elim (fun i => if i ∈ insert a s then x i (Function.update k a t i)
          else v i) w = Function.update f (Sum.inl a) (x a t) := by
        funext j
        rcases j with i | j
        · by_cases hi : i = a
          · subst hi
            simp
          · simp [hf, hi]
        · simp [hf]
      refine ⟨Function.update k a t, ?_, ?_⟩
      · rw [hup]
        exact linearIndependent_update hk1 _ ht
      · rw [hup, span_range_update _ ht (hk2 ▸ hP a t), hk2]
  obtain ⟨k, h1, h2⟩ := key Finset.univ
  exact ⟨k, by simpa using h1, by simpa using h2⟩

end exchange

/-! ### Monomials and monomial bases -/

/-- The quotient map is compatible with the multiplication by scalars. -/
theorem mk_smul (I : Ideal (MvPolynomial (Fin r) K)) (a : K) (f : MvPolynomial (Fin r) K) :
    Ideal.Quotient.mk I (a • f) = a • Ideal.Quotient.mk I f :=
  map_smul (Ideal.Quotient.mkₐ K I) a f

/-- The monomial that belongs to a tuple of exponents given by a function of finite support. -/
theorem zMon_mk {D : ℕ} (d : Fin r →₀ ℕ) (h : ∑ i, d i = D) :
    zMon (⟨d, h⟩ : Mon r D) = monomial d (1 : K) := by
  simp [zMon, monExp]

/-- The monomial `z ^ β` is a form of degree `D`. -/
theorem zMon_isHomogeneous {D : ℕ} (β : Mon r D) :
    (zMon β : MvPolynomial (Fin r) K).IsHomogeneous D :=
  isHomogeneous_monomial _ (degree_monExp β)

/-- The image of the forms of degree `D` in the quotient by `I` is the span of the monomials. -/
theorem map_homogeneousSubmodule (I : Ideal (MvPolynomial (Fin r) K)) (D : ℕ) :
    (homogeneousSubmodule (Fin r) K D).map (Ideal.Quotient.mkₐ K I).toLinearMap =
      Submodule.span K (Set.range fun β : Mon r D => Ideal.Quotient.mk I (zMon β)) := by
  rw [← span_monomial_monExp, Submodule.map_span, ← Set.range_comp]
  rfl

/-- The span of a monomial basis is the span of all monomials. -/
theorem IsMonBasis.span_eq {I : Ideal (MvPolynomial (Fin r) K)} {D : ℕ} {B : Set (Mon r D)}
    (hB : IsMonBasis I D B) :
    Submodule.span K (Set.range fun β : B => Ideal.Quotient.mk I (zMon (β : Mon r D))) =
      Submodule.span K (Set.range fun β : Mon r D => Ideal.Quotient.mk I (zMon β)) := by
  refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨β, rfl⟩
    exact ⟨β, rfl⟩
  · rintro _ ⟨β, rfl⟩
    exact hB.2 β

/-- The number of the elements of a monomial basis is the Hilbert function. -/
theorem IsMonBasis.card {Y : Matrix (Fin m) (Fin r) K} (hY : LinearIndependent K Y.col)
    {I : Ideal (MvPolynomial (Fin r) K)} {D : ℕ} {B : Set (Mon r D)} (hB : IsMonBasis I D B) :
    Nat.card B = annRank Y I D := by
  have := Fintype.ofFinite B
  rw [annRank_eq_finrank hY, map_homogeneousSubmodule, ← hB.span_eq, Nat.card_eq_fintype_card,
    finrank_span_eq_card hB.1]

/-- There is a monomial basis. -/
theorem exists_isMonBasis (I : Ideal (MvPolynomial (Fin r) K)) (D : ℕ) :
    ∃ B : Set (Mon r D), IsMonBasis I D B := by
  obtain ⟨κ, a, ha, hsp, hli⟩ :=
    exists_linearIndependent' K (fun β : Mon r D => Ideal.Quotient.mk I (zMon β))
  have hr : (Set.range fun β : Set.range a => Ideal.Quotient.mk I (zMon (β : Mon r D))) =
      Set.range ((fun β : Mon r D => Ideal.Quotient.mk I (zMon β)) ∘ a) := by
    ext z
    constructor
    · rintro ⟨⟨_, s, rfl⟩, rfl⟩
      exact ⟨s, rfl⟩
    · rintro ⟨s, rfl⟩
      exact ⟨⟨_, s, rfl⟩, rfl⟩
  refine ⟨Set.range a, ?_, fun β => ?_⟩
  · exact (linearIndependent_equiv (Equiv.ofInjective a ha)
      (f := fun β : Set.range a => Ideal.Quotient.mk I (zMon (β : Mon r D)))).1 hli
  · rw [hr, hsp]
    exact Submodule.subset_span ⟨β, rfl⟩

/-- The least weight is at most the weight of every monomial basis. -/
theorem minWeight_le (ν : Fin r → ℝ) {I : Ideal (MvPolynomial (Fin r) K)} {D : ℕ}
    {B : Set (Mon r D)} (hB : IsMonBasis I D B) : minWeight ν I D ≤ ∑ᶠ β ∈ B, weight ν β :=
  csInf_le (((Set.finite_range fun B : Set (Mon r D) => ∑ᶠ β ∈ B, weight ν β).subset
    (by rintro _ ⟨B, -, rfl⟩; exact ⟨B, rfl⟩)).bddBelow) ⟨B, hB, rfl⟩

/-- There is a monomial basis of least weight. -/
theorem exists_minWeight_eq (ν : Fin r → ℝ) (I : Ideal (MvPolynomial (Fin r) K)) (D : ℕ) :
    ∃ B : Set (Mon r D), IsMonBasis I D B ∧ minWeight ν I D = ∑ᶠ β ∈ B, weight ν β := by
  obtain ⟨B, hB⟩ := exists_isMonBasis I D
  have hfin : {x | ∃ B : Set (Mon r D), IsMonBasis I D B ∧ x = ∑ᶠ β ∈ B, weight ν β}.Finite :=
    (Set.finite_range fun B : Set (Mon r D) => ∑ᶠ β ∈ B, weight ν β).subset
      (by rintro _ ⟨B, -, rfl⟩; exact ⟨B, rfl⟩)
  have hne : {x | ∃ B : Set (Mon r D), IsMonBasis I D B ∧ x = ∑ᶠ β ∈ B, weight ν β}.Nonempty :=
    ⟨∑ᶠ β ∈ B, weight ν β, B, hB, rfl⟩
  obtain ⟨B', hB', h⟩ := hne.csInf_mem hfin
  exact ⟨B', hB', h⟩

/-- If every monomial basis has the weight `0`, then the least weight is `0`. -/
theorem minWeight_eq_zero_of (ν : Fin r → ℝ) {I : Ideal (MvPolynomial (Fin r) K)} {D : ℕ}
    (h : ∀ B : Set (Mon r D), IsMonBasis I D B → ∑ᶠ β ∈ B, weight ν β = 0) :
    minWeight ν I D = 0 := by
  obtain ⟨B, hB, hw⟩ := exists_minWeight_eq ν I D
  rw [hw, h B hB]

/-- In degree `0` the least weight is `0`. -/
theorem minWeight_zero (ν : Fin r → ℝ) (I : Ideal (MvPolynomial (Fin r) K)) :
    minWeight ν I 0 = 0 := by
  refine minWeight_eq_zero_of ν fun B _ => finsum_mem_eq_zero_of_forall_eq_zero fun β _ => ?_
  have h : ∀ j, β.1 j = 0 := fun j => Finset.sum_eq_zero_iff.1 β.2 j (Finset.mem_univ j)
  simp [weight, h]

/-- If `rk_I(D) = 0`, then the least weight in degree `D` is `0`. -/
theorem minWeight_eq_zero {Y : Matrix (Fin m) (Fin r) K} (hY : LinearIndependent K Y.col)
    (ν : Fin r → ℝ) {I : Ideal (MvPolynomial (Fin r) K)} {D : ℕ} (h : annRank Y I D = 0) :
    minWeight ν I D = 0 := by
  refine minWeight_eq_zero_of ν fun B hB => ?_
  have hc := hB.card hY
  rw [h, Nat.card_eq_zero] at hc
  rcases hc with hc | hc
  · rw [Set.isEmpty_coe_sort.1 hc, finsum_mem_empty]
  · exact absurd (inferInstance : Finite B) (not_finite_iff_infinite.2 hc)

/-! ### Lemma 7 -/

/-- The product of a monomial of degree `M` and a monomial of degree `D - M`, as exponents. -/
def monAdd {M D : ℕ} (hMD : M ≤ D) (μ : Mon r M) (b : Mon r (D - M)) : Mon r D :=
  ⟨μ.1 + b.1, by
    simp only [Pi.add_apply, Finset.sum_add_distrib, μ.2, b.2]
    omega⟩

/-- The monomial of `monAdd` is the product of the monomials. -/
theorem zMon_monAdd {M D : ℕ} (hMD : M ≤ D) (μ : Mon r M) (b : Mon r (D - M)) :
    (zMon (monAdd hMD μ b) : MvPolynomial (Fin r) K) = zMon μ * zMon b := by
  have h : monExp (monAdd hMD μ b) = monExp μ + monExp b := Finsupp.ext fun _ => rfl
  rw [zMon, zMon, zMon, monomial_mul_monomial, mul_one, h]

/-- The weight of a product of monomials is the sum of the weights. -/
theorem weight_monAdd (ν : Fin r → ℝ) {M D : ℕ} (hMD : M ≤ D) (μ : Mon r M)
    (b : Mon r (D - M)) : weight ν (monAdd hMD μ b) = weight ν μ + weight ν b := by
  simp [weight, monAdd, add_mul, Finset.sum_add_distrib]

/-- The common part of Lemma 7 (i) and (ii): if `G` is modulo `I` a combination of monomials of
weight at most `c`, then `w_I(D) ≤ w_{I : G}(D - M) + w_{I + (G)}(D) + c rk_{I : G}(D - M)`. -/
theorem minWeight_le_add_of_span {Y : Matrix (Fin m) (Fin r) K} (hY : LinearIndependent K Y.col)
    {ν : Fin r → ℝ} {I : Ideal (MvPolynomial (Fin r) K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin r) K)) {M D : ℕ} (hMD : M ≤ D)
    {G : MvPolynomial (Fin r) K} (hG : G.IsHomogeneous M) (T : Set (Mon r M))
    (hT : Ideal.Quotient.mk I G ∈
      Submodule.span K (Set.range fun μ : T => Ideal.Quotient.mk I (zMon (μ : Mon r M))))
    {c : ℝ} (hc : ∀ μ ∈ T, weight ν μ ≤ c) :
    minWeight ν I D ≤ minWeight ν (colon I G) (D - M) + minWeight ν (I ⊔ Ideal.span {G}) D +
      c * annRank Y (colon I G) (D - M) := by
  classical
  obtain ⟨B', hB', hw'⟩ := exists_minWeight_eq ν (colon I G) (D - M)
  obtain ⟨B'', hB'', hw''⟩ := exists_minWeight_eq ν (I ⊔ Ideal.span {G}) D
  have := Fintype.ofFinite B'
  have := Fintype.ofFinite B''
  let v : B' → MvPolynomial (Fin r) K ⧸ I := fun b => Ideal.Quotient.mk I (G * zMon b.1)
  let w : B'' → MvPolynomial (Fin r) K ⧸ I := fun c => Ideal.Quotient.mk I (zMon c.1)
  -- the products `G b` and the second basis are linearly independent modulo `I`
  have hli : LinearIndependent K (Sum.elim v w) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fintype.sum_sum_type] at hg
    simp only [Sum.elim_inl, Sum.elim_inr, v, w] at hg
    set P : MvPolynomial (Fin r) K := ∑ b : B', g (Sum.inl b) • zMon b.1 with hP
    set Q : MvPolynomial (Fin r) K := ∑ c : B'', g (Sum.inr c) • zMon c.1 with hQ
    have h1 : G * P + Q ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← hg]
      simp only [hP, hQ, map_add, map_mul, map_sum, mk_smul, Finset.mul_sum, mul_smul_comm]
    have h2 : Q ∈ I ⊔ Ideal.span {G} := by
      have h : Q = G * P + Q - G * P := by ring
      rw [h]
      exact sub_mem (Ideal.mem_sup_left h1)
        (Ideal.mul_mem_right _ _ (Ideal.mem_sup_right (Ideal.subset_span rfl)))
    have h3 : ∀ c, g (Sum.inr c) = 0 :=
      Fintype.linearIndependent_iff.1 hB''.1 (fun c => g (Sum.inr c)) (by
        have h := Ideal.Quotient.eq_zero_iff_mem.2 h2
        simpa only [hQ, map_sum, mk_smul] using h)
    have hQ0 : Q = 0 := by simp [hQ, h3]
    have h4 : P ∈ colon I G := mem_colon.2 (by simpa [hQ0] using h1)
    have h5 : ∀ b, g (Sum.inl b) = 0 :=
      Fintype.linearIndependent_iff.1 hB'.1 (fun b => g (Sum.inl b)) (by
        have h := Ideal.Quotient.eq_zero_iff_mem.2 h4
        simpa only [hP, map_sum, mk_smul] using h)
    rintro (b | c)
    · exact h5 b
    · exact h3 c
  -- they span the forms of degree `D` modulo `I`, by the count of the dimensions
  have hsp : Submodule.span K (Set.range (Sum.elim v w)) =
      Submodule.span K (Set.range fun β : Mon r D => Ideal.Quotient.mk I (zMon β)) := by
    have : FiniteDimensional K (Submodule.span K
        (Set.range fun β : Mon r D => Ideal.Quotient.mk I (zMon β))) :=
      FiniteDimensional.span_of_finite K (Set.finite_range _)
    apply Submodule.eq_of_le_of_finrank_eq
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨b | c, rfl⟩
      · rw [← map_homogeneousSubmodule]
        refine ⟨G * zMon b.1, ?_, rfl⟩
        have h := hG.mul (zMon_isHomogeneous (K := K) b.1)
        rwa [Nat.add_sub_cancel' hMD] at h
      · exact Submodule.subset_span ⟨c.1, rfl⟩
    · rw [finrank_span_eq_card hli, Fintype.card_sum, ← map_homogeneousSubmodule,
        ← annRank_eq_finrank hY, annRank_eq_add hY hI hMD hG, ← hB'.card hY, ← hB''.card hY,
        Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  -- every product `G b` is a combination of the monomials `μ b`
  let x : B' → T → MvPolynomial (Fin r) K ⧸ I :=
    fun b μ => Ideal.Quotient.mk I (zMon (monAdd hMD μ.1 b.1))
  have hx : ∀ b, v b ∈ Submodule.span K (Set.range (x b)) := by
    intro b
    have h := Submodule.mem_map_of_mem
      (f := LinearMap.mulRight K (Ideal.Quotient.mk I (zMon b.1))) hT
    rw [Submodule.map_span, ← Set.range_comp] at h
    have e : x b = LinearMap.mulRight K (Ideal.Quotient.mk I (zMon b.1)) ∘
        fun μ : T => Ideal.Quotient.mk I (zMon (μ : Mon r M)) := by
      funext μ
      simp [x, zMon_monAdd, map_mul]
    rw [e]
    simpa [v, map_mul] using h
  have hP : ∀ b μ, x b μ ∈ Submodule.span K (Set.range (Sum.elim v w)) := by
    rw [hsp]
    intro b μ
    exact Submodule.subset_span ⟨_, rfl⟩
  obtain ⟨k, hk1, hk2⟩ := exists_basis_exchange_span v w x hli hx hP
  -- the new monomial basis
  let φ : B' ⊕ B'' → Mon r D := Sum.elim (fun b => monAdd hMD (k b).1 b.1) (fun c => c.1)
  have hφ : (fun s => Ideal.Quotient.mk I (zMon (φ s))) = Sum.elim (fun b => x b (k b)) w := by
    funext s
    cases s <;> rfl
  rw [← hφ] at hk1 hk2
  have hinj : Function.Injective φ := fun s t hst => hk1.injective (by simp only [hst])
  have hr : (Set.range fun β : Set.range φ => Ideal.Quotient.mk I (zMon (β : Mon r D))) =
      Set.range fun s => Ideal.Quotient.mk I (zMon (φ s)) := by
    ext z
    constructor
    · rintro ⟨⟨_, s, rfl⟩, rfl⟩
      exact ⟨s, rfl⟩
    · rintro ⟨s, rfl⟩
      exact ⟨⟨_, s, rfl⟩, rfl⟩
  have hB : IsMonBasis I D (Set.range φ) := by
    refine ⟨?_, fun β => ?_⟩
    · exact (linearIndependent_equiv (Equiv.ofInjective φ hinj)
        (f := fun β : Set.range φ => Ideal.Quotient.mk I (zMon (β : Mon r D)))).1 hk1
    · rw [hr, hk2, hsp]
      exact Submodule.subset_span ⟨β, rfl⟩
  refine (minWeight_le ν hB).trans ?_
  have e1 : ∑ᶠ β ∈ B', weight ν β = ∑ b : B', weight ν b.1 := by
    rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype]
  have e2 : ∑ᶠ β ∈ B'', weight ν β = ∑ c : B'', weight ν c.1 := by
    rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype]
  have e3 : ∑ b : B', weight ν (φ (Sum.inl b)) ≤ ∑ b : B', (c + weight ν b.1) :=
    Finset.sum_le_sum fun b _ => by
      change weight ν (monAdd hMD (k b).1 b.1) ≤ _
      rw [weight_monAdd]
      linarith [hc _ (k b).2]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at e3
  rw [finsum_mem_range hinj, finsum_eq_sum_of_fintype, Fintype.sum_sum_type, hw', hw'', e1, e2,
    ← hB'.card hY, Nat.card_eq_fintype_card]
  have e4 : ∑ c : B'', weight ν (φ (Sum.inr c)) = ∑ c : B'', weight ν c.1 := rfl
  rw [e4]
  linarith

/-- **Lemma 7 (i).** For a homogeneous ideal `I` and a form `G` of degree `M`:
`w_I(D) ≤ w_{I : G}(D - M) + w_{I + (G)}(D) + M (max ν) rk_{I : G}(D - M)`. The numbers
`ν k` need not be nondecreasing here, and `G` may lie in `I`. -/
theorem minWeight_le_add {Y : Matrix (Fin m) (Fin r) K} (hY : LinearIndependent K Y.col)
    (ν : Fin r → ℝ) {I : Ideal (MvPolynomial (Fin r) K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin r) K)) {M D : ℕ} (hMD : M ≤ D)
    {G : MvPolynomial (Fin r) K} (hG : G.IsHomogeneous M) :
    minWeight ν I D ≤ minWeight ν (colon I G) (D - M) + minWeight ν (I ⊔ Ideal.span {G}) D +
      M * (⨆ k, ν k) * annRank Y (colon I G) (D - M) := by
  refine minWeight_le_add_of_span hY hI hMD hG Set.univ ?_ fun μ _ => ?_
  · have h : Ideal.Quotient.mk I G ∈ (homogeneousSubmodule (Fin r) K M).map
        (Ideal.Quotient.mkₐ K I).toLinearMap := ⟨G, hG, rfl⟩
    rw [map_homogeneousSubmodule] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨μ, rfl⟩
    exact ⟨⟨μ, Set.mem_univ μ⟩, rfl⟩
  · calc weight ν μ ≤ ∑ j, (μ.1 j : ℝ) * ⨆ k, ν k :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
          (le_ciSup (Set.finite_range ν).bddAbove j) (Nat.cast_nonneg _)
      _ = M * ⨆ k, ν k := by rw [← Finset.sum_mul, ← Nat.cast_sum, μ.2]

/-- **Lemma 7 (ii).** For a homogeneous prime ideal `I` that contains the variables after `z_k`,
and a form `G ∉ I` of degree `M`: `w_I(D) ≤ w_I(D - M) + w_{I + (G)}(D) + M ν_k rk_I(D - M)`. -/
theorem minWeight_le_add_of_isPrime {Y : Matrix (Fin m) (Fin r) K}
    (hY : LinearIndependent K Y.col) {ν : Fin r → ℝ} (hν : Monotone ν)
    {I : Ideal (MvPolynomial (Fin r) K)} [I.IsPrime]
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin r) K)) {M D : ℕ} (hMD : M ≤ D)
    {G : MvPolynomial (Fin r) K} (hG : G.IsHomogeneous M) (hGI : G ∉ I) (k : Fin r)
    (hk : ∀ j, k < j → (X j : MvPolynomial (Fin r) K) ∈ I) :
    minWeight ν I D ≤ minWeight ν I (D - M) + minWeight ν (I ⊔ Ideal.span {G}) D +
      M * ν k * annRank Y I (D - M) := by
  have key := minWeight_le_add_of_span (ν := ν) (c := M * ν k) hY hI hMD hG
    {μ : Mon r M | ∀ j, k < j → μ.1 j = 0} ?_ fun μ hμ => ?_
  · rwa [colon_eq_of_isPrime hGI] at key
  · rw [← G.support_sum_monomial_coeff, map_sum]
    refine Submodule.sum_mem _ fun d hd => ?_
    have hd' : ∑ i, d i = M := by
      rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
      exact hG (mem_support_iff.1 hd)
    by_cases h : ∀ j, k < j → d j = 0
    · have e : monomial d (G.coeff d) = G.coeff d • zMon (⟨d, hd'⟩ : Mon r M) := by
        rw [zMon_mk, smul_monomial, smul_eq_mul, mul_one]
      rw [e, mk_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨⟨d, hd'⟩, h⟩, rfl⟩)
    · push Not at h
      obtain ⟨j, hj, hdj⟩ := h
      have hm : monomial d (G.coeff d) ∈ I :=
        Ideal.mem_of_dvd I (X_dvd_monomial.2 (Or.inr hdj)) (hk j hj)
      rw [Ideal.Quotient.eq_zero_iff_mem.2 hm]
      exact Submodule.zero_mem _
  · calc weight ν μ ≤ ∑ j, (μ.1 j : ℝ) * ν k := Finset.sum_le_sum fun j _ => by
          rcases le_or_gt j k with h | h
          · exact mul_le_mul_of_nonneg_left (hν h) (Nat.cast_nonneg _)
          · simp [hμ j h]
      _ = M * ν k := by rw [← Finset.sum_mul, ← Nat.cast_sum, μ.2]

/-- Modulo the zero ideal the monomials of degree `D` are linearly independent. -/
theorem linearIndependent_mk_bot (D : ℕ) : LinearIndependent K
    (fun β : Mon r D => Ideal.Quotient.mk (⊥ : Ideal (MvPolynomial (Fin r) K)) (zMon β)) := by
  refine (linearIndependent_monomial_monExp r D).map' (Ideal.Quotient.mkₐ K ⊥).toLinearMap
    (LinearMap.ker_eq_bot.2 fun a b h => ?_)
  have h' : a - b ∈ (⊥ : Ideal (MvPolynomial (Fin r) K)) := Ideal.Quotient.eq.1 h
  exact sub_eq_zero.1 h'

/-- Modulo the zero ideal the only monomial basis is the set of all monomials. -/
theorem isMonBasis_bot_iff {D : ℕ} {B : Set (Mon r D)} :
    IsMonBasis (⊥ : Ideal (MvPolynomial (Fin r) K)) D B ↔ B = Set.univ := by
  constructor
  · intro hB
    by_contra h
    obtain ⟨β, hβ⟩ := (Set.ne_univ_iff_exists_notMem B).1 h
    refine (linearIndependent_mk_bot (K := K) D).notMem_span_image hβ ?_
    have hr : (fun β : Mon r D => Ideal.Quotient.mk (⊥ : Ideal (MvPolynomial (Fin r) K))
        (zMon β)) '' B = Set.range fun β : B => Ideal.Quotient.mk
          (⊥ : Ideal (MvPolynomial (Fin r) K)) (zMon (β : Mon r D)) := by
      ext z
      constructor
      · rintro ⟨β, hβ, rfl⟩
        exact ⟨⟨β, hβ⟩, rfl⟩
      · rintro ⟨β, rfl⟩
        exact ⟨β.1, β.2, rfl⟩
    rw [hr]
    exact hB.2 β
  · rintro rfl
    exact ⟨(linearIndependent_mk_bot D).comp _ Subtype.val_injective,
      fun β => Submodule.subset_span ⟨⟨β, Set.mem_univ β⟩, rfl⟩⟩

/-- **Lemma 7 (iii).** `w_0(D) = κ_D ∑ k, ν k` with `κ_D = D * dim S_D / r`. -/
theorem minWeight_bot (ν : Fin r → ℝ) (D : ℕ) (hr : 0 < r) :
    minWeight ν (⊥ : Ideal (MvPolynomial (Fin r) K)) D =
      (D * Nat.card (Mon r D) / r : ℝ) * ∑ k, ν k := by
  classical
  have := Fintype.ofFinite (Mon r D)
  obtain ⟨B, hB, hw⟩ := exists_minWeight_eq ν (⊥ : Ideal (MvPolynomial (Fin r) K)) D
  rw [hw, isMonBasis_bot_iff.1 hB, finsum_mem_univ, finsum_eq_sum_of_fintype]
  have hs : ∀ j : Fin r, ∑ β : Mon r D, (β.1 j : ℝ) = D * Nat.card (Mon r D) / r := by
    intro j
    have h := card_mul_sum_mon D j
    rw [eq_div_iff (Nat.cast_ne_zero.2 hr.ne'), Nat.card_eq_fintype_card, mul_comm]
    exact_mod_cast h
  simp only [weight]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hs, ← Finset.mul_sum]

end P0102.BigLift
