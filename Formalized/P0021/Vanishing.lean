module

public import Formalized.P0021.Germs

/-!
# Polynomials that vanish on a definable set

We consider polynomials in finitely many variables, given by the family of their coefficients, over
an algebraically closed field `K` with a nontrivial valuation.

* `P0021.exists_pol_eq_prod`: products of polynomials.
* `P0021.exists_near_v_pol_eq`, `P0021.exists_ne_zero_near`: near a point that is not a zero, the
  value of a polynomial is constant, and every box contains a point at which finitely many given
  polynomials are different from zero.
* `P0021.canonical`: a linear subspace of `K ^ m` that is not zero has a canonical element that is
  not zero (`P0021.exists_mem_canonical`, `P0021.canonical_unique`).
* `P0021.exists_vanishing`: let `J` be a set of variables. If the projection of a definable set to
  the coordinates in `J` does not contain a box, then a polynomial of bounded degree in the
  variables in `J` vanishes on the set and is not zero.
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language TauCeti

universe u

namespace P0021

variable {K : Type u} [Field K] [ValuedField K]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

/-! ### Products -/

omit [ValuedField K] in
/-- A polynomial as a family of coefficients. -/
theorem exists_pol_eq_eval_of_le (P : MvPolynomial ι K) (hd : ∀ m ∈ P.support, ∀ i, m i ≤ d) :
    ∃ c : (ι → Fin (d + 1)) → K, ∀ x, pol c x = MvPolynomial.eval x P := by
  classical
  refine ⟨fun ν => ∑ m ∈ P.support, if ∀ i, m i = ν i then P.coeff m else 0, fun x => ?_⟩
  rw [MvPolynomial.eval_eq', pol]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.sum_eq_single fun i => ⟨m i, Nat.lt_succ_of_le (hd m hm i)⟩]
  · simp
  · intro ν _ hν
    rw [ite_eq_right, zero_mul]
    exact fun h => hν (funext fun i => Fin.ext (h i).symm)
  · intro h
    exact (h (Finset.mem_univ _)).elim

omit [ValuedField K] in
/-- The product of finitely many polynomials as a family of coefficients, with a bound for the
degree that depends only on the number of the polynomials and on their degrees. -/
theorem exists_pol_eq_prod {κ : Type} [Fintype κ] (p : κ → (ι → Fin (d + 1)) → K) :
    ∃ c : (ι → Fin (Fintype.card κ * (Fintype.card ι * d) + 1)) → K,
      ∀ x, pol c x = ∏ j, pol (p j) x := by
  let e (ν : ι → Fin (d + 1)) : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => ν i
  let P (j : κ) : MvPolynomial ι K := ∑ ν, MvPolynomial.monomial (e ν) (p j ν)
  have hP (j : κ) (x : ι → K) : MvPolynomial.eval x (P j) = pol (p j) x := by
    simp only [P, map_sum, pol, MvPolynomial.eval_monomial]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [Finsupp.prod_fintype _ _ fun i => pow_zero _]
    rfl
  have hdeg (j : κ) : (P j).totalDegree ≤ Fintype.card ι * d := by
    refine MvPolynomial.totalDegree_finsetSum_le fun ν _ => ?_
    refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    rw [Finsupp.sum_fintype _ _ fun i => rfl]
    calc ∑ i, (e ν i) ≤ ∑ _i : ι, d := Finset.sum_le_sum fun i _ => Nat.le_of_lt_succ (ν i).2
      _ = Fintype.card ι * d := by simp
  have hdeg' : (∏ j, P j).totalDegree ≤ Fintype.card κ * (Fintype.card ι * d) := by
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => hdeg j).trans ?_
    simp
  obtain ⟨c, hc⟩ := exists_pol_eq_eval_of_le (d := Fintype.card κ * (Fintype.card ι * d))
    (∏ j, P j) fun m hm i => by
      refine le_trans ?_ ((MvPolynomial.le_totalDegree hm).trans hdeg')
      rw [Finsupp.sum_fintype _ _ fun i => rfl]
      exact Finset.single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact ⟨c, fun x => by rw [hc, map_prod]; simp [hP]⟩

/-! ### Continuity -/

/-- Polynomials are continuous. -/
theorem exists_v_pol_sub_lt (p : (ι → Fin (d + 1)) → K) (a : ι → K) {ε : Γ K} (hε : ε ≠ 0) :
    ∃ ρ : Γ K, ρ ≠ 0 ∧ ∀ y : ι → K, (∀ i, v (y i - a i) < ρ) → v (pol p y - pol p a) < ε := by
  have hε' := pos_iff_ne_zero.2 hε
  let c := shift a p
  obtain ⟨ρ, hρ, hρ₁, hρ₂⟩ : ∃ ρ : Γ K, ρ ≠ 0 ∧ ρ ≤ 1 ∧ nrm c * ρ ≤ ε := by
    by_cases hc : nrm c = 0
    · exact ⟨1, one_ne_zero, le_rfl, by rw [hc, zero_mul]; exact zero_le⟩
    · refine ⟨min 1 (ε / nrm c), ?_, min_le_left _ _, ?_⟩
      · rcases min_choice 1 (ε / nrm c) with h | h <;> rw [h]
        · exact one_ne_zero
        · exact div_ne_zero hε hc
      · calc nrm c * min 1 (ε / nrm c) ≤ nrm c * (ε / nrm c) := by gcongr; exact min_le_right _ _
          _ = ε := mul_div_cancel₀ _ hc
  refine ⟨ρ, hρ, fun y hy => ?_⟩
  have h₁ : pol p y - pol p a = ∑ μ, (c μ * ∏ i, (y i - a i) ^ (μ i : ℕ) -
      c μ * ∏ i, (0 : ι → K) i ^ (μ i : ℕ)) := by
    have h₂ : pol p y = pol c (y - a) := by rw [pol_shift, add_sub_cancel]
    have h₃ : pol p a = pol c 0 := by rw [pol_shift, add_zero]
    rw [h₂, h₃, Finset.sum_sub_distrib]
    rfl
  rw [h₁]
  refine v.map_sum_lt hε fun μ _ => ?_
  by_cases hμ : ∀ i, (μ i : ℕ) = 0
  · simp [hμ, hε']
  · push Not at hμ
    obtain ⟨i₀, hi₀⟩ := hμ
    have h₂ : ∏ i, (0 : ι → K) i ^ (μ i : ℕ) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
    have h₃ : v (∏ i, (y i - a i) ^ (μ i : ℕ)) < ρ := by
      rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
      have h₄ : v ((y i₀ - a i₀) ^ (μ i₀ : ℕ)) < ρ := by
        rw [map_pow]
        exact (pow_le_of_le_one zero_le ((hy i₀).le.trans hρ₁) hi₀).trans_lt (hy i₀)
      refine (mul_le_of_le_one_right zero_le (Finset.prod_le_one fun i _ => ?_)).trans_lt h₄
      rw [map_pow]
      exact pow_le_one₀ zero_le ((hy i).le.trans hρ₁)
    rw [h₂, mul_zero, sub_zero, map_mul]
    by_cases hc : v (c μ) = 0
    · rw [hc, zero_mul]
      exact hε'
    · calc v (c μ) * v (∏ i, (y i - a i) ^ (μ i : ℕ)) < v (c μ) * ρ :=
            mul_lt_mul_of_pos_left h₃ (pos_iff_ne_zero.2 hc)
        _ ≤ nrm c * ρ := by gcongr; exact v_le_nrm c μ
        _ ≤ ε := hρ₂

/-- For finitely many polynomials that are different from zero at a point `a` there is a box around
`a` in which the polynomials have the same values as at `a`. -/
theorem exists_near_v_pol_eq {κ : Type*} [Finite κ] (p : κ → (ι → Fin (d + 1)) → K) (a : ι → K)
    (h : ∀ j, pol (p j) a ≠ 0) : ∃ ρ : Γ K, ρ ≠ 0 ∧ ∀ y : ι → K, (∀ i, v (y i - a i) < ρ) →
      ∀ j, v (pol (p j) y) = v (pol (p j) a) := by
  choose ρ hρ hρ' using fun j => exists_v_pol_sub_lt (p j) a (v_ne_zero (h j))
  obtain ⟨ρ₀, hρ₀, h₀⟩ := exists_ne_zero_forall_le (finite_range ρ) (by
    rintro _ ⟨j, rfl⟩
    exact hρ j)
  refine ⟨ρ₀, hρ₀, fun y hy j => ?_⟩
  have h₁ := hρ' j y fun i => (hy i).trans_le (h₀ _ (mem_range_self j))
  have h₂ : pol (p j) y = pol (p j) a + (pol (p j) y - pol (p j) a) := by ring
  rw [h₂, v.map_add_eq_of_lt_left h₁]

/-- In every box there is a point at which finitely many given polynomials that are not zero are
different from zero. -/
theorem exists_ne_zero_near [IsAlgClosed K] {κ : Type*} [Finite κ] (p : κ → (ι → Fin (d + 1)) → K)
    (hp : ∀ j, p j ≠ 0) (a : ι → K) {ρ : Γ K} (hρ : ρ ≠ 0) :
    ∃ y : ι → K, (∀ i, v (y i - a i) < ρ) ∧ ∀ j, pol (p j) y ≠ 0 := by
  obtain ⟨γ, hγ, hγ'⟩ := exists_between_Γ (pos_iff_ne_zero.2 hρ)
  obtain ⟨h, rfl⟩ := v_surjective γ
  have hh : h ≠ 0 := fun h₀ => by simp [h₀] at hγ
  have key (q : (ι → Fin (d + 1)) → K) (u : ι → K) :
      pol (scale (fun _ => h) (shift a q)) u = pol q fun i => a i + h * u i := by
    rw [pol_scale, pol_shift]
    rfl
  obtain ⟨u, hu, hu'⟩ := exists_unit_v_pol_eq fun j => scale (fun _ => h) (shift a (p j))
  refine ⟨fun i => a i + h * u i, fun i => ?_, fun j h₁ => ?_⟩
  · rw [add_sub_cancel_left, map_mul, hu, mul_one]
    exact hγ'
  · -- the polynomial would be zero
    have h₂ := hu' j
    rw [key, h₁, map_zero] at h₂
    have h₃ := nrm_eq_zero_iff.1 h₂.symm
    obtain ⟨z, -, hz⟩ := exists_forall_pol_ne_zero (fun _ : Unit => p j) fun _ => hp j
    refine hz () ?_
    have h₄ := key (p j) fun i => h⁻¹ * (z i - a i)
    rw [h₃, pol_zero] at h₄
    have h₅ : (fun i => a i + h * (h⁻¹ * (z i - a i))) = z := by
      ext i
      field_simp
      ring
    rw [h₅] at h₄
    exact h₄.symm

/-! ### Canonical elements of subspaces -/

section Canonical

variable {E : Type} [Fintype E]

/-- The canonical element of a linear subspace `V` of `K ^ E`, for a given order of the finite set
`E`: the last coefficient of `u` that is not zero is the coefficient of `i`, it is equal to `1`, and
no element of `V` different from zero has its last nonzero coefficient before `i`. -/
def canonical (V : Set (E → K)) : Set (E → K) :=
  {u | u ∈ V ∧ ∃ i, (u i = 1 ∧ ∀ j, Fintype.equivFin E i < Fintype.equivFin E j → u j = 0) ∧
    ∀ w, w ∈ V → (∀ j, Fintype.equivFin E i ≤ Fintype.equivFin E j → w j = 0) → w = 0}

omit [ValuedField K] in
theorem canonical_unique {V : Set (E → K)} (hV : ∀ u ∈ V, ∀ w ∈ V, u - w ∈ V) {u u' : E → K}
    (hu : u ∈ canonical V) (hu' : u' ∈ canonical V) : u = u' := by
  obtain ⟨huV, i, ⟨h₁, h₂⟩, h₃⟩ := hu
  obtain ⟨huV', i', ⟨h₁', h₂'⟩, h₃'⟩ := hu'
  have hne {u : E → K} {i : E} (h : u i = 1) : u ≠ 0 := fun h₀ => by simp [h₀] at h
  obtain rfl : i = i' := by
    refine (Fintype.equivFin E).injective (le_antisymm (not_lt.1 fun h => ?_)
      (not_lt.1 fun h => ?_))
    · exact hne h₁' (h₃ u' huV' fun j hj => h₂' j (h.trans_le hj))
    · exact hne h₁ (h₃' u huV fun j hj => h₂ j (h.trans_le hj))
  refine sub_eq_zero.1 (h₃ _ (hV u huV u' huV') fun j hj => ?_)
  rcases hj.eq_or_lt with h | h
  · obtain rfl := (Fintype.equivFin E).injective h
    simp [h₁, h₁']
  · simp [h₂ j h, h₂' j h]

omit [ValuedField K] in
theorem exists_mem_canonical {V : Set (E → K)} (hV : ∀ (a : K), ∀ u ∈ V, a • u ∈ V)
    (hne : ∃ u ∈ V, u ≠ 0) : ∃ u, u ∈ canonical V := by
  classical
  -- the last nonzero coefficient of `u`
  have hlast {u : E → K} (hu : u ≠ 0) : ∃ i, u i ≠ 0 ∧
      ∀ j, Fintype.equivFin E i < Fintype.equivFin E j → u j = 0 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hu
    obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun i => u i ≠ 0)
      (Fintype.equivFin E) ⟨i₀, by simpa using hi₀⟩
    refine ⟨i, (Finset.mem_filter.1 hi).2, fun j hj => ?_⟩
    by_contra h
    exact (hmax j (Finset.mem_filter.2 ⟨Finset.mem_univ j, h⟩)).not_gt hj
  -- choose an element for which the last nonzero coefficient is as early as possible
  obtain ⟨u₀, hu₀, hu₀'⟩ := hne
  obtain ⟨i₀, hi₀⟩ := hlast hu₀'
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun i => ∃ u ∈ V, u i ≠ 0 ∧
    ∀ j, Fintype.equivFin E i < Fintype.equivFin E j → u j = 0) (Fintype.equivFin E)
    ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, u₀, hu₀, hi₀⟩⟩
  obtain ⟨u, hu, hui, hu'⟩ := (Finset.mem_filter.1 hi).2
  refine ⟨(u i)⁻¹ • u, hV _ u hu, i, ⟨by simp [hui], fun j hj => by simp [hu' j hj]⟩,
    fun w hw hw' => ?_⟩
  by_contra h
  obtain ⟨j, hj, hj'⟩ := hlast h
  have h₁ := hmin j (Finset.mem_filter.2 ⟨Finset.mem_univ j, w, hw, hj, hj'⟩)
  exact hj (hw' j h₁)

end Canonical

/-! ### Polynomials in some of the variables -/

section Support

/-- Only the variables in `J` occur in the polynomial. -/
def SuppIn (J : Finset ι) (c : (ι → Fin (d + 1)) → K) : Prop :=
  ∀ ν, (∃ j, j ∉ J ∧ (ν j : ℕ) ≠ 0) → c ν = 0

/-- We put `0` for the variables that are not in `J`. -/
def cut (J : Finset ι) (y : ι → K) : ι → K := fun j => if j ∈ J then y j else 0

/-- The polynomial that we get if we put `0` for the variables that are not in `J`. -/
def restr (J : Finset ι) (c : (ι → Fin (d + 1)) → K) : (ι → Fin (d + 1)) → K :=
  fun ν => if ∀ j, j ∉ J → (ν j : ℕ) = 0 then c ν else 0

omit [ValuedField K] in
theorem suppIn_restr (J : Finset ι) (c : (ι → Fin (d + 1)) → K) : SuppIn J (restr J c) := by
  rintro ν ⟨j, hj, hj'⟩
  exact ite_eq_right fun h => hj' (h j hj)

omit [ValuedField K] in
theorem pol_restr (J : Finset ι) (c : (ι → Fin (d + 1)) → K) (y : ι → K) :
    pol (restr J c) y = pol c (cut J y) := by
  refine Finset.sum_congr rfl fun ν _ => ?_
  by_cases h : ∀ j, j ∉ J → (ν j : ℕ) = 0
  · rw [restr, ite_eq_left h]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j ∈ J
    · simp [cut, hj]
    · simp [h j hj]
  · rw [restr, ite_eq_right h, zero_mul]
    push Not at h
    obtain ⟨j, hj, hj'⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [cut, hj, hj']), mul_zero]

omit [ValuedField K] in
theorem restr_eq_self {J : Finset ι} {c : (ι → Fin (d + 1)) → K} (hc : SuppIn J c) :
    restr J c = c := by
  ext ν
  by_cases h : ∀ j, j ∉ J → (ν j : ℕ) = 0
  · exact ite_eq_left h
  · rw [restr, ite_eq_right h]
    push Not at h
    exact (hc ν h).symm

omit [ValuedField K] in
/-- The value of a polynomial depends only on the variables that occur in it. -/
theorem SuppIn.pol_eq {J : Finset ι} {c : (ι → Fin (d + 1)) → K} (hc : SuppIn J c) {x y : ι → K}
    (h : ∀ j ∈ J, x j = y j) : pol c x = pol c y := by
  rw [← restr_eq_self hc, pol_restr, pol_restr]
  congr 1
  ext j
  by_cases hj : j ∈ J
  · simp [cut, hj, h j hj]
  · simp [cut, hj]

/-- The projection of the set `S` to the coordinates in `J` contains a box. -/
def BoxOn (J : Finset ι) (S : Set (ι → K)) : Prop :=
  ∃ (a : ι → K) (ρ : Γ K), ρ ≠ 0 ∧ ∀ y : ι → K, (∀ j, j ∈ J → v (y j - a j) < ρ) →
    ∃ x, x ∈ S ∧ ∀ j, j ∈ J → x j = y j

variable [IsAlgClosed K]

/-- **Vanishing polynomials.** If the projection of the set `S c` to the coordinates in `J` does not
contain a box, then there is a polynomial in the variables in `J` that vanishes on `S c` and is not
zero. The degree is bounded for all members of a definable family. -/
theorem exists_vanishing {β : Type} [Finite β] {S : (β → K) → Set (ι → K)} (hS : Def[K] S)
    (J : Finset ι) : ∃ D : ℕ, ∀ c, ¬ BoxOn J (S c) → ∃ p : (ι → Fin (D + 1)) → K, p ≠ 0 ∧
      SuppIn J p ∧ ∀ x ∈ S c, pol p x = 0 := by
  -- the set of all points that agree with a point of `S c` in the coordinates in `J`
  obtain ⟨q, d, P, Q, θ, -, -, h⟩ := exists_description
    (S := fun c => {y | ∃ x, x ∈ S c ∧ ∀ j, j ∈ J → x j = y j})
    (.ofPred (.exists_sort (.and (by fun_prop) (.forall_finite fun j => by fun_prop))))
  classical
  let κ := Fin q ⊕ Fin q
  refine ⟨Fintype.card κ * (Fintype.card ι * d), fun c hbox => ?_⟩
  let F : κ → (ι → Fin (d + 1)) → K := fun i => restr J (Sum.elim P Q i c)
  have hF (i) (y : ι → K) : pol (F i) y = pol (Sum.elim P Q i c) (cut J y) := pol_restr J _ y
  -- replace the polynomials that are zero by the polynomial `1`
  let e : (ι → Fin (d + 1)) → K := fun ν => if ν = 0 then 1 else 0
  have he (y : ι → K) : pol e y = 1 := by
    rw [pol, Finset.sum_eq_single 0]
    · simp [e]
    · intro ν _ hν
      simp [e, hν]
    · exact fun h => (h (Finset.mem_univ _)).elim
  have heJ : SuppIn J e := by
    rintro ν ⟨j, -, hj⟩
    refine ite_eq_right fun h => hj ?_
    rw [h]
    rfl
  let F' : κ → (ι → Fin (d + 1)) → K := fun i => if F i = 0 then e else F i
  have hF'₀ (i) : F' i ≠ 0 := by
    by_cases hi : F i = 0
    · simp only [F', hi, ite_true]
      intro h₀
      have := he 0
      rw [h₀, pol_zero] at this
      exact zero_ne_one this
    · rw [show F' i = F i from ite_eq_right hi]
      exact hi
  have hF'J (i) : SuppIn J (F' i) := by
    by_cases hi : F i = 0
    · simpa only [F', hi, ite_true] using heJ
    · simpa only [F', hi, ite_false] using suppIn_restr J _
  obtain ⟨p₀, hp₀⟩ := exists_pol_eq_prod F'
  have hp (y : ι → K) : pol (restr J p₀) y = ∏ i, pol (F' i) y := by
    rw [pol_restr, hp₀]
    exact Finset.prod_congr rfl fun i _ => (hF'J i).pol_eq fun j hj => by simp [cut, hj]
  refine ⟨restr J p₀, fun h₀ => ?_, suppIn_restr J p₀, fun x hx => ?_⟩
  · obtain ⟨z, -, hz⟩ := exists_forall_pol_ne_zero F' hF'₀
    have h₁ := hp z
    rw [h₀, pol_zero] at h₁
    exact Finset.prod_ne_zero_iff.2 (fun i _ => hz i) h₁.symm
  · by_contra hne
    rw [← ne_eq, hp, Finset.prod_ne_zero_iff] at hne
    -- the values of the polynomials are constant near `x`
    obtain ⟨ρ, hρ, hρ'⟩ := exists_near_v_pol_eq F' x fun i => hne i (Finset.mem_univ i)
    refine hbox ⟨x, ρ, hρ, fun y hy => ?_⟩
    let y' : ι → K := fun j => if j ∈ J then y j else x j
    have hy' (j) : v (y' j - x j) < ρ := by
      by_cases hj : j ∈ J
      · simpa [y', hj] using hy j hj
      · simpa [y', hj] using pos_iff_ne_zero.2 hρ
    have h₁ (i : κ) :
        v (pol (Sum.elim P Q i c) (cut J y')) = v (pol (Sum.elim P Q i c) (cut J x)) := by
      rw [← hF, ← hF]
      by_cases hi : F i = 0
      · rw [hi, pol_zero, pol_zero]
      · have := hρ' y' hy' i
        simpa only [F', hi, ite_false] using this
    have h₂ : cut J x ∈ {y | ∃ x, x ∈ S c ∧ ∀ j, j ∈ J → x j = y j} :=
      ⟨x, hx, fun j hj => by simp [cut, hj]⟩
    have h₃ : cut J y' ∈ {y | ∃ x, x ∈ S c ∧ ∀ j, j ∈ J → x j = y j} := by
      rw [h c]
      refine (iff_of_eq (congrArg θ (Set.ext fun i => ?_))).1 ((h c _).1 h₂)
      rw [mem_ofPred_eq, mem_ofPred_eq]
      exact (iff_of_eq (congrArg₂ (· ≤ ·) (h₁ (.inl i)) (h₁ (.inr i)))).symm
    obtain ⟨z, hz, hz'⟩ := h₃
    exact ⟨z, hz, fun j hj => by simpa [cut, y', hj] using hz' j hj⟩

omit [ValuedField K] [IsAlgClosed K] in
/-- We may enlarge the bound for the degree. -/
theorem exists_pol_eq_of_le {D : ℕ} (hD : d ≤ D) (c : (ι → Fin (d + 1)) → K) :
    ∃ c' : (ι → Fin (D + 1)) → K, ∀ y, pol c' y = pol c y := by
  classical
  refine ⟨fun ν => ∑ μ, if ∀ i, (μ i : ℕ) = ν i then c μ else 0, fun y => ?_⟩
  rw [pol, pol]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.sum_eq_single fun i => ⟨μ i, (μ i).2.trans_le (Nat.succ_le_succ hD)⟩]
  · simp
  · intro ν _ hν
    rw [ite_eq_right, zero_mul]
    exact fun h => hν (funext fun i => Fin.ext (h i).symm)
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- The version of `exists_vanishing` with a common bound for all sets `J` of variables. -/
theorem exists_vanishing_all {β : Type} [Finite β] {S : (β → K) → Set (ι → K)} (hS : Def[K] S) :
    ∃ D : ℕ, ∀ J c, ¬ BoxOn J (S c) → ∃ p : (ι → Fin (D + 1)) → K, p ≠ 0 ∧
      SuppIn J p ∧ ∀ x ∈ S c, pol p x = 0 := by
  choose D hD using exists_vanishing hS
  refine ⟨Finset.univ.sup D, fun J c hJ => ?_⟩
  obtain ⟨p, hp, hpJ, hp'⟩ := hD J c hJ
  obtain ⟨p', hpp'⟩ := exists_pol_eq_of_le (Finset.le_sup (f := D) (Finset.mem_univ J)) p
  have h₁ (y : ι → K) : pol (restr J p') y = pol p y := by
    rw [pol_restr, hpp']
    exact hpJ.pol_eq fun j hj => by simp [cut, hj]
  refine ⟨restr J p', fun h₀ => ?_, suppIn_restr J p', fun x hx => by rw [h₁, hp' x hx]⟩
  obtain ⟨z, -, hz⟩ := exists_forall_pol_ne_zero (fun _ : Unit => p) fun _ => hp
  exact hz () (by rw [← h₁, h₀, pol_zero])

omit [ValuedField K] [IsAlgClosed K] in
/-- A polynomial as a polynomial in one of the variables. -/
theorem finite_update_eq_zero (c : (ι → Fin (d + 1)) → K) (y : ι → K) (i : ι)
    (h : ∃ t, pol c (Function.update y i t) ≠ 0) :
    {t | pol c (Function.update y i t) = 0}.Finite := by
  classical
  let P : Polynomial K := ∑ ν : ι → Fin (d + 1),
    Polynomial.C (c ν * ∏ j ∈ Finset.univ.erase i, y j ^ (ν j : ℕ)) * Polynomial.X ^ (ν i : ℕ)
  have hP (t : K) : P.eval t = pol c (Function.update y i t) := by
    simp only [P, Polynomial.eval_finsetSum, pol, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self, mul_assoc,
      mul_comm (t ^ _)]
    congr 2
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hP₀ : P ≠ 0 := by
    obtain ⟨t, ht⟩ := h
    intro h₀
    rw [← hP, h₀, Polynomial.eval_zero] at ht
    exact ht rfl
  refine P.roots.toFinset.finite_toSet.subset fun t ht => ?_
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP₀, Polynomial.IsRoot, hP]
  exact ht

end Support

end P0021
