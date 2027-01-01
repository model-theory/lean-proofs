module

public import Formalized.P0021.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.RingTheory.Henselian.IntegrallyClosed

/-!
# Definable sets in terms of polynomials

Let `K` be an algebraically closed field with a nontrivial valuation. By quantifier elimination a
definable subset of `K ^ ι` is a Boolean combination of conditions `v (P x) ≤ v (Q x)`, where `P`
and `Q` are polynomials (`P0021.exists_mvPolynomial`). For a definable family of sets the
coefficients of the polynomials are definable functions of the parameter
(`P0021.exists_description`, and `P0021.exists_description₁` for one variable).

We write a polynomial whose degree in each variable is at most `d` as the family `c` of its
coefficients, indexed by `ι → Fin (d + 1)`. Its value at `x` is `P0021.pol c x`, and `P0021.nrm c`
is the largest value of a coefficient, the Gauss norm. For finitely many polynomials there is a
point `u` whose coordinates are units such that `v (pol c u) = nrm c` for all of them
(`P0021.exists_unit_v_pol_eq`), because the residue field is infinite.
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language TauCeti

universe u

namespace P0021

/-! ### Polynomials as families of coefficients -/

section Pol

variable {R S F : Type*} [CommRing R] [CommRing S] [Field F] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {d : ℕ}

/-- The value at `x` of the polynomial with the coefficients `c ν`, where the exponents `ν i` of the
variables are at most `d`. -/
def pol (c : (ι → Fin (d + 1)) → R) (x : ι → R) : R := ∑ ν, c ν * ∏ i, x i ^ (ν i : ℕ)

theorem pol_add (c c' : (ι → Fin (d + 1)) → R) (x : ι → R) :
    pol (c + c') x = pol c x + pol c' x := by
  simp [pol, add_mul, Finset.sum_add_distrib]

theorem pol_sub (c c' : (ι → Fin (d + 1)) → R) (x : ι → R) :
    pol (c - c') x = pol c x - pol c' x := by
  simp [pol, sub_mul, Finset.sum_sub_distrib]

theorem pol_smul (a : R) (c : (ι → Fin (d + 1)) → R) (x : ι → R) :
    pol (a • c) x = a * pol c x := by
  simp [pol, Finset.mul_sum, mul_assoc]

@[simp] theorem pol_zero (x : ι → R) : pol (0 : (ι → Fin (d + 1)) → R) x = 0 := by simp [pol]

theorem map_pol (f : R →+* S) (c : (ι → Fin (d + 1)) → R) (x : ι → R) :
    f (pol c x) = pol (fun ν => f (c ν)) fun i => f (x i) := by
  simp [pol]

/-- For finitely many polynomials over an infinite field that are not zero there is a point with
nonzero coordinates at which all of them are different from zero. -/
theorem exists_forall_pol_ne_zero [Infinite F] {κ : Type*} [Finite κ]
    (c : κ → (ι → Fin (d + 1)) → F) (hc : ∀ j, c j ≠ 0) :
    ∃ x : ι → F, (∀ i, x i ≠ 0) ∧ ∀ j, pol (c j) x ≠ 0 := by
  have := Fintype.ofFinite κ
  let e (ν : ι → Fin (d + 1)) : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => ν i
  have he : Function.Injective e := fun ν ν' h => funext fun i => Fin.ext (DFunLike.congr_fun h i)
  let P (j : κ) : MvPolynomial ι F := ∑ ν, MvPolynomial.monomial (e ν) (c j ν)
  have hP (j : κ) (x : ι → F) : MvPolynomial.eval x (P j) = pol (c j) x := by
    simp only [P, map_sum, pol, MvPolynomial.eval_monomial]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [Finsupp.prod_fintype _ _ fun i => pow_zero _]
    rfl
  have hP₀ (j : κ) : P j ≠ 0 := by
    obtain ⟨ν, hν⟩ := Function.ne_iff.1 (hc j)
    refine fun h => hν ?_
    have h₁ : (P j).coeff (e ν) = c j ν := by
      simp [P, he.eq_iff]
    rw [← h₁, h]
    simp
  obtain ⟨x, hx⟩ : ∃ x, MvPolynomial.eval x ((∏ i, MvPolynomial.X i) * ∏ j, P j) ≠ 0 := by
    by_contra! h
    have h₁ : (∏ i, MvPolynomial.X i : MvPolynomial ι F) * ∏ j, P j ≠ 0 :=
      mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => MvPolynomial.X_ne_zero i)
        (Finset.prod_ne_zero_iff.2 fun j _ => hP₀ j)
    exact h₁ (MvPolynomial.funext fun x => by rw [h x, map_zero])
  rw [map_mul, map_prod, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff,
    Finset.prod_ne_zero_iff] at hx
  refine ⟨x, fun i => ?_, fun j => ?_⟩
  · simpa using hx.1 i (Finset.mem_univ i)
  · rw [← hP]
    exact hx.2 j (Finset.mem_univ j)

end Pol

/-! ### The Gauss norm -/

variable {K : Type u} [Field K] [ValuedField K]

section Norm

/-- The largest value of a member of a finite family of elements of `K`. -/
noncomputable def nrm {E : Type*} [Fintype E] (c : E → K) : Γ K := Finset.univ.sup fun e => v (c e)

section Nrm

variable {E : Type*} [Fintype E]

theorem v_le_nrm (c : E → K) (e : E) : v (c e) ≤ nrm c :=
  Finset.le_sup (f := fun e => v (c e)) (Finset.mem_univ e)

theorem nrm_le_iff {c : E → K} {γ : Γ K} : nrm c ≤ γ ↔ ∀ e, v (c e) ≤ γ := by
  simp [nrm, Finset.sup_le_iff]

theorem exists_v_eq_nrm [Nonempty E] (c : E → K) : ∃ e, v (c e) = nrm c := by
  obtain ⟨e, -, he⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun e => v (c e)
  exact ⟨e, he.symm⟩

theorem nrm_lt_iff {c : E → K} {γ : Γ K} (hγ : γ ≠ 0) : nrm c < γ ↔ ∀ e, v (c e) < γ := by
  have h : (⊥ : Γ K) < γ := by rw [bot_eq_zero]; exact pos_iff_ne_zero.2 hγ
  rw [nrm, Finset.sup_lt_iff h]
  simp

theorem nrm_eq_zero_iff {c : E → K} : nrm c = 0 ↔ c = 0 := by
  rw [← nonpos_iff_eq_zero, nrm_le_iff, funext_iff]
  simp

theorem nrm_smul (a : K) (c : E → K) : nrm (a • c) = v a * nrm c := by
  refine le_antisymm (nrm_le_iff.2 fun e => ?_) ?_
  · rw [Pi.smul_apply, smul_eq_mul, map_mul]
    gcongr
    exact v_le_nrm c e
  · rcases isEmpty_or_nonempty E with hE | hE
    · simp [nrm, bot_eq_zero]
    · obtain ⟨e, he⟩ := exists_v_eq_nrm c
      rw [← he, ← map_mul]
      exact v_le_nrm (a • c) e

theorem nrm_add_le (c c' : E → K) : nrm (c + c') ≤ max (nrm c) (nrm c') :=
  nrm_le_iff.2 fun e => (v.map_add _ _).trans (max_le_max (v_le_nrm c e) (v_le_nrm c' e))

theorem nrm_sub_le (c c' : E → K) : nrm (c - c') ≤ max (nrm c) (nrm c') :=
  nrm_le_iff.2 fun e => (v.map_sub _ _).trans (max_le_max (v_le_nrm c e) (v_le_nrm c' e))

theorem nrm_eq_of_sub_lt {c c' : E → K} (h : nrm (c - c') < nrm c) : nrm c' = nrm c := by
  have h₁ : c' = c - (c - c') := by abel
  have h₂ : c = c' + (c - c') := by abel
  refine le_antisymm ?_ ?_
  · conv_lhs => rw [h₁]
    exact (nrm_sub_le _ _).trans (max_le le_rfl h.le)
  · by_contra! h₃
    have h₄ : nrm c ≤ max (nrm c') (nrm (c - c')) := by
      conv_lhs => rw [h₂]
      exact nrm_add_le _ _
    exact (h₄.trans_lt (max_lt h₃ h)).false

end Nrm

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}

/-- The value of a polynomial at a point whose coordinates have values at most `ρ`, where
`1 ≤ ρ`. -/
theorem v_pol_le {ρ : Γ K} (hρ : 1 ≤ ρ) (c : (ι → Fin (d + 1)) → K) {x : ι → K}
    (hx : ∀ i, v (x i) ≤ ρ) : v (pol c x) ≤ nrm c * ρ ^ (Fintype.card ι * d) := by
  refine v.map_sum_le fun ν _ => ?_
  rw [map_mul, map_prod]
  refine mul_le_mul' (v_le_nrm c ν) ?_
  calc ∏ i, v (x i ^ (ν i : ℕ)) ≤ ∏ _i : ι, ρ ^ d := by
        refine Finset.prod_le_prod fun i _ => ?_
        rw [map_pow]
        exact (pow_le_pow_left (hx i) _).trans (pow_le_pow_right₀ hρ (Nat.le_of_lt_succ (ν i).2))
    _ = ρ ^ (Fintype.card ι * d) := by
        rw [Finset.prod_const, ← pow_mul, Finset.card_univ, mul_comm]

/-- The value of a polynomial at a point whose coordinates are in the valuation ring. -/
theorem v_pol_le_nrm (c : (ι → Fin (d + 1)) → K) {x : ι → K} (hx : ∀ i, v (x i) ≤ 1) :
    v (pol c x) ≤ nrm c := by
  simpa using v_pol_le le_rfl c hx

end Norm

/-! ### Generic points -/

section Generic

variable [IsAlgClosed K]

instance : IsAlgClosed (k K) := TauCeti.ValuationRing.isAlgClosed_residueField (O K) K

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}

/-- For finitely many polynomials there is a point whose coordinates are units and at which every
polynomial has the largest possible value. -/
theorem exists_unit_v_pol_eq {κ : Type*} [Finite κ] (c : κ → (ι → Fin (d + 1)) → K) :
    ∃ u : ι → K, (∀ i, v (u i) = 1) ∧ ∀ j, v (pol (c j) u) = nrm (c j) := by
  -- divide every polynomial by a coefficient of the largest value
  choose ν hν using fun j => exists_v_eq_nrm (c j)
  let κ' := {j // c j ≠ 0}
  have hν₀ (j : κ') : c j (ν j) ≠ 0 := fun h => by
    have h₁ := hν j
    rw [h, map_zero] at h₁
    exact j.2 (nrm_eq_zero_iff.1 h₁.symm)
  have hO (j : κ') (μ) : c j μ / c j (ν j) ∈ O K := by
    rw [← (O K).valuation_le_one_iff, map_div₀, hν]
    exact div_le_one_of_le₀ (v_le_nrm _ _) zero_le
  let c' (j : κ') : (ι → Fin (d + 1)) → O K := fun μ => ⟨c j μ / c j (ν j), hO j μ⟩
  let r := IsLocalRing.residue (O K)
  -- a point of the residue field at which no reduction vanishes, and no coordinate is zero
  have hc' (j : κ') : (fun μ => r (c' j μ)) ≠ 0 := fun h => by
    have h₁ : r (c' j (ν j)) = 0 := congrFun h (ν j)
    have h₂ : c' j (ν j) = 1 := Subtype.ext (div_self (hν₀ j))
    rw [h₂, map_one] at h₁
    exact one_ne_zero h₁
  obtain ⟨a, ha, ha'⟩ := exists_forall_pol_ne_zero _ hc'
  choose u hu using fun i => IsLocalRing.residue_surjective (R := O K) (a i)
  have hunit (x : O K) (hx : r x ≠ 0) : v (x : K) = 1 := by
    refine ((O K).valuation_eq_one_iff x).1 ?_
    by_contra h
    exact hx ((IsLocalRing.residue_eq_zero_iff x).2 h)
  refine ⟨fun i => u i, fun i => hunit _ (by rw [show r (u i) = a i from hu i]; exact ha i),
    fun j => ?_⟩
  by_cases hj : c j = 0
  · rw [hj, pol_zero, map_zero, nrm_eq_zero_iff.2 rfl]
  · have h₁ : v ((pol (c' ⟨j, hj⟩) u : O K) : K) = 1 := by
      refine hunit _ ?_
      rw [map_pol]
      simpa only [show ∀ i, r (u i) = a i from hu] using ha' ⟨j, hj⟩
    have h₂ : ((pol (c' ⟨j, hj⟩) u : O K) : K) = (c j (ν j))⁻¹ * pol (c j) fun i => u i := by
      rw [← pol_smul]
      refine (map_pol (O K).subtype _ _).trans (congrArg (pol · _) (funext fun μ => ?_))
      exact div_eq_inv_mul _ _
    rw [h₂, map_mul, map_inv₀, hν, inv_mul_eq_one₀ (nrm_eq_zero_iff.not.2 hj)] at h₁
    exact h₁.symm

/-- The version of `exists_unit_v_pol_eq` for one variable: for finitely many polynomials
`∑ j, c j * x ^ j` and every `a` there is an `x` with `v x = v a` such that the value of every
polynomial at `x` is the largest value of a term. -/
theorem exists_v_sum_eq {κ : Type*} [Finite κ] (c : κ → Fin (d + 1) → K) (a : K) :
    ∃ x : K, v x = v a ∧ ∀ j, v (∑ i, c j i * x ^ (i : ℕ)) =
      Finset.univ.sup fun i => v (c j i) * v a ^ (i : ℕ) := by
  obtain ⟨u, hu, hu'⟩ := exists_unit_v_pol_eq (ι := Unit) (d := d)
    fun (j : κ) ν => c j (ν ()) * a ^ (ν () : ℕ)
  refine ⟨a * u (), by rw [map_mul, hu, mul_one], fun j => ?_⟩
  let e : (Unit → Fin (d + 1)) ≃ Fin (d + 1) := Equiv.funUnique Unit _
  have h₁ : ∑ i, c j i * (a * u ()) ^ (i : ℕ) =
      pol (fun ν => c j (ν ()) * a ^ (ν () : ℕ)) u := by
    rw [pol, ← e.sum_comp]
    refine Finset.sum_congr rfl fun ν _ => ?_
    simp [e, mul_pow, mul_assoc]
  rw [h₁, hu', nrm]
  refine le_antisymm (Finset.sup_le fun ν _ => ?_) (Finset.sup_le fun i _ => ?_)
  · rw [map_mul, map_pow]
    exact Finset.le_sup (f := fun i : Fin (d + 1) => v (c j i) * v a ^ (i : ℕ))
      (Finset.mem_univ (ν ()))
  · rw [← map_pow, ← map_mul]
    exact Finset.le_sup (f := fun ν : Unit → Fin (d + 1) => v (c j (ν ()) * a ^ (ν () : ℕ)))
      (Finset.mem_univ fun _ => i)

end Generic

/-! ### Descriptions of definable sets -/

section Description

variable [IsAlgClosed K]

/-- Every definable set of tuples is a Boolean combination of comparisons of the values of
polynomials. This is quantifier elimination. -/
theorem exists_mvPolynomial {α : Type} [Finite α] {S : Set (α → K)} (hS : DefSet[K] S) :
    ∃ (q : ℕ) (P Q : Fin q → MvPolynomial α K) (θ : Set (Fin q) → Prop), ∀ x, x ∈ S ↔
      θ {i | v (MvPolynomial.eval x (P i)) ≤ v (MvPolynomial.eval x (Q i))} := by
  obtain ⟨s, c, F, -, hF, rfl⟩ := hS.exists_family
  have h₁ : (∅ : Set K).Definable valLang {z : Fin s ⊕ α → K |
      (fun a => z (.inr a)) ∈ F fun i => z (.inl i)} :=
    (definableOver_iff_definable (P := fun z : Fin s ⊕ α → K =>
      (fun a => z (.inr a)) ∈ F fun i => z (.inl i))).1 (by fun_prop)
  obtain ⟨φ, hφ⟩ := empty_definable_iff.1 h₁
  obtain ⟨ψ, hψ, hφψ⟩ := ValuationSubring.exists_isQF_realize_iff φ
  obtain ⟨q, P, Q, θ, hθ⟩ := hψ.exists_realize_iff_valuation_le
  let g (R : MvPolynomial (Fin s ⊕ α) ℤ) : MvPolynomial α K :=
    MvPolynomial.aeval (Sum.elim (MvPolynomial.C ∘ c) MvPolynomial.X) R
  have hg (R : MvPolynomial (Fin s ⊕ α) ℤ) (x : α → K) :
      MvPolynomial.eval x (g R) = MvPolynomial.aeval (Sum.elim c x) R := by
    have h : ((MvPolynomial.eval x).comp (MvPolynomial.aeval (R := ℤ)
        (Sum.elim (MvPolynomial.C ∘ c) MvPolynomial.X)).toRingHom) =
        (MvPolynomial.aeval (R := ℤ) (Sum.elim c x)).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun r => by simp) ?_
      rintro (i | i) <;> simp
    exact congrArg (fun κ => κ R) h
  refine ⟨q, fun i => g (P i), fun i => g (Q i), θ, fun x => ?_⟩
  simp only [hg]
  refine Iff.trans ?_ ((hφψ K (O K) ValuedField.ne_top _).trans (hθ K (O K) (Sum.elim c x)))
  exact (Set.ext_iff.1 hφ (Sum.elim c x))

omit [IsAlgClosed K] in
/-- A polynomial in two groups of variables as a polynomial in the second group whose coefficients
are definable functions of the first group. -/
private theorem exists_pol_eq_eval {β ι : Type} [Finite β] [Fintype ι] [DecidableEq ι] {d : ℕ}
    (P : MvPolynomial (β ⊕ ι) K) (hd : ∀ m ∈ P.support, ∀ i, m (.inr i) ≤ d) :
    ∃ p : (β → K) → (ι → Fin (d + 1)) → K, Def[K] p ∧
      ∀ c x, pol (p c) x = MvPolynomial.eval (Sum.elim c x) P := by
  classical
  have := Fintype.ofFinite β
  refine ⟨fun c ν => ∑ m ∈ P.support, if ∀ i, m (.inr i) = ν i then
    P.coeff m * ∏ b, c b ^ m (.inl b) else 0, ?_, fun c x => ?_⟩
  · refine .pi fun ν => def_finset_sum _ fun m => ?_
    by_cases h : ∀ i, m (.inr i) = ν i
    · simp only [h, implies_true, ite_true]
      fun_prop
    · simp only [h, ite_false]
      fun_prop
  · rw [MvPolynomial.eval_eq', pol]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.sum_eq_single fun i => ⟨m (.inr i), Nat.lt_succ_of_le (hd m hm i)⟩]
    · simp [Fintype.prod_sum_type, mul_assoc]
    · intro ν _ hν
      rw [ite_eq_right, zero_mul]
      exact fun h => hν (funext fun i => Fin.ext (h i).symm)
    · intro h
      exact (h (Finset.mem_univ _)).elim

/-- Every definable family of sets of tuples is described by comparisons of the values of
polynomials whose coefficients are definable functions of the parameter. -/
theorem exists_description {β ι : Type} [Finite β] [Fintype ι] [DecidableEq ι]
    {S : (β → K) → Set (ι → K)} (hS : Def[K] S) :
    ∃ (q d : ℕ) (P Q : Fin q → (β → K) → (ι → Fin (d + 1)) → K) (θ : Set (Fin q) → Prop),
      (∀ i, Def[K] (P i)) ∧ (∀ i, Def[K] (Q i)) ∧
      ∀ c x, x ∈ S c ↔ θ {i | v (pol (P i c) x) ≤ v (pol (Q i c) x)} := by
  obtain ⟨q, P, Q, θ, h⟩ := exists_mvPolynomial (S := {z : β ⊕ ι → K |
    (fun i => z (.inr i)) ∈ S fun b => z (.inl b)}) (by
      change Def[K] fun z : β ⊕ ι → K => (fun i => z (.inr i)) ∈ S fun b => z (.inl b)
      fun_prop)
  let deg (R : MvPolynomial (β ⊕ ι) K) : ℕ := R.support.sup fun m => Finset.univ.sup fun i =>
    m (.inr i)
  have hdeg (R : MvPolynomial (β ⊕ ι) K) : ∀ m ∈ R.support, ∀ i, m (.inr i) ≤ deg R :=
    fun m hm i => (Finset.le_sup (f := fun i => m (.inr i)) (Finset.mem_univ i)).trans
      (Finset.le_sup (f := fun m : β ⊕ ι →₀ ℕ => Finset.univ.sup fun i => m (.inr i)) hm)
  let d := Finset.univ.sup fun i => max (deg (P i)) (deg (Q i))
  have hd (i : Fin q) : max (deg (P i)) (deg (Q i)) ≤ d :=
    Finset.le_sup (f := fun i => max (deg (P i)) (deg (Q i))) (Finset.mem_univ i)
  choose p hp hp' using fun i => exists_pol_eq_eval (d := d) (P i) fun m hm j =>
    (hdeg _ m hm j).trans ((le_max_left _ _).trans (hd i))
  choose r hr hr' using fun i => exists_pol_eq_eval (d := d) (Q i) fun m hm j =>
    (hdeg _ m hm j).trans ((le_max_right _ _).trans (hd i))
  refine ⟨q, d, p, r, θ, hp, hr, fun c x => ?_⟩
  simp only [hp', hr']
  exact h (Sum.elim c x)

/-- The version of `exists_description` for families of subsets of `K`. -/
theorem exists_description₁ {β : Type} [Finite β] {S : (β → K) → Set K} (hS : Def[K] S) :
    ∃ (q d : ℕ) (P Q : Fin q → Fin (d + 1) → (β → K) → K) (θ : Set (Fin q) → Prop),
      (∀ i j, Def[K] (P i j)) ∧ (∀ i j, Def[K] (Q i j)) ∧ ∀ c x, x ∈ S c ↔
        θ {i | v (∑ j, P i j c * x ^ (j : ℕ)) ≤ v (∑ j, Q i j c * x ^ (j : ℕ))} := by
  obtain ⟨q, d, P, Q, θ, hP, hQ, h⟩ := exists_description (ι := Unit)
    (S := fun c => {y : Unit → K | y () ∈ S c}) (by fun_prop)
  let e : (Unit → Fin (d + 1)) ≃ Fin (d + 1) := Equiv.funUnique Unit _
  have he (p : (Unit → Fin (d + 1)) → K) (x : K) :
      pol p (fun _ => x) = ∑ j, p (fun _ => j) * x ^ (j : ℕ) := by
    rw [pol, ← e.sum_comp]
    refine Finset.sum_congr rfl fun ν _ => ?_
    simp [e]
  refine ⟨q, d, fun i j c => P i c fun _ => j, fun i j c => Q i c fun _ => j, θ, fun i j => ?_,
    fun i j => ?_, fun c x => ?_⟩
  · have := hP i
    fun_prop
  · have := hQ i
    fun_prop
  · simp only [← he]
    exact h c fun _ => x

end Description

end P0021
