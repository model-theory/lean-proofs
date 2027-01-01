module

public import Formalized.P0021.GermSort

/-!
# Germs depend only on residues

Let `K` be an algebraically closed valued field. We show that the quotient `K/O` and the value group
of `K` have the properties that are listed in `P0021.GermSort`. The main point is the statement on
germs, a version of Proposition 4.1 of the paper for families of sets.

Consider a definable family of subsets `A s` of `(K/O) ^ ι` and a point `y`, the class of `a`. By
quantifier elimination the condition that the class of `a + t` belongs to `A s` is a Boolean
combination of comparisons `v (P (a + t)) ≤ v (Q (a + t))`. Since `A s` is a union of cosets, we may
replace these values by the Gauss norms of the polynomials `P (a + t + Y)` and `Q (a + t + Y)`
(`P0021.exists_unit_v_pol_eq`). If `t` is close to the valuation ring, then the passage from
`P (a + Y)` to `P (a + t + Y)` changes the norm only a little, for all polynomials (`P0021.IsMild`).
So for small `t` the comparison depends only on the comparison of the norms for `t = 0` and, if they
are equal, on the residues of the quotients of the coefficients (`P0021.exists_forall_isMild_iff`).

For the value group we multiply `a` by elements `t` whose value is close to `1`, instead of adding
them.
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language TauCeti

universe u

namespace P0021

variable {K : Type u} [Field K] [ValuedField K]

/-! ### Mild maps -/

section Mild

variable {E : Type*} [Fintype E]

/-- A linear map on families of coefficients is mild with the factor `σ` if it changes the norm at
most by the factor `σ`, in both directions. -/
structure IsMild (σ : Γ K) (f : (E → K) → E → K) : Prop where
  sub : ∀ c c', f (c - c') = f c - f c'
  smul : ∀ (a : K) c, f (a • c) = a • f c
  le : ∀ c, nrm (f c) ≤ nrm c * σ
  ge : ∀ c, nrm c ≤ nrm (f c) * σ

/-- The residues of the quotients of the coefficients. -/
noncomputable def quot (c : E → K) (e : E × E) : k K := rs (c e.1 / c e.2)

open Classical in
/-- The places of the coefficients with the largest value. -/
noncomputable def lead (c : E → K) (e : E) : k K :=
  if c e ≠ 0 ∧ ∀ e', v (c e') ≤ v (c e) then 1 else 0

theorem eq_zero_iff_of_lead {p p' : E → K} (h : lead p = lead p') : p = 0 ↔ p' = 0 := by
  have key {p p' : E → K} (h : lead p = lead p') (hp : p' = 0) : p = 0 := by
    by_contra hp₀
    have : Nonempty E := by
      obtain ⟨e, -⟩ := Function.ne_iff.1 hp₀
      exact ⟨e⟩
    obtain ⟨e, he⟩ := exists_v_eq_nrm p
    have h₁ : lead p e = 1 := ite_eq_left ⟨fun h₂ => hp₀ (nrm_eq_zero_iff.1 (by
      rw [← he, h₂, map_zero])), fun e' => he ▸ v_le_nrm p e'⟩
    have h₂ : lead p' e = 0 := ite_eq_right fun h₃ => h₃.1 (by rw [hp]; rfl)
    rw [h, h₂] at h₁
    exact zero_ne_one h₁
  exact ⟨key h.symm, key h⟩

/-- If two families have the same residues of quotients and the same places of the largest
coefficients, then after division by suitable constants they differ only by elements of the maximal
ideal. -/
theorem exists_scale {p p' : E → K} (hq : quot p = quot p') (hl : lead p = lead p') (hp : p ≠ 0) :
    ∃ c c' : K, c ≠ 0 ∧ c' ≠ 0 ∧ v c = nrm p ∧ v c' = nrm p' ∧
      nrm (c⁻¹ • p - c'⁻¹ • p') < 1 := by
  have : Nonempty E := by
    obtain ⟨e, -⟩ := Function.ne_iff.1 hp
    exact ⟨e⟩
  obtain ⟨e, he⟩ := exists_v_eq_nrm p
  have h₁ : lead p e = 1 := ite_eq_left ⟨fun h₂ => hp (nrm_eq_zero_iff.1 (by
    rw [← he, h₂, map_zero])), fun e' => he ▸ v_le_nrm p e'⟩
  have h₂ : p' e ≠ 0 ∧ ∀ e', v (p' e') ≤ v (p' e) := by
    by_contra h₃
    have h₄ : lead p' e = 0 := ite_eq_right h₃
    rw [← hl, h₁] at h₄
    exact one_ne_zero h₄
  have h₀ : p e ≠ 0 := fun h₃ => hp (nrm_eq_zero_iff.1 (by rw [← he, h₃, map_zero]))
  have he' : v (p' e) = nrm p' := le_antisymm (v_le_nrm p' e) (nrm_le_iff.2 h₂.2)
  refine ⟨p e, p' e, h₀, h₂.1, he, he', (nrm_lt_iff one_ne_zero).2 fun e' => ?_⟩
  have key {p : E → K} (h : ∀ e', v (p e') ≤ v (p e)) : v (p e' / p e) ≤ 1 := by
    rw [map_div₀]
    exact div_le_one_of_le₀ (h e') zero_le
  have h₃ := (rs_eq_rs (key fun e' => he ▸ v_le_nrm p e') (key h₂.2)).1 (congrFun hq (e', e))
  simpa [div_eq_inv_mul] using h₃

/-- If two families are equal up to constants and up to the maximal ideal, then a mild map with a
factor close to `1` changes their norms by the same factor. -/
theorem nrm_mul_eq_of_isMild {σ : Γ K} (hσ : 1 ≤ σ) {f : (E → K) → E → K} (hf : IsMild σ f)
    {p p' : E → K} {c c' : K} (hc : c ≠ 0) (hc' : c' ≠ 0) (hp : v c = nrm p)
    (h : nrm (c⁻¹ • p - c'⁻¹ • p') * σ * σ < 1) : nrm (f p) * v c' = nrm (f p') * v c := by
  have hσ₀ : 0 < σ := zero_lt_one.trans_le hσ
  have h₁ : nrm (f (c⁻¹ • p) - f (c'⁻¹ • p')) < nrm (f (c⁻¹ • p)) := by
    have h₂ : 1 ≤ nrm (f (c⁻¹ • p)) * σ := by
      refine le_of_eq_of_le ?_ (hf.ge _)
      rw [nrm_smul, map_inv₀, ← hp, inv_mul_cancel₀ (v_ne_zero hc)]
    rw [← hf.sub]
    refine (hf.le _).trans_lt ?_
    by_contra! h₃
    exact (h₂.trans (mul_le_mul_left h₃ σ)).not_gt h
  have h₂ := nrm_eq_of_sub_lt h₁
  rw [hf.smul, hf.smul, nrm_smul, nrm_smul, map_inv₀, map_inv₀] at h₂
  have hc₁ := v_ne_zero hc
  have hc₂ := v_ne_zero hc'
  field_simp at h₂
  rw [mul_comm]
  exact h₂.symm

variable [IsAlgClosed K]

/-- For finitely many `θ < 1` there is a `σ > 1` such that `θ * σ * σ < 1` for all of them. -/
theorem exists_mul_sq_lt_one {s : Set (Γ K)} (hs : s.Finite) (h : ∀ θ ∈ s, θ < 1) :
    ∃ σ : Γ K, 1 < σ ∧ ∀ θ ∈ s, θ * σ * σ < 1 := by
  obtain ⟨θ₀, hθ₀, h₀⟩ := exists_lt_forall_le hs (one_ne_zero (α := Γ K))
  obtain ⟨δ, hδ, hδ'⟩ := exists_between_Γ hθ₀
  obtain ⟨x, rfl⟩ := v_surjective δ
  have hx : x ≠ 0 := fun hx => by
    rw [hx, map_zero] at hδ
    exact not_lt_zero hδ
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq x⁻¹ two_pos
  have hy' : v y * v y = (v x)⁻¹ := by rw [← map_mul, ← map_inv₀, ← sq, hy]
  refine ⟨v y, lt_of_not_ge fun h₁ => ?_, fun θ hθ => ?_⟩
  · have h₂ : v y * v y ≤ 1 := mul_le_one h₁ h₁
    rw [hy', inv_le_one₀ (v_pos hx)] at h₂
    exact h₂.not_gt hδ'
  · rw [mul_assoc, hy', ← div_eq_mul_inv, div_lt_one₀ (v_pos hx)]
    exact (h₀ θ hθ (h θ hθ)).trans_lt hδ

/-- The data of two pairs of families that determine the comparison of the norms of their images
under all mild maps with a factor close to `1`. -/
def SameData (p q p' q' : E → K) : Prop :=
  (quot p = quot p' ∧ lead p = lead p') ∧ (quot q = quot q' ∧ lead q = lead q') ∧
    (nrm p < nrm q ↔ nrm p' < nrm q') ∧ (nrm q < nrm p ↔ nrm q' < nrm p')

/-- If two pairs of families have the same data, then for all mild maps with a factor close to `1`
the comparisons of the norms of the images have the same truth value. -/
theorem exists_forall_isMild_iff {p q p' q' : E → K} (h : SameData p q p' q') :
    ∃ σ₀ : Γ K, 1 < σ₀ ∧ ∀ σ, 1 ≤ σ → σ ≤ σ₀ → ∀ f : (E → K) → E → K, IsMild σ f →
      (nrm (f p) ≤ nrm (f q) ↔ nrm (f p') ≤ nrm (f q')) := by
  obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅, h₆⟩ := h
  -- the case that the norms are different
  have key {p q : E → K} (h : nrm p < nrm q) : ∃ σ₀ : Γ K, 1 < σ₀ ∧ ∀ σ, 1 ≤ σ → σ ≤ σ₀ →
      ∀ f : (E → K) → E → K, IsMild σ f → nrm (f p) < nrm (f q) := by
    have hq : 0 < nrm q := zero_le.trans_lt h
    obtain ⟨σ₀, hσ₀, h'⟩ := exists_mul_sq_lt_one (finite_singleton (nrm p / nrm q)) (by
      rintro _ rfl
      exact (div_lt_one₀ hq).2 h)
    refine ⟨σ₀, hσ₀, fun σ hσ hσ' f hf => ?_⟩
    have hσ₁ : 0 < σ := zero_lt_one.trans_le hσ
    have h₁ : nrm p * σ * σ < nrm q := by
      have h₂ := h' _ rfl
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_one₀ hq] at h₂
      exact lt_of_le_of_lt (by gcongr) h₂
    by_contra! h₂
    refine h₁.not_ge ((hf.ge q).trans ?_)
    gcongr
    exact h₂.trans (hf.le p)
  rcases lt_trichotomy (nrm p) (nrm q) with hpq | hpq | hpq
  · obtain ⟨σ₀, hσ₀, h⟩ := key hpq
    obtain ⟨σ₁, hσ₁, h'⟩ := key (h₅.1 hpq)
    exact ⟨min σ₀ σ₁, lt_min hσ₀ hσ₁, fun σ hσ hσ' f hf =>
      iff_of_true (h σ hσ (hσ'.trans (min_le_left _ _)) f hf).le
        (h' σ hσ (hσ'.trans (min_le_right _ _)) f hf).le⟩
  · have hpq' : nrm p' = nrm q' :=
      le_antisymm (not_lt.1 (h₆.not.1 hpq.not_gt)) (not_lt.1 (h₅.not.1 hpq.not_lt))
    by_cases hp : p = 0
    · -- all four families are zero
      have hq : q = 0 := nrm_eq_zero_iff.1 (hpq ▸ nrm_eq_zero_iff.2 hp)
      have hp' := (eq_zero_iff_of_lead h₂).1 hp
      have hq' := (eq_zero_iff_of_lead h₄).1 hq
      obtain ⟨σ₀, hσ₀⟩ := exists_one_lt (K := K)
      exact ⟨σ₀, hσ₀, fun σ _ _ f _ => by rw [hp, hq, hp', hq']⟩
    have hq : q ≠ 0 := fun hq => hp (nrm_eq_zero_iff.1 (hpq ▸ nrm_eq_zero_iff.2 hq))
    obtain ⟨c, c', hc, hc', hcp, hcp', hlt⟩ := exists_scale h₁ h₂ hp
    obtain ⟨e, e', he, he', heq, heq', hlt'⟩ := exists_scale h₃ h₄ hq
    obtain ⟨σ₀, hσ₀, h⟩ := exists_mul_sq_lt_one
      (s := {nrm (c⁻¹ • p - c'⁻¹ • p'), nrm (e⁻¹ • q - e'⁻¹ • q')}) (toFinite _) (by
        rintro _ (rfl | rfl)
        · exact hlt
        · exact hlt')
    refine ⟨σ₀, hσ₀, fun σ hσ hσ' f hf => ?_⟩
    have h₇ := nrm_mul_eq_of_isMild hσ hf hc hc' hcp
      (lt_of_le_of_lt (by gcongr) (h _ (mem_insert _ _)))
    have h₈ := nrm_mul_eq_of_isMild hσ hf he he' heq
      (lt_of_le_of_lt (by gcongr) (h _ (mem_insert_of_mem _ rfl)))
    rw [heq, heq', ← hpq, ← hpq', ← hcp, ← hcp'] at h₈
    rw [← mul_le_mul_iff_left₀ (v_pos hc'), h₇, h₈, mul_le_mul_iff_left₀ (v_pos hc)]
  · obtain ⟨σ₀, hσ₀, h⟩ := key hpq
    obtain ⟨σ₁, hσ₁, h'⟩ := key (h₆.1 hpq)
    exact ⟨min σ₀ σ₁, lt_min hσ₀ hσ₁, fun σ hσ hσ' f hf =>
      iff_of_false (h σ hσ (hσ'.trans (min_le_left _ _)) f hf).not_ge
        (h' σ hσ (hσ'.trans (min_le_right _ _)) f hf).not_ge⟩

/-- A root of an element of the value group that is larger than `1`. -/
theorem exists_pow_le {σ : Γ K} (hσ : 1 < σ) (n : ℕ) : ∃ ρ : Γ K, 1 < ρ ∧ ρ ^ n ≤ σ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨σ, hσ, by simpa using hσ.le⟩
  obtain ⟨x, rfl⟩ := v_surjective σ
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq x hn
  refine ⟨v y, lt_of_not_ge fun h => ?_, by rw [← map_pow, hy]⟩
  rw [← hy, map_pow] at hσ
  exact (pow_le_one₀ zero_le h).not_gt hσ

end Mild

/-! ### The data as points of a power of the residue field -/

section Data

variable [IsAlgClosed K] {X : Type*} [PlotSpace valLang K X] {E : Type} [Fintype E]

omit [IsAlgClosed K] in
@[fun_prop]
theorem def_nrm {f : X → E → K} (hf : Def[K] f) : Def[K] fun x => nrm (f x) :=
  def_Γ_sup _ fun e => by fun_prop

open Classical in
/-- The data of a pair of families of coefficients as a point of a power of the residue field. -/
noncomputable def pairData (p q : E → K) : (E × E ⊕ E) ⊕ (E × E ⊕ E) ⊕ Bool → k K :=
  Sum.elim (Sum.elim (quot p) (lead p)) (Sum.elim (Sum.elim (quot q) (lead q)) fun b =>
    bif b then (if nrm p < nrm q then 1 else 0) else if nrm q < nrm p then 1 else 0)

omit [IsAlgClosed K] in
theorem sameData_of_pairData_eq {p q p' q' : E → K} (h : pairData p q = pairData p' q') :
    SameData p q p' q' := by
  have key {P Q : Prop} [Decidable P] [Decidable Q]
      (h : (if P then (1 : k K) else 0) = if Q then 1 else 0) : P ↔ Q := by
    by_cases hP : P <;> by_cases hQ : Q <;> simp_all
  refine ⟨⟨funext fun e => congrFun h (.inl (.inl e)), funext fun e => congrFun h (.inl (.inr e))⟩,
    ⟨funext fun e => congrFun h (.inr (.inl (.inl e))),
      funext fun e => congrFun h (.inr (.inl (.inr e)))⟩,
    key (congrFun h (.inr (.inr true))), key (congrFun h (.inr (.inr false)))⟩

omit [IsAlgClosed K] in
@[fun_prop]
theorem def_pairData {f g : X → E → K} (hf : Def[K] f) (hg : Def[K] g) :
    Def[K] fun x => pairData (f x) (g x) := by
  classical
  have hl {f : X → E → K} (hf : Def[K] f) (e : E) : Def[K] fun x => lead (f x) e := by
    unfold lead
    fun_prop
  have hq {f : X → E → K} (hf : Def[K] f) (e : E × E) : Def[K] fun x => quot (f x) e := by
    unfold quot
    fun_prop
  refine .pi ?_
  rintro ((e | e) | (e | e) | b)
  · exact hq hf e
  · exact hl hf e
  · exact hq hg e
  · exact hl hg e
  · cases b
    · change Def[K] fun x => if nrm (g x) < nrm (f x) then (1 : k K) else 0
      fun_prop
    · change Def[K] fun x => if nrm (f x) < nrm (g x) then (1 : k K) else 0
      fun_prop

end Data

/-! ### Shifting and scaling the variables of a polynomial -/

section Operators

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

/-- The coefficients of the polynomial `P (a + Y)`, where `c` are the coefficients of `P`. -/
def shift (a : ι → K) (c : (ι → Fin (d + 1)) → K) (μ : ι → Fin (d + 1)) : K :=
  ∑ ν, c ν * ∏ i, (((ν i : ℕ).choose (μ i) : ℕ) : K) * a i ^ ((ν i : ℕ) - μ i)

omit [ValuedField K] in
theorem pol_shift (a : ι → K) (c : (ι → Fin (d + 1)) → K) (y : ι → K) :
    pol (shift a c) y = pol c (a + y) := by
  have h₁ (x z : K) (n : Fin (d + 1)) : (x + z) ^ (n : ℕ) =
      ∑ m : Fin (d + 1), (((n : ℕ).choose m : ℕ) : K) * x ^ ((n : ℕ) - m) * z ^ (m : ℕ) := by
    rw [add_comm x z, add_pow, Fin.sum_univ_eq_sum_range
      (fun m => (((n : ℕ).choose m : ℕ) : K) * x ^ ((n : ℕ) - m) * z ^ m)]
    refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono n.2) (fun m hm => ?_) fun m _ => by
      ring
    have h₂ : (n : ℕ) < m := by
      simpa using (Finset.mem_sdiff.1 hm).2
    rw [Nat.choose_eq_zero_of_lt h₂]
    simp
  have h₂ (ν : ι → Fin (d + 1)) : ∏ i, (a + y) i ^ (ν i : ℕ) = ∑ μ : ι → Fin (d + 1),
      ∏ i, (((ν i : ℕ).choose (μ i) : ℕ) : K) * a i ^ ((ν i : ℕ) - μ i) * y i ^ (μ i : ℕ) := by
    simp only [Pi.add_apply, h₁]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  simp only [pol, h₂, shift, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ => ?_
  rw [mul_assoc, ← Finset.prod_mul_distrib]

/-- The coefficients of the polynomial `P (a * Y)`, where `c` are the coefficients of `P`. -/
def scale (a : ι → K) (c : (ι → Fin (d + 1)) → K) (ν : ι → Fin (d + 1)) : K :=
  c ν * ∏ i, a i ^ (ν i : ℕ)

section Definable

variable {X : Type*} [PlotSpace valLang K X]

@[fun_prop]
theorem def_pol {f : X → (ι → Fin (d + 1)) → K} {g : X → ι → K} (hf : Def[K] f) (hg : Def[K] g) :
    Def[K] fun x => pol (f x) (g x) := by
  unfold pol
  refine def_finset_sum _ fun ν => ?_
  have (i : ι) := def_pow (f := fun x => g x i) (by fun_prop) (ν i : ℕ)
  fun_prop

@[fun_prop]
theorem def_shift {f : X → ι → K} {g : X → (ι → Fin (d + 1)) → K} (hf : Def[K] f)
    (hg : Def[K] g) : Def[K] fun x => shift (f x) (g x) := by
  unfold shift
  refine .pi fun μ => def_finset_sum _ fun ν => ?_
  have (i : ι) := def_pow (f := fun x => f x i) (by fun_prop) ((ν i : ℕ) - μ i)
  fun_prop

omit [DecidableEq ι] in
@[fun_prop]
theorem def_scale {f : X → ι → K} {g : X → (ι → Fin (d + 1)) → K} (hf : Def[K] f)
    (hg : Def[K] g) : Def[K] fun x => scale (f x) (g x) := by
  unfold scale
  refine .pi fun ν => ?_
  have (i : ι) := def_pow (f := fun x => f x i) (by fun_prop) (ν i : ℕ)
  fun_prop

end Definable

omit [ValuedField K] in
theorem pol_scale (a : ι → K) (c : (ι → Fin (d + 1)) → K) (y : ι → K) :
    pol (scale a c) y = pol c (a * y) := by
  simp [pol, scale, mul_pow, Finset.prod_mul_distrib, mul_assoc]

variable [IsAlgClosed K]

/-- Two families of coefficients with the same values as polynomials have the same norm. -/
theorem nrm_eq_of_pol_eq {c c' : (ι → Fin (d + 1)) → K} (h : ∀ y, pol c y = pol c' y) :
    nrm c = nrm c' := by
  obtain ⟨u, -, hu⟩ := exists_unit_v_pol_eq ![c, c']
  have h₁ : v (pol c u) = nrm c := hu 0
  have h₂ : v (pol c' u) = nrm c' := hu 1
  rw [← h₁, ← h₂, h]

/-- The shift by elements of value at most `ρ` is mild. -/
theorem isMild_shift {ρ : Γ K} (hρ : 1 ≤ ρ) {t : ι → K} (ht : ∀ i, v (t i) ≤ ρ) :
    IsMild (ρ ^ (Fintype.card ι * d)) (shift (d := d) t) := by
  refine ⟨fun c c' => ?_, fun a c => ?_, fun c => ?_, fun c => ?_⟩
  · ext μ
    simp [shift, sub_mul, Finset.sum_sub_distrib]
  · ext μ
    simp [shift, Finset.mul_sum, mul_assoc]
  · obtain ⟨u, hu, hu'⟩ := exists_unit_v_pol_eq fun _ : Unit => shift t c
    rw [← hu' (), pol_shift]
    exact v_pol_le hρ c fun i => (v.map_add _ _).trans (max_le (ht i) ((hu i).trans_le hρ))
  · obtain ⟨u, hu, hu'⟩ := exists_unit_v_pol_eq fun _ : Unit => c
    have h₁ : u = t + (u - t) := by abel
    rw [← hu' (), h₁, ← pol_shift]
    exact v_pol_le hρ _ fun i => (v.map_sub _ _).trans (max_le ((hu i).trans_le hρ) (ht i))

/-- The multiplication of the variables by elements whose values are between `ρ⁻¹` and `ρ` is
mild. -/
theorem isMild_scale {ρ : Γ K} (hρ : 1 ≤ ρ) {t : ι → K} (ht : ∀ i, v (t i) ≤ ρ)
    (ht' : ∀ i, v (t i)⁻¹ ≤ ρ) (h₀ : ∀ i, t i ≠ 0) :
    IsMild (ρ ^ (Fintype.card ι * d)) (scale (d := d) t) := by
  refine ⟨fun c c' => ?_, fun a c => ?_, fun c => ?_, fun c => ?_⟩
  · ext μ
    simp [scale, sub_mul]
  · ext μ
    simp [scale, mul_assoc]
  · obtain ⟨u, hu, hu'⟩ := exists_unit_v_pol_eq fun _ : Unit => scale t c
    rw [← hu' (), pol_scale]
    refine v_pol_le hρ c fun i => ?_
    rw [Pi.mul_apply, map_mul, hu i, mul_one]
    exact ht i
  · obtain ⟨u, hu, hu'⟩ := exists_unit_v_pol_eq fun _ : Unit => c
    have h₁ : u = t * (t⁻¹ * u) := by
      ext i
      simp [h₀ i]
    rw [← hu' (), h₁, ← pol_scale]
    refine v_pol_le hρ _ fun i => ?_
    rw [Pi.mul_apply, map_mul, hu i, mul_one]
    exact ht' i

/-- The statement on germs for a sort `S` whose neighbourhoods are described by a family of
operators on the coefficients of polynomials. -/
theorem exists_germ_of_op {S : Type*} [PlotSpace valLang K S] [IsSort valLang K S]
    {Near : Γ K → S → S → Prop} {param : K → S} (hparam : Def[K] param)
    (op : ∀ d : ℕ, (ι → K) → ((ι → Fin (d + 1)) → K) → (ι → Fin (d + 1)) → K)
    (hop : ∀ d, Def[K] fun p : (ι → K) × ((ι → Fin (d + 1)) → K) => op d p.1 p.2)
    (hdesc : ∀ (κ : Type) [Finite κ] (d : ℕ) (c : κ → (ι → Fin (d + 1)) → K) (a : ι → K),
      ∃ b : ι → K, (∀ i, param (b i) = param (a i)) ∧ ∀ j, v (pol (c j) b) = nrm (op d a (c j)))
    (hnear : ∀ (d : ℕ) (a : ι → K) (y : ι → S) (ρ : Γ K), 1 < ρ →
      (∀ i, Near ρ (param (a i)) (y i)) → ∃ (b : ι → K) (f : ((ι → Fin (d + 1)) → K) →
        (ι → Fin (d + 1)) → K), (∀ i, param (b i) = y i) ∧
        IsMild (ρ ^ (Fintype.card ι * d)) f ∧ ∀ c, nrm (op d b c) = nrm (f (op d a c)))
    {l : ℕ} {A : (Fin l → K) → Set (ι → S)} (hA : Def[K] A) :
    ∃ (r : ℕ) (z : (ι → K) → (Fin l → K) → Fin r → k K),
      (Def[K] fun p : (ι → K) × (Fin l → K) => z p.1 p.2) ∧
      ∀ a s s', z a s = z a s' → ∃ ρ, 1 < ρ ∧ ∀ y, (∀ i, Near ρ (param (a i)) (y i)) →
        (y ∈ A s ↔ y ∈ A s') := by
  obtain ⟨q, d, P, Q, θ, hP, hQ, h⟩ := exists_description
    (S := fun s => {x : ι → K | (fun i => param (x i)) ∈ A s}) (by fun_prop)
  -- the condition in terms of norms
  have h₁ (a : ι → K) (s : Fin l → K) : (fun i => param (a i)) ∈ A s ↔
      θ {i | nrm (op d a (P i s)) ≤ nrm (op d a (Q i s))} := by
    obtain ⟨b, hb, hb'⟩ := hdesc (Fin q ⊕ Fin q) d (Sum.elim (fun i => P i s) fun i => Q i s) a
    rw [← funext hb]
    refine (h s b).trans (iff_of_eq (congrArg θ (Set.ext fun i => ?_)))
    have h₂ := hb' (.inl i)
    have h₃ := hb' (.inr i)
    simp only [Sum.elim_inl, Sum.elim_inr] at h₂ h₃
    rw [mem_ofPred_eq, mem_ofPred_eq, h₂, h₃]
  let E := ι → Fin (d + 1)
  let J := Fin q × ((E × E ⊕ E) ⊕ (E × E ⊕ E) ⊕ Bool)
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  refine ⟨Fintype.card J, fun a s j =>
    pairData (op d a (P (e j).1 s)) (op d a (Q (e j).1 s)) (e j).2,
    .pi fun j => ?_, fun a s s' hz => ?_⟩
  · have hP' := hP (e j).1
    have hQ' := hQ (e j).1
    have hP'' : Def[K] fun p : (ι → K) × (Fin l → K) => op d p.1 (P (e j).1 p.2) :=
      (hop d).comp (g := fun p : (ι → K) × (Fin l → K) => (p.1, P (e j).1 p.2)) (by fun_prop)
    have hQ'' : Def[K] fun p : (ι → K) × (Fin l → K) => op d p.1 (Q (e j).1 p.2) :=
      (hop d).comp (g := fun p : (ι → K) × (Fin l → K) => (p.1, Q (e j).1 p.2)) (by fun_prop)
    fun_prop
  · have hdata (i : Fin q) : SameData (op d a (P i s)) (op d a (Q i s)) (op d a (P i s'))
        (op d a (Q i s')) := by
      refine sameData_of_pairData_eq (funext fun j => ?_)
      simpa using congrFun hz (e.symm (i, j))
    choose σ hσ hσ' using fun i => exists_forall_isMild_iff (hdata i)
    obtain ⟨σ₀, hσ₀, h₀⟩ := exists_one_lt_forall_le (finite_range σ) (by
      rintro _ ⟨i, rfl⟩
      exact hσ i)
    obtain ⟨ρ, hρ, hρ'⟩ := exists_pow_le hσ₀ (Fintype.card ι * d)
    refine ⟨ρ, hρ, fun y hy => ?_⟩
    obtain ⟨b, f, hb, hf, hbf⟩ := hnear d a y ρ hρ hy
    rw [← funext hb, h₁, h₁]
    refine iff_of_eq (congrArg θ (Set.ext fun i => ?_))
    rw [mem_ofPred_eq, mem_ofPred_eq, hbf, hbf, hbf, hbf]
    exact hσ' i _ (one_le_pow₀ hρ.le) (hρ'.trans (h₀ _ (mem_range_self i))) f hf

end Operators

/-! ### The quotient `K/O` -/

section Instances

variable [IsAlgClosed K]

/-- A ball of a radius larger than `1` contains infinitely many cosets of the valuation ring. -/
theorem infinite_ball_D (x : K) {ρ : Γ K} (hρ : 1 < ρ) :
    (mkD '' {y : K | v (y - x) < ρ}).Infinite := by
  choose y hy using fun γ : Γ K => v_surjective γ
  have hinj : InjOn (fun γ => mkD (y γ + x)) (Ioo 1 ρ) := fun γ hγ γ' hγ' h => by
    have h₁ : v ((y γ' + x) - (y γ + x)) < v ((y γ + x) - x) := by
      rw [add_sub_cancel_right (y γ), hy]
      exact (mkD_eq_mkD.1 h.symm).trans_lt hγ.1
    have h₂ := v_sub_eq_of_lt h₁
    rw [add_sub_cancel_right, add_sub_cancel_right, hy, hy] at h₂
    exact h₂.symm
  refine ((Ioo_infinite hρ).image hinj).mono ?_
  rintro _ ⟨γ, hγ, rfl⟩
  exact ⟨y γ + x, by simpa [hy] using hγ.2, rfl⟩

instance : UniformlyFinite K (D K) := by
  refine ⟨fun {l A} hA => ?_⟩
  obtain ⟨N, hN⟩ := exists_ball_D hA
  refine ⟨N, fun c => (hN c).symm.imp_left ?_⟩
  rintro ⟨x, ρ, hρ, h⟩
  refine (infinite_ball_D x hρ).mono ?_
  rintro _ ⟨y, hy, rfl⟩
  exact h y hy

/-- The class of `b` belongs to the ball of radius `ρ` around the class of `a`. -/
def NearD (ρ : Γ K) (x y : D K) : Prop := ∃ a b : K, mkD a = x ∧ mkD b = y ∧ v (b - a) ≤ ρ

omit [IsAlgClosed K] in
theorem nearD_mkD {ρ : Γ K} (hρ : 1 < ρ) {a b : K} : NearD ρ (mkD a) (mkD b) ↔ v (b - a) ≤ ρ := by
  refine ⟨?_, fun h => ⟨a, b, rfl, rfl, h⟩⟩
  rintro ⟨a', b', ha, hb, h⟩
  have h₁ : b - a = (b' - a') + ((a' - a) - (b' - b)) := by ring
  rw [h₁]
  exact (v.map_add _ _).trans (max_le h ((v.map_sub _ _).trans (max_le
    ((mkD_eq_mkD.1 ha).trans hρ.le) ((mkD_eq_mkD.1 hb).trans hρ.le))))

/-- The quotient `K/O` has small balls whose germs are described by residues. -/
noncomputable instance instGermSortD : GermSort K (D K) where
  Near := NearD
  def_near := by
    unfold NearD
    fun_prop
  near_refl {ρ x} hρ := by
    obtain ⟨a, rfl⟩ := mkD_surjective x
    exact ⟨a, a, rfl, rfl, by simp⟩
  near_mono := by
    rintro ρ ρ' _ _ - h ⟨a, b, rfl, rfl, h'⟩
    exact ⟨a, b, rfl, rfl, h'.trans h⟩
  exists_near_trans {ρ} hρ := by
    refine ⟨ρ, hρ, fun z x y hx hy => ?_⟩
    obtain ⟨c, rfl⟩ := mkD_surjective z
    obtain ⟨a, rfl⟩ := mkD_surjective x
    obtain ⟨b, rfl⟩ := mkD_surjective y
    rw [nearD_mkD hρ] at hx hy ⊢
    have h₁ : b - a = (b - c) - (a - c) := by ring
    rw [h₁]
    exact (v.map_sub _ _).trans (max_le hy hx)
  exists_not_near {x y} hxy := by
    obtain ⟨a, rfl⟩ := mkD_surjective x
    obtain ⟨b, rfl⟩ := mkD_surjective y
    obtain ⟨ρ, hρ, hρ'⟩ := exists_between_Γ (not_le.1 (mkD_eq_mkD.not.1 (Ne.symm hxy)))
    exact ⟨ρ, hρ, fun h => ((nearD_mkD hρ).1 h).not_gt hρ'⟩
  exists_infinite_near {A} hA hinf ρ hρ := by
    obtain ⟨N, hN⟩ := exists_ball_D (X := K) (S := fun _ => A) (by fun_prop (disch := assumption))
    obtain ⟨x, ρ', hρ', h⟩ := (hN 0).resolve_left fun h => hinf (finite_of_encard_le_coe h)
    refine ⟨mkD x, h x (by simpa using zero_lt_one.trans hρ'),
      (infinite_ball_D x (lt_min hρ hρ')).mono ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨h y (hy.trans_le (min_le_right _ _)),
      ⟨x, y, rfl, rfl, (hy.trans_le (min_le_left _ _)).le⟩⟩
  finite_of_cov := finite_of_cov_D
  param := mkD
  param_surjective := mkD_surjective
  def_param := def_mkD .id
  exists_germ {ι _ l A} hA := by
    classical
    have := Fintype.ofFinite ι
    refine exists_germ_of_op (def_mkD .id) (fun d => shift (d := d)) (fun d => ?_)
      (fun κ _ d c a => ?_) (fun d a y ρ hρ hy => ?_) hA
    · fun_prop
    · obtain ⟨u, hu, hu'⟩ := exists_unit_v_pol_eq fun j => shift a (c j)
      refine ⟨a + u, fun i => mkD_eq_mkD.2 ?_, fun j => ?_⟩
      · simpa using (hu i).le
      · rw [← hu' j, pol_shift]
    · choose b hb using fun i => mkD_surjective (y i)
      refine ⟨b, shift (b - a), hb, isMild_shift hρ.le fun i => ?_, fun c => ?_⟩
      · have h₁ := hy i
        rw [← hb i, nearD_mkD hρ] at h₁
        exact h₁
      · refine nrm_eq_of_pol_eq fun z => ?_
        rw [pol_shift, pol_shift, pol_shift]
        congr 1
        abel

/-! ### The value group -/

instance : UniformlyFinite K (Γ K) := by
  refine ⟨fun {l A} hA => ?_⟩
  obtain ⟨N, hN⟩ := exists_interval_Γ hA
  refine ⟨N, fun c => (hN c).symm.imp_left ?_⟩
  rintro ⟨γ, γ', hγ, h⟩
  exact (Icc_infinite hγ).mono h

/-- The quotient of `x` and `y` is between `ρ⁻¹` and `ρ`, or `x = y = 0`. -/
def NearΓ (ρ x y : Γ K) : Prop := x ≤ ρ * y ∧ y ≤ ρ * x

/-- The value group has small neighbourhoods whose germs are described by residues. -/
noncomputable instance instGermSortΓ : GermSort K (Γ K) where
  Near := NearΓ
  def_near := by
    unfold NearΓ
    fun_prop
  near_refl {ρ x} hρ := ⟨le_mul_of_one_le_left zero_le hρ.le, le_mul_of_one_le_left zero_le hρ.le⟩
  near_mono {ρ ρ' x y} _ h h' := ⟨h'.1.trans (by gcongr), h'.2.trans (by gcongr)⟩
  exists_near_trans {ρ} hρ := by
    obtain ⟨ρ', hρ', h⟩ := exists_pow_le hρ 2
    refine ⟨ρ', hρ', fun z x y hx hy => ⟨?_, ?_⟩⟩
    · calc x ≤ ρ' * z := hx.2
        _ ≤ ρ' * (ρ' * y) := by gcongr; exact hy.1
        _ = ρ' ^ 2 * y := by rw [sq, mul_assoc]
        _ ≤ ρ * y := by gcongr
    · calc y ≤ ρ' * z := hy.2
        _ ≤ ρ' * (ρ' * x) := by gcongr; exact hx.1
        _ = ρ' ^ 2 * x := by rw [sq, mul_assoc]
        _ ≤ ρ * x := by gcongr
  exists_not_near {x y} hxy := by
    have key {x y : Γ K} (h : x < y) : ∃ ρ : Γ K, 1 < ρ ∧ ¬ y ≤ ρ * x := by
      by_cases hx : x = 0
      · obtain ⟨ρ, hρ⟩ := exists_one_lt (K := K)
        exact ⟨ρ, hρ, by rw [hx, mul_zero, not_le]; exact hx ▸ h⟩
      · obtain ⟨δ, hδ, hδ'⟩ := exists_between_Γ h
        have hx' : 0 < x := pos_iff_ne_zero.2 hx
        refine ⟨δ / x, (one_lt_div₀ hx').2 hδ, ?_⟩
        rw [div_mul_cancel₀ _ hx, not_le]
        exact hδ'
    rcases lt_or_gt_of_ne hxy with h | h
    · obtain ⟨ρ, hρ, h'⟩ := key h
      exact ⟨ρ, hρ, fun h => h' h.2⟩
    · obtain ⟨ρ, hρ, h'⟩ := key h
      exact ⟨ρ, hρ, fun h => h' h.1⟩
  exists_infinite_near {A} hA hinf ρ hρ := by
    obtain ⟨N, hN⟩ := exists_interval_Γ (X := K) (S := fun _ => A)
      (by fun_prop (disch := assumption))
    obtain ⟨γ, γ', hγ, h⟩ := (hN 0).resolve_left fun h => hinf (finite_of_encard_le_coe h)
    obtain ⟨x, hx, hx'⟩ := exists_between_Γ hγ
    have hx₀ : 0 < x := zero_le.trans_lt hx
    have h₁ : x < min γ' (ρ * x) := lt_min hx' (lt_mul_of_one_lt_left hx₀ hρ)
    refine ⟨x, h ⟨hx.le, hx'.le⟩, (Icc_infinite h₁).mono ?_⟩
    rintro y ⟨hy, hy'⟩
    exact ⟨h ⟨hx.le.trans hy, hy'.trans (min_le_left _ _)⟩,
      hy.trans (le_mul_of_one_le_left zero_le hρ.le), hy'.trans (min_le_right _ _)⟩
  finite_of_cov := finite_of_cov_Γ
  param := v
  param_surjective := v_surjective
  def_param := def_v .id
  exists_germ {ι _ l A} hA := by
    classical
    have := Fintype.ofFinite ι
    refine exists_germ_of_op (def_v .id) (fun d => scale (d := d)) (fun d => ?_)
      (fun κ _ d c a => ?_) (fun d a y ρ hρ hy => ?_) hA
    · fun_prop
    · obtain ⟨u, hu, hu'⟩ := exists_unit_v_pol_eq fun j => scale a (c j)
      refine ⟨a * u, fun i => ?_, fun j => ?_⟩
      · rw [Pi.mul_apply, map_mul, hu i, mul_one]
      · rw [← hu' j, pol_scale]
    · choose b hb using fun i => v_surjective (y i)
      have h₀ (i : ι) : a i = 0 ↔ b i = 0 := by
        rw [← map_eq_zero v (a := a i), ← map_eq_zero v (a := b i), hb]
        constructor
        · intro h
          have := (hy i).2
          rwa [h, mul_zero, nonpos_iff_eq_zero] at this
        · intro h
          have := (hy i).1
          rwa [h, mul_zero, nonpos_iff_eq_zero] at this
      let t : ι → K := fun i => if a i = 0 then 1 else b i / a i
      have ht (i : ι) : b i = a i * t i := by
        by_cases h : a i = 0
        · simp [h, (h₀ i).1 h]
        · simp [t, h, mul_div_cancel₀]
      refine ⟨b, scale t, hb, isMild_scale hρ.le (fun i => ?_) (fun i => ?_) (fun i => ?_),
        fun c => ?_⟩
      · by_cases h : a i = 0
        · simpa [t, h] using hρ.le
        · simp only [t, h, ite_false, map_div₀, hb]
          exact (div_le_iff₀ (v_pos h)).2 (hy i).2
      · by_cases h : a i = 0
        · simpa [t, h] using hρ.le
        · simp only [t, h, ite_false, inv_div, map_div₀, hb]
          refine (div_le_iff₀ ?_).2 (hy i).1
          rw [← hb]
          exact v_pos ((h₀ i).not.1 h)
      · by_cases h : a i = 0
        · simp [t, h]
        · simp only [t, h, ite_false]
          exact div_ne_zero ((h₀ i).not.1 h) h
      · refine nrm_eq_of_pol_eq fun z => ?_
        rw [pol_scale, pol_scale, pol_scale]
        congr 1
        ext i
        simp only [Pi.mul_apply, ht i]
        ring

end Instances

end P0021
