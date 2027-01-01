module

public import Formalized.P0021.Radii

/-!
# Limits at the boundary of a ball

Let `K` be an algebraically closed field with a nontrivial valuation. This file contains the facts
on limits that are used for sorts that are covered by the residue field.

* `P0021.exists_isGLB`: every nonempty definable subset of the value group has a greatest lower
  bound.
* `P0021.exists_description₂`: the description of definable subsets of `K × K` by polynomials in two
  variables.
* `P0021.exists_forall_mem_ball`: a definable chain of closed balls whose radii are larger than `δ`
  and come close to `δ` has a common point.
* `P0021.exists_gen_mem`: a definable function from an open ball to the value group is bounded near
  the boundary of the ball.
* `P0021.genFilter`: the filter of all sets of tuples that contain almost all points of a polydisc
  close to the boundary. It contains every definable set or its complement
  (`P0021.mem_or_compl_mem_genFilter`).
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language TauCeti

universe u

namespace P0021

variable {K : Type u} [Field K] [ValuedField K] [IsAlgClosed K]

/-! ### Greatest lower bounds -/

/-- **Definable completeness of the value group.** Every nonempty definable subset of the value
group has a greatest lower bound. -/
theorem exists_isGLB {S : Set (Γ K)} (hS : DefSet[K] S) (hne : S.Nonempty) : ∃ δ, IsGLB S δ := by
  obtain ⟨N, hN⟩ := exists_thresholds (X := K) (S := fun _ => S) (by fun_prop (disch := assumption))
  obtain ⟨G, -, hG⟩ := hN 0
  -- the largest threshold that is a lower bound
  obtain ⟨δ, ⟨hδ, hδ'⟩, hmax⟩ := exists_max_image {g | g ∈ insert 0 (G : Set (Γ K)) ∧
    g ∈ lowerBounds S} id ((G.finite_toSet.insert 0).subset (sep_subset _ _))
      ⟨0, mem_insert _ _, fun _ _ => zero_le⟩
  refine ⟨δ, hδ', fun b hb => ?_⟩
  by_contra! hlt
  -- an element of `S` such that there is no threshold between `δ` and this element
  obtain ⟨s, hs, hsG⟩ : ∃ s ∈ S, ∀ g ∈ G, δ < g → s < g := by
    rcases {g | g ∈ G ∧ δ < g}.eq_empty_or_nonempty with h | h
    · obtain ⟨s, hs⟩ := hne
      exact ⟨s, hs, fun g hg hg' => (eq_empty_iff_forall_notMem.1 h g ⟨hg, hg'⟩).elim⟩
    · obtain ⟨g, ⟨hg, hg'⟩, hmin⟩ := exists_min_image _ id
        (G.finite_toSet.subset (sep_subset _ _)) h
      have h₁ : g ∉ lowerBounds S := fun h₁ =>
        (hmax g ⟨mem_insert_of_mem _ hg, h₁⟩).not_gt hg'
      simp only [lowerBounds, mem_ofPred_eq, not_forall, not_le] at h₁
      obtain ⟨s, hs, hs'⟩ := h₁
      exact ⟨s, hs, fun g' hg₁ hg₂ => hs'.trans_le (hmin g' ⟨hg₁, hg₂⟩)⟩
  have hδs : δ < s := hlt.trans_le (hb hs)
  obtain ⟨γ, hγ, hγ'⟩ := exists_between_Γ hlt
  have hγs : γ < s := hγ'.trans_le (hb hs)
  refine (hb ((hG s γ fun g hg => ?_).1 hs)).not_gt hγ'
  rcases le_or_gt g δ with h | h
  · exact ⟨iff_of_true (h.trans hδs.le) (h.trans hγ.le),
      iff_of_false (h.trans_lt hδs).not_ge (h.trans_lt hγ).not_ge⟩
  · have h₁ := hsG g hg h
    exact ⟨iff_of_false h₁.not_ge (hγs.trans h₁).not_ge, iff_of_true h₁.le (hγs.trans h₁).le⟩

/-! ### Subsets of the plane -/

/-- Every definable subset of `K × K` is described by comparisons of the values of polynomials in
two variables. -/
theorem exists_description₂ {H : Set (K × K)} (hH : DefSet[K] H) :
    ∃ (q d : ℕ) (P Q : Fin q → Fin (d + 1) → Fin (d + 1) → K) (θ : Set (Fin q) → Prop),
      ∀ x y, (x, y) ∈ H ↔
        θ {i | v (∑ l, (∑ j, P i j l * x ^ (j : ℕ)) * y ^ (l : ℕ)) ≤
          v (∑ l, (∑ j, Q i j l * x ^ (j : ℕ)) * y ^ (l : ℕ))} := by
  obtain ⟨q, d, P, Q, θ, -, -, h⟩ := exists_description (β := Empty) (ι := Fin 2)
    (S := fun _ => {z | (z 0, z 1) ∈ H}) (by fun_prop (disch := assumption))
  have key (c : (Fin 2 → Fin (d + 1)) → K) (x y : K) : pol c ![x, y] =
      ∑ l, (∑ j, c ![j, l] * x ^ (j : ℕ)) * y ^ (l : ℕ) := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type', pol,
      ← (finTwoArrowEquiv (Fin (d + 1))).symm.sum_comp]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [Fin.prod_univ_two, mul_assoc]
  refine ⟨q, d, fun i j l => P i default ![j, l], fun i j l => Q i default ![j, l], θ,
    fun x y => ?_⟩
  simp only [← key]
  exact h default ![x, y]

/-- The value of a polynomial in one variable at a generic point of the sphere of radius `γ`. -/
theorem exists_v_sum_eq_sup {κ : Type*} [Finite κ] {d : ℕ} (c : κ → Fin (d + 1) → K) (γ : Γ K) :
    ∃ x : K, v x = γ ∧ ∀ j, v (∑ i, c j i * x ^ (i : ℕ)) =
      Finset.univ.sup fun i => v (c j i) * γ ^ (i : ℕ) := by
  obtain ⟨a, rfl⟩ := v_surjective γ
  exact exists_v_sum_eq c a

/-! ### Chains of balls -/

/-- **Chains of balls.** Let `B γ`, for `γ > δ`, be a definable family of closed balls in `K`, where
`B γ` has the radius `γ`, such that `B γ` is contained in `B γ'` if `γ ≤ γ'`. Then the balls have a
common point. -/
theorem exists_forall_mem_ball {B : Γ K → Set K} (hB : Def[K] B) {δ : Γ K}
    (hne : ∀ γ, δ < γ → (B γ).Nonempty) (hmono : ∀ γ γ', δ < γ → γ ≤ γ' → B γ ⊆ B γ')
    (hsub : ∀ γ, δ < γ → ∀ x ∈ B γ, ∀ y ∈ B γ, v (x - y) ≤ γ)
    (hadd : ∀ γ, δ < γ → ∀ x ∈ B γ, ∀ t, v t ≤ γ → x + t ∈ B γ) : ∃ x, ∀ γ, δ < γ → x ∈ B γ := by
  classical
  by_contra! hcon
  obtain ⟨q, d, P, Q, θ, h⟩ := exists_description₂ (H := {p : K × K | p.1 ∈ B (v p.2)}) (by
    change Def[K] fun p : K × K => p.1 ∈ B (v p.2)
    fun_prop)
  -- the polynomials in `x`, and their roots
  let F : (Fin q ⊕ Fin q) × Fin (d + 1) → K → K := fun i x =>
    ∑ j, Sum.elim P Q i.1 j i.2 * x ^ (j : ℕ)
  have hF (i) : ∃ R : Set K, R.Finite ∧ ∀ x y, (∀ r ∈ R, v (x - r) = v (y - r)) →
      v (F i x) = v (F i y) := by
    let f : Polynomial K := ∑ j, Polynomial.C (Sum.elim P Q i.1 j i.2) * Polynomial.X ^ (j : ℕ)
    have hf (x : K) : f.eval x = F i x := by simp [f, F, Polynomial.eval_finsetSum]
    have h₁ (z : K) : v (f.eval z) = v f.leadingCoeff * (f.roots.map fun r => v (z - r)).prod :=
      ValuationSubring.valuation_eval₂_eq_prod (O K) (RingHom.id K) f z
    refine ⟨f.roots.toFinset, f.roots.toFinset.finite_toSet, fun x y hxy => ?_⟩
    rw [← hf, ← hf, h₁, h₁, Multiset.map_congr rfl fun r hr => hxy r (by simpa using hr)]
  choose R hR hR' using hF
  -- a ball that contains none of the roots
  obtain ⟨γ₁, hγ₁, hγ₁R⟩ : ∃ γ, δ < γ ∧ ∀ i, ∀ r ∈ R i, r ∉ B γ := by
    choose γ hγ hγ' using hcon
    obtain ⟨γ₀, hγ₀⟩ : ∃ γ, δ < γ := ⟨γ 0, hγ 0⟩
    obtain ⟨γ₁, hγ₁, hmin⟩ := exists_min_image (insert γ₀ (⋃ i, γ '' R i)) id
      ((finite_iUnion fun i => (hR i).image γ).insert γ₀) ⟨γ₀, mem_insert _ _⟩
    have hlt : δ < γ₁ := by
      rcases hγ₁ with rfl | h
      · exact hγ₀
      · obtain ⟨i, r, -, rfl⟩ := mem_iUnion.1 h
        exact hγ r
    refine ⟨γ₁, hlt, fun i r hr h => hγ' r (hmono γ₁ (γ r) hlt (hmin _ ?_) h)⟩
    exact mem_insert_of_mem _ (mem_iUnion.2 ⟨i, r, hr, rfl⟩)
  -- all points of this ball belong to the same balls
  have hsame (x y : K) (hx : x ∈ B γ₁) (hy : y ∈ B γ₁) (γ : Γ K) : x ∈ B γ ↔ y ∈ B γ := by
    have h₁ (i) : v (F i x) = v (F i y) := by
      refine hR' i x y fun r hr => ?_
      have h₂ : γ₁ < v (y - r) := by
        by_contra! h₂
        refine hγ₁R i r hr ?_
        have h₃ := hadd γ₁ hγ₁ y hy (r - y) (by rwa [v.map_sub_swap])
        rwa [add_sub_cancel] at h₃
      exact v_sub_eq_of_lt ((hsub γ₁ hγ₁ x hx y hy).trans_lt h₂)
    -- a generic point of value `γ`
    obtain ⟨z, rfl, hz⟩ := exists_v_sum_eq_sup (d := d) (fun (i : (Fin q ⊕ Fin q) × Bool) l =>
      F (i.1, l) (bif i.2 then x else y)) γ
    have h₂ (i : Fin q ⊕ Fin q) : v (∑ l, F (i, l) x * z ^ (l : ℕ)) =
        v (∑ l, F (i, l) y * z ^ (l : ℕ)) := by
      refine (hz (i, true)).trans (Eq.trans ?_ (hz (i, false)).symm)
      exact Finset.sup_congr rfl fun l _ => by rw [show v (F (i, l) (bif true then x else y)) =
        v (F (i, l) (bif false then x else y)) from h₁ (i, l)]
    refine (h x z).trans (Iff.trans ?_ (h y z).symm)
    refine iff_of_eq (congrArg θ (Set.ext fun i => ?_))
    exact iff_of_eq (congrArg₂ (· ≤ ·) (h₂ (.inl i)) (h₂ (.inr i)))
  -- but smaller balls are smaller
  obtain ⟨γ, hγ, hγ'⟩ := exists_between_Γ hγ₁
  obtain ⟨x, hx⟩ := hne γ hγ
  obtain ⟨t, ht⟩ := v_surjective γ₁
  have hx₁ := hmono γ γ₁ hγ hγ'.le hx
  have hx₂ := (hsame _ _ hx₁ (hadd γ₁ hγ₁ x hx₁ t ht.le) γ).1 hx
  have := hsub γ hγ _ hx₂ x hx
  rw [add_sub_cancel_left, ht] at this
  exact this.not_gt hγ'

/-! ### Boundedness -/

section Bounded

omit [IsAlgClosed K] in
private theorem mul_pow_le_aux {a b ρ₀ γ δ : Γ K} (hb : b ≠ 0) (hρ₀ : ρ₀ ≠ 0) (hγ : ρ₀ < γ)
    (hγ' : γ < 1) (k k' l n : ℕ) (hn : n ≠ 0) (hδ₁ : 1 ≤ δ) (hδ : a / (b * ρ₀ ^ k') < δ) :
    a * γ ^ k * δ ^ l < b * γ ^ k' * δ ^ (l + n) := by
  have hb' := pos_iff_ne_zero.2 hb
  have hρ₀' := pos_iff_ne_zero.2 hρ₀
  have hγ₀ : 0 < γ := hρ₀'.trans hγ
  have hδ₀ : 0 < δ := zero_lt_one.trans_le hδ₁
  have h₁ : a < b * ρ₀ ^ k' * δ := by
    rwa [div_lt_iff₀ (mul_pos hb' (pow_pos hρ₀' _)), mul_comm] at hδ
  calc a * γ ^ k * δ ^ l ≤ a * 1 * δ ^ l := by
        gcongr
        exact pow_le_one₀ zero_le hγ'.le
    _ = a * δ ^ l := by rw [mul_one]
    _ < b * ρ₀ ^ k' * δ * δ ^ l := mul_lt_mul_of_pos_right h₁ (pow_pos hδ₀ _)
    _ ≤ b * γ ^ k' * δ ^ n * δ ^ l := by
        gcongr
        exact le_self_pow₀ hδ₁ hn
    _ = b * γ ^ k' * δ ^ (l + n) := by rw [pow_add, mul_assoc, mul_comm (δ ^ n)]

/-- The comparison of two monomials in `γ` and `δ` has a constant truth value if `γ < 1` is close to
`1` and `δ` is large. -/
private theorem exists_monomial_const (a b : Γ K) (k l k' l' : ℕ) : ∃ (T : Prop) (ρ D : Γ K),
    ρ < 1 ∧ ∀ γ δ, ρ < γ → γ < 1 → D < δ → (a * γ ^ k * δ ^ l ≤ b * γ ^ k' * δ ^ l' ↔ T) := by
  by_cases ha : a = 0
  · exact ⟨True, 0, 0, zero_lt_one, fun γ δ _ _ _ => by simp [ha]⟩
  have ha' := pos_iff_ne_zero.2 ha
  by_cases hb : b = 0
  · refine ⟨False, 0, 0, zero_lt_one, fun γ δ hγ _ hδ => ?_⟩
    rw [hb, zero_mul, zero_mul, iff_false, not_le]
    exact mul_pos (mul_pos ha' (pow_pos hγ _)) (pow_pos hδ _)
  have hb' := pos_iff_ne_zero.2 hb
  obtain ⟨ρ₀, hρ₀, hρ₁⟩ := exists_between_Γ (zero_lt_one (α := Γ K))
  rcases lt_trichotomy l l' with hl | rfl | hl
  · obtain ⟨n, hn, rfl⟩ : ∃ n, n ≠ 0 ∧ l' = l + n := ⟨l' - l, by omega, by omega⟩
    refine ⟨True, ρ₀, max 1 (a / (b * ρ₀ ^ k')), hρ₁, fun γ δ hγ hγ' hδ => iff_of_true ?_ trivial⟩
    exact (mul_pow_le_aux hb hρ₀.ne' hγ hγ' k k' l n hn ((le_max_left _ _).trans hδ.le)
      ((le_max_right _ _).trans_lt hδ)).le
  · -- the powers of `δ` cancel
    have key {γ δ : Γ K} (hδ : 0 < δ) : a * γ ^ k * δ ^ l ≤ b * γ ^ k' * δ ^ l ↔
        a * γ ^ k ≤ b * γ ^ k' := mul_le_mul_iff_left₀ (pow_pos hδ l)
    -- if `c < d`, then `c < d * γ ^ n` for `γ` close to `1`
    have hroot {c d : Γ K} (hc : c ≠ 0) (hcd : c < d) (n : ℕ) :
        ∃ ρ : Γ K, ρ < 1 ∧ ∀ γ, ρ < γ → c < d * γ ^ n := by
      have hd : 0 < d := zero_le.trans_lt hcd
      obtain ⟨σ, hσ, hσ'⟩ := exists_between_Γ ((one_lt_div₀ (pos_iff_ne_zero.2 hc)).2 hcd)
      obtain ⟨τ, hτ, hτ'⟩ := exists_pow_le hσ n
      have hτ₀ := zero_lt_one.trans hτ
      refine ⟨τ⁻¹, inv_lt_one_of_one_lt₀ hτ, fun γ hγ => ?_⟩
      have h₁ : c * τ ^ n < d := by
        rw [lt_div_iff₀ (pos_iff_ne_zero.2 hc), mul_comm] at hσ'
        exact lt_of_le_of_lt (by gcongr) hσ'
      have h₂ : 1 ≤ γ ^ n * τ ^ n := by
        rw [← mul_pow]
        refine one_le_pow₀ ?_
        rw [← inv_mul_cancel₀ hτ₀.ne']
        gcongr
      calc c = c * 1 := (mul_one c).symm
        _ ≤ c * (γ ^ n * τ ^ n) := by gcongr
        _ = c * τ ^ n * γ ^ n := by rw [mul_comm (γ ^ n), mul_assoc]
        _ < d * γ ^ n := by
          refine mul_lt_mul_of_pos_right h₁ (pow_pos ?_ n)
          exact (inv_pos.2 hτ₀).trans hγ
    rcases lt_trichotomy a b with hab | rfl | hab
    · obtain ⟨ρ, hρ, h⟩ := hroot ha hab k'
      refine ⟨True, ρ, 0, hρ, fun γ δ hγ hγ' hδ => (key hδ).trans (iff_of_true ?_ trivial)⟩
      exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hγ'.le)).trans (h γ hγ).le
    · refine ⟨k' ≤ k, 0, 0, zero_lt_one, fun γ δ hγ hγ' hδ => (key hδ).trans ?_⟩
      rw [mul_le_mul_iff_right₀ ha', pow_le_pow_iff_right_of_lt_one₀ hγ hγ']
    · obtain ⟨ρ, hρ, h⟩ := hroot hb hab k
      refine ⟨False, ρ, 0, hρ, fun γ δ hγ hγ' hδ => (key hδ).trans (iff_of_false ?_ id)⟩
      rw [not_le]
      exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hγ'.le)).trans_lt (h γ hγ)
  · obtain ⟨n, hn, rfl⟩ : ∃ n, n ≠ 0 ∧ l = l' + n := ⟨l - l', by omega, by omega⟩
    refine ⟨False, ρ₀, max 1 (b / (a * ρ₀ ^ k)), hρ₁, fun γ δ hγ hγ' hδ => iff_of_false ?_ id⟩
    rw [not_le]
    exact mul_pow_le_aux ha hρ₀.ne' hγ hγ' k' k l' n hn ((le_max_left _ _).trans hδ.le)
      ((le_max_right _ _).trans_lt hδ)

/-- **Boundedness near the boundary.** Let `C x`, for `x` in `K`, be a definable family of nonempty
upward closed subsets of the value group. Then there is an element `γ` of the value group that
belongs to `C x` for all `x` in the open ball of radius `1` around `a` that are close to the
boundary of the ball. -/
theorem exists_gen_mem {C : K → Set (Γ K)} (hC : Def[K] C) (hup : ∀ x, ∀ γ ∈ C x, ∀ γ', γ ≤ γ' →
    γ' ∈ C x) (hne : ∀ x, (C x).Nonempty) (a : K) : ∃ γ, Gen {x | γ ∈ C x} a 1 := by
  classical
  by_contra! hcon
  have hcon' (γ : Γ K) : Gen {x | γ ∈ C x}ᶜ a 1 :=
    (gen_or_gen_compl (by def_set) a one_ne_zero).resolve_left (hcon γ)
  obtain ⟨q, d, P, Q, θ, h⟩ := exists_description₂ (H := {p : K × K | v p.2 ∈ C (a + p.1)}) (by
    change Def[K] fun p : K × K => v p.2 ∈ C (a + p.1)
    fun_prop)
  -- in the region `ρ < v x < 1`, `D < v y` the comparisons of the monomials are constant
  let κ := Fin q × (Fin (d + 1) × Fin (d + 1)) × Fin (d + 1) × Fin (d + 1)
  choose T ρ D hρ hT using fun i : κ => exists_monomial_const (v (P i.1 i.2.1.1 i.2.1.2))
    (v (Q i.1 i.2.2.1 i.2.2.2)) i.2.1.1 i.2.1.2 i.2.2.1 i.2.2.2
  obtain ⟨ρ₁, hρ₁, hρ₁'⟩ := exists_lt_forall_le (finite_range ρ) (one_ne_zero (α := Γ K))
  obtain ⟨D₁, hD₁⟩ := (finite_range D).bddAbove
  have hlarge (γ : Γ K) : ∃ δ, γ < δ := by
    obtain ⟨c, rfl⟩ := v_surjective γ
    obtain ⟨c', hc'⟩ := (O K).exists_lt_valuation ValuedField.ne_top c
    exact ⟨_, hc'⟩
  -- the value of a polynomial at a generic point
  have hsup (f : Fin (d + 1) → Fin (d + 1) → K) (γ δ : Γ K) :
      (Finset.univ.sup fun l => (Finset.univ.sup fun j => v (f j l) * γ ^ (j : ℕ)) * δ ^ (l : ℕ)) =
        Finset.univ.sup fun p : Fin (d + 1) × Fin (d + 1) =>
          v (f p.1 p.2) * γ ^ (p.1 : ℕ) * δ ^ (p.2 : ℕ) := by
    refine le_antisymm (Finset.sup_le fun l _ => ?_) (Finset.sup_le fun p _ => ?_)
    · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        fun j => v (f j l) * γ ^ (j : ℕ)
      rw [hj]
      exact Finset.le_sup (f := fun p : Fin (d + 1) × Fin (d + 1) =>
        v (f p.1 p.2) * γ ^ (p.1 : ℕ) * δ ^ (p.2 : ℕ)) (Finset.mem_univ (j, l))
    · refine le_trans ?_ (Finset.le_sup (f := fun l => (Finset.univ.sup fun j =>
        v (f j l) * γ ^ (j : ℕ)) * δ ^ (l : ℕ)) (Finset.mem_univ p.2))
      gcongr
      exact Finset.le_sup (f := fun j => v (f j p.2) * γ ^ (j : ℕ)) (Finset.mem_univ p.1)
  let τ : Prop := θ {i | ∀ p, ∃ p', T (i, p, p')}
  have key (γ : Γ K) (hγ : ρ₁ < γ) (hγ' : γ < 1) : ∃ x, v x = γ ∧ ∀ δ, D₁ < δ →
      ∃ y, v y = δ ∧ (δ ∈ C (a + x) ↔ τ) := by
    obtain ⟨x, hx, hx'⟩ := exists_v_sum_eq_sup (d := d)
      (fun (i : (Fin q ⊕ Fin q) × Fin (d + 1)) j => Sum.elim P Q i.1 j i.2) γ
    refine ⟨x, hx, fun δ hδ => ?_⟩
    obtain ⟨y, hy, hy'⟩ := exists_v_sum_eq_sup (d := d) (fun (i : Fin q ⊕ Fin q) l =>
      ∑ j, Sum.elim P Q i j l * x ^ (j : ℕ)) δ
    have h₁ (i : Fin q ⊕ Fin q) : v (∑ l, (∑ j, Sum.elim P Q i j l * x ^ (j : ℕ)) * y ^ (l : ℕ)) =
        Finset.univ.sup fun p : Fin (d + 1) × Fin (d + 1) =>
          v (Sum.elim P Q i p.1 p.2) * γ ^ (p.1 : ℕ) * δ ^ (p.2 : ℕ) := by
      rw [hy' i, ← hsup]
      exact Finset.sup_congr rfl fun l _ => by rw [hx' (i, l)]
    refine ⟨y, hy, ?_⟩
    have h₂ : δ ∈ C (a + x) ↔ (x, y) ∈ {p : K × K | v p.2 ∈ C (a + p.1)} := by
      rw [← hy]
      exact Iff.rfl
    rw [h₂, h x y]
    refine iff_of_eq (congrArg θ (Set.ext fun i => ?_))
    have h₃ := h₁ (.inl i)
    have h₄ := h₁ (.inr i)
    simp only [Sum.elim_inl, Sum.elim_inr] at h₃ h₄
    rw [mem_ofPred_eq, mem_ofPred_eq, h₃, h₄, sup_le_sup_iff]
    refine forall_congr' fun p => exists_congr fun p' => ?_
    exact hT (i, p, p') γ δ ((hρ₁' _ (mem_range_self _) (hρ _)).trans_lt hγ) hγ'
      ((hD₁ (mem_range_self _)).trans_lt hδ)
  by_cases hτ : τ
  · -- a large `δ` belongs to `C (a + x)` for some `x` close to the boundary
    obtain ⟨δ, hδ⟩ := hlarge D₁
    obtain ⟨ρ', hρ', h₁⟩ := hcon' δ
    obtain ⟨γ, hγ, hγ'⟩ := exists_between_Γ (max_lt hρ₁ hρ')
    obtain ⟨x, hx, hx'⟩ := key γ ((le_max_left _ _).trans_lt hγ) hγ'
    obtain ⟨y, -, hy⟩ := hx' δ hδ
    refine h₁ (a + x) ?_ ?_ (hy.2 hτ)
    · rw [add_sub_cancel_left, hx]
      exact (le_max_right _ _).trans_lt hγ
    · rwa [add_sub_cancel_left, hx]
  · -- a set `C (a + x)` contains no large elements
    obtain ⟨γ, hγ, hγ'⟩ := exists_between_Γ hρ₁
    obtain ⟨x, hx, hx'⟩ := key γ hγ hγ'
    obtain ⟨γ₀, hγ₀⟩ := hne (a + x)
    obtain ⟨δ, hδ⟩ := hlarge (max γ₀ D₁)
    obtain ⟨y, -, hy⟩ := hx' δ ((le_max_right _ _).trans_lt hδ)
    exact hτ (hy.1 (hup _ γ₀ hγ₀ δ ((le_max_left _ _).trans hδ.le)))

end Bounded

/-! ### The filter of the generic points of a polydisc -/

/-- The filter of the subsets of `K` that are generic in the open ball of radius `1` around `a`. -/
def annFilter (a : K) : Filter K where
  sets := {S | Gen S a 1}
  univ_sets := ⟨0, zero_lt_one, fun _ _ _ => mem_univ _⟩
  sets_of_superset := fun ⟨ρ, hρ, h⟩ hST => ⟨ρ, hρ, fun x hx hx' => hST (h x hx hx')⟩
  inter_sets := fun ⟨ρ, hρ, h⟩ ⟨ρ', hρ', h'⟩ => ⟨max ρ ρ', max_lt hρ hρ', fun x hx hx' =>
    ⟨h x ((le_max_left _ _).trans_lt hx) hx', h' x ((le_max_right _ _).trans_lt hx) hx'⟩⟩

omit [IsAlgClosed K] in
theorem mem_annFilter {a : K} {S : Set K} : S ∈ annFilter a ↔ Gen S a 1 := Iff.rfl

omit [IsAlgClosed K] in
theorem annFilter_congr {a a' : K} (h : v (a - a') < 1) : annFilter a = annFilter a' := by
  ext S
  exact ⟨fun hS => Gen.congr hS (by rwa [v.map_sub_swap]), fun hS => Gen.congr hS h⟩

/-- The filter of the sets of tuples that contain almost all points of the open polydisc of radius
`1` around `a` that are close to the boundary: for almost all `z 0`, for almost all `z 1`, and so
on. -/
def genFilter : ∀ {r : ℕ}, (Fin r → K) → Filter (Fin r → K)
  | 0, _ => ⊤
  | _ + 1, a => (annFilter (a 0)).bind fun x =>
      (genFilter fun i => a i.succ).map fun y => Fin.cons x y

omit [IsAlgClosed K] in
theorem mem_genFilter_succ {r : ℕ} {a : Fin (r + 1) → K} {S : Set (Fin (r + 1) → K)} :
    S ∈ genFilter a ↔ Gen {x | {y : Fin r → K | (Fin.cons x y : Fin (r + 1) → K) ∈ S} ∈
      genFilter fun i => a i.succ} (a 0) 1 := by
  rw [genFilter, Filter.mem_bind']
  rfl

instance neBot_genFilter {r : ℕ} (a : Fin r → K) : (genFilter a).NeBot := by
  induction r with
  | zero =>
    rw [genFilter]
    infer_instance
  | succ r ih =>
    refine Filter.neBot_iff.2 fun h => ?_
    have h₁ := Filter.empty_mem_iff_bot.2 h
    rw [mem_genFilter_succ] at h₁
    obtain ⟨ρ, hρ, h₁⟩ := h₁
    obtain ⟨x, hx, hx', -⟩ := exists_v_sub_mem hρ (a 0) finite_empty
    have h₂ := h₁ x hx hx'
    exact (ih fun i => a i.succ).ne (Filter.empty_mem_iff_bot.1 h₂)

omit [IsAlgClosed K] in
/-- The filter depends only on the residue classes of the coordinates of `a`. -/
theorem genFilter_congr {r : ℕ} {a a' : Fin r → K} (h : ∀ i, v (a i - a' i) < 1) :
    genFilter a = genFilter a' := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [genFilter, genFilter, annFilter_congr (h 0), ih fun i => h i.succ]

omit [IsAlgClosed K] in
/-- The polydisc belongs to the filter. -/
theorem polydisc_mem_genFilter {r : ℕ} (a : Fin r → K) :
    {z : Fin r → K | ∀ i, v (z i - a i) < 1} ∈ genFilter a := by
  induction r with
  | zero => exact Filter.mem_of_superset Filter.univ_mem fun z _ i => i.elim0
  | succ r ih =>
    rw [mem_genFilter_succ]
    refine ⟨0, zero_lt_one, fun x _ hx => ?_⟩
    refine Filter.mem_of_superset (ih fun i => a i.succ) fun y hy => ?_
    refine Fin.cases ?_ fun i => ?_
    · simpa using hx
    · simpa using hy i

omit [IsAlgClosed K] in
/-- The condition that a set belongs to the filter is definable. -/
@[fun_prop]
theorem def_mem_genFilter {X : Type*} [PlotSpace valLang K X] {r : ℕ} {S : X → Set (Fin r → K)}
    {a : X → Fin r → K} (hS : Def[K] S) (ha : Def[K] a) :
    Def[K] fun x => S x ∈ genFilter (a x) := by
  -- the induction needs a type in the universe of `K`; this is enough because of the plots
  have key (r : ℕ) : ∀ (X : Type u) [PlotSpace valLang K X] (S : X → Set (Fin r → K))
      (a : X → Fin r → K), Def[K] S → Def[K] a → Def[K] fun x => S x ∈ genFilter (a x) := by
    induction r with
    | zero =>
      intro X _ S a hS _
      refine (congrArg Def[K] (funext fun x => propext ?_)).mp
        (?_ : Def[K] fun x => ∀ y : Fin 0 → K, y ∈ S x)
      · rw [genFilter, Filter.mem_top, eq_univ_iff_forall]
      · fun_prop
    | succ r ih =>
      intro X _ S a hS ha
      simp only [mem_genFilter_succ]
      refine def_gen (.ofPred ?_) (by fun_prop) (by fun_prop)
      exact ih (X × K) (fun p => {y | (Fin.cons p.2 y : Fin (r + 1) → K) ∈ S p.1})
        (fun p i => a p.1 i.succ) (by fun_prop) (by fun_prop)
  refine definableOver_univ_iff.2 fun ι _ p hp => ?_
  have hp' := IsSort.definableOver_iff_isPlot.2 hp
  exact IsSort.definableOver_iff_isPlot.1 (key r (ι → K) (fun v => S (p v)) (fun v => a (p v))
    (hS.comp hp') (ha.comp hp'))

/-- The filter contains every definable set or its complement. -/
theorem mem_or_compl_mem_genFilter {r : ℕ} (a : Fin r → K) {S : Set (Fin r → K)}
    (hS : DefSet[K] S) : S ∈ genFilter a ∨ Sᶜ ∈ genFilter a := by
  induction r with
  | zero =>
    by_cases h : default ∈ S
    · exact .inl (Filter.mem_of_superset Filter.univ_mem fun z _ => by
        rwa [Subsingleton.elim z default])
    · exact .inr (Filter.mem_of_superset Filter.univ_mem fun z _ => by
        rwa [mem_compl_iff, Subsingleton.elim z default])
  | succ r ih =>
    have hS' (x : K) : DefSet[K] {y : Fin r → K | (Fin.cons x y : Fin (r + 1) → K) ∈ S} := by
      change Def[K] fun y : Fin r → K => (Fin.cons x y : Fin (r + 1) → K) ∈ S
      fun_prop (disch := assumption)
    refine (gen_or_gen_compl (O := {x | {y : Fin r → K | (Fin.cons x y : Fin (r + 1) → K) ∈ S} ∈
      genFilter fun i => a i.succ}) (by def_set) (a 0) one_ne_zero).imp
        (fun h => mem_genFilter_succ.2 h) fun h => mem_genFilter_succ.2 ?_
    refine Filter.mem_of_superset (f := annFilter (a 0)) h fun x hx => ?_
    exact (ih _ (hS' x)).resolve_left hx

/-- **Boundedness.** Let `C z`, for `z` in `K ^ r`, be a definable family of nonempty upward closed
subsets of the value group. Then there is a `γ` that belongs to `C z` for almost all `z`. -/
theorem exists_mem_genFilter {r : ℕ} {C : (Fin r → K) → Set (Γ K)} (hC : Def[K] C)
    (hup : ∀ z, ∀ γ ∈ C z, ∀ γ', γ ≤ γ' → γ' ∈ C z) (hne : ∀ z, (C z).Nonempty) (a : Fin r → K) :
    ∃ γ, {z | γ ∈ C z} ∈ genFilter a := by
  induction r with
  | zero =>
    obtain ⟨γ, hγ⟩ := hne default
    exact ⟨γ, Filter.mem_of_superset Filter.univ_mem fun z _ => by
      rwa [mem_ofPred_eq, Subsingleton.elim z default]⟩
  | succ r ih =>
    obtain ⟨γ, hγ⟩ := exists_gen_mem (C := fun x => {γ | {y : Fin r → K |
      γ ∈ C (Fin.cons x y : Fin (r + 1) → K)} ∈ genFilter fun i => a i.succ}) (by fun_prop)
      (fun x γ hγ γ' h => Filter.mem_of_superset hγ fun y hy => hup _ γ hy γ' h)
      (fun x => ih (by fun_prop) (fun y => hup _) (fun y => hne _) _) (a 0)
    exact ⟨γ, mem_genFilter_succ.2 hγ⟩

end P0021
