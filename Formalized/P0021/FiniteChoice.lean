module

public import Formalized.P0021.Germs
import Mathlib.Combinatorics.Pigeonhole

/-!
# Finite definable choice

Let `K` be an algebraically closed field with a nontrivial valuation. There is no definable choice
function for definable subsets of `K`, but a definable family of nonempty subsets of `K ^ n` that is
indexed by a power of `K` has a definable family of nonempty *finite* subsets
(`P0021.exists_finite_choice`). In a saturated `K` this means that a nonempty definable set has a
point that is algebraic over the parameters.

For the proof consider a subset `S` of `K`. Let `R` be the set of the roots of the polynomials that
describe `S`, together with `0`. If `S` contains a point `x` that is not in `R`, let `r` be an
element of `R` that is closest to `x`. Then the condition that `r + y * u` belongs to `S` depends
only on the value of `y`, for a generic unit `u`, and it is true if `v y = v (x - r)`. The value of
`y` matters only through its position with respect to finitely many elements `v z`, where `z` is
algebraic over the parameters. So `y` can be chosen among finitely many elements, and also `u`.

The corresponding statement for the residue field is easier, since a definable subset of the residue
field is finite or has a finite complement (`P0021.exists_finite_choice_k`). There the family can be
indexed by an arbitrary sort.
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language TauCeti

universe u

namespace P0021

variable {K : Type u} [Field K] [ValuedField K] [IsAlgClosed K]

instance : UniformlyFinite K K := by
  refine ⟨fun {l A} hA => ?_⟩
  obtain ⟨N, hN⟩ := exists_ball_K hA
  refine ⟨N, fun c => (hN c).symm.imp_left ?_⟩
  rintro ⟨x, -, ρ, hρ, h⟩
  exact (infinite_ball x hρ).mono fun y hy => h y hy

/-! ### Generic units -/

section Generic

variable {d : ℕ}

omit [IsAlgClosed K] in
/-- For all but at most `d` residue classes `ξ`, a polynomial of degree at most `d` in one variable
takes the largest possible value at the elements of the class. -/
theorem encard_exceptions_le (p : (Unit → Fin (d + 1)) → K) :
    {ξ : k K | ∃ u, v u ≤ 1 ∧ rs u = ξ ∧ v (pol p fun _ => u) ≠ nrm p}.encard ≤ d := by
  by_cases hp : p = 0
  · refine (encard_eq_zero.2 (eq_empty_of_forall_notMem ?_)).trans_le zero_le
    rintro ξ ⟨u, -, -, h⟩
    exact h (by rw [hp, pol_zero, map_zero, nrm_eq_zero_iff.2 rfl])
  -- divide the polynomial by a coefficient of the largest value
  obtain ⟨ν₀, hν₀⟩ := exists_v_eq_nrm p
  have ha : p ν₀ ≠ 0 := fun h => hp (nrm_eq_zero_iff.1 (by rw [← hν₀, h, map_zero]))
  have hO (ν) : (p ν₀)⁻¹ * p ν ∈ O K := by
    rw [← (O K).valuation_le_one_iff, map_mul, map_inv₀, hν₀, inv_mul_eq_div]
    exact div_le_one_of_le₀ (v_le_nrm _ _) zero_le
  let p' : (Unit → Fin (d + 1)) → O K := fun ν => ⟨_, hO ν⟩
  let r := IsLocalRing.residue (O K)
  let P : Polynomial (k K) := ∑ ν, Polynomial.C (r (p' ν)) * Polynomial.X ^ (ν () : ℕ)
  have hP (ξ : k K) : P.eval ξ = pol (fun ν => r (p' ν)) fun _ => ξ := by
    simp [P, pol, Polynomial.eval_finsetSum]
  have hP₀ : P ≠ 0 := by
    intro h
    have h₁ : P.coeff (ν₀ ()) = 1 := by
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single ν₀]
      · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
        have h₂ : p' ν₀ = 1 := Subtype.ext (inv_mul_cancel₀ ha)
        rw [h₂, map_one]
      · intro ν _ hν
        rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right]
        exact fun h => hν (funext fun _ => Fin.ext h.symm)
      · exact fun h => (h (Finset.mem_univ _)).elim
    rw [h, Polynomial.coeff_zero] at h₁
    exact zero_ne_one h₁
  have hdeg : P.natDegree ≤ d := Polynomial.natDegree_sum_le_of_forall_le _ _ fun ν _ =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ (ν ()).2)
  classical
  calc _ ≤ (P.roots.toFinset : Set (k K)).encard := encard_le_encard ?_
    _ = P.roots.toFinset.card := encard_coe_eq_coe_finsetCard _
    _ ≤ d := by
      exact_mod_cast P.roots.toFinset_card_le.trans (P.card_roots'.trans hdeg)
  rintro ξ ⟨u, hu, rfl, h⟩
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP₀, Polynomial.IsRoot, hP]
  by_contra h₁
  let u' : O K := ⟨u, ((O K).valuation_le_one_iff u).1 hu⟩
  have h₂ : r (pol p' fun _ => u') ≠ 0 := by
    rw [map_pol]
    rwa [rs_of_le hu] at h₁
  have h₃ : v ((pol p' fun _ => u' : O K) : K) = 1 := by
    refine ((O K).valuation_eq_one_iff _).1 ?_
    by_contra h
    exact h₂ ((IsLocalRing.residue_eq_zero_iff _).2 h)
  have h₄ : ((pol p' fun _ => u' : O K) : K) = (p ν₀)⁻¹ * pol p fun _ => u := by
    rw [← pol_smul]
    exact map_pol (O K).subtype _ _
  rw [h₄, map_mul, map_inv₀, hν₀] at h₃
  refine h ?_
  have h₅ : nrm p ≠ 0 := fun h => hp (nrm_eq_zero_iff.1 h)
  field_simp at h₃
  exact h₃

variable (K) in
/-- There is a finite set of elements of the valuation ring such that every family of `n`
polynomials of degree at most `d` in one variable takes the largest possible values at one of these
elements. -/
theorem exists_finset_generic (n d : ℕ) : ∃ U : Finset K, (∀ u ∈ U, v u ≤ 1) ∧
    ∀ p : Fin n → (Unit → Fin (d + 1)) → K, ∃ u ∈ U, ∀ j, v (pol (p j) fun _ => u) = nrm (p j) := by
  classical
  let ξ (i : Fin (n * d + 1)) : k K := Infinite.natEmbedding (k K) i
  have hξ : Function.Injective ξ := fun i j h => Fin.ext ((Infinite.natEmbedding (k K)).injective h)
  choose u hu hu' using fun i => exists_rs_eq (ξ i)
  refine ⟨Finset.univ.image u, fun x hx => ?_, fun p => ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact hu i
  by_contra! h
  choose j hj using fun i => h (u i) (Finset.mem_image_of_mem u (Finset.mem_univ i))
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to (f := j) (n := d)
    (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _) (by simp)
  have h₁ : ξ '' (Finset.univ.filter fun i => j i = j₀ : Finset (Fin (n * d + 1))) ⊆
      {ξ : k K | ∃ u, v u ≤ 1 ∧ rs u = ξ ∧ v (pol (p j₀) fun _ => u) ≠ nrm (p j₀)} := by
    rintro _ ⟨i, hi, rfl⟩
    obtain rfl := (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2
    exact ⟨u i, hu i, hu' i, hj i⟩
  have h₂ := (encard_le_encard h₁).trans (encard_exceptions_le (p j₀))
  rw [hξ.encard_image, encard_coe_eq_coe_finsetCard] at h₂
  exact hj₀.not_ge (by exact_mod_cast h₂)

/-- If `x` and `y` have the same distance from every root of a polynomial, then the polynomial has
the same value at `x` and at `y`. -/
theorem v_pol_eq_of_roots {p : (Unit → Fin (d + 1)) → K} {x y : K}
    (h : ∀ r, (pol p fun _ => r) = 0 → v (x - r) = v (y - r)) :
    v (pol p fun _ => x) = v (pol p fun _ => y) := by
  let P : Polynomial K := ∑ ν, Polynomial.C (p ν) * Polynomial.X ^ (ν () : ℕ)
  have hP (z : K) : P.eval z = pol p fun _ => z := by
    simp [P, pol, Polynomial.eval_finsetSum]
  have h₁ (z : K) : v (P.eval z) = v P.leadingCoeff * (P.roots.map fun r => v (z - r)).prod :=
    ValuationSubring.valuation_eval₂_eq_prod (O K) (RingHom.id K) P z
  rw [← hP, ← hP, h₁, h₁, Multiset.map_congr rfl fun r hr => ?_]
  exact h r (by rw [← hP]; exact Polynomial.isRoot_of_mem_roots hr)

/-- The coefficients of the polynomial `P (r + y * Y)` in one variable. -/
def recentre (r y : K) (p : (Unit → Fin (d + 1)) → K) : (Unit → Fin (d + 1)) → K :=
  scale (fun _ => y) (shift (fun _ => r) p)

omit [ValuedField K] [IsAlgClosed K] in
theorem pol_recentre (r y : K) (p : (Unit → Fin (d + 1)) → K) (u : K) :
    (pol (recentre r y p) fun _ => u) = pol p fun _ => r + y * u := by
  rw [recentre, pol_scale, pol_shift]
  rfl

/-- Let `r` be an element of a finite set `R` that contains all roots of a polynomial, and suppose
that `r` is closest to `x` among the elements of `R`. Then the value of the polynomial at `x` is the
norm of the polynomial with the centre `r` and the radius `x - r`. -/
theorem v_pol_eq_nrm_recentre {R : Set K} (hR : R.Finite) {p : (Unit → Fin (d + 1)) → K}
    (hroot : p ≠ 0 → ∀ r, (pol p fun _ => r) = 0 → r ∈ R) {x r : K}
    (hmin : ∀ r' ∈ R, v (x - r) ≤ v (x - r')) (hx : x ≠ r) :
    v (pol p fun _ => x) = nrm (recentre r (x - r) p) := by
  by_cases hp : p = 0
  · have h : recentre r (x - r) p = 0 := by
      rw [hp]
      ext ν
      simp [recentre, scale, shift]
    rw [h, hp, pol_zero, map_zero, nrm_eq_zero_iff.2 rfl]
  have hy : x - r ≠ 0 := sub_ne_zero.2 hx
  -- a unit that is generic for the polynomial and for the elements of `R`
  have hfin : ({ξ : k K | ∃ u, v u ≤ 1 ∧ rs u = ξ ∧ v (pol (recentre r (x - r) p) fun _ => u) ≠
      nrm (recentre r (x - r) p)} ∪ (fun r' => rs ((r' - r) / (x - r))) '' R).Finite :=
    (finite_of_encard_le_coe (encard_exceptions_le _)).union (hR.image _)
  obtain ⟨ξ, hξ⟩ := hfin.infinite_compl.nonempty
  rw [compl_union] at hξ
  obtain ⟨u, hu, rfl⟩ := exists_rs_eq ξ
  have h₁ : v (pol (recentre r (x - r) p) fun _ => u) = nrm (recentre r (x - r) p) := by
    by_contra h
    exact hξ.1 ⟨u, hu, rfl, h⟩
  rw [← h₁, pol_recentre]
  refine v_pol_eq_of_roots fun r' hr' => ?_
  have hr'R := hroot hp r' hr'
  -- the distance of `x` and of `r + (x - r) * u` from `r'`
  have h₂ : x - r' = (x - r) + (r - r') := by ring
  have h₃ : r + (x - r) * u - r' = (x - r) * u + (r - r') := by ring
  have h₄ : v ((x - r) * u) ≤ v (x - r) := by
    rw [map_mul]
    exact mul_le_of_le_one_right zero_le hu
  rcases lt_or_ge (v (x - r)) (v (r - r')) with h₅ | h₅
  · rw [h₂, h₃, v.map_add_eq_of_lt_right h₅, v.map_add_eq_of_lt_right (h₄.trans_lt h₅)]
  · have h₆ : v (x - r') = v (x - r) := by
      refine le_antisymm ?_ (hmin r' hr'R)
      rw [h₂]
      exact (v.map_add _ _).trans (max_le le_rfl h₅)
    have h₇ : v ((r' - r) / (x - r)) ≤ 1 := by
      rw [map_div₀, v.map_sub_swap r' r]
      exact div_le_one_of_le₀ h₅ zero_le
    have h₈ : v (u - (r' - r) / (x - r)) = 1 := by
      refine le_antisymm ((v.map_sub _ _).trans (max_le hu h₇)) (not_lt.1 fun h => ?_)
      exact hξ.2 ⟨r', hr'R, ((rs_eq_rs hu h₇).2 h).symm⟩
    have h₉ : r + (x - r) * u - r' = (x - r) * (u - (r' - r) / (x - r)) := by
      field_simp
      ring
    rw [h₆, h₉, map_mul, h₈, mul_one]

end Generic

/-! ### Representatives for the radii -/

section Radii

/-- The comparison of two monomials depends only on the position of the value of the variable with
respect to the values of the elements at which the monomials are equal. -/
theorem monomial_le_iff (a b : K) (m m' : ℕ) {y y' : K} (hy : y ≠ 0) (hy' : y' ≠ 0)
    (h : ∀ z, z ≠ 0 → a ≠ 0 → m ≠ m' → a * z ^ m = b * z ^ m' →
      (v z ≤ v y ↔ v z ≤ v y') ∧ (v y ≤ v z ↔ v y' ≤ v z)) :
    v a * v y ^ m ≤ v b * v y ^ m' ↔ v a * v y' ^ m ≤ v b * v y' ^ m' := by
  by_cases ha : a = 0
  · simp [ha]
  have hvy := v_pos hy
  have hvy' := v_pos hy'
  by_cases hb : b = 0
  · have h₁ {y : K} (hy : y ≠ 0) : ¬ v a * v y ^ m ≤ v b * v y ^ m' := by
      rw [hb, map_zero, zero_mul, not_le]
      exact mul_pos (v_pos ha) (pow_pos (v_pos hy) _)
    exact iff_of_false (h₁ hy) (h₁ hy')
  have hva := v_pos ha
  have hvb := v_pos hb
  rcases lt_trichotomy m m' with hm | rfl | hm
  · obtain ⟨n, hn, rfl⟩ : ∃ n, 0 < n ∧ m' = m + n := ⟨m' - m, by omega, by omega⟩
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (a / b) hn
    have hz₀ : z ≠ 0 := fun h => by
      rw [h, zero_pow hn.ne'] at hz
      exact div_ne_zero ha hb hz.symm
    have h₁ := (h z hz₀ ha hm.ne (by rw [pow_add, hz]; field_simp)).1
    have key {y : K} (hy : y ≠ 0) : v a * v y ^ m ≤ v b * v y ^ (m + n) ↔ v z ≤ v y := by
      have h₂ : v b * v y ^ (m + n) = v b * v y ^ n * v y ^ m := by rw [pow_add]; ac_rfl
      rw [h₂, mul_le_mul_iff_left₀ (pow_pos (v_pos hy) m), ← pow_le_pow_iff_left₀ (a := v z)
        zero_le zero_le hn.ne', ← map_pow v z, hz, map_div₀, div_le_iff₀ hvb, mul_comm]
    rw [key hy, key hy', h₁]
  · rw [mul_le_mul_iff_left₀ (pow_pos hvy m), mul_le_mul_iff_left₀ (pow_pos hvy' m)]
  · obtain ⟨n, hn, rfl⟩ : ∃ n, 0 < n ∧ m = m' + n := ⟨m - m', by omega, by omega⟩
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (b / a) hn
    have hz₀ : z ≠ 0 := fun h => by
      rw [h, zero_pow hn.ne'] at hz
      exact div_ne_zero hb ha hz.symm
    have h₁ := (h z hz₀ ha hm.ne' (by rw [pow_add, hz]; field_simp)).2
    have key {y : K} (hy : y ≠ 0) : v a * v y ^ (m' + n) ≤ v b * v y ^ m' ↔ v y ≤ v z := by
      have h₂ : v a * v y ^ (m' + n) = v a * v y ^ n * v y ^ m' := by rw [pow_add]; ac_rfl
      rw [h₂, mul_le_mul_iff_left₀ (pow_pos (v_pos hy) m'), ← pow_le_pow_iff_left₀ (a := v y)
        zero_le zero_le hn.ne', ← map_pow v z, hz, map_div₀, le_div_iff₀ hva, mul_comm]
    rw [key hy, key hy', h₁]

/-- For a finite set `G` of elements of `K` the following elements represent all positions with
respect to the values of the elements of `G`: the elements `z` of `G`, the square roots of `z * z'`,
the elements `π * z` and `π⁻¹ * z`, and `1`. -/
def positions (π : K) (G : Set K) : Set K :=
  {y | y ≠ 0 ∧ (y ∈ G ∨ y = 1 ∨ (∃ z, z ∈ G ∧ y = π * z) ∨ (∃ z, z ∈ G ∧ y = π⁻¹ * z) ∨
    ∃ z z', (z ∈ G ∧ z' ∈ G) ∧ y ^ 2 = z * z')}

omit [ValuedField K] [IsAlgClosed K] in
theorem finite_positions (π : K) {G : Set K} (hG : G.Finite) : (positions π G).Finite := by
  classical
  have h₁ (a : K) : {y : K | y ^ 2 = a}.Finite := by
    refine (Polynomial.nthRoots 2 a).toFinset.finite_toSet.subset fun y hy => ?_
    simpa [Polynomial.mem_nthRoots] using hy
  refine (((((hG.union (finite_singleton 1)).union (hG.image fun z => π * z)).union
    (hG.image fun z => π⁻¹ * z)).union ((hG.prod hG).biUnion fun p _ => h₁ (p.1 * p.2)))).subset ?_
  rintro y ⟨-, h | h | ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩ | ⟨z, z', ⟨hz, hz'⟩, h⟩⟩
  · exact .inl (.inl (.inl (.inl h)))
  · exact .inl (.inl (.inl (.inr h)))
  · exact .inl (.inl (.inr ⟨z, hz, rfl⟩))
  · exact .inl (.inr ⟨z, hz, rfl⟩)
  · exact .inr (mem_biUnion (x := (z, z')) ⟨hz, hz'⟩ h)

theorem exists_mem_positions {π : K} (hπ : π ≠ 0) (hπ' : v π < 1) {G : Set K} (hG : G.Finite)
    (hG₀ : ∀ z ∈ G, z ≠ 0) (y₀ : K) : ∃ y ∈ positions π G,
      ∀ z ∈ G, (v z ≤ v y₀ ↔ v z ≤ v y) ∧ (v y₀ ≤ v z ↔ v y ≤ v z) := by
  by_cases h₀ : ∃ z ∈ G, v z = v y₀
  · obtain ⟨z, hz, h⟩ := h₀
    exact ⟨z, ⟨hG₀ z hz, .inl hz⟩, fun z' _ => by rw [h]; exact ⟨Iff.rfl, Iff.rfl⟩⟩
  push Not at h₀
  -- it is enough to consider strict inequalities
  suffices h : ∃ y ∈ positions π G, ∀ z ∈ G, (v z < v y₀ → v z < v y) ∧ (v y₀ < v z → v y < v z) by
    obtain ⟨y, hy, h⟩ := h
    refine ⟨y, hy, fun z hz => ?_⟩
    rcases lt_or_gt_of_ne (h₀ z hz) with h₁ | h₁
    · have h₂ := (h z hz).1 h₁
      exact ⟨iff_of_true h₁.le h₂.le, iff_of_false h₁.not_ge h₂.not_ge⟩
    · have h₂ := (h z hz).2 h₁
      exact ⟨iff_of_false h₁.not_ge h₂.not_ge, iff_of_true h₁.le h₂.le⟩
  have hvπ := v_pos hπ
  rcases {z | z ∈ G ∧ v z < v y₀}.eq_empty_or_nonempty with h₁ | h₁ <;>
    rcases {z | z ∈ G ∧ v y₀ < v z}.eq_empty_or_nonempty with h₂ | h₂
  · refine ⟨1, ⟨one_ne_zero, .inr (.inl rfl)⟩, fun z hz => ⟨fun h => ?_, fun h => ?_⟩⟩
    · exact (eq_empty_iff_forall_notMem.1 h₁ z ⟨hz, h⟩).elim
    · exact (eq_empty_iff_forall_notMem.1 h₂ z ⟨hz, h⟩).elim
  · obtain ⟨z, ⟨hz, hz'⟩, hmin⟩ := exists_min_image _ v (hG.subset (sep_subset _ _)) h₂
    refine ⟨π * z, ⟨mul_ne_zero hπ (hG₀ z hz), .inr (.inr (.inl ⟨z, hz, rfl⟩))⟩,
      fun w hw => ⟨fun h => ?_, fun h => ?_⟩⟩
    · exact (eq_empty_iff_forall_notMem.1 h₁ w ⟨hw, h⟩).elim
    · refine lt_of_lt_of_le ?_ (hmin w ⟨hw, h⟩)
      rw [map_mul]
      exact mul_lt_of_lt_one_left (v_pos (hG₀ z hz)) hπ'
  · obtain ⟨z, ⟨hz, hz'⟩, hmax⟩ := exists_max_image _ v (hG.subset (sep_subset _ _)) h₁
    refine ⟨π⁻¹ * z, ⟨mul_ne_zero (inv_ne_zero hπ) (hG₀ z hz), .inr (.inr (.inr (.inl
      ⟨z, hz, rfl⟩)))⟩, fun w hw => ⟨fun h => ?_, fun h => ?_⟩⟩
    · refine lt_of_le_of_lt (hmax w ⟨hw, h⟩) ?_
      rw [map_mul, map_inv₀]
      exact lt_mul_of_one_lt_left (v_pos (hG₀ z hz)) ((one_lt_inv₀ hvπ).2 hπ')
    · exact (eq_empty_iff_forall_notMem.1 h₂ w ⟨hw, h⟩).elim
  · obtain ⟨z, ⟨hz, hz'⟩, hmax⟩ := exists_max_image _ v (hG.subset (sep_subset _ _)) h₁
    obtain ⟨z', ⟨hw, hw'⟩, hmin⟩ := exists_min_image _ v (hG.subset (sep_subset _ _)) h₂
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (z * z') two_pos
    have hlt : v z < v z' := hz'.trans hw'
    have hy' : v y * v y = v z * v z' := by rw [← map_mul, ← sq, hy, map_mul]
    have h₃ : v z < v y := by
      by_contra! h
      have h₄ : v y * v y ≤ v z * v z := by gcongr
      rw [hy'] at h₄
      exact (le_of_mul_le_mul_left h₄ (v_pos (hG₀ z hz))).not_gt hlt
    have h₄ : v y < v z' := by
      by_contra! h
      have h₄ : v z' * v z' ≤ v y * v y := by gcongr
      rw [hy'] at h₄
      exact (le_of_mul_le_mul_right h₄ (v_pos (hG₀ z' hw))).not_gt hlt
    refine ⟨y, ⟨fun h => ?_, .inr (.inr (.inr (.inr ⟨z, z', ⟨hz, hw⟩, hy⟩)))⟩,
      fun w hw => ⟨fun h => (hmax w ⟨hw, h⟩).trans_lt h₃, fun h => h₄.trans_le (hmin w ⟨hw, h⟩)⟩⟩
    rw [h, map_zero] at h₃
    exact not_lt_zero h₃

end Radii

/-! ### Finite choice in one variable -/

section OneVariable

variable {d : ℕ}

omit [ValuedField K] [IsAlgClosed K] in
theorem finite_roots {p : (Unit → Fin (d + 1)) → K} (hp : p ≠ 0) :
    {r | (pol p fun _ => r) = 0}.Finite := by
  classical
  let P : Polynomial K := ∑ ν, Polynomial.C (p ν) * Polynomial.X ^ (ν () : ℕ)
  have hP (z : K) : P.eval z = pol p fun _ => z := by
    simp [P, pol, Polynomial.eval_finsetSum]
  have hP₀ : P ≠ 0 := by
    obtain ⟨ν₀, hν₀⟩ := Function.ne_iff.1 hp
    intro h
    refine hν₀ ?_
    have h₁ : P.coeff (ν₀ ()) = p ν₀ := by
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single ν₀]
      · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
      · intro ν _ hν
        rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right]
        exact fun h => hν (funext fun _ => Fin.ext h.symm)
      · exact fun h => (h (Finset.mem_univ _)).elim
    rw [← h₁, h, Polynomial.coeff_zero]
    rfl
  refine P.roots.toFinset.finite_toSet.subset fun r hr => ?_
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP₀, Polynomial.IsRoot, hP]
  exact hr

omit [ValuedField K] [IsAlgClosed K] in
/-- An equation between two different monomials has only finitely many solutions. -/
theorem finite_monomial_eq {a : K} (ha : a ≠ 0) (b : K) {m m' : ℕ} (hm : m ≠ m') :
    {z : K | a * z ^ m = b * z ^ m'}.Finite := by
  classical
  let P : Polynomial K := Polynomial.C a * Polynomial.X ^ m - Polynomial.C b * Polynomial.X ^ m'
  have hP₀ : P ≠ 0 := by
    intro h
    have h₁ : P.coeff m = a := by
      simp [P, Polynomial.coeff_X_pow, hm]
    rw [h, Polynomial.coeff_zero] at h₁
    exact ha h₁.symm
  refine P.roots.toFinset.finite_toSet.subset fun z hz => ?_
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP₀, Polynomial.IsRoot]
  simpa [P, sub_eq_zero] using hz

/-- **Finite choice for subsets of `K`.** A definable family of nonempty subsets of `K` that is
indexed by a power of `K` has a definable family of nonempty finite subsets. -/
theorem exists_finite_choice₁ {β : Type} [Finite β] {S : (β → K) → Set K} (hS : Def[K] S) :
    ∃ A : (β → K) → Set K, Def[K] A ∧
      ∀ c, A c ⊆ S c ∧ (A c).Finite ∧ ((S c).Nonempty → (A c).Nonempty) := by
  obtain ⟨q, d, P, Q, θ, hP, hQ, h⟩ := exists_description (ι := Unit)
    (S := fun c => {x : Unit → K | x () ∈ S c}) (by fun_prop)
  replace h (c : β → K) (x : K) : x ∈ S c ↔
      θ {i | v (pol (P i c) fun _ => x) ≤ v (pol (Q i c) fun _ => x)} := h c fun _ => x
  let F : Fin q ⊕ Fin q → (β → K) → (Unit → Fin (d + 1)) → K := Sum.elim P Q
  have hF : ∀ j, Def[K] (F j) := by
    rintro (j | j)
    · exact hP j
    · exact hQ j
  -- the roots
  let R (c : β → K) : Set K := {r | r = 0 ∨ ∃ j, F j c ≠ 0 ∧ (pol (F j c) fun _ => r) = 0}
  have hR : Def[K] R := by
    refine .ofPred (.or (by fun_prop) (.exists_finite fun j => ?_))
    have := hF j
    exact .and (.not (.eq_sort (by fun_prop) (by fun_prop))) (.eq_sort (by fun_prop) (by fun_prop))
  have hRfin (c) : (R c).Finite := by
    refine ((finite_singleton (0 : K)).union (finite_iUnion fun j =>
      ((toFinite {_x : Unit | F j c ≠ 0}).biUnion fun _ hj => finite_roots hj))).subset ?_
    rintro r (rfl | ⟨j, hj, hr⟩)
    · exact .inl rfl
    · exact .inr (mem_iUnion.2 ⟨j, mem_biUnion (x := ()) hj hr⟩)
  -- the radii at which the monomials are equal
  let G (c : β → K) (r : K) : Set K := {z | z ≠ 0 ∧ ∃ i ν ν', (shift (fun _ => r) (P i c) ν ≠ 0 ∧
    (ν () : ℕ) ≠ ν' ()) ∧ shift (fun _ => r) (P i c) ν * z ^ (ν () : ℕ) =
      shift (fun _ => r) (Q i c) ν' * z ^ (ν' () : ℕ)}
  have hG : Def[K] fun p : (β → K) × K => G p.1 p.2 := by
    refine .ofPred (.and (by fun_prop) (.exists_finite fun i => .exists_finite fun ν =>
      .exists_finite fun ν' => ?_))
    have h₁ := hP i
    have h₂ := hQ i
    have h₃ := def_pow (K := K) (X := ((β → K) × K) × K) .snd (ν () : ℕ)
    have h₄ := def_pow (K := K) (X := ((β → K) × K) × K) .snd (ν' () : ℕ)
    fun_prop
  have hGfin (c) (r) : (G c r).Finite := by
    refine (finite_iUnion fun x : Fin q × (Unit → Fin (d + 1)) × (Unit → Fin (d + 1)) =>
      (toFinite {_x : Unit | shift (fun _ => r) (P x.1 c) x.2.1 ≠ 0 ∧
        (x.2.1 () : ℕ) ≠ x.2.2 ()}).biUnion fun _ hx => finite_monomial_eq hx.1
          (shift (fun _ => r) (Q x.1 c) x.2.2) hx.2).subset ?_
    rintro z ⟨-, i, ν, ν', hν, hz⟩
    exact mem_iUnion.2 ⟨(i, ν, ν'), mem_biUnion (x := ()) hν hz⟩
  -- constants
  obtain ⟨π, hπ, hπ'⟩ : ∃ π : K, π ≠ 0 ∧ v π < 1 := by
    obtain ⟨γ, hγ, hγ'⟩ := exists_between_Γ (zero_lt_one (α := Γ K))
    obtain ⟨π, rfl⟩ := v_surjective γ
    exact ⟨π, fun h => by simp [h] at hγ, hγ'⟩
  obtain ⟨U, hU, hU'⟩ := exists_finset_generic K (q + q) d
  -- the candidates
  let C (c : β → K) : Set K := {x | x ∈ R c ∨ ∃ r y u, (r ∈ R c ∧ y ∈ positions π (G c r) ∧
    u ∈ (U : Set K)) ∧ x = r + y * u}
  have hpos : Def[K] fun p : (β → K) × K => positions π (G p.1 p.2) := by
    unfold positions
    fun_prop
  have hUdef : DefSet[K] (U : Set K) := defSet_of_finite U.finite_toSet
  have hC : Def[K] C := by
    refine .ofPred (.or (by fun_prop) (.exists_sort (.exists_sort (.exists_sort (.and (.and
      (by fun_prop) (.and (.mem (hpos.comp (g := fun x : ((((β → K) × K) × K) × K) × K =>
        (x.1.1.1.1, x.1.1.2)) (by fun_prop)) (by fun_prop)) (by fun_prop (disch := assumption))))
      (by fun_prop))))))
  have hCfin (c) : (C c).Finite := by
    refine ((hRfin c).union ((hRfin c).biUnion fun r _ => ((finite_positions π (hGfin c r)).prod
      U.finite_toSet).image fun p => r + p.1 * p.2)).subset ?_
    rintro x (hx | ⟨r, y, u, ⟨hr, hy, hu⟩, rfl⟩)
    · exact .inl hx
    · exact .inr (mem_biUnion hr ⟨(y, u), ⟨hy, hu⟩, rfl⟩)
  refine ⟨fun c => {x | x ∈ S c ∧ x ∈ C c}, by fun_prop, fun c => ⟨fun x hx => hx.1,
    (hCfin c).subset fun x hx => hx.2, ?_⟩⟩
  rintro ⟨x₀, hx₀⟩
  by_cases hx₀R : x₀ ∈ R c
  · exact ⟨x₀, hx₀, .inl hx₀R⟩
  -- the closest root, and a representative for the distance
  obtain ⟨r, hr, hmin⟩ := exists_min_image (R c) (fun r => v (x₀ - r)) (hRfin c) ⟨0, .inl rfl⟩
  have hx₀r : x₀ ≠ r := fun h => hx₀R (h ▸ hr)
  obtain ⟨y, hy, hpos'⟩ := exists_mem_positions hπ hπ' (hGfin c r) (fun z hz => hz.1) (x₀ - r)
  obtain ⟨u, hu, hu'⟩ := hU' fun j => recentre r y (F (finSumFinEquiv.symm j) c)
  refine ⟨r + y * u, (h c _).2 ?_, .inr ⟨r, y, u, ⟨hr, hy, hu⟩, rfl⟩⟩
  have h₁ (j : Fin q ⊕ Fin q) :
      v (pol (F j c) fun _ => r + y * u) = nrm (recentre r y (F j c)) := by
    have := hu' (finSumFinEquiv j)
    rwa [Equiv.symm_apply_apply, pol_recentre] at this
  have h₂ (j : Fin q ⊕ Fin q) :
      v (pol (F j c) fun _ => x₀) = nrm (recentre r (x₀ - r) (F j c)) :=
    v_pol_eq_nrm_recentre (hRfin c) (fun hj r' hr' => .inr ⟨j, hj, hr'⟩) hmin hx₀r
  refine (iff_of_eq (congrArg θ (Set.ext fun i => ?_))).1 ((h c x₀).1 hx₀)
  have e₁ : v (pol (P i c) fun _ => r + y * u) = nrm (recentre r y (P i c)) := h₁ (.inl i)
  have e₂ : v (pol (Q i c) fun _ => r + y * u) = nrm (recentre r y (Q i c)) := h₁ (.inr i)
  have e₃ : v (pol (P i c) fun _ => x₀) = nrm (recentre r (x₀ - r) (P i c)) := h₂ (.inl i)
  have e₄ : v (pol (Q i c) fun _ => x₀) = nrm (recentre r (x₀ - r) (Q i c)) := h₂ (.inr i)
  rw [mem_ofPred_eq, mem_ofPred_eq, e₁, e₂, e₃, e₄, nrm, nrm, nrm, nrm, sup_le_sup_iff,
    sup_le_sup_iff]
  refine forall_congr' fun ν => exists_congr fun ν' => ?_
  have h₃ (p : (Unit → Fin (d + 1)) → K) (y : K) (ν) : v (recentre r y p ν) =
      v (shift (fun _ => r) p ν) * v y ^ (ν () : ℕ) := by
    simp [recentre, scale]
  rw [h₃, h₃, h₃, h₃]
  exact monomial_le_iff _ _ _ _ (sub_ne_zero.2 hx₀r) hy.1 fun z hz ha hm hab =>
    hpos' z ⟨hz, i, ν, ν', ⟨ha, hm⟩, hab⟩

end OneVariable

/-! ### Finite choice in several variables -/

/-- Finite choice for subsets of `K ^ n`. -/
private theorem exists_finite_choice_fin (n : ℕ) : ∀ {β : Type} [Finite β]
    {S : (β → K) → Set (Fin n → K)}, Def[K] S → ∃ A : (β → K) → Set (Fin n → K), Def[K] A ∧
      ∀ c, A c ⊆ S c ∧ (A c).Finite ∧ ((S c).Nonempty → (A c).Nonempty) := by
  induction n with
  | zero => exact fun {β} _ {S} hS => ⟨S, hS, fun c => ⟨subset_rfl, toFinite _, id⟩⟩
  | succ n ih =>
    intro β _ S hS
    -- choose the first coordinate, and then the other coordinates
    obtain ⟨A, hA, hA'⟩ := exists_finite_choice₁
      (S := fun c => {x | ∃ y : Fin n → K, (Fin.cons x y : Fin (n + 1) → K) ∈ S c}) (by fun_prop)
    obtain ⟨B, hB, hB'⟩ := ih (β := β ⊕ Unit) (S := fun c =>
      {y | (Fin.cons (c (.inr ())) y : Fin (n + 1) → K) ∈ S fun b => c (.inl b)}) (by fun_prop)
    refine ⟨fun c => {z | z 0 ∈ A c ∧ (fun i : Fin n => z i.succ) ∈ B (Sum.elim c fun _ => z 0)},
      ?_, fun c => ⟨fun z hz => ?_, ?_, ?_⟩⟩
    · refine .ofPred (.and (by fun_prop) (.mem (hB.comp ?_) (by fun_prop)))
      refine .pi ?_
      rintro (b | b)
      · change Def[K] fun x : (β → K) × (Fin (n + 1) → K) => x.1 b
        fun_prop
      · change Def[K] fun x : (β → K) × (Fin (n + 1) → K) => x.2 0
        fun_prop
    · have h₁ : (Fin.cons (z 0) fun i : Fin n => z i.succ : Fin (n + 1) → K) ∈ S c := (hB' _).1 hz.2
      rwa [show (Fin.cons (z 0) fun i : Fin n => z i.succ : Fin (n + 1) → K) = z from
        Fin.cons_self_tail z] at h₁
    · refine ((hA' c).2.1.biUnion fun x _ => (hB' (Sum.elim c fun _ => x)).2.1.image fun y =>
        (Fin.cons x y : Fin (n + 1) → K)).subset fun z hz => ?_
      exact mem_biUnion hz.1 ⟨_, hz.2, Fin.cons_self_tail z⟩
    · rintro ⟨z, hz⟩
      obtain ⟨x, hx⟩ := (hA' c).2.2 ⟨z 0, Fin.tail z, by rwa [Fin.cons_self_tail]⟩
      obtain ⟨y, hy⟩ := (hB' (Sum.elim c fun _ => x)).2.2 ((hA' c).1 hx)
      exact ⟨Fin.cons x y, by simpa using hx, by simpa using hy⟩

/-- **Finite choice.** A definable family of nonempty subsets of `K ^ α` that is indexed by a power
of `K` has a definable family of nonempty finite subsets. -/
theorem exists_finite_choice {β α : Type} [Finite β] [Finite α] {S : (β → K) → Set (α → K)}
    (hS : Def[K] S) : ∃ A : (β → K) → Set (α → K), Def[K] A ∧
      ∀ c, A c ⊆ S c ∧ (A c).Finite ∧ ((S c).Nonempty → (A c).Nonempty) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  obtain ⟨A, hA, hA'⟩ := exists_finite_choice_fin n (S := fun c => {y | (fun a => y (e a)) ∈ S c})
    (by fun_prop)
  refine ⟨fun c => {x | (fun i => x (e.symm i)) ∈ A c}, by fun_prop, fun c => ⟨fun x hx => ?_, ?_,
    ?_⟩⟩
  · have h₁ := (hA' c).1 hx
    simpa using h₁
  · refine ((hA' c).2.1.image fun y a => y (e a)).subset fun x hx => ⟨_, hx, ?_⟩
    simp
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy⟩ := (hA' c).2.2 ⟨fun i => x (e.symm i), by simpa using hx⟩
    exact ⟨fun a => y (e a), by simpa using hy⟩

/-! ### The residue field -/

/-- Finite choice for subsets of the residue field. -/
private theorem exists_finite_choice_k₁ {X : Type*} [PlotSpace valLang K X] [IsSort valLang K X]
    {S : X → Set (k K)} (hS : Def[K] S) : ∃ A : X → Set (k K), Def[K] A ∧
      ∀ c, A c ⊆ S c ∧ (A c).Finite ∧ ((S c).Nonempty → (A c).Nonempty) := by
  classical
  obtain ⟨N, hN⟩ := exists_encard_le_k hS
  obtain ⟨U, hU⟩ := Infinite.exists_subset_card_eq (k K) (N + 1)
  have hUdef : DefSet[K] (U : Set (k K)) := defSet_of_finite U.finite_toSet
  refine ⟨fun c => {ξ | ξ ∈ S c ∧ ((S c).encard ≤ N ∨ ξ ∈ (U : Set (k K)))},
    .ofPred (.and (by fun_prop) (.or (.comp (.encard_le hS) .fst)
      (by fun_prop (disch := assumption)))), fun c => ⟨fun ξ hξ => hξ.1, ?_, ?_⟩⟩
  · by_cases h : (S c).encard ≤ N
    · exact (finite_of_encard_le_coe h).subset fun ξ hξ => hξ.1
    · exact U.finite_toSet.subset fun ξ hξ => hξ.2.resolve_left h
  · rintro ⟨ξ, hξ⟩
    by_cases h : (S c).encard ≤ N
    · exact ⟨ξ, hξ, .inl h⟩
    · by_contra hne
      have h₁ : (U : Set (k K)) ⊆ (S c)ᶜ := fun ξ hξ hξ' => hne ⟨ξ, hξ', .inr hξ⟩
      have h₂ := (encard_le_encard h₁).trans ((hN c).resolve_left h)
      rw [encard_coe_eq_coe_finsetCard, hU] at h₂
      exact absurd h₂ (by exact_mod_cast Nat.not_succ_le_self N)

/-- Finite choice for subsets of a power of the residue field, with additional parameters from the
residue field. -/
private theorem exists_finite_choice_k_aux {X : Type*} [PlotSpace valLang K X] [IsSort valLang K X]
    (n : ℕ) : ∀ (m : ℕ) {S : X × (Fin m → k K) → Set (Fin n → k K)}, Def[K] S →
      ∃ A : X × (Fin m → k K) → Set (Fin n → k K), Def[K] A ∧
        ∀ c, A c ⊆ S c ∧ (A c).Finite ∧ ((S c).Nonempty → (A c).Nonempty) := by
  induction n with
  | zero => exact fun m {S} hS => ⟨S, hS, fun c => ⟨subset_rfl, toFinite _, id⟩⟩
  | succ n ih =>
    intro m S hS
    obtain ⟨A, hA, hA'⟩ := exists_finite_choice_k₁
      (S := fun c => {x | ∃ y : Fin n → k K, (Fin.cons x y : Fin (n + 1) → k K) ∈ S c})
      (by fun_prop)
    obtain ⟨B, hB, hB'⟩ := ih (m + 1) (S := fun c =>
      {y | (Fin.cons (c.2 0) y : Fin (n + 1) → k K) ∈ S (c.1, fun i => c.2 i.succ)})
      (by fun_prop)
    refine ⟨fun c => {z | z 0 ∈ A c ∧ (fun i : Fin n => z i.succ) ∈
      B (c.1, (Fin.cons (z 0) c.2 : Fin (m + 1) → k K))}, by fun_prop,
      fun c => ⟨fun z hz => ?_, ?_, ?_⟩⟩
    · have h₁ : (Fin.cons (z 0) fun i : Fin n => z i.succ : Fin (n + 1) → k K) ∈ S c :=
        (hB' _).1 hz.2
      rwa [show (Fin.cons (z 0) fun i : Fin n => z i.succ : Fin (n + 1) → k K) = z from
        Fin.cons_self_tail z] at h₁
    · refine ((hA' c).2.1.biUnion fun x _ => (hB' (c.1, (Fin.cons x c.2 : Fin (m + 1) → k K))).2.1
        |>.image fun y => (Fin.cons x y : Fin (n + 1) → k K)).subset fun z hz => ?_
      exact mem_biUnion hz.1 ⟨_, hz.2, Fin.cons_self_tail z⟩
    · rintro ⟨z, hz⟩
      obtain ⟨x, hx⟩ := (hA' c).2.2 ⟨z 0, Fin.tail z, by rwa [Fin.cons_self_tail]⟩
      obtain ⟨y, hy⟩ := (hB' (c.1, (Fin.cons x c.2 : Fin (m + 1) → k K))).2.2 ((hA' c).1 hx)
      exact ⟨Fin.cons x y, by simpa using hx, by simpa using hy⟩

/-- **Finite choice for the residue field.** A definable family of nonempty subsets of a power of
the residue field has a definable family of nonempty finite subsets. -/
theorem exists_finite_choice_k {X : Type*} [PlotSpace valLang K X] [IsSort valLang K X] {n : ℕ}
    {S : X → Set (Fin n → k K)} (hS : Def[K] S) : ∃ A : X → Set (Fin n → k K), Def[K] A ∧
      ∀ c, A c ⊆ S c ∧ (A c).Finite ∧ ((S c).Nonempty → (A c).Nonempty) := by
  obtain ⟨A, hA, hA'⟩ := exists_finite_choice_k_aux n 0 (S := fun c : X × (Fin 0 → k K) => S c.1)
    (by fun_prop)
  exact ⟨fun c => A (c, default), hA.comp (g := fun c => (c, default)) (by fun_prop),
    fun c => hA' (c, default)⟩

end P0021
