module

public import Formalized.Common.ValuedExtension
public import Formalized.P0086.Tame.Basic
public import Formalized.P0086.Tame.Stability

/-!
# P0086: tame fields and minimal values of polynomials

Let `V` be a valuation ring of a field `K`. We say that `V` *has minima*
(`ValuationSubring.HasMinima`) if every polynomial `f` in one variable over `K` takes a minimal
value on `V`, that is, there is `a ∈ V` such that `v(f(a)) ≤ v(f(b))` for all `b ∈ V`. This is a
condition that can be written down in the first-order language of valued fields.

## Main results

* `ValuationSubring.IsDefectless.hasMinima`: a henselian and defectless field has minima.
* `ValuationSubring.HasMinima.isAlgebraicallyMaximal`: a field that has minima is algebraically
  maximal.
* `ValuationSubring.isTame_iff_hasMinima`: a valued field is tame if and only if it has minima and,
  in residue characteristic `p > 0`, the value group is `p`-divisible and the residue field is
  perfect.
-/

@[expose] public section

open IsLocalRing Module Polynomial P0086.Tame

universe u

namespace ValuationSubring

/-- Every polynomial in one variable takes a minimal value on the valuation ring. -/
def HasMinima {K : Type*} [Field K] (V : ValuationSubring K) : Prop :=
  ∀ f : K[X], ∃ a ∈ V, ∀ b ∈ V, V.valuation (f.eval a) ≤ V.valuation (f.eval b)

/-- **Best approximations.** Every algebraic element over a henselian and defectless field has a
best approximation in this field. -/
theorem IsDefectless.exists_forall_valuation_sub_le {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω]
    {O : ValuationSubring Ω} [HenselianLocalRing (O.comap (algebraMap K Ω))]
    (hK : (O.comap (algebraMap K Ω)).IsDefectless) {r : Ω} (hr : IsAlgebraic K r) :
    ∃ b : K, ∀ b' : K,
      O.valuation (r - algebraMap K Ω b) ≤ O.valuation (r - algebraMap K Ω b') := by
  classical
  obtain ⟨n, c, -, hc, hspan⟩ := hK.exists_isOrthogonal_forall_mem_span (T := {1, r}) (by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact isAlgebraic_one
    · rwa [Finset.mem_singleton.1 hx])
  have hν := isNorm_valuation (K := K) O.valuation
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (hspan 1 (by simp))
  obtain ⟨s, hs⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (hspan r (by simp))
  -- a term of the expansion of `1` with the value `1`
  obtain ⟨i, hi⟩ : ∃ i, 1 ≤ O.valuation (algebraMap K Ω (a i) * c i) := by
    by_contra! h
    have h1 : O.valuation (∑ i, algebraMap K Ω (a i) * c i) < 1 :=
      O.valuation.map_sum_lt one_ne_zero fun i _ => h i
    simp only [Algebra.smul_def] at ha
    rw [ha, map_one] at h1
    exact lt_irrefl _ h1
  have hai : a i ≠ 0 := by
    intro h
    rw [h, map_zero, zero_mul, map_zero] at hi
    exact absurd hi (not_le.2 zero_lt_one)
  refine ⟨s i / a i, fun b' => ?_⟩
  have h1 (b : K) : r - algebraMap K Ω b = ∑ j, (s j - b * a j) • c j := by
    simp only [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, hs, ha]
    rw [Algebra.smul_def, mul_one]
  -- the distance of the two approximations
  have h2 : O.valuation (algebraMap K Ω (s i / a i) - algebraMap K Ω b') ≤
      O.valuation (r - algebraMap K Ω b') := by
    have h3 := hc.2 (fun j => s j - b' * a j) i
    rw [← h1] at h3
    refine le_trans ?_ h3
    have h4 : s i - b' * a i = (s i / a i - b') * a i := by field_simp
    rw [h4, map_mul, mul_assoc, ← map_sub]
    refine le_mul_of_one_le_right zero_le ?_
    rw [map_mul] at hi
    exact hi
  rw [← sub_add_sub_cancel r (algebraMap K Ω b') (algebraMap K Ω (s i / a i))]
  refine O.valuation.map_add_le le_rfl ?_
  rwa [Valuation.map_sub_swap]

/-- Best approximations in the valuation ring. -/
theorem IsDefectless.exists_mem_forall_valuation_sub_le {K Ω : Type u} [Field K] [Field Ω]
    [Algebra K Ω] {O : ValuationSubring Ω} [HenselianLocalRing (O.comap (algebraMap K Ω))]
    (hK : (O.comap (algebraMap K Ω)).IsDefectless) {r : Ω} (hr : IsAlgebraic K r) :
    ∃ b ∈ O.comap (algebraMap K Ω), ∀ b' ∈ O.comap (algebraMap K Ω),
      O.valuation (r - algebraMap K Ω b) ≤ O.valuation (r - algebraMap K Ω b') := by
  obtain ⟨b, hb⟩ := hK.exists_forall_valuation_sub_le hr
  by_cases hbO : b ∈ O.comap (algebraMap K Ω)
  · exact ⟨b, hbO, fun b' _ => hb b'⟩
  -- if the best approximation is not integral, then `0` is a best integral approximation
  refine ⟨0, zero_mem _, fun b' hb' => ?_⟩
  have h1 : 1 < O.valuation (algebraMap K Ω b) :=
    not_le.1 fun h => hbO ((O.valuation_le_one_iff _).1 h)
  have h2 : O.valuation (algebraMap K Ω b') ≤ 1 := (O.valuation_le_one_iff _).2 hb'
  have h3 : O.valuation (algebraMap K Ω b) ≤ O.valuation (r - algebraMap K Ω b') := by
    rw [← Valuation.map_sub_eq_of_lt_left O.valuation (h2.trans_lt h1),
      show algebraMap K Ω b - algebraMap K Ω b' =
        (r - algebraMap K Ω b') - (r - algebraMap K Ω b) by ring]
    exact O.valuation.map_sub_le le_rfl (hb b')
  rw [map_zero, sub_zero]
  have h4 := O.valuation.map_add_le (g := O.valuation (r - algebraMap K Ω b')) le_rfl
    ((h2.trans h1.le).trans h3)
  rwa [sub_add_cancel] at h4

/-- The value of a polynomial in terms of the distances to the roots. -/
theorem valuation_eval_eq_prod {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (O : ValuationSubring Ω) (f : K[X]) (x : K) : O.valuation (algebraMap K Ω (f.eval x)) =
      O.valuation (algebraMap K Ω f.leadingCoeff) *
        ((f.aroots Ω).map fun r => O.valuation (algebraMap K Ω x - r)).prod := by
  have h1 := (IsAlgClosed.splits (f.map (algebraMap K Ω))).eval_eq_prod_roots (algebraMap K Ω x)
  rw [eval_map_algebraMap, aeval_algebraMap_apply, coe_aeval_eq_eval, leadingCoeff_map] at h1
  rw [h1, map_mul, map_multiset_prod, Multiset.map_map]
  rfl

/-- **Henselian and defectless fields have minima.** -/
theorem IsDefectless.hasMinima {K : Type u} [Field K] {V : ValuationSubring K}
    [HenselianLocalRing V] (hV : V.IsDefectless) : V.HasMinima := by
  classical
  intro f
  let Ω := AlgebraicClosure K
  let O := V.algebraicExtension Ω
  have hO : O.comap (algebraMap K Ω) = V := V.comap_algebraicExtension
  have : HenselianLocalRing (O.comap (algebraMap K Ω)) := hO ▸ inferInstance
  have hK : (O.comap (algebraMap K Ω)).IsDefectless := hO ▸ hV
  choose! β hβV hβ using fun r : Ω => hK.exists_mem_forall_valuation_sub_le
    (Algebra.IsAlgebraic.isAlgebraic r)
  rw [hO] at hβV hβ
  -- the minimal value is taken at a best approximation of a root
  let S : Finset K := insert 0 ((f.aroots Ω).toFinset.image β)
  obtain ⟨a, haS, ha⟩ := S.exists_min_image (fun a => V.valuation (f.eval a))
    ⟨0, Finset.mem_insert_self _ _⟩
  have hSV : ∀ b ∈ S, b ∈ V := by
    intro b hb
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact zero_mem V
    · obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hb
      exact hβV r
  refine ⟨a, hSV a haS, fun b hb => ?_⟩
  suffices h : ∃ a' ∈ S, V.valuation (f.eval a') ≤ V.valuation (f.eval b) by
    obtain ⟨a', ha', h⟩ := h
    exact (ha a' ha').trans h
  -- it is enough to compare the distances to the roots
  suffices h : ∃ a' ∈ S, ∀ r ∈ f.aroots Ω, O.valuation (algebraMap K Ω a' - r) ≤
      O.valuation (algebraMap K Ω b - r) by
    obtain ⟨a', ha', h⟩ := h
    refine ⟨a', ha', ?_⟩
    rw [← valuation_algebraMap_le_iff hO, valuation_eval_eq_prod, valuation_eval_eq_prod]
    exact mul_le_mul_right (Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => zero_le) h) _
  rcases (f.aroots Ω).toFinset.eq_empty_or_nonempty with h0 | h0
  · refine ⟨0, Finset.mem_insert_self _ _, fun r hr => ?_⟩
    rw [← Multiset.mem_toFinset, h0] at hr
    exact absurd hr (Finset.notMem_empty r)
  obtain ⟨r₁, hr₁, hmin⟩ := (f.aroots Ω).toFinset.exists_min_image
    (fun r => V.valuation (b - β r)) h0
  refine ⟨β r₁, Finset.mem_insert_of_mem (Finset.mem_image_of_mem β hr₁), fun r hr => ?_⟩
  have h1 : O.valuation (algebraMap K Ω b - algebraMap K Ω (β r₁)) ≤
      O.valuation (algebraMap K Ω b - algebraMap K Ω (β r)) := by
    rw [← map_sub, ← map_sub, valuation_algebraMap_le_iff hO]
    exact hmin r (Multiset.mem_toFinset.2 hr)
  have h2 : O.valuation (algebraMap K Ω b - algebraMap K Ω (β r)) ≤
      O.valuation (algebraMap K Ω b - r) := by
    rw [show algebraMap K Ω b - algebraMap K Ω (β r) =
      (algebraMap K Ω b - r) + (r - algebraMap K Ω (β r)) by ring]
    refine O.valuation.map_add_le le_rfl ((hβ r b hb).trans_eq ?_)
    exact Valuation.map_sub_swap _ _ _
  rw [show algebraMap K Ω (β r₁) - r =
    (algebraMap K Ω b - r) - (algebraMap K Ω b - algebraMap K Ω (β r₁)) by ring]
  exact O.valuation.map_sub_le le_rfl (h1.trans h2)

/-- **Fields that have minima are algebraically maximal.** -/
theorem HasMinima.isAlgebraicallyMaximal {K : Type u} [Field K] {V : ValuationSubring K}
    (hV : V.HasMinima) : V.IsAlgebraicallyMaximal := by
  classical
  intro L _ _ _ W hW y
  by_contra! hy
  -- the element `y` has no best approximation in `K`
  have himm (a : K) : ∃ a' : K, W.valuation (y - algebraMap K L a') <
      W.valuation (y - algebraMap K L a) := by
    obtain ⟨c, hc⟩ := hW.exists_valuation_sub_lt (sub_ne_zero.2 (hy a).symm)
    exact ⟨a + c, by rwa [map_add, ← sub_sub]⟩
  -- the roots of the minimal polynomial
  let Ω := AlgebraicClosure L
  obtain ⟨O, hO⟩ := W.extensions_nonempty (L := Ω)
  rw [mem_extensions_iff] at hO
  have hlt {a b : L} : O.valuation (algebraMap L Ω a) < O.valuation (algebraMap L Ω b) ↔
      W.valuation a < W.valuation b := valuation_algebraMap_lt_iff hO
  let f := minpoly K y
  have hyint : IsIntegral K y := Algebra.IsIntegral.isIntegral y
  have hroot (r : Ω) (hr : r ∈ f.aroots Ω) (a : K) : O.valuation (algebraMap K Ω a - r) ≠ 0 := by
    rw [O.valuation.ne_zero_iff]
    intro h
    have h1 : aeval a f = 0 := by
      refine (algebraMap K Ω).injective ?_
      rw [map_zero, ← aeval_algebraMap_apply, sub_eq_zero.1 h]
      exact (mem_aroots.1 hr).2
    have h2 := minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hyint) h1
      (minpoly.monic hyint)
    rw [minpoly.eq_X_sub_C'] at h2
    have h3 := minpoly.aeval K y
    rw [h2, map_sub, aeval_X, aeval_C, sub_eq_zero] at h3
    exact hy a h3.symm
  -- a ball around `y` that contains no root which is separated from `y` by elements of `K`
  let d (a : K) : O.ValueGroup := O.valuation (algebraMap L Ω y - algebraMap K Ω a)
  have hd (a : K) : d a = O.valuation (algebraMap L Ω (y - algebraMap K L a)) := by
    rw [(algebraMap L Ω).map_sub, ← IsScalarTower.algebraMap_apply]
  have hdW (a a' : K) : d a < d a' ↔
      W.valuation (y - algebraMap K L a) < W.valuation (y - algebraMap K L a') := by
    rw [hd, hd, hlt]
  have himm' (a : K) : ∃ a', d a' < d a := by
    obtain ⟨a', ha'⟩ := himm a
    exact ⟨a', (hdW a' a).2 ha'⟩
  obtain ⟨a₁, ha₁⟩ : ∃ a₁ : K, ∀ r ∈ (f.aroots Ω).toFinset,
      (∀ a, O.valuation (algebraMap L Ω y - r) < d a) ∨
        d a₁ < O.valuation (algebraMap L Ω y - r) := by
    induction (f.aroots Ω).toFinset using Finset.induction_on with
    | empty => exact ⟨0, fun r hr => absurd hr (Finset.notMem_empty r)⟩
    | insert r S _ ih =>
      obtain ⟨a₁, ha₁⟩ := ih
      by_cases h : ∀ a, O.valuation (algebraMap L Ω y - r) < d a
      · refine ⟨a₁, fun r' hr' => ?_⟩
        rcases Finset.mem_insert.1 hr' with rfl | hr'
        exacts [Or.inl h, ha₁ r' hr']
      push Not at h
      obtain ⟨a, ha⟩ := h
      obtain ⟨a', ha'⟩ := himm' a
      obtain ⟨a₂, h1, h2⟩ : ∃ a₂, d a₂ ≤ d a₁ ∧ d a₂ ≤ d a' := by
        rcases le_total (d a₁) (d a') with h | h
        exacts [⟨a₁, le_rfl, h⟩, ⟨a', h, le_rfl⟩]
      refine ⟨a₂, fun r' hr' => ?_⟩
      rcases Finset.mem_insert.1 hr' with rfl | hr'
      · exact Or.inr ((h2.trans_lt ha').trans_le ha)
      · exact (ha₁ r' hr').imp_right h1.trans_lt
  -- the polynomial `f` on this ball
  obtain ⟨c, hc⟩ := hW.exists_valuation_eq (y - algebraMap K L a₁)
  have hc' : O.valuation (algebraMap K Ω c) = d a₁ := by
    rw [hd, IsScalarTower.algebraMap_apply K L Ω, valuation_algebraMap_eq_iff hO, hc]
  have hd0 (a : K) : d a ≠ 0 := by
    obtain ⟨a', ha'⟩ := himm' a
    exact (zero_le.trans_lt ha').ne'
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero] at hc'
    exact hd0 a₁ hc'.symm
  obtain ⟨x₀, hx₀V, hx₀⟩ := hV (f.comp (C a₁ + C c * X))
  let a := a₁ + c * x₀
  have hVO {x : K} : x ∈ V ↔ O.valuation (algebraMap K Ω x) ≤ 1 := by
    rw [O.valuation_le_one_iff, ← ValuationSubring.mem_comap, IsScalarTower.algebraMap_eq K L Ω,
      ← comap_comap, hO, hW.comap_eq]
  have hda : d a ≤ d a₁ := by
    have h1 : algebraMap L Ω y - algebraMap K Ω a =
        (algebraMap L Ω y - algebraMap K Ω a₁) - algebraMap K Ω c * algebraMap K Ω x₀ := by
      rw [map_add, map_mul]
      ring
    change O.valuation _ ≤ _
    rw [h1]
    refine O.valuation.map_sub_le le_rfl ?_
    rw [map_mul, hc']
    exact mul_le_of_le_one_right zero_le (hVO.1 hx₀V)
  obtain ⟨a', ha'⟩ := himm' a
  let x' := (a' - a₁) / c
  have hx' : x' ∈ V := by
    rw [hVO, map_div₀, map_div₀, hc', map_sub,
      show algebraMap K Ω a' - algebraMap K Ω a₁ = (algebraMap L Ω y - algebraMap K Ω a₁) -
        (algebraMap L Ω y - algebraMap K Ω a') by ring]
    refine div_le_one_of_le₀ ?_ zero_le
    exact O.valuation.map_sub_le le_rfl (ha'.le.trans hda)
  have h1 := hx₀ x' hx'
  have h2 : a₁ + c * x' = a' := by
    rw [mul_div_cancel₀ _ hc0]
    ring
  simp only [eval_comp, eval_add, eval_mul, eval_C, eval_X] at h1
  rw [h2] at h1
  -- but the value of `f` at `a'` is smaller
  have h3 (r : Ω) (hr : r ∈ f.aroots Ω) :
      O.valuation (algebraMap K Ω a' - r) ≤ O.valuation (algebraMap K Ω a - r) := by
    rcases ha₁ r (Multiset.mem_toFinset.2 hr) with h | h
    · have h4 (x : K) : O.valuation (algebraMap K Ω x - r) = d x := by
        rw [Valuation.map_sub_swap, show r - algebraMap K Ω x =
          (algebraMap L Ω y - algebraMap K Ω x) - (algebraMap L Ω y - r) by ring]
        exact Valuation.map_sub_eq_of_lt_left _ (h x)
      rw [h4, h4]
      exact ha'.le
    · have h4 (x : K) (hx : d x ≤ d a₁) :
          O.valuation (algebraMap K Ω x - r) = O.valuation (algebraMap L Ω y - r) := by
        rw [show algebraMap K Ω x - r =
          (algebraMap L Ω y - r) - (algebraMap L Ω y - algebraMap K Ω x) by ring]
        exact Valuation.map_sub_eq_of_lt_left _ (hx.trans_lt h)
      rw [h4 a hda, h4 a' (ha'.le.trans hda)]
  have hyroot : algebraMap L Ω y ∈ f.aroots Ω := by
    refine mem_aroots.2 ⟨minpoly.ne_zero hyint, ?_⟩
    rw [aeval_algebraMap_apply, minpoly.aeval, map_zero]
  have h4 : O.valuation (algebraMap K Ω (f.eval a')) < O.valuation (algebraMap K Ω (f.eval a)) := by
    rw [valuation_eval_eq_prod, valuation_eval_eq_prod, (minpoly.monic hyint).leadingCoeff, map_one,
      map_one, one_mul, one_mul, ← Multiset.cons_erase hyroot, Multiset.map_cons, Multiset.map_cons,
      Multiset.prod_cons, Multiset.prod_cons]
    refine (mul_le_mul_right (Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => zero_le)
      fun r hr => h3 r (Multiset.mem_of_mem_erase hr)) _).trans_lt
        (mul_lt_mul_of_pos_right ?_ (pos_iff_ne_zero.2 (Multiset.prod_ne_zero fun h0 => ?_)))
    · rw [Valuation.map_sub_swap, Valuation.map_sub_swap _ (algebraMap K Ω a)]
      exact ha'
    · obtain ⟨r, hr, hr0⟩ := Multiset.mem_map.1 h0
      exact hroot r (Multiset.mem_of_mem_erase hr) a hr0
  have hVO' {x z : K} : O.valuation (algebraMap K Ω x) < O.valuation (algebraMap K Ω z) ↔
      V.valuation x < V.valuation z := by
    rw [IsScalarTower.algebraMap_apply K L Ω, IsScalarTower.algebraMap_apply K L Ω, hlt]
    exact valuation_algebraMap_lt_iff hW.comap_eq
  exact absurd (hVO'.1 h4) (not_lt.2 h1)

/-- **Tame fields and minima.** A valued field is tame if and only if every polynomial in one
variable takes a minimal value on the valuation ring and, in residue characteristic `p > 0`, the
value group is `p`-divisible and the residue field is perfect. -/
theorem isTame_iff_hasMinima {K : Type u} [Field K] {V : ValuationSubring K} :
    V.IsTame ↔ V.HasMinima ∧ V.IsPerfectDivisible := by
  rw [isTame_iff]
  constructor
  · rintro ⟨_, hd, hp⟩
    exact ⟨hd.hasMinima, hp⟩
  · rintro ⟨hm, hp⟩
    have hmax := hm.isAlgebraicallyMaximal
    have := hmax.henselianLocalRing
    exact ⟨this, hmax.isDefectless hp, hp⟩

end ValuationSubring
