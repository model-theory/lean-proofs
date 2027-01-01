module

public import Formalized.P0086.Tame.Minima

/-!
# P0086: elements without a best approximation

Let `K` be a henselian and defectless field, and let `x` be an element of a valued extension of `K`
that has no best approximation in `K`: for every `a` in `K` there is an element `a'` of `K` that is
closer to `x`. We show that polynomials over `K` are almost constant near `x`: for every polynomial
`f ≠ 0` over `K` there is an element `a` of `K` such that `f(y)` and `f(a)` have the same leading
term for all `y` that are at least as close to `x` as `a`
(`ValuationSubring.IsDefectless.exists_forall_valuation_sub_lt`).
-/

@[expose] public section

open Polynomial ValuationSubring

universe u

namespace P0086.Tame

/-- Products of elements with the same leading terms have the same leading term. -/
theorem valuation_multiset_prod_sub_lt {Ω Γ₀ ι : Type*} [Field Ω]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation Ω Γ₀) (s : Multiset ι) {f g : ι → Ω}
    (h : ∀ j ∈ s, v (f j - g j) < v (g j)) :
    v ((s.map f).prod - (s.map g).prod) < v (s.map g).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons j s ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons]
    have h1 := h j (Multiset.mem_cons_self j s)
    have h2 := ih fun k hk => h k (Multiset.mem_cons_of_mem hk)
    set a := f j
    set b := g j
    set P := (s.map f).prod
    set Q := (s.map g).prod
    have h3 : v a = v b := Valuation.map_eq_of_sub_lt v h1
    have hQ : 0 < v Q := zero_le.trans_lt h2
    have hb : 0 < v b := zero_le.trans_lt h1
    rw [show a * P - b * Q = a * (P - Q) + (a - b) * Q by ring, map_mul v b Q]
    refine v.map_add_lt ?_ ?_
    · rw [map_mul, h3]
      exact mul_lt_mul_of_pos_left h2 hb
    · rw [map_mul]
      exact mul_lt_mul_of_pos_right h1 hQ

/-- **Polynomials near an element without a best approximation.** -/
theorem _root_.ValuationSubring.IsDefectless.exists_forall_valuation_sub_lt {K Ω : Type u} [Field K]
    [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] {O : ValuationSubring Ω}
    [HenselianLocalRing (O.comap (algebraMap K Ω))] (hK : (O.comap (algebraMap K Ω)).IsDefectless)
    {x : Ω} (hx : ∀ a : K, ∃ a' : K,
      O.valuation (x - algebraMap K Ω a') < O.valuation (x - algebraMap K Ω a)) {f : K[X]}
    (hf : f ≠ 0) (a₀ : K) :
    ∃ a : K, O.valuation (x - algebraMap K Ω a) ≤ O.valuation (x - algebraMap K Ω a₀) ∧
      ∀ y : Ω, O.valuation (x - y) ≤ O.valuation (x - algebraMap K Ω a) →
        O.valuation (aeval y f - algebraMap K Ω (f.eval a)) <
          O.valuation (algebraMap K Ω (f.eval a)) := by
  classical
  -- some element of `K` is closer to `x` than to a given algebraic element
  have key (r : Ω) (hr : IsAlgebraic K r) :
      ∃ a : K, O.valuation (x - algebraMap K Ω a) < O.valuation (r - algebraMap K Ω a) := by
    by_contra! h
    obtain ⟨b, hb⟩ := hK.exists_forall_valuation_sub_le hr
    obtain ⟨a, ha⟩ := hx b
    have h1 := (h a).trans_lt ha
    have h2 : O.valuation (algebraMap K Ω b - algebraMap K Ω a) =
        O.valuation (x - algebraMap K Ω b) := by
      rw [Valuation.map_sub_swap, show algebraMap K Ω a - algebraMap K Ω b =
        (x - algebraMap K Ω b) - (x - algebraMap K Ω a) by ring]
      exact Valuation.map_sub_eq_of_lt_left _ ha
    have h3 : O.valuation (r - algebraMap K Ω b) = O.valuation (x - algebraMap K Ω b) := by
      rw [← h2, Valuation.map_sub_swap, show algebraMap K Ω b - r =
        (algebraMap K Ω b - algebraMap K Ω a) - (r - algebraMap K Ω a) by ring]
      exact Valuation.map_sub_eq_of_lt_left _ (h2 ▸ h1)
    exact absurd (hb a) (not_le.2 (h3 ▸ h1))
  choose! α hα using fun r (hr : r ∈ (f.aroots Ω).toFinset) => key r
    ⟨f, hf, (mem_aroots.1 (Multiset.mem_toFinset.1 hr)).2⟩
  -- the closest one of these elements
  obtain ⟨a, -, ha⟩ := (insert a₀ ((f.aroots Ω).toFinset.image α)).exists_min_image
    (fun a => O.valuation (x - algebraMap K Ω a)) ⟨a₀, Finset.mem_insert_self _ _⟩
  refine ⟨a, ha a₀ (Finset.mem_insert_self _ _), fun y hy => ?_⟩
  have hroot (r : Ω) (hr : r ∈ f.aroots Ω) :
      O.valuation ((y - r) - (algebraMap K Ω a - r)) < O.valuation (algebraMap K Ω a - r) := by
    have hr' := Multiset.mem_toFinset.2 hr
    have h1 := ha (α r) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem α hr'))
    have h2 : O.valuation (algebraMap K Ω a - r) = O.valuation (r - algebraMap K Ω (α r)) := by
      rw [Valuation.map_sub_swap, show r - algebraMap K Ω a = (r - algebraMap K Ω (α r)) -
        ((x - algebraMap K Ω (α r)) - (x - algebraMap K Ω a)) by ring]
      exact Valuation.map_sub_eq_of_lt_left _
        ((O.valuation.map_sub_le le_rfl h1).trans_lt (hα r hr'))
    rw [h2, show y - r - (algebraMap K Ω a - r) =
      (x - algebraMap K Ω a) - (x - y) by ring]
    exact (O.valuation.map_sub_le h1 (hy.trans h1)).trans_lt (hα r hr')
  have h1 := valuation_multiset_prod_sub_lt O.valuation (f.aroots Ω) hroot
  have heval (z : Ω) : aeval z f =
      algebraMap K Ω f.leadingCoeff * ((f.aroots Ω).map fun r => z - r).prod := by
    have h2 := (IsAlgClosed.splits (f.map (algebraMap K Ω))).eval_eq_prod_roots z
    rwa [eval_map_algebraMap, leadingCoeff_map] at h2
  have hlc : 0 < O.valuation (algebraMap K Ω f.leadingCoeff) :=
    pos_iff_ne_zero.2 (O.valuation.ne_zero_iff.2
      ((_root_.map_ne_zero _).2 (leadingCoeff_ne_zero.2 hf)))
  have heval' : algebraMap K Ω (f.eval a) = aeval (algebraMap K Ω a) f := by
    rw [aeval_algebraMap_apply, coe_aeval_eq_eval]
  rw [heval', heval, heval, ← mul_sub, map_mul, map_mul]
  exact mul_lt_mul_of_pos_left h1 hlc

end P0086.Tame
