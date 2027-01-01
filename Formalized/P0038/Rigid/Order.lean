module

public import Formalized.P0038.Hughes.Defs
public import Mathlib.Topology.Algebra.Order.Group
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Left-invariant orders on locally indicable groups

A locally indicable group `G` has a linear order that is invariant under multiplication from the
left and that has the following property: for every nontrivial finitely generated subgroup `K` there
is a nontrivial homomorphism `h : K → ℝ` such that `h k > 0` implies `k > 1`
(`P0038.exists_positive`). We describe the order by the set `P` of the elements that are larger than
`1`.

*Proof.* For a finite subset `E` of `G` there is a set `P_E` that has all the properties as far as
they concern elements of `E` (`P0038.exists_approx`): we choose a nontrivial homomorphism
`h₀ : ⟨E⟩ → ℤ`, and decide by the sign of `h₀ e` whether `e` is positive. For the remaining elements
of `E`, those with `h₀ e = 0`, we do the same again. Then we go to the limit along an ultrafilter on
the set of the finite subsets of `G`. The homomorphisms on a finitely generated subgroup `K` are
normalized such that the largest absolute value on a finite set of generators is `1`. So their
values at an element of `K` are bounded, and they have a limit.
-/

@[expose] public section

universe u

open Filter Topology

namespace P0038

variable {G : Type u} [Group G]

/-- The function `h` on `G` is a homomorphism from the subgroup `K` to the additive group of the
real numbers. -/
def IsHomOn (K : Subgroup G) (h : G → ℝ) : Prop := ∀ a ∈ K, ∀ b ∈ K, h (a * b) = h a + h b

namespace IsHomOn

variable {K : Subgroup G} {h : G → ℝ} (hh : IsHomOn K h)

include hh

theorem map_one : h 1 = 0 := by
  have h₁ := hh 1 K.one_mem 1 K.one_mem
  rw [mul_one] at h₁
  linarith

theorem map_inv {a : G} (ha : a ∈ K) : h a⁻¹ = -h a := by
  have h₁ := hh a ha a⁻¹ (K.inv_mem ha)
  rw [mul_inv_cancel, hh.map_one] at h₁
  linarith

theorem mono {K' : Subgroup G} (hK : K' ≤ K) : IsHomOn K' h :=
  fun a ha b hb => hh a (hK ha) b (hK hb)

theorem map_pow {a : G} (ha : a ∈ K) (n : ℕ) : h (a ^ n) = n * h a := by
  induction n with
  | zero => rw [pow_zero, hh.map_one, Nat.cast_zero, zero_mul]
  | succ n ih =>
    rw [pow_succ, hh _ (K.pow_mem ha n) _ ha, ih]
    push_cast
    ring

theorem map_zpow {a : G} (ha : a ∈ K) (n : ℤ) : h (a ^ n) = n * h a := by
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast, hh.map_pow ha, Int.cast_natCast]
  · rw [zpow_neg, zpow_natCast, hh.map_inv (K.pow_mem ha n), hh.map_pow ha]
    push_cast
    ring

theorem eq_zero_of_closure {X : Set G} (hX : X ⊆ K) (h₀ : ∀ x ∈ X, h x = 0) {k : G}
    (hk : k ∈ Subgroup.closure X) : h k = 0 := by
  have hXK : Subgroup.closure X ≤ K := (Subgroup.closure_le K).2 hX
  induction hk using Subgroup.closure_induction with
  | mem x hx => exact h₀ x hx
  | one => exact hh.map_one
  | mul x y hx hy hx' hy' => rw [hh x (hXK hx) y (hXK hy), hx', hy', add_zero]
  | inv x hx hx' => rw [hh.map_inv (hXK hx), hx', neg_zero]

end IsHomOn

/-- The approximation of the order for a finite subset `E` of `G`. -/
theorem exists_approx (hG : LocallyIndicable G) (E : Finset G) (hE : ∀ e ∈ E, e⁻¹ ∈ E) :
    ∃ P : Set G, 1 ∉ P ∧ (∀ a ∈ P, ∀ b ∈ P, a * b ∈ E → a * b ∈ P) ∧ P ⊆ E ∧
      (∀ e ∈ E, e ≠ 1 → e ∈ P ∨ e⁻¹ ∈ P) ∧
      ∀ X : Set G, X ⊆ E → (∃ x ∈ X, x ≠ 1) → ∃ h : G → ℝ, IsHomOn (Subgroup.closure X) h ∧
        (∃ x ∈ X, h x ≠ 0) ∧ ∀ k ∈ Subgroup.closure X, k ∈ E → 0 < h k → k ∈ P := by
  classical
  induction hn : E.card using Nat.strong_induction_on generalizing E with
  | _ n ih =>
  subst hn
  by_cases h₁ : ∀ e ∈ E, e = 1
  · refine ⟨∅, Set.notMem_empty _, fun a ha => absurd ha (Set.notMem_empty a),
      Set.empty_subset _, fun e he he' => absurd (h₁ e he) he', ?_⟩
    rintro X hX ⟨x, hx, hx'⟩
    exact absurd (h₁ x (hX hx)) hx'
  push Not at h₁
  obtain ⟨e₀, he₀, he₀'⟩ := h₁
  set L : Subgroup G := Subgroup.closure (E : Set G) with hL
  have hEL : ∀ {e}, e ∈ E → e ∈ L := fun he => Subgroup.subset_closure he
  obtain ⟨φ, hφ⟩ := hG L (inferInstanceAs (IsMulFG (Subgroup.closure (E : Set G)))) fun h =>
    he₀' (Subgroup.mem_bot.1 (h ▸ hEL he₀))
  let h₀ : G → ℝ := fun g => if hg : g ∈ L then ((φ ⟨g, hg⟩).toAdd : ℝ) else 0
  have h₀' : ∀ {g} (hg : g ∈ L), h₀ g = ((φ ⟨g, hg⟩).toAdd : ℝ) := fun hg => dite_eq_left hg
  have hh₀ : IsHomOn L h₀ := fun a ha b hb => by
    rw [h₀' ha, h₀' hb, h₀' (L.mul_mem ha hb), ← Int.cast_add, ← toAdd_mul, ← map_mul]
    rfl
  have h₂ : ∃ e ∈ E, h₀ e ≠ 0 := by
    by_contra! h
    obtain ⟨⟨g, hg⟩, hg'⟩ := hφ (.ofAdd 1)
    have h₃ := hh₀.eq_zero_of_closure (X := E) (fun e he => hEL he) h hg
    rw [h₀' hg, hg'] at h₃
    simp at h₃
  obtain ⟨e₁, he₁, he₁'⟩ := h₂
  let E' : Finset G := E.filter fun e => h₀ e = 0
  have hE' : ∀ {e}, e ∈ E' ↔ e ∈ E ∧ h₀ e = 0 := Finset.mem_filter
  obtain ⟨P, hP₁, hP₂, hP₃, hP₄, hP₅⟩ := ih E'.card
    (Finset.card_lt_card ⟨Finset.filter_subset _ _, fun h => he₁' (hE'.1 (h he₁)).2⟩) E'
    (fun e he => hE'.2 ⟨hE e (hE'.1 he).1, by
      rw [hh₀.map_inv (hEL (hE'.1 he).1), (hE'.1 he).2, neg_zero]⟩) rfl
  refine ⟨{e | e ∈ E ∧ 0 < h₀ e} ∪ P, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (h | h)
    · exact h.2.ne' hh₀.map_one
    · exact hP₁ h
  · have h₃ : ∀ a ∈ {e | e ∈ E ∧ 0 < h₀ e} ∪ P, a ∈ E ∧ 0 ≤ h₀ a ∧ (h₀ a = 0 → a ∈ P) := by
      rintro a (h | h)
      · exact ⟨h.1, h.2.le, fun h' => absurd h' h.2.ne'⟩
      · exact ⟨(hE'.1 (hP₃ h)).1, (hE'.1 (hP₃ h)).2.ge, fun _ => h⟩
    intro a ha b hb hab
    obtain ⟨ha₁, ha₂, ha₃⟩ := h₃ a ha
    obtain ⟨hb₁, hb₂, hb₃⟩ := h₃ b hb
    have h₄ := hh₀ a (hEL ha₁) b (hEL hb₁)
    obtain h | h := (add_nonneg ha₂ hb₂).lt_or_eq
    · exact Or.inl ⟨hab, h₄ ▸ h⟩
    · have ha₀ : h₀ a = 0 := by linarith
      have hb₀ : h₀ b = 0 := by linarith
      exact Or.inr (hP₂ a (ha₃ ha₀) b (hb₃ hb₀) (hE'.2 ⟨hab, by rw [h₄, ha₀, hb₀, add_zero]⟩))
  · rintro a (h | h)
    exacts [h.1, (hE'.1 (hP₃ h)).1]
  · intro e he he'
    obtain h | h | h := lt_trichotomy (h₀ e) 0
    · exact Or.inr (Or.inl ⟨hE e he, by rw [hh₀.map_inv (hEL he)]; linarith⟩)
    · exact (hP₄ e (hE'.2 ⟨he, h⟩) he').imp Or.inr Or.inr
    · exact Or.inl (Or.inl ⟨he, h⟩)
  · intro X hX hX'
    have hXL : Subgroup.closure X ≤ L := Subgroup.closure_mono hX
    by_cases h : ∃ x ∈ X, h₀ x ≠ 0
    · exact ⟨h₀, hh₀.mono hXL, h, fun k _ hk hk' => Or.inl ⟨hk, hk'⟩⟩
    · push Not at h
      obtain ⟨h', hh', hx, hP⟩ := hP₅ X (fun x hx => hE'.2 ⟨hX hx, h x hx⟩) hX'
      exact ⟨h', hh', hx, fun k hk hkE hk' => Or.inr (hP k hk (hE'.2 ⟨hkE,
        hh₀.eq_zero_of_closure (fun x hx => hEL (hX hx)) h hk⟩) hk')⟩

/-- The same with a homomorphism whose largest absolute value on `X` is `1`. -/
theorem exists_normalized {E P : Set G} (X : Finset G)
    (h : ∃ h : G → ℝ, IsHomOn (Subgroup.closure X) h ∧ (∃ x ∈ X, h x ≠ 0) ∧
      ∀ k ∈ Subgroup.closure X, k ∈ E → 0 < h k → k ∈ P) :
    ∃ h : G → ℝ, IsHomOn (Subgroup.closure X) h ∧ (∀ x ∈ X, |h x| ≤ 1) ∧ (∃ x ∈ X, |h x| = 1) ∧
      ∀ k ∈ Subgroup.closure X, k ∈ E → 0 < h k → k ∈ P := by
  obtain ⟨h, hh, ⟨x₀, hx₀, hx₀'⟩, hP⟩ := h
  obtain ⟨x₁, hx₁, hx₁'⟩ := X.exists_max_image (fun x => |h x|) ⟨x₀, hx₀⟩
  have h₀ : 0 < |h x₁| := (abs_pos.2 hx₀').trans_le (hx₁' x₀ hx₀)
  refine ⟨fun g => h g / |h x₁|, fun a ha b hb => ?_, fun x hx => ?_, ⟨x₁, hx₁, ?_⟩,
    fun k hk hkE hk' => hP k hk hkE ((div_pos_iff_of_pos_right h₀).1 hk')⟩
  · change h (a * b) / _ = h a / _ + h b / _
    rw [hh a ha b hb, add_div]
  · change |h x / _| ≤ 1
    rw [abs_div, abs_abs]
    exact (div_le_one h₀).2 (hx₁' x hx)
  · change |h x₁ / _| = 1
    rw [abs_div, abs_abs, div_self h₀.ne']

/-- **Locally indicable groups have left-invariant orders.** There is a set `P` of positive elements
such that for every nontrivial finitely generated subgroup `K` there is a nontrivial homomorphism
`h : K → ℝ` such that `h k > 0` implies `k ∈ P`. -/
theorem exists_positive (hG : LocallyIndicable G) :
    ∃ P : Set G, 1 ∉ P ∧ (∀ a ∈ P, ∀ b ∈ P, a * b ∈ P) ∧ (∀ g, g ≠ 1 → g ∈ P ∨ g⁻¹ ∈ P) ∧
      ∀ K : Subgroup G, K.FG → K ≠ ⊥ → ∃ h : G → ℝ, IsHomOn K h ∧ (∃ k ∈ K, h k ≠ 0) ∧
        ∀ k ∈ K, 0 < h k → k ∈ P := by
  classical
  let E : Finset G → Finset G := fun F => F ∪ F.image (·⁻¹)
  have hE : ∀ F, ∀ e ∈ E F, e⁻¹ ∈ E F := fun F e he => by
    obtain he | he := Finset.mem_union.1 he
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)
    · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 he
      exact Finset.mem_union_left _ (by rwa [inv_inv])
  choose P hP₁ hP₂ _ hP₄ hP₅ using fun F => exists_approx hG (E F) (hE F)
  let U : Ultrafilter (Finset G) := Ultrafilter.of atTop
  have hU : ∀ g, ∀ᶠ F in U, g ∈ E F := fun g =>
    Ultrafilter.of_le atTop ((eventually_ge_atTop {g}).mono fun F hF =>
      Finset.mem_union_left _ (hF (Finset.mem_singleton_self g)))
  refine ⟨{g | ∀ᶠ F in U, g ∈ P F}, fun h => ?_, fun a ha b hb => ?_, fun g hg => ?_, ?_⟩
  · obtain ⟨F, hF⟩ := h.exists
    exact hP₁ F hF
  · filter_upwards [ha, hb, hU (a * b)] with F ha hb hab using hP₂ F a ha b hb hab
  · exact Ultrafilter.eventually_or.1 ((hU g).mono fun F hF => hP₄ F g hF hg)
  · intro K hK hK'
    obtain ⟨X, rfl⟩ := Subgroup.exists_of_isMulFG (H := K)
    have hX : ∃ x ∈ X, x ≠ 1 := by
      by_contra! h
      exact hK' ((Subgroup.closure_eq_bot_iff).2 fun x hx => h x hx)
    have h₁ : ∀ F, ∃ h : G → ℝ, (X : Set G) ⊆ E F → IsHomOn (Subgroup.closure X) h ∧
        (∀ x ∈ X, |h x| ≤ 1) ∧ (∃ x ∈ X, |h x| = 1) ∧
        ∀ k ∈ Subgroup.closure X, k ∈ E F → 0 < h k → k ∈ P F := fun F => by
      by_cases h : (X : Set G) ⊆ E F
      · obtain ⟨h', hh'⟩ := exists_normalized (E := E F) X (hP₅ F X h hX)
        exact ⟨h', fun _ => hh'⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose h hh using h₁
    have hXU : ∀ᶠ F in U, (X : Set G) ⊆ E F := (Finset.eventually_all X).2 fun x _ => hU x
    have hh₁ : ∀ᶠ F in U, IsHomOn (Subgroup.closure X) (h F) := hXU.mono fun F hF => (hh F hF).1
    -- the values are bounded, and so they have a limit
    have h₂ : ∀ k ∈ Subgroup.closure (X : Set G), ∃ M : ℝ, ∀ᶠ F in U, |h F k| ≤ M := by
      intro k hk
      induction hk using Subgroup.closure_induction with
      | mem x hx => exact ⟨1, hXU.mono fun F hF => (hh F hF).2.1 x hx⟩
      | one => exact ⟨0, hh₁.mono fun F hF => by rw [hF.map_one, abs_zero]⟩
      | mul x y hx hy hx' hy' =>
        obtain ⟨⟨M, hM⟩, M', hM'⟩ := hx', hy'
        refine ⟨M + M', ?_⟩
        filter_upwards [hM, hM', hh₁] with F h h' hF
        rw [hF x hx y hy]
        exact (abs_add_le _ _).trans (add_le_add h h')
      | inv x hx hx' =>
        obtain ⟨M, hM⟩ := hx'
        refine ⟨M, ?_⟩
        filter_upwards [hM, hh₁] with F h hF
        rwa [hF.map_inv hx, abs_neg]
    have h₃ : ∀ k, ∃ L : ℝ, k ∈ Subgroup.closure (X : Set G) →
        Tendsto (fun F => h F k) U (𝓝 L) := fun k => by
      by_cases hk : k ∈ Subgroup.closure (X : Set G)
      · obtain ⟨M, hM⟩ := h₂ k hk
        obtain ⟨L, -, hL⟩ := (isCompact_Icc (a := -M) (b := M)).ultrafilter_le_nhds
          (U.map fun F => h F k) (le_principal_iff.2 (hM.mono fun F hF => abs_le.1 hF))
        exact ⟨L, fun _ => hL⟩
      · exact ⟨0, fun h => absurd h hk⟩
    choose L hL using h₃
    refine ⟨L, fun a ha b hb => ?_, ?_, fun k hk hk' => ?_⟩
    · refine tendsto_nhds_unique (hL _ (mul_mem ha hb)) (((hL a ha).add (hL b hb)).congr' ?_)
      filter_upwards [hh₁] with F hF using (hF a ha b hb).symm
    · have h₄ : ∀ᶠ F in U, ∃ x ∈ X, |h F x| = 1 := hXU.mono fun F hF => (hh F hF).2.2.1
      obtain ⟨x, hx, hx'⟩ := (Ultrafilter.eventually_exists_mem_iff X.finite_toSet).1 h₄
      have hxK : x ∈ Subgroup.closure (X : Set G) := Subgroup.subset_closure hx
      refine ⟨x, hxK, fun h0 => ?_⟩
      have h₅ : |L x| = 1 := tendsto_nhds_unique (Tendsto.abs (hL x hxK))
        (tendsto_const_nhds.congr' (hx'.mono fun F hF => hF.symm))
      rw [h0, abs_zero] at h₅
      exact zero_ne_one h₅
    · filter_upwards [hXU, hU k, (hL k hk).eventually (lt_mem_nhds hk')] with F hF hkF h₄
      exact (hh F hF).2.2.2 k hk hkF h₄

end P0038
