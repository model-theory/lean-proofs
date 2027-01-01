module

public import Formalized.P0021.Subsets.Scalars

/-!
# Correspondences that commute with scalars are scalars

Let `V` be the strongly minimal group that contains the open unit ball of `K` by the homomorphism
`γ` (`P0021.ScalarGroup`). Let `H₁` and `H₂` be finite correspondences of `V` that represent two
scalars `l₁` and `l₂` with `0 < v (l₁ - l₂) < 1`, and let `H` be a finite correspondence that
commutes with `H₁` and with `H₂`: the two compositions have a common value at every element. All
correspondences are definable in `K`. We prove that `H` represents a scalar
(`P0021.ScalarGroup.exists_rep_of_same`).

Near `0` the correspondence `H` is given by a definable additive map `φ`, that is, `H` contains the
pairs `(γ s, γ (φ s))`. The set `F` of all `l` with `φ (l * s) = l * φ s` for all `s` near `0` is a
definable subring of `K`. It contains `l₁` and `l₂`, hence all powers of `l₁ - l₂`, so it is
infinite, and it contains a ball. It follows that `F = K`. The neighbourhood of `0` in which this
equation holds depends on `l`, but there is one neighbourhood for almost all elements `l` of the
open unit ball (`P0021.exists_gen_mem`), and hence for all of them, because `φ` is additive. If we
fix `s₀ ≠ 0` in this neighbourhood, then `φ (l * s₀) = l * φ s₀` for all `l` in the ball, and so `φ`
is the multiplication by `φ s₀ / s₀` near `0`.
-/

@[expose] public section

open Set Filter FirstOrder FirstOrder.Language TauCeti P0021.Correspondence

universe u u' v' w'

namespace P0021

namespace ScalarGroup

variable {K : Type u} [Field K] [ValuedField K] [IsAlgClosed K] {L' : Language.{u', v'}}
  {M : Type w'} [L'.Structure M] [PlotSpace valLang K M] [IsInduced K L' M] [IsSort valLang K M]
  {S : ScalarGroup K L' M} {H H₁ H₂ : Subgroup (S.V × S.V)} {l₁ l₂ : K}

omit [IsAlgClosed K] [IsInduced K L' M] [IsSort valLang K M] in
/-- The composition of two correspondences that are definable in `K` is definable in `K`. -/
theorem def_comp (hH : DefSet[K] (H : Set (S.V × S.V))) (hH₁ : DefSet[K] (H₁ : Set (S.V × S.V))) :
    DefSet[K] (Correspondence.comp H H₁ : Set (S.V × S.V)) := by
  have h₁ : Def[K] fun p : S.V × S.V => p ∈ H := hH
  have h₂ : Def[K] fun p : S.V × S.V => p ∈ H₁ := hH₁
  refine .exists_sort (.and ?_ ?_)
  · exact h₂.comp (g := fun q : (S.V × S.V) × S.V => (q.1.1, q.2)) (by fun_prop)
  · exact h₁.comp (g := fun q : (S.V × S.V) × S.V => (q.2, q.1.2)) (by fun_prop)

/-- **The local map of a correspondence.** Near `0` a finite correspondence that is definable in `K`
is given by a definable additive map `φ` that is continuous at `0`. -/
theorem exists_local_map (hH : DefSet[K] (H : Set (S.V × S.V))) (h : IsFinite H) :
    ∃ (φ : K → K) (ρ : Γ K), ρ ≠ 0 ∧ Def[K] φ ∧ (∀ s, v s < ρ → (S.γ s, S.γ (φ s)) ∈ H) ∧
      (∀ s t, v s < ρ → v t < ρ → φ (s + t) = φ s + φ t) ∧
      ∀ δ : Γ K, δ ≠ 0 → ∃ ρ' : Γ K, ρ' ≠ 0 ∧ ∀ s, v s < ρ' → v (φ s) < δ := by
  classical
  have hH' : Def[K] fun p : S.V × S.V => p ∈ H := hH
  obtain ⟨δ₀, hδ₀, hδ₁, huniq⟩ := exists_radius_unique h
  obtain ⟨ρ, hρ, hρ₁, hex⟩ := exists_near hH h hδ₀
  choose! φ hφ using hex
  have hφ₀ {s t : K} (hs : v s < ρ) (ht : v t < δ₀) (hst : (S.γ s, S.γ t) ∈ H) : t = φ s :=
    huniq _ _ _ ht (hφ s hs).1.2 hst (hφ s hs).2
  let φ' (s : K) : K := if v s < ρ then φ s else 0
  have hφ' {s : K} (hs : v s < ρ) : φ' s = φ s := by simp only [φ', hs, ite_true]
  refine ⟨φ', ρ, hρ, ?_, fun s hs => ?_, fun s t hs ht => ?_, fun δ hδ => ?_⟩
  · have h₁ : Def[K] fun p : K × K => (v p.1 < ρ ∧ v p.2 < δ₀ ∧ (S.γ p.1, S.γ p.2) ∈ H) ∨
        (¬ v p.1 < ρ ∧ 0 = p.2) := by
      refine .or (.and (by fun_prop) (.and (by fun_prop) ?_)) (.and (by fun_prop) ?_)
      · exact hH'.comp (g := fun p : K × K => (S.γ p.1, S.γ p.2)) (by fun_prop)
      · exact .eq_sort (.const_sort 0) .snd
    refine .of_graph_sort ((congrArg Def[K] (funext fun p => propext ?_)).mp h₁)
    by_cases hp : v p.1 < ρ
    · simp only [hp, true_and, not_true_eq_false, false_and, or_false, hφ' hp]
      constructor
      · exact fun h₂ => (hφ₀ hp h₂.1 h₂.2).symm
      · intro h₂
        rw [← h₂]
        exact ⟨(hφ _ hp).1.2, (hφ _ hp).2⟩
    · simp only [hp, false_and, not_false_eq_true, true_and, false_or, φ', ite_false]
  · rw [hφ' hs]
    exact (hφ s hs).2
  · have hst : v (s + t) < ρ := v.map_add_lt hs ht
    rw [hφ' hs, hφ' ht, hφ' hst]
    refine (hφ₀ hst (v.map_add_lt (hφ s hs).1.2 (hφ t ht).1.2) ?_).symm
    rw [S.γ_add _ _ (hs.trans_le hρ₁) (ht.trans_le hρ₁), S.γ_add _ _ (hφ s hs).1.1 (hφ t ht).1.1]
    exact H.mul_mem (hφ s hs).2 (hφ t ht).2
  · obtain ⟨ρ', hρ', -, h₁⟩ := exists_near hH h (δ := min δ δ₀) (by simp [min_eq_iff, hδ, hδ₀])
    refine ⟨min ρ ρ', by simp [min_eq_iff, hρ, hρ'], fun s hs => ?_⟩
    rw [lt_min_iff] at hs
    obtain ⟨t, ⟨-, ht⟩, hst⟩ := h₁ s hs.2
    rw [lt_min_iff] at ht
    rw [hφ' hs.1, ← hφ₀ hs.1 ht.2 hst]
    exact ht.1

/-- If a finite correspondence commutes with a correspondence that represents the scalar `l₁`, then
its local map commutes with the multiplication by `l₁` near `0`. -/
theorem exists_forall_map_mul (hH : DefSet[K] (H : Set (S.V × S.V))) (h : IsFinite H)
    (hH₁ : DefSet[K] (H₁ : Set (S.V × S.V))) (h₁ : IsFinite H₁) (hl₁ : S.Rep H₁ l₁)
    (hc : Same (Correspondence.comp H H₁) (Correspondence.comp H₁ H)) {φ : K → K} {ρ : Γ K}
    (hρ : ρ ≠ 0) (hφ : ∀ s, v s < ρ → (S.γ s, S.γ (φ s)) ∈ H)
    (hφc : ∀ δ : Γ K, δ ≠ 0 → ∃ ρ' : Γ K, ρ' ≠ 0 ∧ ∀ s, v s < ρ' → v (φ s) < δ) :
    ∃ r : Γ K, r ≠ 0 ∧ ∀ s, v s < r → φ (l₁ * s) = l₁ * φ s := by
  have hJ : IsFinite (Correspondence.comp H H₁ ⊓ Correspondence.comp H₁ H) :=
    (h.comp h₁).of_le inf_le_left hc
  have hJd : DefSet[K] ((Correspondence.comp H H₁ ⊓ Correspondence.comp H₁ H :
      Subgroup (S.V × S.V)) : Set (S.V × S.V)) := .and (def_comp hH hH₁) (def_comp hH₁ hH)
  obtain ⟨δ₁, hδ₁, hl₁⟩ := hl₁
  obtain ⟨δa, hδa, -, ha⟩ := exists_radius_unique (h.comp h₁)
  obtain ⟨δb, hδb, -, hb⟩ := exists_radius_unique (h₁.comp h)
  obtain ⟨ρJ, hρJ, -, hJ'⟩ := exists_near hJd hJ (δ := min δa δb) (by simp [min_eq_iff, *])
  -- the conditions on `s`
  obtain ⟨ρ₁, hρ₁, h₂⟩ := hφc δ₁ hδ₁
  obtain ⟨δ₂, hδ₂, h₃⟩ := exists_radius_mul l₁ hδb
  obtain ⟨ρ₂, hρ₂, h₄⟩ := hφc δ₂ hδ₂
  obtain ⟨ρ₃, hρ₃, h₅⟩ := hφc δa hδa
  obtain ⟨ρ₄, hρ₄, h₆⟩ := exists_radius_mul l₁ (δ := min ρ ρ₃) (by simp [min_eq_iff, *])
  refine ⟨min (min (min ρJ ρ) (min δ₁ ρ₁)) (min ρ₂ ρ₄), by simp [min_eq_iff, *], fun s hs => ?_⟩
  simp only [lt_min_iff] at hs h₆
  obtain ⟨⟨⟨hs₁, hs₂⟩, hs₃, hs₄⟩, hs₅, hs₆⟩ := hs
  obtain ⟨y, ⟨-, hy⟩, hyJ⟩ := hJ' s hs₁
  rw [lt_min_iff] at hy
  have e₁ : y = φ (l₁ * s) := ha _ _ _ hy.1 (h₅ _ (h₆ s hs₆).2) hyJ.1
    ⟨_, hl₁ s hs₃, hφ _ (h₆ s hs₆).1⟩
  have e₂ : y = l₁ * φ s := hb _ _ _ hy.2 (h₃ _ (h₄ s hs₅)) hyJ.2
    ⟨_, hφ s hs₂, hl₁ _ (h₂ s hs₄)⟩
  exact e₁.symm.trans e₂

/-- **Correspondences that commute with scalars are scalars.** Let `H` be a finite correspondence
that commutes with two finite correspondences that represent scalars `l₁` and `l₂` with
`0 < v (l₁ - l₂) < 1`. Then `H` represents a scalar. -/
theorem exists_rep_of_same (hH : DefSet[K] (H : Set (S.V × S.V))) (h : IsFinite H)
    (hH₁ : DefSet[K] (H₁ : Set (S.V × S.V))) (h₁ : IsFinite H₁) (hl₁ : S.Rep H₁ l₁)
    (hH₂ : DefSet[K] (H₂ : Set (S.V × S.V))) (h₂ : IsFinite H₂) (hl₂ : S.Rep H₂ l₂)
    (hl : l₁ ≠ l₂) (hl' : v (l₁ - l₂) < 1)
    (hc₁ : Same (Correspondence.comp H H₁) (Correspondence.comp H₁ H))
    (hc₂ : Same (Correspondence.comp H H₂) (Correspondence.comp H₂ H)) : ∃ l, S.Rep H l := by
  obtain ⟨φ, ρ, hρ, hφd, hφ, hφadd, hφc⟩ := exists_local_map hH h
  -- the ring of the scalars that commute with `φ` near `0`
  let F : Subring K :=
    { carrier := {l | ∃ r : Γ K, r ≠ 0 ∧ ∀ s, v s < r → φ (l * s) = l * φ s}
      mul_mem' := by
        rintro a b ⟨r, hr, ha⟩ ⟨r', hr', hb⟩
        obtain ⟨δ, hδ, h₃⟩ := exists_radius_mul b hr
        refine ⟨min r' δ, by simp [min_eq_iff, *], fun s hs => ?_⟩
        rw [lt_min_iff] at hs
        rw [mul_assoc, ha _ (h₃ s hs.2), hb s hs.1, mul_assoc]
      one_mem' := ⟨1, one_ne_zero, fun s _ => by simp⟩
      add_mem' := by
        rintro a b ⟨r, hr, ha⟩ ⟨r', hr', hb⟩
        obtain ⟨δ, hδ, h₃⟩ := exists_radius_mul a hρ
        obtain ⟨δ', hδ', h₄⟩ := exists_radius_mul b hρ
        refine ⟨min (min r r') (min δ δ'), by simp [min_eq_iff, *], fun s hs => ?_⟩
        simp only [lt_min_iff] at hs
        rw [add_mul, hφadd _ _ (h₃ s hs.2.1) (h₄ s hs.2.2), ha s hs.1.1, hb s hs.1.2, add_mul]
      zero_mem' := by
        refine ⟨1, one_ne_zero, fun s _ => ?_⟩
        have h₃ := hφadd 0 0 (by simpa [pos_iff_ne_zero] using hρ)
          (by simpa [pos_iff_ne_zero] using hρ)
        rw [add_zero, left_eq_add] at h₃
        rw [zero_mul, zero_mul, h₃]
      neg_mem' := by
        rintro a ⟨r, hr, ha⟩
        obtain ⟨δ, hδ, h₃⟩ := exists_radius_mul a hρ
        refine ⟨min r δ, by simp [min_eq_iff, *], fun s hs => ?_⟩
        rw [lt_min_iff] at hs
        have h₄ := hφadd (a * s) (-(a * s)) (h₃ s hs.2) (by
          rw [Valuation.map_neg]; exact h₃ s hs.2)
        have h₅ := hφadd 0 0 (by simpa [pos_iff_ne_zero] using hρ)
          (by simpa [pos_iff_ne_zero] using hρ)
        rw [add_zero, left_eq_add] at h₅
        rw [add_neg_cancel, h₅, ha s hs.1] at h₄
        rw [neg_mul, neg_mul]
        exact (neg_eq_of_add_eq_zero_right h₄.symm).symm }
  have hF {l : K} : l ∈ F ↔ ∃ r : Γ K, r ≠ 0 ∧ ∀ s, v s < r → φ (l * s) = l * φ s := Iff.rfl
  have hFd : DefSet[K] (F : Set K) := by
    change Def[K] fun l => ∃ r : Γ K, r ≠ 0 ∧ ∀ s, v s < r → φ (l * s) = l * φ s
    fun_prop
  -- it is infinite, so it contains a ball
  have hx : l₁ - l₂ ∈ F := F.sub_mem (exists_forall_map_mul hH h hH₁ h₁ hl₁ hc₁ hρ hφ hφc)
    (exists_forall_map_mul hH h hH₂ h₂ hl₂ hc₂ hρ hφ hφc)
  have hinf : (F : Set K).Infinite := by
    refine (Set.infinite_range_of_injective (f := fun n : ℕ => (l₁ - l₂) ^ n)
      fun i j hij => ?_).mono (by rintro _ ⟨n, rfl⟩; exact F.pow_mem hx n)
    have h₃ : v (l₁ - l₂) ^ i = v (l₁ - l₂) ^ j := by
      rw [← map_pow, ← map_pow]
      exact congrArg v hij
    exact (pow_right_strictAnti₀ (v_pos (sub_ne_zero.2 hl)) hl').injective h₃
  obtain ⟨ρF, hρF, hball⟩ := exists_ball_subset_of_addSubgroup (H := F.toAddSubgroup) hFd hinf
  -- so it is the whole field
  have htop (l : K) : l ∈ F := by
    obtain ⟨δ, hδ, h₃⟩ := exists_radius_mul l hρF
    obtain ⟨b, hb₀, hb⟩ := exists_ne_zero_v_lt (K := K) (δ := min ρF δ) (by simp [min_eq_iff, *])
    rw [lt_min_iff] at hb
    obtain ⟨r, hr, h₄⟩ := hF.1 (hball b hb.1)
    obtain ⟨r', hr', h₅⟩ := hF.1 (hball (l * b) (h₃ b hb.2))
    obtain ⟨r'', hr'', h₆⟩ := exists_radius_mul b⁻¹ (δ := min r r') (by simp [min_eq_iff, *])
    refine ⟨r'', hr'', fun s hs => ?_⟩
    have hs' := lt_min_iff.1 (h₆ s hs)
    have e₁ := h₄ _ hs'.1
    have e₂ := h₅ _ hs'.2
    rw [mul_inv_cancel_left₀ hb₀] at e₁
    rw [mul_assoc, mul_inv_cancel_left₀ hb₀] at e₂
    rw [e₂, e₁, mul_assoc]
  -- one neighbourhood for almost all scalars in the ball
  obtain ⟨c, hc⟩ := exists_gen_mem (C := fun l => {c | ∀ s, v s * c < 1 → φ (l * s) = l * φ s})
    (.ofPred (by fun_prop)) (fun l c hc c' hcc' s hs =>
      hc s ((mul_le_mul_right hcc' _).trans_lt hs)) (fun l => by
      obtain ⟨r, hr, h₃⟩ := hF.1 (htop l)
      refine ⟨r⁻¹, fun s hs => h₃ s ?_⟩
      rwa [← div_eq_mul_inv, div_lt_one₀ (pos_iff_ne_zero.2 hr)] at hs) 0
  have hc' : ∀ᶠ l in ballFilter K, ∀ s, v s * c < 1 → φ (l * s) = l * φ s := hc
  -- hence for all scalars in the ball
  have hall (l : K) (hl : v l < 1) (s : K) (hs : v s * c < 1) (hs' : v s < ρ) :
      φ (l * s) = l * φ s := by
    obtain ⟨a, ha, ha', ha₁⟩ :=
      (hc'.and (((eventually_ball_add_iff hl).2 hc').and eventually_ball)).exists
    have hsmall {a : K} (ha : v a < 1) : v (a * s) < ρ := by
      rw [map_mul]
      exact (mul_le_of_le_one_left' ha.le).trans_lt hs'
    have e₁ := ha' s hs
    rw [add_mul, hφadd _ _ (hsmall ha₁) (hsmall hl), ha s hs, add_mul] at e₁
    exact add_left_cancel e₁
  obtain ⟨s₀, hs₀, hs₀'⟩ := exists_ne_zero_v_lt (K := K) (δ := min ρ (max c 1)⁻¹)
    (by simp [min_eq_iff, hρ, (lt_max_of_lt_right one_pos : 0 < max c 1).ne'])
  rw [lt_min_iff] at hs₀'
  have hs₁ : v s₀ * c < 1 := by
    have hpos : 0 < max c 1 := lt_max_of_lt_right one_pos
    have h₃ := hs₀'.2
    rw [← one_div, lt_div_iff₀ hpos] at h₃
    exact (mul_le_mul_right (le_max_left c 1) _).trans_lt h₃
  refine ⟨φ s₀ / s₀, v s₀, v_ne_zero hs₀, fun t ht => ?_⟩
  have e₁ := hall (t / s₀) (by rw [map_div₀]; exact (div_lt_one₀ (v_pos hs₀)).2 ht) s₀ hs₁ hs₀'.1
  rw [div_mul_cancel₀ _ hs₀] at e₁
  have e₂ : φ s₀ / s₀ * t = φ t := by rw [e₁]; ring
  rw [e₂]
  exact hφ t (ht.trans hs₀'.1)

end ScalarGroup

end P0021
