module

public import Formalized.P0158.Packing

/-!
# Two random points that know little about each other are not related by a relation with few sets

Let `A` and `B` be random variables on a finite probability space, let `u(A)` and `w(B)` be
functions of them, and let `R` be a relation between the values of `w` and of `u`. Suppose that

* `I(J; B) ≤ a * H(J) + c * H(J | A)` for every random variable `J`, with `a ≤ 1 / 32`;
* if the members of a finite set `T` give different subsets `{v ∈ V | R v t}` of a finite set `V`,
  then `|T| ≤ C * |V| ^ 4 + 1`;
* for every fixed `v`, the probability of `R v (u(A))` is at most `P0158.endEps a c C γ`.

Then the probability of `R (w(B)) (u(A))` is smaller than `γ` (`P0158.prob_lt_of_endEps`).

The proof approximates `u(A)` at the scales `δ_k = exp (-(s₀ + Δ * k))` by members of finite
families (nets) for the distance `P0158.sdist`. If the relation holds, then `w(B)` lies in the set
of the coarsest approximation, or in exactly one of the sets of two approximations that follow
each other. One of these events has a probability that is not small, and this gives much
information about `B`.
-/

@[expose] public section

open Finset FiniteEntropy

namespace FiniteEntropy

variable {Ω ι : Type*} [Fintype Ω] {p : Ω → ℝ}

theorem prob_or_le (hp : ∀ ω, 0 ≤ p ω) (E F : Ω → Prop) [DecidablePred E] [DecidablePred F]
    [DecidablePred fun ω => E ω ∨ F ω] :
    prob p (fun ω => E ω ∨ F ω) ≤ prob p E + prob p F := by
  unfold prob
  rw [← sum_add_distrib]
  refine sum_le_sum fun ω _ => ?_
  have := hp ω
  by_cases hE : E ω <;> by_cases hF : F ω <;> simp [hE, hF, this]

theorem prob_exists_le (hp : ∀ ω, 0 ≤ p ω) (I : Finset ι) (E : ι → Ω → Prop)
    [∀ i, DecidablePred (E i)] [DecidablePred fun ω => ∃ i ∈ I, E i ω] :
    prob p (fun ω => ∃ i ∈ I, E i ω) ≤ ∑ i ∈ I, prob p (E i) := by
  unfold prob
  rw [sum_comm]
  refine sum_le_sum fun ω _ => ?_
  by_cases h : ∃ i ∈ I, E i ω
  · obtain ⟨i, hi, hA⟩ := h
    rw [ite_eq_left ⟨i, hi, hA⟩]
    refine le_trans ?_ (single_le_sum (f := fun i => if E i ω then p ω else 0)
      (fun i _ => by split_ifs <;> simp [hp]) hi)
    simp [hA]
  · rw [ite_eq_right h]
    exact sum_nonneg fun i _ => by split_ifs <;> simp [hp]

/-- The inequality of Markov. -/
theorem mul_prob_le (hp : ∀ ω, 0 ≤ p ω) (f : Ω → ℝ) (hf : ∀ ω, 0 ≤ f ω) (t : ℝ)
    [DecidablePred fun ω => t < f ω] :
    t * prob p (fun ω => t < f ω) ≤ ∑ ω, p ω * f ω := by
  unfold prob
  rw [mul_sum]
  refine sum_le_sum fun ω _ => ?_
  by_cases h : t < f ω
  · rw [ite_eq_left h, mul_comm]
    exact mul_le_mul_of_nonneg_left h.le (hp ω)
  · rw [ite_eq_right h, mul_zero]
    exact mul_nonneg (hp ω) (hf ω)

end FiniteEntropy

namespace P0158

theorem sum_div_two_pow_le {γ : ℝ} (hγ : 0 ≤ γ) (n : ℕ) :
    ∑ k ∈ range n, γ / 2 ^ (k + 2) ≤ γ / 2 := by
  have key : ∑ k ∈ range n, γ / 2 ^ (k + 2) = γ / 2 - γ / 2 ^ (n + 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih]
      field_simp
      ring
  rw [key]
  have : 0 ≤ γ / 2 ^ (n + 1) := by positivity
  linarith

/-- The first scale of the proof of `P0158.prob_lt_of_endEps`. -/
noncomputable def endScale (a c C γ : ℝ) : ℝ :=
  2 * (2 * (a + c) + 1 + Real.log 2 + (a + c) * (1 + Real.log (4 / γ)) +
    2 * a * Real.log ((65536 * C + 1) ^ 2)) + 1

/-- The bound for the probabilities `P[R v (u(A))]` in `P0158.prob_lt_of_endEps`. -/
noncomputable def endEps (a c C γ : ℝ) : ℝ := Real.exp (-endScale a c C γ) * γ / 4

theorem endEps_pos {a c C γ : ℝ} (hγ : 0 < γ) : 0 < endEps a c C γ := by
  unfold endEps
  positivity

variable {Ω 𝒜 ℬ 𝒱 𝒰 : Type*} [Fintype Ω] {p : Ω → ℝ}

open Classical in
theorem prob_le_prob_add_sdist (hp : ∀ ω, 0 ≤ p ω) (W : Ω → 𝒱) (R : 𝒱 → 𝒰 → Prop) (x t : 𝒰) :
    prob p (fun ω => R (W ω) t) ≤ prob p (fun ω => R (W ω) x) + sdist p W R x t := by
  refine (prob_mono hp (G' := fun ω => R (W ω) x ∨ ¬ (R (W ω) x ↔ R (W ω) t))
    fun ω _ h => ?_).trans ((prob_or_le hp _ _).trans (by rw [prob_eq_sdist]))
  by_cases hx : R (W ω) x
  · exact Or.inl hx
  · exact Or.inr fun h' => hx (h'.2 h)

theorem log_one_div_le {γ g : ℝ} (hγ : 0 < γ) (k : ℕ) (h : γ / 2 ^ (k + 2) ≤ g) :
    Real.log (1 / g) ≤ Real.log (4 / γ) + k := by
  have h0 : 0 < γ / 2 ^ (k + 2) := by positivity
  have hg : 0 < g := h0.trans_le h
  have h1 : 1 / g ≤ 2 ^ (k + 2) / γ := by
    have := one_div_le_one_div_of_le h0 h
    rwa [one_div_div] at this
  have h2 := Real.log_le_log (by positivity) h1
  have h3 : Real.log ((2 : ℝ) ^ (k + 2) / γ) = (k + 2 : ℕ) * Real.log 2 - Real.log γ := by
    rw [Real.log_div (by positivity) hγ.ne', Real.log_pow]
  have h4 : Real.log (4 / γ) = 2 * Real.log 2 - Real.log γ := by
    rw [Real.log_div (by norm_num) hγ.ne', show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h5 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have h6 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h7 : (k : ℝ) * Real.log 2 ≤ k := by
    have := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
    linarith
  rw [h3] at h2
  push_cast at h2
  linarith

open Classical in
/-- **Two random points that know little about each other are not related by a relation with few
sets.** -/
theorem prob_lt_of_endEps {a c C γ : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 32) (hc : 0 ≤ c)
    (hC : 0 ≤ C) (hγ : 0 < γ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (A : Ω → 𝒜) (B : Ω → ℬ)
    (u : 𝒜 → 𝒰) (w : ℬ → 𝒱) (R : 𝒱 → 𝒰 → Prop)
    (hE1 : ∀ J : Ω → Option (𝒰 × 𝒰), mi p J B ≤ a * entropy p J + c * condEntropy p J A)
    (hVC : ∀ (V : Finset 𝒱) (T : Finset 𝒰),
      (∀ x ∈ T, ∀ x' ∈ T, (∀ v ∈ V, R v x ↔ R v x') → x = x') →
      (T.card : ℝ) ≤ C * (V.card : ℝ) ^ 4 + 1)
    (hsmall : ∀ v, prob p (fun ω => R v (u (A ω))) ≤ endEps a c C γ) :
    prob p (fun ω => R (w (B ω)) (u (A ω))) < γ := by
  by_contra hcon
  push Not at hcon
  have hγ1 : γ ≤ 1 := hcon.trans (prob_le_one hp hp1 _)
  -- the constants
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℝ, Δ = 2 * (a + c) + 1 := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log (4 / γ) := ⟨_, rfl⟩
  obtain ⟨C₂, hC₂⟩ : ∃ C₂ : ℝ, C₂ = (65536 * C + 1) ^ 2 := ⟨_, rfl⟩
  obtain ⟨lC, hlC⟩ : ∃ lC : ℝ, lC = Real.log C₂ := ⟨_, rfl⟩
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℝ, s₀ = endScale a c C γ := ⟨_, rfl⟩
  have hs₀' : s₀ = 2 * (Δ + Real.log 2 + (a + c) * (1 + L) + 2 * a * lC) + 1 := by
    rw [hs₀, hΔ, hL, hlC, hC₂, endScale]
  have hL0 : 0 ≤ L := by
    rw [hL]
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ hγ]
    linarith
  have hC₂1 : 1 ≤ C₂ := by
    rw [hC₂]
    exact one_le_pow₀ (by linarith)
  have hlC0 : 0 ≤ lC := hlC ▸ Real.log_nonneg hC₂1
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hΔ1 : 1 ≤ Δ := by
    rw [hΔ]
    linarith
  have hQ0 : 0 ≤ (a + c) * (1 + L) := mul_nonneg (by linarith) (by linarith)
  have haC0 : 0 ≤ a * lC := mul_nonneg ha0 hlC0
  have hs₀1 : 1 ≤ s₀ := by
    rw [hs₀']
    nlinarith
  have hsmall' : ∀ v, prob p (fun ω => R v (u (A ω))) ≤ Real.exp (-s₀) * γ / 4 := by
    intro v
    rw [hs₀]
    exact hsmall v
  -- the scales
  obtain ⟨δ, hδ⟩ : ∃ δ : ℕ → ℝ, ∀ k, δ k = Real.exp (-(s₀ + Δ * k)) := ⟨_, fun _ => rfl⟩
  have hsk0 : ∀ k : ℕ, 0 ≤ s₀ + Δ * k := fun k => by
    have : 0 ≤ Δ * k := mul_nonneg (by linarith) (Nat.cast_nonneg k)
    linarith
  have hδ0 : ∀ k, 0 < δ k := fun k => by
    rw [hδ]
    exact Real.exp_pos _
  have hδ1 : ∀ k, δ k ≤ 1 := fun k => by
    rw [hδ]
    calc Real.exp (-(s₀ + Δ * k)) ≤ Real.exp 0 := Real.exp_le_exp.2 (by linarith [hsk0 k])
      _ = 1 := Real.exp_zero
  have hδanti : ∀ k, δ (k + 1) ≤ δ k := fun k => by
    rw [hδ, hδ]
    refine Real.exp_le_exp.2 ?_
    push_cast
    nlinarith
  have hδzero : δ 0 = Real.exp (-s₀) := by
    rw [hδ]
    simp
  have hlogτ : ∀ k, Real.log (1 / (2 * δ k)) = s₀ + Δ * k - Real.log 2 := fun k => by
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (hδ0 k).ne', hδ, Real.log_exp]
    ring
  -- the nets
  obtain ⟨S, hS⟩ : ∃ S : Finset 𝒰, ∀ ω, u (A ω) ∈ S :=
    ⟨univ.image fun ω => u (A ω), fun ω => mem_image_of_mem _ (mem_univ ω)⟩
  have hnets : ∀ k, ∃ T ⊆ S,
      (∀ x ∈ T, ∀ x' ∈ T, x ≠ x' → δ k < sdist p (fun ω => w (B ω)) R x x') ∧
      ∀ x ∈ S, ∃ t ∈ T, sdist p (fun ω => w (B ω)) R x t ≤ δ k :=
    fun k => exists_sdist_net S (hδ0 k).le
  choose T _ hsep hnet using hnets
  obtain ⟨ω₀, hω₀⟩ : ∃ ω, 0 < p ω := by
    by_contra h
    push Not at h
    have : ∑ ω, p ω = 0 := sum_eq_zero fun ω _ => le_antisymm (h ω) (hp ω)
    linarith
  have : Nonempty 𝒰 := ⟨u (A ω₀)⟩
  choose! π hπT hπd using hnet
  have hTcard : ∀ k, ((T k).card : ℝ) ≤ C₂ * Real.exp (8 * (s₀ + Δ * k)) := by
    intro k
    have h := card_le_of_separated hp hp1 hC hVC (T k) (hδ0 k) (hδ1 k)
      fun x hx x' hx' hne => (hsep k x hx x' hx' hne).le
    have e : δ k ^ 8 = (Real.exp (8 * (s₀ + Δ * k)))⁻¹ := by
      rw [hδ, ← Real.exp_natCast_mul, ← Real.exp_neg]
      congr 1
      push_cast
      ring
    rwa [e, div_inv_eq_mul, ← hC₂] at h
  -- the finest scale that is needed
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ ω, 0 < p ω → δ K < p ω := by
    obtain ⟨ωm, hωm, hmin⟩ := exists_min_image (univ.filter fun ω => 0 < p ω) p
      ⟨ω₀, mem_filter.2 ⟨mem_univ _, hω₀⟩⟩
    have hm : 0 < p ωm := (mem_filter.1 hωm).2
    refine ⟨⌈-Real.log (p ωm)⌉₊ + 1, fun ω hω =>
      lt_of_lt_of_le ?_ (hmin ω (mem_filter.2 ⟨mem_univ _, hω⟩))⟩
    rw [hδ]
    refine (Real.lt_log_iff_exp_lt hm).1 ?_
    have h1 : -Real.log (p ωm) ≤ (⌈-Real.log (p ωm)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (0 : ℝ) ≤ (⌈-Real.log (p ωm)⌉₊ : ℝ) := Nat.cast_nonneg _
    push_cast
    nlinarith
  have hterm : ∀ ω, 0 < p ω → ∀ x ∈ S, (R (w (B ω)) (π K x) ↔ R (w (B ω)) x) := by
    intro ω hω x hx
    by_contra h
    have := le_sdist (p := p) (W := fun ω => w (B ω)) (R := R) hp (u := x) (u' := π K x)
      (ω := ω) fun h' => h h'.symm
    linarith [hπd K x hx, hK ω hω]
  -- the events
  obtain ⟨Bad, hBad⟩ : ∃ Bad : Ω → Prop,
      ∀ ω, Bad ω ↔ δ 0 < prob p (fun ω' => R (w (B ω')) (u (A ω))) := ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨G, hG0, hGs⟩ : ∃ G : ℕ → Ω → Prop,
      (∀ ω, G 0 ω ↔ R (w (B ω)) (π 0 (u (A ω))) ∧ ¬ Bad ω) ∧
      ∀ k ω, G (k + 1) ω ↔
        ¬ (R (w (B ω)) (π (k + 1) (u (A ω))) ↔ R (w (B ω)) (π k (u (A ω)))) :=
    ⟨fun k ω => match k with
      | 0 => R (w (B ω)) (π 0 (u (A ω))) ∧ ¬ Bad ω
      | k + 1 => ¬ (R (w (B ω)) (π (k + 1) (u (A ω))) ↔ R (w (B ω)) (π k (u (A ω)))),
      fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  have hcover : ∀ ω, 0 < p ω → R (w (B ω)) (u (A ω)) →
      Bad ω ∨ ∃ k ∈ range (K + 1), G k ω := by
    intro ω hω hE
    have hRK := (hterm ω hω _ (hS ω)).2 hE
    have key : ∀ k, k ≤ K → R (w (B ω)) (π k (u (A ω))) →
        R (w (B ω)) (π 0 (u (A ω))) ∨ ∃ j ∈ range (K + 1), G j ω := by
      intro k
      induction k with
      | zero => exact fun _ h => Or.inl h
      | succ k ih =>
        intro hk h
        by_cases hG : G (k + 1) ω
        · exact Or.inr ⟨k + 1, mem_range.2 (by omega), hG⟩
        · have := not_not.1 fun h' => hG ((hGs k ω).2 h')
          exact ih (by omega) (this.1 h)
    rcases key K le_rfl hRK with h | h
    · by_cases hB : Bad ω
      · exact Or.inl hB
      · exact Or.inr ⟨0, mem_range.2 (by omega), (hG0 ω).2 ⟨h, hB⟩⟩
    · exact Or.inr h
  have hBadle : prob p Bad ≤ γ / 4 := by
    have h1 := mul_prob_le hp (fun ω => prob p fun ω' => R (w (B ω')) (u (A ω)))
      (fun ω => prob_nonneg hp _) (δ 0)
    have h2 : ∑ ω, p ω * prob p (fun ω' => R (w (B ω')) (u (A ω))) ≤ Real.exp (-s₀) * γ / 4 := by
      have e : ∑ ω, p ω * prob p (fun ω' => R (w (B ω')) (u (A ω))) =
          ∑ ω', p ω' * prob p (fun ω => R (w (B ω')) (u (A ω))) := by
        unfold prob
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun ω' _ => sum_congr rfl fun ω _ => ?_
        split_ifs <;> ring
      rw [e]
      calc ∑ ω', p ω' * prob p (fun ω => R (w (B ω')) (u (A ω)))
          ≤ ∑ ω', p ω' * (Real.exp (-s₀) * γ / 4) :=
            sum_le_sum fun ω' _ => mul_le_mul_of_nonneg_left (hsmall' _) (hp ω')
        _ = Real.exp (-s₀) * γ / 4 := by rw [← sum_mul, hp1, one_mul]
    have h3 : prob p (fun ω => δ 0 < prob p fun ω' => R (w (B ω')) (u (A ω))) = prob p Bad :=
      le_antisymm (prob_mono hp fun ω _ h => (hBad ω).2 h)
        (prob_mono hp fun ω _ h => (hBad ω).1 h)
    rw [h3, hδzero] at h1
    have h4 : Real.exp (-s₀) * prob p Bad ≤ Real.exp (-s₀) * (γ / 4) := by linarith
    exact le_of_mul_le_mul_left h4 (Real.exp_pos _)
  have hsumG : γ ≤ prob p Bad + ∑ k ∈ range (K + 1), prob p (G k) :=
    hcon.trans ((prob_mono hp hcover).trans ((prob_or_le hp _ _).trans
      (add_le_add le_rfl (prob_exists_le hp _ _))))
  obtain ⟨k, -, hgk⟩ : ∃ k ∈ range (K + 1), γ / 2 ^ (k + 2) ≤ prob p (G k) := by
    by_contra h
    push Not at h
    have h1 := sum_le_sum fun k hk => (h k hk).le
    have h2 := sum_div_two_pow_le hγ.le (K + 1)
    linarith
  have hg : 0 < prob p (G k) := lt_of_lt_of_le (by positivity) hgk
  have hlogg := log_one_div_le hγ k hgk
  rw [← hL] at hlogg
  have hac : 0 ≤ a + c := by linarith
  rcases k with _ | k
  · -- the coarsest scale
    have hM : 1 ≤ C₂ * Real.exp (8 * s₀) :=
      one_le_mul_of_one_le_of_one_le hC₂1 (Real.one_le_exp (by linarith))
    have hvals : ((((T 0).image fun t => (t, t)).card : ℕ) : ℝ) ≤ C₂ * Real.exp (8 * s₀) := by
      have h1 : ((((T 0).image fun t => (t, t)).card : ℕ) : ℝ) ≤ (T 0).card := by
        exact_mod_cast card_image_le
      have h2 := hTcard 0
      simp only [Nat.cast_zero, mul_zero, add_zero] at h2
      exact h1.trans h2
    have h := log_inv_le_of_mi_le hp hp1 ha0 hc A B w (fun x => (π 0 (u x), π 0 (u x))) (G 0)
      (fun z v => R v z.1) ((T 0).image fun t => (t, t)) hM hvals
      (by have := hδ0 0; positivity : (0 : ℝ) < 2 * δ 0) (fun ω hω hGω => by
        obtain ⟨hR, hnB⟩ := (hG0 ω).1 hGω
        refine ⟨mem_image_of_mem _ (hπT 0 _ (hS ω)), hR, ?_⟩
        have h1 := prob_le_prob_add_sdist hp (fun ω => w (B ω)) R (u (A ω)) (π 0 (u (A ω)))
        have h2 := hπd 0 _ (hS ω)
        have h3 : prob p (fun ω' => R (w (B ω')) (u (A ω))) ≤ δ 0 :=
          not_lt.1 fun h => hnB ((hBad ω).2 h)
        linarith) (hE1 _) hg
    rw [hlogτ 0, Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp, ← hlC] at h
    have h1 := mul_le_mul_of_nonneg_left
      (by linarith : 1 + Real.log (1 / prob p (G 0)) ≤ 1 + L) hac
    have h2 : a * s₀ ≤ 1 / 32 * s₀ := mul_le_mul_of_nonneg_right ha (by linarith)
    simp only [Nat.cast_zero, mul_zero, add_zero] at h
    nlinarith
  · -- two scales that follow each other
    have hM : 1 ≤ C₂ * Real.exp (8 * (s₀ + Δ * (k + 1 : ℕ))) *
        (C₂ * Real.exp (8 * (s₀ + Δ * k))) :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hC₂1 (Real.one_le_exp (by linarith [hsk0 (k + 1)])))
        (one_le_mul_of_one_le_of_one_le hC₂1 (Real.one_le_exp (by linarith [hsk0 k])))
    have hvals : (((T (k + 1) ×ˢ T k).card : ℕ) : ℝ) ≤
        C₂ * Real.exp (8 * (s₀ + Δ * (k + 1 : ℕ))) * (C₂ * Real.exp (8 * (s₀ + Δ * k))) := by
      rw [card_product, Nat.cast_mul]
      exact mul_le_mul (hTcard (k + 1)) (hTcard k) (Nat.cast_nonneg _)
        (by have := hTcard (k + 1); linarith [(Nat.cast_nonneg (T (k + 1)).card : (0 : ℝ) ≤ _)])
    have h := log_inv_le_of_mi_le hp hp1 ha0 hc A B w (fun x => (π (k + 1) (u x), π k (u x)))
      (G (k + 1)) (fun z v => ¬ (R v z.1 ↔ R v z.2)) (T (k + 1) ×ˢ T k) hM hvals
      (by have := hδ0 k; positivity : (0 : ℝ) < 2 * δ k) (fun ω hω hGω => by
        refine ⟨mem_product.2 ⟨hπT (k + 1) _ (hS ω), hπT k _ (hS ω)⟩, (hGs k ω).1 hGω, ?_⟩
        have e := prob_eq_sdist (p := p) (W := fun ω => w (B ω)) (R := R)
          (π (k + 1) (u (A ω))) (π k (u (A ω)))
        have h1 := sdist_triangle (W := fun ω => w (B ω)) (R := R) hp
          (π (k + 1) (u (A ω))) (u (A ω)) (π k (u (A ω)))
        have h2 := hπd (k + 1) _ (hS ω)
        have h3 := hπd k _ (hS ω)
        rw [sdist_comm] at h2
        have h4 := hδanti k
        change prob p (fun ω' => ¬ (R (w (B ω')) (π (k + 1) (u (A ω))) ↔
          R (w (B ω')) (π k (u (A ω))))) ≤ 2 * δ k
        rw [e]
        linarith) (hE1 _) hg
    rw [hlogτ k, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp,
      Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp, ← hlC] at h
    push_cast at h hlogg
    have h1 := mul_le_mul_of_nonneg_left
      (by linarith : 1 + Real.log (1 / prob p (G (k + 1))) ≤ 1 + (L + (k + 1))) hac
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hs1 := hsk0 k
    have hs2 : 0 ≤ s₀ + Δ * (k + 1) := by have := hsk0 (k + 1); push_cast at this; exact this
    have h2 : a * (s₀ + Δ * k) ≤ 1 / 32 * (s₀ + Δ * k) := mul_le_mul_of_nonneg_right ha hs1
    have h3 : a * (s₀ + Δ * (k + 1)) ≤ 1 / 32 * (s₀ + Δ * (k + 1)) :=
      mul_le_mul_of_nonneg_right ha hs2
    have e1 : Δ * k = 2 * ((a + c) * k) + k := by rw [hΔ]; ring
    nlinarith

end P0158
