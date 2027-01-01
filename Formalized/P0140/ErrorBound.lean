module

public import Formalized.P0140.Cells
public import Formalized.P0140.Sampling
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# The error of random samples

Let `p` be a global type of a randomization that is generically stable over a small set of random
elements. In `Formalized.P0140.Cells` we have found decompositions of the expected values given by
`p` into convex combinations of means that are approximated by finitely many points. Here we combine
this with the estimates for convex combinations. The result is `P0140.exists_mean_error_le`: for
every formula `φ(x, y)` and every `ε > 0` there is a mean `m` with the same values as `p` at the
formulas `𝔼[ψ(x, b)]`, such that the expected error of a random sample of length `n` from `m` is at
most `ε + O(1 / √n)`.

We regard a formula `φ(x, y)` as a map from the `x`-tuples to the normed space of the bounded real
functions on the `y`-tuples (`P0140.row`).
-/

public section

open FirstOrder Set Filter Topology MeasureTheory ContinuousLogic

universe u v w w₁ w₂

namespace P0140

variable {L : Language.{u, v}} {U : Type w} [Structure L U] [Nonempty U] {x : Type} {e : ℕ}

/-- The bounded function `b ↦ φ(a, b)`. -/
noncomputable def row (φ : Formula L (x ⊕ Fin e)) (a : x → U) :
    lp (fun _ : Fin e → U => ℝ) ⊤ :=
  ⟨fun b => φ.realize (Sum.elim a b), memℓp_infty <| by
    obtain ⟨C, hC⟩ := φ.exists_abs_realize_le (N := U)
    exact ⟨C, by rintro _ ⟨b, rfl⟩; exact hC _⟩⟩

theorem row_apply (φ : Formula L (x ⊕ Fin e)) (a : x → U) (b : Fin e → U) :
    row φ a b = φ.realize (Sum.elim a b) := by rfl

/-- The bounded function that maps `b` to the value of `m` at `φ(x, b)`. -/
noncomputable def meanRow (φ : Formula L (x ⊕ Fin e)) (m : Mean (x → U)) :
    lp (fun _ : Fin e → U => ℝ) ⊤ :=
  ⟨fun b => m fun a => φ.realize (Sum.elim a b), memℓp_infty <| by
    obtain ⟨C, hC⟩ := φ.exists_abs_realize_le (N := U)
    exact ⟨C, by rintro _ ⟨b, rfl⟩; exact m.abs_map_le fun a => hC _⟩⟩

theorem meanRow_apply (φ : Formula L (x ⊕ Fin e)) (m : Mean (x → U)) (b : Fin e → U) :
    meanRow φ m b = m fun a => φ.realize (Sum.elim a b) := by rfl

theorem norm_row_le {φ : Formula L (x ⊕ Fin e)} {C : ℝ}
    (hC : ∀ a : x ⊕ Fin e → U, |φ.realize a| ≤ C) (a : x → U) : ‖row φ a‖ ≤ C :=
  lp.norm_le_of_forall_le' C fun _ => hC _

/-- The function `meanRow φ m` is the barycentre of `row φ` with respect to `m`. -/
theorem norm_add_meanRow_le (φ : Formula L (x ⊕ Fin e)) (m : Mean (x → U))
    (w : lp (fun _ : Fin e → U => ℝ) ⊤) : ‖w + meanRow φ m‖ ≤ m fun a => ‖w + row φ a‖ := by
  obtain ⟨C, hC⟩ := φ.exists_abs_realize_le (N := U)
  refine lp.norm_le_of_forall_le' _ fun b => ?_
  have h1 : (w + meanRow φ m) b = m fun a => (w + row φ a) b := by
    simp only [FunLike.coe_add, Pi.add_apply, meanRow_apply, row_apply, Mean.map_fun_add,
      Mean.map_const]
  rw [h1]
  refine m.abs_map_le_map (D := ‖w‖ + C)
    (fun a => lp.norm_apply_le_norm ENNReal.top_ne_zero (w + row φ a) b) fun a => ?_
  rw [abs_norm]
  exact (norm_add_le _ _).trans (add_le_add_right (norm_row_le hC a) _)

/-- The formula whose value is `P0140.Mean.normDiff`. -/
noncomputable def diff (φ : Formula L (x ⊕ Fin e)) (k : ℕ) : Formula L (Fin (k + k) × x) :=
  .sup (Formula.sum (fun l : Fin k =>
    φ.relabel (Sum.elim (fun i => Sum.inl (Fin.castAdd k l, i)) Sum.inr)) -
      Formula.sum (fun l : Fin k =>
        φ.relabel (Sum.elim (fun i => Sum.inl (Fin.natAdd k l, i)) Sum.inr))).abs

theorem realize_diff (φ : Formula L (x ⊕ Fin e)) (k : ℕ) (a : Fin (k + k) → x → U) :
    (diff φ k).realize (fun z => a z.1 z.2) = Mean.normDiff (row φ) k a := by
  rw [diff, Formula.realize_sup, Mean.normDiff, lp.norm_eq_ciSup]
  refine iSup_congr fun b => ?_
  simp only [Formula.realize_abs, Formula.realize_sub, Formula.realize_sum,
    Formula.realize_relabel, Sum.comp_elim, FunLike.coe_sub, FunLike.coe_sum, Pi.sub_apply,
    Finset.sum_apply, row_apply, Real.norm_eq_abs]
  rfl

/-- The formula `diff φ k`, regarded as a formula in one of its variables. -/
noncomputable def diffAt (φ : Formula L (x ⊕ Fin e)) (k : ℕ) (l : Fin (k + k)) :
    Formula L (x ⊕ (Fin (k + k) × x)) :=
  (diff φ k).relabel fun z => if z.1 = l then Sum.inl z.2 else Sum.inr z

theorem realize_diffAt (φ : Formula L (x ⊕ Fin e)) (k : ℕ) (l : Fin (k + k)) (a : x → U)
    (y : Fin (k + k) → x → U) :
    (diffAt φ k l).realize (Sum.elim a fun z => y z.1 z.2) =
      Mean.normDiff (row φ) k (Function.update y l a) := by
  rw [diffAt, Formula.realize_relabel, ← realize_diff]
  congr 1
  funext z
  by_cases h : z.1 = l
  · simp [h]
  · simp [h]

variable {Ω : Type w₁} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝒞 : Type w₂} [Structure (randomization L) 𝒞] [Finite x] {j : RandomElement P U → 𝒞}
  {p : GlobalType (randomization L) 𝒞 x}

/-- The first or the second half of the numbers less than `k + k`. -/
@[expose] def side (k : ℕ) (s : Bool) : Fin k ↪ Fin (k + k) :=
  cond s (Fin.castAddEmb k) (Fin.natAddEmb k)

omit [IsProbabilityMeasure P] in
/-- For every formula `φ(x, y)` and every `ε > 0`, the expected values given by `p` are the values
of a mean `m`, such that the expected error of a random sample of length `n` from `m` is at most
`ε + O(1 / √n)`. -/
theorem exists_mean_error_le {size : ∀ η : Type, Formula L (x ⊕ η) → ℝ → ℕ}
    (hsize : ∀ {α T : Type} [Finite α] [Finite T] {η : T → Type} [∀ t, Finite (η t)]
      (G : ∀ t, Formula L (x ⊕ η t)) (I : T → Finset α) (ε : T → ℝ), (∀ t, 0 < ε t) →
      (∀ t, size _ (G t) (ε t) ≤ (I t).card) → HasCells j p G I ε)
    (φ : Formula L (x ⊕ Fin e)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : Mean (x → U)) (D : ℝ),
      (∀ {η : Type} [Finite η] (H : Formula L (x ⊕ η)) (b : η → U),
        p.eval H.expect (fun i => j (.const P (b i))) = m fun a => H.realize (Sum.elim a b)) ∧
      ∀ n : ℕ, m.pow n (fun a => ‖∑ i, (row φ (a i) - meanRow φ m)‖) ≤ ε * n + D * (1 + √n) := by
  classical
  obtain ⟨C, hC⟩ := φ.exists_abs_realize_le (N := U)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (Classical.arbitrary _))
  have hε4 : 0 < ε / 4 := by linarith
  let k : ℕ := size _ φ (ε / 4) + 1
  have hk : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.succ_pos _)
  let N : ℕ := ∑ l, size _ (diffAt φ k l) (ε / 4) + 1
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.succ_pos _)
  -- the family of formulas and the sets of indices
  let T : Type := Fin (k + k) ⊕ ((Fin (k + k) → Fin N) × Bool)
  let η : T → Type := Sum.elim (fun _ => Fin (k + k) × x) fun _ => Fin e
  have hη : ∀ t, Finite (η t) := by
    rintro (l | s)
    · exact inferInstanceAs (Finite (Fin (k + k) × x))
    · exact inferInstanceAs (Finite (Fin e))
  let G : ∀ t, Formula L (x ⊕ η t) := fun t =>
    match t with
    | .inl l => diffAt φ k l
    | .inr _ => φ
  let I : T → Finset (Fin (k + k) × Fin N) := fun t =>
    match t with
    | .inl l => Finset.univ.map ⟨fun i => (l, i), fun i i' h => (Prod.ext_iff.1 h).2⟩
    | .inr s => Finset.univ.map ⟨fun l => (side k s.2 l, s.1 (side k s.2 l)),
        fun l l' h => (side k s.2).injective (Prod.ext_iff.1 h).1⟩
  obtain ⟨J, _, c, ν, ξ, hc, hc1, hev, happ⟩ := hsize G I (fun _ => ε / 4) (fun _ => hε4) <| by
    rintro (l | s)
    · simp only [I, G, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      exact (Finset.single_le_sum (f := fun l => size _ (diffAt φ k l) (ε / 4))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans (Nat.le_succ _)
    · simp only [I, G, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      exact Nat.le_succ _
  let F : J → lp (fun _ : Fin e → U => ℝ) ⊤ := fun s => meanRow φ (ν s)
  let m : Mean (x → U) := Mean.mixture ν hc hc1
  have hF : meanRow φ m = ∑ s, c s • F s := by
    ext b
    simp only [F, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
      meanRow_apply, smul_eq_mul]
    rfl
  -- the sums of `k` values are close to the barycentres
  have h1 : ∀ (i : Fin (k + k) → Fin N) (s : Bool), ∑ r, c r *
      ‖∑ l : Fin k, row φ (ξ r (side k s l, i (side k s l))) - k • F r‖ ≤ k * (ε / 4) := by
    intro i s
    simp only [lp.norm_eq_ciSup]
    refine sum_mul_iSup_le hc fun b => ?_
    have h2 := happ (.inr (i, s)) b
    simp only [I, G, Finset.sum_map, Finset.card_map, Finset.card_univ, Fintype.card_fin] at h2
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun r _ => ?_)) h2
    simp only [F, FunLike.coe_sub, FunLike.coe_sum, Pi.sub_apply, Finset.sum_apply, row_apply,
      FunLike.coe_smul, Pi.smul_apply, meanRow_apply, Real.norm_eq_abs]
    rw [nsmul_eq_mul]
    rfl
  -- the functions of one variable that arise from the norm of the difference of two sums
  let E : J → Fin (k + k) → (Fin (k + k) → x → U) → ℝ := fun r l y =>
    |∑ i : Fin N, Mean.normDiff (row φ) k (Function.update y l (ξ r (l, i))) -
      N * ν r fun a => Mean.normDiff (row φ) k (Function.update y l a)|
  have hE : ∀ r l, BddAbove (range (E r l)) := by
    intro r l
    refine ⟨N * (k * C + k * C) + N * (k * C + k * C), ?_⟩
    rintro _ ⟨y, rfl⟩
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ =>
        Mean.abs_normDiff_le (norm_row_le hC) k _).trans (le_of_eq ?_))
      rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    · rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left ((ν r).abs_map_le fun a =>
        Mean.abs_normDiff_le (norm_row_le hC) k _) hN.le
  have h2 : ∀ l, ∑ r, c r * ⨆ y, E r l y ≤ N * (ε / 4) := by
    intro l
    refine sum_mul_iSup_le hc fun y => ?_
    have h3 := happ (.inl l) fun r z => y r z.1 z.2
    simp only [I, G, Finset.sum_map, Finset.card_map, Finset.card_univ, Fintype.card_fin] at h3
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun r _ => ?_)) h3
    simp only [E, ← realize_diffAt]
    rfl
  have h3 := Mean.sum_pow_norm_le (ν := ν) hc (norm_row_le hC)
    (fun r w => norm_add_meanRow_le φ (ν r) w) (m := k) (fun r l i => ξ r (l, i))
    (fun r l => (⨆ y, E r l y) / N) (δ₁ := ε / 4) (δ₂ := k * (ε / 4)) (fun r l y => by
      rw [Fintype.card_fin, mul_div_cancel₀ _ hN.ne']
      exact le_ciSup (hE r l) y) (fun l => by
      simp only [← mul_div_assoc]
      rw [← Finset.sum_div, div_le_iff₀ hN, mul_comm]
      exact h2 l) (fun i => h1 i true) fun i => h1 i false
  refine ⟨m, Fintype.card J * (k * (2 * C)) + Fintype.card J * C, fun {η} _ H b => hev H b,
    fun n => ?_⟩
  have h4 := Mean.mixture_pow_le (ν := ν) hc hc1 (norm_row_le hC) hC0
    (fun r w => norm_add_meanRow_le φ (ν r) w) (k := k) (Nat.succ_pos _) n
  rw [hF]
  refine h4.trans ?_
  have h5 : (∑ r, c r * (ν r).pow k fun a => ‖∑ i, (row φ (a i) - meanRow φ (ν r))‖) / k ≤ ε := by
    rw [div_le_iff₀ hk]
    refine h3.trans (le_of_eq ?_)
    ring
  have h6 := mul_le_mul_of_nonneg_right h5 (Nat.cast_nonneg (α := ℝ) n)
  have h7 : 0 ≤ (Fintype.card J : ℝ) * (k * (2 * C)) * √n := by positivity
  have h8 : 0 ≤ (Fintype.card J : ℝ) * C := by positivity
  nlinarith

end P0140
