module

public import Formalized.Common.ContinuousLogic.Randomization
public import Formalized.Common.ContinuousLogic.Samples
public import Formalized.P0140.Mean
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.ConditionalProbability

/-!
# The conditional means of the cells of a partition

Let `U` be a structure of continuous logic, and let `𝒞` be a saturated elementary extension of a
structure of random elements of `U`. Let `p` be a global type over `𝒞` that is generically stable
over a small set of random elements. By restriction to the formulas `𝔼[φ(x, b)]` with parameters `b`
in `U`, the type `p` determines an expected value for every formula `φ(x, b)` over `U`.

For every event of positive probability, the type `p` determines also a conditional expected value.
So every finite partition of the probability space gives a decomposition into a convex combination
of means, one for each cell of the partition. The main result of this file, `P0140.exists_cells`,
says that there are partitions for which most of these means are approximated uniformly by averages
over finitely many points of `U`. For this we take finitely many random elements that approximate
`p`. Together they have only finitely many values, and these values define the partition.

To pass from the estimate for the expected value to an estimate for the single cells we need random
signs. They are given by a formula `σ` with the values `1` and `-1`. If there is no such formula,
then all formulas are constant, and the result is trivial.
-/

public section

open FirstOrder Set Filter Topology MeasureTheory Cardinal ContinuousLogic

universe u v w w₁ w₂

namespace P0140

variable {Ω : Type w₁} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

section Conditional

variable {X Y : Type*}

open Classical in
/-- The conditional distribution of `g`, given that `F` has the value `y`. If this event has
probability zero, we take the distribution of `g`. -/
noncomputable def condMean (F : SimpleFunc Ω Y) (y : Y) (g : SimpleFunc Ω X) : Mean X :=
  if h : P (F ⁻¹' {y}) ≠ 0 then
    haveI := ProbabilityTheory.cond_isProbabilityMeasure h
    Mean.map (ProbabilityTheory.cond P (F ⁻¹' {y})) g
  else Mean.map P g

theorem setIntegral_eq_condMean (F : SimpleFunc Ω Y) (y : Y) (g : SimpleFunc Ω X) (H : X → ℝ) :
    ∫ ω in F ⁻¹' {y}, H (g ω) ∂P = P.real (F ⁻¹' {y}) * condMean P F y g H := by
  by_cases h : P (F ⁻¹' {y}) = 0
  · rw [setIntegral_measure_zero _ h, measureReal_def, h, ENNReal.toReal_zero, zero_mul]
  · have := ProbabilityTheory.cond_isProbabilityMeasure h
    have h1 : P.real (F ⁻¹' {y}) ≠ 0 := (measureReal_ne_zero_iff (measure_ne_top _ _)).2 h
    rw [condMean, dite_eq_left h, Mean.map_apply, ProbabilityTheory.cond, integral_smul_measure,
      ENNReal.toReal_inv, ← measureReal_def, smul_eq_mul, mul_inv_cancel_left₀ h1]

/-- The law of total expectation. -/
theorem integral_eq_sum_condMean (F : SimpleFunc Ω Y) (g : SimpleFunc Ω X) (H : Y → X → ℝ) :
    ∫ ω, H (F ω) (g ω) ∂P = ∑ y ∈ F.range, P.real (F ⁻¹' {y}) * condMean P F y g (H y) := by
  have h1 : (⋃ y ∈ F.range, F ⁻¹' {y}) = Set.univ := by
    ext ω
    simp
  have h2 : Integrable (fun ω => H (F ω) (g ω)) P :=
    ((F.pair g).map fun z : Y × X => H z.1 z.2).integrable_of_isFiniteMeasure
  rw [← setIntegral_univ, ← h1, integral_biUnion_finset _
    (fun y _ => F.measurableSet_fiber y)
    (fun y _ y' _ hy => Disjoint.preimage _ (disjoint_singleton.2 hy)) fun y _ => h2.integrableOn]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← setIntegral_eq_condMean]
  refine setIntegral_congr_fun (F.measurableSet_fiber y) fun ω hω => ?_
  rw [show F ω = y from hω]

theorem sum_measureReal_fiber (F : SimpleFunc Ω Y) : ∑ y ∈ F.range, P.real (F ⁻¹' {y}) = 1 := by
  have := integral_eq_sum_condMean P F F fun _ _ => 1
  simpa using this.symm

end Conditional

variable {L : Language.{u, v}} {U : Type w} [Structure L U] [Nonempty U]
  {𝒞 : Type w₂} [Structure (randomization L) 𝒞] [Nonempty 𝒞] {j : RandomElement P U → 𝒞}
  {x : Type} [Finite x] {κ : Cardinal.{w₂}} {A : Set 𝒞} {p : GlobalType (randomization L) 𝒞 x}

variable {P}

/-- The formula `𝔼[σ(w) * G(x, y)]`. -/
noncomputable def signed {δ η : Type} [Finite δ] [Finite η] (σ : Formula L δ)
    (G : Formula L (x ⊕ η)) : Formula (randomization L) (x ⊕ (δ ⊕ η)) :=
  (σ.relabel (fun i => Sum.inr (Sum.inl i)) * G.relabel (Sum.map id Sum.inr)).expect

theorem realize_signed {δ η : Type} [Finite δ] [Finite η] (σ : Formula L δ)
    (G : Formula L (x ⊕ η)) (g : x → RandomElement P U) (e : δ → RandomElement P U)
    (b : η → RandomElement P U) :
    (signed σ G).realize (Sum.elim g (Sum.elim e b)) =
      ∫ ω, σ.realize (fun i => e i ω) *
        G.realize (Sum.elim (fun k => g k ω) fun i => b i ω) ∂P := by
  rw [signed, Formula.realize_expect]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [Formula.realize_mul, Formula.realize_relabel]
  congr 2
  funext i
  rcases i with i | i <;> rfl

theorem realize_expect_elim {η : Type} [Finite η] (G : Formula L (x ⊕ η))
    (g : x → RandomElement P U) (b : η → U) :
    G.expect.realize (Sum.elim g fun i => RandomElement.const P (b i)) =
      ∫ ω, G.realize (Sum.elim (fun k => g k ω) b) ∂P := by
  rw [Formula.realize_expect]
  refine integral_congr_ae (Eventually.of_forall fun ω => congrArg _ ?_)
  funext i
  rcases i with i | i <;> rfl

/-- The conclusion of `P0140.exists_cells`: there are finitely many means `ν s` on the tuples from
`U` with weights `c s`, such that the expected values of the formulas over `U` with respect to `p`
are the weighted sums of the values of these means, and there are points `ξ s i` whose averages over
the sets `I t` approximate the means `ν s` for the formulas `G t`. The error is at most `ε t` on the
average over `s`, uniformly in the parameters `b s`. -/
@[expose] def HasCells (j : RandomElement P U → 𝒞) (p : GlobalType (randomization L) 𝒞 x)
    {α T : Type} {η : T → Type} (G : ∀ t, Formula L (x ⊕ η t)) (I : T → Finset α)
    (ε : T → ℝ) : Prop :=
  ∃ (J : Type w) (_ : Fintype J) (c : J → ℝ) (ν : J → Mean (x → U)) (ξ : J → α → x → U),
    (∀ s, 0 ≤ c s) ∧ ∑ s, c s = 1 ∧
    (∀ {η : Type} [Finite η] (H : Formula L (x ⊕ η)) (b : η → U),
      p.eval H.expect (fun i => j (RandomElement.const P (b i))) =
        ∑ s, c s * ν s fun a => H.realize (Sum.elim a b)) ∧
    ∀ t (b : J → η t → U), ∑ s, c s *
      |∑ i ∈ I t, (G t).realize (Sum.elim (ξ s i) (b s)) -
        (I t).card * ν s fun a => (G t).realize (Sum.elim a (b s))| ≤ (I t).card * ε t

/-- The case in which there is a formula with the values `1` and `-1`. -/
theorem hasCells_of_sign (h𝒞 : IsSaturated (randomization L) κ 𝒞) (hκ : ℵ₀ ≤ κ)
    (hj : IsElementary (randomization L) j) (hA : #A < κ) (hAj : A ⊆ range j)
    (hp : p.IsGenericallyStable A) {δ : Type} [Finite δ] {σ : Formula L δ} {m₀ m₁ : δ → U}
    (h₀ : σ.realize m₀ = -1) (h₁ : σ.realize m₁ = 1) {α T : Type} [Finite α] [Finite T]
    {η : T → Type} [∀ t, Finite (η t)] (G : ∀ t, Formula L (x ⊕ η t)) (I : T → Finset α)
    {ε : T → ℝ} (hε : ∀ t, 0 < ε t)
    (hI : ∀ t, p.IsSampleSize A (signed σ (G t)) (ε t / 4) (I t).card) :
    HasCells j p G I ε := by
  classical
  obtain ⟨f, hf⟩ := hp.exists_samples h𝒞 hκ hA hj hAj (fun t => signed σ (G t)) I hε hI
  obtain ⟨V, hV⟩ := p.exists_ultrafilter hj
  -- the partition is given by the values of the random elements `f`
  let F : SimpleFunc Ω (α → x → U) :=
    (RandomElement.tuple fun i : α × x => f i.1 i.2).map Function.curry
  choose ν hν using fun y => Mean.exists_tendsto V
    fun g : x → RandomElement P U => condMean P F y (RandomElement.tuple g)
  have key : ∀ H : (α → x → U) → (x → U) → ℝ, (∀ y, ∃ C, ∀ a, |H y a| ≤ C) →
      Tendsto (fun g : x → RandomElement P U => ∫ ω, H (F ω) (fun k => g k ω) ∂P) V
        (𝓝 (∑ y ∈ F.range, P.real (F ⁻¹' {y}) * ν y (H y))) := by
    intro H hH
    simp only [← RandomElement.tuple_apply]
    simp only [integral_eq_sum_condMean]
    exact tendsto_finsetSum _ fun y _ => (hν y _ (hH y)).const_mul _
  refine ⟨F.range, inferInstance, fun s => P.real (F ⁻¹' {s.1}), fun s => ν s.1, fun s => s.1,
    fun s => measureReal_nonneg, ?_, fun {η} _ H b => ?_, fun t b => ?_⟩
  · rw [Finset.sum_coe_sort F.range fun y => P.real (F ⁻¹' {y})]
    exact sum_measureReal_fiber P F
  · rw [Finset.sum_coe_sort F.range fun y => P.real (F ⁻¹' {y}) *
      ν y fun a => H.realize (Sum.elim a b)]
    have h1 := hV H.expect fun i => RandomElement.const P (b i)
    simp only [realize_expect_elim] at h1
    obtain ⟨C, hC⟩ := H.exists_abs_realize_le (N := U)
    exact tendsto_nhds_unique h1
      (key (fun _ a => H.realize (Sum.elim a b)) fun _ => ⟨C, fun a => hC _⟩)
  · -- the values of a formula for given signs and parameters on the cells
    obtain ⟨C, hC⟩ := (G t).exists_abs_realize_le (N := U)
    let b' : (α → x → U) → η t → U := fun y =>
      if h : y ∈ F.range then b ⟨y, h⟩ else Classical.arbitrary _
    have hb' : ∀ s : F.range, b' s.1 = b s := fun s => by simp only [b', dite_eq_left s.2]
    let D : (α → x → U) → ℝ := fun y => ∑ i ∈ I t, (G t).realize (Sum.elim (y i) (b' y)) -
      (I t).card * ν y fun a => (G t).realize (Sum.elim a (b' y))
    let e : (α → x → U) → δ → U := fun y => if 0 ≤ D y then m₁ else m₀
    have he : ∀ y, σ.realize (e y) * D y = |D y| := by
      intro y
      simp only [e]
      split_ifs with h
      · rw [h₁, one_mul, abs_of_nonneg h]
      · rw [h₀, neg_one_mul, abs_of_neg (not_le.1 h)]
    let z : δ ⊕ η t → RandomElement P U :=
      Sum.elim (fun i => F.map fun y => e y i) fun i => F.map fun y => b' y i
    have h1 : ∀ i, (signed σ (G t)).realize (Sum.elim (f i) z) =
        ∑ y ∈ F.range, P.real (F ⁻¹' {y}) *
          (σ.realize (e y) * (G t).realize (Sum.elim (y i) (b' y))) := by
      intro i
      refine (realize_signed σ (G t) (f i) _ _).trans ?_
      have := integral_eq_sum_condMean P F F fun y _ =>
        σ.realize (e y) * (G t).realize (Sum.elim (y i) (b' y))
      simp only [Mean.map_const] at this
      exact this
    have h2 : p.eval (signed σ (G t)) (j ∘ z) =
        ∑ y ∈ F.range, P.real (F ⁻¹' {y}) *
          (σ.realize (e y) * ν y fun a => (G t).realize (Sum.elim a (b' y))) := by
      have h3 := key (fun y a => σ.realize (e y) * (G t).realize (Sum.elim a (b' y))) fun y =>
        ⟨|σ.realize (e y)| * C, fun a => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)⟩
      refine (tendsto_nhds_unique (hV (signed σ (G t)) z)
        (h3.congr fun g => (realize_signed σ (G t) g _ _).symm)).trans ?_
      exact Finset.sum_congr rfl fun y _ => congrArg _ (Mean.map_const_mul _ _)
    have h4 := hf t z
    simp only [h1, h2] at h4
    refine le_trans (le_of_eq ?_) ((le_abs_self _).trans h4)
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_coe_sort F.range]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h5 := he s.1
    simp only [D, hb'] at h5 ⊢
    rw [← h5, ← Finset.mul_sum, ← Finset.mul_sum]
    ring

/-- For every formula `G` and every `ε > 0` there is a sufficient sample size `size _ G ε`: a finite
family of formulas `G t` has the property `P0140.HasCells` if every set `I t` has at least
`size _ (G t) (ε t)` elements. -/
theorem exists_cells (h𝒞 : IsSaturated (randomization L) κ 𝒞) (hκ : ℵ₀ ≤ κ)
    (hj : IsElementary (randomization L) j) (hA : #A < κ) (hAj : A ⊆ range j)
    (hp : p.IsGenericallyStable A) :
    ∃ size : ∀ η : Type, Formula L (x ⊕ η) → ℝ → ℕ,
      ∀ {α T : Type} [Finite α] [Finite T] {η : T → Type} [∀ t, Finite (η t)]
        (G : ∀ t, Formula L (x ⊕ η t)) (I : T → Finset α) (ε : T → ℝ), (∀ t, 0 < ε t) →
        (∀ t, size _ (G t) (ε t) ≤ (I t).card) → HasCells j p G I ε := by
  by_cases h : ∃ (n : ℕ) (φ : Formula L (Fin n)) (a a' : Fin n → U), φ.realize a ≠ φ.realize a'
  · obtain ⟨n, φ, a, a', ha⟩ := h
    have ha' := sub_ne_zero.2 ha.symm
    let σ : Formula L (Fin n) := .const (2 / (φ.realize a' - φ.realize a)) *
      (φ - .const ((φ.realize a + φ.realize a') / 2))
    have h₀ : σ.realize a = -1 := by
      simp only [σ, Formula.realize_mul, Formula.realize_sub, Formula.realize_const]
      field_simp
      ring
    have h₁ : σ.realize a' = 1 := by
      simp only [σ, Formula.realize_mul, Formula.realize_sub, Formula.realize_const]
      field_simp
      ring
    have h2 : ∀ (η : Type) (G : Formula L (x ⊕ η)) (ε : ℝ), ∃ n₀ : ℕ, ∀ (_ : Finite η), 0 < ε →
        ∀ n, n₀ ≤ n → p.IsSampleSize A (signed σ G) (ε / 4) n := by
      intro η G ε
      by_cases h : Finite η ∧ 0 < ε
      · obtain ⟨_, hε⟩ := h
        obtain ⟨n₀, hn₀, h3⟩ := hp.exists_average h𝒞 hκ hA (signed σ G) (ε := ε / 4) (by linarith)
        exact ⟨n₀, fun _ _ n hn => ⟨hn₀.trans_le hn, fun a ha I hI => h3 a ha I (hn.trans hI)⟩⟩
      · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
    choose size hsize using h2
    exact ⟨size, fun {α T} _ _ {η} _ G I ε hε hI => hasCells_of_sign h𝒞 hκ hj hA hAj hp h₀ h₁ G I hε
      fun t => hsize _ _ _ inferInstance (hε t) _ (hI t)⟩
  · push Not at h
    have h1 : ∀ {β : Type} [Finite β] (φ : Formula L β) (a a' : β → U),
        φ.realize a = φ.realize a' := by
      intro β _ φ a a'
      obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin β
      simpa [Function.comp_assoc] using h n (φ.relabel e) (a ∘ e.symm) (a' ∘ e.symm)
    obtain ⟨a₀⟩ : Nonempty (x → U) := inferInstance
    refine ⟨fun _ _ _ => 0, fun {α T} _ _ {η} _ G I ε hε _ => ⟨PUnit, inferInstance, fun _ => 1,
      fun _ => Mean.dirac a₀, fun _ _ => a₀, fun _ => zero_le_one, by simp, ?_, ?_⟩⟩
    · intro η _ H b
      obtain ⟨V, hV⟩ := p.exists_ultrafilter hj
      have h2 := hV H.expect fun i => RandomElement.const P (b i)
      simp only [realize_expect_elim] at h2
      refine tendsto_nhds_unique h2 (tendsto_const_nhds.congr fun g => ?_)
      simp only [fun ω => h1 H (Sum.elim (fun k => g k ω) b) (Sum.elim a₀ b)]
      simp
    · intro t b
      simpa using mul_nonneg (Nat.cast_nonneg (I t).card) (hε t).le

end P0140
