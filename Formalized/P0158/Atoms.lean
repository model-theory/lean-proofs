module

public import Formalized.P0158.AtomsSplit
public import Formalized.P0158.AtomEntropy

/-!
# The entropy of the patterns is bounded

Let `ρ(w; y)` be a formula, and let `a 0, a 1, …` be an enumeration of the tuples of fixed elements
of the length of `y`. The pattern of level `h` of the witness `Z (false, false)` consists of the
truth values of `ρ(w; a i)` for `i < h`.

* `P0158.exists_entropy_bound`: there is a number `B` such that for every `h` the entropy of the
  pattern of level `h` is at most `B` at almost all stages.
* `P0158.exists_atom_formulas`: for every `ε > 0` there are a number `t > 0` and formulas `γ h`
  that fail, for some level `h ≤ H`, with probability at most `ε` at almost all stages, such that
  for every assignment `σ` that satisfies `γ h` the pattern of level `h` of `σ` has probability at
  least `t` at almost all stages.
-/

@[expose] public section

universe u v w

open FirstOrder FirstOrder.Language Filter Cardinal FiniteEntropy Finset

namespace P0158

/-- **A diagonal choice.** If for every `N` the condition `cond j N` holds from some `j` on, then
there is a sequence `Nf j` that tends to infinity such that `cond j (Nf j)` holds for all `j`. -/
theorem exists_diag (cond : ℕ → ℕ → Prop) (h0 : ∀ j, cond j 0)
    (h : ∀ N, ∀ᶠ j in atTop, cond j N) :
    ∃ Nf : ℕ → ℕ, (∀ j, cond j (Nf j)) ∧ ∀ G, ∀ᶠ j in atTop, G ≤ Nf j := by
  classical
  refine ⟨fun j => Nat.findGreatest (cond j) j, fun j => Nat.findGreatest_spec (Nat.zero_le j)
    (h0 j), fun G => ?_⟩
  filter_upwards [h G, eventually_ge_atTop G] with j hj hG
  exact Nat.le_findGreatest hG hj

/-- A formula that says that the truth values of finitely many formulas form one of the given
patterns. -/
theorem exists_formula_pattern {L : Language.{u, v}} {M : Type w} [L.Structure M] {V : Type*}
    {h : ℕ} (ψ : Fin h → L.Formula V) (G : Finset (Fin h → Bool)) :
    ∃ γ : L.Formula V, ∀ σ : V → M, γ.Realize σ ↔
      ∃ π ∈ G, ∀ i, ((ψ i).Realize σ ↔ π i = true) := by
  classical
  refine ⟨Formula.iSup fun π : G => Formula.iInf fun i : Fin h =>
    if π.1 i = true then ψ i else (ψ i).not, fun σ => ?_⟩
  rw [Formula.realize_iSup]
  constructor
  · rintro ⟨π, hπ⟩
    rw [Formula.realize_iInf] at hπ
    refine ⟨π.1, π.2, fun i => ?_⟩
    have := hπ i
    by_cases hi : π.1 i = true
    · rw [ite_eq_left hi] at this
      exact iff_of_true this hi
    · rw [ite_eq_right hi] at this
      exact iff_of_false this hi
  · rintro ⟨π, hπG, hπ⟩
    refine ⟨⟨π, hπG⟩, ?_⟩
    rw [Formula.realize_iInf]
    intro i
    by_cases hi : π i = true
    · rw [ite_eq_left hi]
      exact (hπ i).2 hi
    · rw [ite_eq_right hi]
      exact fun h' => hi ((hπ i).1 h')

open Classical in
/-- **Few patterns over every point give a small conditional entropy.** Suppose that outside an
event `bad`, whose probability times `h` is at most `1`, there are no `K` points of the sample
space with the same value of `pnt` and pairwise different patterns. Then the conditional entropy
of the pattern given `pnt` is at most `log K + 2 * log 2`. -/
theorem condEntropy_pattern_le {Ω : Type w} [Fintype Ω] {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω)
    (hP1 : ∑ ω, P ω = 1) {𝒳 : Type*} (pnt : Ω → 𝒳) {h K : ℕ} (hK : 1 ≤ K)
    (pat : Ω → Fin h → Prop) (bad : Ω → Prop) (hbad : cprob P bad * h ≤ 1)
    (hcount : ∀ (x : 𝒳) (ω : Fin K → Ω), (∀ n, pnt (ω n) = x) → (∀ n, ¬ bad (ω n)) →
      ¬ ∀ n n', n ≠ n' → ∃ i, ¬ (pat (ω n) i ↔ pat (ω n') i)) :
    condEntropy P (fun ω => (ULift.up (fun i => decide (pat ω i)) : ULift.{w} (Fin h → Bool)))
      pnt ≤ Real.log K + 2 * Real.log 2 := by
  obtain ⟨J, hJ⟩ : ∃ J : Ω → ULift.{w} (Fin h → Bool),
      J = fun ω => ULift.up (fun i => decide (pat ω i)) := ⟨_, rfl⟩
  rw [← hJ]
  obtain ⟨good, hgooddef⟩ : ∃ good : 𝒳 → Finset (ULift.{w} (Fin h → Bool)),
      good = fun x => (univ.filter fun ω => pnt ω = x ∧ ¬ bad ω).image J := ⟨_, rfl⟩
  have hgood : ∀ x, (good x).card ≤ K := by
    intro x
    by_contra hlt
    push Not at hlt
    have hmemgood : ∀ π, π ∈ good x → ∃ ω, (pnt ω = x ∧ ¬ bad ω) ∧ J ω = π := by
      intro π hπ
      rw [hgooddef] at hπ
      obtain ⟨ω, hω, hωJ⟩ := mem_image.1 hπ
      exact ⟨ω, (mem_filter.1 hω).2, hωJ⟩
    have hmem : ∀ n : Fin K, ∃ ω, (pnt ω = x ∧ ¬ bad ω) ∧
        J ω = ((good x).equivFin.symm ⟨n.1, n.2.trans hlt⟩).1 := fun n =>
      hmemgood _ ((good x).equivFin.symm ⟨n.1, n.2.trans hlt⟩).2
    choose ω hω hωJ using hmem
    refine hcount x ω (fun n => (hω n).1) (fun n => (hω n).2) fun n n' hnn' => ?_
    by_contra hall
    push Not at hall
    have hJeq : J (ω n) = J (ω n') := by
      rw [hJ]
      exact congrArg ULift.up (funext fun i => by simp only [decide_eq_decide]; exact hall i)
    rw [hωJ, hωJ] at hJeq
    have := (good x).equivFin.symm.injective (Subtype.ext hJeq)
    exact hnn' (Fin.ext (by simpa using this))
  have hall : (univ : Finset (ULift.{w} (Fin h → Bool))).card ≤ 2 ^ h := by
    simp
  have h1 := condEntropy_le_of_card_le hP hP1 J pnt bad good univ hK Nat.one_le_two_pow hgood
    hall (fun ω _ hb => by
      rw [hgooddef]
      exact mem_image.2 ⟨ω, mem_filter.2 ⟨mem_univ _, rfl, hb⟩, rfl⟩) (fun ω _ => mem_univ _)
  have h2 : (∑ ω, if bad ω then P ω else 0) = cprob P bad := by
    rw [cprob_eq_prob]
    rfl
  have h3 : Real.log ((2 ^ h : ℕ) : ℝ) = h * Real.log 2 := by
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
  rw [h2, h3] at h1
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h4 : cprob P bad * (h * Real.log 2) ≤ Real.log 2 := by
    calc cprob P bad * (h * Real.log 2) = cprob P bad * h * Real.log 2 := by ring
      _ ≤ 1 * Real.log 2 := mul_le_mul_of_nonneg_right hbad hlog2
      _ = Real.log 2 := one_mul _
  linarith

variable {L : Language.{u, v}} {T : L.Theory} {𝕄 : Type (max u v)} [L.Structure 𝕄] [Nonempty 𝕄]
  {κ : Cardinal.{max u v}} {l m : ℕ} {p : Set (L.Formula (Fin l))}
  {φ : L.Formula (Fin l ⊕ Fin m)} {lam C : ℝ} {st : Stages (𝕄 := 𝕄) p φ lam C}

instance : Nonempty ((opLang L l).Term Empty) :=
  ⟨Term.func (Op.sk (⊥ : L.Formula (Unit ⊕ Fin 0)) : (opLang L l).Functions 0) Fin.elim0⟩

open Classical in
/-- The pattern of level `h` of the witness `Z (false, false)` at the stage `j`: the truth values
of `ρ(w; a i)` for `i < h`. -/
noncomputable def Frame.pat (fr : Frame st) {k : ℕ} (ρ : L.Formula (Fin l ⊕ Fin k))
    (a : ℕ → Fin k → (opLang L l).Term Empty) (j h : ℕ) (ω : st.Ω j) :
    ULift.{max u v} (Fin h → Bool) :=
  ULift.up fun i => decide (ρ.Realize (Sum.elim (st.Z j ω (false, false))
    fun c' => fr.fix j (a i c')))

theorem pmf_id {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (ω : Ω) : pmf P id ω = P ω := by
  classical
  simp only [pmf, id]
  rw [Finset.sum_filter]
  simp

variable [𝕄 ⊨ T] [Countable L.Symbols]

/-- **The entropy of the patterns is bounded.** -/
theorem exists_entropy_bound (fr : Frame st) (hκ : ℵ₀ < κ) (h𝕄 : L.IsSaturated κ 𝕄)
    (hdp : T.DpRankLE p 1) {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {k : ℕ}
    (ρ : L.Formula (Fin l ⊕ Fin k)) (a : ℕ → Fin k → (opLang L l).Term Empty)
    (ha : Function.Surjective a) :
    ∃ B : ℝ, ∀ h, ∀ᶠ j in (𝒰 : Filter ℕ), entropy (st.P j) (fr.pat ρ a j h) ≤ B := by
  classical
  obtain ⟨K, p₀, hp₀, hsplit⟩ := exists_card_le_of_split hκ h𝕄 hdp φ ρ
  obtain ⟨c, hc⟩ := exists_surjective_nat (Fin m → (opLang L l).Term Empty)
  -- the number of instances on which the witnesses agree
  obtain ⟨Nf, hNfc, hNf⟩ := exists_diag (fun j N => N = 0 ∨
      ((∀ b : Fin k → 𝕄, cprob (st.P j) (fun ω => ∃ s s',
        ¬ (ρ.Realize (Sum.elim (st.Z j ω s) b) ↔ ρ.Realize (Sum.elim (st.Z j ω s') b))) ≤
        1 / (N : ℝ) ^ 2) ∧
      ∀ b : Fin m → 𝕄, cprob (st.P j) (fun ω => ∃ s s',
        ¬ (φ.Realize (Sum.elim (st.Z j ω s) b) ↔ φ.Realize (Sum.elim (st.Z j ω s') b))) ≤
        1 / (N : ℝ) ^ 2))
    (fun j => Or.inl rfl) (fun N => by
      rcases Nat.eq_zero_or_pos N with h0 | h0
      · exact Eventually.of_forall fun j => Or.inl h0
      · have hε : (0 : ℝ) < 1 / (N : ℝ) ^ 2 := by positivity
        filter_upwards [st.indist k ρ _ hε, st.indist m φ _ hε] with j h1 h2
        exact Or.inr ⟨h1, h2⟩)
  -- the event that the witnesses do not agree
  have hbad : ∀ (s : Bool × Bool) (j : ℕ), cprob (st.P j) (fun ω => ∃ i ∈ range (Nf j),
      (¬ (ρ.Realize (Sum.elim (st.Z j ω (false, false)) fun c' => fr.fix j (a i c')) ↔
        ρ.Realize (Sum.elim (st.Z j ω s) fun c' => fr.fix j (a i c'))) ∨
      ¬ (φ.Realize (Sum.elim (st.Z j ω (false, false)) fun c' => fr.fix j (c i c')) ↔
        φ.Realize (Sum.elim (st.Z j ω s) fun c' => fr.fix j (c i c'))))) * Nf j ≤ 2 := by
    intro s j
    rcases Nat.eq_zero_or_pos (Nf j) with h0 | h0
    · rw [h0]
      simp
    rcases hNfc j with h0' | ⟨h1, h2⟩
    · omega
    have hN0 : (0 : ℝ) < Nf j := by exact_mod_cast h0
    have hsum := cprob_exists_le (st.nonneg j) (range (Nf j)) fun i ω =>
      (¬ (ρ.Realize (Sum.elim (st.Z j ω (false, false)) fun c' => fr.fix j (a i c')) ↔
        ρ.Realize (Sum.elim (st.Z j ω s) fun c' => fr.fix j (a i c'))) ∨
      ¬ (φ.Realize (Sum.elim (st.Z j ω (false, false)) fun c' => fr.fix j (c i c')) ↔
        φ.Realize (Sum.elim (st.Z j ω s) fun c' => fr.fix j (c i c'))))
    have hterm : ∀ i ∈ range (Nf j), cprob (st.P j) (fun ω =>
        (¬ (ρ.Realize (Sum.elim (st.Z j ω (false, false)) fun c' => fr.fix j (a i c')) ↔
          ρ.Realize (Sum.elim (st.Z j ω s) fun c' => fr.fix j (a i c'))) ∨
        ¬ (φ.Realize (Sum.elim (st.Z j ω (false, false)) fun c' => fr.fix j (c i c')) ↔
          φ.Realize (Sum.elim (st.Z j ω s) fun c' => fr.fix j (c i c'))))) ≤
        2 / (Nf j : ℝ) ^ 2 := by
      intro i _
      refine (cprob_or_le (st.nonneg j) _ _).trans ?_
      have e1 := (cprob_mono (st.nonneg j) (E' := fun ω => ∃ s₁ s₂,
        ¬ (ρ.Realize (Sum.elim (st.Z j ω s₁) fun c' => fr.fix j (a i c')) ↔
          ρ.Realize (Sum.elim (st.Z j ω s₂) fun c' => fr.fix j (a i c')))) fun ω _ hω =>
            ⟨(false, false), s, hω⟩).trans (h1 _)
      have e2 := (cprob_mono (st.nonneg j) (E' := fun ω => ∃ s₁ s₂,
        ¬ (φ.Realize (Sum.elim (st.Z j ω s₁) fun c' => fr.fix j (c i c')) ↔
          φ.Realize (Sum.elim (st.Z j ω s₂) fun c' => fr.fix j (c i c')))) fun ω _ hω =>
            ⟨(false, false), s, hω⟩).trans (h2 _)
      have : (2 : ℝ) / (Nf j : ℝ) ^ 2 = 1 / (Nf j : ℝ) ^ 2 + 1 / (Nf j : ℝ) ^ 2 := by ring
      rw [this]
      exact add_le_add e1 e2
    have h3 := hsum.trans (sum_le_sum hterm)
    rw [Finset.sum_const, card_range, nsmul_eq_mul] at h3
    calc _ ≤ ((Nf j : ℝ) * (2 / (Nf j : ℝ) ^ 2)) * Nf j := mul_le_mul_of_nonneg_right h3 hN0.le
      _ = 2 := by field_simp
  obtain ⟨B₀, hB₀⟩ : ∃ B₀ : ℝ, B₀ = Real.log ((max K 1 : ℕ) : ℝ) + 2 * Real.log 2 := ⟨_, rfl⟩
  refine ⟨(B₀ + (1 + C) * B₀) / (1 - lam), fun h => ?_⟩
  have evX := eventually_not_exists_split fr hκ h𝕄 h𝒰 ρ hp₀ hsplit st.X (true, false)
    (fun j ω => by rw [st.realize_X]; simp) (fun j ω => (st.realize_X j ω _).2 rfl) a ha c hc
    Nf hNf h
  have evY := eventually_not_exists_split fr hκ h𝕄 h𝒰 ρ hp₀ hsplit st.Y (false, true)
    (fun j ω => by rw [st.realize_Y]; simp) (fun j ω => (st.realize_Y j ω _).2 rfl) a ha c hc
    Nf hNf h
  filter_upwards [evX, evY, (hNf (2 * h)).filter_mono h𝒰] with j hX hY hN
  -- the two conditional entropies
  have key : ∀ (pnt : st.Ω j → Fin m → 𝕄) (s : Bool × Bool),
      (∀ (x : Fin m → 𝕄) (ω : Fin K → st.Ω j), (∀ n, pnt (ω n) = x) →
        (∀ n, ∀ i < Nf j,
          (ρ.Realize (Sum.elim (st.Z j (ω n) (false, false)) fun c' => fr.fix j (a i c')) ↔
            ρ.Realize (Sum.elim (st.Z j (ω n) s) fun c' => fr.fix j (a i c'))) ∧
          (φ.Realize (Sum.elim (st.Z j (ω n) (false, false)) fun c' => fr.fix j (c i c')) ↔
            φ.Realize (Sum.elim (st.Z j (ω n) s) fun c' => fr.fix j (c i c')))) →
        ¬ ∀ n n', n ≠ n' → ∃ i < h,
          ¬ (ρ.Realize (Sum.elim (st.Z j (ω n) (false, false)) fun c' => fr.fix j (a i c')) ↔
            ρ.Realize (Sum.elim (st.Z j (ω n') (false, false))
              fun c' => fr.fix j (a i c')))) →
      condEntropy (st.P j) (fr.pat ρ a j h) pnt ≤ B₀ := by
    intro pnt s hcnt
    rw [hB₀]
    refine condEntropy_pattern_le (st.nonneg j) (st.sum_one j) pnt (le_max_right K 1)
      (fun ω (i : Fin h) => ρ.Realize (Sum.elim (st.Z j ω (false, false))
        fun c' => fr.fix j (a i c')))
      (fun ω => ∃ i ∈ range (Nf j),
        (¬ (ρ.Realize (Sum.elim (st.Z j ω (false, false)) fun c' => fr.fix j (a i c')) ↔
          ρ.Realize (Sum.elim (st.Z j ω s) fun c' => fr.fix j (a i c'))) ∨
        ¬ (φ.Realize (Sum.elim (st.Z j ω (false, false)) fun c' => fr.fix j (c i c')) ↔
          φ.Realize (Sum.elim (st.Z j ω s) fun c' => fr.fix j (c i c'))))) ?_ ?_
    · have h1 := hbad s j
      have h2 := cprob_nonneg (st.nonneg j) (fun ω => ∃ i ∈ range (Nf j),
        (¬ (ρ.Realize (Sum.elim (st.Z j ω (false, false)) fun c' => fr.fix j (a i c')) ↔
          ρ.Realize (Sum.elim (st.Z j ω s) fun c' => fr.fix j (a i c'))) ∨
        ¬ (φ.Realize (Sum.elim (st.Z j ω (false, false)) fun c' => fr.fix j (c i c')) ↔
          φ.Realize (Sum.elim (st.Z j ω s) fun c' => fr.fix j (c i c')))))
      have h3 : (2 * (h : ℝ)) ≤ Nf j := by exact_mod_cast hN
      nlinarith
    · intro x ω hx hnb hdist
      refine hcnt x (fun n => ω (Fin.castLE (le_max_left K 1) n)) (fun n => hx _)
        (fun n i hi => ?_) fun n n' hnn' => ?_
      · have := hnb (Fin.castLE (le_max_left K 1) n)
        by_contra hcon
        refine this ⟨i, mem_range.2 hi, ?_⟩
        by_contra hcon'
        rw [not_or, not_not, not_not] at hcon'
        exact hcon hcon'
      · obtain ⟨i, hi⟩ := hdist (Fin.castLE (le_max_left K 1) n)
          (Fin.castLE (le_max_left K 1) n') fun he => hnn' (Fin.castLE_injective _ he)
        exact ⟨i.1, i.2, hi⟩
  have hcX := key (st.X j) (true, false) hX
  have hcY := key (st.Y j) (false, true) hY
  have hmi := st.info j (st.Ω j) (st.P j) (st.nonneg j) (st.sum_one j) id (pmf_id (st.P j))
    (ULift.{max u v} (Fin h → Bool)) (fr.pat ρ a j h)
  have hent := entropy_le_of_mi_le (st.nonneg j) st.lam_nonneg st.C_nonneg (fr.pat ρ a j h)
    (st.X j) (st.Y j) hmi
  have h1C : 0 ≤ 1 + C := by linarith [st.C_nonneg]
  have := mul_le_mul_of_nonneg_left hcX h1C
  rw [le_div_iff₀ (by linarith [st.lam_lt_one])]
  linarith

/-- **Formulas for patterns that are not rare.** The variables of the formulas `γ h` are the
fixed elements and the coordinates of one tuple `w`. -/
theorem exists_atom_formulas (fr : Frame st) (hκ : ℵ₀ < κ) (h𝕄 : L.IsSaturated κ 𝕄)
    (hdp : T.DpRankLE p 1) {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {k : ℕ}
    (ρ : L.Formula (Fin l ⊕ Fin k)) (a : ℕ → Fin k → (opLang L l).Term Empty)
    (ha : Function.Surjective a) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ ∃ γ : ℕ → L.Formula ((opLang L l).Term Empty ⊕ Fin l),
      (∀ H, ∀ᶠ j in (𝒰 : Filter ℕ), cprob (st.P j) (fun ω => ∃ h ≤ H,
        ¬ (γ h).Realize (Sum.elim (fr.fix j) (st.Z j ω (false, false)))) ≤ ε) ∧
      ∀ (σ₀ : (opLang L l).Term Empty → 𝕄) (u : Fin l → 𝕄) (h : ℕ),
        (γ h).Realize (Sum.elim σ₀ u) →
        ∀ᶠ j in (𝒰 : Filter ℕ), t ≤ cprob (st.P j) (fun ω => ∀ i < h,
          (ρ.Realize (Sum.elim (st.Z j ω (false, false)) fun c' => fr.fix j (a i c')) ↔
            ρ.Realize (Sum.elim u fun c' => σ₀ (a i c')))) := by
  classical
  obtain ⟨B, hB⟩ := exists_entropy_bound fr hκ h𝕄 hdp h𝒰 ρ a ha
  obtain ⟨B', hB'⟩ : ∃ B' : ℝ, B' = max B 1 := ⟨_, rfl⟩
  have hB'1 : 1 ≤ B' := hB' ▸ le_max_right B 1
  have hBB' : B ≤ B' := hB' ▸ le_max_left B 1
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = Real.exp (-(B' / ε)) := ⟨_, rfl⟩
  have ht0 : 0 < t := ht ▸ Real.exp_pos _
  have hlogt : Real.log (1 / t) = B' / ε := by
    rw [one_div, Real.log_inv, ht, Real.log_exp, neg_neg]
  -- the patterns that are not rare
  have hG : ∀ h, ∃ G : Finset (ULift.{max u v} (Fin h → Bool)), ∀ᶠ j in (𝒰 : Filter ℕ),
      (univ.filter fun π => t ≤ pmf (st.P j) (fr.pat ρ a j h) π) = G := fun h =>
    exists_eventually_eq_of_finite 𝒰 _
  choose G hG using hG
  have hψ : ∀ (i : ℕ) (σ₀ : (opLang L l).Term Empty → 𝕄) (u : Fin l → 𝕄),
      (ρ.relabel (Sum.elim Sum.inr fun c' => Sum.inl (a i c')) :
        L.Formula ((opLang L l).Term Empty ⊕ Fin l)).Realize (Sum.elim σ₀ u) ↔
      ρ.Realize (Sum.elim u fun c' => σ₀ (a i c')) := by
    intro i σ₀ u
    rw [Formula.realize_relabel]
    congr! 1
    funext x
    rcases x with x | x <;> rfl
  have hγ : ∀ h, ∃ γ : L.Formula ((opLang L l).Term Empty ⊕ Fin l),
      ∀ σ : (opLang L l).Term Empty ⊕ Fin l → 𝕄, γ.Realize σ ↔ ∃ π ∈ (G h).image ULift.down,
        ∀ i : Fin h, ((ρ.relabel (Sum.elim Sum.inr fun c' => Sum.inl (a i c')) :
          L.Formula ((opLang L l).Term Empty ⊕ Fin l)).Realize σ ↔ π i = true) := fun h =>
    exists_formula_pattern _ _
  choose γ hγ using hγ
  refine ⟨t, ht0, γ, fun H => ?_, fun σ₀ u h hσ => ?_⟩
  · filter_upwards [hB H, (eventually_all_finset (range (H + 1))).2 fun h _ => hG h]
      with j hent hGj
    have hincl : ∀ ω : st.Ω j, (∃ h ≤ H,
        ¬ (γ h).Realize (Sum.elim (fr.fix j) (st.Z j ω (false, false)))) →
        pmf (st.P j) (fr.pat ρ a j H) (fr.pat ρ a j H ω) < t := by
      rintro ω ⟨h, hh, hω⟩
      by_contra hge
      push Not at hge
      refine hω ((hγ h _).2 ⟨(fr.pat ρ a j h ω).down,
        mem_image.2 ⟨fr.pat ρ a j h ω, ?_, rfl⟩, fun i => ?_⟩)
      · rw [← hGj h (mem_range.2 (Nat.lt_succ_of_le hh)), mem_filter]
        refine ⟨mem_univ _, hge.trans ?_⟩
        exact pmf_le_pmf_comp (st.nonneg j) (fr.pat ρ a j H)
          (fun π : ULift.{max u v} (Fin H → Bool) =>
            (ULift.up fun i : Fin h => π.down (Fin.castLE hh i) :
              ULift.{max u v} (Fin h → Bool))) (fr.pat ρ a j H ω)
      · exact (hψ i _ _).trans decide_eq_true_iff.symm
    have h1 : cprob (st.P j) (fun ω => ∃ h ≤ H,
        ¬ (γ h).Realize (Sum.elim (fr.fix j) (st.Z j ω (false, false)))) ≤
        cprob (st.P j) (fun ω => pmf (st.P j) (fr.pat ρ a j H) (fr.pat ρ a j H ω) < t) :=
      cprob_mono (st.nonneg j) fun ω _ => hincl ω
    have h2 := sum_mul_log_le_entropy (st.nonneg j) (st.sum_one j) (fr.pat ρ a j H) t
    have h3 : (∑ ω, if pmf (st.P j) (fr.pat ρ a j H) (fr.pat ρ a j H ω) < t then st.P j ω
        else 0) = cprob (st.P j)
          (fun ω => pmf (st.P j) (fr.pat ρ a j H) (fr.pat ρ a j H ω) < t) := by
      rw [cprob_eq_prob]
      rfl
    rw [h3, hlogt] at h2
    have h4 : cprob (st.P j)
        (fun ω => pmf (st.P j) (fr.pat ρ a j H) (fr.pat ρ a j H ω) < t) ≤ ε := by
      have h5 : cprob (st.P j)
          (fun ω => pmf (st.P j) (fr.pat ρ a j H) (fr.pat ρ a j H ω) < t) * (B' / ε) ≤ B' := by
        linarith
      have h6 : 0 < B' / ε := by positivity
      have h7 : ε * (B' / ε) = B' := by field_simp
      exact le_of_mul_le_mul_right (h5.trans_eq h7.symm) h6
    exact h1.trans h4
  · obtain ⟨π, hπG, hπ⟩ := (hγ h _).1 hσ
    obtain ⟨π', hπ'G, rfl⟩ := mem_image.1 hπG
    filter_upwards [hG h] with j hGj
    rw [← hGj, mem_filter] at hπ'G
    refine hπ'G.2.trans ?_
    have e : pmf (st.P j) (fr.pat ρ a j h) π' =
        cprob (st.P j) (fun ω => fr.pat ρ a j h ω = π') := by
      rw [cprob_eq_prob]
      unfold prob pmf
      rw [Finset.sum_filter]
      exact sum_congr rfl fun ω _ => by congr
    rw [e]
    refine cprob_mono (st.nonneg j) fun ω _ hω i hi => ?_
    have h1 := hπ ⟨i, hi⟩
    rw [hψ] at h1
    rw [h1, ← hω]
    exact decide_eq_true_iff.symm

end P0158
