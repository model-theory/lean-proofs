module

public import Formalized.P0158.Atoms
public import Formalized.Common.GenericallyStable.Scheme

/-!
# A generically stable type in the limit

Let `σ₀` be an assignment of the fixed elements, as it comes from a realization in the limit, and
let `M` be the set of its values. Suppose that for a tuple `u` and every formula `ρ(w; y)` the
patterns of `u` of all levels have a probability, for the witness `Z (false, false)`, that is
bounded from below at almost all stages (see `P0158.exists_atom_formulas`). Then `u` realizes over
`M` a global type that is generically stable over `M`
(`P0158.Frame.exists_isGenericallyStableOver`).

For the proof we choose a level `h₀` at which the probability `a` of the pattern of `u` is nearly
as small as possible (`P0158.exists_grid`). Let `ψ₀` say that a tuple has the pattern of `u` of
level `h₀`. For a tuple `b` of fixed elements the formula `ψ₀(w) ∧ ρ(w; b)` has a probability of
at least `a` if `ρ(u; b)` is true, and less than `a / 8` otherwise. A table for this formula
gives a definition of the `ρ`-type of `u` over `M`, and the entries of the table are elements of
`M` that satisfy `ρ(w; b)` whenever `b` satisfies the definition.
-/

@[expose] public section

universe u v

open FirstOrder FirstOrder.Language Filter Cardinal FiniteEntropy Finset

namespace P0158

/-- **A level at which the probability is nearly minimal.** Let `q j h` be numbers in `[0, 1]`
such that for every `h` we have `t ≤ q j h` for almost all `j`. Then there are `a > 0` and `h₀`
such that `a ≤ q j h` for every `h` and almost all `j`, and `q j h₀ < 9 / 8 * a` for almost
all `j`. -/
theorem exists_grid (𝒰 : Ultrafilter ℕ) (q : ℕ → ℕ → ℝ) {t : ℝ} (ht : 0 < t)
    (hq1 : ∀ j h, q j h ≤ 1) (hqt : ∀ h, ∀ᶠ j in (𝒰 : Filter ℕ), t ≤ q j h) :
    ∃ (a : ℝ) (h₀ : ℕ), 0 < a ∧ (∀ h, ∀ᶠ j in (𝒰 : Filter ℕ), a ≤ q j h) ∧
      ∀ᶠ j in (𝒰 : Filter ℕ), q j h₀ < 9 / 8 * a := by
  classical
  obtain ⟨I, hI⟩ := pow_unbounded_of_one_lt (1 / t) (by norm_num : (1 : ℝ) < 9 / 8)
  have hI' : 1 < t * (9 / 8 : ℝ) ^ I := by
    rw [div_lt_iff₀ ht] at hI
    linarith
  have hbig : ∀ h i, I ≤ i → ¬ ∀ᶠ j in (𝒰 : Filter ℕ), t * (9 / 8 : ℝ) ^ i ≤ q j h := by
    intro h i hi hev
    obtain ⟨j, hj⟩ := hev.exists
    have h1 : (9 / 8 : ℝ) ^ I ≤ (9 / 8 : ℝ) ^ i := pow_le_pow_right₀ (by norm_num) hi
    have h2 := mul_le_mul_of_nonneg_left h1 ht.le
    linarith [hq1 j h]
  obtain ⟨n, hn⟩ : ∃ n : ℕ → ℕ, ∀ h,
      n h = Nat.findGreatest (fun i => ∀ᶠ j in (𝒰 : Filter ℕ), t * (9 / 8 : ℝ) ^ i ≤ q j h) I :=
    ⟨_, fun _ => rfl⟩
  have hn1 : ∀ h, ∀ᶠ j in (𝒰 : Filter ℕ), t * (9 / 8 : ℝ) ^ n h ≤ q j h := by
    intro h
    rw [hn]
    exact Nat.findGreatest_spec (P := fun i => ∀ᶠ j in (𝒰 : Filter ℕ),
      t * (9 / 8 : ℝ) ^ i ≤ q j h) (Nat.zero_le I) (by simpa using hqt h)
  have hn2 : ∀ h, ¬ ∀ᶠ j in (𝒰 : Filter ℕ), t * (9 / 8 : ℝ) ^ (n h + 1) ≤ q j h := by
    intro h
    by_cases hle : n h + 1 ≤ I
    · rw [hn]
      exact Nat.findGreatest_is_greatest (P := fun i => ∀ᶠ j in (𝒰 : Filter ℕ),
        t * (9 / 8 : ℝ) ^ i ≤ q j h) (Nat.lt_succ_self _) (hn h ▸ hle)
    · exact hbig h _ (by omega)
  -- a level at which `n` is minimal
  obtain ⟨h₀, hh₀⟩ : ∃ h₀, ∀ h, n h₀ ≤ n h := by
    have hex : ∃ v, ∃ h, n h = v := ⟨n 0, 0, rfl⟩
    obtain ⟨h₀, hh₀⟩ := Nat.find_spec hex
    exact ⟨h₀, fun h => hh₀ ▸ Nat.find_min' hex ⟨h, rfl⟩⟩
  refine ⟨t * (9 / 8 : ℝ) ^ n h₀, h₀, by positivity, fun h => ?_, ?_⟩
  · refine (hn1 h).mono fun j hj => le_trans ?_ hj
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (hh₀ h)) ht.le
  · refine (Ultrafilter.eventually_not.2 (hn2 h₀)).mono fun j hj => ?_
    rw [not_le, pow_succ] at hj
    linarith

/-- The probabilities of two disjoint events inside a third one. -/
theorem cprob_add_le {Ω : Type*} [Fintype Ω] {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {E F G : Ω → Prop}
    (hE : ∀ ω, E ω → G ω) (hF : ∀ ω, F ω → G ω) (hEF : ∀ ω, E ω → ¬ F ω) :
    cprob P E + cprob P F ≤ cprob P G := by
  classical
  unfold cprob prob
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  have := hP ω
  by_cases h1 : E ω
  · simp [h1, hEF ω h1, hE ω h1]
  · by_cases h2 : F ω
    · simp [h1, h2, hF ω h2]
    · simp only [h1, h2, ite_false, add_zero]
      split_ifs <;> simp [this]

theorem freq_congr {ι : Type*} [Fintype ι] {A B : ι → Prop} (h : ∀ i, A i ↔ B i) :
    P0153.freq A = P0153.freq B := by
  have : A = B := funext fun i => propext (h i)
  rw [this]

theorem exists_of_freq_pos {ι : Type*} [Fintype ι] {A : ι → Prop} (h : 0 < P0153.freq A) :
    ∃ i, A i := by
  by_contra hcon
  push Not at hcon
  have : P0153.freq A = 0 := by
    unfold P0153.freq
    simp [hcon]
  linarith

variable {L : Language.{u, v}} {𝕄 : Type (max u v)} [L.Structure 𝕄] [Nonempty 𝕄] {l m : ℕ}
  {p : Set (L.Formula (Fin l))} {φ : L.Formula (Fin l ⊕ Fin m)} {lam C : ℝ}
  {st : Stages (𝕄 := 𝕄) p φ lam C}

/-- **A generically stable type from patterns that are not rare.** Let `σ₀` be an assignment of
the fixed elements whose values form an elementary substructure `M`, and such that a formula about
fixed elements is true for `σ₀` if and only if it is true at almost all stages. Let `u` be a tuple
such that for every formula `ρ(w; y)` the patterns of `u` of all levels have a probability for the
witness `Z (false, false)` that is bounded from below at almost all stages. Then `u` realizes over
`M` a global type that is generically stable over `M`. -/
theorem Frame.exists_isGenericallyStableOver (fr : Frame st) {𝒰 : Ultrafilter ℕ}
    {σ₀ : (opLang L l).Term Empty → 𝕄} (hmod : IsModelSet L (Set.range σ₀))
    (htr : ∀ {α : Type (max u v)} (θ : L.Formula α) (ts : α → (opLang L l).Term Empty),
      θ.Realize (fun x => σ₀ (ts x)) ↔
        ∀ᶠ j in (𝒰 : Filter ℕ), θ.Realize fun x => fr.fix j (ts x))
    (u : Fin l → 𝕄)
    (hatoms : ∀ (k : ℕ) (ρ : L.Formula (Fin l ⊕ Fin k)),
      ∃ a : ℕ → Fin k → (opLang L l).Term Empty, Function.Surjective a ∧ ∃ t : ℝ, 0 < t ∧
        ∀ h, ∀ᶠ j in (𝒰 : Filter ℕ), t ≤ cprob (st.P j) (fun ω => ∀ i < h,
          (ρ.Realize (Sum.elim (st.Z j ω (false, false)) fun c' => fr.fix j (a i c')) ↔
            ρ.Realize (Sum.elim u fun c' => σ₀ (a i c'))))) :
    ∃ P : L.GlobalType 𝕄 (Fin l), P.IsGenericallyStableOver (Set.range σ₀) ∧
      P.Realizes (Set.range σ₀) u := by
  classical
  refine GlobalType.exists_isGenericallyStableOver_of_scheme fun k ρ => ?_
  obtain ⟨a, ha, t, ht, hat⟩ := hatoms k ρ
  -- the events that the witness has the pattern of `u`
  obtain ⟨A, hA⟩ : ∃ A : ∀ j, ℕ → st.Ω j → Prop, ∀ j h ω, A j h ω ↔ ∀ i < h,
      (ρ.Realize (Sum.elim (st.Z j ω (false, false)) fun c' => fr.fix j (a i c')) ↔
        ρ.Realize (Sum.elim u fun c' => σ₀ (a i c'))) := ⟨_, fun _ _ _ => Iff.rfl⟩
  have hat' : ∀ h, ∀ᶠ j in (𝒰 : Filter ℕ), t ≤ cprob (st.P j) (A j h) := fun h =>
    (hat h).mono fun j hj => hj.trans (cprob_mono (st.nonneg j) fun ω _ hω => (hA j h ω).2 hω)
  obtain ⟨a₀, h₀, ha₀, hall, hh₀⟩ := exists_grid 𝒰 (fun j h => cprob (st.P j) (A j h)) ht
    (fun j h => cprob_le_one (st.nonneg j) (st.sum_one j) _) hat'
  -- the formula `ψ₀(w) ∧ ρ(w; y)`
  obtain ⟨s, hs⟩ : ∃ s : Fin h₀ → Bool, ∀ i, s i = true ↔
      ρ.Realize (Sum.elim u fun c' => σ₀ (a i c')) :=
    ⟨fun i => decide _, fun i => decide_eq_true_iff⟩
  obtain ⟨χ, hχ⟩ : ∃ χ : L.Formula (Fin l ⊕ (Fin k ⊕ Fin (h₀ * k))),
      ∀ (w : Fin l → 𝕄) (y : Fin k → 𝕄) (z : Fin (h₀ * k) → 𝕄),
        χ.Realize (Sum.elim w (Sum.elim y z)) ↔ ρ.Realize (Sum.elim w y) ∧
          ∀ i : Fin h₀, (ρ.Realize (Sum.elim w fun c' => z (finProdFinEquiv (i, c'))) ↔
            s i = true) := by
    refine ⟨(ρ.relabel (Sum.elim Sum.inl fun y => Sum.inr (Sum.inl y))) ⊓
      Formula.iInf fun i : Fin h₀ => Formula.signed (s i)
        (ρ.relabel (Sum.elim Sum.inl fun c' => Sum.inr (Sum.inr (finProdFinEquiv (i, c'))))),
      fun w y z => ?_⟩
    rw [Formula.realize_inf, Formula.realize_iInf]
    refine and_congr ?_ (forall_congr' fun i => ?_)
    · rw [Formula.realize_relabel]
      congr! 1
      funext x
      rcases x with x | x <;> rfl
    · rw [Formula.realize_signed, Formula.realize_relabel]
      congr! 2
      funext x
      rcases x with x | x <;> rfl
  obtain ⟨d, hd⟩ : ∃ d : Fin (h₀ * k) → (opLang L l).Term Empty,
      ∀ (i : Fin h₀) (c' : Fin k), d (finProdFinEquiv (i, c')) = a i c' :=
    ⟨fun x => a (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2, fun i c' => by simp⟩
  -- the table
  obtain ⟨E, hE⟩ := exists_nat_one_div_lt (by positivity : (0 : ℝ) < a₀ / 4)
  obtain ⟨n, hn⟩ : ∃ n, n = fr.tabSize k (h₀ * k) χ E := ⟨_, rfl⟩
  obtain ⟨Tt, hTt⟩ : ∃ Tt : Fin n → Fin l → (opLang L l).Term Empty, ∀ (j : ℕ) (b : Fin k → 𝕄),
      |P0153.freq (fun i : Fin n => χ.Realize (Sum.elim (fun c => fr.fix j (Tt i c))
          (Sum.elim b fun x => fr.fix j (d x)))) -
        cprob (st.P j) (fun ω => χ.Realize (Sum.elim (st.Z j ω (false, false))
          (Sum.elim b fun x => fr.fix j (d x))))| ≤ 1 / ((E : ℝ) + 1) := by
    subst hn
    exact ⟨fun i c => Term.func (Op.tab k χ E i.1 c : (opLang L l).Functions (h₀ * k)) d,
      fun j b => fr.tab_spec j k _ χ E (fun x => fr.fix j (d x)) b⟩
  -- the definition
  obtain ⟨ψi, hψi⟩ : ∃ ψi : Fin n → L.Formula (Fin k ⊕ (opLang L l).Term Empty),
      ∀ (i : Fin n) (v : Fin k ⊕ (opLang L l).Term Empty → 𝕄), (ψi i).Realize v ↔
        χ.Realize (Sum.elim (fun c => v (.inr (Tt i c)))
          (Sum.elim (fun y => v (.inl y)) fun x => v (.inr (d x)))) := by
    refine ⟨fun i => χ.relabel (Sum.elim (fun c => .inr (Tt i c))
      (Sum.elim (fun y => .inl y) fun x => .inr (d x))), fun i v => ?_⟩
    rw [Formula.realize_relabel]
    congr! 1
    funext x
    rcases x with x | x | x <;> rfl
  obtain ⟨D, hD⟩ := exists_formula_pattern (M := 𝕄) ψi
    (univ.filter fun π : Fin n → Bool => a₀ / 2 < P0153.freq fun i => π i = true)
  have hDfreq : ∀ v : Fin k ⊕ (opLang L l).Term Empty → 𝕄,
      D.Realize v ↔ a₀ / 2 < P0153.freq fun i : Fin n => (ψi i).Realize v := by
    intro v
    rw [hD]
    constructor
    · rintro ⟨π, hπG, hπ⟩
      rw [freq_congr hπ]
      exact (mem_filter.1 hπG).2
    · intro h
      refine ⟨fun i => decide ((ψi i).Realize v), mem_filter.2 ⟨mem_univ _, ?_⟩,
        fun i => decide_eq_true_iff.symm⟩
      rw [freq_congr fun i => decide_eq_true_iff]
      exact h
  -- the two properties
  have hi : ∀ b : Fin k → 𝕄, (∀ i, b i ∈ Set.range σ₀) →
      (ρ.Realize (Sum.elim u b) ↔ D.Realize (Sum.elim b fun t => σ₀ t)) := by
    intro b hb
    choose tb htb using hb
    obtain rfl : b = fun i => σ₀ (tb i) := funext fun i => (htb i).symm
    obtain ⟨ib, rfl⟩ := ha tb
    have htr := htr D (Sum.elim (a ib) id)
    have e1 : (fun x => σ₀ (Sum.elim (a ib) id x)) =
        Sum.elim (fun i => σ₀ (a ib i)) fun t => σ₀ t := by
      funext x
      rcases x with x | x <;> rfl
    rw [e1] at htr
    have hstage : ∀ j, D.Realize (fun x => fr.fix j (Sum.elim (a ib) id x)) ↔
        a₀ / 2 < P0153.freq (fun i : Fin n => χ.Realize (Sum.elim (fun c => fr.fix j (Tt i c))
          (Sum.elim (fun y => fr.fix j (a ib y)) fun x => fr.fix j (d x)))) := by
      intro j
      rw [hDfreq]
      rw [freq_congr fun i => hψi i _]
      rfl
    have hχA : ∀ j (ω : st.Ω j), χ.Realize (Sum.elim (st.Z j ω (false, false))
        (Sum.elim (fun y => fr.fix j (a ib y)) fun x => fr.fix j (d x))) ↔
        ρ.Realize (Sum.elim (st.Z j ω (false, false)) fun y => fr.fix j (a ib y)) ∧
          A j h₀ ω := by
      intro j ω
      rw [hχ, hA]
      refine and_congr Iff.rfl ⟨fun h i hi => ?_, fun h i => ?_⟩
      · have := h ⟨i, hi⟩
        simp only [hd] at this
        rw [this, hs]
      · have := h i.1 i.2
        simp only [hd]
        rw [this, hs]
    have hE' : 1 / ((E : ℝ) + 1) ≤ a₀ / 4 := hE.le
    by_cases hρ : ρ.Realize (Sum.elim u fun i => σ₀ (a ib i))
    · refine iff_of_true hρ (htr.2 ?_)
      filter_upwards [hall (max h₀ (ib + 1))] with j hj
      rw [hstage]
      have h1 := hTt j fun y => fr.fix j (a ib y)
      have h2 : cprob (st.P j) (A j (max h₀ (ib + 1))) ≤ cprob (st.P j) (fun ω =>
          χ.Realize (Sum.elim (st.Z j ω (false, false))
            (Sum.elim (fun y => fr.fix j (a ib y)) fun x => fr.fix j (d x)))) :=
        cprob_mono (st.nonneg j) fun ω _ hω => by
          rw [hχA]
          rw [hA] at hω
          refine ⟨(hω ib (lt_of_lt_of_le (Nat.lt_succ_self ib) (le_max_right _ _))).2 hρ, ?_⟩
          rw [hA]
          exact fun i hi => hω i (lt_of_lt_of_le hi (le_max_left _ _))
      have h3 := (abs_le.1 h1).1
      linarith
    · refine iff_of_false hρ fun hDσ => ?_
      obtain ⟨j, hj, hj0, hDj⟩ := ((hall (max h₀ (ib + 1))).and (hh₀.and (htr.1 hDσ))).exists
      rw [hstage] at hDj
      have h1 := hTt j fun y => fr.fix j (a ib y)
      have h2 := cprob_add_le (st.nonneg j)
        (E := fun ω => χ.Realize (Sum.elim (st.Z j ω (false, false))
          (Sum.elim (fun y => fr.fix j (a ib y)) fun x => fr.fix j (d x))))
        (F := A j (max h₀ (ib + 1))) (G := A j h₀)
        (fun ω hω => ((hχA j ω).1 hω).2)
        (fun ω hω => by
          rw [hA] at hω ⊢
          exact fun i hi => hω i (lt_of_lt_of_le hi (le_max_left _ _)))
        (fun ω hω hω' => by
          rw [hA] at hω'
          exact hρ ((hω' ib (lt_of_lt_of_le (Nat.lt_succ_self ib) (le_max_right _ _))).1
            ((hχA j ω).1 hω).1))
      have h3 := (abs_le.1 h1).2
      linarith
  have hii : ∀ b : Fin k → 𝕄, D.Realize (Sum.elim b fun t => σ₀ t) →
      ∃ i : Fin n, ρ.Realize (Sum.elim (fun c => σ₀ (Tt i c)) b) := by
    intro b hb
    rw [hDfreq] at hb
    obtain ⟨i, hi⟩ := exists_of_freq_pos (lt_trans (by positivity) hb)
    rw [hψi] at hi
    exact ⟨i, ((hχ _ _ _).1 hi).1⟩
  -- parameters in the model
  obtain ⟨m', ψ, c, hc, hψ⟩ := Formula.exists_fin_parameters (C := Set.range σ₀)
    (D.relabel (Sum.map id fun t => (⟨σ₀ t, t, rfl⟩ : Set.range σ₀)))
  have hD' : ∀ x : Fin k → 𝕄, ψ.Realize (Sum.elim x c) ↔
      D.Realize (Sum.elim x fun t => σ₀ t) := by
    intro x
    rw [hψ, Formula.realize_relabel]
    congr! 1
    funext y
    rcases y with y | y <;> rfl
  refine ⟨m', ψ, c, n, fun i cc => σ₀ (Tt i cc), hc, fun i cc => ⟨_, rfl⟩,
    fun b hb => ?_, fun b hb => ?_⟩
  · rw [hD']
    exact hi b hb
  · rw [hD'] at hb
    exact hii b hb

end P0158
