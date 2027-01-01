module

public import Formalized.Common.Monster.Saturated
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Order.Filter.Finite
public import Mathlib.Tactic

/-!
# Sequences of finite probability spaces and their limits in a saturated structure

A `P0158.RandSys 𝕄 V` is a sequence of finite probability spaces `Ω j`, each with a family
`ev j ω : V → 𝕄` of elements of the structure `𝕄`, indexed by a type `V` of variables. So every
variable is a random element of `𝕄`, for every `j`.

`P0158.RandSys.exists_realize`: let `𝒰` be an ultrafilter on the set of all `j`, and let
`γ i h` be formulas in the variables `V` such that for every `i` and `H` the probability that one
of `γ i 0, …, γ i H` is false is at most `b i` for almost all `j`. If every finite sum of the
numbers `b i` is smaller than `1`, and `𝕄` is saturated, then some family `σ : V → 𝕄` satisfies
all formulas `γ i h`.

This replaces a limit probability measure on a space of types: only probabilities at the single
stages and the bound for the probability of a finite union are used.
-/

@[expose] public section

universe u v w w'

open Cardinal FirstOrder FirstOrder.Language

namespace P0158

/-- A sequence of finite probability spaces, each with a family of elements of `𝕄` that is indexed
by `V`. -/
structure RandSys (𝕄 : Type w) (V : Type w') where
  /-- The sample space with number `j`. -/
  Ω : ℕ → Type w
  /-- The sample spaces are finite. -/
  fin : ∀ j, Fintype (Ω j)
  /-- The probability of a point. -/
  P : ∀ j, Ω j → ℝ
  nonneg : ∀ j ω, 0 ≤ P j ω
  sum_one : ∀ j, ∑ ω, P j ω = 1
  /-- The value of the variables at a point. -/
  ev : ∀ j, Ω j → V → 𝕄

attribute [instance] RandSys.fin

namespace RandSys

variable {𝕄 : Type w} {V : Type w'} (S : RandSys 𝕄 V)

open Classical in
/-- The probability of an event in the space with number `j`. -/
noncomputable def prob (j : ℕ) (E : S.Ω j → Prop) : ℝ := ∑ ω, if E ω then S.P j ω else 0

theorem prob_nonneg (j : ℕ) (E : S.Ω j → Prop) : 0 ≤ S.prob j E := by
  classical
  exact Finset.sum_nonneg fun ω _ => by split_ifs <;> simp [S.nonneg]

theorem prob_mono (j : ℕ) {E E' : S.Ω j → Prop} (h : ∀ ω, E ω → E' ω) :
    S.prob j E ≤ S.prob j E' := by
  classical
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hE : E ω
  · simp [hE, h ω hE]
  · simp only [hE, ite_false]
    split_ifs <;> simp [S.nonneg]

theorem prob_true (j : ℕ) : S.prob j (fun _ => True) = 1 := by
  simp [prob, S.sum_one]

theorem prob_le_one (j : ℕ) (E : S.Ω j → Prop) : S.prob j E ≤ 1 :=
  (S.prob_mono j fun _ _ => trivial).trans_eq (S.prob_true j)

/-- The probability of a finite union is at most the sum of the probabilities. -/
theorem prob_exists_le (j : ℕ) {ι : Type*} (I : Finset ι) (A : ι → S.Ω j → Prop) :
    S.prob j (fun ω => ∃ i ∈ I, A i ω) ≤ ∑ i ∈ I, S.prob j (A i) := by
  classical
  simp only [prob]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases h : ∃ i ∈ I, A i ω
  · obtain ⟨i, hi, hA⟩ := h
    rw [ite_eq_left ⟨i, hi, hA⟩]
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => if A i ω then S.P j ω else 0)
      (fun i _ => by split_ifs <;> simp [S.nonneg]) hi)
    simp [hA]
  · rw [ite_eq_right h]
    exact Finset.sum_nonneg fun i _ => by split_ifs <;> simp [S.nonneg]

/-- An event of probability smaller than `1` does not contain all points. -/
theorem exists_not_of_prob_lt_one (j : ℕ) {E : S.Ω j → Prop} (h : S.prob j E < 1) :
    ∃ ω, ¬ E ω := by
  by_contra hcon
  push Not at hcon
  have : S.prob j E = 1 := by
    rw [← S.prob_true j]
    exact le_antisymm (S.prob_mono j fun _ _ => trivial) (S.prob_mono j fun ω _ => hcon ω)
  linarith

variable {L : Language.{u, v}} [L.Structure 𝕄]

/-- **A realization in the limit.** -/
theorem exists_realize [Countable V] {κ : Cardinal.{w}} (h𝕄 : L.IsSaturated κ 𝕄) (hκ : ℵ₀ < κ)
    (𝒰 : Ultrafilter ℕ) {ι : Type*} (γ : ι → ℕ → L.Formula V) (b : ι → ℝ)
    (hb : ∀ i H, ∀ᶠ j in (𝒰 : Filter ℕ),
      S.prob j (fun ω => ∃ h ≤ H, ¬ (γ i h).Realize (S.ev j ω)) ≤ b i)
    (hsum : ∀ I : Finset ι, ∑ i ∈ I, b i < 1) :
    ∃ σ : V → 𝕄, ∀ i h, (γ i h).Realize σ := by
  classical
  obtain ⟨σ, hσ⟩ := h𝕄.exists_realize_of_small hκ.le (ι := Empty) (J := V)
    (lift_mk_lt_of_finite hκ.le) (lift_mk_lt_of_countable hκ) Empty.elim
    (Set.range fun x : ι × ℕ => (γ x.1 x.2).relabel Sum.inr) (by
      intro s hs
      have hs' : ∀ ψ ∈ s, ∃ x : ι × ℕ, (γ x.1 x.2).relabel Sum.inr = ψ := fun ψ hψ => hs hψ
      rcases isEmpty_or_nonempty ι with hι | hι
      · have hse : s = ∅ := Finset.eq_empty_of_forall_notMem fun ψ hψ => by
          obtain ⟨x, -⟩ := hs' ψ hψ
          exact hι.elim x.1
        obtain ⟨ω, -⟩ := S.exists_not_of_prob_lt_one 0 (E := fun _ => False) (by
          have : S.prob 0 (fun _ => False) = 0 := by simp [prob]
          rw [this]
          exact one_pos)
        exact ⟨S.ev 0 ω, fun ψ hψ => by simp [hse] at hψ⟩
      choose! x hx using hs'
      -- the families and the levels that occur
      let I : Finset ι := s.image fun ψ => (x ψ).1
      let H : ℕ := s.sup fun ψ => (x ψ).2
      have hev : ∀ᶠ j in (𝒰 : Filter ℕ), ∀ i ∈ I,
          S.prob j (fun ω => ∃ h ≤ H, ¬ (γ i h).Realize (S.ev j ω)) ≤ b i :=
        (Filter.eventually_all_finset I).2 fun i _ => hb i H
      obtain ⟨j, hj⟩ := hev.exists
      have hlt : S.prob j (fun ω => ∃ i ∈ I, ∃ h ≤ H, ¬ (γ i h).Realize (S.ev j ω)) < 1 :=
        ((S.prob_exists_le j I _).trans (Finset.sum_le_sum hj)).trans_lt (hsum I)
      obtain ⟨ω, hω⟩ := S.exists_not_of_prob_lt_one j hlt
      refine ⟨S.ev j ω, fun ψ hψ => ?_⟩
      rw [← hx ψ hψ, Formula.realize_relabel]
      by_contra hne
      exact hω ⟨(x ψ).1, Finset.mem_image_of_mem _ hψ, (x ψ).2,
        Finset.le_sup (f := fun ψ => (x ψ).2) hψ, hne⟩)
  refine ⟨σ, fun i h => ?_⟩
  have := hσ _ ⟨(i, h), rfl⟩
  rwa [Formula.realize_relabel] at this

/-- The sum of different terms of a geometric series. -/
theorem sum_div_two_pow_le_of_injective {ι : Type*} {enc : ι → ℕ} (henc : Function.Injective enc)
    {δ : ℝ} (hδ : 0 ≤ δ) (I : Finset ι) : ∑ i ∈ I, δ / 2 ^ (enc i + 1) ≤ δ := by
  classical
  have key : ∀ N : ℕ, ∑ k ∈ Finset.range N, δ / 2 ^ (k + 1) = δ - δ / 2 ^ N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      field_simp
      ring
  calc ∑ i ∈ I, δ / 2 ^ (enc i + 1) = ∑ k ∈ I.image enc, δ / 2 ^ (k + 1) :=
        (Finset.sum_image (f := fun k => δ / 2 ^ (k + 1)) (g := enc) fun _ _ _ _ h => henc h).symm
    _ ≤ ∑ k ∈ Finset.range (I.sup enc + 1), δ / 2 ^ (k + 1) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun _ _ _ => by positivity
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hk
        exact Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup hi))
    _ ≤ δ := by
        rw [key]
        have : 0 ≤ δ / 2 ^ (I.sup enc + 1) := by positivity
        linarith

/-- The formula `ψ` is **likely**: for every `ε > 0`, for almost all `j` it is false with
probability at most `ε`. -/
def Likely (𝒰 : Ultrafilter ℕ) (ψ : L.Formula V) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j in (𝒰 : Filter ℕ), S.prob j (fun ω => ¬ ψ.Realize (S.ev j ω)) ≤ ε

variable {S}

theorem likely_of_eventually {𝒰 : Ultrafilter ℕ} {ψ : L.Formula V}
    (h : ∀ᶠ j in (𝒰 : Filter ℕ), ∀ ω, ψ.Realize (S.ev j ω)) : S.Likely 𝒰 ψ := fun ε hε =>
  h.mono fun j hj => by
    have h0 : S.prob j (fun ω => ¬ ψ.Realize (S.ev j ω)) ≤ S.prob j (fun _ => False) :=
      S.prob_mono j fun ω hω => hω (hj ω)
    have : S.prob j (fun _ => False) = 0 := by simp [prob]
    linarith

variable (S)

/-- **A realization in the limit that satisfies all likely formulas**, and in addition families
of formulas with budgets whose sums are bounded by a number smaller than `1`. -/
theorem exists_realize_likely [Countable V] [Countable (L.Formula V)] {κ : Cardinal.{w}}
    (h𝕄 : L.IsSaturated κ 𝕄) (hκ : ℵ₀ < κ) (𝒰 : Ultrafilter ℕ) {ι : Type*}
    (γ : ι → ℕ → L.Formula V) (b : ι → ℝ)
    (hb : ∀ i H, ∀ᶠ j in (𝒰 : Filter ℕ),
      S.prob j (fun ω => ∃ h ≤ H, ¬ (γ i h).Realize (S.ev j ω)) ≤ b i)
    {c : ℝ} (hsum : ∀ I : Finset ι, ∑ i ∈ I, b i ≤ c) (hc : c < 1) :
    ∃ σ : V → 𝕄, (∀ i h, (γ i h).Realize σ) ∧ ∀ ψ : L.Formula V, S.Likely 𝒰 ψ → ψ.Realize σ := by
  classical
  obtain ⟨enc, henc⟩ := exists_injective_nat (L.Formula V)
  have hδ : 0 < (1 - c) / 2 := by linarith
  obtain ⟨σ, hσ⟩ := S.exists_realize h𝕄 hκ 𝒰
    (ι := ι ⊕ {ψ : L.Formula V // S.Likely 𝒰 ψ})
    (Sum.elim γ fun ψ _ => ψ.1) (Sum.elim b fun ψ => (1 - c) / 2 / 2 ^ (enc ψ.1 + 1))
    (by
      rintro (i | ψ) H
      · exact hb i H
      · exact (ψ.2 _ (div_pos hδ (by positivity))).mono fun j hj =>
          (S.prob_mono j fun ω ⟨_, _, hh⟩ => hh).trans hj)
    (by
      intro I
      rw [← Finset.toLeft_disjSum_toRight (u := I), Finset.sum_disjSum]
      have h1 := hsum I.toLeft
      have h2 := sum_div_two_pow_le_of_injective
        (enc := fun ψ : {ψ : L.Formula V // S.Likely 𝒰 ψ} => enc ψ.1)
        (fun a b h => Subtype.ext (henc h)) hδ.le I.toRight
      simp only [Sum.elim_inl, Sum.elim_inr]
      linarith)
  exact ⟨σ, fun i h => hσ (.inl i) h, fun ψ hψ => hσ (.inr ⟨ψ, hψ⟩) 0⟩

variable {S}

/-- A formula whose truth at a stage does not depend on the point is true for the realization if
and only if it is true at almost all stages. -/
theorem realize_iff_eventually {𝒰 : Ultrafilter ℕ} {σ : V → 𝕄}
    (hσ : ∀ ψ : L.Formula V, S.Likely 𝒰 ψ → ψ.Realize σ) {ψ : L.Formula V} {E : ℕ → Prop}
    (hdet : ∀ j ω, ψ.Realize (S.ev j ω) ↔ E j) :
    ψ.Realize σ ↔ ∀ᶠ j in (𝒰 : Filter ℕ), E j := by
  constructor
  · intro h
    by_contra hcon
    have := hσ ψ.not (likely_of_eventually ((Ultrafilter.eventually_not.2 hcon).mono
      fun j hj ω => by rw [Formula.realize_not, hdet]; exact hj))
    exact this h
  · intro h
    exact hσ ψ (likely_of_eventually (h.mono fun j hj ω => (hdet j ω).2 hj))

end RandSys

end P0158
