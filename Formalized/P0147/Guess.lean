module

public import Formalized.P0147.Stage
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# The target is hard to guess

This file proves Lemma 5 of S. Hanneke and A. Shaeiri, *Proper sample compression requires
exponential size*, arXiv:2612.44200. If the words have `q` possible letters, then a rule that sees
only the tests in fewer than `j` slots, which are chosen in advance, guesses the target after `j`
rounds with probability at most `2 ^ j / q`.

All probabilities are numbers of outcomes, divided by the number of all outcomes. We write the
inequalities for natural numbers: `q` times the number of the outcomes for which the rule is right
is at most `C` times the number of all outcomes (`P0147.Stage.Guess`).

Consider one round (`P0147.Stage.Guess.next`), and a rule that sees the tests in at most `j` slots.

* If all these slots are old slots `(t, 0)`, let `R` be the set of the slots `t`. Every test that
  the rule sees hides the letter of the last word `a` whose index is given by the old outcome, the
  seeds and the set `R`. So the rule is right for at most one of the `q` possible values of this
  letter (`P0147.Stage.Guess.next_old`).
* Otherwise, let `t₀'` be one of the slots that are not old. The other tests that the rule sees
  depend only on the tests in fewer than `j` old slots, on the seeds and on `a`. If `t₀'` is the
  slot of the default test, or if it belongs to one of the same old slots, then the same is true for
  the test in `t₀'`. So for every choice of the seeds and of `a`, we have a rule for the old target.
  If `t₀'` belongs to another old slot `t₀`, then the test in `t₀'` shows one display of the path of
  `t₀`. We replace it by the same display of a random path. By Lemma 3 (`P0147.card_disp_le`), the
  rule was right at most twice as often as it is after this change, and then it is again a rule for
  the old target (`P0147.Stage.Guess.next_display`, `P0147.Stage.Guess.next_new`).
-/

@[expose] public section

open Finset

namespace P0147

/-! ### Counting in products -/

section Products

variable {α β : Type*} [Finite α] [Finite β] {q C : ℕ}

omit [Finite α] in
open Classical in
/-- The number of elements of a set as a sum. -/
theorem ncard_eq_sum_ite [Fintype α] (S : Set α) : S.ncard = ∑ c, if c ∈ S then 1 else 0 := by
  rw [← card_filter, ← Set.ncard_coe_finset]
  congr 1
  ext; simp

omit [Finite α] in
/-- A set of pairs is counted by its rows. -/
theorem ncard_prod_eq_sum [Fintype α] (P : Set (α × β)) :
    P.ncard = ∑ a, {b | (a, b) ∈ P}.ncard := by
  classical
  have := Fintype.ofFinite β
  rw [ncard_eq_sum_ite, Fintype.sum_prod_type]
  exact sum_congr rfl fun a _ => by rw [ncard_eq_sum_ite]; rfl

omit [Finite β] in
/-- A set of pairs is counted by its columns. -/
theorem ncard_prod_eq_sum' [Fintype β] (P : Set (α × β)) :
    P.ncard = ∑ b, {a | (a, b) ∈ P}.ncard := by
  rw [← Set.ncard_image_of_injective P Prod.swap_injective, ncard_prod_eq_sum]
  refine sum_congr rfl fun b _ => ?_
  congr 1
  ext a
  simp [Prod.exists]

/-- If a set of pairs has probability at most `C / q` for every fixed first component, then it has
probability at most `C / q`. -/
theorem mul_ncard_le_of_left {P : Set (α × β)}
    (h : ∀ a, q * {b | (a, b) ∈ P}.ncard ≤ C * Nat.card β) :
    q * P.ncard ≤ C * Nat.card (α × β) := by
  have := Fintype.ofFinite α
  rw [ncard_prod_eq_sum, mul_sum]
  refine (sum_le_sum fun a _ => h a).trans ?_
  rw [sum_const_nat fun _ _ => rfl, card_univ, Nat.card_prod, Nat.card_eq_fintype_card (α := α)]
  exact le_of_eq (by ring)

/-- The same for the second component. -/
theorem mul_ncard_le_of_right {P : Set (α × β)}
    (h : ∀ b, q * {a | (a, b) ∈ P}.ncard ≤ C * Nat.card α) :
    q * P.ncard ≤ C * Nat.card (α × β) := by
  have := Fintype.ofFinite β
  rw [ncard_prod_eq_sum', mul_sum]
  refine (sum_le_sum fun a _ => h a).trans ?_
  rw [sum_const_nat fun _ _ => rfl, card_univ, Nat.card_prod, Nat.card_eq_fintype_card (α := β)]
  exact le_of_eq (by ring)

end Products

/-- Let `Y` be a relation between outcomes and data such that, for every fixed datum, `Y` is true
for at most the fraction `C / q` of all outcomes. If the datum is not fixed, but is the display
`κ ≠ 0` of a path that comes from a random seed and from a colour that depends on the outcome, then
`Y` is true with probability at most `2 C / q`. -/
theorem mul_ncard_disp_le {Ω X : Type} [Finite Ω] [Finite X] [AddCommGroup X] [LinearOrder X]
    {q C : ℕ} {κ : Fin 4} (hκ : κ ≠ 0) (x : Ω → X) (Y : Ω → Datum X → Prop)
    (hY : ∀ y, q * {ω | Y ω y}.ncard ≤ C * Nat.card Ω) :
    q * {p : Ω × Seed X | Y p.1 (disp κ (shift (x p.1) p.2))}.ncard ≤
      2 * C * Nat.card (Ω × Seed X) := by
  have := Fintype.ofFinite Ω
  have h1 : Nat.card (Path X) * {p : Ω × Seed X | Y p.1 (disp κ (shift (x p.1) p.2))}.ncard ≤
      2 * Nat.card (Seed X) * {p : Ω × Path X | Y p.1 (disp κ p.2)}.ncard := by
    rw [ncard_prod_eq_sum, ncard_prod_eq_sum, mul_sum, mul_sum]
    exact sum_le_sum fun ω _ => card_disp_le hκ (x ω) (Y ω)
  have h2 : q * {p : Ω × Path X | Y p.1 (disp κ p.2)}.ncard ≤ C * Nat.card (Ω × Path X) :=
    mul_ncard_le_of_right fun p => hY (disp κ p)
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.card_pos (α := Path X))
  calc _ = q * (Nat.card (Path X) *
        {p : Ω × Seed X | Y p.1 (disp κ (shift (x p.1) p.2))}.ncard) := by ring
    _ ≤ q * (2 * Nat.card (Seed X) * {p : Ω × Path X | Y p.1 (disp κ p.2)}.ncard) := by gcongr
    _ = 2 * Nat.card (Seed X) * (q * {p : Ω × Path X | Y p.1 (disp κ p.2)}.ncard) := by ring
    _ ≤ 2 * Nat.card (Seed X) * (C * Nat.card (Ω × Path X)) := by gcongr
    _ = _ := by rw [Nat.card_prod, Nat.card_prod Ω (Seed X)]; ring

/-! ### Guessing the target -/

namespace Stage

/-- Every rule that sees only the tests in a fixed set of fewer than `j` slots guesses the target
correctly for at most the fraction `C / q` of all outcomes. -/
def Guess (s : Stage) (j C q : ℕ) : Prop :=
  ∀ R : Finset s.T, #R < j → ∀ g : s.Ω → s.H,
    (∀ ω ω', (∀ t ∈ R, s.test ω t = s.test ω' t) → g ω = g ω') →
      q * {ω | g ω = s.target ω}.ncard ≤ C * Nat.card s.Ω

variable {s : Stage} {j C q k : ℕ}

open Classical in
/-- What the new test in the slot `(t, κ)` shows. -/
theorem nextTest_some {ω : s.Ω} {θ : s.T → Seed s.X} {a : s.Word k q} {t : s.T} {κ : Fin 4} :
    s.nextTest k q (ω, θ, a) (some (t, κ)) = (some (t, κ, disp κ (s.path ω θ t)),
      fun i => if κ = 0 ∧ s.name ω θ t ∈ s.nset k i then none else some (a i)) := rfl

/-- The new test in the slot `(t, κ)` depends only on the old test and on the seed in the slot `t`,
and on the word. -/
theorem nextTest_congr {ω ω' : s.Ω} {θ θ' : s.T → Seed s.X} {a : s.Word k q} {t : s.T}
    {κ : Fin 4} (h : s.test ω t = s.test ω' t) (h' : θ t = θ' t) :
    s.nextTest k q (ω, θ, a) (some (t, κ)) = s.nextTest k q (ω', θ', a) (some (t, κ)) := by
  have h1 : s.path ω θ t = s.path ω' θ' t := by simp only [path, h, h']
  have h2 : s.name ω θ t = s.name ω' θ' t := by simp only [name, h1]
  rw [nextTest_some, nextTest_some, h1, h2]

/-- The first case: all visible tests are in old slots. Then one letter of the last word of the
target is not visible. -/
theorem Guess.next_old (hj : j ≤ k) (R' : Finset (Option (s.T × Fin 4))) (hR' : #R' < j + 1)
    (g : s.NextΩ k q → s.H × s.Word k q)
    (hg : ∀ ω ω', (∀ t ∈ R', s.nextTest k q ω t = s.nextTest k q ω' t) → g ω = g ω')
    (hold : ∀ t' ∈ R', ∃ t, t' = some (t, 0)) :
    q * {ω | g ω = (s.target ω.1, ω.2.2)}.ncard ≤ 1 * Nat.card (s.NextΩ k q) := by
  classical
  let R : Finset s.T := {t | some (t, 0) ∈ R'}
  have hR : #R ≤ k := by
    have : #R ≤ #R' := card_le_card_of_injOn (fun t => some (t, 0))
      (fun t ht => (mem_filter.1 ht).2) fun t _ t' _ h =>
        (Prod.mk.inj (Option.some.inj h)).1
    omega
  refine mul_ncard_le_of_left (α := s.Ω) (β := (s.T → Seed s.X) × s.Word k q) fun ω =>
    mul_ncard_le_of_left fun θ => ?_
  let i₀ : s.Idx k := (ω, θ, ⟨R, hR⟩)
  -- the letter with the index `i₀` is not visible
  have key : ∀ a a' : s.Word k q, (∀ i, i ≠ i₀ → a i = a' i) → g (ω, θ, a) = g (ω, θ, a') := by
    refine fun a a' h => hg _ _ fun t' ht' => ?_
    obtain ⟨t, rfl⟩ := hold t' ht'
    refine Prod.ext rfl (funext fun i => ?_)
    change (if (0 : Fin 4) = 0 ∧ s.name ω θ t ∈ s.nset k i then none else some (a i)) =
      if (0 : Fin 4) = 0 ∧ s.name ω θ t ∈ s.nset k i then none else some (a' i)
    by_cases hi : i = i₀
    · have : s.name ω θ t ∈ s.nset k i := by
        rw [hi]; exact mem_nset.2 ⟨t, mem_filter.2 ⟨mem_univ _, ht'⟩, rfl⟩
      simp [this]
    · rw [h i hi]
  let S : Set (s.Word k q) := {a | g (ω, θ, a) = (s.target ω, a)}
  suffices H : ((Set.univ : Set (Fin q)) ×ˢ S).ncard ≤ (Set.univ : Set (s.Word k q)).ncard by
    rwa [Set.ncard_prod, Set.ncard_univ, Set.ncard_univ, Nat.card_fin, ← one_mul (Nat.card _)] at H
  refine Set.ncard_le_ncard_of_injOn (fun p => Function.update p.2 i₀ p.1)
    (fun _ _ => Set.mem_univ _) ?_ Set.finite_univ
  rintro ⟨x, a⟩ ⟨-, ha⟩ ⟨x', a'⟩ ⟨-, ha'⟩ h
  dsimp only at h ha ha'
  have hx : x = x' := by simpa using congrFun h i₀
  have h1 := key a a' fun i hi => by simpa [hi] using congrFun h i
  have h2 : ((s.target ω, a) : s.H × s.Word k q) = (s.target ω, a') := by
    exact ha.symm.trans (h1.trans ha')
  rw [hx, (Prod.mk.inj h2).2]

/-- A rule that sees the tests in the slots in `R` and, in addition, the display of kind `κ ≠ 0` for
another slot `t₀`, is right at most twice as often as rules that see only the tests in `R`. Here the
seeds for the slots different from `t₀` and the last word are fixed. -/
theorem Guess.next_display (hG : s.Guess j C q) {R : Finset s.T} (hR : #R < j)
    (R' : Finset (Option (s.T × Fin 4))) (g : s.NextΩ k q → s.H × s.Word k q)
    (hg : ∀ ω ω', (∀ t ∈ R', s.nextTest k q ω t = s.nextTest k q ω' t) → g ω = g ω')
    {t₀ : s.T} {κ : Fin 4} (hκ : κ ≠ 0) (ht₀ : t₀ ∉ R)
    (hR' : ∀ t κ', some (t, κ') ∈ R' → (t, κ') ≠ (t₀, κ) → t ∈ R) (θ : s.T → Seed s.X)
    (a : s.Word k q) [DecidableEq s.T] :
    q * {p : s.Ω × Seed s.X | g (p.1, Function.update θ t₀ p.2, a) = (s.target p.1, a)}.ncard ≤
      2 * C * Nat.card (s.Ω × Seed s.X) := by
  classical
  rcases isEmpty_or_nonempty s.Ω with hΩ | ⟨⟨ω₀⟩⟩
  · rw [Set.eq_empty_of_isEmpty {p : s.Ω × Seed s.X | _}, Set.ncard_empty]; simp
  -- the rule is a function of the visible tests
  let O := (t' : ↥R') → s.NextX k q
  let obs : s.NextΩ k q → O := fun ω' t' => s.nextTest k q ω' t'.1
  have hfac : Function.FactorsThrough g obs := fun ω ω' h =>
    hg _ _ fun t' ht' => congrFun h ⟨t', ht'⟩
  let G : O → s.H × s.Word k q := Function.extend obs g fun _ => (s.target ω₀, a)
  have hGg : ∀ ω', G (obs ω') = g ω' := hfac.extend_apply _
  -- the visible tests are a function of the display and of the old tests in `R`
  let sim (y : Datum s.X) (ω : s.Ω) : O := fun t' =>
    if t'.1 = some (t₀, κ) then (some (t₀, κ, y), fun i => some (a i))
    else s.nextTest k q (ω, θ, a) t'.1
  have hmem : ∀ {t : s.T} {κ' : Fin 4}, some (t, κ') ∈ R' → some (t, κ') ≠ some (t₀, κ) → t ∈ R :=
    fun h h' => hR' _ _ h fun h'' => h' (congrArg some h'')
  have hsim : ∀ ω θ₀, obs (ω, Function.update θ t₀ θ₀, a) =
      sim (disp κ (shift (s.test ω t₀) θ₀)) ω := by
    refine fun ω θ₀ => funext fun ⟨t', ht'⟩ => ?_
    by_cases h : t' = some (t₀, κ)
    · subst h
      simp only [obs, sim, nextTest_some, hκ, false_and, ↓reduceIte, path, Function.update_self]
    · simp only [obs, sim, h, ↓reduceIte]
      rcases t' with _ | ⟨t, κ'⟩
      · rfl
      · refine nextTest_congr rfl (Function.update_of_ne (fun h' => ht₀ ?_) _ _)
        exact h' ▸ hmem ht' h
  have hIH : ∀ y, q * {ω | G (sim y ω) = (s.target ω, a)}.ncard ≤ C * Nat.card s.Ω := by
    refine fun y => le_trans (Nat.mul_le_mul_left _ (Set.ncard_le_ncard ?_ (Set.toFinite _)))
      (hG R hR (fun ω => (G (sim y ω)).1) fun ω ω' h => ?_)
    · exact fun ω hω => congrArg Prod.fst hω
    · suffices H : sim y ω = sim y ω' by rw [H]
      refine funext fun ⟨t', ht'⟩ => ?_
      by_cases h' : t' = some (t₀, κ)
      · simp only [sim, h', ↓reduceIte]
      · simp only [sim, h', ↓reduceIte]
        rcases t' with _ | ⟨t, κ'⟩
        · rfl
        · exact nextTest_congr (h t (hmem ht' h')) rfl
  have h := mul_ncard_disp_le hκ (fun ω => s.test ω t₀)
    (fun ω y => G (sim y ω) = (s.target ω, a)) hIH
  refine le_trans (le_of_eq ?_) h
  congr 2
  ext p
  simp only [Set.mem_ofPred_eq, ← hsim, hGg]

/-- The second case: one of the visible tests is in a new slot `t₀'`. -/
theorem Guess.next_new (hG : s.Guess j C q) (R' : Finset (Option (s.T × Fin 4))) (hR' : #R' < j + 1)
    (g : s.NextΩ k q → s.H × s.Word k q)
    (hg : ∀ ω ω', (∀ t ∈ R', s.nextTest k q ω t = s.nextTest k q ω' t) → g ω = g ω')
    {t₀' : Option (s.T × Fin 4)} (h₀ : t₀' ∈ R') (hne : ∀ t, t₀' ≠ some (t, 0)) :
    q * {ω | g ω = (s.target ω.1, ω.2.2)}.ncard ≤ 2 * C * Nat.card (s.NextΩ k q) := by
  classical
  -- the old slots to which the other visible tests belong
  let R : Finset s.T := (Finset.erase R' t₀').biUnion fun t' => t'.elim ∅ fun p => {p.1}
  have hmem : ∀ {t : s.T} {κ : Fin 4}, some (t, κ) ∈ R' → some (t, κ) ≠ t₀' → t ∈ R :=
    fun h h' => mem_biUnion.2 ⟨_, mem_erase.2 ⟨h', h⟩, by simp⟩
  have hR : #R < j := by
    have h1 : #R ≤ #(Finset.erase R' t₀') * 1 := card_biUnion_le_card_mul _ _ _ fun t' _ => by
      rcases t' with _ | ⟨t, κ⟩ <;> simp
    have h2 := card_erase_of_mem h₀
    have h3 := card_pos.2 ⟨_, h₀⟩
    omega
  by_cases hvis : ∀ t κ, t₀' = some (t, κ) → t ∈ R
  · -- all visible tests depend only on the old tests in `R`, on the seeds, and on the last word
    refine le_trans ?_ (Nat.mul_le_mul_right _ (show C ≤ 2 * C by omega))
    refine mul_ncard_le_of_right (α := s.Ω) (β := (s.T → Seed s.X) × s.Word k q) fun ⟨θ, a⟩ => ?_
    refine le_trans (Nat.mul_le_mul_left _ (Set.ncard_le_ncard ?_ (Set.toFinite _)))
      (hG R hR (fun ω => (g (ω, θ, a)).1) fun ω ω' h => ?_)
    · exact fun ω hω => congrArg Prod.fst hω
    · refine congrArg Prod.fst (hg _ _ fun t' ht' => ?_)
      rcases t' with _ | ⟨t, κ⟩
      · rfl
      · refine nextTest_congr (h t ?_) rfl
        by_cases h' : some (t, κ) = t₀'
        · exact hvis t κ h'.symm
        · exact hmem ht' h'
  · push Not at hvis
    obtain ⟨t₀, κ, rfl, ht₀⟩ := hvis
    have hκ : κ ≠ 0 := fun h => hne t₀ (by rw [h])
    have h1 := mul_ncard_le_of_right (P := {p : (s.Ω × Seed s.X) × ((s.T → Seed s.X) × s.Word k q) |
        g (p.1.1, Function.update p.2.1 t₀ p.1.2, p.2.2) = (s.target p.1.1, p.2.2)}) fun x =>
      hG.next_display hR R' g hg hκ ht₀
        (fun t κ' h h' => hmem h fun h'' => h' (Option.some.inj h'')) x.1 x.2
    -- the seed for the slot `t₀` is replaced by another seed
    have h2 : ({ω | g ω = (s.target ω.1, ω.2.2)} ×ˢ (Set.univ : Set (Seed s.X))).ncard ≤
        {p : (s.Ω × Seed s.X) × ((s.T → Seed s.X) × s.Word k q) |
          g (p.1.1, Function.update p.2.1 t₀ p.1.2, p.2.2) = (s.target p.1.1, p.2.2)}.ncard := by
      refine Set.ncard_le_ncard_of_injOn
        (fun p => ((p.1.1, p.1.2.1 t₀), (Function.update p.1.2.1 t₀ p.2, p.1.2.2))) ?_ ?_
        (Set.toFinite _)
      · rintro ⟨⟨ω, θ, a⟩, θ₁⟩ ⟨h, -⟩
        simpa using h
      · rintro ⟨⟨ω, θ, a⟩, θ₁⟩ - ⟨⟨ω', θ', a'⟩, θ₁'⟩ - h
        simp only [Prod.mk.injEq] at h
        obtain ⟨⟨rfl, h3⟩, h4, rfl⟩ := h
        have h5 : θ₁ = θ₁' := by simpa using congrFun h4 t₀
        have h6 : θ = θ' := funext fun t => by
          by_cases ht : t = t₀
          · rw [ht, h3]
          · simpa [ht] using congrFun h4 t
        rw [h5, h6]
    have := nonempty_seed (X := s.X)
    rw [Set.ncard_prod, Set.ncard_univ] at h2
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.card_pos (α := Seed s.X))
    calc _ = q * ({ω | g ω = (s.target ω.1, ω.2.2)}.ncard * Nat.card (Seed s.X)) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left q h2).trans h1
      _ = _ := by simp only [Nat.card_prod]; ring

/-- **The target is hard to guess**, one round. -/
theorem Guess.next (hG : s.Guess j C q) (hj : j ≤ k) :
    (s.next k q).Guess (j + 1) (max 1 (2 * C)) q := by
  intro R' hR' g hg
  by_cases hold : ∀ t' ∈ R', ∃ t, t' = some (t, 0)
  · exact (Guess.next_old hj R' hR' g hg hold).trans (Nat.mul_le_mul_right _ (le_max_left _ _))
  · push Not at hold
    obtain ⟨t₀', h₀, hne⟩ := hold
    exact (hG.next_new R' hR' g hg h₀ hne).trans (Nat.mul_le_mul_right _ (le_max_right _ _))

end Stage

end P0147
