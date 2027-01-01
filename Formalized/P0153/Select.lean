module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Sets of tuples of which exactly one lies in a box

Let `A` be a finite set. For every `b` in a finite set `B` let `S b` be a nonempty set of `d`-tuples
of elements of `A`. The result of this file, `P0153.exists_select`, says that there are subsets
`U 0, …, U (d - 1)` of `A` such that for many `b` exactly one tuple `z ∈ S b` lies in the box
`U 0 × ⋯ × U (d - 1)`. Here "many" means that the share of these `b` in `B` is at least
`(8 * (log₂ #A + 1)) ^ (-d)`.

For `d = 1` the proof is a random choice, written as a count (`P0153.exists_subset_existsUnique`).
By the pigeonhole principle many of the sets have about the same size, say between `2 ^ j` and
`2 ^ (j + 1)`. If the elements of `A` are coloured at random with `2 ^ (j + 2)` colours, and if a
colour is chosen at random, then with a probability of at least `1 / 8` such a set has exactly one
element of this colour. The general case follows by induction on `d`.

In the proof of P0153, `A` is a finite set of parameters, `B` is a set of elements of a structure,
and `S b` is a set of tuples of parameters that code the type of `b` over `A`. The sets `U j` are
used as colours. They select one code for each of many elements `b`.
-/

@[expose] public section

open Finset

namespace P0153

variable {α β : Type*}

/-! ### Random colourings -/

/-- Two different elements have the same colour for at most `1 / N` of all colourings with `N`
colours. -/
theorem mul_card_filter_apply_eq_le [Fintype α] [DecidableEq α] (N : ℕ) {x y : α} (hxy : x ≠ y) :
    N * #{g : α → Fin N | g x = g y} ≤ Fintype.card (α → Fin N) := by
  suffices h : #(({g : α → Fin N | g x = g y} : Finset (α → Fin N)) ×ˢ (univ : Finset (Fin N))) ≤
      #(univ : Finset (α → Fin N)) by
    rwa [card_product, card_fin, mul_comm] at h
  refine card_le_card_of_injOn (fun p => Function.update p.1 x p.2) (fun _ _ => mem_univ _) ?_
  rintro ⟨g, c⟩ hg ⟨g', c'⟩ hg' h
  simp only [coe_product, coe_filter, mem_univ, true_and, coe_univ, Set.mem_prod, Set.mem_ofPred_eq,
    Set.mem_univ, and_true] at hg hg'
  have key : ∀ z, Function.update g x c z = Function.update g' x c' z := fun z => congrFun h z
  have hc : c = c' := by simpa using key x
  have hz : ∀ z, z ≠ x → g z = g' z := fun z hzx => by simpa [hzx] using key z
  have hg'' : g = g' := by
    funext z
    by_cases hzx : z = x
    · rw [hzx, hg, hg', hz y hxy.symm]
    · exact hz z hzx
  rw [hc, hg'']

/-- For a colouring `g` of a set `T` with `N` colours, twice the number of elements of `T` is at
most the number of colours that occur exactly once, plus the number of pairs of the same colour. -/
theorem two_mul_card_le {N : ℕ} (T : Finset α) (g : α → Fin N) :
    2 * #T ≤ #{c | #{x ∈ T | g x = c} = 1} + #{p ∈ T ×ˢ T | g p.1 = g p.2} := by
  have h1 : #T = ∑ c, #{x ∈ T | g x = c} := card_eq_sum_card_fiberwise fun _ _ => mem_univ _
  have h2 : #{p ∈ T ×ˢ T | g p.1 = g p.2} = ∑ c, #{x ∈ T | g x = c} * #{x ∈ T | g x = c} := by
    rw [card_eq_sum_card_fiberwise (f := fun p => g p.1) (t := univ) fun _ _ => mem_univ _]
    refine sum_congr rfl fun c _ => ?_
    rw [← card_product]
    congr 1
    ext p
    simp only [mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨⟨h1, h4⟩, h2, h3 ▸ h4⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨⟨h1, h3⟩, h2.trans h4.symm⟩, h2⟩
  rw [h1, h2, card_filter, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun c _ => ?_
  generalize #{x ∈ T | g x = c} = k
  split_ifs with hk
  · subst hk; norm_num
  · rcases k with _ | _ | k
    · simp
    · exact absurd rfl hk
    · rw [zero_add]
      exact Nat.mul_le_mul_right _ (by omega)

/-- If the set `T` has between `2 ^ j` and `2 ^ (j + 1)` elements, and if we take a random colouring
with `2 ^ (j + 2)` colours and a random colour, then with a probability of at least `1 / 8` exactly
one element of `T` has this colour. -/
theorem card_mul_le_sum [Fintype α] [DecidableEq α] {j : ℕ} {T : Finset α} (h1 : 2 ^ j ≤ #T)
    (h2 : #T < 2 ^ (j + 1)) :
    2 ^ j * Fintype.card (α → Fin (2 ^ (j + 2))) ≤
      2 * ∑ g : α → Fin (2 ^ (j + 2)), #{c | #{x ∈ T | g x = c} = 1} := by
  set N := 2 ^ (j + 2) with hN
  set 𝒯 := Fintype.card (α → Fin N) with h𝒯
  set X := ∑ g : α → Fin N, #{c | #{x ∈ T | g x = c} = 1}
  have hN2 : 2 * #T ≤ N := by rw [hN, pow_succ]; omega
  have hN0 : 0 < N := by positivity
  -- the pairs of the same colour, summed over all colourings
  have h3 : N * ∑ g : α → Fin N, #{p ∈ T ×ˢ T | g p.1 = g p.2} ≤ #T * (N * 𝒯) + #T * #T * 𝒯 := by
    have h4 : ∑ g : α → Fin N, #{p ∈ T ×ˢ T | g p.1 = g p.2} =
        ∑ p ∈ T ×ˢ T, #{g : α → Fin N | g p.1 = g p.2} := by
      simp only [card_filter]
      exact sum_comm
    rw [h4, mul_sum, sum_product]
    have h5 : ∀ x ∈ T, ∑ y ∈ T, N * #{g : α → Fin N | g x = g y} ≤ N * 𝒯 + #T * 𝒯 := ?_
    · refine (sum_le_card_nsmul _ _ _ h5).trans_eq ?_
      rw [smul_eq_mul, mul_add, mul_assoc]
    intro x hx
    rw [← add_sum_erase _ _ hx]
    refine add_le_add ?_ ?_
    · gcongr
      exact card_filter_le _ _
    · refine (sum_le_card_nsmul _ _ 𝒯 fun y hy => ?_).trans ?_
      · exact mul_card_filter_apply_eq_le N (ne_of_mem_erase hy).symm
      · rw [smul_eq_mul]
        gcongr
        exact erase_subset _ _
  have h5 : 2 * #T * 𝒯 ≤ X + ∑ g : α → Fin N, #{p ∈ T ×ˢ T | g p.1 = g p.2} := by
    rw [← sum_add_distrib, h𝒯, ← card_univ, mul_comm, ← smul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun g _ => two_mul_card_le T g
  have h6 : N * (#T * 𝒯) ≤ N * (2 * X) := by
    have h7 : 2 * #T * (#T * 𝒯) ≤ N * (#T * 𝒯) := Nat.mul_le_mul_right _ hN2
    have h8 := Nat.mul_le_mul_left N h5
    nlinarith
  exact (Nat.mul_le_mul_right _ h1).trans (Nat.le_of_mul_le_mul_left h6 hN0)

/-! ### One coordinate -/

/-- If all sets `T b` have about the same size, then there are a colouring and a colour such that
exactly one element of `T b` has this colour, for at least `1 / 8` of the indices `b`. -/
theorem exists_colour [Fintype α] [DecidableEq α] (B : Finset β) (T : β → Finset α) (j : ℕ)
    (hT : ∀ b ∈ B, 2 ^ j ≤ #(T b) ∧ #(T b) < 2 ^ (j + 1)) :
    ∃ (g : α → Fin (2 ^ (j + 2))) (c : Fin (2 ^ (j + 2))),
      #B ≤ 8 * #{b ∈ B | #{x ∈ T b | g x = c} = 1} := by
  by_contra! hcon
  set N := 2 ^ (j + 2) with hN
  set 𝒯 := Fintype.card (α → Fin N) with h𝒯
  have : NeZero N := ⟨by positivity⟩
  have h1 : #B * (2 ^ j * 𝒯) ≤ 2 * ∑ g : α → Fin N, ∑ c, #{b ∈ B | #{x ∈ T b | g x = c} = 1} := by
    have h2 : ∑ g : α → Fin N, ∑ c, #{b ∈ B | #{x ∈ T b | g x = c} = 1} =
        ∑ b ∈ B, ∑ g : α → Fin N, #{c | #{x ∈ T b | g x = c} = 1} := by
      rw [sum_comm (s := B)]
      refine sum_congr rfl fun g _ => ?_
      simp only [card_filter]
      exact sum_comm
    rw [h2, mul_sum, ← smul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun b hb => card_mul_le_sum (hT b hb).1 (hT b hb).2
  have h3 : 8 * ∑ g : α → Fin N, ∑ c, #{b ∈ B | #{x ∈ T b | g x = c} = 1} < 𝒯 * (N * #B) := by
    calc 8 * ∑ g : α → Fin N, ∑ c, #{b ∈ B | #{x ∈ T b | g x = c} = 1}
        = ∑ g : α → Fin N, ∑ c, 8 * #{b ∈ B | #{x ∈ T b | g x = c} = 1} := by
          simp only [mul_sum]
      _ < ∑ g : α → Fin N, ∑ c : Fin N, #B :=
          sum_lt_sum_of_nonempty univ_nonempty fun g _ =>
            sum_lt_sum_of_nonempty univ_nonempty fun c _ => hcon g c
      _ = 𝒯 * (N * #B) := by simp [h𝒯]
  have h4 : 𝒯 * (N * #B) = 4 * (#B * (2 ^ j * 𝒯)) := by rw [hN]; ring
  omega

/-- **One coordinate.** For every `b ∈ B` let `T b` be a nonempty subset of `A`. Then there is a
subset `U` of `A` that contains exactly one element of `T b` for many `b`. -/
theorem exists_subset_existsUnique (A : Finset α) (B : Finset β) (T : β → Set α)
    (hT : ∀ b ∈ B, (T b).Nonempty) (hA : ∀ b ∈ B, ∀ a ∈ T b, a ∈ A) :
    ∃ (U : Set α) (B' : Finset β), U ⊆ A ∧ B' ⊆ B ∧ (∀ b ∈ B', ∃! a, a ∈ T b ∧ a ∈ U) ∧
      #B ≤ 8 * (Nat.log 2 #A + 1) * #B' := by
  classical
  let T' : β → Finset A := fun b => {a | (a : α) ∈ T b}
  -- the most frequent size
  obtain ⟨j, -, hj⟩ := exists_max_image (range (Nat.log 2 #A + 1))
    (fun j => #{b ∈ B | Nat.log 2 #(T' b) = j}) ⟨0, by simp⟩
  have h1 : #B ≤ (Nat.log 2 #A + 1) * #{b ∈ B | Nat.log 2 #(T' b) = j} := by
    rw [card_eq_sum_card_fiberwise (f := fun b => Nat.log 2 #(T' b))
      (t := range (Nat.log 2 #A + 1)) fun b _ => ?_]
    · refine (sum_le_card_nsmul _ _ _ hj).trans_eq ?_
      rw [card_range, smul_eq_mul]
    · rw [coe_range, Set.mem_Iio, Nat.lt_succ_iff]
      refine Nat.log_mono_right ((card_le_univ _).trans_eq ?_)
      simp
  obtain ⟨g, c, hgc⟩ := exists_colour {b ∈ B | Nat.log 2 #(T' b) = j} T' j fun b hb => by
    rw [mem_filter] at hb
    obtain ⟨a, ha⟩ := hT b hb.1
    have hne : #(T' b) ≠ 0 :=
      card_ne_zero_of_mem (a := ⟨a, hA b hb.1 a ha⟩) (by simpa [T'] using ha)
    rw [← hb.2]
    exact ⟨Nat.pow_log_le_self 2 hne, Nat.lt_pow_succ_log_self one_lt_two _⟩
  refine ⟨{a | ∃ h : a ∈ A, g ⟨a, h⟩ = c},
    {b ∈ {b ∈ B | Nat.log 2 #(T' b) = j} | #{x ∈ T' b | g x = c} = 1}, fun a ha => ha.1,
    (filter_subset _ _).trans (filter_subset _ _), fun b hb => ?_, h1.trans ?_⟩
  · obtain ⟨a, ha⟩ := card_eq_one.1 (mem_filter.1 hb).2
    have hbB : b ∈ B := (mem_filter.1 (mem_filter.1 hb).1).1
    have key : ∀ x : A, (x : α) ∈ T b ∧ g x = c ↔ x = a := fun x => by
      simpa [T'] using Finset.ext_iff.1 ha x
    refine ⟨a, ⟨((key a).2 rfl).1, a.2, ((key a).2 rfl).2⟩, ?_⟩
    rintro x ⟨hx, hxA, hxc⟩
    exact congrArg Subtype.val ((key ⟨x, hxA⟩).1 ⟨hx, hxc⟩)
  · rw [mul_comm 8, mul_assoc]
    exact Nat.mul_le_mul_left _ hgc

/-! ### Tuples -/

/-- **Choice of a box.** For every `b ∈ B` let `S b` be a nonempty set of `d`-tuples of elements of
the finite set `A`. Then there are subsets `U j` of `A` such that for many `b` exactly one element
of `S b` lies in the box `∏ j, U j`. The loss is only a power of the logarithm of the size of
`A`. -/
theorem exists_select {α β : Type*} (A : Finset α) (d : ℕ) (B : Finset β) (S : β → Set (Fin d → α))
    (hS : ∀ b ∈ B, (S b).Nonempty) (hA : ∀ b ∈ B, ∀ z ∈ S b, ∀ j, z j ∈ A) :
    ∃ (U : Fin d → Set α) (B' : Finset β), (∀ j, U j ⊆ A) ∧ B' ⊆ B ∧
      (∀ b ∈ B', ∃! z, z ∈ S b ∧ ∀ j, z j ∈ U j) ∧
      B.card ≤ (8 * (Nat.log 2 A.card + 1)) ^ d * B'.card := by
  induction d generalizing B with
  | zero =>
    refine ⟨fun _ => ∅, B, fun j => j.elim0, Subset.rfl, fun b hb => ?_, by simp⟩
    obtain ⟨z, hz⟩ := hS b hb
    exact ⟨z, ⟨hz, fun j => j.elim0⟩, fun _ _ => Subsingleton.elim _ _⟩
  | succ d ih =>
    obtain ⟨U₀, B₁, hU₀, hB₁, h₀, hcard⟩ := exists_subset_existsUnique A B
      (fun b => {a | ∃ z ∈ S b, z 0 = a}) (fun b hb => by
        obtain ⟨z, hz⟩ := hS b hb
        exact ⟨z 0, z, hz, rfl⟩) (by
        rintro b hb _ ⟨z, hz, rfl⟩
        exact hA b hb z hz 0)
    obtain ⟨U, B', hU, hB', h, hcard'⟩ := ih B₁ (fun b => {z | ∃ a ∈ U₀, Fin.cons a z ∈ S b}) (by
        intro b hb
        obtain ⟨a, ⟨⟨z, hz, rfl⟩, ha⟩, -⟩ := h₀ b hb
        exact ⟨Fin.tail z, z 0, ha, by rwa [Fin.cons_self_tail]⟩) (by
        rintro b hb z ⟨a, -, hz⟩ j
        simpa using hA b (hB₁ hb) _ hz j.succ)
    refine ⟨Fin.cons U₀ U, B', Fin.cases hU₀ hU, hB'.trans hB₁, fun b hb => ?_, ?_⟩
    · obtain ⟨z, ⟨⟨a, ha, haz⟩, hz⟩, huniq⟩ := h b hb
      refine ⟨Fin.cons a z, ⟨haz, Fin.cases ha hz⟩, ?_⟩
      rintro y ⟨hy, hyU⟩
      have hy0 : y 0 = a := (h₀ b (hB' hb)).unique ⟨⟨y, hy, rfl⟩, hyU 0⟩ ⟨⟨_, haz, rfl⟩, ha⟩
      have hyt : Fin.tail y = z := huniq _
        ⟨⟨y 0, hyU 0, by rwa [Fin.cons_self_tail]⟩, fun j => hyU j.succ⟩
      rw [← hy0, ← hyt, Fin.cons_self_tail]
    · calc #B ≤ 8 * (Nat.log 2 #A + 1) * #B₁ := hcard
        _ ≤ 8 * (Nat.log 2 #A + 1) * ((8 * (Nat.log 2 #A + 1)) ^ d * #B') :=
          Nat.mul_le_mul_left _ hcard'
        _ = (8 * (Nat.log 2 #A + 1)) ^ (d + 1) * #B' := by ring

end P0153
