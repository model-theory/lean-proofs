module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Function
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Tuples that protect many elements

This file contains the combinatorial part of the proof that resilient theories have strong ULCFS. It
does not mention formulas. Let `A` be a finite set, and let `P b D` be a relation between elements
`b` and subsets `D` of `A`. We say that `D` *protects* `b`. We assume that supersets of protecting
sets protect, that a set protects its elements, and that among any `r` different elements at least
one is protected by the set of the others. In the application `P b D` means that a formula `φ(x; b)`
does not divide over `D`.

* `P0103.exists_tuple_protects`: for every finite family of elements of `A` there is a tuple of
  length `N`, where `N` depends only on `r`, that protects at least three quarters of the family.
* `P0103.exists_tuples_protect_half`: there is a finite sequence of tuples of length `N` such that
  every element of `A` is protected by at least half of these tuples. This would also follow from
  the minimax theorem of von Neumann. Here the tuples are chosen one after the other, and the
  elements that were not protected so far get more weight.
* `P0103.exists_shattered`: a form of the lemma of Sauer and Shelah.
* `P0103.exists_forall_pattern`: suppose that to every small subset `C` of `A` an element `bad C` is
  assigned. For every `d` there are tuples `c₀, …, c_{d-1}` and, for every set `S` of indices, a
  small set `C S` that contains the entries of `cᵢ` for `i ∈ S`, such that `bad (C S)` is protected
  by all `cᵢ` with `i ∉ S`.
-/

@[expose] public section

universe u

open Finset Set

namespace P0103

variable {A : Type u} {P : A → Set A → Prop} {r N : ℕ}

/-- **One tuple protects many elements.** Let `4 r ≤ N + 1`. For every finite family `g` of elements
of `A` there is a tuple `t` of length `N` that protects at least three quarters of the members of
the family. We consider all sequences of `N + 1` members of the family. In every sequence fewer than
`r` members are not protected by the others. So there is a place `i` such that in at most a quarter
of the sequences the member at the place `i` is not protected by the others. -/
theorem exists_tuple_protects (hN : 4 * r ≤ N + 1)
    (hP : ∀ b ⦃D D'⦄, D ⊆ D' → P b D → P b D') (hself : ∀ b D, b ∈ D → P b D)
    (hfree : ∀ e : Fin r → A, Function.Injective e → ∃ i, P (e i) (e '' {i}ᶜ))
    {X : Type*} [Fintype X] [Nonempty X] (g : X → A) [∀ b D, Decidable (P b D)] :
    ∃ t : Fin N → A, 4 * #{x | ¬ P (g x) (range t)} ≤ Fintype.card X := by
  classical
  let I (t : Fin (N + 1) → X) : Finset (Fin (N + 1)) := {i | ¬ P (g (t i)) ((g ∘ t) '' {i}ᶜ)}
  have hI (t : Fin (N + 1) → X) : #(I t) ≤ r := by
    by_contra! h
    let e := (I t).orderEmbOfCardLe h.le
    have he (i : Fin r) : ¬ P (g (t (e i))) ((g ∘ t) '' {e i}ᶜ) :=
      (Finset.mem_filter.1 ((I t).orderEmbOfCardLe_mem h.le i)).2
    obtain ⟨i, hi⟩ := hfree (fun i => g (t (e i))) fun i j hij => by
      by_contra hne
      exact he i (hself _ _ ⟨e j, fun h => hne (e.injective h).symm, hij.symm⟩)
    refine he i (hP _ ?_ hi)
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨e j, fun h => hj (e.injective h), rfl⟩
  -- a place that is seldom not protected
  obtain ⟨i, hi⟩ : ∃ i, 4 * #{t | i ∈ I t} ≤ Fintype.card (Fin (N + 1) → X) := by
    by_contra! h
    have h₁ : ∑ i : Fin (N + 1), #{t | i ∈ I t} = ∑ t, #(I t) := by
      have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := (Finset.univ : Finset (Fin (N + 1)))) (t := (Finset.univ : Finset (Fin (N + 1) → X)))
        fun i t => i ∈ I t
      simpa [bipartiteAbove, bipartiteBelow] using this
    have h₂ : ∑ t, #(I t) ≤ Fintype.card (Fin (N + 1) → X) * r := by
      simpa using Finset.sum_le_card_nsmul Finset.univ (fun t => #(I t)) r fun t _ => hI t
    have h₃ := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin (N + 1))))
      ⟨0, Finset.mem_univ _⟩ fun i _ => h i
    rw [← Finset.mul_sum, h₁] at h₃
    simp only [sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h₃
    have h₄ := Nat.mul_le_mul_right (Fintype.card (Fin (N + 1) → X)) hN
    nlinarith
  -- the other places
  by_contra! h
  have h₁ : #{t | i ∈ I t} = ∑ s : Fin N → X, #{x | ¬ P (g x) (range (g ∘ s))} := by
    have hmem (x : X) (s : Fin N → X) : i ∈ I (i.insertNth x s) ↔ ¬ P (g x) (range (g ∘ s)) := by
      have : (g ∘ i.insertNth x s) '' {i}ᶜ = range (g ∘ s) := by
        rw [← Fin.range_succAbove, ← range_comp]
        congr 1
        funext j
        simp
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, this, Fin.insertNth_apply_same]
    rw [Finset.card_filter, ← (Fin.insertNthEquiv (fun _ => X) i).sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun x _ => by simp only [Fin.insertNthEquiv_apply, hmem]
  have h₂ := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin N → X)))
    Finset.univ_nonempty fun s _ => h (g ∘ s)
  rw [← Finset.mul_sum, ← h₁] at h₂
  simp only [sum_const, Finset.card_univ, smul_eq_mul] at h₂
  have h₃ : Fintype.card (Fin (N + 1) → X) = Fintype.card (Fin N → X) * Fintype.card X := by
    simp [pow_succ]
  omega

/-- **Weights.** In every step we choose a tuple that protects at least three quarters of all
elements, where an element that was not protected by `j` of the earlier tuples has the weight
`2 ^ j`. So the total weight grows in every step at most by the factor `5 / 4`. -/
theorem exists_tuples_weight (hN : 4 * r ≤ N + 1)
    (hP : ∀ b ⦃D D'⦄, D ⊆ D' → P b D → P b D') (hself : ∀ b D, b ∈ D → P b D)
    (hfree : ∀ e : Fin r → A, Function.Injective e → ∃ i, P (e i) (e '' {i}ᶜ))
    [Fintype A] [Nonempty A] [∀ b D, Decidable (P b D)] (l : ℕ) :
    ∃ z : Fin l → Fin N → A,
      4 ^ l * ∑ b, 2 ^ #{i | ¬ P b (range (z i))} ≤ 5 ^ l * Fintype.card A := by
  classical
  induction l with
  | zero => exact ⟨Fin.elim0, by simp⟩
  | succ l ih =>
    obtain ⟨z, hz⟩ := ih
    let w (b : A) : ℕ := 2 ^ #{i | ¬ P b (range (z i))}
    have : Nonempty (Σ b, Fin (w b)) := ⟨⟨Classical.arbitrary A, 0, by positivity⟩⟩
    obtain ⟨t, ht⟩ := exists_tuple_protects hN hP hself hfree
      (Sigma.fst : (Σ b, Fin (w b)) → A)
    have h₁ : #{x : Σ b, Fin (w b) | ¬ P x.1 (range t)} =
        ∑ b, if ¬ P b (range t) then w b else 0 := by
      rw [Finset.card_filter, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> simp
    rw [h₁, Fintype.card_sigma] at ht
    simp only [Fintype.card_fin] at ht
    refine ⟨Fin.cons t z, ?_⟩
    have h₂ (b : A) : 2 ^ #{i | ¬ P b (range ((Fin.cons t z : Fin (l + 1) → Fin N → A) i))} =
        w b + if ¬ P b (range t) then w b else 0 := by
      rw [Fin.card_filter_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      split_ifs
      · rfl
      · rw [pow_succ, mul_two]
    simp only [h₂, Finset.sum_add_distrib]
    calc 4 ^ (l + 1) * (∑ b, w b + ∑ b, if ¬ P b (range t) then w b else 0)
        = 4 ^ l * (4 * ∑ b, w b + 4 * ∑ b, if ¬ P b (range t) then w b else 0) := by ring
      _ ≤ 4 ^ l * (4 * ∑ b, w b + ∑ b, w b) := by gcongr
      _ = 5 * (4 ^ l * ∑ b, w b) := by ring
      _ ≤ 5 * (5 ^ l * Fintype.card A) := Nat.mul_le_mul_left 5 hz
      _ = 5 ^ (l + 1) * Fintype.card A := by ring

/-- **A sequence of tuples such that every element is protected by at least half of them.** -/
theorem exists_tuples_protect_half (hN : 4 * r ≤ N + 1)
    (hP : ∀ b ⦃D D'⦄, D ⊆ D' → P b D → P b D') (hself : ∀ b D, b ∈ D → P b D)
    (hfree : ∀ e : Fin r → A, Function.Injective e → ∃ i, P (e i) (e '' {i}ᶜ))
    [Finite A] [Nonempty A] [∀ b D, Decidable (P b D)] :
    ∃ (l : ℕ) (z : Fin l → Fin N → A), 0 < l ∧ ∀ b, l ≤ 2 * #{i | P b (range (z i))} := by
  classical
  have := Fintype.ofFinite A
  -- a number `s` such that `(32 / 25) ^ s` is larger than the size of `A`
  obtain ⟨s, hs⟩ : ∃ s : ℕ, 25 ^ s * Fintype.card A < 32 ^ s := by
    obtain ⟨s, hs⟩ := pow_unbounded_of_one_lt (Fintype.card A : ℚ)
      (show (1 : ℚ) < 32 / 25 by norm_num)
    refine ⟨s, ?_⟩
    rw [div_pow, lt_div_iff₀ (by positivity)] at hs
    exact_mod_cast (mul_comm _ _).trans_lt hs
  have hs₀ : s ≠ 0 := by
    rintro rfl
    simp at hs
  obtain ⟨z, hz⟩ := exists_tuples_weight hN hP hself hfree (2 * s)
  refine ⟨2 * s, z, by omega, fun b => ?_⟩
  have h₁ : #{i | P b (range (z i))} + #{i | ¬ P b (range (z i))} = 2 * s := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have h₂ : #{i | ¬ P b (range (z i))} < s := by
    by_contra! h
    have h₃ : 2 ^ s ≤ ∑ b, 2 ^ #{i | ¬ P b (range (z i))} :=
      (Nat.pow_le_pow_right two_pos h).trans
        (Finset.single_le_sum (f := fun b => 2 ^ #{i | ¬ P b (range (z i))})
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ b))
    have h₄ := (Nat.mul_le_mul_left (4 ^ (2 * s)) h₃).trans hz
    rw [pow_mul, pow_mul, ← mul_pow] at h₄
    norm_num at h₄
    omega
  omega

/-- **Many good sets.** Let `Ω` be a finite set, and let `G I ω` be sets that contain at least half
of the elements of `Ω`, for subsets `I` of `{0, …, q - 1}` and sequences `ω` of length `q` in `Ω`.
Suppose that `G I ω` depends only on the terms `ω i` with `i ∈ I`. We call `I` good for `ω` if
`G I ω` contains `ω j` for all `j ∉ I`. Then for some `ω` there are at least `(3 / 2) ^ q` good
sets. For the proof we count: `I` is good for at least the part `2 ^ (|I| - q)` of all sequences. -/
theorem exists_many_good {Ω : Type*} [Fintype Ω] [Nonempty Ω] (q : ℕ)
    (G : Finset (Fin q) → (Fin q → Ω) → Ω → Prop) [∀ I ω, DecidablePred (G I ω)]
    (hG : ∀ I ω ω', (∀ i ∈ I, ω i = ω' i) → ∀ x, G I ω x → G I ω' x)
    (hhalf : ∀ I ω, Fintype.card Ω ≤ 2 * #{x | G I ω x}) :
    ∃ ω : Fin q → Ω, 3 ^ q ≤ 2 ^ q * #{I : Finset (Fin q) | ∀ j ∉ I, G I ω (ω j)} := by
  classical
  -- the number of the sequences for which a given set is good
  have h₁ (I : Finset (Fin q)) : 2 ^ #I * Fintype.card Ω ^ q ≤
      2 ^ q * #{ω : Fin q → Ω | ∀ j ∉ I, G I ω (ω j)} := by
    have hI : #I + (q - #I) = q := Nat.add_sub_cancel' (by simpa using I.card_le_univ)
    -- we divide the sequences according to their terms with indices in `I`
    let ext (σ : I → Ω) (i : Fin q) : Ω :=
      if h : i ∈ I then σ ⟨i, h⟩ else Classical.arbitrary Ω
    have h₂ (σ : I → Ω) : Fintype.card Ω ^ (q - #I) ≤ 2 ^ (q - #I) *
        #{ω ∈ ({ω : Fin q → Ω | ∀ j ∉ I, G I ω (ω j)} : Finset _) | (fun i : I => ω i) = σ} := by
      have h₃ : ({ω ∈ ({ω : Fin q → Ω | ∀ j ∉ I, G I ω (ω j)} : Finset _) |
          (fun i : I => ω i) = σ} : Finset (Fin q → Ω)) =
          Fintype.piFinset fun i =>
            if h : i ∈ I then {σ ⟨i, h⟩} else ({x | G I (ext σ) x} : Finset Ω) := by
        ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
        have hext (h : (fun i : I => ω i) = σ) (i) (hi : i ∈ I) : ω i = ext σ i := by
          simp [ext, hi, ← h]
        constructor
        · rintro ⟨h, h'⟩ i
          split_ifs with hi
          · simp [← h']
          · simpa using hG I ω _ (hext h') _ (h i hi)
        · intro h
          have h' : (fun i : I => ω i) = σ := funext fun i => by simpa using h i
          refine ⟨fun j hj => hG I _ ω (fun i hi => (hext h' i hi).symm) _ ?_, h'⟩
          simpa [hj] using h j
      rw [h₃, Fintype.card_piFinset]
      have h₄ : ∏ i, #(if h : i ∈ I then {σ ⟨i, h⟩} else ({x | G I (ext σ) x} : Finset Ω)) =
          #{x | G I (ext σ) x} ^ (q - #I) := by
        rw [← Finset.prod_mul_prod_compl I,
          Finset.prod_congr rfl (g := fun _ => 1) (by simp +contextual),
          Finset.prod_congr rfl (s₁ := Iᶜ) (g := fun _ => #{x | G I (ext σ) x})
            (fun i hi => by simp [Finset.mem_compl.1 hi])]
        simp [Finset.card_compl]
      rw [h₄, ← mul_pow]
      exact Nat.pow_le_pow_left (hhalf I _) _
    have h₅ := Finset.card_eq_sum_card_fiberwise (f := fun (ω : Fin q → Ω) (i : I) => ω i)
      (s := ({ω : Fin q → Ω | ∀ j ∉ I, G I ω (ω j)} : Finset _)) (t := Finset.univ)
      fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)
    have h₆ : Fintype.card Ω ^ #I * Fintype.card Ω ^ (q - #I) ≤
        2 ^ (q - #I) * #{ω : Fin q → Ω | ∀ j ∉ I, G I ω (ω j)} := by
      rw [h₅, Finset.mul_sum]
      calc _ = ∑ _σ : I → Ω, Fintype.card Ω ^ (q - #I) := by simp
        _ ≤ _ := Finset.sum_le_sum fun σ _ => h₂ σ
    calc 2 ^ #I * Fintype.card Ω ^ q
        = 2 ^ #I * (Fintype.card Ω ^ #I * Fintype.card Ω ^ (q - #I)) := by rw [← pow_add, hI]
      _ ≤ 2 ^ #I * (2 ^ (q - #I) * #{ω : Fin q → Ω | ∀ j ∉ I, G I ω (ω j)}) := by gcongr
      _ = 2 ^ q * #{ω : Fin q → Ω | ∀ j ∉ I, G I ω (ω j)} := by rw [← mul_assoc, ← pow_add, hI]
  -- the sum over all sets
  by_contra! h
  have h₂ : 3 ^ q * Fintype.card Ω ^ q ≤
      2 ^ q * ∑ ω : Fin q → Ω, #{I : Finset (Fin q) | ∀ j ∉ I, G I ω (ω j)} := by
    have h₃ : ∑ ω : Fin q → Ω, #{I : Finset (Fin q) | ∀ j ∉ I, G I ω (ω j)} =
        ∑ I : Finset (Fin q), #{ω : Fin q → Ω | ∀ j ∉ I, G I ω (ω j)} := by
      simpa [bipartiteAbove, bipartiteBelow] using
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
          (s := (Finset.univ : Finset (Fin q → Ω))) (t := (Finset.univ : Finset (Finset (Fin q))))
          fun ω I => ∀ j ∉ I, G I ω (ω j)
    have h₄ : ∑ I : Finset (Fin q), 2 ^ #I = 3 ^ q := by
      simpa using Fintype.sum_pow_mul_eq_add_pow (Fin q) (2 : ℕ) 1
    rw [h₃, Finset.mul_sum, ← h₄, Finset.sum_mul]
    exact Finset.sum_le_sum fun I _ => h₁ I
  have h₃ := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin q → Ω)))
    Finset.univ_nonempty fun ω _ => h ω
  rw [← Finset.mul_sum] at h₃
  simp only [sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fun, Fintype.card_fin] at h₃
  rw [mul_comm] at h₂
  omega

/-- For every `d` there is a number `q` such that a set with `q` elements has fewer than
`(3 / 2) ^ q` subsets with fewer than `d` elements. -/
theorem exists_sum_choose_lt (d : ℕ) :
    ∃ q : ℕ, 2 ^ q * ∑ i ∈ Finset.range d, q.choose i < 3 ^ q := by
  have h := tendsto_pow_const_mul_const_pow_of_abs_lt_one d (r := 2 / 3) (by norm_num [abs_lt])
  obtain ⟨q, hq, hq₀⟩ := ((h.eventually_lt_const
    (show (0 : ℝ) < 2 / (3 * (d + 1)) by positivity)).and (Filter.eventually_gt_atTop 0)).exists
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_one.2 hq₀
  refine ⟨q, ?_⟩
  have h₁ : ∑ i ∈ Finset.range d, q.choose i ≤ d * (q + 1) ^ d := by
    refine (Finset.sum_le_card_nsmul _ _ ((q + 1) ^ d) fun i hi => ?_).trans (by simp)
    exact (Nat.choose_le_pow q i).trans ((Nat.pow_le_pow_left (Nat.le_succ q) i).trans
      (Nat.pow_le_pow_right (Nat.succ_pos q) (Finset.mem_range.1 hi).le))
  refine (Nat.mul_le_mul_left _ h₁).trans_lt ?_
  have h₂ : (2 : ℝ) ^ q * (d * (q + 1) ^ d) < 3 ^ q := by
    rw [lt_div_iff₀ (by positivity), div_pow] at hq
    push_cast at hq
    have h₃ : (0 : ℝ) < 3 ^ q := by positivity
    have h₄ : ((q : ℝ) + 1) ^ d * (2 ^ (q + 1) / 3 ^ (q + 1)) * (3 * (d + 1)) * 3 ^ q =
        2 * (2 ^ q * ((d + 1) * (q + 1) ^ d)) := by
      rw [pow_succ, pow_succ]
      field_simp
    have h₅ := mul_lt_mul_of_pos_right hq h₃
    rw [h₄] at h₅
    have h₆ : (0 : ℝ) < 2 ^ q * (q + 1) ^ d := by positivity
    nlinarith
  exact_mod_cast h₂

/-- **The lemma of Sauer and Shelah**, in the form that we need: a large family of subsets of
`{0, …, q - 1}` induces all subsets on some set with `d` elements. -/
theorem exists_shattered {d q : ℕ} (hq : 2 ^ q * ∑ i ∈ Finset.range d, q.choose i < 3 ^ q)
    (𝒜 : Finset (Finset (Fin q))) (h : 3 ^ q ≤ 2 ^ q * #𝒜) :
    ∃ e : Fin d ↪ Fin q, ∀ S : Set (Fin d), ∃ I ∈ 𝒜, ∀ i, e i ∈ I ↔ i ∈ S := by
  classical
  obtain ⟨J, hJ, hJd⟩ : ∃ J, 𝒜.Shatters J ∧ d ≤ #J := by
    by_contra! H
    have h₁ : 𝒜.shatterer ⊆ (Finset.range d).biUnion fun i => powersetCard i Finset.univ :=
      fun J hJ => Finset.mem_biUnion.2 ⟨#J, Finset.mem_range.2 (H J (mem_shatterer.1 hJ)), by simp⟩
    have h₂ : #𝒜 ≤ ∑ i ∈ Finset.range d, q.choose i := by
      refine (card_le_card_shatterer 𝒜).trans ((Finset.card_le_card h₁).trans
        (Finset.card_biUnion_le.trans ?_))
      simp
    exact (h.trans (Nat.mul_le_mul_left _ h₂)).not_gt hq
  let e := J.orderEmbOfCardLe hJd
  refine ⟨e.toEmbedding, fun S => ?_⟩
  obtain ⟨I, hI, hIJ⟩ := hJ (t := {i ∈ J | ∃ j ∈ S, e j = i}) (Finset.filter_subset _ _)
  refine ⟨I, hI, fun i => ?_⟩
  have hi : e i ∈ J := J.orderEmbOfCardLe_mem hJd i
  have := congrArg (e i ∈ ·) hIJ
  simp only [Finset.mem_inter, hi, true_and, Finset.mem_filter, e.injective.eq_iff,
    eq_iff_iff] at this
  exact this.trans ⟨fun ⟨j, hj, hji⟩ => hji ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩

/-- **The pattern.** For every `r` there is a number `N`, and for every `d` there is a number `q`
with the following property. Let `P` be a relation as above on a finite set `A`, and let `bad C` be
an element of `A` for every subset `C` of `A`. Then there are tuples `c₀, …, c_{d-1}` of length `N`
and, for every set `S` of indices, a subset `C S` of `A` with at most `q` elements that contains the
entries of `cᵢ` for all `i ∈ S`, such that `cᵢ` protects `bad (C S)` for all `i ∉ S`. -/
theorem exists_forall_pattern (r : ℕ) : ∃ N : ℕ, ∀ d : ℕ, ∃ q : ℕ,
    ∀ {A : Type u} [Finite A] [Nonempty A] {P : A → Set A → Prop},
      (∀ b ⦃D D'⦄, D ⊆ D' → P b D → P b D') → (∀ b D, b ∈ D → P b D) →
      (∀ e : Fin r → A, Function.Injective e → ∃ i, P (e i) (e '' {i}ᶜ)) →
      ∀ bad : Finset A → A, ∃ (c : Fin d → Fin N → A) (C : Set (Fin d) → Finset A),
        ∀ S, #(C S) ≤ q ∧ (∀ i ∈ S, range (c i) ⊆ C S) ∧
          ∀ i ∉ S, P (bad (C S)) (range (c i)) := by
  classical
  refine ⟨4 * r, fun d => ?_⟩
  obtain ⟨q, hq⟩ := exists_sum_choose_lt d
  refine ⟨q * (4 * r), fun {A} _ _ {P} hP hself hfree bad => ?_⟩
  obtain ⟨l, z, hl, hz⟩ := exists_tuples_protect_half (N := 4 * r) (by omega) hP hself hfree
  have : NeZero l := ⟨hl.ne'⟩
  -- the entries of the tuples with indices in `I`
  let C (I : Finset (Fin q)) (ω : Fin q → Fin l) : Finset A :=
    I.biUnion fun i => Finset.univ.image (z (ω i))
  obtain ⟨ω, hω⟩ := exists_many_good (Ω := Fin l) q
    (fun I ω x => P (bad (C I ω)) (range (z x)))
    (fun I ω ω' h x hx => by
      rwa [show C I ω' = C I ω from Finset.biUnion_congr rfl fun i hi => by rw [h i hi]])
    fun I ω => by simpa using hz (bad (C I ω))
  obtain ⟨e, he⟩ := exists_shattered hq _ hω
  choose I hI heI using he
  refine ⟨fun i => z (ω (e i)), fun S => C (I S) ω, fun S => ⟨?_, fun i hi => ?_, fun i hi => ?_⟩⟩
  · refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ (4 * r) fun i _ =>
      Finset.card_image_le.trans (by simp)).trans ?_)
    exact Nat.mul_le_mul_right _ (by simpa using (I S).card_le_univ)
  · rintro _ ⟨j, rfl⟩
    exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨e i, (heI S i).2 hi,
      Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
  · exact (Finset.mem_filter.1 (hI S)).2 (e i) (mt (heI S i).1 hi)

end P0103
