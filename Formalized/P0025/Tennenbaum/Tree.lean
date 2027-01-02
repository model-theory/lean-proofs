module

public import Formalized.P0025.Tennenbaum.Code
public import Formalized.P0025.Decode
import Formalized.P0025.Tennenbaum.Unique
import Mathlib.Data.Set.Finite.List
import TauCeti.Computability.RecursiveIn

/-!
# P0025: infinite binary trees and models of arithmetic

Let `M` be a model of `PA⁻` with a nonstandard initial segment `J` that satisfies Peano arithmetic,
and let `D` be an infinite binary tree. Suppose that some bounded formula `ω` with a nonstandard
parameter defines `D` in `J`, in the following sense: for a sequence `s` of zeros and ones of length
`n`, let `r` be the number whose binary digits are the members of `s`; then `ω(n, r)` is true in `J`
if and only if `s` belongs to `D`. We show that `D` has an infinite path that is computable from the
addition of `M`, and also an infinite path that is computable from the multiplication of `M`
(`P0025.exists_path`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

universe u

namespace P0025

open Question

/-! ### Sequences of zeros and ones -/

/-- The sequence of the first `n` binary digits of `r`. -/
def digits (n r : ℕ) : List Bool := (List.range n).map r.testBit

theorem digits_congr {n r r' : ℕ} (h : ∀ i < n, r.testBit i = r'.testBit i) :
    digits n r = digits n r' := List.map_congr_left fun i hi => h i (List.mem_range.1 hi)

theorem digits_mod (n r : ℕ) : digits n (r % 2 ^ n) = digits n r :=
  digits_congr fun i hi => by simp [Nat.testBit_mod_two_pow, hi]

theorem digits_prefix {i n : ℕ} (h : i ≤ n) (r : ℕ) : digits i r <+: digits n r := by
  have h₁ : (digits n r).take i = digits i r := by
    rw [digits, digits, ← List.map_take, List.take_range, min_eq_left h]
  exact h₁ ▸ List.take_prefix i _

/-- Every sequence consists of the digits of some number. -/
theorem exists_digits_eq (s : List Bool) : ∃ r < 2 ^ s.length, digits s.length r = s := by
  refine ⟨Nat.ofBits fun i : Fin s.length => s[i], Nat.ofBits_lt_two_pow _, ?_⟩
  refine List.ext_getElem (by simp [digits]) fun i h₁ h₂ => ?_
  simp only [digits, List.getElem_map, List.getElem_range]
  exact Nat.testBit_ofBits_lt _ i h₂

/-- An infinite binary tree has members of every length. -/
theorem exists_forall_digits_mem {D : Set (List Bool)} (hD : IsBinaryTree D) (hinf : D.Infinite)
    (n : ℕ) : ∃ r < 2 ^ n, ∀ i ≤ n, digits i (r % 2 ^ i) ∈ D := by
  obtain ⟨s, hs, hsn⟩ : ∃ s ∈ D, n ≤ s.length := by
    by_contra! h
    exact hinf ((List.finite_length_lt Bool n).subset h)
  have hlen : (s.take n).length = n := by rw [List.length_take, min_eq_left hsn]
  obtain ⟨r, hr, hr'⟩ := exists_digits_eq (s.take n)
  rw [hlen] at hr hr'
  refine ⟨r, hr, fun i hi => ?_⟩
  rw [digits_mod]
  exact hD _ s ((digits_prefix hi r).trans (hr' ▸ List.take_prefix n s)) hs

/-! ### The path -/

section Path

variable {α : Type*} [Primcodable α] {O : Set (ℕ →. ℕ)}

/-- **The path is computable.** Suppose that `c = G p q r` for some `q` and exactly one number
`r = rₚ < 2 ^ p`, for every `p`, and that the first `p` digits of `rₚ` are a member of the tree `D`.
If `G` is computable, then the last digits of the numbers `rₚ` form an infinite path of `D` that is
computable. -/
theorem exists_path_of_search {D : Set (List Bool)} {c : α} {G : ℕ → α → ℕ → α}
    (hG : ∀ p q r, ∃ q', G (p + 1) q r = G p q' (r % 2 ^ p))
    (h : ∀ p : ℕ, ∃ r < 2 ^ p, digits p r ∈ D ∧ (∃ q, c = G p q r) ∧
      ∀ q, ∀ r' < 2 ^ p, c = G p q r' → r' = r)
    (hF : ComputableIn O fun a : ℕ × α × ℕ => G (a.1 + 1) a.2.1 a.2.2) :
    ∃ f : ℕ → Bool, IsPath D f ∧ ComputableIn O f := by
  choose R hR hD hc hu using h
  have hmod : ∀ p, R p = R (p + 1) % 2 ^ p := fun p => by
    obtain ⟨q, hq⟩ := hc (p + 1)
    obtain ⟨q', hq'⟩ := hG p q (R (p + 1))
    exact (hu p q' _ (Nat.mod_lt _ (Nat.two_pow_pos p)) (hq.trans hq')).symm
  have hbit : ∀ p, ∀ i < p, (R p).testBit i = (R (i + 1)).testBit i := fun p => by
    induction p with
    | zero => exact fun i hi => absurd hi (Nat.not_lt_zero i)
    | succ p ih =>
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [← ih i hi, hmod p, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]
      · rfl
  refine ⟨fun p => (R (p + 1)).testBit p, fun n => ?_, ?_⟩
  · have h₁ : (List.range n).map (fun p => (R (p + 1)).testBit p) = digits n (R n) :=
      List.map_congr_left fun i hi => (hbit n i (List.mem_range.1 hi)).symm
    rw [h₁]
    exact hD n
  · have h₁ := computableIn_indicator_of_search (A := {p | (R (p + 1)).testBit p = true}) hF
      (c := c) fun p => ⟨?_, fun q r hr hr' => ?_⟩
    · have h₂ : Primrec fun m : ℕ => (m == 1 : Bool) :=
        Primrec.beq.comp Primrec.id (Primrec.const 1)
      have h₃ : (fun p => (R (p + 1)).testBit p) = fun p =>
          (({p | (R (p + 1)).testBit p = true}.indicator 1 p : ℕ) == 1 : Bool) := funext fun p => by
        by_cases hp : (R (p + 1)).testBit p = true
        · rw [Set.indicator_of_mem (by exact hp), hp]
          rfl
        · rw [Set.indicator_of_notMem (by exact hp), Bool.eq_false_iff.2 hp]
          rfl
      rw [h₃]
      exact h₂.computableIn.comp h₁
    · obtain ⟨q, hq⟩ := hc (p + 1)
      exact ⟨q, _, hR _, hq⟩
    · rw [hu (p + 1) q r hr hr']
      rfl

end Path

/-! ### Codes in an initial segment -/

section Segment

variable {M : Type u} [PAMinus M]

/-- **Infinite binary trees and the arithmetic of a model.** Let `J` be a nonstandard initial
segment of `M` that satisfies Peano arithmetic, let `D` be an infinite binary tree, and let `ω` be a
bounded formula with a nonstandard parameter `K` that defines `D` in `J`. If the addition or the
multiplication of `M` is computable with the oracles `O`, then `D` has an infinite path that is
computable with these oracles. -/
theorem exists_path [Primcodable M] (J : Subsemiring M) (hJ : IsLowerSet (J : Set M))
    (hind : ∀ (n : ℕ) (φ : lang.BoundedFormula Empty (n + 1)),
      @SatisfiesInduction J (@lstr J (paMinusSubsemiring J hJ)) n φ)
    {D : Set (List Bool)} (hD : IsBinaryTree D) (hinf : D.Infinite) (ω : Fml (Fin 3)) {K : J}
    (hK : ∀ k : ℕ, (k : J) < K)
    (hω : let _ := paMinusSubsemiring J hJ
      ∀ n r : ℕ, r < 2 ^ n → (ω.Holds ![(n : J), (r : J), K] ↔ digits n r ∈ D))
    {O : Set (ℕ →. ℕ)} (h : ComputableIn₂ O (fun x y : M => x + y) ∨
      ComputableIn₂ O fun x y : M => x * y) :
    ∃ f : ℕ → Bool, IsPath D f ∧ ComputableIn O f := by
  let _ := paMinusSubsemiring J hJ
  obtain ⟨c, d, hd, hcd⟩ := exists_digits hind hK ω fun n => by
    obtain ⟨r, hr, hr'⟩ := exists_forall_digits_mem hD hinf n
    exact ⟨r, hr, fun i hi => (hω i _ (Nat.mod_lt _ (Nat.two_pow_pos i))).2 (hr' i hi)⟩
  rcases h with h | h
  · refine exists_path_of_search (c := (c : M)) (G := fun p q r => 2 ^ p * q + r)
      (fun p q r => ⟨2 * q + (r / 2 ^ p : ℕ), ?_⟩) (fun p => ?_) (computableIn_add_search h)
    · have h₁ : (r : M) = 2 ^ p * (r / 2 ^ p : ℕ) + (r % 2 ^ p : ℕ) := by
        exact_mod_cast (Nat.div_add_mod r (2 ^ p)).symm
      conv_lhs => rw [h₁]
      ring
    · obtain ⟨r, hr, hωr, ⟨q, hq⟩, -⟩ := hcd p
      have hq' : (c : M) = 2 ^ p * q + r := by
        rw [hq]
        push_cast
        rfl
      refine ⟨r, hr, (hω p r hr).1 hωr, ⟨q, hq'⟩, fun q' r' hr' h' => ?_⟩
      refine remainder_unique (M := M) hr' hr (q := q') (q' := q) ?_
      push_cast
      exact h'.symm.trans hq'
  · refine exists_path_of_search (c := (d : M)) (G := fun p q r => q ^ 2 ^ p * 2 ^ r)
      (fun p q r => ⟨q ^ 2 * 2 ^ (r / 2 ^ p), ?_⟩) (fun p => ?_) (computableIn_mul_search h)
    · have h₁ : (2 : M) ^ r = (2 ^ (r / 2 ^ p)) ^ 2 ^ p * 2 ^ (r % 2 ^ p) := by
        rw [← pow_mul, ← pow_add, mul_comm (r / 2 ^ p), Nat.div_add_mod]
      rw [h₁, mul_pow, pow_succ' 2 p, pow_mul, mul_assoc]
    · obtain ⟨r, hr, hωr, -, q, hq⟩ := hcd p
      have hq' : (d : M) = (q : M) ^ 2 ^ p * 2 ^ r := by
        rw [hq]
        push_cast
        rfl
      refine ⟨r, hr, (hω p r hr).1 hωr, ⟨q, hq'⟩, fun q' r' hr' h' => ?_⟩
      have hd0 : (d : M) ≠ 0 := fun h => hd.ne' (Subtype.ext h)
      have hq0 : q ≠ 0 := by
        rintro rfl
        rw [hq, zero_pow (Nat.two_pow_pos p).ne', zero_mul] at hd
        exact lt_irrefl _ hd
      have hq0' : q' ≠ 0 := by
        rintro rfl
        rw [zero_pow (Nat.two_pow_pos p).ne', zero_mul] at h'
        exact hd0 h'
      have hmem : q' ∈ J := by
        refine hJ (a := (d : M)) ?_ d.2
        have h₁ : (1 : M) ≤ q' := PAMinus.one_le_of_pos' q' (pos_iff_ne_zero.2 hq0')
        rw [h']
        calc q' ≤ q' ^ 2 ^ p := le_self_pow₀ h₁ (Nat.two_pow_pos p).ne'
          _ ≤ q' ^ 2 ^ p * 2 ^ r' := le_mul_of_one_le_right zero_le (one_le_pow₀ one_le_two)
      refine exponent_unique hind hr' hr (u := (⟨q', hmem⟩ : J)) (u' := q)
        (fun h => hq0' (congrArg Subtype.val h)) hq0 (Subtype.ext ?_)
      push_cast
      exact h'.symm.trans hq'

end Segment

end P0025
