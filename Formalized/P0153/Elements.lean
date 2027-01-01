module

public import Formalized.P0153.Codes
public import Formalized.P0153.Select
public import Formalized.P0153.Sparse
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# P0153: types of single elements

Let `C` be a monadically dependent class of structures in a finite relational language, and let
`ε > 0`. This file shows that over `n` parameters the elements of a structure `M ∈ C` have at most
`c * n ^ (1 + ε)` types of quantifier rank `q`, where `c` does not depend on `M` and on the
parameters (`P0153.exists_card_le` and `P0153.exists_representatives_one`).

Let `B` be a finite set of elements of `M` with different types. By `P0153.exists_codes`, every
element of `B` has a code, which is an index `i` and a `d`-tuple of parameters, and two elements of
`B` never have a code in common. We count the elements that have a code with a fixed index `i`. By
`P0153.exists_select`, there are sets `U 0, …, U (d - 1)` such that a large part `B'` of these
elements have exactly one code with the index `i` and with entries in the sets `U t`. We lose only a
factor that is a power of the logarithm of `n`. By `P0153.exists_sparse`, the parameters rarely
occur together in the codes of the elements of `B'`, and so `B'` is small by
`P0153.card_le_of_sparse`.
-/

@[expose] public section

universe u v w

open FirstOrder FirstOrder.Language

namespace P0153

/-- For every `δ > 0`, the number `(8 * (log n + 1)) ^ d` is at most a constant multiple of
`n ^ δ`. -/
theorem exists_log_pow_le (d : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ n : ℕ, 0 < n →
    (((8 * (Nat.log 2 n + 1)) ^ d : ℕ) : ℝ) ≤ c * (n : ℝ) ^ δ := by
  have hd : (0 : ℝ) < d + 1 := by positivity
  set δ' : ℝ := δ / (d + 1) with hδ'
  have hδ0 : 0 < δ' := by positivity
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨(8 * (1 / (δ' * Real.log 2) + 1)) ^ d, by positivity, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow : (1 : ℝ) ≤ (n : ℝ) ^ δ' := Real.one_le_rpow hn1 hδ0.le
  have h1 : (Nat.log 2 n : ℝ) ≤ 1 / (δ' * Real.log 2) * (n : ℝ) ^ δ' := by
    have h2 : (Nat.log 2 n : ℝ) ≤ Real.logb 2 n := by exact_mod_cast Real.natLog_le_logb n 2
    have h3 : Real.log n ≤ (n : ℝ) ^ δ' / δ' := Real.log_le_rpow_div (Nat.cast_nonneg n) hδ0
    calc (Nat.log 2 n : ℝ) ≤ Real.log n / Real.log 2 := h2
      _ ≤ (n : ℝ) ^ δ' / δ' / Real.log 2 := by gcongr
      _ = 1 / (δ' * Real.log 2) * (n : ℝ) ^ δ' := by field_simp
  calc (((8 * (Nat.log 2 n + 1)) ^ d : ℕ) : ℝ)
      = (8 * ((Nat.log 2 n : ℝ) + 1)) ^ d := by push_cast; ring
    _ ≤ (8 * (1 / (δ' * Real.log 2) + 1) * (n : ℝ) ^ δ') ^ d := by
        refine pow_le_pow_left₀ (by positivity) ?_ d
        nlinarith
    _ = (8 * (1 / (δ' * Real.log 2) + 1)) ^ d * ((n : ℝ) ^ δ') ^ d := mul_pow _ _ _
    _ ≤ (8 * (1 / (δ' * Real.log 2) + 1)) ^ d * (n : ℝ) ^ δ := by
        gcongr
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
        refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
        rw [hδ', div_mul_eq_mul_div, div_le_iff₀ hd]
        nlinarith

variable {L : Language.{u, v}} [L.IsRelational] {C : Set (CategoryTheory.Bundled.{w} L.Structure)}

section SameType

variable {M : Type w} [L.Structure M] {n k r : ℕ} {a : Fin n → M} {v₁ v₂ v₃ : Fin k → M}

/-- Every tuple has the same type as itself. -/
theorem SameType.refl (r : ℕ) (a : Fin n → M) (v₁ : Fin k → M) :
    SameType (L := L) r a v₁ v₁ :=
  TauCeti.BFEquiv.refl _ _

/-- To have the same type is a symmetric relation. -/
theorem SameType.symm (h : SameType (L := L) r a v₁ v₂) : SameType (L := L) r a v₂ v₁ :=
  TauCeti.BFEquiv.symm h

/-- To have the same type is a transitive relation. -/
theorem SameType.trans (h : SameType (L := L) r a v₁ v₂) (h' : SameType (L := L) r a v₂ v₃) :
    SameType (L := L) r a v₁ v₃ :=
  TauCeti.BFEquiv.trans h h'

end SameType

variable [Finite (Σ n, L.Relations n)]

open Classical in
/-- Let `C` be a monadically dependent class of structures in a finite relational language. For
every `q` and every `ε > 0` there is a constant `c` such that over `n` parameters in a structure of
`C` there are at most `c * n ^ (1 + ε)` elements with pairwise different types of quantifier rank
`q`. -/
theorem exists_card_le (hC : MonadicallyDependent C) (q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ M ∈ C, ∀ n : ℕ, 0 < n → ∀ (a : Fin n → M) (B : Finset M),
      (∀ x ∈ B, ∀ y ∈ B, SameType (L := L) q a ![x] ![y] → x = y) →
      (B.card : ℝ) ≤ c * (n : ℝ) ^ (1 + ε) := by
  obtain ⟨I, hI, d, E, hE, hcodes⟩ := exists_codes (L := L) hC 1 q
  have hd : (0 : ℝ) < d + 1 := by positivity
  set δ : ℝ := ε / (d + 1) with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨N₁, hN₁⟩ := exists_sparse hC hE hδ
  obtain ⟨c₁, hc₁, hlog⟩ := exists_log_pow_le d hδ
  have := Fintype.ofFinite I
  refine ⟨Fintype.card I * (c₁ * (2 * 3 ^ d) + N₁ ^ d), by positivity,
    fun M hM n hn a B hB => ?_⟩
  obtain ⟨hex, huniq⟩ := hcodes M hM n hn a
  set A : Finset M := Finset.univ.image a with hAdef
  have hA : Set.range a = (A : Set M) := by simp [hAdef]
  have hAn : A.card ≤ n := Finset.card_image_le.trans (by simp)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [hA] at hex huniq
  choose idx code hcodeA hcode using fun x : M => hex ![x]
  -- It is enough to count the elements that have a code with a given index.
  suffices h : ∀ i, ((B.filter fun b => idx b = i).card : ℝ) ≤
      (c₁ * (2 * 3 ^ d) + N₁ ^ d) * (n : ℝ) ^ (1 + ε) by
    calc (B.card : ℝ) = ∑ i, ((B.filter fun b => idx b = i).card : ℝ) := by
          exact_mod_cast Finset.card_eq_sum_card_fiberwise fun b _ => Finset.mem_univ (idx b)
      _ ≤ ∑ _i : I, (c₁ * (2 * 3 ^ d) + N₁ ^ d) * (n : ℝ) ^ (1 + ε) :=
          Finset.sum_le_sum fun i _ => h i
      _ = Fintype.card I * (c₁ * (2 * 3 ^ d) + N₁ ^ d) * (n : ℝ) ^ (1 + ε) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  intro i
  set Bi := B.filter fun b => idx b = i with hBi
  -- Different elements have no code in common.
  have hinj : ∀ x ∈ Bi, ∀ y ∈ Bi, ∀ z : Fin d → M, (∀ t, z t ∈ (A : Set M)) →
      E i M (fun _ => (A : Set M)) (Sum.elim ![x] z) →
      E i M (fun _ => (A : Set M)) (Sum.elim ![y] z) → x = y := by
    intro x hx y hy z hz hxz hyz
    exact hB x (Finset.mem_filter.1 hx).1 y (Finset.mem_filter.1 hy).1
      ((huniq _ _ i z hz hxz).1 hyz)
  have hcodei : ∀ b ∈ Bi, E i M (fun _ => (A : Set M)) (Sum.elim ![b] (code b)) := by
    intro b hb
    have := hcode b
    rwa [(Finset.mem_filter.1 hb).2] at this
  have hone : (1 : ℝ) ≤ (n : ℝ) ^ (1 + ε) := Real.one_le_rpow hn1 (by positivity)
  rw [add_mul]
  rcases lt_or_ge n N₁ with hnN | hnN
  · -- There are few parameters. We count all codes.
    have h1 : Bi.card ≤ N₁ ^ d := by
      calc Bi.card ≤ (Fintype.piFinset fun _ : Fin d => A).card := by
            refine Finset.card_le_card_of_injOn code (fun b _ => ?_) fun x hx y hy hxy => ?_
            · exact Fintype.mem_piFinset.2 fun t => hcodeA b t
            · refine hinj x hx y hy (code x) (hcodeA x) (hcodei x hx) ?_
              rw [hxy]
              exact hcodei y hy
        _ = A.card ^ d := by simp
        _ ≤ N₁ ^ d := Nat.pow_le_pow_left (hAn.trans hnN.le) d
    calc (Bi.card : ℝ) ≤ (N₁ : ℝ) ^ d := by exact_mod_cast h1
      _ ≤ (N₁ : ℝ) ^ d * (n : ℝ) ^ (1 + ε) := le_mul_of_one_le_right (by positivity) hone
      _ ≤ c₁ * (2 * 3 ^ d) * (n : ℝ) ^ (1 + ε) + (N₁ : ℝ) ^ d * (n : ℝ) ^ (1 + ε) :=
          le_add_of_nonneg_left (by positivity)
  · -- There are many parameters. We choose sets `U t` that leave exactly one code to every
    -- element of a large set `B'`, and we call this code `f b`.
    obtain ⟨U, B', -, hB'B, huni, hcard⟩ := exists_select A d Bi
      (fun b => {z | (∀ t, z t ∈ (A : Set M)) ∧
        E i M (fun _ => (A : Set M)) (Sum.elim ![b] z)})
      (fun b hb => ⟨code b, hcodeA b, hcodei b hb⟩) fun b _ z hz t => hz.1 t
    have hf : ∀ b, ∃ z : Fin d → M, b ∈ B' → ∀ z' : Fin d → M,
        (∀ t, z' t ∈ (A : Set M) ∧ z' t ∈ U t) ∧
          E i M (fun _ => (A : Set M)) (Sum.elim ![b] z') ↔ z' = z := by
      intro b
      by_cases hb : b ∈ B'
      · obtain ⟨z, ⟨⟨hz1, hz2⟩, hz3⟩, hz⟩ := huni b hb
        refine ⟨z, fun _ z' => ⟨fun h => ?_, ?_⟩⟩
        · exact hz z' ⟨⟨fun t => (h.1 t).1, h.2⟩, fun t => (h.1 t).2⟩
        · rintro rfl
          exact ⟨fun t => ⟨hz1 t, hz3 t⟩, hz2⟩
      · exact ⟨fun _ => a ⟨0, hn⟩, fun h => absurd h hb⟩
    choose f hf using hf
    have hfb : ∀ b ∈ B', (∀ t, f b t ∈ (A : Set M) ∧ f b t ∈ U t) ∧
        E i M (fun _ => (A : Set M)) (Sum.elim ![b] (f b)) := fun b hb => (hf b hb _).2 rfl
    have hfinj : Set.InjOn f B' := by
      intro x hx y hy hxy
      refine hinj x (hB'B hx) y (hB'B hy) (f x) (fun t => ((hfb x hx).1 t).1) (hfb x hx).2 ?_
      rw [hxy]
      exact (hfb y hy).2
    set r := ⌈(n : ℝ) ^ δ⌉₊ with hr
    -- The number of elements of `B'`.
    have h1 := card_le_of_sparse B' f hfinj A (hN₁ n hnN M hM A hAn i U B' f hf) A subset_rfl
    rw [Finset.filter_true_of_mem fun b hb t => Finset.mem_coe.1 ((hfb b hb).1 t).1] at h1
    have hnδ : (1 : ℝ) ≤ (n : ℝ) ^ δ := Real.one_le_rpow hn1 hδ.le
    have hr3 : (r : ℝ) + 1 ≤ 3 * (n : ℝ) ^ δ := by
      have := Nat.ceil_lt_add_one (zero_le_one.trans hnδ)
      rw [← hr] at this
      linarith
    have h2 : (B'.card : ℝ) ≤ 2 * 3 ^ d * (n * ((n : ℝ) ^ δ) ^ d) := by
      have h3 : (B'.card : ℝ) ≤ n * ((r : ℝ) + 1) ^ d + 1 := by
        calc (B'.card : ℝ) ≤ (A.card : ℝ) * ((r : ℝ) + 1) ^ d + 1 := by exact_mod_cast h1
          _ ≤ n * ((r : ℝ) + 1) ^ d + 1 := by gcongr
      have h4 : ((r : ℝ) + 1) ^ d ≤ 3 ^ d * ((n : ℝ) ^ δ) ^ d := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hr3 d
      have h5 : (1 : ℝ) ≤ 3 ^ d * (n * ((n : ℝ) ^ δ) ^ d) :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
          (one_le_mul_of_one_le_of_one_le hn1 (one_le_pow₀ hnδ))
      calc (B'.card : ℝ) ≤ n * (3 ^ d * ((n : ℝ) ^ δ) ^ d) + 1 := h3.trans (by gcongr)
        _ ≤ 2 * 3 ^ d * (n * ((n : ℝ) ^ δ) ^ d) := by linarith
    -- The number of elements of `Bi`.
    have h6 : (Bi.card : ℝ) ≤ c₁ * (n : ℝ) ^ δ * B'.card := by
      calc (Bi.card : ℝ) ≤ (((8 * (Nat.log 2 A.card + 1)) ^ d : ℕ) : ℝ) * B'.card := by
            exact_mod_cast hcard
        _ ≤ (((8 * (Nat.log 2 n + 1)) ^ d : ℕ) : ℝ) * B'.card := by gcongr
        _ ≤ c₁ * (n : ℝ) ^ δ * B'.card := by gcongr; exact hlog n hn
    have h7 : (n : ℝ) ^ (1 + ε) = (n : ℝ) ^ δ * (n * ((n : ℝ) ^ δ) ^ d) := by
      have : ((n : ℝ) ^ δ) ^ (d + 1) = (n : ℝ) ^ ε := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
        congr 1
        rw [hδdef]
        push_cast
        field_simp
      rw [Real.rpow_one_add' (Nat.cast_nonneg n) (by positivity), ← this]
      ring
    calc (Bi.card : ℝ) ≤ c₁ * (n : ℝ) ^ δ * (2 * 3 ^ d * (n * ((n : ℝ) ^ δ) ^ d)) :=
          h6.trans (by gcongr)
      _ = c₁ * (2 * 3 ^ d) * (n : ℝ) ^ (1 + ε) := by rw [h7]; ring
      _ ≤ c₁ * (2 * 3 ^ d) * (n : ℝ) ^ (1 + ε) + (N₁ : ℝ) ^ d * (n : ℝ) ^ (1 + ε) :=
          le_add_of_nonneg_right (by positivity)

/-- Let `C` be a monadically dependent class of structures in a finite relational language. For
every `q` and every `ε > 0` there is a constant `c` with the following property. For every sequence
of `n ≥ 1` parameters in a structure `M ∈ C` there is a set `B` of at most `c * n ^ (1 + ε)`
elements of `M` such that every element of `M` has the same type of quantifier rank `q` over the
parameters as some element of `B`. -/
theorem exists_representatives_one (hC : MonadicallyDependent C) (q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ M ∈ C, ∀ n : ℕ, 0 < n → ∀ a : Fin n → M, ∃ B : Finset M,
      (B.card : ℝ) ≤ c * (n : ℝ) ^ (1 + ε) ∧ ∀ x : M, ∃ e ∈ B, SameType (L := L) q a ![x] ![e] := by
  classical
  obtain ⟨c, hc, h⟩ := exists_card_le (L := L) hC q hε
  refine ⟨c, hc, fun M hM n hn a => ?_⟩
  -- Otherwise there are arbitrarily large finite sets of elements with different types.
  by_contra! hcon
  have hlarge : ∀ k : ℕ, ∃ B : Finset M, B.card = k ∧
      ∀ x ∈ B, ∀ y ∈ B, SameType (L := L) q a ![x] ![y] → x = y := by
    intro k
    induction k with
    | zero => exact ⟨∅, rfl, by simp⟩
    | succ k ih =>
      obtain ⟨B, hBk, hB⟩ := ih
      obtain ⟨x, hx⟩ := hcon B (h M hM n hn a B hB)
      have hxB : x ∉ B := fun hxB => hx x hxB (SameType.refl _ _ _)
      refine ⟨insert x B, by rw [Finset.card_insert_of_notMem hxB, hBk], ?_⟩
      intro y hy z hz hyz
      rcases Finset.mem_insert.1 hy with rfl | hy' <;>
        rcases Finset.mem_insert.1 hz with rfl | hz'
      · rfl
      · exact absurd hyz (hx z hz')
      · exact absurd hyz.symm (hx y hy')
      · exact hB y hy' z hz' hyz
  obtain ⟨k, hk⟩ := exists_nat_gt (c * (n : ℝ) ^ (1 + ε))
  obtain ⟨B, hBk, hB⟩ := hlarge k
  have := h M hM n hn a B hB
  rw [hBk] at this
  exact absurd this (not_le.2 hk)

end P0153
