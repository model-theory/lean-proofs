module

public import Formalized.P0095.CuttingOut
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# P0095: cutting out in locally finite fields

Let `K` be an infinite locally finite field (`P0095.IsLocallyFinite`), for example an algebraic
closure of a finite field. The cutting theorem fails for `K` (`P0095.cuttingOut_iff`): a finite
subfield `S` that contains a set `B` with four elements does not cut out the subsets of `B` with
three elements. This file proves a substitute (`P0095.exists_finset_forall_cutsOut_or`). For every
finite set `B` there is a finite set `Ω` such that, for every finite set `S` that contains `Ω`,
every subset of `B` is cut out from `B` by `S` or by one of the sets
`S_c = {w ^ 2 + c * w : w ∈ S}` with `c` in `K`.

## The proof

* **Sets of medium density.** Let `A` and `B` be finite sets. If a finite subfield `F` of `K` is
  large enough, then every finite set `S` that contains at least an eighth and at most seven eighths
  of the elements of `F` cuts out `A` from `B` (`P0095.exists_finset_forall_cutsOut`). Indeed, let
  `s` be a nonempty subset of `F`. For a random affine map `g e = h * e + t` with `h` and `t` in
  `F`, and for every `e` in `s`, the points `g e` and `g (e + 1)` are independent and uniformly
  distributed in `F`. So some affine map separates many of the pairs `e`, `e + 1` with `e` in `s`
  (`P0095.exists_separating_of_medium`). The claim now follows from the transfer from pairs of
  neighbours to finite sets (`P0095.exists_system`, `P0095.exists_pattern`), which is the part of
  the proof of the cutting theorem that uses ergodic theory.
* **The proposition.** Let `S` contain a large finite subfield. Let `F` be a largest finite subfield
  of which `S` contains more than seven eighths, and let `q` be the number of its elements. The
  solutions of `x ^ (q ^ 2) = x` in `K` form a finite subfield `F'` with at most `q ^ 2` elements.
  If `S` contains at least `q ^ 2 / 8` elements of `F'`, then `S` has medium density in `F'`,
  because `F` is a largest subfield. Otherwise there is `c` in `F` such that fewer than `q / 8`
  elements `w` of `S ∩ F'` satisfy `w + w ^ q = -c`, and then `S_c` has medium density in `F`
  (`P0095.exists_medium_image`): the map `w ↦ w ^ 2 + c * w` takes every value at most twice, it
  takes at most `(q + 1) / 2` values on `F`, and every other element of `S_c ∩ F` comes from an
  element `w` of `S ∩ F'` with `w + w ^ q = -c`.

The proof is the one of the paper, with two differences. The paper uses the extension of degree two
of `F` in an algebraic closure of `K` and its trace. Here we use the subfield `F'` of `K`, which is
this extension if `K` contains it and `F` otherwise, and the map `w ↦ w + w ^ q`. The paper states
the first step for all subsets `S` of `K` and for densities between `ε` and `1 - ε`. Here `S` is
finite and `ε = 1 / 8`, which is the case that is used.
-/

@[expose] public section

open Finset

universe u

namespace P0095

variable {K : Type u} [Field K] [DecidableEq K]

/-! ### Sets of medium density in a finite subfield -/

/-- Let `F` be a finite subfield of `K`, and let `S` be a finite set that contains at least an
eighth and at most seven eighths of the elements of `F`. Then for every nonempty subset `s` of `F`
there is an affine map `g e = h * e + t` such that exactly one of the points `g e` and `g (e + 1)`
lies in `S`, for more than a twentieth of the elements `e` of `s`. -/
theorem exists_separating_of_medium (E : Subfield K) {F S s : Finset K}
    (hF : (F : Set K) = E) (h₁ : #F ≤ 8 * #(S ∩ F)) (h₂ : 8 * #(S ∩ F) ≤ 7 * #F)
    (hs : s.Nonempty) (hsF : s ⊆ F) :
    ∃ t h : K, h ≠ 0 ∧
      (#s : ℝ) / 20 < #{e ∈ s | ¬(h * e + t ∈ S ↔ h * (e + 1) + t ∈ S)} := by
  have hmem : ∀ x, x ∈ F ↔ x ∈ E := fun x => by rw [← Finset.mem_coe, hF]; rfl
  by_contra hcon
  simp only [not_exists, not_and, not_lt] at hcon
  let r : K → K × K → Prop := fun e p => ¬(p.2 * e + p.1 ∈ S ↔ p.2 * (e + 1) + p.1 ∈ S)
  have hle : ∀ p ∈ F ×ˢ F, (#{e ∈ s | r e p} : ℝ) ≤ #s / 20 := by
    rintro ⟨t, h⟩ -
    by_cases hh : h = 0
    · have h₀ : #{e ∈ s | r e (t, h)} = 0 := by simp [r, hh]
      rw [h₀, Nat.cast_zero]
      positivity
    · exact hcon t h hh
  have hge : ∀ e ∈ s, #(S ∩ F) * (#F - #(S ∩ F)) ≤ #{p ∈ F ×ˢ F | r e p} := by
    intro e he
    have heE := (hmem e).1 (hsF he)
    have hcard : #((S ∩ F) ×ˢ (F \ S)) = #(S ∩ F) * (#F - #(S ∩ F)) := by
      rw [card_product, card_sdiff]
    rw [← hcard]
    refine card_le_card_of_injOn (fun p => (p.1 - (p.2 - p.1) * e, p.2 - p.1)) ?_ ?_
    · rintro ⟨u, v⟩ huv
      simp only [mem_coe, mem_product, mem_inter, mem_sdiff] at huv
      obtain ⟨⟨huS, huF⟩, hvF, hvS⟩ := huv
      have hu := (hmem u).1 huF
      have hv := (hmem v).1 hvF
      simp only [mem_coe, mem_filter, mem_product, r, hmem]
      refine ⟨⟨sub_mem hu (mul_mem (sub_mem hv hu) heE), sub_mem hv hu⟩, ?_⟩
      have e1 : (v - u) * e + (u - (v - u) * e) = u := by ring
      have e2 : (v - u) * (e + 1) + (u - (v - u) * e) = v := by ring
      rw [e1, e2]
      tauto
    · rintro ⟨u, v⟩ - ⟨u', v'⟩ - h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      have hu : u = u' := by linear_combination h1 + e * h2
      subst hu
      simpa using h2
  have hsum : ∑ e ∈ s, #{p ∈ F ×ˢ F | r e p} = ∑ p ∈ F ×ˢ F, #{e ∈ s | r e p} :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r
  have hlow : #s * (#(S ∩ F) * (#F - #(S ∩ F))) ≤ ∑ e ∈ s, #{p ∈ F ×ˢ F | r e p} := by
    simpa using card_nsmul_le_sum s _ _ hge
  have hup : (∑ p ∈ F ×ˢ F, (#{e ∈ s | r e p} : ℝ)) ≤ #F * #F * (#s / 20) := by
    exact (sum_le_sum hle).trans_eq (by simp [card_product])
  have hm : #(S ∩ F) ≤ #F := card_le_card inter_subset_right
  have h₃ := (Nat.cast_le (α := ℝ)).2 (hlow.trans hsum.le)
  push_cast [Nat.cast_sub hm] at h₃
  have h₁' : (#F : ℝ) ≤ 8 * #(S ∩ F) := by exact_mod_cast h₁
  have h₂' : (8 : ℝ) * #(S ∩ F) ≤ 7 * #F := by exact_mod_cast h₂
  have hs' : (1 : ℝ) ≤ #s := by exact_mod_cast hs.card_pos
  have hq : (1 : ℝ) ≤ #F := by
    exact_mod_cast card_pos.2 ⟨0, (hmem 0).2 (zero_mem E)⟩
  have h₄ : 7 * (#F : ℝ) * #F ≤ 64 * (#(S ∩ F) * (#F - #(S ∩ F))) := by
    nlinarith [mul_nonneg (sub_nonneg.2 h₁') (sub_nonneg.2 h₂')]
  have h₅ : 0 < (#s : ℝ) * (#F * #F) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h₄ (by positivity : (0 : ℝ) ≤ #s), h₃.trans hup]

/-- Let `K` be an infinite locally finite field, and let `A` and `B` be finite subsets of `K`. Then
there is a finite set `X` with the following property. Let `F` be a finite subfield of `K` that
contains `X`, and let `S` be a finite set that contains at least an eighth and at most seven
eighths of the elements of `F`. Then `S` cuts out `A` from `B`. -/
theorem exists_finset_forall_cutsOut [Infinite K] (hK : IsLocallyFinite K) (A B : Finset K) :
    ∃ X : Finset K, ∀ (E : Subfield K) (F : Finset K), (F : Set K) = E → X ⊆ F →
      ∀ S : Finset K, #F ≤ 8 * #(S ∩ F) → 8 * #(S ∩ F) ≤ 7 * #F → CutsOut S A B := by
  by_contra hcon
  push Not at hcon
  have : Countable K := by
    obtain ⟨p, _⟩ := CharP.exists K
    rcases CharP.char_is_prime_or_zero K p with hp | rfl
    · have : Fact p.Prime := ⟨hp⟩
      let := ZMod.algebra K p
      have : Algebra.IsAlgebraic (ZMod p) K := ⟨(isLocallyFinite_iff K p).1 hK⟩
      rw [← Cardinal.mk_le_aleph0_iff, ← Cardinal.lift_le_aleph0]
      exact (Algebra.IsAlgebraic.lift_cardinalMk_le_max (ZMod p) K).trans
        (max_le (Cardinal.lift_le_aleph0.2 Cardinal.mk_le_aleph0) le_rfl)
    · have : CharZero K := CharP.charP_to_charZero K
      exact (not_isLocallyFinite_of_charZero K hK).elim
  -- the family of all finite sets that do not cut out `A` from `B`
  obtain ⟨X, _, _, _, μ, _, _, E, hE, h₁, h₀, hcuts⟩ :=
    exists_system {S : Finset K | ¬CutsOut S A B} fun Z s hs => by
      obtain ⟨E, F, hF, hsF, S, h1, h2, hS⟩ := hcon s
      obtain ⟨t, h, hh, hlt⟩ := exists_separating_of_medium E hF h1 h2 hs hsF
      exact ⟨S, hS, h, t, 0, 1, by simpa using hh, by simp, by simp, by simpa using hlt⟩
  -- the pattern that belongs to `A`
  obtain ⟨u, hu, l, hl, hpos⟩ := exists_pattern hE h₁ h₀ B fun b => decide (b ∈ A)
  have hub : ∀ b ∈ B, u - b ≠ 0 := fun b hb h => hu (sub_eq_zero.1 h ▸ hb)
  have hinv : ∀ b ∈ B, u - l / (l / (u - b)) = b := fun b hb => by
    rw [div_div_cancel₀ hl, sub_sub_cancel]
  obtain ⟨D, hD, a, b, c, d, hdet, hpole, hcut⟩ := hcuts (B.image fun b => l / (u - b))
    (fun w => decide (u - l / w ∈ A)) (by
      convert hpos using 4 with x
      simp only [forall_mem_image]
      exact forall₂_congr fun b hb => by rw [hinv b hb])
  have hden : ∀ x ∈ B, -d * x + (c * l + d * u) ≠ 0 := fun x hx h => by
    refine hpole _ (mem_image_of_mem _ hx) ?_
    have h₂ : (c * (l / (u - x)) + d) * (u - x) = -d * x + (c * l + d * u) := by
      rw [add_mul, mul_assoc, div_mul_cancel₀ l (hub x hx)]
      ring
    exact (mul_eq_zero.1 (h₂.trans h)).resolve_right (hub x hx)
  refine hD ⟨-b, a * l + b * u, -d, c * l + d * u, ?_, hden, fun x hx => ?_⟩
  · have h₂ : -b * (c * l + d * u) - (a * l + b * u) * -d = l * (a * d - b * c) := by ring
    rw [h₂]
    exact mul_ne_zero hl hdet
  · have h₂ := hcut _ (mem_image_of_mem _ hx)
    beta_reduce at h₂
    rwa [hinv x hx, div_comp_eq (hub x hx), decide_eq_true_iff] at h₂

/-! ### Finite subfields and the map `w ↦ w ^ 2 + c * w` -/

omit [DecidableEq K] in
/-- A finite set of solutions of the equation `x ^ N = x` has at most `N` elements. -/
theorem card_le_of_forall_pow_eq {N : ℕ} (hN : 1 < N) {Z : Finset K} (hZ : ∀ x ∈ Z, x ^ N = x) :
    #Z ≤ N := by
  have h := Polynomial.card_le_degree_of_subset_roots
    (p := (Polynomial.X ^ N - Polynomial.X : Polynomial K)) (Z := Z) fun x hx => by
      rw [Polynomial.mem_roots (Polynomial.X_pow_sub_X_ne_zero hN)]
      simp [hZ x (by simpa using hx)]
  rwa [Polynomial.natDegree_X_pow_sub_X hN] at h

/-- The map `w ↦ w ^ 2 + c * w` takes every value at most twice. -/
theorem card_filter_sq_add_mul_le (S : Finset K) (c a : K) :
    #{w ∈ S | w ^ 2 + c * w = a} ≤ 2 := by
  rcases (S.filter fun w => w ^ 2 + c * w = a).eq_empty_or_nonempty with h | ⟨w, hw⟩
  · simp [h]
  · refine (card_le_card (t := {w, -c - w}) fun x hx => ?_).trans card_le_two
    simp only [mem_filter] at hx hw
    have h : (x - w) * (x + w + c) = 0 := by linear_combination hx.2 - hw.2
    rw [mem_insert, mem_singleton]
    rcases mul_eq_zero.1 h with h | h
    · exact Or.inl (sub_eq_zero.1 h)
    · exact Or.inr (by linear_combination h)

/-- Let `F` be a finite subfield and `c` one of its elements. If the characteristic is `2`, let
`c ≠ 0`. Then the map `w ↦ w ^ 2 + c * w` takes at most `(|F| + 1) / 2` values on `F`. -/
theorem two_mul_card_image_sq_add_mul_le (E : Subfield K) {F : Finset K}
    (hF : ∀ x, x ∈ F ↔ x ∈ E) {c : K} (hc : c ∈ E) (h2 : c ≠ 0 ∨ (2 : K) ≠ 0) :
    2 * #(F.image fun w => w ^ 2 + c * w) ≤ #F + 1 := by
  set f : K → K := fun w => w ^ 2 + c * w with hf
  set a₀ := f (-c / 2)
  have hfib : ∀ a ∈ F.image f, 2 ≤ #{w ∈ F | f w = a} + if a = a₀ then 1 else 0 := by
    intro a ha
    obtain ⟨w, hw, rfl⟩ := mem_image.1 ha
    split_ifs with h
    · have : 0 < #{x ∈ F | f x = f w} := card_pos.2 ⟨w, mem_filter.2 ⟨hw, rfl⟩⟩
      omega
    · have hne : w ≠ -c - w := by
        intro h'
        have h3 : 2 * w = -c := by linear_combination h'
        by_cases h20 : (2 : K) = 0
        · exact (h2.resolve_right (not_not.2 h20)) (by linear_combination h3 - w * h20)
        · exact h (by rw [eq_div_of_mul_eq h20 (show w * 2 = -c by linear_combination h3)])
      have hw' : -c - w ∈ F := (hF _).2 (sub_mem (neg_mem hc) ((hF w).1 hw))
      have hsub : ({w, -c - w} : Finset K) ⊆ {x ∈ F | f x = f w} := by
        intro x hx
        rw [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact mem_filter.2 ⟨hw, rfl⟩
        · exact mem_filter.2 ⟨hw', by simp only [hf]; ring⟩
      have h₃ := card_le_card hsub
      rw [card_pair hne] at h₃
      omega
  have h₁ := card_eq_sum_card_image f F
  have h₂ : 2 * #(F.image f) ≤
      ∑ a ∈ F.image f, (#{w ∈ F | f w = a} + if a = a₀ then 1 else 0) := by
    simpa [mul_comm] using card_nsmul_le_sum (F.image f) _ 2 hfib
  rw [sum_add_distrib, ← h₁, sum_ite_eq'] at h₂
  split_ifs at h₂ <;> omega

/-- Let `F` be a finite subfield of `K`, and let `φ` be an endomorphism of `K` whose fixed points
are the elements of `F`. Let `S` be a finite set that contains more than seven eighths of the
elements of `F`, but fewer than `|F| ^ 2 / 8` fixed points of `φ ∘ φ`. Then there is `c` in `F`
such that the set of all `w ^ 2 + c * w` with `w` in `S` contains at least an eighth and at most
seven eighths of the elements of `F`. -/
theorem exists_medium_image (E : Subfield K) {F S : Finset K} (hF : ∀ x, x ∈ F ↔ x ∈ E)
    (φ : K →+* K) (hφ : ∀ x, φ x = x ↔ x ∈ E) (hS : 7 * #F < 8 * #(S ∩ F))
    (hfew : 8 * #{w ∈ S | φ (φ w) = w} < #F * #F) :
    ∃ c : K, #F ≤ 8 * #((S.image fun w => w ^ 2 + c * w) ∩ F) ∧
      8 * #((S.image fun w => w ^ 2 + c * w) ∩ F) ≤ 7 * #F := by
  set S' : Finset K := {w ∈ S | φ (φ w) = w} with hS'
  -- the trace of `w`, up to the sign
  set tr : K → K := fun w => -(w + φ w) with htr
  have hmaps : (S' : Set K).MapsTo tr F := fun w hw => by
    have hw' : φ (φ w) = w := (mem_filter.1 hw).2
    refine (hF _).2 ((hφ _).1 ?_)
    simp only [htr, map_neg, map_add, hw']
    ring
  have hsum := card_eq_sum_card_fiberwise hmaps
  obtain ⟨c, hcF, hc⟩ : ∃ c ∈ F, 8 * #{w ∈ S' | tr w = c} < #F := by
    by_contra hcon
    simp only [not_exists, not_and, not_lt] at hcon
    have h₁ := card_nsmul_le_sum F (fun c => 8 * #{w ∈ S' | tr w = c}) #F hcon
    rw [← mul_sum, ← hsum, smul_eq_mul] at h₁
    omega
  have hcE := (hF c).1 hcF
  have h2 : c ≠ 0 ∨ (2 : K) ≠ 0 := by
    by_contra hcon
    simp only [not_or, not_not] at hcon
    have hsub : S ∩ F ⊆ {w ∈ S' | tr w = c} := fun w hw => by
      obtain ⟨hwS, hwF⟩ := mem_inter.1 hw
      have h₁ : φ w = w := (hφ w).2 ((hF w).1 hwF)
      refine mem_filter.2 ⟨mem_filter.2 ⟨hwS, by rw [h₁, h₁]⟩, ?_⟩
      simp only [htr, h₁, hcon.1]
      linear_combination -w * hcon.2
    have := card_le_card hsub
    omega
  have hcard : 2 ≤ #F := by
    have h₁ : ({0, 1} : Finset K) ⊆ F := by
      intro x hx
      rw [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (hF _).2 (zero_mem E)
      · exact (hF _).2 (one_mem E)
    have h₂ := card_le_card h₁
    rwa [card_pair zero_ne_one] at h₂
  set f : K → K := fun w => w ^ 2 + c * w with hf
  refine ⟨c, ?_, ?_⟩
  · -- the lower bound
    change #F ≤ 8 * #(S.image f ∩ F)
    have h₁ : (S ∩ F).image f ⊆ S.image f ∩ F := fun y hy => by
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hy
      obtain ⟨hwS, hwF⟩ := mem_inter.1 hw
      exact mem_inter.2 ⟨mem_image_of_mem f hwS, (hF _).2
        (add_mem (pow_mem ((hF w).1 hwF) 2) (mul_mem hcE ((hF w).1 hwF)))⟩
    have h₂ := card_le_mul_card_image (f := f) (S ∩ F) 2 fun a _ =>
      card_filter_sq_add_mul_le (S ∩ F) c a
    have h₃ := card_le_card h₁
    omega
  · -- the upper bound
    change 8 * #(S.image f ∩ F) ≤ 7 * #F
    have h₁ : S.image f ∩ F ⊆ F.image f ∪ ({w ∈ S' | tr w = c}).image f := fun y hy => by
      obtain ⟨hy, hyF⟩ := mem_inter.1 hy
      obtain ⟨w, hwS, rfl⟩ := mem_image.1 hy
      by_cases hwF : w ∈ F
      · exact mem_union_left _ (mem_image_of_mem f hwF)
      · refine mem_union_right _ (mem_image_of_mem f (mem_filter.2 ?_))
        have h₂ : φ (f w) = f w := (hφ _).2 ((hF _).1 hyF)
        have h₃ : φ c = c := (hφ c).2 hcE
        simp only [hf, map_add, map_mul, map_pow, h₃] at h₂
        have h₄ : (φ w - w) * (φ w + w + c) = 0 := by linear_combination h₂
        have h₅ : φ w = -c - w :=
          (mul_eq_zero.1 h₄).elim (fun h => (hwF ((hF w).2 ((hφ w).1 (sub_eq_zero.1 h)))).elim)
            fun h => by linear_combination h
        refine ⟨mem_filter.2 ⟨hwS, ?_⟩, ?_⟩
        · rw [h₅, map_sub, map_neg, h₃, h₅]
          ring
        · simp only [htr, h₅]
          ring
    have h₂ := (card_le_card h₁).trans (card_union_le _ _)
    have h₃ : 2 * #(F.image f) ≤ #F + 1 := two_mul_card_image_sq_add_mul_le E hF hcE h2
    have h₄ : #(({w ∈ S' | tr w = c}).image f) ≤ #{w ∈ S' | tr w = c} := card_image_le
    omega

/-! ### The proposition -/

/-- **Cutting out in locally finite fields.** Let `K` be an infinite locally finite field, and let
`B` be a finite subset of `K`. Then there is a finite set `Ω` with the following property. For
every finite set `S` that contains `Ω` and for every subset `A` of `B`, the set `S` cuts out `A`
from `B`, or there is `c` in `K` such that the set of all `w ^ 2 + c * w` with `w` in `S` cuts out
`A` from `B`. -/
theorem exists_finset_forall_cutsOut_or [Infinite K] (hK : IsLocallyFinite K) (B : Finset K) :
    ∃ Ω : Finset K, ∀ S : Finset K, Ω ⊆ S → ∀ A ⊆ B, CutsOut S A B ∨
      ∃ c : K, CutsOut (S.image fun w => w ^ 2 + c * w) A B := by
  choose X hX using fun A => exists_finset_forall_cutsOut hK A B
  obtain ⟨T, hT⟩ := Infinite.exists_subset_card_eq K 9
  -- a finite subfield with at least nine elements that contains all the sets `X A`
  let X₀ : Finset K := B.powerset.biUnion X ∪ T
  have hfin := hK X₀
  have hX₀ : X₀ ⊆ hfin.toFinset := fun x hx =>
    hfin.mem_toFinset.2 (Subfield.subset_closure hx)
  refine ⟨hfin.toFinset, fun S hΩ A hA => ?_⟩
  have hXA : X A ⊆ hfin.toFinset :=
    (subset_union_left.trans' (subset_biUnion_of_mem X (mem_powerset.2 hA))).trans hX₀
  have hTΩ : T ⊆ hfin.toFinset := subset_union_right.trans hX₀
  -- a largest finite subfield of which `S` contains more than seven eighths
  let P : Set ℕ := {n | ∃ (E : Subfield K) (F : Finset K), (F : Set K) = E ∧
    hfin.toFinset ⊆ F ∧ 7 * #F < 8 * #(S ∩ F) ∧ #F = n}
  have hne : P.Nonempty := by
    refine ⟨_, Subfield.closure (X₀ : Set K), hfin.toFinset, hfin.coe_toFinset, subset_rfl, ?_,
      rfl⟩
    have h₁ : 0 < #hfin.toFinset := card_pos.2 ⟨0, hfin.mem_toFinset.2 (zero_mem _)⟩
    rw [inter_eq_right.2 hΩ]
    omega
  have hbdd : BddAbove P := by
    refine ⟨2 * #S, ?_⟩
    rintro n ⟨E, F, -, -, h, rfl⟩
    have := card_le_card (inter_subset_left : S ∩ F ⊆ S)
    omega
  obtain ⟨E, F, hF, hΩF, hgood, hn⟩ := Nat.sSup_mem hne hbdd
  have hmax : ∀ (E' : Subfield K) (F' : Finset K), (F' : Set K) = E' → hfin.toFinset ⊆ F' →
      7 * #F' < 8 * #(S ∩ F') → #F' ≤ #F := fun E' F' h₁ h₂ h₃ => by
    rw [hn]
    exact le_csSup hbdd ⟨E', F', h₁, h₂, h₃, rfl⟩
  have hmem : ∀ x, x ∈ F ↔ x ∈ E := fun x => by rw [← Finset.mem_coe, hF]; rfl
  have h9 : 9 ≤ #F := hT ▸ card_le_card (hTΩ.trans hΩF)
  -- the map `x ↦ x ^ |F|` is an endomorphism of `K` whose fixed points are the elements of `F`
  obtain ⟨p, _⟩ := CharP.exists K
  have hp : p.Prime := (CharP.char_is_prime_or_zero K p).resolve_right fun h₀ => by
    subst h₀
    have : CharZero K := CharP.charP_to_charZero K
    exact not_isLocallyFinite_of_charZero K hK
  have : Fact p.Prime := ⟨hp⟩
  have : ExpChar K p := ExpChar.prime hp
  have hEfin : Finite E := by
    have : (E : Set K).Finite := hF ▸ F.finite_toSet
    exact this
  have := Fintype.ofFinite E
  have hcardE : Fintype.card E = #F := by
    rw [← Nat.card_eq_fintype_card, ← SetLike.coe_sort_coe, ← hF]
    simp
  have : CharP E p := (algebraMap E K).charP (algebraMap E K).injective p
  obtain ⟨n, -, hn'⟩ := FiniteField.card E p
  rw [hcardE] at hn'
  let φ : K →+* K := iterateFrobenius K p n
  have hφdef : ∀ x, φ x = x ^ #F := fun x => by rw [hn']; exact iterateFrobenius_def p n x
  have hφ : ∀ x, φ x = x ↔ x ∈ E := fun x => by
    have hE : ∀ y ∈ F, y ^ #F = y := fun y hy => by
      have h₁ := congrArg Subtype.val (FiniteField.pow_card (⟨y, (hmem y).1 hy⟩ : E))
      rwa [hcardE] at h₁
    refine ⟨fun h => ?_, fun h => (hφdef x).trans (hE x ((hmem x).2 h))⟩
    by_contra hx
    have h₁ := card_le_of_forall_pow_eq (N := #F) (by omega) (Z := insert x F) fun y hy => by
      rcases mem_insert.1 hy with rfl | hy
      · rw [← hφdef, h]
      · exact hE y hy
    rw [card_insert_of_notMem fun h' => hx ((hmem x).1 h')] at h₁
    omega
  -- the fixed points of the square of this map
  let E' : Subfield K := RingHom.eqLocusField (φ.comp φ) (RingHom.id K)
  have hE' : ∀ x, x ∈ E' ↔ φ (φ x) = x := fun x => Iff.rfl
  have hpow : ∀ x, φ (φ x) = x ^ (#F * #F) := fun x => by rw [hφdef, hφdef, pow_mul]
  have hfin' : (E' : Set K).Finite := by
    have h₀ := Polynomial.X_pow_sub_X_ne_zero (R := K) (n := #F * #F) (by nlinarith)
    refine ((Polynomial.X ^ (#F * #F) - Polynomial.X : Polynomial K).roots.toFinset
      |>.finite_toSet).subset fun x hx => ?_
    have h₁ : x ^ (#F * #F) = x := (hpow x).symm.trans ((hE' x).1 hx)
    simp [Polynomial.mem_roots h₀, h₁]
  have hmem' : ∀ x, x ∈ hfin'.toFinset ↔ φ (φ x) = x := fun x => by
    rw [hfin'.mem_toFinset]
    exact hE' x
  have hFF' : F ⊆ hfin'.toFinset := fun x hx => by
    have h₁ := (hφ x).2 ((hmem x).1 hx)
    rw [hmem', h₁, h₁]
  have hcard' : #hfin'.toFinset ≤ #F * #F :=
    card_le_of_forall_pow_eq (by nlinarith) fun x hx => (hpow x).symm.trans ((hmem' x).1 hx)
  have hSF' : S ∩ hfin'.toFinset = {w ∈ S | φ (φ w) = w} := by
    ext w
    rw [mem_inter, mem_filter, hmem']
  by_cases hcase : #F * #F ≤ 8 * #(S ∩ hfin'.toFinset)
  · -- the first case: the set `S` has medium density in the larger field
    refine Or.inl (hX A E' _ hfin'.coe_toFinset (hXA.trans (hΩF.trans hFF')) S (by omega) ?_)
    by_contra hcon
    have h₁ := hmax E' _ hfin'.coe_toFinset (hΩF.trans hFF') (by omega)
    have h₂ := card_le_card (inter_subset_right : S ∩ hfin'.toFinset ⊆ hfin'.toFinset)
    nlinarith
  · -- the second case: a set `S_c` has medium density in the field `F`
    obtain ⟨c, h₁, h₂⟩ := exists_medium_image E hmem φ hφ hgood (by rw [← hSF']; omega)
    exact Or.inr ⟨c, hX A E F hF (hXA.trans hΩF) _ h₁ h₂⟩

end P0095
