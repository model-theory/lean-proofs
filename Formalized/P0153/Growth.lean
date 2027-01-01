module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Dense graphs: many pairs of vertices are robustly joined by short walks

This file is about finite graphs. It contains the first half of the proof that a graph with `n`
vertices and at least `n ^ (1 + η)` edges codes every graph on `m` vertices by walks of bounded
length (`P0153.exists_linked`, in the file `Linked`).

Two vertices `x` and `y` are called *linkable* in a finite set `S` of vertices (`P0153.Linkable`) if
they are still joined by a walk of `ℓ` steps in `S` when at most `t` vertices other than `x` and `y`
are removed. The result is `P0153.exists_linkable`. It says that in a graph with many edges there is
a large set `S` of vertices in which any `M + 1` vertices contain a linkable pair, where `M` is much
smaller than the size of `S`. The number `ℓ` of steps depends only on `η`. In particular, it does
not depend on `t`.

The proof is as follows. Let `S` be a set for which the quotient of the number of edges in `S` and
`#S ^ (1 + δ)` is as large as possible (`P0153.exists_densest`). Then every subset `B` of `S`
expands: together with its neighbours it has at least about `(#B * #S ^ δ) ^ (1 / (1 + δ))`
elements, even if a few vertices of `S` are removed (`P0153.card_mul_rpow_le`). It follows that the
ball of radius `r` around any vertex has at least about `#S ^ (1 - κ)` elements, where `κ` is as
small as we want if `r` is large (`P0153.rpow_le_card_ball`). So among more than about `#S ^ κ` such
balls there are two with a common element, and their centres are joined by `2 * r` steps
(`P0153.exists_linkable_of_lt_card`).
-/

@[expose] public section

open Finset

universe w

namespace P0153

variable {V : Type*} {G : SimpleGraph V}

/-! ### The number of edges -/

/-- The number of ordered pairs of adjacent vertices in `S`. -/
noncomputable def edges {V : Type*} (G : SimpleGraph V) (S : Finset V) : ℕ := by
  classical exact ((S ×ˢ S).filter fun p => G.Adj p.1 p.2).card

/-- `edges G S` can be computed with any decision procedure for adjacency. -/
theorem edges_eq (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    edges G S = #{p ∈ S ×ˢ S | G.Adj p.1 p.2} := by
  unfold edges
  convert rfl

/-- There are at most `#S ^ 2` ordered pairs of adjacent vertices in `S`. -/
theorem edges_le_mul_self (G : SimpleGraph V) (S : Finset V) : edges G S ≤ #S * #S := by
  classical
  rw [edges_eq, ← card_product]
  exact card_filter_le _ _

/-- There are no edges in the empty set. -/
@[simp] theorem edges_empty (G : SimpleGraph V) : edges G ∅ = 0 := by
  simpa using edges_le_mul_self G ∅

/-- If `B'` contains `B` and all neighbours of `B` in `W`, then every edge in `S` lies in `S \ B`,
or in `B'`, or between `B` and `S \ W`. -/
theorem edges_le_add [DecidableEq V] (G : SimpleGraph V) {S W B B' : Finset V} (hBB' : B ⊆ B')
    (hadj : ∀ u ∈ B, ∀ v ∈ W, G.Adj u v → v ∈ B') :
    edges G S ≤ edges G (S \ B) + edges G B' + 2 * (#B * #(S \ W)) := by
  classical
  simp only [edges_eq]
  have hsub : {p ∈ S ×ˢ S | G.Adj p.1 p.2} ⊆
      ({p ∈ (S \ B) ×ˢ (S \ B) | G.Adj p.1 p.2} ∪ {p ∈ B' ×ˢ B' | G.Adj p.1 p.2}) ∪
        (B ×ˢ (S \ W) ∪ (S \ W) ×ˢ B) := by
    rintro ⟨u, v⟩ h
    simp only [mem_filter, mem_product, mem_union, mem_sdiff] at h ⊢
    obtain ⟨⟨hu, hv⟩, huv⟩ := h
    by_cases huB : u ∈ B <;> by_cases hvB : v ∈ B
    · exact Or.inl (Or.inr ⟨⟨hBB' huB, hBB' hvB⟩, huv⟩)
    · by_cases hvW : v ∈ W
      · exact Or.inl (Or.inr ⟨⟨hBB' huB, hadj u huB v hvW huv⟩, huv⟩)
      · exact Or.inr (Or.inl ⟨huB, hv, hvW⟩)
    · by_cases huW : u ∈ W
      · exact Or.inl (Or.inr ⟨⟨hadj v hvB u huW huv.symm, hBB' hvB⟩, huv⟩)
      · exact Or.inr (Or.inr ⟨⟨hu, huW⟩, hvB⟩)
    · exact Or.inl (Or.inl ⟨⟨⟨hu, huB⟩, hv, hvB⟩, huv⟩)
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  refine add_le_add (card_union_le _ _) ((card_union_le _ _).trans_eq ?_)
  rw [card_product, card_product]
  ring

/-! ### Walks -/

/-- `x` and `y` are joined in `W` by `ℓ` steps, each of which is a pause or an edge of `G`. -/
def Joined (G : SimpleGraph V) (W : Set V) (ℓ : ℕ) (x y : V) : Prop :=
  ∃ z : ℕ → V, z 0 = x ∧ z ℓ = y ∧ (∀ t < ℓ, z t = z (t + 1) ∨ G.Adj (z t) (z (t + 1))) ∧
    ∀ t ≤ ℓ, z t ∈ W

/-- `x` and `y` are still joined in `S` by `ℓ` steps if at most `t` vertices other than `x` and `y`
are removed. -/
def Linkable (G : SimpleGraph V) (S : Finset V) (t ℓ : ℕ) (x y : V) : Prop :=
  ∀ Z : Finset V, Z.card ≤ t → x ∉ Z → y ∉ Z → Joined G (↑S \ ↑Z) ℓ x y

section Joined

variable {W W' : Set V} {ℓ ℓ' : ℕ} {x y u v : V}

/-- Every element of `W` is joined to itself, by a walk of `ℓ` pauses. -/
theorem Joined.refl (hx : x ∈ W) : Joined G W ℓ x x :=
  ⟨fun _ => x, rfl, rfl, fun _ _ => Or.inl rfl, fun _ _ => hx⟩

/-- A walk in `W` is a walk in every larger set. -/
theorem Joined.mono (h : Joined G W ℓ x y) (hW : W ⊆ W') : Joined G W' ℓ x y := by
  obtain ⟨z, h0, hℓ, hs, hz⟩ := h
  exact ⟨z, h0, hℓ, hs, fun t ht => hW (hz t ht)⟩

/-- A walk can be reversed. -/
theorem Joined.symm (h : Joined G W ℓ x y) : Joined G W ℓ y x := by
  obtain ⟨z, h0, hℓ, hs, hz⟩ := h
  refine ⟨fun t => z (ℓ - t), by simpa using hℓ, by simpa using h0, fun t ht => ?_,
    fun t _ => hz _ (Nat.sub_le _ _)⟩
  have h1 := hs (ℓ - (t + 1)) (by omega)
  rw [show ℓ - (t + 1) + 1 = ℓ - t by omega] at h1
  exact h1.imp Eq.symm fun h => h.symm

/-- Two walks can be put together. -/
theorem Joined.trans (h : Joined G W ℓ x y) (h' : Joined G W ℓ' y u) :
    Joined G W (ℓ + ℓ') x u := by
  obtain ⟨z, h0, hℓ, hs, hz⟩ := h
  obtain ⟨z', h0', hℓ', hs', hz'⟩ := h'
  have key : ∀ t, ℓ ≤ t → (if t ≤ ℓ then z t else z' (t - ℓ)) = z' (t - ℓ) := by
    intro t ht
    split_ifs with h
    · obtain rfl : t = ℓ := le_antisymm h ht
      rw [hℓ, Nat.sub_self, h0']
    · rfl
  refine ⟨fun t => if t ≤ ℓ then z t else z' (t - ℓ), by simpa using h0, ?_, fun t ht => ?_,
    fun t ht => ?_⟩
  · exact (key _ (Nat.le_add_right _ _)).trans (by rwa [Nat.add_sub_cancel_left])
  · rcases lt_or_ge t ℓ with h | h
    · simpa [h.le, Nat.succ_le_of_lt h] using hs t h
    · simp only [key t h, key (t + 1) (by omega)]
      rw [show t + 1 - ℓ = t - ℓ + 1 by omega]
      exact hs' _ (by omega)
  · rcases le_or_gt t ℓ with h | h
    · simpa [h] using hz t h
    · simp only [key t h.le]
      exact hz' _ (by omega)

/-- A walk can be prolonged by one step. -/
theorem Joined.succ (h : Joined G W ℓ x u) (hv : v ∈ W) (huv : u = v ∨ G.Adj u v) :
    Joined G W (ℓ + 1) x v := by
  obtain ⟨z, h0, hℓ, hs, hz⟩ := id h
  refine h.trans ⟨fun t => if t = 0 then u else v, by simp, by simp, fun t ht => ?_, fun t ht => ?_⟩
  · obtain rfl : t = 0 := by omega
    simpa using huv
  · by_cases ht0 : t = 0
    · simpa [ht0, ← hℓ] using hz ℓ le_rfl
    · simpa [ht0] using hv

end Joined

/-! ### The densest part of a graph -/

/-- If `G` has at least `#S₀ ^ (1 + 2 * δ)` edges in `S₀`, then there is a large subset `S` of `S₀`
such that `edges G T / #T ^ (1 + δ)` is largest for `T = S` among the subsets `T` of `S`. -/
theorem exists_densest (G : SimpleGraph V) {S₀ : Finset V} (hS₀ : S₀.Nonempty) {δ : ℝ} (hδ : 0 < δ)
    (hE : (#S₀ : ℝ) ^ (1 + 2 * δ) ≤ edges G S₀) :
    ∃ S ⊆ S₀, ∃ ρ : ℝ, 1 ≤ ρ ∧ (edges G S : ℝ) = ρ * (#S : ℝ) ^ (1 + δ) ∧
      (∀ T ⊆ S, (edges G T : ℝ) ≤ ρ * (#T : ℝ) ^ (1 + δ)) ∧ (#S₀ : ℝ) ^ δ ≤ #S := by
  obtain ⟨S, hS, hmax⟩ := exists_max_image S₀.powerset
    (fun T => (edges G T : ℝ) / (#T : ℝ) ^ (1 + δ)) ⟨S₀, mem_powerset_self S₀⟩
  rw [mem_powerset] at hS
  have h1δ : 1 + δ ≠ 0 := by positivity
  have hn₀ : 1 ≤ (#S₀ : ℝ) := by exact_mod_cast hS₀.card_pos
  have hpos : 0 < (#S₀ : ℝ) ^ (1 + δ) := by positivity
  set ρ : ℝ := (edges G S : ℝ) / (#S : ℝ) ^ (1 + δ) with hρ
  have hρ₀ : (#S₀ : ℝ) ^ δ ≤ ρ := by
    refine le_trans ?_ (hmax S₀ (mem_powerset_self S₀))
    rw [le_div_iff₀ hpos, ← Real.rpow_add (by positivity)]
    convert hE using 2
    ring
  have hρ₁ : 1 ≤ ρ := (Real.one_le_rpow hn₀ hδ.le).trans hρ₀
  have hT : ∀ T ⊆ S₀, (edges G T : ℝ) ≤ ρ * (#T : ℝ) ^ (1 + δ) := by
    intro T hT
    rcases T.eq_empty_or_nonempty with rfl | hT'
    · simp [Real.zero_rpow h1δ]
    · have : 0 < (#T : ℝ) := by exact_mod_cast hT'.card_pos
      rw [← div_le_iff₀ (by positivity)]
      exact hmax T (mem_powerset.2 hT)
  have hSne : S.Nonempty := by
    rw [← ne_empty_iff_nonempty]
    rintro rfl
    simp at hρ
    linarith
  have hn : 0 < (#S : ℝ) := by exact_mod_cast hSne.card_pos
  have hEq : (edges G S : ℝ) = ρ * (#S : ℝ) ^ (1 + δ) := by
    rw [hρ, div_mul_cancel₀ _ (by positivity)]
  refine ⟨S, hS, ρ, hρ₁, hEq, fun T hTS => hT T (hTS.trans hS), hρ₀.trans ?_⟩
  have h1 : ρ * #S ≤ #S * #S := by
    calc ρ * #S ≤ ρ * (#S : ℝ) ^ (1 + δ) := by
          have : (#S : ℝ) ^ (1 : ℝ) ≤ (#S : ℝ) ^ (1 + δ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hSne.card_pos) (by linarith)
          rw [Real.rpow_one] at this
          gcongr
      _ = edges G S := hEq.symm
      _ ≤ #S * #S := by exact_mod_cast edges_le_mul_self G S
  exact le_of_mul_le_mul_right h1 hn

/-- **Expansion.** Let `S` be the densest part of a graph as in `exists_densest`, and let `W` be a
subset of `S` that contains all but a few elements. If `B'` contains `B` and all neighbours of `B`
in `W`, then `B'` is much larger than `B`, unless `B` is almost as large as `S`. -/
theorem card_mul_rpow_le [DecidableEq V] {S W B B' : Finset V} {ρ δ : ℝ} (hδ : 0 < δ) (hρ : 1 ≤ ρ)
    (hS : (edges G S : ℝ) = ρ * (#S : ℝ) ^ (1 + δ))
    (hT : ∀ T ⊆ S, (edges G T : ℝ) ≤ ρ * (#T : ℝ) ^ (1 + δ))
    (hW : 4 * (#(S \ W) : ℝ) ≤ (#S : ℝ) ^ δ) (hBB' : B ⊆ B') (hB'S : B' ⊆ S)
    (hadj : ∀ u ∈ B, ∀ v ∈ W, G.Adj u v → v ∈ B') :
    (#B : ℝ) * (#S : ℝ) ^ δ ≤ 2 * (#B' : ℝ) ^ (1 + δ) := by
  have h1δ : 1 + δ ≠ 0 := by positivity
  have hBS : B ⊆ S := hBB'.trans hB'S
  have h1 : (edges G S : ℝ) ≤ edges G (S \ B) + edges G B' + 2 * (#B * #(S \ W)) := by
    exact_mod_cast edges_le_add G hBB' hadj
  have h2 : (edges G (S \ B) : ℝ) ≤ ρ * ((#S - #B) * (#S : ℝ) ^ δ) := by
    refine (hT _ sdiff_subset).trans ?_
    rw [Real.rpow_one_add' (by positivity) h1δ]
    have h : (#(S \ B) : ℝ) = #S - #B := by
      rw [card_sdiff_of_subset hBS, Nat.cast_sub (card_le_card hBS)]
    rw [← h]
    have h' : (#(S \ B) : ℝ) ≤ #S := by exact_mod_cast card_le_card sdiff_subset
    gcongr
  have h3 := hT B' hB'S
  have h4 : 2 * ((#B : ℝ) * #(S \ W)) ≤ #B * (#S : ℝ) ^ δ / 2 := by
    have := mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg (α := ℝ) #B)
    linarith
  have h5 : (#B : ℝ) * (#S : ℝ) ^ δ ≤ ρ * (#B * (#S : ℝ) ^ δ) :=
    le_mul_of_one_le_left (by positivity) hρ
  rw [hS, Real.rpow_one_add' (by positivity) h1δ] at h1
  refine le_of_mul_le_mul_left (a := ρ) ?_ (by linarith)
  linarith

/-! ### The size of balls -/

/-- If the numbers `b 0, b 1, …` grow as in `card_mul_rpow_le`, then `b r` is at least about
`n ^ (1 - κ)` for a small number `κ`. -/
theorem rpow_le_of_expansion {n δ κ : ℝ} (hn : 1 ≤ n) (hδ : 0 < δ) {b : ℕ → ℝ} (hb : ∀ i, 1 ≤ b i)
    (h : ∀ i, b i * n ^ δ ≤ 2 * b (i + 1) ^ (1 + δ)) {r : ℕ} (hr : (1 + δ)⁻¹ ^ r ≤ κ) :
    n ^ (1 - κ) ≤ 2 ^ (1 / δ) * b r := by
  have hn0 : 0 < n := by linarith
  have hb0 : ∀ i, 0 < b i := fun i => by linarith [hb i]
  have hΛ : 0 ≤ Real.log n := Real.log_nonneg hn
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have h1δ : 0 < 1 + δ := by positivity
  have key : ∀ i, Real.log n - Real.log (b i) ≤ (1 + δ)⁻¹ ^ i * Real.log n + Real.log 2 / δ := by
    intro i
    induction i with
    | zero =>
      have h1 := Real.log_nonneg (hb 0)
      have h2 : 0 ≤ Real.log 2 / δ := by positivity
      rw [pow_zero]
      linarith
    | succ i ih =>
      have h1 := Real.log_le_log (by have := hb0 i; positivity) (h i)
      rw [Real.log_mul (hb0 i).ne' (by positivity), Real.log_rpow hn0,
        Real.log_mul two_ne_zero (Real.rpow_pos_of_pos (hb0 _) _).ne', Real.log_rpow (hb0 _)] at h1
      have h2 : (1 + δ) * ((1 + δ)⁻¹ ^ (i + 1) * Real.log n) = (1 + δ)⁻¹ ^ i * Real.log n := by
        rw [pow_succ]
        field_simp
      have h3 : (1 + δ) * (Real.log 2 / δ) = Real.log 2 / δ + Real.log 2 := by
        field_simp
      refine le_of_mul_le_mul_left (a := 1 + δ) ?_ h1δ
      rw [mul_add, h2, h3]
      linarith
  have h1 : Real.log n * (1 - κ) ≤ Real.log 2 * (1 / δ) + Real.log (b r) := by
    have h2 := key r
    have h3 := mul_le_mul_of_nonneg_right hr hΛ
    have h4 : Real.log 2 * (1 / δ) = Real.log 2 / δ := by ring
    rw [h4]
    linarith
  calc n ^ (1 - κ) = Real.exp (Real.log n * (1 - κ)) := Real.rpow_def_of_pos hn0 _
    _ ≤ Real.exp (Real.log 2 * (1 / δ) + Real.log (b r)) := Real.exp_le_exp.2 h1
    _ = 2 ^ (1 / δ) * b r := by
      rw [Real.exp_add, Real.exp_log (hb0 r), Real.rpow_def_of_pos two_pos]

open Classical in
/-- **Balls are large.** Let `S` be the densest part of a graph as in `exists_densest`, and let `W`
be a subset of `S` that contains all but a few elements. Then every ball of radius `r` in `W` has at
least about `#S ^ (1 - κ)` elements, where `κ` is small if `r` is large. -/
theorem rpow_le_card_ball {S W : Finset V} {ρ δ κ : ℝ} (hδ : 0 < δ) (hρ : 1 ≤ ρ)
    (hS : (edges G S : ℝ) = ρ * (#S : ℝ) ^ (1 + δ))
    (hT : ∀ T ⊆ S, (edges G T : ℝ) ≤ ρ * (#T : ℝ) ^ (1 + δ))
    (hWS : W ⊆ S) (hW : 4 * (#(S \ W) : ℝ) ≤ (#S : ℝ) ^ δ) {r : ℕ} (hr : (1 + δ)⁻¹ ^ r ≤ κ)
    {x : V} (hx : x ∈ W) :
    (#S : ℝ) ^ (1 - κ) ≤ 2 ^ (1 / δ) * #{v ∈ W | Joined G W r x v} := by
  refine rpow_le_of_expansion (b := fun i => (#{v ∈ W | Joined G W i x v} : ℝ)) ?_ hδ (fun i => ?_)
    (fun i => ?_) hr
  · exact_mod_cast card_pos.2 ⟨x, hWS hx⟩
  · exact_mod_cast card_pos.2 ⟨x, mem_filter.2 ⟨hx, Joined.refl hx⟩⟩
  · refine card_mul_rpow_le hδ hρ hS hT hW (fun v hv => ?_) ((filter_subset _ _).trans hWS)
      fun u hu v hv huv => ?_
    · rw [mem_filter] at hv ⊢
      exact ⟨hv.1, hv.2.succ hv.1 (Or.inl rfl)⟩
    · rw [mem_filter] at hu ⊢
      exact ⟨hv, hu.2.succ hv (Or.inr huv)⟩

/-! ### Linkable pairs -/

/-- Let `S` be the densest part of a graph as in `exists_densest`. If `X` is a subset of `S` with
more than `2 ^ (1 / δ) * #S ^ κ` elements, but not with too many, then two elements of `X` are
linkable. -/
theorem exists_linkable_of_lt_card {S X : Finset V} {ρ δ κ : ℝ} (hδ : 0 < δ) (hρ : 1 ≤ ρ)
    (hS : (edges G S : ℝ) = ρ * (#S : ℝ) ^ (1 + δ))
    (hT : ∀ T ⊆ S, (edges G T : ℝ) ≤ ρ * (#T : ℝ) ^ (1 + δ)) {r : ℕ} (hr : (1 + δ)⁻¹ ^ r ≤ κ)
    {t : ℕ} (hXS : X ⊆ S) (hX : 2 ^ (1 / δ) * (#S : ℝ) ^ κ < #X)
    (ht : 4 * ((#X : ℝ) ^ 2 * t) ≤ (#S : ℝ) ^ δ) :
    ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ Linkable G S t (2 * r) x y := by
  classical
  by_contra! hcon
  have hcon' : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∃ Z : Finset V, #Z ≤ t ∧ x ∉ Z ∧ y ∉ Z ∧
      ¬ Joined G (↑S \ ↑Z) (2 * r) x y := by
    intro x hx y hy hxy
    have := hcon x hx y hy hxy
    unfold Linkable at this
    push Not at this
    exact this
  choose! Z hZt hxZ hyZ hZ using hcon'
  -- For every `x ∈ X` remove all sets `Z p q` that do not contain `x`.
  let D : V → Finset V := fun x =>
    ({p ∈ X ×ˢ X | p.1 ≠ p.2 ∧ x ∉ Z p.1 p.2} : Finset (V × V)).biUnion fun p => Z p.1 p.2
  have hD : ∀ x v, v ∈ D x ↔ ∃ p ∈ X, ∃ q ∈ X, p ≠ q ∧ x ∉ Z p q ∧ v ∈ Z p q := by
    intro x v
    simp [D, and_assoc]
  have hDcard : ∀ x, #(D x) ≤ #X ^ 2 * t := by
    intro x
    refine (card_biUnion_le_card_mul _ _ t ?_).trans ?_
    · simp only [mem_filter, mem_product]
      exact fun p hp => hZt _ hp.1.1 _ hp.1.2 hp.2.1
    · gcongr
      rw [sq, ← card_product]
      exact card_filter_le _ _
  have hxD : ∀ x, x ∉ D x := by
    intro x hx
    obtain ⟨p, -, q, -, -, h, h'⟩ := (hD x x).1 hx
    exact h h'
  let B : V → Finset V := fun x => {v ∈ S \ D x | Joined G ↑(S \ D x) r x v}
  have hBcard : ∀ x ∈ X, (#S : ℝ) ^ (1 - κ) ≤ 2 ^ (1 / δ) * #(B x) := by
    intro x hx
    refine rpow_le_card_ball hδ hρ hS hT sdiff_subset ?_ hr (mem_sdiff.2 ⟨hXS hx, hxD x⟩)
    refine le_trans ?_ ht
    have h1 : #(S \ (S \ D x)) ≤ #X ^ 2 * t :=
      (card_le_card (by intro v; simp only [mem_sdiff]; tauto)).trans (hDcard x)
    have h2 : (#(S \ (S \ D x)) : ℝ) ≤ (#X : ℝ) ^ 2 * t := by exact_mod_cast h1
    linarith
  -- The balls are not pairwise disjoint.
  obtain ⟨x, hx, y, hy, hxy, hdisj⟩ : ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ ¬ Disjoint (B x) (B y) := by
    by_contra! hdis
    have h1 : ∑ x ∈ X, #(B x) ≤ #S := by
      rw [← card_biUnion fun x hx y hy hxy => hdis x hx y hy hxy]
      exact card_le_card (biUnion_subset.2 fun x _ => (filter_subset _ _).trans sdiff_subset)
    have h2 : (#X : ℝ) * (#S : ℝ) ^ (1 - κ) ≤ 2 ^ (1 / δ) * #S := by
      calc (#X : ℝ) * (#S : ℝ) ^ (1 - κ) = ∑ x ∈ X, (#S : ℝ) ^ (1 - κ) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ X, 2 ^ (1 / δ) * (#(B x) : ℝ) := sum_le_sum hBcard
        _ = 2 ^ (1 / δ) * ∑ x ∈ X, (#(B x) : ℝ) := (mul_sum _ _ _).symm
        _ ≤ 2 ^ (1 / δ) * #S := by
            gcongr
            exact_mod_cast h1
    have hn : 0 < (#S : ℝ) := by
      have hXpos : 0 < (#X : ℝ) := lt_of_le_of_lt (by positivity) hX
      have : 0 < #X := by exact_mod_cast hXpos
      exact_mod_cast this.trans_le (card_le_card hXS)
    have h3 : (#S : ℝ) = (#S : ℝ) ^ κ * (#S : ℝ) ^ (1 - κ) := by
      rw [← Real.rpow_add hn]
      simp
    have h4 : 0 < (#S : ℝ) ^ (1 - κ) := by positivity
    have h5 := mul_lt_mul_of_pos_right hX h4
    rw [mul_assoc, ← h3] at h5
    linarith
  obtain ⟨v, hvx, hvy⟩ := not_disjoint_iff.1 hdisj
  have hmono : ∀ u, u ∉ Z x y → (↑(S \ D u) : Set V) ⊆ ↑S \ ↑(Z x y) := by
    intro u hu w hw
    rw [mem_coe, mem_sdiff] at hw
    exact ⟨hw.1, fun hwZ => hw.2 ((hD u w).2 ⟨x, hx, y, hy, hxy, hu, hwZ⟩)⟩
  have h1 := (mem_filter.1 hvx).2.mono (hmono x (hxZ x hx y hy hxy))
  have h2 := (mem_filter.1 hvy).2.mono (hmono y (hyZ x hx y hy hxy))
  refine hZ x hx y hy hxy ?_
  rw [two_mul]
  exact h1.trans h2.symm

/-- **In a dense graph many pairs of vertices are linkable.** For every `η > 0` there is a number
`r` such that the following is true for all `t` and `K'`. Let `S₀` be a large set of vertices of a
graph with at least `#S₀ ^ (1 + η)` edges in `S₀`. Then there are a subset `S` of `S₀` and a number
`M`, which is small compared with `#S`, such that any `M + 1` vertices in `S` contain two that are
still joined in `S` by `2 * r` steps if at most `t` other vertices are removed. -/
theorem exists_linkable {η : ℝ} (hη : 0 < η) : ∃ r : ℕ, ∀ t K' : ℕ, ∃ N : ℕ, ∀ {V : Type w}
    (G : SimpleGraph V) (S₀ : Finset V), N ≤ S₀.card → (S₀.card : ℝ) ^ (1 + η) ≤ edges G S₀ →
    ∃ S ⊆ S₀, ∃ M : ℕ, K' * (M + 1) ^ 2 ≤ S.card ∧
      ∀ X ⊆ S, M < X.card → ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ Linkable G S t (2 * r) x y := by
  obtain ⟨δ, hδ, hδ1, hδη⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 2 * δ ≤ η :=
    ⟨min (η / 2) 1, by positivity, min_le_right _ _, by linarith [min_le_left (η / 2) 1]⟩
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (1 + δ)⁻¹ ^ r ≤ δ / 4 := by
    obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < δ / 4)
      (inv_lt_one_of_one_lt₀ (by linarith : 1 < 1 + δ))
    exact ⟨r, hr.le⟩
  refine ⟨r, fun t K' => ?_⟩
  set c : ℝ := 2 ^ (1 / δ) + 2 with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ s : ℕ, N ≤ s → c ^ 2 * (4 * t + K') ≤ (s : ℝ) ^ (δ ^ 2 / 2) :=
    Filter.eventually_atTop.1 (((tendsto_rpow_atTop (by positivity)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop _)
  refine ⟨max N 1, fun {V} G S₀ hNS hE => ?_⟩
  have hS₀ : S₀.Nonempty := card_pos.1 ((le_max_right _ _).trans hNS)
  have hn₀ : 1 ≤ (#S₀ : ℝ) := by exact_mod_cast hS₀.card_pos
  obtain ⟨S, hSS₀, ρ, hρ, hS, hT, hSS⟩ := exists_densest G hS₀ hδ
    ((Real.rpow_le_rpow_of_exponent_le hn₀ (by linarith)).trans hE)
  have hn : 1 ≤ (#S : ℝ) := (Real.one_le_rpow hn₀ hδ.le).trans hSS
  have hn0 : 0 < (#S : ℝ) := by linarith
  -- `M` is about `2 ^ (1 / δ) * #S ^ κ` with `κ = δ / 4`.
  set M : ℕ := ⌈2 ^ (1 / δ) * (#S : ℝ) ^ (δ / 4)⌉₊ with hM
  have hκ1 : 1 ≤ (#S : ℝ) ^ (δ / 4) := Real.one_le_rpow hn (by positivity)
  have hM1 : (M + 1 : ℝ) ≤ c * (#S : ℝ) ^ (δ / 4) := by
    have := (Nat.ceil_lt_add_one
      (by positivity : 0 ≤ 2 ^ (1 / δ) * (#S : ℝ) ^ (δ / 4))).le
    rw [← hM] at this
    rw [hc, add_mul]
    linarith
  have hM2 : (M + 1 : ℝ) ^ 2 ≤ c ^ 2 * (#S : ℝ) ^ (δ / 2) := by
    calc (M + 1 : ℝ) ^ 2 ≤ (c * (#S : ℝ) ^ (δ / 4)) ^ 2 := by gcongr
      _ = c ^ 2 * (#S : ℝ) ^ (δ / 2) := by
        rw [mul_pow, ← Real.rpow_natCast ((#S : ℝ) ^ (δ / 4)), ← Real.rpow_mul hn0.le]
        congr 2
        push_cast
        ring
  have hbig : c ^ 2 * (4 * t + K') ≤ (#S : ℝ) ^ (δ / 2) := by
    calc c ^ 2 * (4 * t + K') ≤ (#S₀ : ℝ) ^ (δ ^ 2 / 2) := hN _ ((le_max_left _ _).trans hNS)
      _ = ((#S₀ : ℝ) ^ δ) ^ (δ / 2) := by
        rw [← Real.rpow_mul (by positivity)]
        congr 1
        ring
      _ ≤ (#S : ℝ) ^ (δ / 2) := by gcongr
  have hδδ : (#S : ℝ) ^ (δ / 2) * (#S : ℝ) ^ (δ / 2) = (#S : ℝ) ^ δ := by
    rw [← Real.rpow_add hn0, add_halves]
  have hsum : (4 * t + K') * (M + 1 : ℝ) ^ 2 ≤ (#S : ℝ) ^ δ := by
    calc (4 * t + K') * (M + 1 : ℝ) ^ 2 ≤ (4 * t + K') * (c ^ 2 * (#S : ℝ) ^ (δ / 2)) := by gcongr
      _ = c ^ 2 * (4 * t + K') * (#S : ℝ) ^ (δ / 2) := by ring
      _ ≤ (#S : ℝ) ^ (δ / 2) * (#S : ℝ) ^ (δ / 2) := by gcongr
      _ = _ := hδδ
  have hMt : 0 ≤ (t : ℝ) * (M + 1 : ℝ) ^ 2 := by positivity
  have hMK : 0 ≤ (K' : ℝ) * (M + 1 : ℝ) ^ 2 := by positivity
  refine ⟨S, hSS₀, M, ?_, fun X hXS hMX => ?_⟩
  · have h1 : (#S : ℝ) ^ δ ≤ #S := by
      simpa using Real.rpow_le_rpow_of_exponent_le hn hδ1
    have h2 : (K' * (M + 1) ^ 2 : ℝ) ≤ #S := by linarith
    exact_mod_cast h2
  · obtain ⟨X₀, hX₀, hX₀card⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hMX)
    have hX₀card' : (#X₀ : ℝ) = M + 1 := by rw [hX₀card]; push_cast; ring
    obtain ⟨x, hx, y, hy, h⟩ := exists_linkable_of_lt_card (κ := δ / 4) (t := t) hδ hρ hS hT hr
      (hX₀.trans hXS) (by rw [hX₀card']; linarith [Nat.le_ceil (2 ^ (1 / δ) * (#S : ℝ) ^ (δ / 4))])
      (by rw [hX₀card']; linarith)
    exact ⟨x, hX₀ hx, y, hX₀ hy, h⟩

end P0153
