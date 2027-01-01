module

public import Formalized.P0111.Basic

/-!
# P0111: edges that are fully supported

Suppose that an edge between `x` and `y` is fully supported by a set `C`: there are lines of all
levels in `C` that pass through both points. The discounts for one line of each level add up to the
price `θ 1` of the edge. However, a finite set `X` contains only finitely many lines of `C`, and in
`X` the edge can have a positive price. This price is at most twice the discount for finitely many
lines in `C \ X` (`P0111.Str.FullySupported.exists_price_le`). The point `x` pays much more for
lying on these lines if `X` is closed, since then they pass through few points of `X`
(`P0111.Str.exists_sum_price_le`).
-/

@[expose] public section

namespace P0111

open Finset

namespace Str

variable {Ω : Type*} {S : Str Ω}

/-- What a fully supported edge costs in a finite set `X` is at most twice the support by finitely
many lines that are missing in `X`. -/
theorem FullySupported.exists_price_le {C : Set Ω} {x y : Ω} (h : S.FullySupported C x y)
    (X : Finset Ω) : ∃ F : Finset Ω, (F : Set Ω) ⊆ C ∧ Disjoint F X ∧
      S.price X x y ≤ 2 * S.support F x y := by
  classical
  have : Nonempty Ω := ⟨x⟩
  -- one line of each level up to `M`, where `M` is larger than all levels in `X`
  choose! l hlC hlev hx hy using h
  set M := X.sup S.lev + 1 with hM
  have hinj : Set.InjOn l ((Icc 1 M : Finset ℕ) : Set ℕ) := by
    intro i hi j hj e
    rw [coe_Icc] at hi hj
    rw [← hlev i (by have := hi.1; omega), ← hlev j (by have := hj.1; omega), e]
  have hsum : ∑ z ∈ (Icc 1 M).image l, S.disc x y z = ∑ i ∈ Icc 1 M, ε i := by
    rw [sum_image hinj]
    refine sum_congr rfl fun i hi => ?_
    have hi' : i ≠ 0 := by have := (mem_Icc.1 hi).1; omega
    rw [Str.disc, ite_eq_left ⟨hx i hi', hy i hi'⟩, hlev i hi']
  refine ⟨((Icc 1 M).image l).filter (· ∉ X), fun z hz => ?_,
    disjoint_left.2 fun z hz => (mem_filter.1 hz).2, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := mem_image.1 (mem_filter.1 hz).1
    exact hlC i (by have := (mem_Icc.1 hi).1; omega)
  have h₁ : ∑ z ∈ ((Icc 1 M).image l).filter (· ∈ X), S.disc x y z ≤ S.support X x y :=
    support_mono (fun z hz => (mem_filter.1 hz).2) x y
  -- the line of level `M` is missing in `X`, and it gives at least as much as all higher levels
  have h₂ : θ (M + 1) ≤ S.support (((Icc 1 M).image l).filter (· ∉ X)) x y := by
    have hM0 : M ≠ 0 := Nat.succ_ne_zero _
    have hmem : l M ∈ ((Icc 1 M).image l).filter (· ∉ X) := by
      refine mem_filter.2 ⟨mem_image_of_mem l (mem_Icc.2 ⟨by omega, le_rfl⟩), fun h' => ?_⟩
      have := le_sup (f := S.lev) h'
      rw [hlev M hM0] at this
      omega
    calc θ (M + 1) ≤ ε M := θ_succ_le_ε M
      _ = S.disc x y (l M) := by rw [Str.disc, ite_eq_left ⟨hx M hM0, hy M hM0⟩, hlev M hM0]
      _ ≤ _ := single_le_sum (f := S.disc x y) (fun z _ => S.disc_nonneg x y z) hmem
  have h₃ : ∑ z ∈ ((Icc 1 M).image l).filter (· ∈ X), S.disc x y z +
      S.support (((Icc 1 M).image l).filter (· ∉ X)) x y = θ 1 - θ (M + 1) := by
    rw [← sum_ε, ← hsum]
    exact sum_filter_add_sum_filter_not _ _ _
  rw [Str.price]
  split_ifs
  · linarith
  · exact mul_nonneg two_pos.le (S.support_nonneg _ x y)

/-- Let `Q` be a part of the closed set `X`, and let `F` be a finite subset of `V` that is disjoint
from `X`. The discounts that the lines in `F` give for the pairs of `x` and a point in `Q` are
together at most a hundredth of the price that `x` pays for lying on these lines. -/
theorem sum_support_le {V : Set Ω} {X Q F : Finset Ω} (hX : S.ClosedIn V X) (hQ : Q ⊆ X)
    (hF : (F : Set Ω) ⊆ V) (hFX : Disjoint F X) (x : Ω) :
    100 * ∑ y ∈ Q, S.support F x y ≤ S.load F x := by
  classical
  simp only [support, load]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun l hl => ?_
  by_cases h0 : S.lev l = 0
  · rw [sum_eq_zero fun y _ => disc_of_lev h0 x y, inc_of_lev h0, mul_zero]
  by_cases hi : S.I x l
  · have h₁ : ∑ y ∈ Q, S.disc x y l = #(S.ptsOn Q l) * ε (S.lev l) := by
      simp only [Str.disc, hi, true_and]
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      rfl
    -- the line `l` passes through few points of `X`
    have h₂ : (#(S.ptsOn Q l) : ℝ) ≤ N (S.lev l) := by
      exact_mod_cast (card_le_card (ptsOn_mono hQ l)).trans
        ((closedIn_coe_iff.1 hX).2.1 l (hF hl) (disjoint_left.1 hFX hl)).le
    have h₃ : (1 : ℝ) ≤ N (S.lev l) := by exact_mod_cast N_pos (S.lev l)
    have h₄ := ε_pos (S.lev l)
    rw [h₁, inc_eq hi]
    nlinarith [sq_N_mul_ε_le h0, mul_le_mul_of_nonneg_right h₂ h₄.le,
      mul_nonneg (sub_nonneg.2 h₃) (mul_nonneg (zero_le_one.trans h₃) h₄.le)]
  · have h₁ : ∑ y ∈ Q, S.disc x y l = 0 := sum_eq_zero fun y _ => ite_eq_right fun h => hi h.1
    rw [h₁, inc_eq_zero hi, mul_zero]

/-- Let `Q` be a part of the finite closed set `X`, and suppose that all edges between `P` and `Q`
are fully supported by `C`. Then these edges cost in `X` at most a fiftieth of what the points in
`P` pay for finitely many lines of `C` that are missing in `X`. -/
theorem exists_sum_price_le {V C : Set Ω} {X P Q : Finset Ω} (hX : S.ClosedIn V X) (hQ : Q ⊆ X)
    (hC : C ⊆ V) (h : ∀ x ∈ P, ∀ y ∈ Q, S.R x y → S.FullySupported C x y) :
    ∃ F : Finset Ω, (F : Set Ω) ⊆ C ∧ Disjoint F X ∧
      50 * ∑ x ∈ P, ∑ y ∈ Q, S.price X x y ≤ S.incs P F := by
  classical
  have h₁ : ∀ x y, ∃ F : Finset Ω, (F : Set Ω) ⊆ C ∧ Disjoint F X ∧
      (x ∈ P → y ∈ Q → S.price X x y ≤ 2 * S.support F x y) := by
    intro x y
    by_cases h' : x ∈ P ∧ y ∈ Q ∧ S.R x y
    · obtain ⟨F, h₁, h₂, h₃⟩ := (h x h'.1 y h'.2.1 h'.2.2).exists_price_le X
      exact ⟨F, h₁, h₂, fun _ _ => h₃⟩
    · refine ⟨∅, by simp, disjoint_empty_left X, fun hx hy => ?_⟩
      rw [Str.price, ite_eq_right fun hR => h' ⟨hx, hy, hR⟩]
      exact mul_nonneg two_pos.le (S.support_nonneg ∅ x y)
  choose G hG₁ hG₂ hG₃ using h₁
  -- the lines that are needed for all these edges
  set F := (P ×ˢ Q).biUnion fun p => G p.1 p.2
  have hFC : (F : Set Ω) ⊆ C := by
    intro l hl
    obtain ⟨p, _, hp⟩ := mem_biUnion.1 (mem_coe.1 hl)
    exact hG₁ p.1 p.2 hp
  have hFX : Disjoint F X := (disjoint_biUnion_left _ _ _).2 fun p _ => hG₂ p.1 p.2
  refine ⟨F, hFC, hFX, ?_⟩
  rw [incs, mul_sum]
  refine sum_le_sum fun x hx => ?_
  have h₂ : ∑ y ∈ Q, S.price X x y ≤ ∑ y ∈ Q, 2 * S.support F x y := by
    refine sum_le_sum fun y hy => (hG₃ x y hx hy).trans ?_
    have : G x y ⊆ F := subset_biUnion_of_mem (fun p : Ω × Ω => G p.1 p.2)
      (mem_product.2 ⟨hx, hy⟩ : (x, y) ∈ P ×ˢ Q)
    linarith [support_mono (S := S) this x y]
  rw [← mul_sum] at h₂
  linarith [sum_support_le hX hQ (hFC.trans hC) hFX x]

end Str

end P0111
