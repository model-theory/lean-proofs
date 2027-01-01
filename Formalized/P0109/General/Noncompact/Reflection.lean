module

public import Formalized.P0109.General.Noncompact.Roots
public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Max
import Mathlib.GroupTheory.CosetCover
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.Linarith
import TauCeti.LinearAlgebra.Eigenspace.Split

/-!
# Reflections

Let `(H, X, Y)` be an `sl₂`-triple in the Lie algebra `𝔰`. The automorphism
`weylElt X Y = exp (ad X) exp (-ad Y) exp (ad X)` maps `H` to `-H` and fixes all elements that
commute with `X` and `Y`. So it acts as a reflection on every subspace that consists of simultaneous
eigenvectors (`weylElt_apply`).

Let `𝔞` be a maximal split abelian subspace.

* `exists_isSl2Triple_of_mem_wt`: for every root `l` there is an `sl₂`-triple `(H, X, Y)` with
  `X ∈ wt 𝔞 l`, `Y ∈ wt 𝔞 (-l)` and `H ∈ 𝔞`.
* `exists_generic`: the space `𝔞` is not the union of finitely many proper subspaces.
* `exists_wall`: starting from a point `h` of `𝔞` on which no root vanishes, and walking in the
  direction of `H` for a root that is negative at `h`, one meets a wall of the chamber of `h`.
-/

@[expose] public section

open Set Module

namespace P0109.Noncompact

variable {F 𝔰 : Type*} [Field F] [CharZero F] [LieRing 𝔰] [LieAlgebra F 𝔰]

theorem expAd_apply_of_lie_lie_lie_eq_zero {x y : 𝔰} (hx : IsNilpotent (LieAlgebra.ad F 𝔰 x))
    (hy : ⁅x, ⁅x, ⁅x, y⁆⁆⁆ = 0) : expAd F x y = y + ⁅x, y⁆ + (2 : F)⁻¹ • ⁅x, ⁅x, y⁆⁆ := by
  rw [expAd_apply hx (k := 3) (by simpa [pow_succ] using hy)]
  simp [Finset.sum_range_succ, pow_succ]

/-- The element `exp (ad X) exp (-ad Y) exp (ad X)` of the automorphism group. -/
noncomputable def weylElt (F : Type*) {𝔰 : Type*} [Field F] [CharZero F] [LieRing 𝔰]
    [LieAlgebra F 𝔰] (X Y : 𝔰) : 𝔰 ≃ₗ⁅F⁆ 𝔰 :=
  expAd F X * expAd F (-Y) * expAd F X

variable {H X Y : 𝔰}

/-- The nilpotent element of an `sl₂`-triple is `ad`-nilpotent. -/
theorem isNilpotent_ad_of_isSl2Triple [Module.Finite F 𝔰] (t : IsSl2Triple H X Y) :
    IsNilpotent (LieAlgebra.ad F 𝔰 X) :=
  isNilpotent_ad_of_mem_eig (h := H) (c := 2) two_ne_zero (mem_eig_singleton.2 (by
    rw [t.lie_h_e_nsmul, two_nsmul, two_smul F X]))

/-- The element maps the semisimple element of the triple to its negative. -/
theorem weylElt_apply_self [Module.Finite F 𝔰] (t : IsSl2Triple H X Y) :
    weylElt F X Y H = -H := by
  have hX := isNilpotent_ad_of_isSl2Triple (F := F) t
  have hY : IsNilpotent (LieAlgebra.ad F 𝔰 (-Y)) := by
    simpa using isNilpotent_ad_smul (isNilpotent_ad_of_isSl2Triple (F := F) t.symm) (-1)
  have h₁ : ⁅X, H⁆ = -(2 • X) := by rw [← lie_skew, t.lie_h_e_nsmul]
  have h₂ : ⁅-Y, H⁆ = -(2 • Y) := by rw [neg_lie, lie_skew, t.lie_h_f_nsmul]
  have h₃ : ⁅-Y, X⁆ = H := by rw [neg_lie, lie_skew, t.lie_e_f]
  have e₁ : expAd F X H = H - 2 • X := by
    rw [expAd_apply_of_lie_lie_eq_zero hX (by simp [h₁]), h₁, sub_eq_add_neg]
  have e₂ : expAd F (-Y) H = H - 2 • Y := by
    rw [expAd_apply_of_lie_lie_eq_zero hY (by simp [h₂]), h₂, sub_eq_add_neg]
  have e₃ : expAd F (-Y) X = X + H - Y := by
    rw [expAd_apply_of_lie_lie_lie_eq_zero hY (by simp [h₃, h₂]), h₃, h₂, smul_neg, two_nsmul,
      ← two_smul F Y, inv_smul_smul₀ two_ne_zero, sub_eq_add_neg]
  have e₄ : expAd F X X = X := expAd_apply_of_lie_eq_zero (lie_self X)
  rw [weylElt, mul_apply_eq_comp, mul_apply_eq_comp, e₁, map_sub, map_nsmul, e₂, e₃]
  have h₄ : H - 2 • Y - 2 • (X + H - Y) = -H - 2 • X := by
    simp only [two_nsmul]
    abel
  rw [h₄, map_sub, map_neg, map_nsmul, e₁, e₄]
  abel

/-- The element acts as a reflection on simultaneous eigenvectors. -/
theorem weylElt_apply [Module.Finite F 𝔰] (t : IsSl2Triple H X Y) {x : 𝔰} {a : F}
    (hX : ⁅x, X⁆ = a • X) (hY : ⁅x, Y⁆ = -(a • Y)) : weylElt F X Y x = x - a • H := by
  -- The element `x - (a / 2) • H` commutes with `X` and `Y`.
  have hHX : ⁅H, X⁆ = (2 : F) • X := by rw [t.lie_h_e_nsmul, two_nsmul, two_smul F X]
  have hHY : ⁅H, Y⁆ = -((2 : F) • Y) := by rw [t.lie_h_f_nsmul, two_nsmul, two_smul F Y]
  let x' := x - (a / 2) • H
  have h₁ : ⁅X, x'⁆ = 0 := by
    rw [← lie_skew, sub_lie, hX, smul_lie, hHX, smul_smul, div_mul_cancel₀ _ two_ne_zero, sub_self,
      neg_zero]
  have h₂ : ⁅Y, x'⁆ = 0 := by
    rw [← lie_skew, sub_lie, hY, smul_lie, hHY, smul_neg, smul_smul, div_mul_cancel₀ _ two_ne_zero,
      sub_self, neg_zero]
  have h₃ : weylElt F X Y x' = x' := by
    have h₃ : ⁅-Y, x'⁆ = 0 := by rw [neg_lie, h₂, neg_zero]
    rw [weylElt, mul_apply_eq_comp, mul_apply_eq_comp, expAd_apply_of_lie_eq_zero h₁,
      expAd_apply_of_lie_eq_zero h₃, expAd_apply_of_lie_eq_zero h₁]
  have h₄ : x = x' + (a / 2) • H := (sub_add_cancel _ _).symm
  nth_rewrite 1 [h₄]
  rw [map_add, h₃, map_smul, weylElt_apply_self t, smul_neg]
  change x - (a / 2) • H + -((a / 2) • H) = x - a • H
  nth_rewrite 3 [← add_halves a]
  rw [add_smul]
  abel

/-! ### The Killing form on split elements -/

/-- The Killing form is positive on split elements. -/
theorem killingForm_self_pos {F 𝔰 : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [LieRing 𝔰] [LieAlgebra F 𝔰] [Module.Finite F 𝔰] [LieAlgebra.IsKilling F 𝔰] {h : 𝔰}
    (hh : IsSplit F h) (h0 : h ≠ 0) : 0 < killingForm F 𝔰 h h := by
  have h₁ : ⨆ c, (LieAlgebra.ad F 𝔰 h).eigenspace c = ⊤ := by
    rw [IsSplit, eig] at hh
    simpa using hh
  obtain ⟨b, d, hb⟩ := Module.End.exists_basis_apply_eq_smul h₁
  have h₂ : killingForm F 𝔰 h h = ∑ i, d i * d i := by
    change LinearMap.trace F 𝔰 (LieAlgebra.ad F 𝔰 h * LieAlgebra.ad F 𝔰 h) = _
    rw [LinearMap.trace_eq_matrix_trace F b, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, mul_apply_eq_comp, hb, map_smul, hb]
    simp
  rw [h₂]
  refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) fun h₃ => h0 ?_
  have h₄ : LieAlgebra.ad F 𝔰 h = 0 := b.ext fun i => by
    rw [hb, LinearMap.zero_apply, mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg
      fun i _ => mul_self_nonneg _).1 h₃.symm i (Finset.mem_univ i)), zero_smul]
  have h₅ : h ∈ LieAlgebra.center F 𝔰 := by
    rw [LieModule.mem_maxTrivSubmodule]
    intro x
    rw [← lie_skew, neg_eq_zero]
    exact LinearMap.congr_fun h₄ x
  rwa [LieAlgebra.center_eq_bot, LieSubmodule.mem_bot] at h₅

/-! ### Generic elements -/

section Generic

variable {F 𝔰 : Type*} [Field F] [CharZero F] [LieRing 𝔰] [LieAlgebra F 𝔰] [Module.Finite F 𝔰]
  {𝔞 : Submodule F 𝔰}

omit [Module.Finite F 𝔰] in
/-- A vector space over an infinite field is not the union of finitely many proper subspaces. -/
theorem exists_generic {s : Set (Submodule F 𝔞)}
    (hs : s.Finite) (h : ∀ p ∈ s, p ≠ ⊤) : ∃ x : 𝔞, ∀ p ∈ s, x ∉ p := by
  have : Infinite F := .of_injective _ (Nat.cast_injective (R := F))
  have h₁ := Subspace.biUnion_ne_univ_of_top_notMem (s := hs.toFinset)
    fun h₀ => h ⊤ (hs.mem_toFinset.1 h₀) rfl
  obtain ⟨x, hx⟩ := (ne_univ_iff_exists_notMem _).1 h₁
  refine ⟨x, fun p hp hx' => hx ?_⟩
  simp only [mem_iUnion]
  exact ⟨p, hs.mem_toFinset.2 hp, hx'⟩

omit [CharZero F] in
/-- If `x` separates the weight `l` from all others, then the weight space of `l` is an eigenspace
of `ad x`. -/
theorem mem_wt_of_mem_eig (h𝔞 : IsMaxSplit 𝔞) {x : 𝔞} {l : Dual F 𝔞}
    (hgen : ∀ n, wt 𝔞 n ≠ ⊥ → n x = l x → n = l) {v : 𝔰} (hv : v ∈ eig (x : 𝔰) {l x}) :
    v ∈ wt 𝔞 l := by
  have h₁ : v ∈ wt 𝔞 l ⊔ ⨆ n, ⨆ (_ : n ≠ l), wt 𝔞 n := by
    rw [← iSup_split_single, h𝔞.iSup_wt]
    exact Submodule.mem_top
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 h₁
  have h₂ : b ∈ eig (x : 𝔰) ({l x}ᶜ : Set F) := by
    refine (iSup₂_le fun n hn => ?_ : _ ≤ eig (x : 𝔰) ({l x}ᶜ : Set F)) hb
    by_cases h₀ : wt 𝔞 n = ⊥
    · rw [h₀]
      exact bot_le
    · exact fun w hw => mem_eig_of_lie (fun h₃ => hn (hgen n h₀ h₃)) (hw x)
  have h₃ : b ∈ eig (x : 𝔰) {l x} := by
    have := sub_mem hv (mem_eig_singleton.2 (ha x))
    rwa [add_sub_cancel_left] at this
  rw [Submodule.disjoint_def.1 (disjoint_eig disjoint_compl_right) b h₃ h₂, add_zero]
  exact ha

variable [LieAlgebra.IsKilling F 𝔰]

/-- For every root there is an `sl₂`-triple with semisimple element in `𝔞`. -/
theorem exists_isSl2Triple_of_mem_wt (h𝔞 : IsMaxSplit 𝔞) {l : Dual F 𝔞} (hl : l ≠ 0) {X : 𝔰}
    (hX : X ∈ wt 𝔞 l) (hX0 : X ≠ 0) :
    ∃ (H : 𝔞) (Y : 𝔰), IsSl2Triple (H : 𝔰) X Y ∧ Y ∈ wt 𝔞 (-l) := by
  -- An element `x` of `𝔞` that separates the weights `0` and `-l` from all others.
  let s : Set (Submodule F 𝔞) := (fun n : Dual F 𝔞 => LinearMap.ker n) ''
    (({l} ∪ {n | wt 𝔞 n ≠ ⊥} ∪ (fun n => n + l) '' {n | wt 𝔞 n ≠ ⊥}) \ {0})
  have hs : s.Finite := (((finite_singleton l).union h𝔞.finite_wt).union
    (h𝔞.finite_wt.image _)).sdiff.image _
  obtain ⟨x, hx⟩ := exists_generic hs (by
    rintro _ ⟨n, ⟨-, hn⟩, rfl⟩ h₀
    exact hn (LinearMap.ker_eq_top.1 h₀))
  have hx' : ∀ n ∈ {l} ∪ {n | wt 𝔞 n ≠ ⊥} ∪ (fun n => n + l) '' {n | wt 𝔞 n ≠ ⊥}, n x = 0 →
      n = 0 := fun n hn hnx => by
    by_contra h₀
    exact hx _ ⟨n, ⟨hn, h₀⟩, rfl⟩ hnx
  have hlx : l x ≠ 0 := fun h₀ => hl (hx' l (.inl (.inl rfl)) h₀)
  obtain ⟨H, Y, t, hH, hY⟩ := exists_isSl2Triple_of_mem_eig (h𝔞.isSplit x x.2) hlx
    (mem_eig_singleton.2 (hX x)) hX0
  have hH' : H ∈ wt 𝔞 (0 : Dual F 𝔞) := mem_wt_of_mem_eig h𝔞 (x := x)
    (fun n hn hnx => hx' n (.inl (.inr hn)) (by simpa using hnx))
      (mem_eig_singleton.2 (by simpa using hH))
  have hH𝔞 : H ∈ 𝔞 := h𝔞.mem_of_lie_eq_zero H (isSplit_of_isSl2Triple t) fun y hy => by
    simpa using hH' ⟨y, hy⟩
  refine ⟨⟨H, hH𝔞⟩, Y, t, mem_wt_of_mem_eig h𝔞 (x := x) (fun n hn hnx => ?_) (by simpa using hY)⟩
  refine eq_neg_of_add_eq_zero_left (hx' (n + l) (.inr ⟨n, hn, rfl⟩) ?_)
  rw [LinearMap.add_apply, hnx, LinearMap.neg_apply, neg_add_cancel]

end Generic

/-! ### Walls -/

section Walls

variable {F 𝔰 : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [LieRing 𝔰]
  [LieAlgebra F 𝔰] [Module.Finite F 𝔰] {𝔞 : Submodule F 𝔰}

/-- For an `sl₂`-triple `(H, X, Y)` with `X` in the root space of `l`, the Killing form of `H` and
`x ∈ 𝔞` is `l x` times the Killing form of `X` and `Y`, which is positive. -/
theorem killingForm_apply_of_isSl2Triple [LieAlgebra.IsKilling F 𝔰] (h𝔞 : IsMaxSplit 𝔞)
    {l : Dual F 𝔞} {H : 𝔞} {X Y : 𝔰} (t : IsSl2Triple (H : 𝔰) X Y) (hX : X ∈ wt 𝔞 l)
    (hY : Y ∈ wt 𝔞 (-l)) :
    0 < killingForm F 𝔰 X Y ∧ ∀ x : 𝔞, killingForm F 𝔰 H x = l x * killingForm F 𝔰 X Y := by
  have h₁ : ∀ x : 𝔞, killingForm F 𝔰 H x = l x * killingForm F 𝔰 X Y := fun x => by
    rw [← t.lie_e_f, LieModule.traceForm_apply_lie_apply, ← lie_skew, hY x, LinearMap.neg_apply,
      neg_smul, neg_neg, map_smul, smul_eq_mul]
  refine ⟨?_, h₁⟩
  have h₂ := killingForm_self_pos (h𝔞.isSplit H H.2) t.h_ne_zero
  have h₃ : l H = 2 := by
    have h₄ : l H • X = (2 : F) • X := by
      rw [← hX H, t.lie_h_e_nsmul, two_nsmul, two_smul F X]
    exact smul_left_injective F t.e_ne_zero h₄
  rw [h₁, h₃] at h₂
  linarith

/-- For two roots `l` and `m` with the semisimple elements `H` and `H'`, the numbers `l H'` and
`m H` have the same sign. -/
theorem apply_neg_of_apply_neg [LieAlgebra.IsKilling F 𝔰] (h𝔞 : IsMaxSplit 𝔞)
    {l m : Dual F 𝔞} {H H' : 𝔞} {X Y X' Y' : 𝔰} (t : IsSl2Triple (H : 𝔰) X Y) (hX : X ∈ wt 𝔞 l)
    (hY : Y ∈ wt 𝔞 (-l)) (t' : IsSl2Triple (H' : 𝔰) X' Y') (hX' : X' ∈ wt 𝔞 m)
    (hY' : Y' ∈ wt 𝔞 (-m)) (h : m H < 0) : l H' < 0 := by
  obtain ⟨h₁, h₂⟩ := killingForm_apply_of_isSl2Triple h𝔞 t hX hY
  obtain ⟨h₃, h₄⟩ := killingForm_apply_of_isSl2Triple h𝔞 t' hX' hY'
  have h₅ : l H' * killingForm F 𝔰 X Y = m H * killingForm F 𝔰 X' Y' := by
    rw [← h₂, ← h₄, LieModule.traceForm_comm]
  by_contra h₆
  have h₇ := mul_nonneg (not_lt.1 h₆) h₁.le
  have h₈ := mul_neg_of_neg_of_pos h h₃
  linarith

/-- **The next wall.** Let `h` be an element of `𝔞` on which no root vanishes, and let `l` be a root
that is negative at `h`. Go from `h` in the direction of an element `H` with `l H = 2`. If this line
does not meet `0`, then the first point `x` on which a root vanishes is not `0`, all roots that are
positive at `h` are nonnegative at `x`, and one root `m` that is positive at `h` vanishes at `x` and
satisfies `m H < 0`. -/
theorem exists_wall (h𝔞 : IsMaxSplit 𝔞) {h H : 𝔞} {l : Dual F 𝔞} (hl : l h < 0)
    (hl' : wt 𝔞 (-l) ≠ ⊥) (hH : l H = 2) (hline : ∀ t : F, h ≠ t • H) :
    ∃ (m : Dual F 𝔞) (x : 𝔞), x ≠ 0 ∧ wt 𝔞 m ≠ ⊥ ∧ 0 < m h ∧ m x = 0 ∧ m H < 0 ∧
      ∀ n, wt 𝔞 n ≠ ⊥ → 0 < n h → 0 ≤ n x := by
  classical
  let S := h𝔞.finite_wt.toFinset.filter fun n => 0 < n h ∧ n H < 0
  have hS : ∀ n, n ∈ S ↔ wt 𝔞 n ≠ ⊥ ∧ 0 < n h ∧ n H < 0 := fun n => by simp [S]
  have hne : S.Nonempty := ⟨-l, (hS _).2 ⟨hl', by simpa using hl, by simp [hH]⟩⟩
  obtain ⟨m, hm, hmin⟩ := S.exists_min_image (fun n => n h / -n H) hne
  obtain ⟨hm₁, hm₂, hm₃⟩ := (hS m).1 hm
  have ht : 0 < m h / -m H := div_pos hm₂ (neg_pos.2 hm₃)
  refine ⟨m, h + (m h / -m H) • H, fun h₀ => ?_, hm₁, hm₂, ?_, hm₃, fun n hn hn' => ?_⟩
  · refine hline (-(m h / -m H)) ?_
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left h₀
  · rw [map_add, map_smul, smul_eq_mul, div_mul_eq_mul_div, div_neg, mul_div_assoc,
      div_self hm₃.ne, mul_one, add_neg_cancel]
  · rw [map_add, map_smul, smul_eq_mul]
    rcases le_or_gt 0 (n H) with h₁ | h₁
    · exact add_nonneg hn'.le (mul_nonneg ht.le h₁)
    · have h₂ := (le_div_iff₀ (neg_pos.2 h₁)).1 (hmin n ((hS n).2 ⟨hn, hn', h₁⟩))
      linarith

end Walls

end P0109.Noncompact
