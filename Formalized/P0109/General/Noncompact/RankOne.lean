module

public import Formalized.P0109.General.Noncompact.HigherRank
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.Algebra.Lie.Sl2.EigenspaceMap
import TauCeti.Algebra.Lie.Sl2.Spectrum

/-!
# Rank one

Let `𝔞` be a maximal split abelian subspace of the Lie algebra `𝔰` that has dimension one. Then
`𝔞` has an element `h` such that all eigenvalues of `ad h` lie in `{-2, -1, 0, 1, 2}`
(`exists_isRankOne`). Let `𝔰ᵏ` be the eigenspace for `k`. For every `X ≠ 0` in `𝔰¹` one has
`[𝔰⁰, X] = 𝔰¹`, and there is an element `w` that is a product of exponentials and maps `h` to `-h`.

On the big cell every automorphism `g` is of the form `η * exp (ad z₁) * exp (ad z₂)` with an
element `η` of the opposite parabolic subgroup and `zₖ ∈ 𝔰ᵏ` (`exists_mul_expAd_mul_expAd`).
-/

@[expose] public section

open Set Module
open scoped Pointwise

namespace P0109.Noncompact

variable {F 𝔰 : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [LieRing 𝔰]
  [LieAlgebra F 𝔰] [Module.Finite F 𝔰] {𝔞 : Submodule F 𝔰}

/-- The properties of the element `h` in rank one. -/
structure IsRankOne (h : 𝔰) : Prop where
  isSplit : IsSplit F h
  eigenvalue : ∀ c : F, eig h {c} ≠ ⊥ → c = -2 ∨ c = -1 ∨ c = 0 ∨ c = 1 ∨ c = 2
  exists_lie_eq : ∀ X ∈ eig h {(1 : F)}, X ≠ 0 → ∀ z ∈ eig h {(1 : F)},
    ∃ y ∈ eig h {(0 : F)}, ⁅y, X⁆ = z
  exists_ne_zero : ∃ X ∈ eig h {(1 : F)}, X ≠ 0 ∧ ∃ Y : 𝔰, weylElt F X Y h = -h

/-- Rank one: a split element with small eigenvalues. -/
theorem exists_isRankOne [LieAlgebra.IsKilling F 𝔰] (h𝔞 : IsMaxSplit 𝔞) {x : 𝔞} (hx0 : x ≠ 0)
    (hx : Submodule.span F {x} = ⊤) : ∃ h : 𝔰, IsRankOne (F := F) h := by
  have hx0' : (x : 𝔰) ≠ 0 := fun h₀ => hx0 (Subtype.ext h₀)
  have h𝔞x : ∀ y : 𝔞, ∃ u : F, u • x = y := fun y =>
    Submodule.mem_span_singleton.1 (hx ▸ Submodule.mem_top)
  -- An `sl₂`-triple for every eigenvector.
  have htri : ∀ (u : F), u ≠ 0 → ∀ (c : F), c ≠ 0 → ∀ X ∈ eig (u • (x : 𝔰)) {c}, X ≠ 0 →
      ∃ Y ∈ eig (u • (x : 𝔰)) {-c}, IsSl2Triple ((2 / c) • u • (x : 𝔰)) X Y := by
    intro u hu c hc X hX hX0
    obtain ⟨H, Y, t, hH, hY⟩ := exists_isSl2Triple_of_mem_eig ((h𝔞.isSplit x x.2).smul u) hc hX hX0
    rw [smul_lie, smul_eq_zero_iff_right hu] at hH
    have hH𝔞 : H ∈ 𝔞 := h𝔞.mem_of_lie_eq_zero H (isSplit_of_isSl2Triple t) fun y hy => by
      obtain ⟨v, hv⟩ := h𝔞x ⟨y, hy⟩
      have hv' : v • (x : 𝔰) = y := congrArg Subtype.val hv
      rw [← hv', smul_lie, hH, smul_zero]
    obtain ⟨v, hv⟩ := h𝔞x ⟨H, hH𝔞⟩
    have hv' : v • (x : 𝔰) = H := congrArg Subtype.val hv
    have h₁ : (v / u * c) • X = (2 : F) • X := by
      rw [two_smul F X, ← two_nsmul, ← t.lie_h_e_nsmul, ← hv', mul_smul,
        ← mem_eig_singleton.1 hX, smul_lie, smul_smul, div_mul_cancel₀ _ hu, smul_lie]
    have h₂ : v / u * c = 2 := smul_left_injective F hX0 h₁
    have h₃ : (2 / c) • u • (x : 𝔰) = H := by
      rw [← hv', smul_smul, ← h₂, mul_div_cancel_right₀ _ hc, div_mul_cancel₀ _ hu]
    exact ⟨Y, hY, h₃ ▸ t⟩
  have hneg : ∀ c : F, c ≠ 0 → eig (x : 𝔰) {c} ≠ ⊥ → eig (x : 𝔰) {-c} ≠ ⊥ := fun c hc h₀ => by
    obtain ⟨X, hX, hX0⟩ := (Submodule.ne_bot_iff _).1 h₀
    obtain ⟨Y, hY, t⟩ := htri 1 one_ne_zero c hc X (by rwa [one_smul]) hX0
    rw [one_smul] at hY
    exact (Submodule.ne_bot_iff _).2 ⟨Y, hY, t.f_ne_zero⟩
  -- The least positive eigenvalue.
  have hfin : {c : F | 0 < c ∧ eig (x : 𝔰) {c} ≠ ⊥}.Finite :=
    (finite_eigenvalues (F := F) (x : 𝔰)).subset fun c hc => hc.2
  have hne : {c : F | 0 < c ∧ eig (x : 𝔰) {c} ≠ ⊥}.Nonempty := by
    by_contra hcon
    have h₁ : ∀ c : F, c ≠ 0 → eig (x : 𝔰) {c} = ⊥ := fun c hc => by
      by_contra h₀
      rcases hc.lt_or_gt with h₂ | h₂
      · exact hcon ⟨-c, neg_pos.2 h₂, hneg c hc h₀⟩
      · exact hcon ⟨c, h₂, h₀⟩
    have h₂ : (⊤ : Submodule F 𝔰) ≤ eig (x : 𝔰) {(0 : F)} := by
      rw [← h𝔞.isSplit x x.2]
      exact eig_le_of_forall fun c _ hc => by
        by_contra h₀
        exact hc (h₁ c h₀)
    have h₃ : (x : 𝔰) ∈ LieAlgebra.center F 𝔰 := by
      rw [LieModule.mem_maxTrivSubmodule]
      intro v
      rw [← lie_skew, neg_eq_zero]
      simpa using mem_eig_singleton.1 (h₂ (Submodule.mem_top (x := v)))
    rw [LieAlgebra.center_eq_bot, LieSubmodule.mem_bot] at h₃
    exact hx0' h₃
  obtain ⟨c₀, ⟨hc₀, hc₀'⟩, hmin⟩ := exists_min_image _ id hfin hne
  let h : 𝔰 := c₀⁻¹ • (x : 𝔰)
  have hh : IsSplit F h := (h𝔞.isSplit x x.2).smul _
  have hu : c₀⁻¹ ≠ 0 := inv_ne_zero hc₀.ne'
  have heig : ∀ c : F, eig h {c} = eig (x : 𝔰) {c₀ * c} := fun c => by
    rw [eig_smul hu]
    congr 1
    ext d
    simp only [mem_singleton_iff, mem_ofPred_eq]
    rw [inv_mul_eq_iff_eq_mul₀ hc₀.ne']
  have h1 : eig h {(1 : F)} ≠ ⊥ := by rwa [heig, mul_one]
  -- All positive eigenvalues are `1` or `2`.
  have hpos : ∀ d : F, 0 < d → eig h {d} ≠ ⊥ → d = 1 ∨ d = 2 := by
    intro d hd hd'
    have h₁ : 1 ≤ d := by
      have h₂ : c₀ ≤ c₀ * d := hmin (c₀ * d) ⟨mul_pos hc₀ hd, by rwa [← heig]⟩
      exact le_of_mul_le_mul_left (by rwa [mul_one]) hc₀
    obtain ⟨X, hX, hX0⟩ := (Submodule.ne_bot_iff _).1 hd'
    obtain ⟨Y, -, t⟩ := htri _ hu d hd.ne' X hX hX0
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 h1
    obtain ⟨n, hn⟩ := TauCeti.exists_int_of_lie_h_eq_smul t (μ := 2 / d) (m := v)
      (by rw [smul_lie, mem_eig_singleton.1 hv, one_smul]) hv0
    have h₂ : 0 < 2 / d := div_pos two_pos hd
    have h₃ : 2 / d ≤ 2 := div_le_self two_pos.le h₁
    rw [hn] at h₂ h₃
    have h₄ : 0 < n := by exact_mod_cast h₂
    have h₅ : n ≤ 2 := by exact_mod_cast h₃
    have h₆ : (n : F) * d = 2 := by rw [← hn, div_mul_cancel₀ _ hd.ne']
    interval_cases n
    · right
      simpa using h₆
    · left
      simpa using h₆
  refine ⟨h, hh, fun c hc => ?_, fun X hX hX0 z hz => ?_, ?_⟩
  · rcases lt_trichotomy c 0 with h₁ | h₁ | h₁
    · have h₂ : eig h {-c} ≠ ⊥ := by
        rw [heig, mul_neg]
        exact hneg _ (mul_ne_zero hc₀.ne' h₁.ne) (by rwa [← heig])
      rcases hpos (-c) (neg_pos.2 h₁) h₂ with h₃ | h₃
      · right; left; linarith
      · left; linarith
    · exact .inr (.inr (.inl h₁))
    · rcases hpos c h₁ hc with h₃ | h₃
      · exact .inr (.inr (.inr (.inl h₃)))
      · exact .inr (.inr (.inr (.inr h₃)))
  · obtain ⟨Y, -, t⟩ := htri _ hu 1 one_ne_zero X hX hX0
    rw [div_one] at t
    have h₁ : z ∈ (LieAlgebra.ad F 𝔰 ((2 : F) • h)).eigenspace 2 := by
      rw [Module.End.mem_eigenspace_iff, LieAlgebra.ad_apply, smul_lie, mem_eig_singleton.1 hz,
        one_smul]
    rw [← t.map_ad_e_eigenspace_zero] at h₁
    obtain ⟨y, hy, hy'⟩ := h₁
    have hy₀ : ⁅(2 : F) • h, y⁆ = (0 : F) • y := Module.End.mem_eigenspace_iff.1 hy
    refine ⟨-y, neg_mem (mem_eig_singleton.2 ?_), by rw [neg_lie, lie_skew]; exact hy'⟩
    rwa [zero_smul, smul_lie, smul_eq_zero_iff_right two_ne_zero, ← zero_smul F y] at hy₀
  · obtain ⟨X, hX, hX0⟩ := (Submodule.ne_bot_iff _).1 h1
    obtain ⟨Y, -, t⟩ := htri _ hu 1 one_ne_zero X hX hX0
    rw [div_one] at t
    refine ⟨X, hX, hX0, Y, ?_⟩
    have h₁ := weylElt_apply_self (F := F) t
    rw [map_smul, ← smul_neg] at h₁
    exact smul_right_injective _ two_ne_zero h₁

/-! ### The group of the even part -/

omit [LinearOrder F] [IsStrictOrderedRing F] [Module.Finite F 𝔰] in
/-- An automorphism that fixes `h` preserves the eigenspaces of `ad h`. -/
theorem mem_stab_eig_of_apply_eq {h : 𝔰} {g : 𝔰 ≃ₗ⁅F⁆ 𝔰} (hg : g h = h) (I : Set F) :
    g ∈ stab (eig h I) := by
  refine fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · have h₁ := map_eig g.symm hx
    rwa [g.symm_apply_apply, (LieEquiv.symm_apply_eq g).2 hg.symm] at h₁
  · have h₁ := map_eig g hx
    rwa [hg] at h₁

omit [LinearOrder F] [IsStrictOrderedRing F] [Module.Finite F 𝔰] in
/-- An automorphism that maps `h` to `-h` maps the eigenspace of `ad h` for `c` to the one for
`-c`. -/
theorem apply_mem_eig_neg {h : 𝔰} {g : 𝔰 ≃ₗ⁅F⁆ 𝔰} (hg : g h = -h) {I : Set F} {x : 𝔰}
    (hx : x ∈ eig h I) : g x ∈ eig h {c | -c ∈ I} := by
  rw [← eig_neg, ← hg]
  exact map_eig g hx

/-- The group of all automorphisms that preserve the sum of the eigenspaces of `ad h` for the even
eigenvalues `-2`, `0`, `2`, and the sum for the odd eigenvalues `-1`, `1`. -/
def evenGroup (h : 𝔰) : Subgroup (𝔰 ≃ₗ⁅F⁆ 𝔰) :=
  stab (eig h ({-2, 0, 2} : Set F)) ⊓ stab (eig h ({-1, 1} : Set F))

namespace IsRankOne

variable {h : 𝔰} (hr : IsRankOne (F := F) h)

include hr

omit [Module.Finite F 𝔰] in
theorem eig_le {I J : Set F} (hIJ : ∀ c ∈ I, (c = -2 ∨ c = -1 ∨ c = 0 ∨ c = 1 ∨ c = 2) → c ∈ J) :
    eig h I ≤ eig h J := eig_le_of_forall fun c hc h₀ => hIJ c hc (hr.eigenvalue c h₀)

omit [Module.Finite F 𝔰] in
/-- The exponentials of eigenvectors for the eigenvalues `2` and `-2` lie in the group of the even
part. -/
theorem expAd_mem_evenGroup {c : F} (hc : c = 2 ∨ c = -2) {z : 𝔰} (hz : z ∈ eig h {c}) :
    expAd F z ∈ evenGroup (F := F) h := by
  constructor
  · refine expAd_mem_stab fun y hy => hr.eig_le (J := {-2, 0, 2}) (fun d hd hd' => ?_)
      (lie_mem_eig hz hy (K := {d | ∃ b ∈ ({-2, 0, 2} : Set F), c + b = d}) ?_)
    · obtain ⟨b, hb, rfl⟩ := hd
      simp only [mem_insert_iff, mem_singleton_iff] at hb ⊢
      rcases hc with rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        first | (norm_num; done) | (exfalso; norm_num at hd')
    · intro a ha b hb
      exact ⟨b, hb, by rw [mem_singleton_iff.1 ha]⟩
  · refine expAd_mem_stab fun y hy => hr.eig_le (J := {-1, 1}) (fun d hd hd' => ?_)
      (lie_mem_eig hz hy (K := {d | ∃ b ∈ ({-1, 1} : Set F), c + b = d}) ?_)
    · obtain ⟨b, hb, rfl⟩ := hd
      simp only [mem_insert_iff, mem_singleton_iff] at hb ⊢
      rcases hc with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | (norm_num; done) | (exfalso; norm_num at hd')
    · intro a ha b hb
      exact ⟨b, hb, by rw [mem_singleton_iff.1 ha]⟩

/-- **The big cell in rank one.** If `g⁻¹` maps the subalgebra `eig h (Iic 0)` to a subspace that
meets `eig h (Ioi 0)` trivially, then `g = η * exp (ad z₁) * exp (ad z₂)` with an element `η` of the
parabolic subgroup `stab (eig h (Iic 0))` and eigenvectors `z₁`, `z₂` for the eigenvalues `1`
and `2`. -/
theorem exists_mul_expAd_mul_expAd {g : 𝔰 ≃ₗ⁅F⁆ 𝔰}
    (hg : ∀ x ∈ eig h (Iic (0 : F)), g⁻¹ x ∈ eig h (Ioi (0 : F)) → x = 0) :
    ∃ η ∈ stab (eig h (Iic (0 : F))), ∃ z₁ ∈ eig h {(1 : F)}, ∃ z₂ ∈ eig h {(2 : F)},
      g = η * expAd F z₁ * expAd F z₂ := by
  -- We apply the results on the big cell to the element `-h`.
  have hneg : ∀ I : Set F, eig (-h) I = eig h {c | -c ∈ I} := fun I => eig_neg
  have hIci : eig (-h) (Ici (0 : F)) = eig h (Iic (0 : F)) := by
    rw [hneg]
    congr 1
    ext c
    simp
  have hIio : eig (-h) (Iio (0 : F)) = eig h (Ioi (0 : F)) := by
    rw [hneg]
    congr 1
    ext c
    simp
  have hsing : ∀ c : F, eig (-h) {-c} = eig h {c} := fun c => by
    rw [hneg]
    congr 1
    ext d
    simp
  have hg' : ∀ x ∈ eig (-h) (Ici (0 : F)), g⁻¹ x ∈ eig (-h) (Iio (0 : F)) → x = 0 := by
    rw [hIci, hIio]
    exact hg
  obtain ⟨b, hb, hb'⟩ := exists_apply_sub_mem_eig hr.isSplit.neg hg'
  -- The first step of the elimination.
  have h₁ : g⁻¹ b - -h ∈ eig (-h) ({(-1 : F)} ∪ Iio (-1)) := by
    rw [hneg] at hb' ⊢
    refine hr.eig_le (fun c hc hc' => ?_) hb'
    have hc₀ : -c < 0 := hc
    rcases hc' with rfl | rfl | rfl | rfl | rfl
    · norm_num at hc₀
    · norm_num at hc₀
    · norm_num at hc₀
    · exact .inl rfl
    · exact .inr (by norm_num : (-2 : F) < -1)
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 (eig_union (F := F) (h := -h) ▸ h₁)
  have h₂ := expAd_sub_mem_eig (by norm_num : (-1 : F) < 0) hu hv
  rw [huv, add_sub_cancel] at h₂
  -- The second step.
  have h₃ : expAd F ((-1 : F)⁻¹ • u) (g⁻¹ b) - -h ∈ eig (-h) {(-2 : F)} := by
    rw [hneg] at h₂ ⊢
    refine hr.eig_le (fun c hc hc' => ?_) h₂
    have hc₀ : -c < -1 := hc
    rcases hc' with rfl | rfl | rfl | rfl | rfl
    · norm_num at hc₀
    · norm_num at hc₀
    · norm_num at hc₀
    · norm_num at hc₀
    · rfl
  have h₄ := expAd_sub_mem_eig (by norm_num : (-2 : F) < 0) h₃ (zero_mem _)
  rw [add_zero, add_sub_cancel] at h₄
  have h₅ : expAd F ((-2 : F)⁻¹ • (expAd F ((-1 : F)⁻¹ • u) (g⁻¹ b) - -h))
      (expAd F ((-1 : F)⁻¹ • u) (g⁻¹ b)) = -h := by
    rw [hneg] at h₄
    have h₆ := hr.eig_le (J := ∅) (fun c hc hc' => ?_) h₄
    · rwa [eig_empty, Submodule.mem_bot, sub_eq_zero] at h₆
    · have hc₀ : -c < -2 := hc
      rcases hc' with rfl | rfl | rfl | rfl | rfl <;> norm_num at hc₀
  set z₁ := (-1 : F)⁻¹ • u
  set z₂ := (-2 : F)⁻¹ • (expAd F z₁ (g⁻¹ b) - -h)
  have hz₁ : z₁ ∈ eig h {(1 : F)} := by
    rw [← hsing]
    exact Submodule.smul_mem _ _ hu
  have hz₂ : z₂ ∈ eig h {(2 : F)} := by
    rw [← hsing]
    exact Submodule.smul_mem _ _ h₃
  have hz₁' := isNilpotent_ad_of_mem_eig (one_ne_zero (α := F)) hz₁
  have hz₂' := isNilpotent_ad_of_mem_eig (two_ne_zero (α := F)) hz₂
  -- The two factors commute.
  have hz : ⁅z₁, z₂⁆ = 0 := by
    have h₆ : ⁅z₁, z₂⁆ ∈ eig h (∅ : Set F) := hr.eig_le (fun c hc hc' => by
      have hc₀ : c = 3 := hc
      rw [hc₀] at hc'
      norm_num at hc') (lie_mem_eig (K := {(3 : F)}) hz₁ hz₂ (by
        rintro a rfl b rfl
        norm_num))
    rwa [eig_empty, Submodule.mem_bot] at h₆
  have hcomm : expAd F z₂ * expAd F z₁ = expAd F z₁ * expAd F z₂ := by
    rw [← expAd_add hz₁' hz₂' hz, ← expAd_add hz₂' hz₁' (by rw [← lie_skew, hz, neg_zero]),
      add_comm]
  have hm : expAd F z₂ * expAd F z₁ ∈ stab (eig (-h) (Iio (0 : F))) := by
    refine mul_mem (expAd_mem_stab_Iio (d := -2) (by norm_num) ?_)
      (expAd_mem_stab_Iio (d := -1) (by norm_num) ?_)
    · rwa [hsing]
    · rwa [hsing]
  have h₇ := mul_mem_stab_of_apply_eq hr.isSplit.neg hg' hm hb (by rw [mul_apply_eq_comp, h₅])
  rw [hIci] at h₇
  refine ⟨_, inv_mem h₇, z₁, hz₁, z₂, hz₂, ?_⟩
  rw [mul_assoc, ← hcomm, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]

/-- In rank one all exponentials of eigenvectors of `ad h` with eigenvalues `≠ 0` are products of
three elements of the parabolic subgroup `stab (eig h (Ici 0))` and of the group `evenGroup h`. -/
theorem expAd_mem_pow {S : Subgroup (𝔰 ≃ₗ⁅F⁆ 𝔰)} (hS : ∀ x, expAd F x ∈ S) {c : F} (hc : c ≠ 0)
    {z : 𝔰} (hz : z ∈ eig h {c}) :
    expAd F z ∈ {g | g ∈ S ∧ (g ∈ stab (eig h (Ici (0 : F))) ∨ g ∈ evenGroup (F := F) h)} ^ 3 := by
  set 𝒦 : Set (𝔰 ≃ₗ⁅F⁆ 𝔰) :=
    {g | g ∈ S ∧ (g ∈ stab (eig h (Ici (0 : F))) ∨ g ∈ evenGroup (F := F) h)}
  have h1 : (1 : 𝔰 ≃ₗ⁅F⁆ 𝔰) ∈ 𝒦 := ⟨one_mem _, .inl (one_mem _)⟩
  -- Exponentials of eigenvectors with positive eigenvalues.
  have hpos : ∀ {c : F} {z : 𝔰}, 0 < c → z ∈ eig h {c} → expAd F z ∈ 𝒦 := fun {c z} hc hz =>
    ⟨hS z, .inl (expAd_mem_stab fun x hx => lie_mem_eig hz hx fun a ha b hb => by
      rw [mem_singleton_iff.1 ha]
      exact add_nonneg hc.le hb)⟩
  rcases hc.lt_or_gt with hc | hc
  swap
  · exact pow_subset_pow_right h1 (by norm_num : 1 ≤ 3) (by rw [pow_one]; exact hpos hc hz)
  obtain ⟨X, -, -, Y, hw⟩ := hr.exists_ne_zero
  set w := weylElt F X Y
  have hwS : w ∈ S := mul_mem (mul_mem (hS _) (hS _)) (hS _)
  have hwK : w ∈ evenGroup (F := F) h := by
    refine ⟨mem_stab_of_forall_mem fun x hx => ?_, mem_stab_of_forall_mem fun x hx => ?_⟩
    · refine eig_mono (fun c hc => ?_) (apply_mem_eig_neg hw hx)
      rcases (hc : -c ∈ ({-2, 0, 2} : Set F)) with h₀ | h₀ | h₀
      · exact .inr (.inr (neg_injective h₀))
      · exact .inr (.inl (neg_eq_zero.1 h₀))
      · exact .inl (by rw [← h₀, neg_neg])
    · refine eig_mono (fun c hc => ?_) (apply_mem_eig_neg hw hx)
      rcases (hc : -c ∈ ({-1, 1} : Set F)) with h₀ | h₀
      · exact .inr (neg_injective h₀)
      · exact .inl (by rw [← mem_singleton_iff.1 h₀, neg_neg])
  have h₁ : expAd F z = w⁻¹ * expAd F (w z) * w := by
    rw [mul_assoc, ← mul_expAd, inv_mul_cancel_left]
  have h₂ : w z ∈ eig h {-c} := eig_mono (fun d hd => by
    rw [mem_singleton_iff, ← mem_singleton_iff.1 hd, neg_neg]) (apply_mem_eig_neg hw hz)
  rw [h₁, pow_succ, pow_two]
  exact mul_mem_mul (mul_mem_mul ⟨inv_mem hwS, .inr (inv_mem hwK)⟩ (hpos (neg_pos.2 hc) h₂))
    ⟨hwS, .inr hwK⟩

omit [Module.Finite F 𝔰] in
/-- The projection to the sum of the eigenspaces for the even eigenvalues. -/
theorem exists_projection : ∃ E : 𝔰 →ₗ[F] 𝔰, (∀ v ∈ eig h ({-2, 0, 2} : Set F), E v = v) ∧
    ∀ v ∈ eig h ({-1, 1} : Set F), E v = 0 := by
  have hdisj : Disjoint (eig h ({-2, 0, 2} : Set F)) (eig h ({-1, 1} : Set F)) := by
    refine disjoint_eig (Set.disjoint_left.2 fun c hc hc' => ?_)
    rcases hc with rfl | rfl | rfl <;> rcases hc' with h₀ | h₀ <;> norm_num at h₀
  have hcompl : IsCompl (eig h ({-2, 0, 2} : Set F)) (eig h ({-1, 1} : Set F)) := by
    refine ⟨hdisj, codisjoint_iff.2 (top_unique ?_)⟩
    rw [← hr.isSplit, ← eig_union]
    refine hr.eig_le fun c _ hc => ?_
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp
  refine ⟨LinearMap.ofIsCompl hcompl (eig h ({-2, 0, 2} : Set F)).subtype 0, fun v hv => ?_,
    fun v hv => ?_⟩
  · exact LinearMap.ofIsCompl_apply_left hcompl ⟨v, hv⟩
  · exact LinearMap.ofIsCompl_apply_right hcompl ⟨v, hv⟩

variable {E : 𝔰 →ₗ[F] 𝔰} (hE : ∀ v ∈ eig h ({-2, 0, 2} : Set F), E v = v)
  (hE' : ∀ v ∈ eig h ({-1, 1} : Set F), E v = 0)

include hE hE'

omit [Module.Finite F 𝔰] in
/-- If the factor `exp (ad z₁)` is missing in the decomposition of `g`, then `g E g⁻¹ h` lies in
`eig h (Iic 0)`, where `E` is the projection to the even part. -/
theorem apply_projection_mem {η g : 𝔰 ≃ₗ⁅F⁆ 𝔰} (hη : η ∈ stab (eig h (Iic (0 : F)))) {z : 𝔰}
    (hz : z ∈ eig h {(2 : F)}) (hg : g = η * expAd F z) :
    g (E (g⁻¹ h)) ∈ eig h (Iic (0 : F)) := by
  have hn := hr.expAd_mem_evenGroup (.inl rfl) hz
  set n := expAd F z
  have htop : ∀ v : 𝔰, v ∈ eig h (univ : Set F) := fun v => hr.isSplit ▸ Submodule.mem_top
  -- The projection commutes with `n`.
  have hcomm : ∀ v, E (n v) = n (E v) := fun v => by
    have hv := htop v
    induction hv using eig_induction with
    | zero => simp
    | add v w _ _ hv hw => rw [map_add, map_add, hv, hw, map_add, map_add]
    | hom c _ v hv =>
      by_cases hv0 : v = 0
      · simp [hv0]
      have hc : eig h {c} ≠ ⊥ := (Submodule.ne_bot_iff _).2 ⟨v, mem_eig_singleton.2 hv, hv0⟩
      by_cases h₁ : c ∈ ({-2, 0, 2} : Set F)
      · have h₂ := mem_eig_of_lie h₁ hv
        rw [hE _ h₂, hE _ ((hn.1 v).2 h₂)]
      · have h₂ : v ∈ eig h ({-1, 1} : Set F) := by
          refine mem_eig_of_lie ?_ hv
          rcases hr.eigenvalue c hc with rfl | rfl | rfl | rfl | rfl <;> simp at h₁ ⊢
        rw [hE' _ h₂, hE' _ ((hn.2 v).2 h₂), map_zero]
  -- The projection preserves `eig h (Iic 0)`.
  have hpres : ∀ v ∈ eig h (Iic (0 : F)), E v ∈ eig h (Iic (0 : F)) := fun v hv => by
    induction hv using eig_induction with
    | zero => simp
    | add v w _ _ hv hw => rw [map_add]; exact add_mem hv hw
    | hom c hc' v hv =>
      by_cases hv0 : v = 0
      · simp [hv0]
      have hc : eig h {c} ≠ ⊥ := (Submodule.ne_bot_iff _).2 ⟨v, mem_eig_singleton.2 hv, hv0⟩
      by_cases h₁ : c ∈ ({-2, 0, 2} : Set F)
      · rw [hE _ (mem_eig_of_lie h₁ hv)]
        exact mem_eig_of_lie hc' hv
      · have h₂ : v ∈ eig h ({-1, 1} : Set F) := by
          refine mem_eig_of_lie ?_ hv
          rcases hr.eigenvalue c hc with rfl | rfl | rfl | rfl | rfl <;> simp at h₁ ⊢
        rw [hE' _ h₂]
        exact zero_mem _
  have h₁ : g⁻¹ h = n⁻¹ (η⁻¹ h) := by rw [hg, mul_inv_rev, mul_apply_eq_comp]
  have h₂ : n (E (n⁻¹ (η⁻¹ h))) = E (η⁻¹ h) := by
    rw [← hcomm, LieEquiv.coe_inv n, n.apply_symm_apply]
  rw [h₁, hg, mul_apply_eq_comp, h₂, hη]
  refine hpres _ (((inv_mem hη) h).2 ?_)
  exact self_mem_eig (mem_Iic.2 le_rfl)

omit hr in
/-- For `g = exp (ad X)` with an eigenvector `X ≠ 0` for the eigenvalue `1`, the element `g E g⁻¹ h`
does not lie in `eig h (Iic 0)`. -/
theorem apply_projection_notMem {X : 𝔰} (hX : X ∈ eig h {(1 : F)}) (hX0 : X ≠ 0) :
    expAd F X (E ((expAd F X)⁻¹ h)) ∉ eig h (Iic (0 : F)) := by
  have hX' : ⁅h, X⁆ = X := by rw [mem_eig_singleton.1 hX, one_smul]
  have hnil := isNilpotent_ad_of_mem_eig (one_ne_zero (α := F)) hX
  have hnil' := isNilpotent_ad_of_mem_eig (one_ne_zero (α := F)) (neg_mem hX)
  have h₁ : (expAd F X)⁻¹ h = h + X := by
    have h₂ : ⁅-X, h⁆ = X := by rw [neg_lie, lie_skew, hX']
    rw [← expAd_neg, expAd_apply_of_lie_lie_eq_zero hnil' (by rw [h₂]; simp), h₂]
  have h₂ : expAd F X h = h - X := by
    have h₃ : ⁅X, h⁆ = -X := by rw [← lie_skew, hX']
    rw [expAd_apply_of_lie_lie_eq_zero hnil (by rw [h₃]; simp), h₃, sub_eq_add_neg]
  rw [h₁, map_add, hE _ (self_mem_eig (by simp)), hE' _ (eig_mono (by simp) hX), add_zero, h₂]
  intro h₃
  have h₄ : X ∈ eig h (Iic (0 : F)) := by
    have := sub_mem (self_mem_eig (h := h) (I := Iic (0 : F)) (mem_Iic.2 le_rfl)) h₃
    rwa [sub_sub_cancel] at this
  refine hX0 (Submodule.disjoint_def.1 (disjoint_eig (Set.disjoint_left.2 fun c hc hc' => ?_)) X
    h₄ hX)
  rw [mem_singleton_iff.1 hc'] at hc
  exact absurd hc (not_le.2 one_pos)

end IsRankOne

end P0109.Noncompact
