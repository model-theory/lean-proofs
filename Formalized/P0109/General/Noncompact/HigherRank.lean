module

public import Formalized.P0109.General.Noncompact.Parabolic
public import Formalized.P0109.General.Noncompact.Reflection
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Tactic.Linarith

/-!
# Generation by parabolic subgroups in rank at least two

Let `𝔞` be a maximal split abelian subspace of the Lie algebra `𝔰` of dimension at least two. We
choose a generic element `h` of `𝔞` and finitely many elements `x ≠ 0` of the closed chamber of `h`,
one on a wall for every root that is negative at `h`. The parabolic subgroups `stab (eig x (Ici 0))`
contain all exponentials of eigenvectors of `ad h` with positive eigenvalues. We show that the
exponentials of the eigenvectors with negative eigenvalues are products of a bounded number of
elements of these parabolic subgroups (`exists_parabolics`).

For the proof let `l` be a root that is negative at `h`, let `H` be its semisimple element, and let
`x` be the first point on the way from `h` in the direction `H` on which a root `m` vanishes. The
reflection for `m` lies in the parabolic subgroup of `x`, and it maps `l` to a root whose value at
`h` is larger.
-/

@[expose] public section

open Set Module
open scoped Pointwise

namespace P0109.Noncompact

variable {F 𝔰 : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [LieRing 𝔰]
  [LieAlgebra F 𝔰] [Module.Finite F 𝔰] {𝔞 : Submodule F 𝔰}

omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- Every eigenvalue of an element of `𝔞` is the value of a weight. -/
theorem exists_weight_of_mem_eig (h𝔞 : IsMaxSplit 𝔞) {x : 𝔞} {c : F} {v : 𝔰}
    (hv : v ∈ eig (x : 𝔰) {c}) (hv0 : v ≠ 0) : ∃ n, wt 𝔞 n ≠ ⊥ ∧ n x = c := by
  by_contra hcon
  push Not at hcon
  have h₁ : (⊤ : Submodule F 𝔰) ≤ eig (x : 𝔰) ({c}ᶜ : Set F) := by
    rw [← h𝔞.iSup_wt]
    refine iSup_le fun n => ?_
    by_cases h₀ : wt 𝔞 n = ⊥
    · rw [h₀]
      exact bot_le
    · exact fun w hw => mem_eig_of_lie (hcon n h₀) (hw x)
  exact hv0 (Submodule.disjoint_def.1 (disjoint_eig disjoint_compl_right) v hv
    (h₁ Submodule.mem_top))

/-- The reflection for the root `m` maps the weight space of `l` to the weight space of
`l - l H • m`. -/
theorem weylElt_mem_wt {l m : Dual F 𝔞} {H : 𝔞} {X Y : 𝔰} (t : IsSl2Triple (H : 𝔰) X Y)
    (hX : X ∈ wt 𝔞 m) (hY : Y ∈ wt 𝔞 (-m)) {z : 𝔰} (hz : z ∈ wt 𝔞 l) :
    weylElt F X Y z ∈ wt 𝔞 (l - l H • m) := by
  intro y
  have h₁ : ∀ y : 𝔞, weylElt F X Y y = ((y - m y • H : 𝔞) : 𝔰) := fun y => by
    rw [weylElt_apply t (hX y) (by simpa using hY y)]
    simp
  have h₂ : (y : 𝔰) = weylElt F X Y ((y - m y • H : 𝔞) : 𝔰) := by
    have h₃ : m H = 2 := by
      have h₄ : m H • X = (2 : F) • X := by
        rw [← hX H, t.lie_h_e_nsmul, two_nsmul, two_smul F X]
      exact smul_left_injective F t.e_ne_zero h₄
    rw [h₁]
    congr 1
    simp only [map_sub, map_smul, smul_eq_mul, h₃]
    module
  nth_rewrite 1 [h₂]
  rw [← LieEquiv.map_lie, hz, map_smul]
  congr 1
  simp [mul_comm]

omit [Module.Finite F 𝔰] in
/-- The exponentials of weight vectors, for weights that are nonnegative at `x`, lie in the
parabolic subgroup of `x`. -/
theorem expAd_mem_stab_of_mem_wt {n : Dual F 𝔞} {x : 𝔞}
    (hn : 0 ≤ n x) {z : 𝔰} (hz : z ∈ wt 𝔞 n) :
    expAd F z ∈ stab (eig (x : 𝔰) (Ici (0 : F))) :=
  expAd_mem_stab fun _ hy => lie_mem_eig (I := {n x}) (mem_eig_singleton.2 (hz x)) hy
    fun a ha b hb => by
      rw [mem_singleton_iff.1 ha]
      exact add_nonneg hn hb

/-- **Generation by parabolic subgroups.** Let `𝔞` be a maximal split abelian subspace that is not
spanned by one element, and let `S` be a group of automorphisms that contains all exponentials. Then
there are a split element `h ≠ 0` and a finite set `s` of split elements `x ≠ 0`, with `h ∈ s`, such
that the parabolic subgroups of all `x ∈ s` contain the exponentials of the eigenvectors of `ad h`
with positive eigenvalues, and such that the exponentials of all eigenvectors of `ad h` with
eigenvalues `≠ 0` are products of `N` elements of these parabolic subgroups, for some number `N`. -/
theorem exists_parabolics [LieAlgebra.IsKilling F 𝔰] (h𝔞 : IsMaxSplit 𝔞)
    (hrank : ∀ x : 𝔞, Submodule.span F {x} ≠ ⊤) (S : Subgroup (𝔰 ≃ₗ⁅F⁆ 𝔰))
    (hS : ∀ x, expAd F x ∈ S) :
    ∃ (h : 𝔰) (s : Set 𝔰), s.Finite ∧ h ∈ s ∧ (∀ x ∈ s, x ≠ 0 ∧ IsSplit F x) ∧
      (∀ x ∈ s, ∀ c : F, 0 < c → ∀ z ∈ eig h {c}, expAd F z ∈ stab (eig x (Ici (0 : F)))) ∧
      ∃ N : ℕ, ∀ c : F, c ≠ 0 → ∀ z ∈ eig h {c},
        expAd F z ∈ {g | g ∈ S ∧ ∃ x ∈ s, g ∈ stab (eig x (Ici (0 : F)))} ^ N := by
  classical
  let R : Set (Dual F 𝔞) := {l | wt 𝔞 l ≠ ⊥ ∧ l ≠ 0}
  have hR : R.Finite := h𝔞.finite_wt.subset fun l hl => hl.1
  -- An `sl₂`-triple for every root.
  have htri : ∀ l ∈ R, ∃ (H : 𝔞) (X Y : 𝔰), IsSl2Triple (H : 𝔰) X Y ∧ X ∈ wt 𝔞 l ∧
      Y ∈ wt 𝔞 (-l) := fun l hl => by
    obtain ⟨X, hX, hX0⟩ := (Submodule.ne_bot_iff _).1 hl.1
    obtain ⟨H, Y, t, hY⟩ := exists_isSl2Triple_of_mem_wt h𝔞 hl.2 hX hX0
    exact ⟨H, X, Y, t, hX, hY⟩
  choose! H X Y t hX hY using htri
  have hneg : ∀ l ∈ R, wt 𝔞 (-l) ≠ ⊥ := fun l hl => (Submodule.ne_bot_iff _).2
    ⟨Y l, hY l hl, (t l hl).f_ne_zero⟩
  have hH2 : ∀ l ∈ R, l (H l) = 2 := fun l hl => by
    have h₁ : l (H l) • X l = (2 : F) • X l := by
      rw [← hX l hl (H l), (t l hl).lie_h_e_nsmul, two_nsmul, two_smul F (X l)]
    exact smul_left_injective F (t l hl).e_ne_zero h₁
  -- A generic element of `𝔞`.
  let P : Set (Submodule F 𝔞) := (fun l : Dual F 𝔞 => LinearMap.ker l) '' R ∪
    (fun p : Dual F 𝔞 × Dual F 𝔞 => LinearMap.ker (p.1 - p.2)) ''
      ({p | (wt 𝔞 p.1 ≠ ⊥ ∧ wt 𝔞 p.2 ≠ ⊥) ∧ p.1 ≠ p.2}) ∪
    (fun l => Submodule.span F {H l}) '' insert 0 R
  have hpairs : {p : Dual F 𝔞 × Dual F 𝔞 | (wt 𝔞 p.1 ≠ ⊥ ∧ wt 𝔞 p.2 ≠ ⊥) ∧ p.1 ≠ p.2}.Finite :=
    (h𝔞.finite_wt.prod h𝔞.finite_wt).subset fun p hp => hp.1
  have hP : P.Finite := ((hR.image _).union (hpairs.image _)).union ((hR.insert 0).image _)
  obtain ⟨h, hh⟩ := exists_generic hP (by
    rintro _ ((⟨l, hl, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨l, hl, rfl⟩)
    · exact fun h₀ => hl.2 (LinearMap.ker_eq_top.1 h₀)
    · exact fun h₀ => hp.2 (sub_eq_zero.1 (LinearMap.ker_eq_top.1 h₀))
    · exact hrank _)
  have hh₁ : ∀ l ∈ R, l h ≠ 0 := fun l hl h₀ => hh _ (.inl (.inl ⟨l, hl, rfl⟩)) h₀
  have hh₂ : ∀ l m, wt 𝔞 l ≠ ⊥ → wt 𝔞 m ≠ ⊥ → l h = m h → l = m := fun l m hl hm hlm => by
    by_contra h₀
    refine hh _ (.inl (.inr ⟨(l, m), ⟨⟨hl, hm⟩, h₀⟩, rfl⟩)) ?_
    rw [LinearMap.mem_ker, LinearMap.sub_apply, hlm, sub_self]
  have hh₃ : ∀ l ∈ insert 0 R, ∀ u : F, h ≠ u • H l := fun l hl u h₀ =>
    hh _ (.inr ⟨l, hl, rfl⟩) (Submodule.mem_span_singleton.2 ⟨u, h₀.symm⟩)
  have heig : ∀ {c : F} {z : 𝔰}, z ∈ eig (h : 𝔰) {c} → z ≠ 0 → ∃ n, wt 𝔞 n ≠ ⊥ ∧ n h = c ∧
      z ∈ wt 𝔞 n := fun {c z} hz hz0 => by
    obtain ⟨n, hn, rfl⟩ := exists_weight_of_mem_eig h𝔞 hz hz0
    exact ⟨n, hn, rfl, mem_wt_of_mem_eig h𝔞 (fun m hm hmn => hh₂ m n hm hn hmn) hz⟩
  -- The walls.
  have hwall := fun l (hl : l ∈ R ∧ l h < 0) => exists_wall h𝔞 hl.2 (hneg l hl.1) (hH2 l hl.1)
    (hh₃ l (.inr hl.1))
  choose! m x hx0 hm hmh hmx hmH hpos using hwall
  let s : Set 𝔰 := insert (h : 𝔰) ((fun l => (x l : 𝔰)) '' {l | l ∈ R ∧ l h < 0})
  have hneg' : {l | l ∈ R ∧ l h < 0}.Finite := Finite.subset hR fun l hl => hl.1
  have hs : s.Finite := (hneg'.image _).insert _
  have hh0 : (h : 𝔰) ≠ 0 := fun h₀ => hh₃ 0 (.inl rfl) 0 (Subtype.ext (by simpa using h₀))
  refine ⟨h, s, hs, mem_insert _ _, ?_, ?_, ?_⟩
  · rintro _ (rfl | ⟨l, hl, rfl⟩)
    · exact ⟨hh0, h𝔞.isSplit h h.2⟩
    · exact ⟨fun h₀ => hx0 l hl (Subtype.ext h₀), h𝔞.isSplit _ (x l).2⟩
  · intro x' hx' c hc z hz
    by_cases hz0 : z = 0
    · rw [hz0, expAd_zero]
      exact one_mem _
    obtain ⟨n, hn, rfl, hzn⟩ := heig hz hz0
    rcases hx' with rfl | ⟨l, hl, rfl⟩
    · exact expAd_mem_stab_of_mem_wt hc.le hzn
    · exact expAd_mem_stab_of_mem_wt (hpos l hl n hn hc) hzn
  · set 𝒦 : Set (𝔰 ≃ₗ⁅F⁆ 𝔰) := {g | g ∈ S ∧ ∃ x ∈ s, g ∈ stab (eig x (Ici (0 : F)))}
    have h1 : (1 : 𝔰 ≃ₗ⁅F⁆ 𝔰) ∈ 𝒦 := ⟨one_mem _, h, mem_insert _ _, one_mem _⟩
    have key : ∀ l ∈ R, ∃ N : ℕ, ∀ z ∈ wt 𝔞 l, expAd F z ∈ 𝒦 ^ N := by
      intro l hl
      induction hk : (hR.toFinset.filter fun n => l h < n h).card using Nat.strong_induction_on
        generalizing l with
      | _ k ih =>
        rcases (hh₁ l hl).lt_or_gt with h₁ | h₁
        swap
        · refine ⟨1, fun z hz => ?_⟩
          rw [pow_one]
          exact ⟨hS _, h, mem_insert _ _, expAd_mem_stab_of_mem_wt h₁.le hz⟩
        have hl' : l ∈ R ∧ l h < 0 := ⟨hl, h₁⟩
        have hmR : m l ∈ R := ⟨hm l hl', fun h₀ => by
          have := hmh l hl'
          rw [h₀] at this
          exact lt_irrefl _ this⟩
        have hlH : l (H (m l)) < 0 := apply_neg_of_apply_neg h𝔞 (t l hl) (hX l hl) (hY l hl)
          (t _ hmR) (hX _ hmR) (hY _ hmR) (hmH l hl')
        -- The reflection and the new root.
        let w := weylElt F (X (m l)) (Y (m l))
        let l' := l - l (H (m l)) • m l
        have hwz : ∀ z ∈ wt 𝔞 l, w z ∈ wt 𝔞 l' := fun z hz =>
          weylElt_mem_wt (t _ hmR) (hX _ hmR) (hY _ hmR) hz
        have hl'R : l' ∈ R := by
          constructor
          · obtain ⟨z, hz, hz0⟩ := (Submodule.ne_bot_iff _).1 hl.1
            refine (Submodule.ne_bot_iff _).2 ⟨w z, hwz z hz, fun h₀ => hz0 ?_⟩
            exact w.injective (h₀.trans (map_zero w).symm)
          · intro h₀
            have h₂ := LinearMap.congr_fun h₀ (H (m l))
            simp only [l', LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hH2 _ hmR,
              LinearMap.zero_apply] at h₂
            linarith
        have hl'h : l h < l' h := by
          have h₂ := mul_neg_of_neg_of_pos hlH (hmh l hl')
          simp only [l', LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
          linarith
        have hcard : (hR.toFinset.filter fun n => l' h < n h).card < k := by
          rw [← hk]
          refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun n hn => ?_).2 ⟨l', ?_, ?_⟩)
          · rw [Finset.mem_filter] at hn ⊢
            exact ⟨hn.1, hl'h.trans hn.2⟩
          · rw [Finset.mem_filter, hR.mem_toFinset]
            exact ⟨hl'R, hl'h⟩
          · rw [Finset.mem_filter]
            exact fun h₀ => lt_irrefl _ h₀.2
        obtain ⟨N, hN⟩ := ih _ hcard l' hl'R rfl
        have hw : w ∈ 𝒦 := by
          have hx' : (x l : 𝔰) ∈ s := .inr ⟨l, hl', rfl⟩
          have h₂ : expAd F (X (m l)) ∈ stab (eig (x l : 𝔰) (Ici (0 : F))) :=
            expAd_mem_stab_of_mem_wt (hmx l hl').ge (hX _ hmR)
          have h₃ : expAd F (-Y (m l)) ∈ stab (eig (x l : 𝔰) (Ici (0 : F))) :=
            expAd_mem_stab_of_mem_wt (n := -m l) (by simp [hmx l hl']) (neg_mem (hY _ hmR))
          exact ⟨mul_mem (mul_mem (hS _) (hS _)) (hS _), x l, hx', mul_mem (mul_mem h₂ h₃) h₂⟩
        have hw' : w⁻¹ ∈ 𝒦 := ⟨inv_mem hw.1, hw.2.imp fun _ h₂ => ⟨h₂.1, inv_mem h₂.2⟩⟩
        refine ⟨1 + N + 1, fun z hz => ?_⟩
        have h₂ : expAd F z = w⁻¹ * expAd F (w z) * w := by
          rw [mul_assoc, ← mul_expAd, inv_mul_cancel_left]
        rw [h₂, pow_add, pow_add, pow_one]
        exact mul_mem_mul (mul_mem_mul hw' (hN _ (hwz z hz))) hw
    choose! N hN using key
    refine ⟨hR.toFinset.sup N, fun c hc z hz => ?_⟩
    by_cases hz0 : z = 0
    · rw [hz0, expAd_zero]
      exact pow_subset_pow_right h1 (Nat.zero_le _) (by simp)
    obtain ⟨n, hn, rfl, hzn⟩ := heig hz hz0
    have hnR : n ∈ R := ⟨hn, fun h₀ => hc (by rw [h₀, LinearMap.zero_apply])⟩
    exact pow_subset_pow_right h1 (Finset.le_sup (hR.mem_toFinset.2 hnR)) (hN n hnR z hzn)

end P0109.Noncompact
