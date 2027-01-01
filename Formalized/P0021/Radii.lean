module

public import Formalized.P0021.Germs

/-!
# The largest balls on which a set is generic

Let `K` be an algebraically closed field with a nontrivial valuation and `O` a definable subset of
`K`. We say that `O` is *generic* in the open ball of radius `g` around `a` if `O` contains all `x`
such that the distance of `x` from `a` is smaller than `g` and close to `g` (`P0021.Gen`).

* `P0021.exists_max_radius`: if `O` is infinite and bounded, then there is a largest radius `g` such
  that `O` is generic in an open ball of radius `g`.
* `P0021.finite_genBalls`: only finitely many closed balls of this largest radius `g` contain an
  open ball of radius `g` in which `O` is generic.

So every infinite bounded definable subset of `K` gives an element of the value group and a finite
set of closed balls, in a definable way.
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language TauCeti

universe u

namespace P0021

variable {K : Type u} [Field K] [ValuedField K]

/-- The set `O` is generic in the open ball of radius `g` around `a`: it contains all `x` such that
`ρ < v (x - a) < g`, for some `ρ < g`. -/
def Gen (O : Set K) (a : K) (g : Γ K) : Prop :=
  ∃ ρ : Γ K, ρ < g ∧ ∀ x : K, ρ < v (x - a) → v (x - a) < g → x ∈ O

@[fun_prop]
theorem def_gen {X : Type*} [PlotSpace valLang K X] {O : X → Set K} {a : X → K} {g : X → Γ K}
    (hO : Def[K] O) (ha : Def[K] a) (hg : Def[K] g) : Def[K] fun x => Gen (O x) (a x) (g x) := by
  unfold Gen
  fun_prop

theorem Gen.ne_zero {O : Set K} {a : K} {g : Γ K} (h : Gen O a g) : g ≠ 0 := by
  obtain ⟨ρ, hρ, -⟩ := h
  exact (zero_le.trans_lt hρ).ne'

/-- The ball can be given by another centre. -/
theorem Gen.congr {O : Set K} {a a' : K} {g : Γ K} (h : Gen O a g) (ha : v (a' - a) < g) :
    Gen O a' g := by
  obtain ⟨ρ, hρ, h⟩ := h
  refine ⟨max ρ (v (a' - a)), max_lt hρ ha, fun x hx hx' => ?_⟩
  have h₁ : v (x - a) = v (x - a') := by
    have h₂ : x - a = (x - a') + (a' - a) := by ring
    rw [h₂, v.map_add_eq_of_lt_left ((le_max_right _ _).trans_lt hx)]
  exact h x (h₁ ▸ (le_max_left _ _).trans_lt hx) (h₁ ▸ hx')

variable [IsAlgClosed K]

theorem gen_or_gen_compl {O : Set K} (hO : DefSet[K] O) (a : K) {g : Γ K} (hg : g ≠ 0) :
    Gen O a g ∨ Gen Oᶜ a g := by
  obtain ⟨ρ, hρ, h | h⟩ := exists_annulus hO a hg
  · exact .inl ⟨ρ, hρ, h⟩
  · exact .inr ⟨ρ, hρ, h⟩

/-- There is a point with a distance from `a` between two bounds that is different from finitely
many given values. -/
theorem exists_v_sub_mem {ρ g : Γ K} (h : ρ < g) (a : K) {s : Set (Γ K)} (hs : s.Finite) :
    ∃ x, ρ < v (x - a) ∧ v (x - a) < g ∧ v (x - a) ∉ s := by
  obtain ⟨γ, hγ, hγ'⟩ := ((Ioo_infinite h).sdiff hs).nonempty
  obtain ⟨y, rfl⟩ := v_surjective γ
  exact ⟨y + a, by simpa using hγ.1, by simpa using hγ.2, by simpa using hγ'⟩

/-- Let `O` be a bounded definable subset of `K`. There are a finite set `R` of points and a finite
set `s` of radii such that for every element `a` of `O` that is not in `R` there is a radius in `s`
that is not smaller than the distance of `a` from some element of `R`, such that `O` is generic in
an open ball of this radius. -/
theorem exists_finite_radii {O : Set K} (hO : DefSet[K] O) (hbdd : ∃ ρ, ∀ x ∈ O, v x ≤ ρ) :
    ∃ (R : Set K) (s : Set (Γ K)), R.Finite ∧ s.Finite ∧ ∀ a ∈ O, (∀ r ∈ R, a ≠ r) →
      ∃ σ ∈ s, (∃ c, Gen O c σ) ∧ ∃ r ∈ R, v (a - r) ≤ σ := by
  obtain ⟨N, hN⟩ := exists_roots (X := K) (S := fun _ => O) (by fun_prop (disch := assumption))
  obtain ⟨R, -, hR⟩ := hN 0
  obtain ⟨ρ, hρ⟩ := hbdd
  choose s hs hs' using fun r : K => exists_radii hO r
  refine ⟨insert 0 R, ⋃ r ∈ insert 0 (R : Set K), s r, R.finite_toSet.insert 0,
    (R.finite_toSet.insert 0).biUnion fun r _ => hs r, fun a ha haR => ?_⟩
  -- the closest element of `R`
  obtain ⟨r, hr, hmin⟩ := exists_min_image (insert 0 (R : Set K)) (fun r => v (a - r))
    (R.finite_toSet.insert 0) ⟨0, mem_insert _ _⟩
  have hpos : v (a - r) ≠ 0 := v_ne_zero (sub_ne_zero.2 (haR r hr))
  by_cases hg : v (a - r) ∈ s r
  · -- the open ball around `a` that does not contain `r` is contained in `O`
    refine ⟨_, mem_biUnion hr hg, ⟨a, 0, pos_iff_ne_zero.2 hpos, fun x _ hx => ?_⟩, r, hr, le_rfl⟩
    refine (hR a x fun r' hr' => ?_).1 ha
    exact (v_sub_eq_of_lt (hx.trans_le (hmin r' (mem_insert_of_mem _ hr')))).symm
  · -- `O` contains the annulus around `r` that contains `a`
    have hne : {σ | σ ∈ s r ∧ v (a - r) < σ}.Nonempty := by
      by_contra hne
      rw [not_nonempty_iff_eq_empty, eq_empty_iff_forall_notMem] at hne
      -- otherwise `O` contains all elements of a large value
      obtain ⟨γ, -, hγ⟩ := exists_max_image (insert (v r) (insert ρ (insert (v (a - r)) (s r)))) id
        (((hs r).insert _).insert _ |>.insert _) ⟨_, mem_insert _ _⟩
      obtain ⟨γ₀, rfl⟩ := v_surjective γ
      obtain ⟨x, hx⟩ := (ValuedField.O (K := K)).exists_lt_valuation ValuedField.ne_top γ₀
      have hx₁ (δ) (hδ : δ ∈ insert (v r) (insert ρ (insert (v (a - r)) (s r)))) : δ < v x :=
        (hγ δ hδ).trans_lt hx
      have hxr : v (x + r - r) = v x := by rw [add_sub_cancel_right]
      have hxO : x + r ∈ O := by
        refine (hs' r a (x + r) hg fun δ hδ => ?_).1 ha
        have h₁ : δ < v (a - r) := lt_of_le_of_ne (not_lt.1 fun h => hne δ ⟨hδ, h⟩)
          fun h => hg (h ▸ hδ)
        have h₂ : δ < v (x + r - r) := by
          rw [hxr]
          exact hx₁ δ (by simp [hδ])
        exact ⟨iff_of_true h₁ h₂, iff_of_false h₁.not_gt h₂.not_gt⟩
      have h₁ : v (x + r) = v x := v.map_add_eq_of_lt_left (hx₁ _ (by simp))
      exact (hρ _ hxO).not_gt (h₁ ▸ hx₁ ρ (by simp))
    obtain ⟨σ, ⟨hσ, hσ'⟩, hσmin⟩ := exists_min_image _ id ((hs r).subset (sep_subset _ _)) hne
    refine ⟨σ, mem_biUnion hr hσ, ⟨r, v (a - r), hσ', fun x hx hx' => ?_⟩, r, hr, hσ'.le⟩
    refine (hs' r a x hg fun δ hδ => ?_).1 ha
    rcases lt_or_gt_of_ne (fun h => hg (h ▸ hδ) : δ ≠ v (a - r)) with h₁ | h₁
    · exact ⟨iff_of_true h₁ (h₁.trans hx), iff_of_false h₁.not_gt (h₁.trans hx).not_gt⟩
    · have h₂ : v (x - r) < δ := hx'.trans_le (hσmin δ ⟨hδ, h₁⟩)
      exact ⟨iff_of_false h₁.not_gt h₂.not_gt, iff_of_true h₁ h₂⟩

/-- If `O` is generic in a ball of radius `g'`, and if `g < g'`, then `O` has a point whose distance
from each element of a finite set is larger than `g`. -/
theorem Gen.exists_far {O : Set K} {c : K} {g g' : Γ K} (h : Gen O c g') (hg : g < g') {R : Set K}
    (hR : R.Finite) : ∃ x ∈ O, ∀ r ∈ R, g < v (x - r) := by
  obtain ⟨ρ, hρ, h⟩ := h
  obtain ⟨x, hx, hx', hxs⟩ := exists_v_sub_mem (max_lt hρ hg) c (hR.image fun r => v (r - c))
  refine ⟨x, h x ((le_max_left _ _).trans_lt hx) hx', fun r hr => ?_⟩
  have h₁ : x - r = (x - c) - (r - c) := by ring
  have h₂ : v (r - c) ≠ v (x - c) := fun h => hxs ⟨r, hr, h⟩
  refine ((le_max_right _ _).trans_lt hx).trans_le ?_
  rcases lt_or_gt_of_ne h₂ with h₃ | h₃
  · rw [h₁, v.map_sub_eq_of_lt_left h₃]
  · rw [h₁, v.map_sub_eq_of_lt_right h₃]
    exact h₃.le

/-- An infinite bounded definable subset `O` of `K` is generic in a ball of a largest radius. -/
theorem exists_max_radius {O : Set K} (hO : DefSet[K] O) (hbdd : ∃ ρ, ∀ x ∈ O, v x ≤ ρ)
    (hinf : O.Infinite) : ∃ g, (∃ a, Gen O a g) ∧ ∀ g', (∃ a, Gen O a g') → g' ≤ g := by
  obtain ⟨R, s, hR, hs, h⟩ := exists_finite_radii hO hbdd
  have hne : {σ | σ ∈ s ∧ ∃ c, Gen O c σ}.Nonempty := by
    obtain ⟨a, ha, haR⟩ := (hinf.sdiff hR).nonempty
    obtain ⟨σ, hσ, hσ', -⟩ := h a ha fun r hr h => haR (h ▸ hr)
    exact ⟨σ, hσ, hσ'⟩
  obtain ⟨g, ⟨hg, hg'⟩, hmax⟩ := exists_max_image _ id (hs.subset (sep_subset _ _)) hne
  refine ⟨g, hg', fun g' ⟨c, hc⟩ => ?_⟩
  by_contra! hlt
  obtain ⟨x, hx, hxR⟩ := hc.exists_far hlt hR
  obtain ⟨σ, hσ, hσ', r, hr, hrσ⟩ := h x hx fun r hr h => by
    have := hxR r hr
    rw [h, sub_self, map_zero] at this
    exact not_lt_zero this
  exact ((hxR r hr).trans_le (hrσ.trans (hmax σ ⟨hσ, hσ'⟩))).false

/-- The closed balls of radius `v h` that contain an open ball of radius `v h` in which `O` is
generic. After division by `h` these balls are cosets of the valuation ring. -/
def genBalls (O : Set K) (h : K) : Set (D K) := {b | ∃ a, mkD (h⁻¹ * a) = b ∧ Gen O a (v h)}

omit [IsAlgClosed K] in
@[fun_prop]
theorem def_genBalls {X : Type*} [PlotSpace valLang K X] {O : X → Set K} {h : X → K}
    (hO : Def[K] O) (hh : Def[K] h) : Def[K] fun x => genBalls (O x) (h x) := by
  unfold genBalls
  fun_prop

/-- For the largest radius there are only finitely many balls. -/
theorem finite_genBalls {O : Set K} (hO : DefSet[K] O) (hbdd : ∃ ρ, ∀ x ∈ O, v x ≤ ρ) {h : K}
    (hmax : ∀ g', (∃ a, Gen O a g') → g' ≤ v h) : (genBalls O h).Finite := by
  obtain ⟨R, s, hR, hs, hRs⟩ := exists_finite_radii hO hbdd
  obtain ⟨N, hN⟩ := exists_ball_D (X := K) (S := fun _ => genBalls O h)
    (by fun_prop (disch := assumption))
  refine (hN 0).elim finite_of_encard_le_coe ?_
  rintro ⟨x, ρ, hρ, hball⟩
  -- a ball that does not contain an element of `R`
  obtain ⟨_, ⟨y, hy, rfl⟩, hyR⟩ := ((infinite_ball_D x hρ).sdiff
    (hR.image fun r => mkD (h⁻¹ * r))).nonempty
  obtain ⟨a, ha, ρ', hρ', hO'⟩ := hball y hy
  have hh : h ≠ 0 := fun h₀ => by
    rw [h₀, map_zero] at hρ'
    exact not_lt_zero hρ'
  obtain ⟨z, hz, hz', -⟩ := exists_v_sub_mem hρ' a finite_empty
  have hzR (r) (hr : r ∈ R) : v h < v (z - r) := by
    have h₁ : 1 < v (h⁻¹ * a - h⁻¹ * r) := not_le.1 (mkD_eq_mkD.not.1 fun h₁ =>
      hyR ⟨r, hr, h₁.symm.trans ha⟩)
    rw [← mul_sub, map_mul, map_inv₀, inv_mul_eq_div, one_lt_div₀ (v_pos hh)] at h₁
    rwa [v_sub_eq_of_lt (hz'.trans h₁)]
  obtain ⟨σ, hσ, hσ', r, hr, hrσ⟩ := hRs z (hO' z hz hz') fun r hr h₁ => by
    have := hzR r hr
    rw [h₁, sub_self, map_zero] at this
    exact not_lt_zero this
  exact ((hzR r hr).trans_le (hrσ.trans (hmax σ hσ'))).false.elim

end P0021
