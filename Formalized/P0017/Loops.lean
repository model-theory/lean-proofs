module

public import Formalized.P0017.Defs
public import Formalized.P0017.Groups
public import Formalized.P0017.Hol

import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The lengths of the relators and quasi-isometries

Let `f` and `g` be sequences of natural numbers with `f j ≤ j + 1` and `g j ≤ j + 1`, and suppose
that the groups `G_f` and `G_g` of `Formalized.P0017.Groups` are quasi-isometric. We show that `g`
is bounded on every set of indices on which `f` is bounded.

The idea is due to B. H. Bowditch, *Continuously many quasiisometry classes of 2-generator groups*,
Comment. Math. Helv. 73 (1998), 232–236: the lengths of the loops in the Cayley graph that are not
products of conjugates of much shorter loops are determined by the quasi-isometry type, up to
constant factors. S. Thomas used these lengths in the same way for connected 4-regular graphs, in
*On the complexity of the quasi-isometry and virtual isomorphism problems for finitely generated
groups*, Groups Geom. Dyn. 2 (2008), Theorem 4.6. Here a loop corresponds to a word that is trivial
in the group, and the relator with the index `j` gives a loop whose length is `L_j (1 + f_j)`, up to
constant factors.

We describe the loops by local cocycles. Let `c x y` be a function of two elements of `G_f` with
values in some group `Γ` such that `c x y * c y z = c x z` for all `x`, `y`, `z` with distances at
most `s`.

* If all relators with an index at most `j` have length at most `s`, and the next one is much
  longer, then on a large ball `c` has the form `c x y = (γ x)⁻¹ * γ y`
  (`P0017.Relators.exists_primitive`). For the products of the values of `c` along the relators are
  trivial, and by the main lemma of `Formalized.P0017.Groups` the same holds for all words of
  moderate length that are trivial in `G_f`.
* In `G_g` let `Γ` be the group without the relator with the index `j`. If `s` is much smaller than
  the length of this relator, then short words give a local cocycle that is not of this form on a
  ball that contains the loop of the relator.

A quasi-isometry carries local cocycles from `G_g` to `G_f`, and the function `γ` back.

## Main definitions

* `P0017.Relators.IsLocalCocycle`: local cocycles at a given scale.
* `P0017.Relators.hol`: the products of their values along words.

## Main results

* `P0017.Relators.scale_mul_le`: the comparison for one index `j`.
* `P0017.Relators.bounded_of_quasiIsometric`: if `G_f` and `G_g` are quasi-isometric and `f` is
  bounded on a set of indices, then `g` is bounded on this set.
-/

@[expose] public section

open scoped commutatorElement

namespace P0017.Relators

/-! ### Local cocycles -/

section Holonomy

variable {M : Subgroup F} [M.Normal] {Γ : Type*} [Group Γ]

/-- A function `c` of two variables on the group `F ⧸ M` is a **local cocycle** at the scale `s` if
`c x y * c y z = c x z` for all `x`, `y`, `z` with distances at most `s`. -/
def IsLocalCocycle (s : ℕ) (c : F ⧸ M → F ⧸ M → Γ) : Prop :=
  ∀ x y z, wordDist M x y ≤ s → wordDist M y z ≤ s → wordDist M x z ≤ s → c x y * c y z = c x z

theorem IsLocalCocycle.self {s : ℕ} {c : F ⧸ M → F ⧸ M → Γ} (hc : IsLocalCocycle s c)
    (x : F ⧸ M) : c x x = 1 := by
  have h : wordDist M x x ≤ s := by rw [wordDist_self]; exact Nat.zero_le _
  exact mul_eq_left.1 (hc x x x h h h)

theorem IsLocalCocycle.symm {s : ℕ} {c : F ⧸ M → F ⧸ M → Γ} (hc : IsLocalCocycle s c)
    {x y : F ⧸ M} (h : wordDist M x y ≤ s) : (c x y)⁻¹ = c y x := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [hc x y x h (by rwa [wordDist_comm]) (by rw [wordDist_self]; exact Nat.zero_le _), hc.self]

theorem wordDist_mul_mk (x : F ⧸ M) (W : F) :
    wordDist M x (x * QuotientGroup.mk' M W) ≤ W.norm := by
  rw [wordDist, inv_mul_cancel_left]; exact wordLength_mk_le M W

/-- The **holonomy** of `c`: the product of the values of `c` along the path in the group that is
given by a word. -/
def hol (c : F ⧸ M → F ⧸ M → Γ) : F →* Hol (F ⧸ M) Γ :=
  FreeGroup.lift fun i => ⟨fun x => c x (x * QuotientGroup.mk' M (.of i)),
    (Equiv.mulRight (QuotientGroup.mk' M (.of i)))⁻¹⟩

theorem hol_of (c : F ⧸ M → F ⧸ M → Γ) (i : Fin 5) :
    hol c (.of i) = ⟨fun x => c x (x * QuotientGroup.mk' M (.of i)),
      (Equiv.mulRight (QuotientGroup.mk' M (.of i)))⁻¹⟩ := by
  simp [hol]

theorem hol_right_inv_apply (c : F ⧸ M → F ⧸ M → Γ) (W : F) :
    ∀ x, (hol c W).right⁻¹ x = x * QuotientGroup.mk' M W := by
  induction W using FreeGroup.induction_on with
  | one => intro x; simp
  | of i => intro x; rw [hol_of, inv_inv]; rfl
  | inv_of i hi =>
    intro x
    rw [map_inv, SemidirectProduct.inv_right, Equiv.Perm.inv_eq_iff_eq, hi, map_inv,
      inv_mul_cancel_right]
  | mul V W hV hW =>
    intro x
    rw [map_mul, SemidirectProduct.mul_right, mul_inv_rev, Equiv.Perm.mul_apply, hV, hW, map_mul,
      mul_assoc]

theorem hol_mul_left (c : F ⧸ M → F ⧸ M → Γ) (V W : F) (x : F ⧸ M) :
    (hol c (V * W)).left x = (hol c V).left x * (hol c W).left (x * QuotientGroup.mk' M V) := by
  rw [map_mul, Hol.mul_left_apply, hol_right_inv_apply]

/-- On short words the holonomy is given by the values of the local cocycle. -/
theorem hol_left_of_norm_le {s : ℕ} {c : F ⧸ M → F ⧸ M → Γ} (hc : IsLocalCocycle s c) {W : F}
    (hW : W.norm ≤ s) (x : F ⧸ M) : (hol c W).left x = c x (x * QuotientGroup.mk' M W) := by
  have key (L : List (Fin 5 × Bool)) (hL : L.length ≤ s) (x : F ⧸ M) :
      (hol c (FreeGroup.mk L)).left x = c x (x * QuotientGroup.mk' M (FreeGroup.mk L)) := by
    induction L generalizing x with
    | nil =>
      rw [← FreeGroup.one_eq_mk, map_one, map_one, mul_one, hc.self]; rfl
    | cons y L ih =>
      obtain ⟨i, ε⟩ := y
      rw [List.length_cons] at hL
      rw [mk_cons, hol_mul_left, ih (by omega)]
      have hi (x : F ⧸ M) : wordDist M x (x * QuotientGroup.mk' M (.of i)) ≤ s :=
        (wordDist_mul_mk x _).trans (by rw [FreeGroup.norm_of]; omega)
      -- one letter
      have h₁ : (hol c (if ε then .of i else (.of i)⁻¹)).left x =
          c x (x * QuotientGroup.mk' M (if ε then .of i else (.of i)⁻¹)) := by
        cases ε
        · simp only [Bool.false_eq_true, ite_false]
          rw [map_inv, Hol.inv_left_apply, hol_of]
          change (c (x * (QuotientGroup.mk' M (.of i))⁻¹)
            (x * (QuotientGroup.mk' M (.of i))⁻¹ * QuotientGroup.mk' M (.of i)))⁻¹ = _
          rw [hc.symm (hi _), inv_mul_cancel_right, map_inv]
        · simp only [ite_true]
          rw [hol_of]
      have h₂ : (if ε then .of i else (.of i)⁻¹ : F).norm ≤ 1 := by
        cases ε <;> simp [FreeGroup.norm_inv_eq]
      rw [h₁, map_mul, ← mul_assoc]
      refine hc _ _ _ ((wordDist_mul_mk x _).trans (h₂.trans (by omega)))
        ((wordDist_mul_mk _ _).trans (FreeGroup.norm_mk_le.trans (by omega))) ?_
      rw [mul_assoc, ← map_mul, ← mk_cons]
      exact (wordDist_mul_mk x _).trans (FreeGroup.norm_mk_le.trans (by simpa using hL))
  have := key W.toWord hW x
  rwa [FreeGroup.mk_toWord] at this

/-- The holonomy of short words that are trivial in the group is trivial. -/
theorem hol_eq_one_of_norm_le {s : ℕ} {c : F ⧸ M → F ⧸ M → Γ} (hc : IsLocalCocycle s c) {W : F}
    (hW : W ∈ M) (hn : W.norm ≤ s) : hol c W = 1 := by
  have h : QuotientGroup.mk' M W = 1 := (QuotientGroup.eq_one_iff W).2 hW
  refine Hol.ext' (fun x => ?_) ?_
  · rw [hol_left_of_norm_le hc hn, h, mul_one, hc.self]; rfl
  · refine inv_injective (Equiv.ext fun x => ?_)
    rw [hol_right_inv_apply, h, mul_one]; rfl

end Holonomy

/-- **Local cocycles on large balls.** Let `c` be a local cocycle at the scale `s` on the group that
is given by `f`. Suppose that the relators with index in `I` have length at most `s`, and that the
other ones are long in comparison with `2 R + s`. Then there is a function `γ` with
`γ y = γ x * c x y` for all `x`, `y` in the ball of radius `R` with distance at most `s`. -/
theorem exists_primitive {f : ℕ → ℕ} {Γ : Type*} [Group Γ] {s R : ℕ}
    {c : F ⧸ N f → F ⧸ N f → Γ} (hc : IsLocalCocycle s c) (hs : 4 ≤ s) {I : Set ℕ}
    (hI : ∀ j ∈ I, (rel f j).norm ≤ s) (hI' : ∀ j ∉ I, 2 * (2 * R + s) < 3 * scale j)
    (x₀ : F ⧸ N f) : ∃ γ : F ⧸ N f → Γ, ∀ x y, wordDist _ x₀ x ≤ R →
      wordDist _ x₀ y ≤ R → wordDist _ x y ≤ s → γ y = γ x * c x y := by
  -- the holonomy of all words of length at most `2 R + s` that are trivial in the group is trivial
  have hker : relN f I ≤ (hol c).ker := by
    refine Subgroup.normalClosure_le_normal ?_
    have h₄ (x y : F) (hx : x.norm = 1) (hy : y.norm = 1) : (⁅x, y⁆ : F).norm ≤ 4 := by
      rw [commutatorElement_def]
      have h₁ := FreeGroup.norm_mul_le (x * y * x⁻¹) y⁻¹
      have h₂ := FreeGroup.norm_mul_le (x * y) x⁻¹
      have h₃ := FreeGroup.norm_mul_le x y
      rw [FreeGroup.norm_inv_eq] at h₁ h₂
      omega
    have hof (i : Fin 5) : (FreeGroup.of i : F).norm = 1 := FreeGroup.norm_of i
    rintro _ ((rfl | rfl | rfl) | ⟨j, hj, rfl⟩)
    · exact hol_eq_one_of_norm_le hc (comm_ta f _) ((h₄ _ _ (hof 4) (hof 0)).trans hs)
    · exact hol_eq_one_of_norm_le hc (comm_tp f _) ((h₄ _ _ (hof 4) (hof 2)).trans hs)
    · exact hol_eq_one_of_norm_le hc (comm_tq f _) ((h₄ _ _ (hof 4) (hof 3)).trans hs)
    · exact hol_eq_one_of_norm_le hc (rel_mem (Set.mem_univ j)) (hI j hj)
  choose r hr hrn using exists_word (N f)
  have hr' (x) : QuotientGroup.mk' (N f) (r x) = x := hr x
  refine ⟨fun x => (hol c (r (x₀⁻¹ * x))).left x₀, fun x y hx hy hxy => ?_⟩
  have h₁ : hol c (r (x₀⁻¹ * x) * r (x⁻¹ * y)) = hol c (r (x₀⁻¹ * y)) := by
    rw [← mul_inv_eq_one, ← map_inv, ← map_mul]
    refine hker (mem_relN_of_norm_le (n := 2 * R + s) (fun j hj => .inl (hI' j hj)) ?_ ?_)
    · refine (QuotientGroup.eq_one_iff _).1 ?_
      change QuotientGroup.mk' (N f) _ = 1
      rw [map_mul, map_mul, map_inv, hr', hr', hr']
      group
    · refine (FreeGroup.norm_mul_le _ _).trans ?_
      rw [FreeGroup.norm_inv_eq]
      have h₂ := FreeGroup.norm_mul_le (r (x₀⁻¹ * x)) (r (x⁻¹ * y))
      have h₃ : (r (x₀⁻¹ * x)).norm ≤ R := (hrn _).trans_le hx
      have h₄ : (r (x₀⁻¹ * y)).norm ≤ R := (hrn _).trans_le hy
      have h₅ : (r (x⁻¹ * y)).norm ≤ s := (hrn _).trans_le hxy
      omega
  change (hol c (r (x₀⁻¹ * y))).left x₀ = (hol c (r (x₀⁻¹ * x))).left x₀ * c x y
  rw [← h₁, hol_mul_left, hr', mul_inv_cancel_left,
    hol_left_of_norm_le hc ((hrn _).trans_le hxy), hr', mul_inv_cancel_left]

/-! ### Quasi-isometries -/

theorem exists_of_quasiIsometric {M P : Subgroup F} [M.Normal] [P.Normal]
    (h : QuasiIsometric M P) : ∃ (K : ℕ) (φ : F ⧸ M → F ⧸ P),
      (∀ x y, wordDist P (φ x) (φ y) ≤ K * wordDist M x y + K) ∧
      (∀ x y, wordDist M x y ≤ K * wordDist P (φ x) (φ y) + K) ∧
      ∀ y, ∃ x, wordDist P (φ x) y ≤ K := by
  obtain ⟨K, φ, h₁, h₂, h₃⟩ := quasiIsometric_iff.1 h
  refine ⟨K, fun x => (φ x⁻¹)⁻¹, fun x y => ?_, fun x y => ?_, fun y => ?_⟩
  · simpa [wordDist] using h₁ x⁻¹ y⁻¹
  · simpa [wordDist] using h₂ x⁻¹ y⁻¹
  · obtain ⟨x, hx⟩ := h₃ y⁻¹
    exact ⟨x⁻¹, by simpa [wordDist] using hx⟩

/-- **One relator.** Let `φ` be a quasi-isometry with the constant `K` from the group of `f` to the
group of `g`. Let `s` be at least as large as the lengths of the relators of `f` with indices at
most `j`, and suppose that the next relators are much longer. Then the relator of `g` with the index
`j` is not much longer than `s`. -/
theorem scale_mul_le {f g : ℕ → ℕ} {K : ℕ} {φ : F ⧸ N f → F ⧸ N g}
    (h₁ : ∀ x y, wordDist _ (φ x) (φ y) ≤ K * wordDist _ x y + K)
    (h₂ : ∀ x y, wordDist _ x y ≤ K * wordDist _ (φ x) (φ y) + K)
    (h₃ : ∀ y, ∃ x, wordDist _ (φ x) y ≤ K) {j s : ℕ} (hs : 4 ≤ s)
    (hs' : K * (2 * K + 1) + K ≤ s) (hI : ∀ i ≤ j, (rel f i).norm ≤ s)
    (hI' : ∀ i, j < i → 2 * (2 * (K * (2 * K + (rel g j).norm) + K) + s) < 3 * scale i) :
    scale j * g j ≤ 6 * (K * s + K + 1) := by
  by_contra! hlt
  set s' := K * s + K + 1 with hs'_def
  -- the local cocycle on the group of `g` with values in the group without the relator `j`
  choose r hr hrn using exists_word (N g)
  have hr' (x) : QuotientGroup.mk' (N g) (r x) = x := hr x
  have hshort {W : F} (hW : W ∈ N g) (hn : W.norm ≤ 3 * s') : W ∈ relN g {j}ᶜ := by
    refine mem_relN_of_norm_le (n := 3 * s') (fun i hi => .inr ?_) hW hn
    obtain rfl : i = j := by simpa using hi
    omega
  let c (x y : F ⧸ N g) : F ⧸ relN g {j}ᶜ := QuotientGroup.mk' _ (r (x⁻¹ * y))
  have hc : IsLocalCocycle s' c := by
    intro x y z hxy hyz hxz
    change QuotientGroup.mk' _ _ * QuotientGroup.mk' _ _ = QuotientGroup.mk' _ _
    rw [← map_mul, ← mul_inv_eq_one, ← map_inv, ← map_mul]
    refine (QuotientGroup.eq_one_iff _).2 (hshort ?_ ?_)
    · refine (QuotientGroup.eq_one_iff _).1 ?_
      change QuotientGroup.mk' (N g) _ = 1
      rw [map_mul, map_mul, map_inv, hr', hr', hr']
      group
    · refine (FreeGroup.norm_mul_le _ _).trans ?_
      rw [FreeGroup.norm_inv_eq]
      have h₄ := FreeGroup.norm_mul_le (r (x⁻¹ * y)) (r (y⁻¹ * z))
      have h₅ : (r (x⁻¹ * y)).norm ≤ s' := (hrn _).trans_le hxy
      have h₆ : (r (y⁻¹ * z)).norm ≤ s' := (hrn _).trans_le hyz
      have h₇ : (r (x⁻¹ * z)).norm ≤ s' := (hrn _).trans_le hxz
      omega
  have hcW (x : F ⧸ N g) {W : F} (hW : W.norm ≤ 1) :
      c x (x * QuotientGroup.mk' _ W) = QuotientGroup.mk' _ W := by
    change QuotientGroup.mk' _ (r (x⁻¹ * (x * QuotientGroup.mk' _ W))) = _
    rw [inv_mul_cancel_left, ← mul_inv_eq_one, ← map_inv, ← map_mul]
    refine (QuotientGroup.eq_one_iff _).2 (hshort ?_ ?_)
    · refine (QuotientGroup.eq_one_iff _).1 ?_
      change QuotientGroup.mk' (N g) _ = 1
      rw [map_mul, map_inv, hr', mul_inv_cancel]
    · refine (FreeGroup.norm_mul_le _ _).trans ?_
      rw [FreeGroup.norm_inv_eq]
      have h₄ : (r (QuotientGroup.mk' (N g) W)).norm ≤ W.norm :=
        (hrn _).trans_le (wordLength_mk_le _ W)
      omega
  -- its pullback to the group of `f`
  choose ψ hψ using h₃
  have hφc : IsLocalCocycle s fun x y => c (φ x) (φ y) := by
    have h (x y) (hxy : wordDist (N f) x y ≤ s) : wordDist _ (φ x) (φ y) ≤ s' :=
      (h₁ x y).trans ((Nat.add_le_add_right (Nat.mul_le_mul_left K hxy) K).trans (Nat.le_succ _))
    exact fun x y z hxy hyz hxz => hc _ _ _ (h _ _ hxy) (h _ _ hyz) (h _ _ hxz)
  have hψd (x y) : wordDist _ (ψ x) (ψ y) ≤ K * (2 * K + wordDist _ x y) + K := by
    refine (h₂ _ _).trans (Nat.add_le_add_right (Nat.mul_le_mul_left K ?_) K)
    have h₄ := wordDist_triangle _ (φ (ψ x)) x (φ (ψ y))
    have h₅ := wordDist_triangle _ x y (φ (ψ y))
    have h₆ := hψ x
    have h₇ := hψ y
    rw [wordDist_comm] at h₇
    omega
  obtain ⟨γ, hγ⟩ := exists_primitive (R := K * (2 * K + (rel g j).norm) + K) hφc hs (I := Set.Iic j)
    (fun i hi => hI i hi) (fun i hi => hI' i (not_le.1 hi)) (ψ 1)
  -- the function on the group of `g`
  let δ (y : F ⧸ N g) : F ⧸ relN g {j}ᶜ := γ (ψ y) * c (φ (ψ y)) y
  have hδ (y : F ⧸ N g) {W : F} (hW : W.norm ≤ 1)
      (hy : wordDist _ 1 y + W.norm ≤ (rel g j).norm) :
      δ (y * QuotientGroup.mk' _ W) = δ y * QuotientGroup.mk' _ W := by
    set y' := y * QuotientGroup.mk' _ W with hy'
    have hyy' : wordDist _ y y' ≤ 1 := (wordDist_mul_mk y W).trans hW
    have hy₁ : wordDist _ 1 y' ≤ (rel g j).norm :=
      (wordDist_triangle _ 1 y y').trans ((Nat.add_le_add_left (wordDist_mul_mk y W) _).trans hy)
    have hK (y) (hy : wordDist (N g) 1 y ≤ (rel g j).norm) :
        wordDist _ (ψ 1) (ψ y) ≤ K * (2 * K + (rel g j).norm) + K :=
      (hψd 1 y).trans (Nat.add_le_add_right (Nat.mul_le_mul_left K (Nat.add_le_add_left hy _)) K)
    have h₄ : wordDist _ (ψ y) (ψ y') ≤ s :=
      (hψd y y').trans ((Nat.add_le_add_right
        (Nat.mul_le_mul_left K (Nat.add_le_add_left hyy' _)) K).trans hs')
    have hKs : K + 1 ≤ s' := by omega
    have h₅ : wordDist _ (φ (ψ y)) (φ (ψ y')) ≤ s' :=
      (h₁ _ _).trans ((Nat.add_le_add_right (Nat.mul_le_mul_left K h₄) K).trans (Nat.le_succ _))
    have h₆ : wordDist _ (φ (ψ y)) y' ≤ s' :=
      (wordDist_triangle _ _ y _).trans ((add_le_add (hψ y) hyy').trans hKs)
    have h₇ := hγ (ψ y) (ψ y') (hK y (by omega)) (hK y' hy₁) h₄
    change γ (ψ y') * c (φ (ψ y')) y' = γ (ψ y) * c (φ (ψ y)) y * QuotientGroup.mk' _ W
    rw [h₇, mul_assoc, hc _ _ _ h₅ ((hψ y').trans (by omega)) h₆, mul_assoc, ← hcW y hW,
      hc _ _ _ ((hψ y).trans (by omega)) (hyy'.trans (by omega)) h₆]
  have key (L : List (Fin 5 × Bool)) (y : F ⧸ N g)
      (hy : wordDist _ 1 y + L.length ≤ (rel g j).norm) :
      δ (y * QuotientGroup.mk' _ (FreeGroup.mk L)) =
        δ y * QuotientGroup.mk' _ (FreeGroup.mk L) := by
    induction L generalizing y with
    | nil => rw [← FreeGroup.one_eq_mk, map_one, map_one, mul_one, mul_one]
    | cons x L ih =>
      obtain ⟨i, ε⟩ := x
      rw [List.length_cons] at hy
      have h₄ : (if ε then .of i else (.of i)⁻¹ : F).norm ≤ 1 := by
        cases ε <;> simp [FreeGroup.norm_inv_eq]
      have h₅ := wordDist_triangle _ 1 y (y * QuotientGroup.mk' (N g)
        (if ε then .of i else (.of i)⁻¹))
      have h₆ := (wordDist_mul_mk y (if ε then .of i else (.of i)⁻¹ : F)).trans h₄
      rw [mk_cons, map_mul, map_mul, ← mul_assoc, ih _ (by omega), hδ y h₄ (by omega), mul_assoc]
  -- the relator with the index `j` gives a contradiction
  have h₄ := key (rel g j).toWord 1 (by rw [wordDist_self, zero_add]; exact le_rfl)
  rw [FreeGroup.mk_toWord, show QuotientGroup.mk' (N g) (rel g j) = 1 from
    (QuotientGroup.eq_one_iff _).2 (rel_mem (Set.mem_univ j)), mul_one] at h₄
  exact rel_notMem g j ((QuotientGroup.eq_one_iff _).1 (mul_eq_left.1 h₄.symm))

/-- **The separation.** If the groups of `f` and `g` are quasi-isometric, then `g` is bounded on the
set of all large `j` with `f j ≤ C`, for every number `C`. -/
theorem bounded_of_quasiIsometric {f g : ℕ → ℕ} (hf : ∀ j, f j ≤ j + 1) (hg : ∀ j, g j ≤ j + 1)
    (h : QuasiIsometric (N f) (N g)) (C : ℕ) :
    ∃ C' j₀, ∀ j ≥ j₀, f j ≤ C → g j ≤ C' := by
  obtain ⟨K, φ, h₁, h₂, h₃⟩ := exists_of_quasiIsometric h
  refine ⟨6 * (K * (4 * (5 + C) + 1) + 1), max K C, fun j hj hfj => ?_⟩
  have hK : K ≤ j := (le_max_left _ _).trans hj
  have hC : C ≤ j := (le_max_right _ _).trans hj
  have hS := mul_succ_sq_le_scale j
  have hS₀ := scale_pos j
  have hjS : (j + 1) ^ 2 ≤ scale j := by nlinarith
  have hjS' : j + 1 ≤ scale j := by nlinarith
  have hs : K * (2 * K + 1) + K ≤ scale j := by nlinarith
  have hI (i : ℕ) (hi : i ≤ j) : (rel f i).norm ≤ scale j * (4 * (5 + C) + 1) := by
    refine (norm_rel_le f i).trans ?_
    rcases hi.eq_or_lt with rfl | hi
    · nlinarith
    · have h₄ : scale (i + 1) ≤ scale j := scale_strictMono.monotone hi
      rw [scale_succ, pow_add] at h₄
      have h₅ := succ_sq_le i
      have h₆ := hf i
      have h₇ := scale_pos i
      have h₈ : 4 * (5 + f i) ≤ 2 ^ (2 * i) * 2 ^ 11 := by nlinarith
      calc 4 * scale i * (5 + f i) = scale i * (4 * (5 + f i)) := by ring
        _ ≤ scale i * (2 ^ (2 * i) * 2 ^ 11) := Nat.mul_le_mul_left _ h₈
        _ ≤ scale j * 1 := by rw [mul_one]; exact h₄
        _ ≤ scale j * (4 * (5 + C) + 1) := Nat.mul_le_mul_left _ (by omega)
  have hI' (i : ℕ) (hi : j < i) : 2 * (2 * (K * (2 * K + (rel g j).norm) + K) +
      scale j * (4 * (5 + C) + 1)) < 3 * scale i := by
    have h₄ : scale (j + 1) ≤ scale i := scale_strictMono.monotone hi
    rw [scale_succ, pow_add] at h₄
    have h₅ := succ_sq_le j
    have h₆ : (rel g j).norm ≤ scale j * (4 * (j + 6)) := by
      have := hg j
      refine (norm_rel_le g j).trans ?_
      nlinarith
    -- everything is at most a multiple of `scale j`
    have h₇ : K * (2 * K + (rel g j).norm) + K ≤ scale j * (j * (2 + 4 * (j + 6)) + 1) := by
      have h₈ : 2 * K + (rel g j).norm ≤ scale j * (2 + 4 * (j + 6)) := by nlinarith
      calc K * (2 * K + (rel g j).norm) + K
          ≤ j * (scale j * (2 + 4 * (j + 6))) + scale j :=
            add_le_add (Nat.mul_le_mul hK h₈) (by omega)
        _ = scale j * (j * (2 + 4 * (j + 6)) + 1) := by ring
    have h₈ : scale j * (4 * (5 + C) + 1) ≤ scale j * (4 * (5 + j) + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have h₉ : 2 * (2 * (j * (2 + 4 * (j + 6)) + 1) + (4 * (5 + j) + 1)) <
        3 * (2 ^ (2 * j) * 2 ^ 11) := by nlinarith
    calc 2 * (2 * (K * (2 * K + (rel g j).norm) + K) + scale j * (4 * (5 + C) + 1))
        ≤ scale j * (2 * (2 * (j * (2 + 4 * (j + 6)) + 1) + (4 * (5 + j) + 1))) := by nlinarith
      _ < scale j * (3 * (2 ^ (2 * j) * 2 ^ 11)) := Nat.mul_lt_mul_of_pos_left h₉ hS₀
      _ = 3 * (scale j * (2 ^ (2 * j) * 2 ^ 11)) := by ring
      _ ≤ 3 * scale i := Nat.mul_le_mul_left _ h₄
  have key := scale_mul_le h₁ h₂ h₃ (j := j) (s := scale j * (4 * (5 + C) + 1))
    (by nlinarith) (by nlinarith) hI hI'
  refine Nat.le_of_mul_le_mul_left ?_ hS₀
  calc scale j * g j ≤ 6 * (K * (scale j * (4 * (5 + C) + 1)) + K + 1) := key
    _ ≤ 6 * (K * (scale j * (4 * (5 + C) + 1)) + scale j) := by omega
    _ = scale j * (6 * (K * (4 * (5 + C) + 1) + 1)) := by ring

end P0017.Relators
