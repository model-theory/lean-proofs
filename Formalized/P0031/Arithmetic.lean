module

public import Formalized.P0031.Images
public import Mathlib.Algebra.Ring.Equiv

/-!
# P0031: counting elements

This file corresponds to Section 9 of the paper. We keep the situation of `Formalized.P0031.Images`.
A uniform subset `X` of `M` with `k` elements has an image `Φ[X]`, which is a coded subset of `N`.
The number `l` of elements of `Φ[X]` depends only on `k` (`P0031.Counts Φ k l`), and the map `k ↦ l`
is an isomorphism from `M` to `N`.

* `P0031.Counts.unique`: Lemma 9.1 (ii) of the paper.
* `P0031.IsCompatible.exists_ringEquiv`: Theorem 9.2 of the paper.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0031

variable {M N : Type} [ORingStructure M] [ORingStructure N]
  [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] [N↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- Some uniform set with `k` elements has an image with `l` elements. -/
def Counts (Φ : M ≃ N) (k : M) (l : N) : Prop :=
  ∃ X : M, ∃ Y : N, Uniform X ∧ (∀ x, Φ x ∈ Y ↔ x ∈ X) ∧ HasSize X k ∧ HasSize Y l

theorem counts_zero (Φ : M ≃ N) : Counts Φ 0 0 :=
  ⟨0, 0, by simp [Uniform], by simp, hasSize_zero, hasSize_zero⟩

variable [Countable M] [Countable N] {α : aut M ≃* aut N} {Φ : M ≃ N}

namespace IsCompatible

/-- On a uniform set the map `Φ` carries a definable function to a definable function. -/
theorem exists_transport_uniform (h : IsCompatible α Φ) (hM : RecursivelySaturated ℒₒᵣ M)
    (hN : RecursivelySaturated ℒₒᵣ N) {f : M → M} (hf : DefFun fun v : Fin 1 → M ↦ f (v 0))
    {X : M} (hX : Uniform X) : ∃ f' : N → N, (DefFun fun v : Fin 1 → N ↦ f' (v 0)) ∧
      ∀ x ∈ X, Φ (f x) = f' (Φ x) := by
  by_cases hne : ∃ a, a ∈ X
  · obtain ⟨a, ha⟩ := hne
    obtain ⟨f', hf', h⟩ := h.exists_transport hM hN hf a
    exact ⟨f', hf', fun x hx ↦ h x (hX a ha x hx)⟩
  · exact ⟨fun _ ↦ 0, .zero, fun x hx ↦ absurd ⟨x, hx⟩ hne⟩

/-- **Lemma 9.1 (i) of the paper**, for a function with a parameter `p`. Suppose that all pairs
`(x, p)` with `x ∈ Z` have the same type, and that the definable function `x ↦ f(x, p)` is injective
on `Z`. Let `Q` be the image of `Z` under this function. Then `Φ[Z]` and `Φ[Q]` have the same number
of elements. -/
theorem hasSize_image (h : IsCompatible α Φ) (hM : RecursivelySaturated ℒₒᵣ M)
    (hN : RecursivelySaturated ℒₒᵣ N) {f : M → M → M}
    (hf : DefFun fun v : Fin 2 → M ↦ f (v 0) (v 1)) {Z Q p : M} {Y Y' l : N}
    (hZ : ∀ x ∈ Z, ∀ y ∈ Z, SameType ⟪x, p⟫ ⟪y, p⟫)
    (hinj : ∀ x ∈ Z, ∀ y ∈ Z, f x p = f y p → x = y) (hQ : ∀ q, q ∈ Q ↔ ∃ x ∈ Z, f x p = q)
    (hY : ∀ x, Φ x ∈ Y ↔ x ∈ Z) (hY' : ∀ x, Φ x ∈ Y' ↔ x ∈ Q) (hl : HasSize Y l) :
    HasSize Y' l := by
  obtain ⟨f', hf', hff'⟩ : ∃ f' : N → N → N, (DefFun fun v : Fin 2 → N ↦ f' (v 0) (v 1)) ∧
      ∀ x ∈ Z, Φ (f x p) = f' (Φ x) (Φ p) := by
    by_cases hne : ∃ a, a ∈ Z
    · obtain ⟨a, ha⟩ := hne
      obtain ⟨f', hf', h⟩ := h.exists_transport₂ hM hN hf a p
      exact ⟨f', hf', fun x hx ↦ h x p (hZ a ha x hx)⟩
    · exact ⟨fun _ _ ↦ 0, .zero, fun x hx ↦ absurd ⟨x, hx⟩ hne⟩
  have hY₁ (y : N) (hy : y ∈ Y) : ∃ x ∈ Z, Φ x = y :=
    ⟨Φ.symm y, (hY _).mp (by simpa using hy), by simp⟩
  refine hl.image (f := fun v : Fin 2 → N ↦ f' (v 0) (v 1)) hf' ![Φ p] (fun y hy y' hy' hyy' ↦ ?_)
    fun y ↦ ⟨fun hy ↦ ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := hY₁ y hy
    obtain ⟨x', hx', rfl⟩ := hY₁ y' hy'
    replace hyy' : f' (Φ x) (Φ p) = f' (Φ x') (Φ p) := hyy'
    rw [← hff' x hx, ← hff' x' hx'] at hyy'
    rw [hinj x hx x' hx' (Φ.injective hyy')]
  · obtain ⟨x, hx, h₁⟩ := (hQ (Φ.symm y)).mp ((hY' _).mp (by simpa using hy))
    refine ⟨Φ x, (hY x).mpr hx, ?_⟩
    change f' (Φ x) (Φ p) = y
    rw [← hff' x hx, h₁, Equiv.apply_symm_apply]
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hY₁ y hy
    change f' (Φ x) (Φ p) ∈ Y'
    rw [← hff' x hx, hY', hQ]
    exact ⟨x, hx, rfl⟩

/-- There are uniform sets with any given number of elements. -/
theorem exists_counts (h : IsCompatible α Φ) (hM : RecursivelySaturated ℒₒᵣ M)
    (hN : RecursivelySaturated ℒₒᵣ N) (k : M) : ∃ l, Counts Φ k l := by
  obtain ⟨X, hX, hXi⟩ := exists_indifferent_size hM 1 k
  have hXu : Uniform X := fun V hV W hW ↦ by
    have := (hXi.2 V hV W hW 0 (by simp) 0 (by simp) (.refl 0)).map (f := fun x ↦ π₂ x)
      (by show_definable)
    simpa using this
  obtain ⟨Y, hY⟩ := h.exists_image hM hN hXu
  obtain ⟨l, hl⟩ := exists_hasSize Y
  exact ⟨l, X, Y, hXu, hY, hX, hl⟩

end IsCompatible

namespace Counts

omit [Countable N] in
/-- The situation is symmetric. -/
theorem symm {k : M} {l : N} (hc : Counts Φ k l) (h : IsCompatible α Φ)
    (hM : RecursivelySaturated ℒₒᵣ M) : Counts Φ.symm l k := by
  obtain ⟨X, Y, hX, hY, hk, hl⟩ := hc
  have hY' (y : N) : Φ.symm y ∈ X ↔ y ∈ Y := by rw [← hY, Equiv.apply_symm_apply]
  refine ⟨Y, X, fun y hy y' hy' ↦ ?_, hY', hl, hk⟩
  have := h.sameType hM (hX _ ((hY' y).mpr hy) _ ((hY' y').mpr hy'))
  rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this

/-- **Lemma 9.1 (ii) of the paper.** If `X` and `X'` are uniform sets with the same number of
elements, then their images have the same number of elements. Instead of a third set `𝓥` with a
bijection we use two sequences `V` and `W` with `V(uᵢ) = W(u'ᵢ)`, where `uᵢ` and `u'ᵢ` are the
elements of `X` and `X'`. -/
theorem unique {k : M} {l l' : N} (hc : Counts Φ k l) (hc' : Counts Φ k l')
    (h : IsCompatible α Φ) (hM : RecursivelySaturated ℒₒᵣ M) (hN : RecursivelySaturated ℒₒᵣ N) :
    l = l' := by
  obtain ⟨X, Y, hX, hY, hk, hl⟩ := hc
  obtain ⟨X', Y', hX', hY', hk', hl'⟩ := hc'
  obtain ⟨a, ha, haX⟩ := exists_isInc_enum X
  obtain ⟨a', ha', haX'⟩ := exists_isInc_enum X'
  have hak : lh a = k := (hasSize_lh ha haX).unique hk
  have hak' : lh a' = k := (hasSize_lh ha' haX').unique hk'
  have hlt (x : M) (hx : x ∈ X) : x < X + X' := (lt_of_mem hx).trans_le le_self_add
  have hlt' (x : M) (hx : x ∈ X') : x < X + X' := (lt_of_mem hx).trans_le le_add_self
  obtain ⟨V, W, hVW, hVW'⟩ := exists_indifferent_eq hM (c := X + X') ha ha' (hak'.trans hak.symm)
    (fun i hi ↦ hlt _ ((haX _).mpr ⟨i, hi, rfl⟩))
    fun i hi ↦ hlt' _ ((haX' _).mpr ⟨i, by rwa [hak', ← hak], rfl⟩)
  -- the common image `Q` of the two sets under `V` and `W`
  obtain ⟨Q, hQ⟩ := DefPred.exists_code (P := fun v : Fin 3 → M ↦ ∃ x ∈ v 1, znth (v 2) x = v 0)
    (by show_definable) ![X, V] V
  replace hQ (q : M) : q ∈ Q ↔ ∃ x ∈ X, znth V x = q := by
    refine (hQ q).trans (and_iff_right_of_imp fun ⟨x, hx, h⟩ ↦ ?_)
    have hV := hVW.1 V (by simp)
    exact lt_of_mem_rng (h ▸ hV.1.1.znth ((hlt x hx).trans_le hV.2))
  have hQ' (q : M) : q ∈ Q ↔ ∃ x ∈ X', znth W x = q := by
    rw [hQ]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨i, hi, rfl⟩ := (haX x).mp hx
      exact ⟨_, (haX' _).mpr ⟨i, by rwa [hak', ← hak], rfl⟩, (hVW' i hi).symm⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨i, hi, rfl⟩ := (haX' x).mp hx
      rw [hak', ← hak] at hi
      exact ⟨_, (haX _).mpr ⟨i, hi, rfl⟩, hVW' i hi⟩
  have hQu : Uniform Q := fun q hq q' hq' ↦ by
    obtain ⟨x, hx, rfl⟩ := (hQ q).mp hq
    obtain ⟨x', hx', rfl⟩ := (hQ q').mp hq'
    have := (hVW.2 V (by simp) V (by simp) x (hlt x hx) x' (hlt x' hx') (hX x hx x' hx')).map
      (f := fun z ↦ znth (π₂ z) (π₁ z)) (by show_definable)
    simpa using this
  obtain ⟨P, hP⟩ := h.exists_image hM hN hQu
  have key {X : M} {Y l : N} (hX : Uniform X) (hY : ∀ x, Φ x ∈ Y ↔ x ∈ X) (hl : HasSize Y l)
      {c : M} (hlt : ∀ x ∈ X, x < c) {Z : M} (hZ : Indifferent c {Z})
      (hQ : ∀ q, q ∈ Q ↔ ∃ x ∈ X, znth Z x = q) : HasSize P l := by
    have hZ₁ := hZ.1 Z rfl
    exact h.hasSize_image hM hN (f := fun u Z ↦ znth Z u) (by show_definable) (p := Z)
      (fun x hx y hy ↦ hZ.2 Z rfl Z rfl x (hlt x hx) y (hlt y hy) (hX x hx y hy))
      (fun x hx y hy ↦ (hZ₁.1.eq_iff ((hlt x hx).trans_le hZ₁.2) ((hlt y hy).trans_le hZ₁.2)).mp)
      hQ hY hP hl
  exact (key hX hY hl hlt (hVW.mono le_rfl (by simp)) hQ).unique
    (key hX' hY' hl' hlt' (hVW.mono le_rfl (by simp)) hQ')

/-- The map `k ↦ l` respects the addition. -/
theorem add {k k' : M} {l l' : N} (hc : Counts Φ k l) (hc' : Counts Φ k' l')
    (h : IsCompatible α Φ) (hM : RecursivelySaturated ℒₒᵣ M) (hN : RecursivelySaturated ℒₒᵣ N) :
    Counts Φ (k + k') (l + l') := by
  obtain ⟨m, X, Y, hX, hY, hk, -⟩ := h.exists_counts hM hN (k + k')
  obtain ⟨X₁, X₂, h₁, h₂, hd, hX₁₂⟩ := hk.exists_split
  have hX₁ : Uniform X₁ := fun x hx y hy ↦ hX x ((hX₁₂ x).mpr (.inl hx)) y ((hX₁₂ y).mpr (.inl hy))
  have hX₂ : Uniform X₂ := fun x hx y hy ↦ hX x ((hX₁₂ x).mpr (.inr hx)) y ((hX₁₂ y).mpr (.inr hy))
  obtain ⟨Y₁, hY₁⟩ := h.exists_image hM hN hX₁
  obtain ⟨Y₂, hY₂⟩ := h.exists_image hM hN hX₂
  obtain ⟨l₁, hl₁⟩ := exists_hasSize Y₁
  obtain ⟨l₂, hl₂⟩ := exists_hasSize Y₂
  obtain rfl := hc.unique ⟨X₁, Y₁, hX₁, hY₁, h₁, hl₁⟩ h hM hN
  obtain rfl := hc'.unique ⟨X₂, Y₂, hX₂, hY₂, h₂, hl₂⟩ h hM hN
  refine ⟨X, Y, hX, hY, hk, hl₁.union hl₂ (fun y hy hy' ↦ ?_) fun y ↦ ?_⟩
  · rw [← Φ.apply_symm_apply y] at hy hy'
    exact hd _ ((hY₁ _).mp hy) ((hY₂ _).mp hy')
  · rw [← Φ.apply_symm_apply y, hY, hY₁, hY₂, hX₁₂]

/-- The map `k ↦ l` respects the multiplication (compare Lemma 9.1 (iii) of the paper). -/
theorem mul {k k' : M} {l l' : N} (hc : Counts Φ k l) (hc' : Counts Φ k' l')
    (h : IsCompatible α Φ) (hM : RecursivelySaturated ℒₒᵣ M) (hN : RecursivelySaturated ℒₒᵣ N) :
    Counts Φ (k * k') (l * l') := by
  obtain ⟨X, Y, hX, hY, hk, hl⟩ := id hc
  by_cases hne : ∃ x₀, x₀ ∈ X
  swap
  · -- the empty set
    have hX₀ : X = 0 := mem_ext fun x ↦ by simpa using fun hx ↦ hne ⟨x, hx⟩
    subst hX₀
    obtain rfl := hk.unique hasSize_zero
    obtain rfl := hc.unique (counts_zero Φ) h hM hN
    simpa using counts_zero Φ
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨𝓥, h𝓥, h𝓥'⟩ := exists_indifferent_size hM X k'
  -- all pairs have the same type
  have hty (x : M) (hx : x ∈ X) (V : M) (hV : V ∈ 𝓥) (x' : M) (hx' : x' ∈ X) (V' : M)
      (hV' : V' ∈ 𝓥) : SameType ⟪x, V⟫ ⟪x', V'⟫ :=
    h𝓥'.2 V hV V' hV' x (lt_of_mem hx) x' (lt_of_mem hx') (hX x hx x' hx')
  have h𝓥u : Uniform 𝓥 := fun V hV V' hV' ↦ by
    simpa using (hty x₀ hx₀ V hV x₀ hx₀ V' hV').map (f := fun z ↦ π₂ z) (by show_definable)
  have hZ (z : M) : z ∈ X ×ʰᶠ 𝓥 ↔ π₁ z ∈ X ∧ π₂ z ∈ 𝓥 := mem_product_iff'
  have hZu : Uniform (X ×ʰᶠ 𝓥) := fun z hz z' hz' ↦ by
    have := hty _ ((hZ z).mp hz).1 _ ((hZ z).mp hz).2 _ ((hZ z').mp hz').1 _ ((hZ z').mp hz').2
    rwa [pair_unpair, pair_unpair] at this
  obtain ⟨Y₂, hY₂⟩ := h.exists_image hM hN h𝓥u
  obtain ⟨l₂, hl₂⟩ := exists_hasSize Y₂
  obtain rfl := hc'.unique ⟨𝓥, Y₂, h𝓥u, hY₂, h𝓥, hl₂⟩ h hM hN
  obtain ⟨R, hR⟩ := h.exists_image hM hN hZu
  obtain ⟨m, hm⟩ := exists_hasSize R
  -- the image of the product is in bijection with the product of the images
  obtain ⟨p₁, hp₁, hp₁'⟩ := h.exists_transport_uniform hM hN (f := fun z ↦ π₁ z)
    (by show_definable) hZu
  obtain ⟨p₂, hp₂, hp₂'⟩ := h.exists_transport_uniform hM hN (f := fun z ↦ π₂ z)
    (by show_definable) hZu
  have hR₁ (y : N) (hy : y ∈ R) : ∃ z ∈ X ×ʰᶠ 𝓥, Φ z = y :=
    ⟨Φ.symm y, (hR _).mp (by simpa using hy), by simp⟩
  have hm' : HasSize (Y ×ʰᶠ Y₂) m := by
    refine hm.image (f := fun v : Fin 1 → N ↦ ⟪p₁ (v 0), p₂ (v 0)⟫)
      (by show_definable [hp₁.app₁, hp₂.app₁]) ![] (fun y hy y' hy' hyy' ↦ ?_)
        fun y ↦ ⟨fun hy ↦ ?_, ?_⟩
    · obtain ⟨z, hz, rfl⟩ := hR₁ y hy
      obtain ⟨z', hz', rfl⟩ := hR₁ y' hy'
      replace hyy' : ⟪p₁ (Φ z), p₂ (Φ z)⟫ = ⟪p₁ (Φ z'), p₂ (Φ z')⟫ := hyy'
      rw [← hp₁' z hz, ← hp₂' z hz, ← hp₁' z' hz', ← hp₂' z' hz', pair_ext_iff,
        Φ.injective.eq_iff, Φ.injective.eq_iff] at hyy'
      rw [← pair_unpair z, ← pair_unpair z', hyy'.1, hyy'.2]
    · obtain ⟨h₁, h₂⟩ := mem_product_iff'.mp hy
      have hz : ⟪Φ.symm (π₁ y), Φ.symm (π₂ y)⟫ ∈ X ×ʰᶠ 𝓥 := (hZ _).mpr
        ⟨by simpa [← hY] using h₁, by simpa [← hY₂] using h₂⟩
      refine ⟨_, (hR _).mpr hz, ?_⟩
      change ⟪p₁ (Φ _), p₂ (Φ _)⟫ = y
      rw [← hp₁' _ hz, ← hp₂' _ hz]
      simp
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨z, hz, rfl⟩ := hR₁ y hy
      change ⟪p₁ (Φ z), p₂ (Φ z)⟫ ∈ Y ×ʰᶠ Y₂
      rw [← hp₁' z hz, ← hp₂' z hz, pair_mem_product_iff, hY, hY₂]
      exact (hZ z).mp hz
  obtain rfl := hm'.unique (hl.prod hl₂ fun z ↦ mem_product_iff')
  exact ⟨X ×ʰᶠ 𝓥, R, hZu, hR, hk.prod h𝓥 hZ, hm⟩

omit [Countable M] [Countable N] in
/-- The map `k ↦ l` is compatible with the automorphisms. -/
theorem map_aut {k : M} {l : N} (hc : Counts Φ k l) (h : IsCompatible α Φ) (g : aut M) :
    Counts Φ ((g : Equiv.Perm M) k) ((α g : Equiv.Perm N) l) := by
  obtain ⟨X, Y, hX, hY, hk, hl⟩ := hc
  have hmem {K : Type} [ORingStructure K] [K↓[ℒₒᵣ] ⊧* 𝗣𝗔] {g : Equiv.Perm K} (hg : g ∈ aut K)
      (x X : K) : g x ∈ g X ↔ x ∈ X :=
    DefPred.aut (P := fun v : Fin 2 → K ↦ v 0 ∈ v 1) (by show_definable) hg ![x, X]
  refine ⟨_, _, fun x hx y hy ↦ ?_, fun x ↦ ?_, hk.aut g.2, hl.aut (α g).2⟩
  · obtain ⟨x, rfl⟩ := (g : Equiv.Perm M).surjective x
    obtain ⟨y, rfl⟩ := (g : Equiv.Perm M).surjective y
    rw [hmem g.2] at hx hy
    exact (SameType.of_aut g.2 x).symm.trans ((hX x hx y hy).trans (.of_aut g.2 y))
  · obtain ⟨x, rfl⟩ := (g : Equiv.Perm M).surjective x
    rw [h.map_apply, hmem (α g).2, hmem g.2, hY]

end Counts

/-- **Theorem 9.2 of the paper.** In the situation of Section 8 there is an isomorphism `r` from
`M` to `N` with `r (g x) = α g (r x)` for all automorphisms `g` of `M`. For every `k` some uniform
set with `k` elements has an image with `r k` elements, and by `Counts.unique` this is true for
every uniform set with `k` elements. The paper allows finitely many constants in the language; here
there are none. -/
theorem IsCompatible.exists_ringEquiv (h : IsCompatible α Φ) (hM : RecursivelySaturated ℒₒᵣ M)
    (hN : RecursivelySaturated ℒₒᵣ N) :
    ∃ r : M ≃+* N, (∀ k, Counts Φ k (r k)) ∧ ∀ (g : aut M) (x : M),
      r ((g : Equiv.Perm M) x) = (α g : Equiv.Perm N) (r x) := by
  choose r hr using h.exists_counts hM hN
  choose r' hr' using h.symm.exists_counts hN hM
  have h₁ (k : M) : r' (r k) = k :=
    (hr' (r k)).unique ((hr k).symm h hM) h.symm hN hM
  have h₂ (l : N) : r (r' l) = l :=
    (hr (r' l)).unique ((hr' l).symm h.symm hN) h hM hN
  exact ⟨{ toFun := r, invFun := r', left_inv := h₁, right_inv := h₂
           map_add' := fun x y ↦ (hr _).unique ((hr x).add (hr y) h hM hN) h hM hN
           map_mul' := fun x y ↦ (hr _).unique ((hr x).mul (hr y) h hM hN) h hM hN },
    hr, fun g x ↦ (hr _).unique ((hr x).map_aut h g) h hM hN⟩

end P0031
