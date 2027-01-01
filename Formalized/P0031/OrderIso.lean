module

public import Formalized.P0031.Cuts
public import Formalized.P0031.Images

/-!
# P0031: from galaxies to elements

This file corresponds to Step 4 of the proof of Proposition 6.1 of the paper. Two elements of a
model of Peano arithmetic belong to the same *galaxy* if they have standard distance. Suppose that
we have a correspondence `R` between the galaxies of the nonstandard elements of `M` and of `N` that
preserves the order and is compatible with an isomorphism `α` of the automorphism groups. Then there
is a bijection `Φ : M → N` that preserves the order and is compatible with `α`
(`P0031.exists_isCompatible_of_rel`). For every orbit of the group on the galaxies we choose one
element, we map it to an element of the corresponding galaxy, and we extend this map with the
automorphisms and with steps of standard length.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0031

variable {M N : Type} [ORingStructure M] [ORingStructure N]
  [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] [N↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- Two elements that are bounded by each other, up to natural numbers, have standard distance. -/
theorem exists_add_eq_add {a b : M} (h : ∃ n : ℕ, a ≤ b + n) (h' : ∃ n : ℕ, b ≤ a + n) :
    ∃ i j : ℕ, a + i = b + j := by
  obtain ⟨n, h⟩ := h
  obtain ⟨n', h'⟩ := h'
  rcases le_total a b with h₁ | h₁
  · obtain ⟨t, rfl⟩ := exists_add_of_le h₁
    obtain ⟨t, rfl⟩ := eq_nat_of_le_nat (le_of_add_le_add_left h')
    exact ⟨t, 0, by simp⟩
  · obtain ⟨t, rfl⟩ := exists_add_of_le h₁
    obtain ⟨t, rfl⟩ := eq_nat_of_le_nat (le_of_add_le_add_left h)
    exact ⟨0, t, by simp⟩

theorem exists_le_add_of_eq {a b : M} {i j : ℕ} (h : a + i = b + j) :
    (∃ n : ℕ, a ≤ b + n) ∧ ∃ n : ℕ, b ≤ a + n :=
  ⟨⟨j, h ▸ le_self_add⟩, ⟨i, h ▸ le_self_add⟩⟩

theorem isNonstandardElement_of_add_eq {a b : M} (ha : IsNonstandardElement a) {i j : ℕ}
    (h : a + i = b + j) : IsNonstandardElement b := fun n ↦ by
  by_contra! hb
  have h₁ : a + i ≤ ((n + j : ℕ) : M) := by
    rw [h]
    push_cast
    exact add_le_add_left hb _
  exact (ha (n + j)).not_ge (le_self_add.trans h₁)

/-- If two automorphisms map `y` to elements of standard distance, then the images are equal. -/
theorem apply_eq_apply_of_add_eq {f f' : Equiv.Perm M} (hf : f ∈ aut M) (hf' : f' ∈ aut M) {y : M}
    {i j : ℕ} (h : f y + i = f' y + j) : f y = f' y := by
  have h₁ := congrArg (fun a ↦ f'⁻¹ a) h
  have hf₁ := inv_mem hf'
  rw [hf₁.1, hf₁.1, aut_natCast hf₁, aut_natCast hf₁, show f'⁻¹ (f' y) = y by simp] at h₁
  obtain ⟨h₂, h₃⟩ := exists_le_add_of_eq h₁
  have h₄ := apply_eq_of_le_add (mul_mem hf₁ hf) (y := y) h₂ h₃
  rwa [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq] at h₄

/-- If `a'` lies far above `a`, then the elements at a standard distance from `a'` lie above the
elements at a standard distance from `a`. -/
theorem lt_of_not_exists_le_add {a a' x x' : M} {i j i' j' : ℕ} (h : a + i = x + j)
    (h' : a' + i' = x' + j') (hfar : ¬∃ n : ℕ, a' ≤ a + n) : x < x' := by
  push Not at hfar
  refine lt_of_add_lt_add_right (a := (j' : M)) ?_
  calc x + j' ≤ x + j + j' := add_le_add_left le_self_add _
    _ = a + ((i + j' : ℕ) : M) := by rw [← h]; push_cast; rw [add_assoc]
    _ < a' := hfar _
    _ ≤ a' + i' := le_self_add
    _ = x' + j' := h'

theorem lt_iff_of_add_eq {a x x' : M} {i j i' j' : ℕ} (h : a + i = x + j)
    (h' : a + i' = x' + j') : x < x' ↔ i + j' < i' + j := by
  have h₁ : x + (j + j') = a + ((i + j' : ℕ) : M) := by
    push_cast
    rw [← add_assoc, ← h, add_assoc]
  have h₂ : x' + (j + j') = a + ((i' + j : ℕ) : M) := by
    push_cast
    rw [add_comm (j : M), ← add_assoc, ← h', add_assoc]
  rw [← add_lt_add_iff_right ((j : M) + j'), h₁, h₂, add_lt_add_iff_left]
  exact Nat.cast_lt

/-- **Step 4 of the proof of Proposition 6.1 of the paper.** The relation `R y z` says that the
galaxies of the nonstandard elements `y` and `z` correspond to each other. We suppose that every
galaxy of `M` and of `N` occurs, that the correspondence preserves the order of the galaxies, and
that it is compatible with `α`. Then there is a bijection `Φ` that preserves the order and is
compatible with `α`. -/
theorem exists_isCompatible_of_rel (α : aut M ≃* aut N) (R : M → N → Prop)
    (hR : ∀ y z, R y z → IsNonstandardElement y ∧ IsNonstandardElement z)
    (hl : ∀ y, IsNonstandardElement y → ∃ z, R y z)
    (hr : ∀ z, IsNonstandardElement z → ∃ y, R y z)
    (hle : ∀ y z y' z', R y z → R y' z' → ((∃ n : ℕ, y ≤ y' + n) ↔ ∃ n : ℕ, z ≤ z' + n))
    (hg : ∀ (g : aut M) y z, R y z → R ((g : Equiv.Perm M) y) ((α g : Equiv.Perm N) z)) :
    ∃ Φ : M ≃ N, IsCompatible α Φ := by
  classical
  -- the orbits of the group on the galaxies, and a representative `ρ x` for each orbit
  let S : Setoid M :=
    { r := fun y x ↦ ∃ g : aut M, ∃ i j : ℕ, (g : Equiv.Perm M) y + i = x + j
      iseqv :=
        { refl := fun y ↦ ⟨1, 0, 0, rfl⟩
          symm := by
            rintro y x ⟨g, i, j, h⟩
            refine ⟨g⁻¹, j, i, (g : Equiv.Perm M).injective ?_⟩
            rw [g.2.1, g.2.1, aut_natCast g.2, aut_natCast g.2]
            change (g : Equiv.Perm M) ((g : Equiv.Perm M)⁻¹ x) + j = _
            rw [show (g : Equiv.Perm M) ((g : Equiv.Perm M)⁻¹ x) = x by simp, h]
          trans := by
            rintro y x x' ⟨g, i, j, h⟩ ⟨g', i', j', h'⟩
            refine ⟨g' * g, i + i', j' + j, ?_⟩
            have h₁ := congrArg (g' : Equiv.Perm M) h
            rw [g'.2.1, g'.2.1, aut_natCast g'.2, aut_natCast g'.2] at h₁
            change (g' : Equiv.Perm M) ((g : Equiv.Perm M) y) + _ = _
            push_cast
            rw [← add_assoc, h₁, add_right_comm, h', add_assoc] } }
  let ρ (x : M) : M := (Quotient.mk S x).out
  have hρ (x : M) : ∃ g : aut M, ∃ i j : ℕ, (g : Equiv.Perm M) (ρ x) + i = x + j :=
    Quotient.exact (Quotient.out_eq (Quotient.mk S x))
  have hρeq {x x' : M} (h : ∃ g : aut M, ∃ i j : ℕ, (g : Equiv.Perm M) x + i = x' + j) :
      ρ x = ρ x' := congrArg Quotient.out (Quotient.sound (s := S) h)
  have haut {K : Type} [ORingStructure K] [K↓[ℒₒᵣ] ⊧* 𝗣𝗔] (g : aut K) {y : K}
      (hy : IsNonstandardElement y) : IsNonstandardElement ((g : Equiv.Perm K) y) := fun n ↦ by
    rw [← aut_natCast g.2, aut_lt g.2]
    exact hy n
  have hρn {x : M} (hx : IsNonstandardElement x) : IsNonstandardElement (ρ x) := by
    obtain ⟨g, i, j, h⟩ := hρ x
    have h₁ := haut g⁻¹ (isNonstandardElement_of_add_eq hx h.symm)
    change IsNonstandardElement ((g : Equiv.Perm M)⁻¹ ((g : Equiv.Perm M) (ρ x))) at h₁
    simpa using h₁
  choose! w hw using hl
  -- the graph of the map `Φ`
  let Γ (x : M) (z : N) : Prop := (∃ n : ℕ, x = n ∧ z = n) ∨ IsNonstandardElement x ∧
    ∃ g : aut M, ∃ i j : ℕ, (g : Equiv.Perm M) (ρ x) + i = x + j ∧
      (α g : Equiv.Perm N) (w (ρ x)) + i = z + j
  have hstd {K : Type} [ORingStructure K] [K↓[ℒₒᵣ] ⊧* 𝗣𝗔] (x : K) :
      (∃ n : ℕ, x = n) ∨ IsNonstandardElement x := by
    by_cases h : IsNonstandardElement x
    · exact .inr h
    · obtain ⟨n, hn⟩ := not_forall.mp h
      exact .inl (eq_nat_of_le_nat (not_lt.mp hn))
  have htotal (x : M) : ∃ z, Γ x z := by
    rcases hstd x with ⟨n, rfl⟩ | hx
    · exact ⟨n, .inl ⟨n, rfl, rfl⟩⟩
    · obtain ⟨g, i, j, h⟩ := hρ x
      have h₁ := haut (α g) (hR _ _ (hw _ (hρn hx))).2
      obtain ⟨z, hz⟩ := exists_add_of_le ((h₁ j).le.trans (le_self_add (b := (i : N))))
      exact ⟨z, .inr ⟨hx, g, i, j, h, hz.trans (add_comm _ _)⟩⟩
  have hsurj (z : N) : ∃ x, Γ x z := by
    rcases hstd z with ⟨n, rfl⟩ | hz
    · exact ⟨n, .inl ⟨n, rfl, rfl⟩⟩
    · obtain ⟨y, hyz⟩ := hr z hz
      have hy := (hR y z hyz).1
      obtain ⟨g, i, j, h⟩ := hρ y
      have h₁ := hg g _ _ (hw _ (hρn hy))
      obtain ⟨h₂, h₃⟩ := exists_le_add_of_eq h
      obtain ⟨i', j', h₄⟩ := exists_add_eq_add ((hle _ _ _ _ h₁ hyz).mp h₂)
        ((hle _ _ _ _ hyz h₁).mp h₃)
      have h₅ := haut g (hρn hy)
      obtain ⟨x, hx⟩ := exists_add_of_le ((h₅ j').le.trans (le_self_add (b := (i' : M))))
      rw [add_comm] at hx
      have h₆ : (g : Equiv.Perm M) (ρ y) + i' = x + j' := by rw [add_comm, hx, add_comm]
      have h₇ : ρ x = ρ y := by
        refine (hρeq ⟨g, i', j', h₆⟩).symm.trans (hρeq (hρ y))
      exact ⟨x, .inr ⟨isNonstandardElement_of_add_eq h₅ h₆, g, i', j', by rwa [h₇], by rwa [h₇]⟩⟩
  have hmono {x x' : M} {z z' : N} (h : Γ x z) (h' : Γ x' z') : x < x' ↔ z < z' := by
    rcases h with ⟨n, rfl, rfl⟩ | ⟨hx, g, i, j, h₁, h₂⟩ <;>
      rcases h' with ⟨n', rfl, rfl⟩ | ⟨hx', g', i', j', h₃, h₄⟩
    · simp
    · have h₅ := haut (α g') (hR _ _ (hw _ (hρn hx'))).2
      exact iff_of_true (hx' n) (isNonstandardElement_of_add_eq h₅ h₄ n)
    · have h₅ := haut (α g) (hR _ _ (hw _ (hρn hx))).2
      exact iff_of_false (hx n').not_gt (isNonstandardElement_of_add_eq h₅ h₂ n').not_gt
    · have hac := hg g _ _ (hw _ (hρn hx))
      have hac' := hg g' _ _ (hw _ (hρn hx'))
      have hA := hle _ _ _ _ hac hac'
      have hB := hle _ _ _ _ hac' hac
      by_cases h₅ : ∃ n : ℕ, (g' : Equiv.Perm M) (ρ x') ≤ (g : Equiv.Perm M) (ρ x) + n
      swap
      · exact iff_of_true (lt_of_not_exists_le_add h₁ h₃ h₅)
          (lt_of_not_exists_le_add h₂ h₄ (hB.not.mp h₅))
      by_cases h₆ : ∃ n : ℕ, (g : Equiv.Perm M) (ρ x) ≤ (g' : Equiv.Perm M) (ρ x') + n
      swap
      · exact iff_of_false (lt_of_not_exists_le_add h₃ h₁ h₆).not_gt
          (lt_of_not_exists_le_add h₄ h₂ (hA.not.mp h₆)).not_gt
      -- now `x` and `x'` belong to the same galaxy, and so the representatives are equal
      obtain ⟨k, l, h₇⟩ := exists_add_eq_add h₆ h₅
      have h₈ : ρ x = ρ x' := by
        refine (hρeq (hρ x)).symm.trans (Eq.trans (hρeq ?_) (hρeq (hρ x')))
        refine ⟨g'⁻¹ * g, k, l, (g' : Equiv.Perm M).injective ?_⟩
        rw [g'.2.1, g'.2.1, aut_natCast g'.2, aut_natCast g'.2, ← h₇]
        change (g' : Equiv.Perm M) ((g' : Equiv.Perm M)⁻¹ ((g : Equiv.Perm M) (ρ x))) + _ = _
        simp
      obtain ⟨k', l', h₉⟩ := exists_add_eq_add (hA.mp h₆) (hB.mp h₅)
      rw [← h₈] at h₃ h₄ h₇ h₉
      rw [← apply_eq_apply_of_add_eq g.2 g'.2 h₇] at h₃
      rw [← apply_eq_apply_of_add_eq (α g).2 (α g').2 h₉] at h₄
      exact (lt_iff_of_add_eq h₁ h₃).trans (lt_iff_of_add_eq h₂ h₄).symm
  have hunique {x : M} {z z' : N} (h : Γ x z) (h' : Γ x z') : z = z' := by
    rcases lt_trichotomy z z' with h₁ | h₁ | h₁
    exacts [absurd ((hmono h h').mpr h₁) (_root_.lt_irrefl x), h₁,
      absurd ((hmono h' h).mpr h₁) (_root_.lt_irrefl x)]
  choose φ hφ using htotal
  have hinj : Function.Injective φ := fun x x' h ↦ by
    have h₁ := (hmono (hφ x) (hφ x')).not.mpr (h ▸ _root_.lt_irrefl _)
    have h₂ := (hmono (hφ x') (hφ x)).not.mpr (h ▸ _root_.lt_irrefl _)
    exact (not_lt.mp h₂).antisymm (not_lt.mp h₁)
  have hφsurj : Function.Surjective φ := fun z ↦ by
    obtain ⟨x, hx⟩ := hsurj z
    exact ⟨x, hunique (hφ x) hx⟩
  refine ⟨Equiv.ofBijective φ ⟨hinj, hφsurj⟩, fun x y ↦ (hmono (hφ x) (hφ y)).symm, fun g x ↦ ?_⟩
  refine hunique (hφ _) ?_
  change Γ ((g : Equiv.Perm M) x) ((α g : Equiv.Perm N) (φ x))
  rcases hφ x with ⟨n, hx, hz⟩ | ⟨hx, g', i, j, h₁, h₂⟩
  · exact .inl ⟨n, by rw [hx, aut_natCast g.2], by rw [hz, aut_natCast (α g).2]⟩
  · have h₃ : ρ ((g : Equiv.Perm M) x) = ρ x := (hρeq ⟨g, 0, 0, rfl⟩).symm
    refine .inr ⟨haut g hx, g * g', i, j, ?_, ?_⟩
    · rw [h₃, ← aut_natCast g.2 i, ← aut_natCast g.2 j, ← g.2.1, ← h₁, g.2.1]
      rfl
    · rw [h₃, map_mul, ← aut_natCast (α g).2 i, ← aut_natCast (α g).2 j, ← (α g).2.1, ← h₂,
        (α g).2.1]
      rfl

end P0031
