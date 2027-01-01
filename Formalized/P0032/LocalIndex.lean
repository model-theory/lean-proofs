module

public import Formalized.P0032.Segments
public import Formalized.P0032.StrongCut

/-!
# P0032: subgroups of small index near the identity

This file corresponds to Section 3.3 of the paper. Let `M` be a countable recursively saturated
model of Peano arithmetic, and let `H` be a subgroup of `aut M` of index less than the continuum.
Then there is an element `a` such that `H` contains all automorphisms that fix `a` and all elements
up to some nonstandard element. This is Proposition 3.6 of the paper
(`P0032.exists_forall_germTrivial_mem`).
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic Topology
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinal

namespace P0032

/-- The preimage of a subgroup has at most as many cosets as the subgroup. -/
theorem mk_quotient_comap_le {A B : Type} [Group A] [Group B] (f : A →* B) (H : Subgroup B) :
    #(A ⧸ H.comap f) ≤ #(B ⧸ H) := by
  refine Cardinal.mk_le_of_injective
    (f := Quotient.map' (s₁ := QuotientGroup.leftRel _) (s₂ := QuotientGroup.leftRel _) f ?_) ?_
  · intro x y h
    rw [QuotientGroup.leftRel_apply] at h ⊢
    simpa using h
  · intro x y
    induction x using Quotient.inductionOn
    induction y using Quotient.inductionOn
    intro h
    have h₁ := QuotientGroup.eq.mp h
    refine QuotientGroup.eq.mpr ?_
    simpa using h₁

/-- A larger subgroup has at most as many cosets. -/
theorem mk_quotient_le_of_le {A : Type} [Group A] {H U : Subgroup A} (h : H ≤ U) :
    #(A ⧸ U) ≤ #(A ⧸ H) :=
  Cardinal.mk_le_of_surjective (f := Subgroup.quotientMapOfLE h) fun x ↦ by
    induction x using QuotientGroup.induction_on with
    | H x => exact ⟨(x : A ⧸ H), rfl⟩

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] [Countable M]

/-- **Step 1** of the proof of Proposition 3.6: for every nonstandard `d` the group `H ∩ K_d` is
open in `K_d`. -/
theorem exists_forall_stab_Iic_mem (hM : RecursivelySaturated ℒₒᵣ M) {H : Subgroup (aut M)}
    (hH : #(aut M ⧸ H) < 𝔠) {d : M} (hd : IsNonstandardElement d) :
    ∃ b : M, ∀ g : aut M, (g : Equiv.Perm M) ∈ stab (Set.Iic d) →
      (g : Equiv.Perm M) b = b → g ∈ H := by
  let _ : TopologicalSpace M := ⊥
  have : DiscreteTopology M := ⟨rfl⟩
  obtain ⟨I, hI, hdI, hsmall⟩ := exists_isCut_smallIndex hM hd
  have h₁ := hsmall (H.comap (Subgroup.inclusion (stab_le_aut I)))
    ((mk_quotient_comap_le _ H).trans_lt hH)
  obtain ⟨b, hb⟩ := (isOpen_iff_exists_stabilizer (stab_le_aut I)).mp h₁
  refine ⟨b, fun g hg hgb ↦ ?_⟩
  have h₂ : (g : Equiv.Perm M) ∈ stab I := stab_anti (fun i hi ↦ by
    refine not_lt.mp fun h ↦ hdI (hI.lt_mem hi h)) hg
  exact hb ⟨g, h₂⟩ hgb

/-- **Step 2** of the proof of Proposition 3.6: elements of the closure of `H` normalize the group
`H ∩ T`. -/
theorem conj_mem_of_mem_closure (hM : RecursivelySaturated ℒₒᵣ M) {H : Subgroup (aut M)}
    (hH : #(aut M ⧸ H) < 𝔠) {u t : aut M}
    (hu : ∀ a : M, ∃ h ∈ H, (h : Equiv.Perm M) a = (u : Equiv.Perm M) a)
    (ht : GermTrivial (t : Equiv.Perm M)) (htH : t ∈ H) : u * t * u⁻¹ ∈ H := by
  obtain ⟨d, hd, ht⟩ := ht
  obtain ⟨b, hb⟩ := exists_forall_stab_Iic_mem hM hH (aut_isNonstandardElement u.2 hd)
  -- some element `h` of `H` agrees with `u` at `d` and at the elements that belong to `b`
  set b' := (u : Equiv.Perm M)⁻¹ b with hb'
  obtain ⟨h, hh, hhu⟩ := hu ⟪d, ⟪b', (t : Equiv.Perm M) b'⟫⟫
  simp only [aut_pair h.2, aut_pair u.2, pair_ext_iff] at hhu
  obtain ⟨h₁, h₂, h₃⟩ := hhu
  have hub : (u : Equiv.Perm M) b' = b := by simp [hb']
  have hhb : (h : Equiv.Perm M)⁻¹ b = b' := by rw [← hub, ← h₂]; simp
  have hs := conj_mem_stab_Iic ht u.2
  have hr := conj_mem_stab_Iic ht h.2
  rw [h₁] at hr
  have h₄ : (h * t * h⁻¹)⁻¹ * (u * t * u⁻¹) ∈ H := by
    refine hb _ (mul_mem (inv_mem hr) hs) ?_
    change (h * t * h⁻¹ : Equiv.Perm M)⁻¹ ((u : Equiv.Perm M) ((t : Equiv.Perm M) b')) = b
    rw [Equiv.Perm.inv_eq_iff_eq, ← h₃]
    change _ = (h : Equiv.Perm M) ((t : Equiv.Perm M) ((h : Equiv.Perm M)⁻¹ b))
    rw [hhb]
  have h₅ := H.mul_mem (H.mul_mem (H.mul_mem hh htH) (H.inv_mem hh)) h₄
  rwa [mul_inv_cancel_left] at h₅

/-- **Proposition 3.6 of the paper.** A subgroup of index less than the continuum contains the group
`T ∩ G_a` for some element `a`. -/
theorem exists_forall_germTrivial_mem (hM : RecursivelySaturated ℒₒᵣ M) (H : Subgroup (aut M))
    (hH : #(aut M ⧸ H) < 𝔠) : ∃ a : M, ∀ g : aut M, GermTrivial (g : Equiv.Perm M) →
      (g : Equiv.Perm M) a = a → g ∈ H := by
  let _ : TopologicalSpace M := ⊥
  have : DiscreteTopology M := ⟨rfl⟩
  -- the closure of `H` is open
  have hU := Subgroup.isOpen_of_isClosed_of_mk_quotient_lt H.topologicalClosure
    H.isClosed_topologicalClosure ((mk_quotient_le_of_le H.le_topologicalClosure).trans_lt hH)
  obtain ⟨a, ha⟩ := (isOpen_iff_exists_stabilizer le_rfl).mp hU
  have hdense {u : aut M} (hu : u ∈ H.topologicalClosure) (b : M) :
      ∃ h ∈ H, (h : Equiv.Perm M) b = (u : Equiv.Perm M) b := by
    obtain ⟨h, h₁, h₂⟩ := mem_closure_iff.mp hu _ (isOpen_setOf_apply_eq (aut M) b
      ((u : Equiv.Perm M) b)) rfl
    exact ⟨h, h₂, h₁⟩
  refine ⟨a, fun g ⟨d, hd, hg⟩ hga ↦ ?_⟩
  -- the group `H ∩ K_d ∩ G_a` is an open normal subgroup of `K_d ∩ G_a`
  let ι : stab (insert a (Set.Iic d)) →* aut M := Subgroup.inclusion (stab_le_aut _)
  have hι (x : stab (insert a (Set.Iic d))) : (ι x : Equiv.Perm M) ∈ stab (Set.Iic d) :=
    stab_anti (Set.subset_insert _ _) x.2
  obtain ⟨b, hb⟩ := exists_forall_stab_Iic_mem hM hH hd
  have hopen : IsOpen (H.comap ι : Set (stab (insert a (Set.Iic d)))) :=
    (isOpen_iff_exists_stabilizer (stab_le_aut _)).mpr ⟨b, fun x hx ↦ hb (ι x) (hι x) hx⟩
  have hnormal : (H.comap ι).Normal := ⟨fun x hx y ↦ conj_mem_of_mem_closure hM hH
    (hdense (ha (ι y) (apply_of_mem_stab y.2 (Set.mem_insert _ _)))) ⟨d, hd, hι x⟩ hx⟩
  have htop := eq_top_of_isOpen_of_normal hM d a (H.comap ι) hopen
  have hgL : (g : Equiv.Perm M) ∈ stab (insert a (Set.Iic d)) := mem_stab_iff.mpr ⟨g.2, by
    rintro x (rfl | hx)
    exacts [hga, apply_of_mem_stab hg hx]⟩
  have h₁ : (⟨g, hgL⟩ : stab (insert a (Set.Iic d))) ∈ H.comap ι := htop ▸ Subgroup.mem_top _
  exact h₁

end P0032
