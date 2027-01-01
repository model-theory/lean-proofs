module

public import Formalized.P0109.General.Linear.PointGroup
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Group

/-!
# Definable subgroups and conjugates in groups of points

Let `S` be a group of points in a saturated o-minimal expansion of an ordered field, and let `H` be
a subgroup of `S` that is definable over a small set `D`. Let `r` be the largest dimension over `D`
of an element of `H`. We prove three finiteness theorems by counting dimensions.

* `finiteIndex_of_dim`: if all elements of `S` have at most the dimension `r`, then `H` has finite
  index in `S`.
* `definableOver_conj`: suppose that `z * g * z⁻¹` is definable over `D` for all elements `z` of `H`
  of dimension `r` over `D`. Then this is true for all elements `z` of `H`, and so `g` has only
  finitely many conjugates under `H`.
* `finite_commutators`: if every element `g` of `H` has this property over `D` and `g`, then there
  are only finitely many commutators of elements of `H`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set Filter Topology Cardinal CoordSpace

universe u v w

namespace P0109.General

variable {L : Language.{u, v}} {K : Type w} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [L.IsOrdered] [L.Structure K] [L.OrderedStructure K]
  [L.IsOMinimal K] {S : Type w} [Group S] {n : ℕ} [PointGroup L K S n] {κ : Cardinal.{w}}
  (hK : IsBig L K κ) {D : Set K} (hD : #D < κ) {H : Subgroup S}
  (hH : L.DefinableOver D fun s : S => s ∈ H) {r : ℕ}

/-- If an element is definable over `D` and `a`, and also over a larger set `D'` such that the
dimension of `a` over `D'` is not smaller than over `D`, then it is definable over `D`. -/
theorem definableOver_const_of_indep {D' : Set K} {a s : S} (hDD' : D ⊆ D')
    (h₁ : L.DefinableOver D' fun _ : K => s)
    (h₂ : L.DefinableOver (D ∪ crd (pt L K a)) fun _ : K => s)
    (h : dim L D (pt L K a) ≤ dim L D' (pt L K a)) : L.DefinableOver D fun _ : K => s :=
  crd_pt_subset_iff.1 (crd_subset_of_indep (hDD'.trans ((L.dcl K).le_closure _))
    (crd_pt_subset_iff.2 h₁) (crd_pt_subset_iff.2 h₂) h)

omit [LinearOrder K] [IsStrictOrderedRing K] [L.IsOrdered] [L.OrderedStructure K]
  [L.IsOMinimal K] in
theorem definableOver_const_self (D : Set K) (a : S) :
    L.DefinableOver (D ∪ crd (pt L K a)) fun _ : K => a :=
  definableOver_const_of_crd_subset subset_union_right

variable [OrderTopology K]

include hK hD hH

/-- Suppose that the conjugates of `g` by all elements of `H` of maximal dimension are definable
over `D`. Then all conjugates of `g` by elements of `H` are definable over `D`. -/
theorem definableOver_conj (hr : ∀ h ∈ H, dim L D (pt L K h) ≤ r)
    (hr' : ∃ h ∈ H, r ≤ dim L D (pt L K h)) {g : S} (hg : L.DefinableOver D fun _ : K => g)
    (h : ∀ z ∈ H, r ≤ dim L D (pt L K z) → L.DefinableOver D fun _ : K => z * g * z⁻¹) {y : S}
    (hy : y ∈ H) : L.DefinableOver D fun _ : K => y * g * y⁻¹ := by
  obtain ⟨h₀, hh₀, hh₀'⟩ := hr'
  obtain ⟨z, hz, hz'⟩ := exists_dim_pt_le hK hD (hK.mk_union_lt hD (hK.mk_crd_lt (pt L K y))) hH hh₀
  have hyD := definableOver_const_self (L := L) D y
  have hzD := definableOver_const_self (L := L) D z
  -- `z * y` has maximal dimension
  have h₁ : r ≤ dim L D (pt L K (z * y)) := by
    refine (hh₀'.trans hz').trans ((dim_mul_right hyD).symm.le.trans (dim_anti ?_))
    exact subset_union_left.trans ((L.dcl K).le_closure _)
  have h₂ := (h (z * y) (H.mul_mem hz hy) h₁).mono (subset_union_left (t := crd (pt L K z)))
  refine definableOver_const_of_indep subset_union_left ?_ ?_ ((hr z hz).trans (hh₀'.trans hz'))
  · exact (hyD.mul_pointGroup (hg.mono subset_union_left)).mul_pointGroup hyD.inv_pointGroup
  · have h₃ := (hzD.inv_pointGroup.mul_pointGroup h₂).mul_pointGroup hzD
    have h₄ : z⁻¹ * (z * y * g * (z * y)⁻¹) * z = y * g * y⁻¹ := by group
    simpa only [h₄] using h₃

/-- Under the hypotheses of `definableOver_conj` the element `g` has only finitely many conjugates
under `H`. -/
theorem finite_conj (hr : ∀ h ∈ H, dim L D (pt L K h) ≤ r)
    (hr' : ∃ h ∈ H, r ≤ dim L D (pt L K h)) {g : S} (hg : L.DefinableOver D fun _ : K => g)
    (h : ∀ z ∈ H, r ≤ dim L D (pt L K z) → L.DefinableOver D fun _ : K => z * g * z⁻¹) :
    {x | ∃ z ∈ H, z * g * z⁻¹ = x}.Finite := by
  have hg' : L.DefinableOver D fun _ : S × S => g := definableOver_const_of_const hg
  have h₁ : L.DefinableOver D fun x : S => ∃ z, z ∈ H ∧ z * g * z⁻¹ = x :=
    .exists_pointGroup (.and (hH.comp .snd) (.eq_pointGroup (by fun_prop) .fst))
  refine finite_of_crd_pt_subset hK hD h₁ ?_
  rintro _ ⟨z, hz, rfl⟩
  exact definableOver_conj hK hD hH hr hr' hg h hz

/-- If an element `g` of `H` has only finitely many conjugates under `H`, in the sense that they are
all definable over `D` and `g`, and this is true for all `g`, then there are only finitely many
commutators of elements of `H`. -/
theorem finite_commutators (hr : ∀ h ∈ H, dim L D (pt L K h) ≤ r)
    (hr' : ∃ h ∈ H, r ≤ dim L D (pt L K h))
    (h : ∀ g ∈ H, ∀ z ∈ H, L.DefinableOver (D ∪ crd (pt L K g)) fun _ : K => z * g * z⁻¹) :
    {x | ∃ a ∈ H, ∃ b ∈ H, a * b * a⁻¹ * b⁻¹ = x}.Finite := by
  -- commutators of independent elements are definable over `D`
  have key : ∀ g ∈ H, ∀ k ∈ H, r ≤ dim L (D ∪ crd (pt L K g)) (pt L K k) →
      L.DefinableOver D fun _ : K => g * k * g⁻¹ * k⁻¹ := by
    intro g hg k hk hgk
    refine definableOver_const_of_indep (a := k) subset_union_left ?_ ?_ ((hr k hk).trans hgk)
    · have h₁ := (definableOver_const_self (L := L) D g).mul_pointGroup (h g hg k hk).inv_pointGroup
      have h₂ : g * (k * g * k⁻¹)⁻¹ = g * k * g⁻¹ * k⁻¹ := by group
      simpa only [h₂] using h₁
    · exact (h k hk g hg).mul_pointGroup (definableOver_const_self (L := L) D k).inv_pointGroup
  have h₁ : ∀ g ∈ H, ∀ y ∈ H, L.DefinableOver D fun _ : K => g * y * g⁻¹ * y⁻¹ := by
    intro g hg y hy
    obtain ⟨h₀, hh₀, hh₀'⟩ := hr'
    obtain ⟨k, hk, hk'⟩ := exists_dim_pt_le hK hD (hK.mk_union_lt (hK.mk_union_lt hD
      (hK.mk_crd_lt (pt L K g))) (hK.mk_crd_lt (pt L K y))) hH hh₀
    have hkr := hh₀'.trans hk'
    have hgk : r ≤ dim L (D ∪ crd (pt L K g)) (pt L K k) :=
      hkr.trans (dim_anti (subset_union_left.trans ((L.dcl K).le_closure _)))
    have hgyk : r ≤ dim L (D ∪ crd (pt L K g)) (pt L K (y * k)) := by
      refine (hkr.trans (dim_mul_left (definableOver_const_self (L := L) _ y)).symm.le).trans
        (dim_anti (subset_union_left.trans ((L.dcl K).le_closure _)))
    have h₂ := key g hg k hk hgk
    have h₃ := key g hg (y * k) (H.mul_mem hy hk) hgyk
    -- the conjugate of the commutator of `g` and `k` by `y`
    have h₄ : L.DefinableOver D fun _ : K => y * (g * k * g⁻¹ * k⁻¹) * y⁻¹ := by
      refine (h _ ?_ y hy).mono_dcl (union_subset ((L.dcl K).le_closure _) (crd_pt_subset_iff.2 h₂))
      exact H.mul_mem (H.mul_mem (H.mul_mem hg hk) (H.inv_mem hg)) (H.inv_mem hk)
    have h₅ : g * (y * k) * g⁻¹ * (y * k)⁻¹ * (y * (g * k * g⁻¹ * k⁻¹) * y⁻¹)⁻¹ =
        g * y * g⁻¹ * y⁻¹ := by group
    simpa only [h₅] using h₃.mul_pointGroup h₄.inv_pointGroup
  have h₂ : L.DefinableOver D fun x : S => ∃ a, a ∈ H ∧ ∃ b, b ∈ H ∧ a * b * a⁻¹ * b⁻¹ = x :=
    .exists_pointGroup (.and (hH.comp .snd) (.exists_pointGroup (.and (hH.comp .snd)
      (.eq_pointGroup (by fun_prop) (by fun_prop)))))
  refine finite_of_crd_pt_subset hK hD h₂ ?_
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact h₁ a ha b hb

variable [DefinableField L K]

/-- **Subgroups of full dimension have finite index.** Suppose that all elements of `S` have at most
the dimension `r` over `D`, and that `H` has an element of this dimension. -/
theorem finiteIndex_of_dim (hr : ∀ s : S, dim L D (pt L K s) ≤ r)
    (hr' : ∃ h ∈ H, r ≤ dim L D (pt L K h)) : H.FiniteIndex := by
  -- choose a representative of every coset in a definable way
  let E : S → Set (Fin n → K) := fun g => {y | ∃ s, pt L K s = y ∧ g⁻¹ * s ∈ H}
  have hE : L.DefinableOver D E := by
    refine .ofPred (.exists_pointGroup (.and (by fun_prop) (hH.comp ?_)))
    fun_prop
  let rep : S → S := fun g => ofPt L S (pickTuple (E g))
  have hrep : L.DefinableOver D rep := .ofPoint (definableOver_pickTuple hE)
  have hmem : ∀ g, g⁻¹ * rep g ∈ H := by
    intro g
    have h₁ : L.IsDefinableSetOver (univ : Set K) (E g) := by
      have h₂ : L.DefinableOver (univ : Set K) fun _ : Fin n → K => g :=
        definableOver_const_of_crd_subset (K := K) (subset_univ _) |> definableOver_const_of_const
      exact DefinableOver.isDefinableSetOver (hE.mono (subset_univ D)) h₂
    obtain ⟨s, hs, hs'⟩ := pickTuple_mem h₁ ⟨pt L K g, g, rfl, by simp⟩
    have h₃ : rep g = s := by
      change ofPt L S (pickTuple (E g)) = s
      rw [← hs, ofPt_pt]
    rwa [h₃]
  have hcoset : ∀ g p, p ∈ H → rep (g * p) = rep g := by
    intro g p hp
    have h₁ : E (g * p) = E g := by
      ext y
      refine exists_congr fun s => and_congr_right fun _ => ?_
      rw [mul_inv_rev, mul_assoc]
      exact H.mul_mem_cancel_left (H.inv_mem hp)
    exact congrArg (fun A => ofPt L S (pickTuple A)) h₁
  -- the representatives are definable over `D`
  have h₁ : ∀ g, L.DefinableOver D fun _ : K => rep g := by
    intro g
    obtain ⟨h₀, hh₀, hh₀'⟩ := hr'
    obtain ⟨p, hp, hp'⟩ := exists_dim_pt_le hK hD (hK.mk_union_lt hD (hK.mk_crd_lt (pt L K g)))
      hH hh₀
    have hrepc : ∀ g, L.DefinableOver (D ∪ crd (pt L K g)) fun _ : K => rep g := fun g =>
      (hrep.mono subset_union_left).comp (definableOver_const_self (L := L) D g)
    refine definableOver_const_of_indep (a := g * p) subset_union_left (hrepc g) ?_ ?_
    · have h₂ := hrepc (g * p)
      rwa [hcoset g p hp] at h₂
    · rw [dim_mul_left (definableOver_const_self (L := L) D g)]
      exact (hr _).trans (hh₀'.trans hp')
  have h₂ : {x | ∃ g, rep g = x}.Finite := by
    refine finite_of_crd_pt_subset hK hD (.exists_pointGroup (.eq_pointGroup (hrep.comp .snd) .fst))
      ?_
    rintro _ ⟨g, rfl⟩
    exact h₁ g
  -- so there are finitely many cosets
  have h₃ : Finite (S ⧸ H) := by
    have : Finite {x | ∃ g, rep g = x} := h₂
    let q : S ⧸ H → {x | ∃ g, rep g = x} := fun c => ⟨rep c.out, _, rfl⟩
    refine Finite.of_injective q fun c c' hcc' => ?_
    have h₄ : rep c.out = rep c'.out := congrArg Subtype.val hcc'
    have h₅ := H.mul_mem (hmem c.out) (H.inv_mem (hmem c'.out))
    rw [h₄, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at h₅
    rw [← c.out_eq', ← c'.out_eq']
    exact QuotientGroup.eq.2 h₅
  exact Subgroup.finiteIndex_of_finite_quotient

end P0109.General
