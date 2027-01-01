module

public import Formalized.P0111.Geometry
public import Formalized.P0111.Dimension
public import Formalized.Common.CountablyCategorical
public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup

/-!
# P0111: the action of the automorphisms on points and lines

Let `𝕄` be a graph with a geometry `Ω` (see `P0111.Geometry`). This file contains

* the invariance of all notions for structures of points and lines under automorphisms of `𝕄`;
* compactness for automorphisms, where the conditions depend on finitely many elements of `Ω`
  (`P0111.Geometry.exists_mem_fixGroup_of_finite`);
* homogeneity for small strong sets (`P0111.Geometry.exists_smul_eq_of_small`) and for the union of
  two independent sets (`P0111.Geometry.exists_smul_eq_of_ind`).
-/

@[expose] public section

namespace P0111

open Finset Str FirstOrder FirstOrder.Language

open scoped FirstOrder.Language.AutGroup Pointwise

namespace Geometry

variable {𝕄 Ω : Type 1} [Language.graph.Structure 𝕄] [Geometry 𝕄 Ω]

local notation "𝓢" => Geometry.str (𝕄 := 𝕄) (Ω := Ω)

local notation "G" => 𝕄 ≃[Language.graph] 𝕄

/-! ### Invariance -/

section Invariance

variable {A B C P : Set Ω} {σ : 𝕄 ≃[Language.graph] 𝕄} {x y : Ω}

theorem image_smul_univ (σ : G) : (fun z : Ω => σ • z) '' Set.univ = Set.univ :=
  Set.image_univ_of_surjective (MulAction.surjective σ)

theorem lev_smul (σ : G) (x : Ω) : (𝓢).lev (σ • x) = (𝓢).lev x :=
  (isoOn_smul σ).lev x (Set.mem_univ x)

theorem inc_smul : (𝓢).I (σ • x) (σ • y) ↔ (𝓢).I x y :=
  (isoOn_smul σ).inc x (Set.mem_univ x) y (Set.mem_univ y)

theorem adj_smul : (𝓢).R (σ • x) (σ • y) ↔ (𝓢).R x y :=
  (isoOn_smul σ).adj x (Set.mem_univ x) y (Set.mem_univ y)

theorem strongIn_smul : (𝓢).StrongIn Set.univ (σ • A) ↔ (𝓢).StrongIn Set.univ A := by
  have h := (isoOn_smul (𝕄 := 𝕄) (Ω := Ω) σ).strongIn_image subset_rfl (Set.subset_univ A)
  rwa [image_smul_univ] at h

theorem fullySupported_smul (h : (𝓢).FullySupported C x y) :
    (𝓢).FullySupported (σ • C) (σ • x) (σ • y) := fun i hi => by
  obtain ⟨l, hl, hli, hxl, hyl⟩ := h i hi
  exact ⟨σ • l, Set.smul_mem_smul_set hl, (lev_smul σ l).trans hli, inc_smul.2 hxl, inc_smul.2 hyl⟩

theorem smul_cl_subset (σ : G) (P : Set Ω) : σ • (𝓢).cl P ⊆ (𝓢).cl (σ • P) := by
  rw [Set.smul_set_subset_iff_subset_inv_smul_set]
  refine cl_subset (strongIn_smul.2 (strongIn_cl _ _)) ?_
  rw [← Set.smul_set_subset_iff_subset_inv_smul_set]
  exact subset_cl _ _

theorem smul_cl (σ : G) (P : Set Ω) : σ • (𝓢).cl P = (𝓢).cl (σ • P) := by
  refine (smul_cl_subset σ P).antisymm ?_
  have h := smul_cl_subset σ⁻¹ (σ • P)
  rwa [inv_smul_smul, Set.smul_set_subset_iff_subset_inv_smul_set, inv_inv] at h

theorem ind_smul (h : (𝓢).Ind C A B) (σ : G) : (𝓢).Ind (σ • C) (σ • A) (σ • B) := by
  have hmem : ∀ {D : Set Ω} {z : Ω}, σ • z ∈ σ • D ↔ z ∈ D := Set.smul_mem_smul_set_iff
  refine ⟨strongIn_smul.2 h.left, strongIn_smul.2 h.right, ?_, ?_, ?_, ?_⟩
  · rw [← Set.smul_set_inter, h.inter]
  · rw [← Set.smul_set_union]
    exact strongIn_smul.2 h.union
  · rw [← Set.smul_set_union]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨l, hl, rfl⟩ hxl
    exact (h.inc x hx l hl (inc_smul.1 hxl)).imp (fun h => ⟨hmem.2 h.1, hmem.2 h.2⟩)
      fun h => ⟨hmem.2 h.1, hmem.2 h.2⟩
  · rintro _ ⟨x, hx, rfl⟩ hx' _ ⟨y, hy, rfl⟩ hy' hxy
    exact fullySupported_smul (h.adj x hx (fun h => hx' (hmem.2 h)) y hy (fun h => hy' (hmem.2 h))
      (adj_smul.1 hxy))

theorem free_smul (h : (𝓢).Free C A B) (σ : G) : (𝓢).Free (σ • C) (σ • A) (σ • B) := by
  refine ⟨ind_smul h.toInd σ, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ hx' _ ⟨y, hy, rfl⟩ hy' hxy
  exact h.not_adj x hx (fun h => hx' (Set.smul_mem_smul_set h)) y hy
    (fun h => hy' (Set.smul_mem_smul_set h)) (adj_smul.1 hxy)

variable [DecidableEq Ω]

theorem hull_smul (σ : G) (F : Finset Ω) :
    (𝓢).hull Set.univ (σ • F) = σ • (𝓢).hull Set.univ F := by
  have hS : (𝓢).Good Set.univ := good
  rw [← coe_inj, coe_smul_finset, hS.coe_hull, hS.coe_hull, coe_smul_finset, smul_cl]

theorem dim_smul (σ : G) (F : Finset Ω) : (𝓢).dim Set.univ (σ • F) = (𝓢).dim Set.univ F := by
  rw [dim, hull_smul]
  exact (isoOn_smul σ).δ_image (Set.subset_univ _)

theorem relDim_smul_le (σ : G) (F : Finset Ω) (P : Set Ω) :
    (𝓢).relDim (σ • F) (σ • P) ≤ (𝓢).relDim F P :=
  le_relDim fun s hs => by
    have h := Good.relDim_le (S := 𝓢) good (σ • F) (s := σ • s) (P := σ • P) (by
      rw [coe_smul_finset]
      exact Set.smul_set_mono hs)
    rwa [← smul_finset_union, dim_smul, dim_smul] at h

theorem relDim_smul (σ : G) (F : Finset Ω) (P : Set Ω) :
    (𝓢).relDim (σ • F) (σ • P) = (𝓢).relDim F P := by
  refine (relDim_smul_le σ F P).antisymm ?_
  have h := relDim_smul_le σ⁻¹ (σ • F) (σ • P)
  rwa [inv_smul_smul, inv_smul_smul] at h

end Invariance

/-! ### Fixed elements -/

/-- The group of the automorphisms that fix all elements of the set `P` of points and lines. -/
abbrev fix (𝕄 : Type 1) {Ω : Type 1} [Language.graph.Structure 𝕄] [Geometry 𝕄 Ω] (P : Set Ω) :
    Subgroup (𝕄 ≃[Language.graph] 𝕄) := fixingSubgroup (𝕄 ≃[Language.graph] 𝕄) P

theorem mem_fix {P : Set Ω} {σ : G} : σ ∈ fix 𝕄 P ↔ ∀ z ∈ P, σ • z = z :=
  mem_fixingSubgroup_iff _

theorem fix_anti {P Q : Set Ω} (h : P ⊆ Q) : fix 𝕄 Q ≤ fix 𝕄 P := fun _ hσ =>
  mem_fix.2 fun z hz => mem_fix.1 hσ z (h hz)

theorem smul_eq_of_mem_fix {P A : Set Ω} {σ : G} (hσ : σ ∈ fix 𝕄 P) (h : A ⊆ P) : σ • A = A := by
  ext z
  constructor
  · rintro ⟨z, hz, rfl⟩
    change σ • z ∈ A
    rwa [mem_fix.1 hσ z (h hz)]
  · exact fun hz => ⟨z, hz, mem_fix.1 hσ z (h hz)⟩

/-- A small set of points and lines is fixed by all automorphisms that fix a suitable small set of
elements of `𝕄`. -/
theorem exists_small_support (P : Set Ω) [Small.{0} P] : ∃ W : Set 𝕄, Small.{0} W ∧
    ∀ σ : G, (∀ x ∈ W, σ x = x) → σ ∈ fix 𝕄 P := by
  choose F hF using exists_support (𝕄 := 𝕄) (Ω := Ω)
  refine ⟨⋃ z : P, (F z : Set 𝕄), inferInstance, fun σ hσ => mem_fix.2 fun z hz => hF z σ ?_⟩
  exact fun x hx => hσ x (Set.mem_iUnion.2 ⟨⟨z, hz⟩, hx⟩)

/-! ### Compactness -/

/-- **Compactness.** Let `P i` be a small family of conditions on automorphisms of `𝕄` with the
following property: there are finite sets `U i` and `V i` of points and lines such that `P i σ`
depends only on the values of `σ` at the elements of `U i`, and `P i σ` implies `P i (ρ * σ)` if `ρ`
fixes the elements of `V i`. Let `X` be a small set of hyperimaginaries. If any finitely many
conditions are satisfied by an automorphism that fixes `X`, then all conditions together are
satisfied by such an automorphism. -/
theorem exists_mem_fixGroup_of_finite
    (X : Set (Hyperimaginary.{0, 0, 1, 0} Language.graph 𝕄)) [Small.{0} X] {I : Type*}
    [Small.{0} I] (P : I → G → Prop) {U V : I → Set Ω} (hU : ∀ i, (U i).Finite)
    (hV : ∀ i, (V i).Finite) (hP : ∀ i σ τ, P i σ → (∀ z ∈ U i, τ • z = σ • z) → P i τ)
    (hP' : ∀ i σ ρ, P i σ → (∀ z ∈ V i, ρ • z = z) → P i (ρ * σ))
    (hfin : ∀ s : Finset I, ∃ σ ∈ fixGroup X, ∀ i ∈ s, P i σ) :
    ∃ σ ∈ fixGroup X, ∀ i, P i σ := by
  have := nonempty (𝕄 := 𝕄) (Ω := Ω)
  choose F hF using exists_support (𝕄 := 𝕄) (Ω := Ω)
  refine (isMonster (𝕄 := 𝕄) (Ω := Ω)).exists_mem_fixGroup_of_finite
    (finite_completeType (Ω := Ω)) X P (U := fun i => ⋃ z ∈ U i, (F z : Set 𝕄))
    (V := fun i => ⋃ z ∈ V i, (F z : Set 𝕄)) (fun i => (hU i).biUnion fun z _ => (F z).finite_toSet)
    (fun i => (hV i).biUnion fun z _ => (F z).finite_toSet) (fun i σ τ h h' => ?_)
    (fun i σ ρ h h' => ?_) hfin
  · refine hP i σ τ h fun z hz => ?_
    have h₁ : (σ⁻¹ * τ) • z = z := hF z _ fun x hx => by
      rw [aut_mul_apply, h' x (Set.mem_biUnion hz hx), aut_inv_apply_self]
    rwa [mul_smul, inv_smul_eq_iff] at h₁
  · exact hP' i σ ρ h fun z hz => hF z ρ fun x hx => h' x (Set.mem_biUnion hz hx)

/-- Let `h` be a map on a small set `A` of points and lines. If its restriction to every finite
subset of `A` is given by an automorphism that fixes `X`, then `h` is given by such an
automorphism. -/
theorem exists_mem_fixGroup_smul_eq (X : Set (Hyperimaginary.{0, 0, 1, 0} Language.graph 𝕄))
    [Small.{0} X] {A : Set Ω} [Small.{0} A] {h : Ω → Ω}
    (hfin : ∀ s : Finset Ω, (s : Set Ω) ⊆ A → ∃ σ ∈ fixGroup X, ∀ z ∈ s, σ • z = h z) :
    ∃ σ ∈ fixGroup X, ∀ z ∈ A, σ • z = h z := by
  classical
  obtain ⟨σ, hσ, h'⟩ := exists_mem_fixGroup_of_finite X (I := A) (fun z σ => σ • z.1 = h z)
    (U := fun z => {z.1}) (V := fun z => {h z}) (fun _ => Set.finite_singleton _)
    (fun _ => Set.finite_singleton _) (fun z σ τ e e' => (e' z rfl).trans e)
    (fun z σ ρ e e' => by rw [mul_smul, e]; exact e' _ rfl) fun s => by
      obtain ⟨σ, hσ, h'⟩ := hfin (s.image (↑)) (by
        rw [coe_image]
        exact Subtype.coe_image_subset A _)
      exact ⟨σ, hσ, fun z hz => h' z (mem_image_of_mem _ hz)⟩
  exact ⟨σ, hσ, fun z hz => h' ⟨z, hz⟩⟩

/-! ### Homogeneity -/

/-- **Homogeneity for small sets.** Every isomorphism between small strong sets is given by an
automorphism of `𝕄`. -/
theorem exists_smul_eq_of_small {A : Set Ω} [Small.{0} A] {h : Ω → Ω}
    (hA : (𝓢).StrongIn Set.univ A) (hh : IsoOn 𝓢 𝓢 h A) (hA' : (𝓢).StrongIn Set.univ (h '' A)) :
    ∃ σ : G, ∀ z ∈ A, σ • z = h z := by
  have hS : (𝓢).Good Set.univ := good
  obtain ⟨σ, -, hσ⟩ := exists_mem_fixGroup_smul_eq (𝕄 := 𝕄) ∅ (A := A) (h := h) fun s hs => by
    have hsub : ((𝓢).hull Set.univ s : Set Ω) ⊆ A := hS.hull_subset hA hs
    have hst : (𝓢).StrongIn Set.univ ((𝓢).hull Set.univ s : Set Ω) :=
      hS.strongIn_hull (Set.subset_univ _)
    obtain ⟨σ, hσ⟩ := exists_smul_eq (𝕄 := 𝕄) ((𝓢).hull Set.univ s) h hst (hh.mono hsub)
      (hA'.trans ((hh.strongIn_image subset_rfl hsub).2 (hst.mono hA.closed hsub)))
    exact ⟨σ, fun e he => absurd he (Set.notMem_empty e),
      fun z hz => hσ z (hS.subset_hull (Set.subset_univ _) hz)⟩
  exact ⟨σ, hσ⟩

/-- **Homogeneity for independent sets.** Let `A` and `B` be independent over `C`. Let `σ` and `τ`
be automorphisms that agree on `C` such that `σ • A` and `τ • B` are independent over `σ • C`. If
the edges between `A \ C` and `B \ C` are preserved, then some automorphism agrees with `σ` on `A`
and with `τ` on `B`. -/
theorem exists_smul_eq_of_ind {A B C : Set Ω} [Small.{0} A] [Small.{0} B] (h : (𝓢).Ind C A B)
    {σ τ : G} (h' : (𝓢).Ind (σ • C) (σ • A) (τ • B)) (hC : ∀ z ∈ C, σ • z = τ • z)
    (hadj : ∀ x ∈ A, x ∉ B → ∀ y ∈ B, y ∉ A → ((𝓢).R (σ • x) (τ • y) ↔ (𝓢).R x y)) :
    ∃ ρ : G, (∀ z ∈ A, ρ • z = σ • z) ∧ ∀ z ∈ B, ρ • z = τ • z := by
  classical
  set k : Ω → Ω := fun z => if z ∈ A then σ • z else τ • z with hk
  have hkA : ∀ z ∈ A, k z = σ • z := fun z hz => ite_eq_left hz
  have hkB : ∀ z ∈ B, k z = τ • z := fun z hz => by
    by_cases hzA : z ∈ A
    · rw [hkA z hzA]
      exact hC z (h.inter ▸ ⟨hzA, hz⟩)
    · exact ite_eq_right hzA
  -- the images are in the images of `A` and `B` only if the elements are in `A` and `B`
  have hmemA : ∀ z ∈ A ∪ B, k z ∈ σ • A → z ∈ A := fun z hz hz' => by
    by_contra hzA
    have hzB := hz.resolve_left hzA
    have h₁ : k z ∈ σ • C := h'.inter ▸ ⟨hz', hkB z hzB ▸ Set.smul_mem_smul_set hzB⟩
    obtain ⟨c, hc, hcz⟩ := h₁
    have hcz : σ • c = k z := hcz
    rw [hkB z hzB, hC c hc, smul_left_cancel_iff] at hcz
    exact hzA (hcz ▸ h.subset_left hc)
  have hmemB : ∀ z ∈ A ∪ B, k z ∈ τ • B → z ∈ B := fun z hz hz' => by
    by_contra hzB
    have hzA := hz.resolve_right hzB
    have h₁ : k z ∈ σ • C := h'.inter ▸ ⟨hkA z hzA ▸ Set.smul_mem_smul_set hzA, hz'⟩
    obtain ⟨c, hc, hcz⟩ := h₁
    have hcz : σ • c = k z := hcz
    rw [hkA z hzA, smul_left_cancel_iff] at hcz
    exact hzB (hcz ▸ h.subset_right hc)
  have himage : k '' (A ∪ B) = σ • A ∪ τ • B := by
    rw [Set.image_union, Set.image_congr hkA, Set.image_congr hkB]
    rfl
  have hsub : ∀ z ∈ A ∪ B, k z ∈ σ • A ∪ τ • B := fun z hz => himage ▸ Set.mem_image_of_mem k hz
  have hiso : IsoOn 𝓢 𝓢 k (A ∪ B) := by
    refine ⟨fun x hx y hy hxy => ?_, fun x hx => ?_,
      fun x hx l hl => ⟨fun hxl => ?_, fun hxl => ?_⟩, fun x hx y hy => ?_⟩
    · rcases hx with hxA | hxB
      · have hyA := hmemA y hy (hxy ▸ hkA x hxA ▸ Set.smul_mem_smul_set hxA)
        rwa [hkA x hxA, hkA y hyA, smul_left_cancel_iff] at hxy
      · have hyB := hmemB y hy (hxy ▸ hkB x hxB ▸ Set.smul_mem_smul_set hxB)
        rwa [hkB x hxB, hkB y hyB, smul_left_cancel_iff] at hxy
    · rcases hx with hx | hx
      · rw [hkA x hx, lev_smul]
      · rw [hkB x hx, lev_smul]
    · rcases h'.inc _ (hsub x hx) _ (hsub l hl) hxl with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · rw [hkA x (hmemA x hx h₁), hkA l (hmemA l hl h₂)] at hxl
        exact inc_smul.1 hxl
      · rw [hkB x (hmemB x hx h₁), hkB l (hmemB l hl h₂)] at hxl
        exact inc_smul.1 hxl
    · rcases h.inc x hx l hl hxl with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · rw [hkA x h₁, hkA l h₂]
        exact inc_smul.2 hxl
      · rw [hkB x h₁, hkB l h₂]
        exact inc_smul.2 hxl
    · by_cases hxA : x ∈ A
      · by_cases hyA : y ∈ A
        · rw [hkA x hxA, hkA y hyA, adj_smul]
        · have hyB := hy.resolve_left hyA
          by_cases hxB : x ∈ B
          · rw [hkB x hxB, hkB y hyB, adj_smul]
          · rw [hkA x hxA, hkB y hyB]
            exact hadj x hxA hxB y hyB hyA
      · have hxB := hx.resolve_left hxA
        by_cases hyB : y ∈ B
        · rw [hkB x hxB, hkB y hyB, adj_smul]
        · have hyA := hy.resolve_right hyB
          rw [hkB x hxB, hkA y hyA, adj_comm, adj_comm (x := x)]
          exact hadj y hyA hyB x hxB hxA
  obtain ⟨ρ, hρ⟩ := exists_smul_eq_of_small h.union hiso (himage ▸ h'.union)
  exact ⟨ρ, fun z hz => (hρ z (.inl hz)).trans (hkA z hz),
    fun z hz => (hρ z (.inr hz)).trans (hkB z hz)⟩

end Geometry

end P0111
