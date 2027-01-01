module

public import Formalized.P0111.FreeSequence
public import Formalized.P0111.MinBase

/-!
# P0111: least bases and free sequences

Let `𝕄` be a graph with a geometry `Ω`, let `D` be a small strong set of points and lines, and let
`z` be an element. Suppose that `D` is the least base of `z` over `D`.

* `P0111.Geometry.minBase_subset_cl`: the least base of `z` over `D` is contained in the closure of
  a free sequence of copies of `z` over `D`.
* `P0111.Geometry.finite_orbit_minBase`: therefore every element of the least base has only
  finitely many images under the automorphisms that fix `z` and map `D` onto `D`.

To prove the first statement, let `u, a 0, a 1, …` be free copies of `z` over `D`. The dimension of
`n` of these copies is approximately `n` times the relative dimension of `z` over `D`. So the
relative dimension of `u` over `a 0, a 1, …` is not larger than that over `D`.
-/

@[expose] public section

namespace P0111

open Finset Str FirstOrder FirstOrder.Language MulAction

open scoped FirstOrder.Language.AutGroup Pointwise

theorem Str.Good.relDim_mono_left {Ω : Type*} [DecidableEq Ω] {S : Str Ω} (hS : S.Good Set.univ)
    {F F' : Finset Ω} (h : F ⊆ F') (P : Set Ω) : S.relDim F P ≤ S.relDim F' P :=
  le_relDim fun _ hs => (hS.relDim_le F hs).trans
    (sub_le_sub_right (hS.dim_mono_univ (union_subset_union_left h)) _)

namespace Geometry

variable {𝕄 Ω : Type 1} [Language.graph.Structure 𝕄] [Geometry 𝕄 Ω]

local notation "𝓢" => Geometry.str (𝕄 := 𝕄) (Ω := Ω)

local notation "G" => 𝕄 ≃[Language.graph] 𝕄

variable {B D : Set Ω} {z : Ω}

theorem isBase_smul (h : (𝓢).IsBase z B D) (σ : G) : (𝓢).IsBase (σ • z) (σ • B) (σ • D) := by
  have h₁ := ind_smul h σ
  rwa [smul_cl, Set.smul_set_insert] at h₁

theorem smul_minBase (σ : G) (z : Ω) (B : Set Ω) :
    σ • (𝓢).minBase z B = (𝓢).minBase (σ • z) (σ • B) := by
  have key : ∀ (σ : G) (z : Ω) (B : Set Ω),
      (𝓢).minBase (σ • z) (σ • B) ⊆ σ • (𝓢).minBase z B := fun σ z B x hx => by
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    intro D hD
    have h := hx _ (isBase_smul hD σ)
    rwa [Set.mem_smul_set_iff_inv_smul_mem] at h
  refine Set.Subset.antisymm ?_ (key σ z B)
  have h := key σ⁻¹ (σ • z) (σ • B)
  rwa [inv_smul_smul, inv_smul_smul, Set.subset_smul_set_iff, inv_inv] at h

section Sequence

variable [Small.{0} D] {s : ℕ → 𝕄 ≃[Language.graph] 𝕄} {σ : 𝕄 ≃[Language.graph] 𝕄}

/-- The relative dimension of one more free copy of `z` over the members of a free sequence is not
larger than the relative dimension of `z` over `D`. -/
theorem relDim_le_of_isFreeSeq [DecidableEq Ω] (hs : IsFreeSeq D ((𝓢).cl (insert z D)) s)
    (hσ : σ ∈ fix 𝕄 D) (hfree : ∀ n, (𝓢).Free D (copies D ((𝓢).cl (insert z D)) s (range n))
      (σ • (𝓢).cl (insert z D))) :
    (𝓢).relDim {σ • z} (Set.range fun n => s n • z) ≤ (𝓢).relDim {σ • z} D := by
  have hS : (𝓢).Good Set.univ := good
  set A := (𝓢).cl (insert z D) with hA
  have hzA : z ∈ A := subset_cl _ _ (Set.mem_insert z D)
  set R := (𝓢).relDim {σ • z} (Set.range fun n => s n • z) with hR
  let T : ℕ → Finset Ω := fun n => (range n).image fun k => s k • z
  have hT : ∀ n, (T n : Set Ω) ⊆ copies D A s (range n) := fun n x hx => by
    obtain ⟨k, hk, rfl⟩ := mem_image.1 (mem_coe.1 hx)
    exact smul_subset_copies D A s hk (Set.smul_mem_smul_set hzA)
  have hTsucc : ∀ n, T (n + 1) = {s n • z} ∪ T n := fun n => by
    simp only [T, range_add_one, image_insert]
    rw [insert_eq]
  have hsm : Small.{0} A := inferInstance
  -- the dimension of `n` copies is large
  have hlow : ∀ n : ℕ, n * R ≤ (𝓢).dim Set.univ (T n) := fun n => by
    induction n with
    | zero =>
      rw [Nat.cast_zero, zero_mul]
      exact hS.δ_nonneg (hS.closedIn_hull _)
    | succ n ih =>
      obtain ⟨ρ, hρ, h₁, h₂⟩ := exists_smul_eq_of_free (hfree n) (one_mem _)
        (mul_mem (hs.mem_fix n) (inv_mem hσ)) (by
          rw [one_smul, mul_smul, inv_smul_smul]
          exact hs.free n)
      have h₃ : ρ • ({σ • z} ∪ T n) = T (n + 1) := by
        rw [hTsucc, smul_finset_union, smul_finset_singleton, h₂ _ (Set.smul_mem_smul_set hzA),
          mul_smul, inv_smul_smul]
        congr 1
        refine (image_congr fun x hx => ?_).trans image_id
        rw [h₁ x (hT n hx), one_smul, id]
      have h₄ := hS.relDim_le {σ • z} (s := T n) (P := Set.range fun n => s n • z) (by
        intro x hx
        obtain ⟨k, -, rfl⟩ := mem_image.1 (mem_coe.1 hx)
        exact ⟨k, rfl⟩)
      rw [← dim_smul ρ ({σ • z} ∪ T n), h₃] at h₄
      push_cast
      linarith
  -- the dimension of `n` copies is small
  refine le_of_forall_pos_le_add fun ρ hρ => ?_
  obtain ⟨t, ht, ht'⟩ := hS.exists_lt_relDim_add {σ • z} D hρ
  have hup : ∀ n : ℕ, (𝓢).dim Set.univ (T n ∪ t) ≤
      (𝓢).dim Set.univ t + n * ((𝓢).relDim {σ • z} D + ρ) := fun n => by
    induction n with
    | zero => simp [T]
    | succ n ih =>
      have h₁ := hS.dim_union_sub_anti {s n • z} (subset_union_right (s₁ := T n) (s₂ := t))
      have h₂ : (s n * σ⁻¹) • ({σ • z} ∪ t) = {s n • z} ∪ t := by
        rw [smul_finset_union, smul_finset_singleton, mul_smul, inv_smul_smul]
        congr 1
        refine (image_congr fun x hx => ?_).trans image_id
        exact mem_fix.1 (mul_mem (hs.mem_fix n) (inv_mem hσ)) x (ht hx)
      rw [← union_assoc, ← hTsucc, ← h₂, dim_smul] at h₁
      have h₃ := ht' t subset_rfl
      push_cast
      linarith
  by_contra! hlt
  obtain ⟨n, hn⟩ := exists_nat_gt ((𝓢).dim Set.univ t / (R - ((𝓢).relDim {σ • z} D + ρ)))
  rw [div_lt_iff₀ (sub_pos.2 hlt)] at hn
  have h₁ := hlow n
  have h₂ := hup n
  have h₃ := hS.dim_mono_univ (subset_union_left (s₁ := T n) (s₂ := t))
  linarith

/-- The least base of `z` over `D` is contained in the closure of a free sequence of copies of `z`
and of one further free copy. -/
theorem minBase_subset_cl (hs : IsFreeSeq D ((𝓢).cl (insert z D)) s) (hσ : σ ∈ fix 𝕄 D)
    (hfree : (𝓢).Free D ((𝓢).cl (⋃ n, copies D ((𝓢).cl (insert z D)) s (range n)))
      (σ • (𝓢).cl (insert z D))) :
    (𝓢).minBase z D ⊆ (𝓢).cl (insert (σ • z) (Set.range fun n => s n • z)) := by
  classical
  have hS : (𝓢).Good Set.univ := good
  have hD := hs.base
  have hσD : σ • D = D := smul_eq_of_mem_fix hσ subset_rfl
  set A := (𝓢).cl (insert z D) with hA
  have hzA : z ∈ A := subset_cl _ _ (Set.mem_insert z D)
  set B := (𝓢).cl (⋃ n, copies D A s (range n)) with hB
  set P := Set.range fun n => s n • z with hP
  have hcopies : ∀ n, copies D A s (range n) ⊆ B := fun n =>
    (Set.subset_iUnion (fun n => copies D A s (range n)) n).trans (subset_cl _ _)
  have hPB : P ⊆ B := by
    rintro _ ⟨n, rfl⟩
    exact hcopies (n + 1) (smul_subset_copies D A s (self_mem_range_succ n)
      (Set.smul_mem_smul_set hzA))
  have hσA : σ • A = (𝓢).cl (insert (σ • z) D) := by
    rw [hA, smul_cl, Set.smul_set_insert, hσD]
  -- `D` is a base of the further copy
  have hbase : (𝓢).IsBase (σ • z) B D := by
    have h := hfree.symm.toInd
    rwa [hσA] at h
  -- another base
  set A' := (𝓢).cl (insert (σ • z) P) with hA'
  have hbase' : (𝓢).IsBase (σ • z) B (A' ∩ B) := by
    have hPA' : P ⊆ A' := (Set.subset_insert _ P).trans (subset_cl _ _)
    have h₁ : (𝓢).Ind (A' ∩ B) A' B := by
      refine hS.ind_of_relDim (strongIn_cl _ _) (strongIn_cl _ _) fun T hT => ?_
      obtain ⟨F, hF, hTF⟩ := hS.exists_subset_hull hT
      have hF' : ((F.erase (σ • z) : Finset Ω) : Set Ω) ⊆ P := fun x hx => by
        obtain ⟨hne, hx⟩ := mem_erase.1 (mem_coe.1 hx)
        exact (hF (mem_coe.2 hx)).resolve_left hne
      have hFF : F ⊆ {σ • z} ∪ F.erase (σ • z) := fun x hx => by
        by_cases h : x = σ • z
        · exact mem_union_left _ (mem_singleton.2 h)
        · exact mem_union_right _ (mem_erase.2 ⟨h, hx⟩)
      refine ⟨{σ • z} ∪ F.erase (σ • z), ?_, hTF.trans (hS.hull_mono (Set.subset_univ _) hFF), ?_⟩
      · rw [coe_union, coe_singleton]
        exact Set.union_subset (Set.singleton_subset_iff.2 (subset_cl _ _ (Set.mem_insert _ P)))
          (hF'.trans hPA')
      · have h₂ := relDim_le_of_isFreeSeq hs hσ fun n => hfree.mono_left hS
          (hs.strongIn_copies _) (subset_copies D A s _) (hcopies n)
        have h₃ := hfree.relDim_eq hS (F := {σ • z}) (by
          rw [coe_singleton]
          exact Set.singleton_subset_iff.2 (Set.smul_mem_smul_set hzA))
        calc (𝓢).relDim ({σ • z} ∪ F.erase (σ • z)) (A' ∩ B)
            ≤ (𝓢).relDim ({σ • z} ∪ F.erase (σ • z)) P :=
              hS.relDim_anti _ (Set.subset_inter hPA' hPB)
          _ ≤ (𝓢).relDim {σ • z} P := hS.relDim_union_of_subset _ hF'
          _ ≤ (𝓢).relDim {σ • z} D := h₂
          _ = (𝓢).relDim {σ • z} B := h₃.symm
          _ ≤ _ := hS.relDim_mono_left subset_union_left _
    have h₂ : (𝓢).cl (insert (σ • z) (A' ∩ B)) = A' := by
      refine (cl_subset (strongIn_cl _ _) (Set.insert_subset (subset_cl _ _ (Set.mem_insert _ P))
        Set.inter_subset_left)).antisymm (cl_mono (Set.insert_subset_insert ?_))
      exact Set.subset_inter hPA' hPB
    unfold IsBase
    rwa [h₂]
  have h₁ : (𝓢).minBase z D = (𝓢).minBase (σ • z) B := by
    rw [minBase_eq_of_isBase hS hbase, ← smul_eq_of_mem_fix hσ (minBase_subset (isBase_self hD)),
      smul_minBase, hσD]
  rw [h₁]
  exact (minBase_subset hbase').trans Set.inter_subset_left

end Sequence

/-- **Finite orbits.** Every element of the least base of `z` over `D` has only finitely many images
under the automorphisms that fix `z` and map `D` onto itself. -/
theorem finite_orbit_minBase [Small.{0} D] (hD : (𝓢).StrongIn Set.univ D) {d : Ω}
    (hd : d ∈ (𝓢).minBase z D) :
    {d' | ∃ κ : G, κ • z = z ∧ κ • D = D ∧ κ • d = d'}.Finite := by
  classical
  have hS : (𝓢).Good Set.univ := good
  set A := (𝓢).cl (insert z D) with hA
  have hzA : z ∈ A := subset_cl _ _ (Set.mem_insert z D)
  have hDA : D ⊆ A := (Set.subset_insert z D).trans (subset_cl _ _)
  have hAs : Small.{0} A := inferInstance
  have hdD : d ∈ D := minBase_subset (isBase_self hD) hd
  obtain ⟨s, -, hs⟩ := exists_isFreeSeq (𝕄 := 𝕄) (strongIn_cl (𝓢) (insert z D)) hD hDA
  have hsub : ∀ n, copies D A s (range n) ⊆ (𝓢).cl (⋃ n, copies D A s (range n)) := fun n =>
    (Set.subset_iUnion (fun n => copies D A s (range n)) n).trans (subset_cl _ _)
  obtain ⟨σ, hσ, hfree⟩ := exists_free (𝕄 := 𝕄) (strongIn_cl (𝓢) (insert z D))
    (strongIn_cl (𝓢) (⋃ n, copies D A s (range n))) hD hDA
    ((subset_copies D A s (range 0)).trans (hsub 0))
  have hfree := hfree.symm
  -- `d` belongs to the hull of finitely many copies of `z`
  obtain ⟨F, hF, hdF⟩ := hS.mem_cl_iff.1 (minBase_subset_cl hs hσ hfree hd)
  obtain ⟨n, hn⟩ : ∃ n, ∀ x ∈ F, x = σ • z ∨ ∃ k < n, s k • z = x := by
    have h : ∀ x, ∃ k, x ∈ F → x = σ • z ∨ s k • z = x := fun x => by
      by_cases hx : x ∈ F
      · rcases hF (mem_coe.2 hx) with h | ⟨k, h⟩
        exacts [⟨0, fun _ => .inl h⟩, ⟨k, fun _ => .inr h⟩]
      · exact ⟨0, fun h => absurd h hx⟩
    choose k hk using h
    refine ⟨F.sup k + 1, fun x hx => (hk x hx).imp id fun h => ⟨k x, ?_, h⟩⟩
    exact Nat.lt_succ_of_le (le_sup hx)
  refine ((𝓢).hull Set.univ F).finite_toSet.subset ?_
  rintro _ ⟨κ, hκz, hκD, rfl⟩
  have hκA : κ • A = A := by rw [hA, smul_cl, Set.smul_set_insert, hκz, hκD]
  have hκfix : ∀ τ ∈ fix 𝕄 D, κ * τ * κ⁻¹ ∈ fix 𝕄 D := fun τ hτ => mem_fix.2 fun x hx => by
    have h₁ : κ⁻¹ • x ∈ D := by rwa [← Set.mem_smul_set_iff_inv_smul_mem, hκD]
    rw [mul_smul, mul_smul, mem_fix.1 hτ _ h₁, smul_inv_smul]
  have hκA' : ∀ τ : G, (κ * τ * κ⁻¹) • A = κ • τ • A := fun τ => by
    have h₁ : κ⁻¹ • A = A := by rw [inv_smul_eq_iff, hκA]
    rw [mul_smul, mul_smul, h₁]
  -- the image of the free sequence under `κ`
  have hcopies : ∀ J, κ • copies D A s J = copies D A (fun n => κ * s n * κ⁻¹) J := fun J => by
    rw [copies, copies, Set.smul_set_union, hκD, Set.smul_set_iUnion₂]
    simp only [hκA']
  have hs' : IsFreeSeq D A fun n => κ * s n * κ⁻¹ := by
    refine ⟨fun n => hκfix _ (hs.mem_fix n), fun n => ?_⟩
    have h₁ := free_smul (hs.free n) κ
    rwa [hκD, hcopies, ← hκA'] at h₁
  -- an automorphism over `D` maps it back to the given sequence
  obtain ⟨ρ, hρ, h₁⟩ := hs'.exists_smul_eq hs n (fun m => m) (fun m => m) Fin.val_strictMono
    Fin.val_strictMono
  have hfreen := hfree.mono_left hS (hs.strongIn_copies (range n)) (subset_copies D A s _) (hsub n)
  have hfreen' := free_smul hfreen κ
  rw [hκD, hcopies, ← hκA'] at hfreen'
  have hρc : ρ • copies D A (fun n => κ * s n * κ⁻¹) (range n) = copies D A s (range n) := by
    have h₂ : ∀ k ∈ range n, ρ • (κ * s k * κ⁻¹) • A = s k • A := fun k hk => by
      rw [← mul_smul]
      refine Set.image_congr fun x hx => ?_
      rw [mul_smul]
      exact h₁ ⟨k, mem_range.1 hk⟩ x hx
    rw [copies, copies, Set.smul_set_union, smul_eq_of_mem_fix hρ subset_rfl,
      Set.smul_set_iUnion₂, Set.iUnion₂_congr h₂]
  obtain ⟨ρ', hρ', h₂, h₃⟩ := exists_smul_eq_of_free hfreen' hρ
    (mul_mem hσ (inv_mem (hκfix σ hσ))) (by
      rw [hρc, mul_smul, inv_smul_smul]
      exact hfreen)
  -- this automorphism fixes the finitely many copies of `z`
  have hκz' : κ⁻¹ • z = z := by rw [inv_smul_eq_iff, hκz]
  have hfix : ∀ x ∈ F, (ρ' * κ) • x = x := fun x hx => by
    rcases hn x hx with rfl | ⟨k, hk, rfl⟩
    · have h₄ := h₃ _ (Set.smul_mem_smul_set hzA)
      have h₅ : (κ * σ * κ⁻¹) • z = κ • σ • z := by rw [mul_smul, mul_smul, hκz']
      rw [mul_smul σ, inv_smul_smul, h₅] at h₄
      rw [mul_smul]
      exact h₄
    · have h₄ := h₁ ⟨k, hk⟩ z hzA
      have h₅ := h₂ _ (smul_subset_copies D A (fun n => κ * s n * κ⁻¹) (mem_range.2 hk)
        (Set.smul_mem_smul_set hzA))
      have h₆ : (κ * s k * κ⁻¹) • z = κ • s k • z := by rw [mul_smul, mul_smul, hκz']
      change ρ • (κ * s k * κ⁻¹) • z = s k • z at h₄
      rw [h₆] at h₄ h₅
      rw [mul_smul, h₅, h₄]
  have hhull : (ρ' * κ) • (𝓢).hull Set.univ F = (𝓢).hull Set.univ F := by
    rw [← hull_smul]
    congr 1
    exact (image_congr fun x hx => hfix x (mem_coe.1 hx)).trans image_id
  have hκd : κ • d ∈ D := hκD ▸ Set.smul_mem_smul_set hdD
  have h₄ : (ρ' * κ) • d ∈ (ρ' * κ) • (𝓢).hull Set.univ F := smul_mem_smul_finset hdF
  rw [hhull, mul_smul, mem_fix.1 hρ' _ hκd] at h₄
  exact mem_coe.2 h₄

end Geometry

end P0111
