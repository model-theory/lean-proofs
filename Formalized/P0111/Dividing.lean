module

public import Formalized.P0111.FreeSequence

/-!
# P0111: nondividing implies independence

Let `𝕄` be a graph with a geometry `Ω`. This file compares nondividing in the sense of model theory
with independence in the sense of points and lines.

* `P0111.Geometry.ind_of_notDivides`: let `X` and `S` be small sets of hyperimaginaries, let
  `C = bddElems S`, and let `B` be a small strong set of points and lines that contains `C`. If the
  type of `X` over `B` and `S` does not divide over `S`, then `bddElems (X ∪ S)` and `B` are
  independent over `C`. Here we assume that the automorphisms that fix `C` also fix `S`.

For the proof one considers a free sequence of copies of `B` over `C`. This sequence is
indiscernible, and so some copy of `X` is related to all members of the sequence in the same way as
`X` to `B`. If the relative dimension of a finite part of `bddElems (X ∪ S)` over `B` were smaller
than over `C`, then it would become negative over the union of sufficiently many copies.
-/

@[expose] public section

namespace P0111

open Finset Str FirstOrder FirstOrder.Language MulAction

open scoped FirstOrder.Language.AutGroup Pointwise

namespace Geometry

variable {𝕄 Ω : Type 1} [Language.graph.Structure 𝕄] [Geometry 𝕄 Ω]

local notation "𝓢" => Geometry.str (𝕄 := 𝕄) (Ω := Ω)

local notation "G" => 𝕄 ≃[Language.graph] 𝕄

variable {X S : Set (Hyperimaginary.{0, 0, 1, 0} Language.graph 𝕄)} {B C : Set Ω}

theorem smul_code_eq_smul_code_iff {σ τ : G} {z : Ω} :
    σ • code 𝕄 z = τ • code 𝕄 z ↔ σ • z = τ • z := by
  rw [← inv_smul_eq_iff (g := τ), ← inv_smul_eq_iff (g := τ), ← mul_smul, ← mul_smul,
    smul_code_eq_iff]

/-- A free sequence is indiscernible. -/
theorem IsFreeSeq.indiscernibleOver [Small.{0} B] [Small.{0} C] {s : ℕ → G}
    (hs : IsFreeSeq C B s) (hCS : fix 𝕄 C ≤ fixGroup S) :
    IndiscernibleOver S fun n (e : code 𝕄 '' B) => s n • e.1 := fun n i j => by
  obtain ⟨ρ, hρ, h⟩ := hs.exists_smul_eq hs n i j i.strictMono j.strictMono
  refine ⟨ρ, hCS hρ, ?_⟩
  rintro m ⟨_, z, hz, rfl⟩
  change ρ • s (i m) • code 𝕄 z = s (j m) • code 𝕄 z
  rw [← mul_smul, smul_code_eq_smul_code_iff, mul_smul]
  exact h m z hz

/-- **Nondividing implies independence.** -/
theorem ind_of_notDivides [Small.{0} X] [Small.{0} S] [Small.{0} B] (hC : bddElems Ω S = C)
    (hCS : fix 𝕄 C ≤ fixGroup S) (hB : (𝓢).StrongIn Set.univ B) (hCB : C ⊆ B)
    (h : NotDivides X S (code 𝕄 '' B)) : (𝓢).Ind C (bddElems Ω (X ∪ S)) B := by
  classical
  have hS : (𝓢).Good Set.univ := good
  have hCsm : Small.{0} C := small_subset hCB
  have hCst : (𝓢).StrongIn Set.univ C := hC ▸ strongIn_bddElems S
  obtain ⟨s, hs0, hs⟩ := exists_isFreeSeq (𝕄 := 𝕄) hB hCst hCB
  obtain ⟨τ, hτ⟩ := h (fun n e => s n • e.1) (fun e => by rw [hs0, one_smul])
    (hs.indiscernibleOver hCS)
  have h₁ : ∀ n, ∀ z ∈ B, τ n • z = s n • z := fun n z hz =>
    smul_code_eq_smul_code_iff.1 ((hτ n).2.1 ⟨_, z, hz, rfl⟩)
  have h₂ : ∀ n, (τ 0)⁻¹ * τ n ∈ fixGroup (X ∪ S) := fun n => by
    rw [fixGroup_union]
    refine Subgroup.mem_inf.2 ⟨fun e he => ?_, ?_⟩
    swap
    · exact (fixGroup S).mul_mem ((fixGroup S).inv_mem (hτ 0).1) (hτ n).1
    change ((τ 0)⁻¹ * τ n) • e = e
    rw [mul_smul, inv_smul_eq_iff]
    exact (hτ n).2.2 e he
  set A := bddElems Ω (X ∪ S) with hA
  have hAst : (𝓢).StrongIn Set.univ A := strongIn_bddElems _
  have hCA : C ⊆ A := hC ▸ bddElems_mono (fixGroup_anti Set.subset_union_right)
  have hτC : ∀ n, ∀ z ∈ C, τ n • z = z := fun n z hz =>
    (h₁ n z (hCB hz)).trans (mem_fix.1 (hs.mem_fix n) z hz)
  -- the intersection
  have hinter : A ∩ B = C := by
    refine Set.Subset.antisymm (fun z hz => ?_) (Set.subset_inter hCA hCB)
    by_contra hzC
    have hfin : (τ 0 • orbit (fixGroup (X ∪ S)) z).Finite := (finite_orbit hz.1).smul_set
    refine Set.infinite_range_of_injective (f := fun n => s n • z) ?_ (hfin.subset ?_)
    · refine Function.Injective.of_lt_imp_ne fun m n hmn hmn' => hzC ?_
      have h₃ : s n • z ∈ C := (hs.free n).inter ▸ ⟨smul_subset_copies C B s (mem_range.2 hmn)
        ⟨z, hz.2, hmn'⟩, Set.smul_mem_smul_set hz.2⟩
      have h₄ := mem_fix.1 (hs.mem_fix n) _ h₃
      rw [smul_left_cancel_iff] at h₄
      exact h₄ ▸ h₃
    · rintro _ ⟨n, rfl⟩
      refine ⟨((τ 0)⁻¹ * τ n) • z, ⟨⟨_, h₂ n⟩, rfl⟩, ?_⟩
      change τ 0 • ((τ 0)⁻¹ * τ n) • z = s n • z
      rw [mul_smul, smul_inv_smul, h₁ n z hz.2]
  have key := hS.ind_of_relDim hAst hB fun T hT => ?_
  · rwa [hinter] at key
  -- the relative dimensions
  obtain ⟨F, hTF, hFA, hF⟩ := exists_finset_invariant hT
  refine ⟨F, hFA, hTF.trans (hS.subset_hull (Set.subset_univ _)), ?_⟩
  rw [hinter]
  have hτF : ∀ n, τ n • F = τ 0 • F := fun n => by
    have h₃ := hF _ (h₂ n)
    rwa [mul_smul, inv_smul_eq_iff] at h₃
  have hB' : ∀ n, (𝓢).relDim (τ 0 • F) (s n • B) = (𝓢).relDim F B := fun n => by
    have h₃ : s n • B = τ n • B := (Set.image_congr fun z hz => h₁ n z hz).symm
    rw [h₃, ← hτF n, relDim_smul]
  have hC' : (𝓢).relDim (τ 0 • F) C = (𝓢).relDim F C := by
    have h₃ : τ 0 • C = C := smul_eq_of_mem_fix (mem_fix.2 (hτC 0)) subset_rfl
    have h₄ := relDim_smul (τ 0) F C
    rwa [h₃] at h₄
  have hsum : ∀ n : ℕ, (𝓢).relDim (τ 0 • F) (copies C B s (range n)) ≤
      (𝓢).relDim F C - n * ((𝓢).relDim F C - (𝓢).relDim F B) := fun n => by
    induction n with
    | zero =>
      rw [range_zero, copies_empty, hC']
      simp
    | succ n ih =>
      have h₃ := (hs.free n).relDim_union_le hS (τ 0 • F)
      rw [← copies_insert, ← range_add_one, hB', hC'] at h₃
      push_cast
      linarith
  by_contra! hlt
  obtain ⟨n, hn⟩ := exists_nat_gt ((𝓢).relDim F C / ((𝓢).relDim F C - (𝓢).relDim F B))
  rw [div_lt_iff₀ (sub_pos.2 hlt)] at hn
  linarith [hsum n, hS.relDim_nonneg (τ 0 • F) (copies C B s (range n))]

end Geometry

end P0111
