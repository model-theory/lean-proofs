module

public import Formalized.P0111.Bounded

/-!
# P0111: sequences of free copies

Let `A` and `C ⊆ A` be small strong sets in a geometry. A *free sequence* consists of automorphisms
`s 0, s 1, …` over `C` such that each set `s n • A` is free over `C` from the union of the previous
ones (`P0111.Geometry.IsFreeSeq`).

* `P0111.Geometry.exists_smul_eq_of_free`: two pairs of free sets with conjugate members are
  conjugate.
* `P0111.Geometry.exists_isFreeSeq`: free sequences exist.
* `P0111.Geometry.IsFreeSeq.exists_smul_eq`: any two free sequences for the same sets are
  conjugate, and so are all increasing finite subsequences.
-/

@[expose] public section

namespace P0111

open Finset Str FirstOrder FirstOrder.Language MulAction

open scoped FirstOrder.Language.AutGroup Pointwise

namespace Geometry

variable {𝕄 Ω : Type 1} [Language.graph.Structure 𝕄] [Geometry 𝕄 Ω]

local notation "𝓢" => Geometry.str (𝕄 := 𝕄) (Ω := Ω)

local notation "G" => 𝕄 ≃[Language.graph] 𝕄

variable {A B C D : Set Ω}

instance small_smul_set [Small.{0} A] (σ : G) : Small.{0} (σ • A : Set Ω) :=
  inferInstanceAs (Small.{0} (_ '' A))

/-- **Homogeneity for free sets.** If `A` and `B` are free over `C`, and if `ρ • A` and `τ • B` are
free over `C` for automorphisms `ρ` and `τ` over `C`, then some automorphism over `C` agrees with
`ρ` on `A` and with `τ` on `B`. -/
theorem exists_smul_eq_of_free [Small.{0} A] [Small.{0} B] (h : (𝓢).Free C A B) {ρ τ : G}
    (hρ : ρ ∈ fix 𝕄 C) (hτ : τ ∈ fix 𝕄 C) (h' : (𝓢).Free C (ρ • A) (τ • B)) :
    ∃ σ ∈ fix 𝕄 C, (∀ z ∈ A, σ • z = ρ • z) ∧ ∀ z ∈ B, σ • z = τ • z := by
  have hρC : ρ • C = C := smul_eq_of_mem_fix hρ subset_rfl
  have hτC : τ • C = C := smul_eq_of_mem_fix hτ subset_rfl
  obtain ⟨σ, h₁, h₂⟩ := exists_smul_eq_of_ind (σ := ρ) (τ := τ) h.toInd
    (by rw [hρC]; exact h'.toInd)
    (fun z hz => (mem_fix.1 hρ z hz).trans (mem_fix.1 hτ z hz).symm) fun x hx hx' y hy hy' => by
      refine iff_of_false (fun hxy => ?_) (h.not_adj x hx hx' y hy hy')
      have k₁ : ρ • x ∈ ρ • A := Set.smul_mem_smul_set hx
      have k₂ : τ • y ∈ τ • B := Set.smul_mem_smul_set hy
      refine h'.not_adj _ k₁ (fun h₃ => ?_) _ k₂ (fun h₃ => ?_) hxy
      · have h₄ : ρ • x ∈ ρ • C := hρC.symm ▸ h'.inter ▸ ⟨k₁, h₃⟩
        exact hx' (h.subset_right (Set.smul_mem_smul_set_iff.1 h₄))
      · have h₄ : τ • y ∈ τ • C := hτC.symm ▸ h'.inter ▸ ⟨h₃, k₂⟩
        exact hy' (h.subset_left (Set.smul_mem_smul_set_iff.1 h₄))
  refine ⟨σ, mem_fix.2 fun z hz => ?_, h₁, h₂⟩
  exact (h₁ z (h.subset_left hz)).trans (mem_fix.1 hρ z hz)

/-- The union of `C` and of the sets `s j • A` for `j ∈ J`. -/
def copies (C A : Set Ω) (s : ℕ → 𝕄 ≃[Language.graph] 𝕄) (J : Finset ℕ) : Set Ω :=
  C ∪ ⋃ j ∈ J, s j • A

theorem subset_copies (C A : Set Ω) (s : ℕ → G) (J : Finset ℕ) : C ⊆ copies C A s J :=
  Set.subset_union_left

theorem smul_subset_copies (C A : Set Ω) (s : ℕ → G) {J : Finset ℕ} {j : ℕ} (hj : j ∈ J) :
    s j • A ⊆ copies C A s J :=
  (Set.subset_biUnion_of_mem (u := fun j => s j • A) hj).trans Set.subset_union_right

theorem copies_mono (C A : Set Ω) (s : ℕ → G) {J J' : Finset ℕ} (h : J ⊆ J') :
    copies C A s J ⊆ copies C A s J' :=
  Set.union_subset_union_right C (Set.biUnion_subset_biUnion_left h)

theorem copies_empty (C A : Set Ω) (s : ℕ → G) : copies C A s ∅ = C := by simp [copies]

theorem copies_insert (C A : Set Ω) (s : ℕ → G) (J : Finset ℕ) (n : ℕ) :
    copies C A s (insert n J) = copies C A s J ∪ s n • A := by
  rw [copies, copies, set_biUnion_insert, Set.union_comm (s n • A), Set.union_assoc]

instance small_copies [Small.{0} A] [Small.{0} C] (s : ℕ → G) (J : Finset ℕ) :
    Small.{0} (copies C A s J) := by
  have : Small.{0} (⋃ j ∈ J, s j • A : Set Ω) := by
    have h : (⋃ j ∈ J, s j • A : Set Ω) ⊆ ⋃ j, s j • A :=
      Set.iUnion₂_subset fun j _ => Set.subset_iUnion (fun j => s j • A) j
    exact small_subset h
  exact inferInstanceAs (Small.{0} (_ ∪ _ : Set Ω))

/-- The sequence `s` of automorphisms over `C` is **free** for the set `A`: every set `s n • A` is
free over `C` from the union of the sets `s k • A` for `k < n`. -/
structure IsFreeSeq (C A : Set Ω) (s : ℕ → 𝕄 ≃[Language.graph] 𝕄) : Prop where
  /-- The automorphisms fix the elements of `C`. -/
  mem_fix : ∀ n, s n ∈ fix 𝕄 C
  /-- Every copy is free from the previous ones. -/
  free : ∀ n, (𝓢).Free C (copies C A s (range n)) (s n • A)

theorem smul_copies {τ : G} (hτ : τ ∈ fix 𝕄 C) (s : ℕ → G) (J : Finset ℕ) :
    τ • copies C A s J = copies C A (fun n => τ * s n) J := by
  rw [copies, copies, Set.smul_set_union, smul_eq_of_mem_fix hτ subset_rfl, Set.smul_set_iUnion₂]
  simp only [mul_smul]

namespace IsFreeSeq

variable {s s' : ℕ → 𝕄 ≃[Language.graph] 𝕄}

theorem mul_left (hs : IsFreeSeq C A s) {τ : G} (hτ : τ ∈ fix 𝕄 C) :
    IsFreeSeq C A fun n => τ * s n := by
  refine ⟨fun n => mul_mem hτ (hs.mem_fix n), fun n => ?_⟩
  have h := free_smul (hs.free n) τ
  rwa [smul_eq_of_mem_fix hτ subset_rfl, smul_copies hτ, ← mul_smul] at h

theorem base (hs : IsFreeSeq C A s) : (𝓢).StrongIn Set.univ C := (hs.free 0).base

theorem subset (hs : IsFreeSeq C A s) : C ⊆ A := by
  have h := (hs.free 0).subset_right
  have h₁ := Set.smul_set_mono (a := (s 0)⁻¹) h
  rwa [inv_smul_smul, smul_eq_of_mem_fix (inv_mem (hs.mem_fix 0)) subset_rfl] at h₁

/-- The union of any copies is strong. -/
theorem strongIn_copies (hs : IsFreeSeq C A s) (J : Finset ℕ) :
    (𝓢).StrongIn Set.univ (copies C A s J) := by
  induction J using Finset.induction_on_max with
  | empty =>
    rw [copies_empty]
    exact hs.base
  | insert n J hn ih =>
    rw [copies_insert]
    exact ((hs.free n).mono_left good ih (subset_copies C A s J)
      (copies_mono C A s fun j hj => mem_range.2 (hn j hj))).union

theorem free_copies (hs : IsFreeSeq C A s) {J : Finset ℕ} {n : ℕ} (hn : ∀ j ∈ J, j < n) :
    (𝓢).Free C (copies C A s J) (s n • A) :=
  (hs.free n).mono_left good (hs.strongIn_copies J) (subset_copies C A s J)
    (copies_mono C A s fun j hj => mem_range.2 (hn j hj))

/-- **Uniqueness of free sequences.** Increasing finite subsequences of the same length of two free
sequences are conjugate over `C`. -/
theorem exists_smul_eq [Small.{0} A] [Small.{0} C] (hs : IsFreeSeq C A s) (hs' : IsFreeSeq C A s')
    (n : ℕ) : ∀ i j : Fin n → ℕ, StrictMono i → StrictMono j →
      ∃ ρ ∈ fix 𝕄 C, ∀ m, ∀ z ∈ A, ρ • s (i m) • z = s' (j m) • z := by
  induction n with
  | zero => exact fun _ _ _ _ => ⟨1, one_mem _, fun m => m.elim0⟩
  | succ n ih =>
    intro i j hi hj
    obtain ⟨ρ, hρ, h⟩ := ih (fun m => i m.castSucc) (fun m => j m.castSucc)
      (hi.comp Fin.strictMono_castSucc) (hj.comp Fin.strictMono_castSucc)
    set I := univ.image fun m : Fin n => i m.castSucc with hI
    set J := univ.image fun m : Fin n => j m.castSucc with hJ
    have hIn : ∀ k ∈ I, k < i (Fin.last n) := fun k hk => by
      obtain ⟨m, -, rfl⟩ := mem_image.1 hk
      exact hi (Fin.castSucc_lt_last m)
    have hJn : ∀ k ∈ J, k < j (Fin.last n) := fun k hk => by
      obtain ⟨m, -, rfl⟩ := mem_image.1 hk
      exact hj (Fin.castSucc_lt_last m)
    have hρC : ρ • C = C := smul_eq_of_mem_fix hρ subset_rfl
    have hρI : ρ • copies C A s I = copies C A s' J := by
      have h₁ : ∀ m : Fin n, ρ • s (i m.castSucc) • A = s' (j m.castSucc) • A := fun m => by
        rw [← mul_smul]
        refine Set.image_congr fun z hz => ?_
        rw [mul_smul]
        exact h m z hz
      rw [copies, copies, Set.smul_set_union, hρC, hI, hJ, set_biUnion_finset_image,
        set_biUnion_finset_image, Set.smul_set_iUnion₂]
      simp only [h₁]
    have hfree := hs.free_copies hIn
    have hfree' := hs'.free_copies hJn
    set τ := s' (j (Fin.last n)) * (s (i (Fin.last n)))⁻¹ with hτ
    have hτA : τ • s (i (Fin.last n)) • A = s' (j (Fin.last n)) • A := by
      rw [hτ, mul_smul, inv_smul_smul]
    have hτC : τ ∈ fix 𝕄 C := mul_mem (hs'.mem_fix _) (inv_mem (hs.mem_fix _))
    obtain ⟨ρ', hρ', h₁, h₂⟩ := exists_smul_eq_of_free hfree hρ hτC
      (by rw [hρI, hτA]; exact hfree')
    refine ⟨ρ', hρ', fun m z hz => ?_⟩
    induction m using Fin.lastCases with
    | last =>
      rw [h₂ _ (Set.smul_mem_smul_set hz), hτ, mul_smul, inv_smul_smul]
    | cast m =>
      rw [h₁ _ (smul_subset_copies C A s (mem_image_of_mem _ (mem_univ m))
        (Set.smul_mem_smul_set hz))]
      exact h m z hz

end IsFreeSeq

/-- **Free sequences exist.** -/
theorem exists_isFreeSeq [Small.{0} A] [Small.{0} C] (hA : (𝓢).StrongIn Set.univ A)
    (hC : (𝓢).StrongIn Set.univ C) (hCA : C ⊆ A) :
    ∃ s : ℕ → G, s 0 = 1 ∧ IsFreeSeq C A s := by
  -- the next automorphism
  have h : ∀ B : Set Ω, ∃ σ ∈ fix 𝕄 C, Small.{0} B → (𝓢).StrongIn Set.univ B → C ⊆ B →
      (𝓢).Free C B (σ • A) := fun B => by
    by_cases hB : Small.{0} B ∧ (𝓢).StrongIn Set.univ B ∧ C ⊆ B
    · obtain ⟨h₁, h₂, h₃⟩ := hB
      obtain ⟨σ, hσ, h⟩ := exists_free (𝕄 := 𝕄) hA h₂ hC hCA h₃
      exact ⟨σ, hσ, fun _ _ _ => h.symm⟩
    · exact ⟨1, one_mem _, fun h₁ h₂ h₃ => absurd ⟨h₁, h₂, h₃⟩ hB⟩
  choose next hnext hnext' using h
  let U : ℕ → Set Ω := fun n => Nat.rec C (fun _ B => B ∪ next B • A) n
  let s : ℕ → G := fun n => next (U n)
  have hU : ∀ n, U n = copies C A s (range n) := fun n => by
    induction n with
    | zero => exact (copies_empty C A s).symm
    | succ n ih =>
      rw [range_add_one, copies_insert, ← ih]
  have hst : ∀ n, (𝓢).StrongIn Set.univ (U n) := fun n => by
    induction n with
    | zero => exact hC
    | succ n ih =>
      have hsm : Small.{0} (U n) := by
        rw [hU]
        infer_instance
      exact (hnext' (U n) hsm ih (hU n ▸ subset_copies C A s _)).union
  have hs : IsFreeSeq C A s := ⟨fun n => hnext _, fun n => by
    have hsm : Small.{0} (U n) := by
      rw [hU]
      infer_instance
    rw [← hU]
    exact hnext' (U n) hsm (hst n) (hU n ▸ subset_copies C A s _)⟩
  refine ⟨fun n => (s 0)⁻¹ * s n, inv_mul_cancel _, hs.mul_left (inv_mem (hs.mem_fix 0))⟩

end Geometry

end P0111
