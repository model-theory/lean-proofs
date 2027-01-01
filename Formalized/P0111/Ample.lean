module

public import Formalized.P0111.Nonforking
public import Formalized.Common.Hyperimaginary.Ample

/-!
# P0111: hyperimaginaries and ampleness

Let `𝕄` be a graph with a geometry `Ω`.

* `P0111.Geometry.eliminatesHyperimaginaries`: every hyperimaginary `e` of `𝕄` can be eliminated.
  Let `F` be a finite set of points and lines that is invariant under the automorphisms that fix
  `e`. The permutations of `F` by these automorphisms are given by an imaginary, and all these
  imaginaries together are interdefinable with `e`.
* `P0111.Geometry.not_isAmple`: the graph `𝕄` is not `3`-ample. An edge between `a₃` and `a₀` would
  be supported by lines that belong to the closures of `a₁` and of `a₂`, and hence to the base
  (`P0111.Str.ind_of_ample`).
-/

@[expose] public section

namespace P0111

open Finset Str FirstOrder FirstOrder.Language MulAction

open scoped FirstOrder.Language.AutGroup Pointwise

/-- The combinatorial part of the proof that the graph is not `3`-ample. -/
theorem Str.ind_of_ample {Ω : Type*} {S : Str Ω} (hS : S.Good Set.univ)
    {A₀ A₁ A₂ A₃ O P P' Q Q' : Set Ω} (h₁ : S.Ind A₁ Q P) (h₂ : S.Ind A₂ Q' P')
    (hA₀ : S.StrongIn Set.univ A₀) (hA₃ : S.StrongIn Set.univ A₃) (hO : S.StrongIn Set.univ O)
    (hA₀P : A₀ ⊆ P) (hA₃Q : A₃ ⊆ Q) (hA₃Q' : A₃ ⊆ Q') (hOP' : O ⊆ P')
    (hA₂O : A₂ ⊆ O) (hPP' : P ⊆ P') (hD : A₀ ∩ A₁ ⊆ A₃) (hPO : P ∩ O = A₀)
    (hP' : P' ∩ (Q ∪ P) ⊆ P) : S.Ind (A₀ ∩ A₁) A₃ A₀ := by
  have hA₀O : A₀ ⊆ O := hPO ▸ Set.inter_subset_right
  set Y := S.cl (A₃ ∪ A₀) with hY
  have hYst : S.StrongIn Set.univ Y := strongIn_cl _ _
  have hA₀Y : A₀ ⊆ Y := Set.subset_union_right.trans (subset_cl _ _)
  have hA₃Y : A₃ ⊆ Y := Set.subset_union_left.trans (subset_cl _ _)
  have hYQP : Y ⊆ Q ∪ P := cl_subset h₁.union (Set.union_subset_union hA₃Q hA₀P)
  have hYQO : Y ⊆ Q' ∪ O := cl_subset (h₂.mono_right hS hO hA₂O hOP').union
    (Set.union_subset_union hA₃Q' hA₀O)
  have i₁ : ∀ z ∈ Q, z ∈ P → z ∈ A₁ := fun z hz hz' => h₁.inter ▸ ⟨hz, hz'⟩
  have i₂ : ∀ z ∈ Q', z ∈ P' → z ∈ A₂ := fun z hz hz' => h₂.inter ▸ ⟨hz, hz'⟩
  have hYP : ∀ z ∈ Y, z ∈ P → z ∈ A₀ := fun z hz hzP => by
    refine hPO ▸ ⟨hzP, (hYQO hz).elim (fun h => hA₂O (i₂ z h (hPP' hzP))) id⟩
  -- elements of `Y ∩ Q` outside `A₀` do not belong to `P'`
  have hv : ∀ v ∈ Y ∩ Q, v ∉ A₀ → v ∉ P ∧ v ∉ P' := fun v hv hv' => by
    have h₃ : v ∉ P := fun h => hv' (hYP v hv.1 h)
    exact ⟨h₃, fun h => h₃ (hP' ⟨h, hYQP hv.1⟩)⟩
  have hu : ∀ u ∈ A₀, u ∉ Y ∩ Q → u ∈ P ∧ u ∉ Q := fun u hu hu' =>
    ⟨hA₀P hu, fun h => hu' ⟨hA₀Y hu, h⟩⟩
  have key : S.Ind (A₀ ∩ A₁) (Y ∩ Q) A₀ := by
    refine ⟨hYst.inter h₁.left, hA₀, Set.Subset.antisymm (fun z hz => ⟨hz.2, ?_⟩)
      (Set.subset_inter (Set.subset_inter (hD.trans hA₃Y) (hD.trans hA₃Q))
        Set.inter_subset_left), ?_, fun x hx l hl hxl => ?_, fun x hx hx' y hy hy' hxy i hi => ?_⟩
    · exact i₁ z hz.1.2 (hA₀P hz.2)
    · have h₃ : Y ∩ Q ∪ A₀ = Y := by
        refine Set.Subset.antisymm (Set.union_subset Set.inter_subset_left hA₀Y) fun z hz => ?_
        exact (hYQP hz).imp (fun h => ⟨hz, h⟩) (hYP z hz)
      rwa [h₃]
    · by_contra! hno
      by_cases hxA : x ∈ A₀
      · have hlA : l ∉ A₀ := hno.2 hxA
        have hlQ := hl.resolve_right hlA
        have hx := hu x hxA fun h => hno.1 h hlQ
        rcases h₁.inc x (.inr hx.1) l (.inl hlQ.2) hxl with h | h
        exacts [hx.2 h.1, (hv l hlQ hlA).1 h.2]
      · have hxQ := hx.resolve_right hxA
        have hlJ : l ∉ Y ∩ Q := hno.1 hxQ
        have hl := hu l (hl.resolve_left hlJ) hlJ
        rcases h₁.inc x (.inl hxQ.2) l (.inr hl.1) hxl with h | h
        exacts [hl.2 h.2, (hv x hxQ hxA).1 h.1]
    · have hy := hu y hy hy'
      have hxP := hv x hx hx'
      obtain ⟨l, hl, hli, hxl, hyl⟩ := h₁.adj x hx.2 hxP.1 y hy.1 hy.2 hxy i hi
      have hlP := h₁.subset_right hl
      have hxQ' : x ∈ Q' := (hYQO hx.1).resolve_right fun h => hxP.2 (hOP' h)
      refine ⟨l, ⟨?_, hl⟩, hli, hxl, hyl⟩
      rcases h₂.inc x (.inl hxQ') l (.inr (hPP' hlP)) hxl with h | h
      exacts [hPO ▸ ⟨hlP, hA₂O (i₂ l h.2 (hPP' hlP))⟩, absurd h.1 hxP.2]
  exact key.mono_left hS hA₃ hD (Set.subset_inter hA₃Y hA₃Q)

namespace Geometry

variable {𝕄 : Type 1} (Ω : Type 1) [Language.graph.Structure 𝕄] [Geometry 𝕄 Ω]

local notation "𝓢" => Geometry.str (𝕄 := 𝕄) (Ω := Ω)

local notation "G" => 𝕄 ≃[Language.graph] 𝕄

include Ω

/-- Every small set of hyperimaginaries has a small set of points and lines with few conjugates. -/
theorem small_bddElems_of_small (Z : Set (Hyperimaginary.{0, 0, 1, 0} Language.graph 𝕄))
    [Small.{0} Z] : Small.{0} (bddElems Ω Z) := by
  obtain ⟨W, hW, hWZ⟩ := exists_fix_le (Ω := Ω) Z
  exact small_bddElems hWZ

/-- **Elimination of hyperimaginaries.** -/
theorem eliminatesHyperimaginaries :
    EliminatesHyperimaginaries.{0, 0, 1, 0} Language.graph 𝕄 := by
  classical
  intro e
  set E := bddElems Ω {e} with hE
  have hEs : Small.{0} E := small_bddElems_of_small Ω {e}
  let I : Type 1 := {F : Finset Ω // (F : Set Ω) ⊆ E ∧ ∀ σ ∈ fixGroup {e}, σ • F = F}
  have hI : Small.{0} I := by
    refine small_of_injective (f := fun F : I => ({z | z.1 ∈ F.1} : Set E)) fun F F' h => ?_
    refine Subtype.ext (Finset.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩)
    · exact (Set.ext_iff.1 h ⟨z, F.2.1 (mem_coe.2 hz)⟩).1 hz
    · exact (Set.ext_iff.1 h ⟨z, F'.2.1 (mem_coe.2 hz)⟩).2 hz
  -- the automorphisms that permute `F` in the same way as an automorphism over `e`
  let K : I → Subgroup G := fun F =>
    { carrier := {σ | ∃ h ∈ fixGroup {e}, ∀ z ∈ F.1, σ • z = h • z}
      one_mem' := ⟨1, one_mem _, fun _ _ => rfl⟩
      mul_mem' := by
        rintro σ τ ⟨h, hh, hσ⟩ ⟨h', hh', hτ⟩
        refine ⟨h * h', mul_mem hh hh', fun z hz => ?_⟩
        rw [mul_smul, mul_smul, hτ z hz]
        exact hσ _ (F.2.2 h' hh' ▸ smul_mem_smul_finset hz)
      inv_mem' := by
        rintro σ ⟨h, hh, hσ⟩
        refine ⟨h⁻¹, inv_mem hh, fun z hz => ?_⟩
        have hz' : h⁻¹ • z ∈ F.1 := F.2.2 h⁻¹ (inv_mem hh) ▸ smul_mem_smul_finset hz
        rw [inv_smul_eq_iff, hσ _ hz', smul_inv_smul] }
  have hK : ∀ F : I, fix 𝕄 (F.1 : Set Ω) ≤ K F := fun F σ hσ =>
    ⟨1, one_mem _, fun z hz => (mem_fix.1 hσ z hz).trans (one_smul _ z).symm⟩
  choose s hs hs' using fun F : I => exists_isImaginary F.1.finite_toSet (hK F)
  refine ⟨Shrink.{0} I, fun i => s ((equivShrink I).symm i), fun i => hs _, fun σ => ?_⟩
  constructor
  · intro hσ i
    exact (hs' _ σ).2 ⟨σ, fun e' he' => by rwa [Set.mem_singleton_iff.1 he'], fun _ _ => rfl⟩
  · intro hσ
    obtain ⟨h, hh, hσh⟩ := exists_mem_fixGroup_smul_eq {e} (A := E) (h := fun z => σ • z)
      fun F hF => by
        obtain ⟨F', hFF', hF'E, hF'⟩ := exists_finset_invariant hF
        have h₁ : σ • s _ = s _ := hσ (equivShrink I ⟨F', hF'E, hF'⟩)
        rw [Equiv.symm_apply_apply] at h₁
        obtain ⟨h, hh, h₂⟩ := (hs' _ σ).1 h₁
        exact ⟨h, hh, fun z hz => (h₂ z (hFF' hz)).symm⟩
    have h₁ : h⁻¹ * σ ∈ fixGroup {e} :=
      fix_bddElems_le {e} (conj_mem_fix fun z hz => (hσh z hz).symm)
    have h₂ := mul_mem hh h₁
    rw [mul_inv_cancel_left] at h₂
    exact h₂ e rfl

variable {Ω} in
theorem bddElems_inter {X Y Z : Set (Hyperimaginary.{0, 0, 1, 0} Language.graph 𝕄)}
    (h : bdd X ∩ bdd Y = bdd Z) : bddElems Ω X ∩ bddElems Ω Y = bddElems Ω Z := by
  ext z
  rw [Set.mem_inter_iff, ← code_mem_bdd_iff, ← code_mem_bdd_iff, ← code_mem_bdd_iff, ← h]
  rfl

variable {Ω} in
theorem bddElems_subset {X Y : Set (Hyperimaginary.{0, 0, 1, 0} Language.graph 𝕄)} (h : X ⊆ Y) :
    bddElems Ω X ⊆ bddElems Ω Y :=
  bddElems_mono (fixGroup_anti h)

/-- **The graph is not `3`-ample.** -/
theorem not_isAmple : ¬ IsAmple.{0, 0, 1, 0} Language.graph 𝕄 3 := by
  rintro ⟨A, a, hA, ha, hdep, hind, hbdd⟩
  have hS : (𝓢).Good Set.univ := good
  refine hdep ((independent_iff_ind (Ω := Ω)).2 ?_)
  have e₀ : ⋃ j < 0, a j = ∅ := by simp
  have e₁ : ⋃ j < 1, a j = a 0 := by simp
  have e₂ : ⋃ j < 2, a j = a 0 ∪ a 1 := by
    ext e
    simp only [Set.mem_iUnion, Set.mem_union, exists_prop]
    constructor
    · rintro ⟨j, hj, he⟩
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      exacts [.inl he, .inr he]
    · rintro (he | he)
      exacts [⟨0, by omega, he⟩, ⟨1, by omega, he⟩]
  have b₀ := bddElems_inter (Ω := Ω) (hbdd 0 (by omega))
  have b₁ := bddElems_inter (Ω := Ω) (hbdd 1 (by omega))
  have b₂ := bddElems_inter (Ω := Ω) (hbdd 2 (by omega))
  have h₁ := hind 1 le_rfl (by omega)
  have h₂ := hind 2 (by omega) (by omega)
  rw [e₀, Set.union_empty] at b₀
  rw [e₁] at b₁ h₁
  rw [e₂] at b₂ h₂
  have h₁ := (independent_iff_ind (Ω := Ω)).1 h₁
  have h₂ := (independent_iff_ind (Ω := Ω)).1 h₂
  rw [Set.union_comm (a 0) A, ← b₀]
  refine Str.ind_of_ample hS h₁ h₂ (strongIn_bddElems _) (strongIn_bddElems _)
    (strongIn_bddElems (A ∪ a 0 ∪ a 2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact bddElems_subset (by grind)
  · exact bddElems_subset (by grind)
  · exact bddElems_subset (by grind)
  · exact bddElems_subset (by grind)
  · exact bddElems_subset (by grind)
  · exact bddElems_subset (by grind)
  · rw [b₀]
    exact bddElems_subset (by grind)
  · rw [← b₁]
    congr 2
    grind
  · rintro z ⟨hz, hz'⟩
    have h₃ : z ∈ bddElems Ω (A ∪ (a 0 ∪ a 1)) := b₂ ▸ ⟨bddElems_subset (by grind) hz,
      hz'.elim (fun h => bddElems_subset (by grind) h) fun h => bddElems_subset (by grind) h⟩
    exact bddElems_subset (by grind) h₃

end Geometry

end P0111
