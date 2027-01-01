module

public import Formalized.Common.DefinableMap
public import Formalized.Common.ODim
public import PaperLib.Analysis.AnalyticOMinimality.PowerField.AnalyticTame
public import PaperLib.Analysis.AnalyticOMinimality.SmoothCell
public import PaperLib.ModelTheory.Geometric.OMinimal.Basic
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# O-minimal expansions of the field of real numbers: definable sets, cells and dimension

In model theory, an o-minimal expansion of the field of real numbers is a structure for a
first-order language such that every definable set of real numbers is a finite union of points and
intervals (`FirstOrder.Language.IsOMinimal`). In geometry, one speaks about families of subsets of
the powers `ℝ ^ n` that satisfy certain axioms (`Real.OMinimalStructure`). In this file we prove
that the definable sets of the former are an example of the latter. We also prove that the number
`oDim S`, which is defined by the projections of `S`, is the usual dimension of a definable set `S`,
which is defined by cells.

## Main results

* `FirstOrder.Language.IsOMinimal.isOMinimalCollection`: the sets that are definable with parameters
  in an o-minimal expansion of the field of real numbers satisfy the axioms of
  `Real.OMinimalStructure`.
* `Real.OMinimalStructure.IsDefinable.isGreatest_oDim`: if `S` is definable and nonempty, then
  `oDim S` is the largest dimension of a cell that is contained in `S`. This is the definition of
  the dimension in L. van den Dries, *Tame topology and o-minimal structures*, London Math. Soc.
  Lecture Note Ser. 248, Cambridge Univ. Press, 1998, Chapter 4.
-/

@[expose] public section

open Set

/-! ### The definable sets of a structure for a first-order language -/

namespace FirstOrder.Language

variable {L : Language} [L.Structure ℝ]

/-- In an o-minimal expansion of the field of real numbers, the sets that are definable with
parameters satisfy the axioms of `Real.OMinimalStructure`. -/
theorem IsOMinimal.isOMinimalCollection (h : L.IsOMinimal ℝ)
    (hlt : (univ : Set ℝ).Definable L {v : Fin 2 → ℝ | v 0 < v 1})
    (hadd : (univ : Set ℝ).Definable L {v : Fin 3 → ℝ | v 0 + v 1 = v 2})
    (hmul : (univ : Set ℝ).Definable L {v : Fin 3 → ℝ | v 0 * v 1 = v 2}) :
    Real.IsOMinimalCollection fun n ↦ {S : Set (Fin n → ℝ) | (univ : Set ℝ).Definable L S} := by
  have hadd : L.DefinableMap ℝ fun p : ℝ × ℝ ↦ p.1 + p.2 :=
    .of_graph <| (definableMap_iff_definable.2 hadd).comp
      (g := fun p : (ℝ × ℝ) × ℝ ↦ ![p.1.1, p.1.2, p.2]) (by fun_prop)
  have hmul : L.DefinableMap ℝ fun p : ℝ × ℝ ↦ p.1 * p.2 :=
    .of_graph <| (definableMap_iff_definable.2 hmul).comp
      (g := fun p : (ℝ × ℝ) × ℝ ↦ ![p.1.1, p.1.2, p.2]) (by fun_prop)
  refine ⟨fun n ↦ definable_empty, fun n A hA ↦ hA.compl, fun n A B hA hB ↦ hA.union hB,
    fun n A hA ↦ hA.preimage_comp Fin.castSucc, fun n A hA ↦ hA.preimage_comp Fin.succ,
    fun n A hA ↦ ?_, fun n i j ↦ hlt.preimage_comp ![i, j], fun n P ↦ ?_, fun A hA ↦ ?_⟩
  · have hA := isDefinableSet_iff_definable.2 hA
    exact definableMap_iff_definable.1 (by fun_prop (disch := assumption))
  · have hP : L.DefinableMap ℝ fun x : Fin n → ℝ ↦ MvPolynomial.eval x P := by
      induction P using MvPolynomial.induction_on with
      | C a => simpa using DefinableMap.const a
      | add P Q hP hQ => simpa using hadd.comp (hP.prodMk hQ)
      | mul_X P i hP => simpa using hmul.comp (hP.prodMk (.apply i))
    exact definableMap_iff_definable.1 (by fun_prop)
  · have hA := isDefinableSet_iff_definable.2 hA
    exact isOMinimal_iff.1 h (definableMap_iff_definable₁.1 (by fun_prop (disch := assumption)))

end FirstOrder.Language

/-! ### Dimension and cells -/

namespace Real

variable {n : ℕ}

/-- The dimension of `S` is at most `d` if and only if all projections of `S` to `d + 1` coordinates
have empty interior. -/
theorem oDim_le_iff_hasDimLe {S : Set (Fin n → ℝ)} {d : ℕ} : oDim S ≤ d ↔ HasDimLe S d := by
  constructor
  · intro h σ hσ
    by_contra hne
    exact absurd (le_oDim σ hσ (ne_empty_iff_nonempty.1 hne)) (by lia)
  · intro h
    refine oDim_le_of_forall fun e σ hσ hi ↦ ?_
    by_contra! hlt
    obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by lia⟩
    exact hi.ne_empty (h.mono (by lia) σ hσ)

namespace OMinimalStructure

theorem CellType.coordIdx_injective :
    {n : ℕ} → (τ : CellType n) → Function.Injective τ.coordIdx
  | _, .nil => fun i ↦ i.elim0
  | _, .graph τ => (Fin.castSucc_injective _).comp (coordIdx_injective τ)
  | _, .band τ => by
    intro i j
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact fun _ ↦ rfl
      | cast j => intro h; simp [CellType.coordIdx, Fin.ext_iff] at h; lia
    | cast i =>
      induction j using Fin.lastCases with
      | last => intro h; simp [CellType.coordIdx, Fin.ext_iff] at h; lia
      | cast j =>
        intro h
        simp only [CellType.coordIdx, Fin.lastCases_castSucc, Function.comp_apply] at h
        rw [coordIdx_injective τ (Fin.castSucc_injective _ h)]

variable {D : OMinimalStructure}

/-- The projections of a differentiable cell to more coordinates than its dimension have empty
interior. -/
theorem IsSmoothCell.hasDimLe {k : ℕ} (hk : k ≠ 0) {τ : CellType n} {C : Set (Fin n → ℝ)}
    (hC : D.IsSmoothCell k τ C) : HasDimLe C τ.dim := by
  intro σ hσ
  obtain ⟨-, Ψ, -, hΨ, -, hinv⟩ := hC.exists_param
  have h1 : (fun x : Fin n → ℝ ↦ x ∘ σ) '' C ⊆ (fun u ↦ Ψ u ∘ σ) '' (τ.openProj '' C) := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, ⟨z, hz, rfl⟩, congrArg (· ∘ σ) (hinv z hz)⟩
  have h2 : DifferentiableOn ℝ (fun u ↦ Ψ u ∘ σ) (τ.openProj '' C) :=
    differentiableOn_pi.2 fun i ↦
      differentiableOn_pi.1 (hΨ.differentiableOn (by exact_mod_cast hk)) (σ i)
  have h3 := h2.dense_compl_image_of_dimH_lt_finrank
    ((dimH_mono (subset_univ _)).trans_lt (by
      rw [Real.dimH_univ_pi_fin, Module.finrank_fin_fun]
      exact_mod_cast Nat.lt_succ_self _))
  exact interior_eq_empty_iff_dense_compl.2 (h3.mono (compl_subset_compl.2 h1))

/-- The dimension of a cell is at most the dimension of every set that contains it. -/
theorem IsSmoothCell.dim_le_oDim {k : ℕ} {τ : CellType n} {C S : Set (Fin n → ℝ)}
    (hC : D.IsSmoothCell k τ C) (hS : C ⊆ S) : τ.dim ≤ oDim S := by
  refine (le_oDim τ.coordIdx τ.coordIdx_injective ?_).trans (oDim_mono hS)
  change (interior (τ.openProj '' C)).Nonempty
  rw [hC.isOpen_openProj_image.interior_eq]
  exact hC.nonempty.image _

/-- **Dimension by cells.** The dimension of a nonempty definable set `S` is the largest dimension
of a cell that is contained in `S`. -/
theorem IsDefinable.isGreatest_oDim {S : Set (Fin n → ℝ)} (hS : D.IsDefinable S)
    (hne : S.Nonempty) :
    IsGreatest {d | ∃ (τ : CellType n) (C : Set (Fin n → ℝ)),
      D.IsSmoothCell 0 τ C ∧ C ⊆ S ∧ τ.dim = d} (oDim S) := by
  classical
  refine ⟨?_, fun _ ⟨τ, C, hC, hCS, hd⟩ ↦ hd ▸ hC.dim_le_oDim hCS⟩
  obtain ⟨𝒟, ⟨hcell, -, hcov⟩, hcomp⟩ :=
    exists_cellPartition_smooth (D := D) (k := 1) (by norm_num) {S} (by simpa using hS)
  have : Nonempty (CellType n) := ⟨CellType.allBand n⟩
  choose! τ hτ using hcell
  -- the cells of the partition that are contained in `S`
  let s := 𝒟.filter (· ⊆ S)
  have hs (C : Set (Fin n → ℝ)) (hC : C ∈ s) : C ∈ 𝒟 ∧ C ⊆ S := Finset.mem_filter.1 hC
  have hS' : S = ⋃ C ∈ s, C := by
    refine subset_antisymm (fun x hx ↦ ?_) (iUnion₂_subset fun C hC ↦ (hs C hC).2)
    obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.1 (hcov ▸ mem_univ x : x ∈ ⋃ C ∈ 𝒟, C)
    refine mem_iUnion₂.2 ⟨C, Finset.mem_filter.2 ⟨hC, ?_⟩, hxC⟩
    exact (hcomp C hC S (by simp)).resolve_right fun h ↦ disjoint_left.1 h hxC hx
  have hsne : s.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    rw [hS'] at hx
    obtain ⟨C, hC, -⟩ := mem_iUnion₂.1 hx
    exact ⟨C, hC⟩
  obtain ⟨C, hC, hmax⟩ := s.exists_max_image (fun C ↦ (τ C).dim) hsne
  have hdim : HasDimLe S (τ C).dim := by
    have := hasDimLe_biUnion_finset (D := D) s (X := id)
      (fun C hC ↦ (hτ C (hs C hC).1).isDefinable)
      fun C' hC' ↦ ((hτ C' (hs C' hC').1).hasDimLe one_ne_zero).mono (hmax C' hC')
    rw [hS']
    exact this
  have hC1 := hτ C (hs C hC).1
  exact ⟨τ C, C, hC1.of_le (by norm_num), (hs C hC).2,
    (hC1.dim_le_oDim (hs C hC).2).antisymm (oDim_le_iff_hasDimLe.2 hdim)⟩

end OMinimalStructure

end Real
