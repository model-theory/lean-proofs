module

public import Formalized.P0112.Columns

/-!
# The composed function has more degrees of freedom

Let a function in a family with `k ≥ 2` degrees of freedom be given, and let `z` be the value of the
composed function at the argument `x` (`FirstOrder.Language.Columns`). We take a Morley sequence of
copies of these data over the parameters `H` of the composed function. Then we get an indiscernible
sequence of points of the graph of the composed function, and we show that its first `2k - 1` terms
are independent.

The points `sᵢ` of the copy with number `j` form the `j`-th column of an array. The points in the
`i`-th row are values of one function, so any `k` of them determine the whole row, and different
rows are independent.

* `FirstOrder.Language.Columns.Copies`: copies of the data that are independent over `H`.
* `FirstOrder.Language.Columns.Copies.row`: any `k` points of a row determine the others.
* `FirstOrder.Language.Columns.Copies.isFree`: the points in `k` columns are free.
* `FirstOrder.Language.Columns.hasWitness`: the type of the graph points over `C` has a
  `(2k - 1)`-witness.
-/

@[expose] public section

universe u v w u₁ u₂ u₃

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {C : Set 𝕄} {ρ : Type u₁}
  {x₀ : ρ → 𝕄} {σ : Type u₂} {z₀ : σ} {k : ℕ} {κ : Cardinal.{w}}

namespace GraphData

variable (G : L.GraphData κ C x₀ z₀ k)

theorem iUnion_t_subset : ⋃ a, range (G.t a) ⊆ G.B := iUnion_subset G.t_subset

theorem params_subset_left (τ : Fin k ⊕ {s // s ≠ z₀} → 𝕄 ≃[L] 𝕄) : C ⊆ G.params τ :=
  subset_union_left.trans subset_union_left

theorem F_subset_params (τ : Fin k ⊕ {s // s ≠ z₀} → 𝕄 ≃[L] 𝕄) : G.F ⊆ G.params τ :=
  subset_union_right.trans subset_union_left

theorem image_subset_params (τ : Fin k ⊕ {s // s ≠ z₀} → 𝕄 ≃[L] 𝕄) (i : Fin k ⊕ {s // s ≠ z₀}) :
    τ i '' G.B ⊆ G.params τ :=
  (subset_iUnion (fun i => τ i '' G.B) i).trans subset_union_right

variable [BigMonster L κ 𝕄] [RegularUncountable κ] [IsSimpleIn L 𝕄] [SmallerThan κ C]
  [SmallerThan κ ρ]

/-- The coordinates of a graph point are independent. -/
theorem indepFam_q : L.IndepFam C fun s => range (G.q s) := by
  by_cases h : ∃ s, s ≠ z₀
  · exact (G.isFree_sum h).indepFam.comp_injective (f := Sum.inr) Sum.inr_injective
  · refine .of_forall_ne fun s => ?_
    have h₀ : HasExistenceIn L 𝕄 := inferInstance
    refine (h₀.forkIndep_empty C _).mono_right (iUnion₂_subset fun s' hs' => ?_)
    exact absurd ((not_not.1 fun hs => h ⟨s', hs⟩).trans (not_not.1 fun hs => h ⟨s, hs⟩).symm) hs'

/-- **Variation of the argument.** Let `E` be a set that contains the parameters `B`, such that the
argument `y` is independent from `E` over `C`, and such that the graph point `(y, z)` is independent
from `E` over `B`. If the value `z` lies in the span of a part `D ⊇ F` of `E` and `y`, then the
function is determined by `D`: the points `tᵢ` lie in the span of `D`. -/
theorem subset_span_of_value [Finite σ] (h₀ : L.IsRegularSet κ C (range x₀)) {D E : Set 𝕄}
    [SmallerThan κ E] (hBE : G.B ⊆ E) (hDE : D ⊆ E) (hFD : G.F ⊆ D)
    (hy : L.ForkIndep C (argsOf z₀ G.q) E) (hyz : L.ForkIndep G.B (⋃ s, range (G.q s)) E)
    (hz : range (G.q z₀) ⊆ L.span C x₀ (D ∪ argsOf z₀ G.q)) (a : Fin k) :
    range (G.t a) ⊆ L.span C x₀ D := by
  have := G.smallerThan_B
  have : SmallerThan κ D := .of_subset hDE
  have hCB := G.base_subset
  have hrange : (range fun p : σ × ρ => G.q p.1 p.2) = ⋃ s, range (G.q s) := by
    ext x
    simp
  -- copies of the graph point over `E` that are independent over `E`
  obtain ⟨c, hc, hc₀⟩ := exists_isMorleySequenceOver L E fun p : σ × ρ => G.q p.1 p.2
  choose φ hφ hφc using fun b : Fin k => (isMorleySequenceOver_iff.1 hc).1.conjOver 0 b
  have hφq (b : Fin k) : φ b '' (⋃ s, range (G.q s)) = range (c b) := by
    rw [← hrange, ← hc₀, ← range_comp, hφc b]
  have hE : L.IndepFam E fun b => φ b '' ⋃ s, range (G.q s) := by
    simp only [hφq]
    exact hc.indepFam.comp_injective Fin.val_injective
  -- they determine the function
  have h₁ : L.IndepFam G.B fun b => φ b '' ⋃ s, range (G.q s) := by
    refine (IndepFam.descend (A := E) (by rwa [union_eq_right.2 hBE]) fun b => ?_).1
    have := hyz.image_of_fixes forkSmall_isInvariant ((hφ b).mono hBE)
    rwa [(hφ b).image_eq] at this
  have h₂ := G.subset_span φ (fun b => (hφ b).mono hBE) h₁
  -- the values of the copies lie in the span of `D` and the arguments of the copies
  have hφC (b : Fin k) : (φ b).Fixes C := (hφ b).mono (hCB.trans hBE)
  have h₃ : ⋃ b, range (G.t b) ⊆ L.span C x₀ (D ∪ ⋃ b, φ b '' argsOf z₀ G.q) := by
    refine h₂.trans (h₀.span_subset_span (union_subset ?_ (iUnion_subset fun b => ?_)))
    · exact (hFD.trans subset_union_left).trans Language.subset_span
    · have hb : φ b '' argsOf z₀ G.q ⊆ D ∪ ⋃ b, φ b '' argsOf z₀ G.q :=
        (subset_iUnion (fun b => φ b '' argsOf z₀ G.q) b).trans subset_union_right
      rw [iUnion_range_eq (z₀ := z₀), image_union]
      refine union_subset ?_ (hb.trans Language.subset_span)
      refine (image_mono hz).trans ?_
      rw [image_span (hφC b), image_union, ((hφ b).mono hDE).image_eq]
      exact span_mono (union_subset subset_union_left hb)
  -- but these arguments are independent from `E`
  have h₄ : L.ForkIndep C (⋃ b, φ b '' argsOf z₀ G.q) E := by
    refine (IndepFam.descend (A := E) ?_ fun b => ?_).2
    · rw [union_eq_right.2 (hCB.trans hBE)]
      refine hE.mono fun b => image_mono ?_
      rw [iUnion_range_eq (z₀ := z₀)]
      exact subset_union_right
    · have := hy.image_of_fixes forkSmall_isInvariant (hφC b)
      rwa [(hφ b).image_eq] at this
  by_contra h
  rw [h₀.range_subset_span_iff (G.conjOver_t a), not_not] at h
  have hta : range (G.t a) ⊆ E := (G.t_subset a).trans hBE
  refine (h₀.range_subset_span_iff (G.conjOver_t a)).1
    ((subset_iUnion (fun b => range (G.t b)) a).trans h₃) ?_
  indep only [h, h₄, hDE, hta]

end GraphData

namespace Columns

variable {G : L.GraphData κ C x₀ z₀ k} (D : Columns G)

/-- All elements that occur in the data: the parameters of the given function, the new argument, the
old argument and the value. -/
def all : Set 𝕄 := G.B ∪ argsOf z₀ D.x ∪ argsOf z₀ G.q ∪ range (G.q z₀)

theorem B_subset_all : G.B ⊆ D.all :=
  subset_union_left.trans (subset_union_left.trans subset_union_left)

theorem args_subset_all : argsOf z₀ D.x ⊆ D.all :=
  subset_union_right.trans (subset_union_left.trans subset_union_left)

theorem q_subset_all (s : σ) : range (G.q s) ⊆ D.all := by
  by_cases hs : s = z₀
  · subst hs
    exact subset_union_right
  · exact (subset_biUnion_of_mem (u := fun s => range (G.q s)) hs).trans
      (subset_union_right.trans subset_union_left)

theorem s_subset_all (i : Fin k ⊕ {s // s ≠ z₀}) : range (G.s i) ⊆ D.all := by
  refine (G.range_s_subset i).trans (union_subset D.B_subset_all ?_)
  exact iUnion₂_subset fun s _ => D.q_subset_all s

/-- The images of the entries of the given graph point under the `i`-th automorphism. -/
theorem image_q (i : Fin k ⊕ {s // s ≠ z₀}) :
    D.τ i '' ⋃ s, range (G.q s) = argsOf z₀ D.x ∪ range (G.s i) := by
  rw [iUnion_range_eq (z₀ := z₀), image_union, image_argsOf, argsOf_congr (D.comp_arg i),
    ← range_comp, D.comp_value, union_comm]

/-- Copies of the data that are independent over the parameters of the composed function. -/
structure Copies (ι : Type u₃) where
  /-- The automorphisms that give the copies. -/
  θ : ι → 𝕄 ≃[L] 𝕄
  fixes (j : ι) : (θ j).Fixes (G.params D.τ)
  indepFam : L.IndepFam (G.params D.τ) fun j => θ j '' D.all

/-- The points `sᵢ` lie in the span of the parameters of the new function and the new argument. -/
theorem s_subset_span (i : Fin k ⊕ {s // s ≠ z₀}) :
    range (G.s i) ⊆ L.span C x₀ (D.τ i '' G.B ∪ argsOf z₀ D.x) := by
  have := image_mono (f := D.τ i) G.value_subset
  rwa [← range_comp, D.comp_value, image_span (D.fixes i), image_union, image_argsOf,
    argsOf_congr (D.comp_arg i)] at this

theorem smallerThan_all [RegularUncountable κ] [SmallerThan κ ρ] [Finite σ] :
    SmallerThan κ D.all := by
  have := G.smallerThan_B
  unfold all
  infer_instance

theorem smallerThan_params [RegularUncountable κ] [SmallerThan κ C] [Finite σ] :
    SmallerThan κ (G.params D.τ) := by
  have := G.smallerThan_B
  have : SmallerThan κ G.F := .of_subset G.F_subset
  unfold GraphData.params
  infer_instance

variable [BigMonster L κ 𝕄] [RegularUncountable κ] [IsSimpleIn L 𝕄] [SmallerThan κ C]
  [SmallerThan κ ρ] [Finite σ]

/-- The value `z` lies in the span of the parameters of the composed function and the new
argument. -/
theorem value_subset_span (h₀ : L.IsRegularSet κ C (range x₀)) :
    range (G.q z₀) ⊆ L.span C x₀ (G.params D.τ ∪ argsOf z₀ D.x) := by
  have := G.smallerThan_B
  have := D.smallerThan_params
  have hF : SmallerThan κ G.F := .of_subset G.F_subset
  have hs (i : Fin k ⊕ {s // s ≠ z₀}) :
      range (G.s i) ⊆ L.span C x₀ (G.params D.τ ∪ argsOf z₀ D.x) :=
    (D.s_subset_span i).trans (span_mono (union_subset_union_left _ (G.image_subset_params _ i)))
  refine G.value_subset.trans (h₀.span_subset_span (union_subset ?_ ?_))
  · refine G.B_subset.trans (h₀.span_subset_span (union_subset ?_ (iUnion_subset fun a => ?_)))
    · exact ((G.F_subset_params _).trans subset_union_left).trans subset_span
    · exact hs (.inl a)
  · exact iUnion₂_subset fun s h => hs (.inr ⟨s, h⟩)

/-- The new graph point depends on the parameters of the composed function. -/
theorem not_forkIndep (h₀ : L.IsRegularSet κ C (range x₀)) :
    ¬ L.ForkIndep C (range (G.q z₀) ∪ argsOf z₀ D.x) (G.params D.τ) := by
  intro h
  have := D.smallerThan_params
  -- the coordinates of the new graph point are independent
  have h₁ : L.ForkIndep C (range (G.q z₀)) (argsOf z₀ D.x) := by
    have h₂ : L.ForkIndep C (range (G.q z₀)) (argsOf z₀ G.q) :=
      G.indepFam_q.forkIndep (s := {z₀}) (t := {z₀}ᶜ) disjoint_compl_right (by simp)
        subset_union_right
    obtain ⟨μ, hμ, hμx⟩ := D.conjOver
    have hμs (s : σ) : μ ∘ G.q s = D.x s := funext fun r => congr_fun hμx (s, r)
    have := h₂.image_of_fixes forkSmall_isInvariant hμ
    rwa [← range_comp, hμs, D.x_value, image_argsOf, funext hμs] at this
  refine (h₀.range_subset_span_iff (G.conjOver_q z₀)).1 (D.value_subset_span h₀) ?_
  indep only [h, h₁]

namespace Copies

variable {D} {ι : Type u₃} (c : D.Copies ι)

/-- The fixed arguments of all functions and the new arguments in all copies. -/
def base : Set 𝕄 :=
  G.F ∪ (⋃ i, D.τ i '' G.F) ∪ ⋃ j, c.θ j '' argsOf z₀ D.x

omit [BigMonster L κ 𝕄] [RegularUncountable κ] [IsSimpleIn L 𝕄] [SmallerThan κ C] [SmallerThan κ ρ]
  [Finite σ] in
theorem fixes_base (j : ι) : (c.θ j).Fixes C := (c.fixes j).mono (G.params_subset_left _)

omit [BigMonster L κ 𝕄] [RegularUncountable κ] [IsSimpleIn L 𝕄] [SmallerThan κ C] [SmallerThan κ ρ]
  [Finite σ] in
theorem conjOver_s (j : ι) (i : Fin k ⊕ {s // s ≠ z₀}) : L.ConjOver C x₀ (c.θ j ∘ G.s i) :=
  (G.conjOver_s i).trans ⟨c.θ j, c.fixes_base j, rfl⟩

omit [BigMonster L κ 𝕄] [IsSimpleIn L 𝕄] [SmallerThan κ C] in
theorem smallerThan_base [Finite ι] : SmallerThan κ c.base := by
  have := G.smallerThan_B
  have : SmallerThan κ G.F := .of_subset G.F_subset
  unfold base
  infer_instance

/-- Any `k` points of a row determine the values of the function that belongs to this row at the
fixed arguments. -/
theorem row_t {K : Finset ι} (hK : K.card = k) (i : Fin k ⊕ {s // s ≠ z₀}) :
    ⋃ a, range (D.τ i ∘ G.t a) ⊆
      L.span C x₀ (c.base ∪ ⋃ j ∈ (K : Set ι), range (c.θ j ∘ G.s i)) := by
  have := G.smallerThan_B
  have := D.smallerThan_params
  let g : Fin k ≃ K := (Finset.equivFinOfCardEq hK).symm
  have hP := G.image_subset_params D.τ i
  -- the graph points of the `k` copies are independent over the parameters of the function
  have h₁ : L.IndepFam (D.τ i '' G.B) fun a : Fin k =>
      c.θ (g a) '' (argsOf z₀ D.x ∪ range (G.s i)) := by
    refine (IndepFam.descend (A := G.params D.τ) ?_ fun a => ?_).1
    · rw [union_eq_right.2 hP]
      refine (c.indepFam.comp_injective (f := fun a => (g a : ι))
        (Subtype.val_injective.comp g.injective)).mono fun a => ?_
      exact image_mono (union_subset D.args_subset_all (D.s_subset_all i))
    · have := (D.forkIndep_row i).image_of_fixes forkSmall_isInvariant ((c.fixes (g a)).mono hP)
      rwa [(c.fixes (g a)).image_eq] at this
  -- we move them back to the given function, and recover its values there
  have h₂ := G.subset_span (fun a => (D.τ i).symm.comp ((c.θ (g a)).comp (D.τ i)))
    (fun a b hb => by
      change (D.τ i).symm (c.θ (g a) (D.τ i b)) = b
      rw [c.fixes (g a) _ (hP (mem_image_of_mem _ hb)), Equiv.symm_apply_apply]) (by
      have := h₁.image_base (D.τ i).symm
      simpa only [Equiv.symm_image_image, Equiv.image_comp, D.image_q] using this)
  have h₃ := image_mono (f := D.τ i) h₂
  rw [image_span (D.fixes i), image_union, image_iUnion, image_iUnion] at h₃
  simp only [Equiv.image_comp, D.image_q, Equiv.image_symm_image, ← range_comp] at h₃
  refine h₃.trans (span_mono (union_subset ?_ (iUnion_subset fun a => ?_)))
  · exact (((subset_iUnion (fun i => D.τ i '' G.F) i).trans subset_union_right).trans
      subset_union_left).trans subset_union_left
  · rw [image_union, ← range_comp]
    refine union_subset ?_ ?_
    · exact ((subset_iUnion (fun j => c.θ j '' argsOf z₀ D.x) (g a)).trans
        subset_union_right).trans subset_union_left
    · exact (subset_biUnion_of_mem (u := fun j => range (c.θ j ∘ G.s i)) (g a).2).trans
        subset_union_right

/-- Any `k` points of a row determine the whole row. -/
theorem row (h₀ : L.IsRegularSet κ C (range x₀)) [Finite ι] {K : Finset ι} (hK : K.card = k)
    (i : Fin k ⊕ {s // s ≠ z₀}) (j : ι) : range (c.θ j ∘ G.s i) ⊆
      L.span C x₀ (c.base ∪ ⋃ j ∈ (K : Set ι), range (c.θ j ∘ G.s i)) := by
  have := c.smallerThan_base
  have := image_mono (f := c.θ j) (D.s_subset_span i)
  rw [← range_comp, image_span (c.fixes_base j), image_union,
    ((c.fixes j).mono (G.image_subset_params _ i)).image_eq] at this
  refine this.trans (h₀.span_subset_span (union_subset ?_ ?_))
  · -- the parameters of the function lie in the span of its values at the fixed arguments
    have h₁ := image_mono (f := D.τ i) G.B_subset
    rw [image_span (D.fixes i), image_union, image_iUnion] at h₁
    simp only [← range_comp] at h₁
    refine h₁.trans (h₀.span_subset_span (union_subset ?_ (c.row_t hK i)))
    exact (((subset_iUnion (fun i => D.τ i '' G.F) i).trans subset_union_right).trans
      subset_union_left).trans (subset_union_left.trans subset_span)
  · exact (((subset_iUnion (fun j => c.θ j '' argsOf z₀ D.x) j).trans
      subset_union_right).trans subset_union_left).trans subset_span

/-- The new arguments of the copies are independent over `C`, and they are independent from the
parameters of the composed function. -/
theorem indepFam_args [Finite ι] : L.IndepFam C (fun j => c.θ j '' argsOf z₀ D.x) ∧
    L.ForkIndep C (⋃ j, c.θ j '' argsOf z₀ D.x) (G.params D.τ) := by
  have := D.smallerThan_params
  refine IndepFam.descend ?_ fun j => ?_
  · rw [union_eq_right.2 (G.params_subset_left _)]
    exact c.indepFam.mono fun j => image_mono D.args_subset_all
  · have := D.forkIndep_args.image_of_fixes forkSmall_isInvariant (c.fixes_base j)
    rwa [(c.fixes j).image_eq] at this

/-- The values of all functions at the fixed arguments are free over the fixed arguments and the new
arguments. -/
theorem isFree_t [Finite ι] : L.IsFree C c.base
    fun p : (Fin k ⊕ {s // s ≠ z₀}) × Fin k => D.τ p.1 ∘ G.t p.2 := by
  have := G.smallerThan_B
  have : SmallerThan κ G.F := .of_subset G.F_subset
  have := D.smallerThan_params
  -- the parameters of all functions are independent from the fixed and the new arguments
  have h₁ : L.ForkIndep C (⋃ i, D.τ i '' G.B) (G.F ∪ ⋃ j, c.θ j '' argsOf z₀ D.x) := by
    have h₂ : L.ForkIndep C (⋃ i, D.τ i '' G.B) G.F := by
      refine D.indepFam.forkIndep (s := {none}ᶜ) (t := {none}) disjoint_compl_left ?_ (by simp)
      exact iUnion_subset fun i => subset_biUnion_of_mem
        (u := fun o : Option _ => o.elim G.F fun i => D.τ i '' G.B) (x := some i) (by simp)
    have h₃ : L.ForkIndep C (⋃ j, c.θ j '' argsOf z₀ D.x) (G.F ∪ ⋃ i, D.τ i '' G.B) := by
      refine c.indepFam_args.2.mono_right (union_subset (G.F_subset_params _) ?_)
      exact iUnion_subset (G.image_subset_params _)
    indep only [h₂, h₃]
  -- the family of the fixed arguments and the values of all functions
  have h₄ : L.IndepFam C fun i => D.τ i '' G.B :=
    D.indepFam.comp_injective (Option.some_injective _)
  have h₅ : L.IndepFam C fun p : Σ _ : Fin k ⊕ {s // s ≠ z₀}, Option (Fin k) =>
      p.2.elim (D.τ p.1 '' G.F) fun a => range (D.τ p.1 ∘ G.t a) := by
    refine h₄.sigma (J := fun _ => Option (Fin k))
      (x := fun i o => o.elim (D.τ i '' G.F) fun a => range (D.τ i ∘ G.t a))
      (fun i => G.isFree_t.image (D.fixes i)) ?_
    rintro i (_ | a)
    · exact image_mono G.F_subset
    · rw [Option.elim, range_comp]
      exact image_mono (G.t_subset a)
  have hsmall : ∀ p : Σ _ : Fin k ⊕ {s // s ≠ z₀}, Option (Fin k),
      SmallerThan κ ↥(p.2.elim (D.τ p.1 '' G.F) fun a => range (D.τ p.1 ∘ G.t a)) := by
    rintro ⟨i, _ | a⟩ <;> dsimp only [Option.elim] <;> infer_instance
  have h₆ := h₅.option (A := G.F ∪ ⋃ j, c.θ j '' argsOf z₀ D.x) (by
    refine ForkIndep.symm (h₁.mono_left (iUnion_subset ?_))
    rintro ⟨i, _ | a⟩
    · exact (image_mono G.F_subset).trans (subset_iUnion (fun i => D.τ i '' G.B) i)
    · rw [Option.elim, range_comp]
      exact (image_mono (G.t_subset a)).trans (subset_iUnion (fun i => D.τ i '' G.B) i))
  -- we put the fixed arguments together
  refine (h₆.group fun o => o.bind fun p => p.2.map fun a => (p.1, a)).mono ?_
  let w : Option (Σ _ : Fin k ⊕ {s // s ≠ z₀}, Option (Fin k)) → Set 𝕄 := fun o =>
    o.elim (G.F ∪ ⋃ j, c.θ j '' argsOf z₀ D.x) fun p =>
      p.2.elim (D.τ p.1 '' G.F) fun a => range (D.τ p.1 ∘ G.t a)
  rintro (_ | ⟨i, a⟩)
  · refine union_subset (union_subset ?_ (iUnion_subset fun i => ?_)) ?_
    · exact subset_union_left.trans (subset_biUnion_of_mem (u := w) (x := none) rfl)
    · exact subset_biUnion_of_mem (u := w) (x := some ⟨i, none⟩) rfl
    · exact subset_union_right.trans (subset_biUnion_of_mem (u := w) (x := none) rfl)
  · exact subset_biUnion_of_mem (u := w) (x := some ⟨i, some a⟩) rfl

/-- The points in `k` columns are free over the fixed arguments and the new arguments. -/
theorem isFree (h₀ : L.IsRegularSet κ C (range x₀)) [Finite ι] {K : Finset ι} (hK : K.card = k) :
    L.IsFree C c.base fun p : (Fin k ⊕ {s // s ≠ z₀}) × K => c.θ p.2 ∘ G.s p.1 := by
  have := c.smallerThan_base
  refine c.isFree_t.exchange h₀ (fun p => (G.conjOver_t p.2).trans ⟨D.τ p.1, D.fixes p.1, rfl⟩)
    (fun p => c.conjOver_s p.2 p.1) (fun p => ?_) ?_
  · refine ((subset_iUnion (fun a => range (D.τ p.1 ∘ G.t a)) p.2).trans (c.row_t hK p.1)).trans
      (span_mono (union_subset_union_right _ (iUnion₂_subset fun j hj => ?_)))
    exact subset_iUnion (fun p : (Fin k ⊕ {s // s ≠ z₀}) × K => range (c.θ p.2 ∘ G.s p.1))
      (p.1, ⟨j, hj⟩)
  · have : Nat.card K = k := by rw [Nat.card_eq_fintype_card, Fintype.card_coe, hK]
    rw [Nat.card_prod, Nat.card_prod, Nat.card_fin, this]

omit [BigMonster L κ 𝕄] [IsSimpleIn L 𝕄] [SmallerThan κ C] [RegularUncountable κ]
  [SmallerThan κ ρ] [Finite σ] in
theorem image_argsOf_q (j : ι) : c.θ j '' argsOf z₀ G.q =
    ⋃ s : {s // s ≠ z₀}, range (c.θ j ∘ G.s (.inr s)) := by
  rw [image_argsOf, argsOf_eq_iUnion]
  rfl

omit [Finite σ] in
/-- The parameters of the `j`-th copy of the given function lie in the span of the fixed arguments
and the values. -/
theorem image_B_subset_span (h₀ : L.IsRegularSet κ C (range x₀)) {U : Set 𝕄} [SmallerThan κ U]
    (hU : G.F ⊆ U) (j : ι) (h : ⋃ a, range (c.θ j ∘ G.t a) ⊆ L.span C x₀ U) :
    c.θ j '' G.B ⊆ L.span C x₀ U := by
  have := G.smallerThan_B
  have : SmallerThan κ G.F := .of_subset G.F_subset
  have h₁ := image_mono (f := c.θ j) G.B_subset
  rw [image_span (c.fixes_base j), image_union,
    ((c.fixes j).mono (G.F_subset_params _)).image_eq, image_iUnion] at h₁
  simp only [← range_comp] at h₁
  exact h₁.trans (h₀.span_subset_span (union_subset (hU.trans subset_span) h))

omit [Finite σ] in
/-- The value of the `j`-th copy lies in the span of the fixed arguments, the values `tᵢ` and the
argument `y` of this copy. -/
theorem value_subset_span (h₀ : L.IsRegularSet κ C (range x₀)) {U : Set 𝕄} [SmallerThan κ U]
    (hU : G.F ⊆ U) (j : ι) (h : ⋃ a, range (c.θ j ∘ G.t a) ⊆ L.span C x₀ U)
    (hy : c.θ j '' argsOf z₀ G.q ⊆ L.span C x₀ U) :
    range (c.θ j ∘ G.q z₀) ⊆ L.span C x₀ U := by
  have := G.smallerThan_B
  have h₁ := image_mono (f := c.θ j) G.value_subset
  rw [← range_comp, image_span (c.fixes_base j), image_union] at h₁
  exact h₁.trans (h₀.span_subset_span (union_subset (c.image_B_subset_span h₀ hU j h) hy))

/-- The points `tᵢ` in all columns lie in the span of those in `k` columns. -/
theorem t_subset_span (h₀ : L.IsRegularSet κ C (range x₀)) [Finite ι] {K : Finset ι}
    (hK : K.card = k) (j : ι) : ⋃ a, range (c.θ j ∘ G.t a) ⊆
      L.span C x₀ (c.base ∪ ⋃ j ∈ (K : Set ι), ⋃ a, range (c.θ j ∘ G.t a)) := by
  refine iUnion_subset fun a => (c.row h₀ hK (.inl a) j).trans
    (span_mono (union_subset_union_right _ (iUnion₂_mono fun j _ => ?_)))
  exact subset_iUnion (fun a => range (c.θ j ∘ G.t a)) a

/-- The arguments `y` in all columns lie in the span of those in `k` columns. -/
theorem args_subset_span (h₀ : L.IsRegularSet κ C (range x₀)) [Finite ι] {K : Finset ι}
    (hK : K.card = k) (j : ι) : c.θ j '' argsOf z₀ G.q ⊆
      L.span C x₀ (c.base ∪ ⋃ j ∈ (K : Set ι), c.θ j '' argsOf z₀ G.q) := by
  rw [image_argsOf_q]
  refine iUnion_subset fun s => (c.row h₀ hK (.inr s) j).trans
    (span_mono (union_subset_union_right _ (iUnion₂_mono fun j _ => ?_)))
  rw [image_argsOf_q]
  exact subset_iUnion (fun s => range (c.θ j ∘ G.s (.inr s))) s

/-- The graph point `(y, z)` of the `j₀`-th copy is independent over the parameters of the given
function from a set `V` if `y` is independent from `V` over `C`, and if `V` consists of parameters
and of elements that belong to the other copies. -/
theorem forkIndep_graphPoint [Finite ι] (j₀ : ι) {V : Set 𝕄} (hBV : c.θ j₀ '' G.B ⊆ V)
    (hV : V ⊆ c.θ j₀ '' G.B ∪ (G.params D.τ ∪ c.θ j₀ '' argsOf z₀ D.x ∪
      ⋃ j ∈ ({j₀}ᶜ : Set ι), c.θ j '' D.all))
    (hy : L.ForkIndep C (c.θ j₀ '' argsOf z₀ G.q) V) :
    L.ForkIndep (c.θ j₀ '' G.B) (c.θ j₀ '' ⋃ s, range (G.q s)) V := by
  have := G.smallerThan_B
  have := D.smallerThan_params
  have := D.smallerThan_all
  have : SmallerThan κ V := .of_subset hV
  have hCB : C ⊆ c.θ j₀ '' G.B :=
    (c.fixes_base j₀).image_eq.symm.subset.trans (image_mono G.base_subset)
  have h₁ := D.forkIndep_value.image forkSmall_isInvariant (c.θ j₀)
  rw [image_union, image_union, (c.fixes j₀).image_eq] at h₁
  have h₂ : L.ForkIndep (G.params D.τ) (c.θ j₀ '' G.B ∪ c.θ j₀ '' argsOf z₀ D.x ∪
      c.θ j₀ '' argsOf z₀ G.q ∪ c.θ j₀ '' range (G.q z₀))
        (⋃ j ∈ ({j₀}ᶜ : Set ι), c.θ j '' D.all) := by
    refine c.indepFam.forkIndep (s := {j₀}) (t := {j₀}ᶜ) disjoint_compl_right ?_
      subset_union_right
    rw [biUnion_singleton, all, image_union, image_union, image_union]
  have h₃ : L.ForkIndep (c.θ j₀ '' G.B ∪ c.θ j₀ '' argsOf z₀ G.q) (c.θ j₀ '' range (G.q z₀))
      (G.params D.τ ∪ c.θ j₀ '' argsOf z₀ D.x ∪ ⋃ j ∈ ({j₀}ᶜ : Set ι), c.θ j '' D.all) := by
    indep only [h₁, h₂]
  have h₄ : L.ForkIndep (c.θ j₀ '' G.B ∪ c.θ j₀ '' argsOf z₀ G.q) (c.θ j₀ '' range (G.q z₀)) V :=
    h₃.mono Subset.rfl (hV.trans (union_subset_union_left _ subset_union_left))
  rw [iUnion_range_eq (z₀ := z₀), image_union]
  indep only [hy, h₄, hCB, hBV]

/-- **The main count.** The values of the composed function at `2k - 1` independent arguments are
free over the fixed arguments and the new arguments. -/
theorem isFree_value (h₀ : L.IsRegularSet κ C (range x₀)) [Fintype ι]
    (hι : Fintype.card ι = 2 * k - 1) : L.IsFree C c.base fun j => c.θ j ∘ G.q z₀ := by
  classical
  have := G.smallerThan_B
  have := c.smallerThan_base
  have hθC (j : ι) (x : ρ → 𝕄) (hx : L.ConjOver C x₀ x) : L.ConjOver C x₀ (c.θ j ∘ x) :=
    hx.trans ⟨c.θ j, c.fixes_base j, rfl⟩
  have hF : G.F ⊆ c.base := subset_union_left.trans subset_union_left
  by_contra hnot
  -- one of the values depends on the other ones
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, ¬ L.ForkIndep C (range (c.θ j₀ ∘ G.q z₀))
      (c.base ∪ ⋃ j ∈ ({j₀}ᶜ : Set ι), range (c.θ j ∘ G.q z₀)) := by
    by_contra! h
    exact hnot (isFree_of_forall h)
  -- the other indices are divided into two sets with `k - 1` elements
  have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨j₀⟩
  have hcard : (Finset.univ.erase j₀).card = 2 * k - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hι]
    omega
  obtain ⟨S, hS, hScard⟩ := Finset.exists_subset_card_eq (s := Finset.univ.erase j₀)
    (n := k - 1) (by omega)
  let R : Finset ι := Finset.univ.erase j₀ \ S
  have hRcard : R.card = k - 1 := by
    rw [Finset.card_sdiff_of_subset hS, hcard, hScard]
    omega
  have hjS : j₀ ∉ S := fun h => Finset.notMem_erase _ _ (hS h)
  have hjR : j₀ ∉ R := fun h => Finset.notMem_erase _ _ (Finset.mem_sdiff.1 h).1
  have hSR (j : ι) (hj : j ≠ j₀) : j ∈ S ∨ j ∈ R := by
    by_cases h : j ∈ S
    · exact .inl h
    · exact .inr (Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩, h⟩)
  have hKS : (insert j₀ S).card = k := by
    rw [Finset.card_insert_of_notMem hjS, hScard]
    omega
  have hKR : (insert j₀ R).card = k := by
    rw [Finset.card_insert_of_notMem hjR, hRcard]
    omega
  -- the values `tᵢ`, the arguments `y` and the values `z` in some columns
  let T (J : Finset ι) : Set 𝕄 := ⋃ j ∈ (J : Set ι), ⋃ a, range (c.θ j ∘ G.t a)
  let Y (J : Finset ι) : Set 𝕄 := ⋃ j ∈ (J : Set ι), c.θ j '' argsOf z₀ G.q
  let Z (J : Finset ι) : Set 𝕄 := ⋃ j ∈ (J : Set ι), range (c.θ j ∘ G.q z₀)
  let U : Set 𝕄 := c.base ∪ T R ∪ Y S ∪ Z S
  let V : Set 𝕄 := U ∪ ⋃ j, c.θ j '' G.B
  have hUV : U ⊆ V := subset_union_left
  have hFU : G.F ⊆ U :=
    hF.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))
  -- **Step 1.** The argument `y` in the column `j₀` is free over `V`.
  have hy : L.ForkIndep C (c.θ j₀ '' argsOf z₀ G.q) V := by
    let W : Set 𝕄 := c.base ∪ T (insert j₀ S) ∪ Y S
    have hFW : G.F ⊆ W := hF.trans (subset_union_left.trans subset_union_left)
    have h₁ : L.IsFree C W fun s : {s // s ≠ z₀} => c.θ j₀ ∘ G.q s := by
      refine (c.isFree h₀ hKS).regroup (f := fun s : {s // s ≠ z₀} =>
        ((.inr s : Fin k ⊕ {s // s ≠ z₀}), (⟨j₀, Finset.mem_insert_self j₀ S⟩ : ↥(insert j₀ S))))
        (fun s s' h => Sum.inr_injective (congrArg Prod.fst h))
        (union_subset (union_subset subset_union_left ?_) ?_)
      · refine iUnion₂_subset fun j hj => iUnion_subset fun a => Subset.trans ?_ subset_union_right
        exact subset_biUnion_of_mem (u := fun p : (Fin k ⊕ {s // s ≠ z₀}) × ↥(insert j₀ S) =>
          range (c.θ p.2 ∘ G.s p.1)) (x := (.inl a, ⟨j, hj⟩))
            (by rintro ⟨s, hs⟩; exact Sum.inr_ne_inl (congrArg Prod.fst hs))
      · refine iUnion₂_subset fun j hj => ?_
        rw [image_argsOf_q]
        refine iUnion_subset fun s => Subset.trans ?_ subset_union_right
        exact subset_biUnion_of_mem (u := fun p : (Fin k ⊕ {s // s ≠ z₀}) × ↥(insert j₀ S) =>
          range (c.θ p.2 ∘ G.s p.1)) (x := (.inr s, ⟨j, Finset.mem_insert_of_mem hj⟩))
            (by
              rintro ⟨s', hs'⟩
              have hjj : j₀ = j := congrArg (fun p => (p.2 : ι)) hs'
              exact hjS (hjj ▸ hj))
    -- the columns with indices in `S` and `j₀` determine all `tᵢ`
    have h₂ (j : ι) : ⋃ a, range (c.θ j ∘ G.t a) ⊆ L.span C x₀ W :=
      (c.t_subset_span h₀ hKS j).trans (span_mono subset_union_left)
    have h₃ : V ⊆ L.span C x₀ W := by
      refine union_subset (union_subset (union_subset (union_subset ?_ ?_) ?_) ?_) ?_
      · exact (subset_union_left.trans subset_union_left).trans subset_span
      · exact iUnion₂_subset fun j _ => h₂ j
      · exact subset_union_right.trans subset_span
      · refine iUnion₂_subset fun j hj => c.value_subset_span h₀ hFW j (h₂ j) ?_
        exact ((subset_biUnion_of_mem (u := fun j => c.θ j '' argsOf z₀ G.q) hj).trans
          subset_union_right).trans subset_span
      · exact iUnion_subset fun j => c.image_B_subset_span h₀ hFW j (h₂ j)
    have h₄ := (h₁.of_subset_span h₀ (fun s => hθC j₀ _ (G.conjOver_q s)) h₃).forkIndep_iUnion
    rwa [image_argsOf_q]
  -- **Step 2.** The value `z` in this column lies in the span of `U` and `y`.
  have hz : range (c.θ j₀ ∘ G.q z₀) ⊆ L.span C x₀ (U ∪ c.θ j₀ '' argsOf z₀ G.q) := by
    refine (range_subset_span_of_not_forkIndep (hθC j₀ _ (G.conjOver_q z₀)) hj₀).trans
      (h₀.span_subset_span (union_subset ?_ (iUnion₂_subset fun j hj => ?_)))
    · exact ((subset_union_left.trans (subset_union_left.trans subset_union_left)).trans
        subset_union_left).trans subset_span
    · rcases hSR j hj with hj | hj
      · exact ((subset_biUnion_of_mem (u := fun j => range (c.θ j ∘ G.q z₀)) hj).trans
          (subset_union_right.trans subset_union_left)).trans subset_span
      · refine c.value_subset_span h₀ (hFU.trans subset_union_left) j ?_ ?_
        · refine Subset.trans ?_ subset_span
          refine Subset.trans ?_ subset_union_left
          exact (subset_biUnion_of_mem (u := fun j => ⋃ a, range (c.θ j ∘ G.t a)) hj).trans
            (subset_union_right.trans (subset_union_left.trans subset_union_left))
        · refine (c.args_subset_span h₀ hKS j).trans (span_mono (union_subset ?_ ?_))
          · exact (subset_union_left.trans (subset_union_left.trans subset_union_left)).trans
              subset_union_left
          · rw [Finset.coe_insert, biUnion_insert]
            exact union_subset subset_union_right
              ((subset_union_right.trans subset_union_left).trans subset_union_left)
  -- **Step 3.** So the points `tᵢ` in this column lie in the span of `U`.
  have ht (a : Fin k) : range (c.θ j₀ ∘ G.t a) ⊆ L.span C x₀ U := by
    have hBV : c.θ j₀ '' G.B ⊆ V :=
      (subset_iUnion (fun j => c.θ j '' G.B) j₀).trans subset_union_right
    -- the set `V` consists of parameters and elements that belong to the other columns
    have hO (j : ι) (hj : j ≠ j₀) {A : Set 𝕄} (hA : A ⊆ D.all) : c.θ j '' A ⊆
        ⋃ j ∈ ({j₀}ᶜ : Set ι), c.θ j '' D.all :=
      (image_mono hA).trans (subset_biUnion_of_mem (u := fun j => c.θ j '' D.all) hj)
    have hY : argsOf z₀ G.q ⊆ D.all := iUnion₂_subset fun s _ => D.q_subset_all s
    have hV : V ⊆ c.θ j₀ '' G.B ∪ (G.params D.τ ∪ c.θ j₀ '' argsOf z₀ D.x ∪
        ⋃ j ∈ ({j₀}ᶜ : Set ι), c.θ j '' D.all) := by
      refine union_subset (union_subset (union_subset (union_subset ?_ ?_) ?_) ?_) ?_
      · refine union_subset (union_subset ?_ ?_) (iUnion_subset fun j => ?_)
        · exact (G.F_subset_params _).trans
            ((subset_union_left.trans subset_union_left).trans subset_union_right)
        · refine (iUnion_subset fun i => (image_mono G.F_subset).trans
            (G.image_subset_params _ i)).trans ?_
          exact (subset_union_left.trans subset_union_left).trans subset_union_right
        · by_cases hj : j = j₀
          · subst hj
            exact (subset_union_right.trans subset_union_left).trans subset_union_right
          · exact ((hO j hj D.args_subset_all).trans subset_union_right).trans subset_union_right
      · refine iUnion₂_subset fun j hj => iUnion_subset fun a => ?_
        rw [range_comp]
        exact ((hO j (ne_of_mem_of_not_mem hj hjR) ((G.t_subset a).trans D.B_subset_all)).trans
          subset_union_right).trans subset_union_right
      · exact iUnion₂_subset fun j hj => ((hO j (ne_of_mem_of_not_mem hj hjS) hY).trans
          subset_union_right).trans subset_union_right
      · refine iUnion₂_subset fun j hj => ?_
        rw [range_comp]
        exact ((hO j (ne_of_mem_of_not_mem hj hjS) (D.q_subset_all z₀)).trans
          subset_union_right).trans subset_union_right
      · refine iUnion_subset fun j => ?_
        by_cases hj : j = j₀
        · subst hj
          exact subset_union_left
        · exact ((hO j hj D.B_subset_all).trans subset_union_right).trans subset_union_right
    have hyz := c.forkIndep_graphPoint j₀ hBV hV hy
    -- we go back to the given function
    have hfix : (c.θ j₀).symm.Fixes C := (c.fixes_base j₀).symm
    have hV' : SmallerThan κ V := inferInstance
    have h₁ := G.subset_span_of_value h₀ (D := (c.θ j₀).symm '' U) (E := (c.θ j₀).symm '' V)
      (by simpa using image_mono (f := (c.θ j₀).symm) hBV) (image_mono hUV)
      (((c.fixes j₀).symm.mono (G.F_subset_params _)).image_eq.symm.subset.trans (image_mono hFU))
      (by simpa using hy.image_of_fixes forkSmall_isInvariant hfix)
      (by simpa only [Equiv.symm_image_image] using
        hyz.image forkSmall_isInvariant (c.θ j₀).symm)
      (by
        have := image_mono (f := (c.θ j₀).symm) hz
        rwa [← range_comp, Equiv.symm_comp_comp, image_span hfix, image_union,
          Equiv.symm_image_image] at this) a
    have h₂ := image_mono (f := c.θ j₀) h₁
    rwa [← range_comp, image_span (c.fixes_base j₀), Equiv.image_symm_image] at h₂
  -- **Step 4.** But they are free over a set such that `U` lies in the span of this set and `k - 1`
  -- further points.
  let W : Set 𝕄 := c.base ∪ T R ∪ Y (insert j₀ R)
  have h₁ : L.IsFree C W fun a => c.θ j₀ ∘ G.t a := by
    refine (c.isFree h₀ hKR).regroup (f := fun a : Fin k =>
      ((.inl a : Fin k ⊕ {s // s ≠ z₀}), (⟨j₀, Finset.mem_insert_self j₀ R⟩ : ↥(insert j₀ R))))
      (fun s s' h => Sum.inl_injective (congrArg Prod.fst h))
      (union_subset (union_subset subset_union_left ?_) ?_)
    · refine iUnion₂_subset fun j hj => iUnion_subset fun a => Subset.trans ?_ subset_union_right
      exact subset_biUnion_of_mem (u := fun p : (Fin k ⊕ {s // s ≠ z₀}) × ↥(insert j₀ R) =>
        range (c.θ p.2 ∘ G.s p.1)) (x := (.inl a, ⟨j, Finset.mem_insert_of_mem hj⟩))
          (by
            rintro ⟨s', hs'⟩
            have hjj : j₀ = j := congrArg (fun p => (p.2 : ι)) hs'
            exact hjR (hjj ▸ hj))
    · refine iUnion₂_subset fun j hj => ?_
      rw [image_argsOf_q]
      refine iUnion_subset fun s => Subset.trans ?_ subset_union_right
      exact subset_biUnion_of_mem (u := fun p : (Fin k ⊕ {s // s ≠ z₀}) × ↥(insert j₀ R) =>
        range (c.θ p.2 ∘ G.s p.1)) (x := (.inr s, ⟨j, hj⟩))
          (by rintro ⟨s, hs⟩; exact Sum.inl_ne_inr (congrArg Prod.fst hs))
  have h₂ : U ⊆ L.span C x₀ (W ∪ ⋃ j : S, range (c.θ j ∘ G.q z₀)) := by
    refine union_subset (union_subset (Subset.trans ?_ subset_span) ?_)
      (Subset.trans ?_ subset_span)
    · exact subset_union_left.trans subset_union_left
    · refine iUnion₂_subset fun j _ => (c.args_subset_span h₀ hKR j).trans (span_mono ?_)
      exact (union_subset_union_left _ subset_union_left).trans subset_union_left
    · exact iUnion₂_subset fun j hj => (subset_iUnion (fun j : S => range (c.θ j ∘ G.q z₀))
        ⟨j, hj⟩).trans subset_union_right
  have h₃ := h₁.card_le h₀ (fun a => hθC j₀ _ (G.conjOver_t a))
    (e' := fun j : S => c.θ j ∘ G.q z₀) (fun j => hθC j _ (G.conjOver_q z₀))
      fun a => (ht a).trans (h₀.span_subset_span h₂)
  rw [Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_coe, hScard] at h₃
  omega

end Copies

include D in
/-- The points of the graph of the composed function give a `(2k - 1)`-witness. -/
theorem hasWitness (h₀ : L.IsRegularSet κ C (range x₀)) :
    L.HasWitness (2 * k - 1) C fun p : σ × ρ => G.q p.1 p.2 := by
  have := D.smallerThan_all
  have := D.smallerThan_params
  have hCH := G.params_subset_left D.τ
  -- a Morley sequence of copies of all data over the parameters of the composed function
  obtain ⟨c, hc, hc₀⟩ := exists_isMorleySequenceOver L (G.params D.τ) ((↑) : D.all → 𝕄)
  choose θ hθ hθc using fun j => (isMorleySequenceOver_iff.1 hc).1.conjOver 0 j
  have hrange (j : ℕ) : θ j '' D.all = range (c j) := by
    rw [← hθc j, hc₀, range_comp, Subtype.range_coe]
  -- the copies of the new graph point
  have hx (p : σ × ρ) : D.x p.1 p.2 ∈ D.all := by
    by_cases hp : p.1 = z₀
    · rw [hp, D.x_value]
      exact D.q_subset_all z₀ ⟨p.2, rfl⟩
    · exact D.args_subset_all (mem_iUnion₂.2 ⟨p.1, hp, p.2, rfl⟩)
  let d (j : ℕ) (p : σ × ρ) : 𝕄 := θ j (D.x p.1 p.2)
  have hd (j : ℕ) : range (d j) = θ j '' argsOf z₀ D.x ∪ range (θ j ∘ G.q z₀) := by
    have : range (d j) = θ j '' ⋃ s, range (D.x s) := by
      ext y
      simp [d]
    rw [this, iUnion_range_eq (z₀ := z₀), D.x_value, image_union, ← range_comp, union_comm]
  have hind : L.IsIndiscernibleSeq (G.params D.τ) d := by
    convert (isMorleySequenceOver_iff.1 hc).1.comp_right
      (fun p : σ × ρ => (⟨D.x p.1 p.2, hx p⟩ : D.all)) with j
    rw [← hθc j, hc₀]
    rfl
  refine ⟨d, hind.mono hCH, fun j => D.conjOver.trans ⟨θ j, (hθ j).mono hCH, rfl⟩,
    fun i hi => ?_, fun hall => ?_⟩
  · -- the first terms are independent
    let c' : D.Copies (Fin (2 * k - 1)) :=
      ⟨fun j => θ j, fun j => hθ j, by
        simp only [hrange]
        exact hc.indepFam.comp_injective Fin.val_injective⟩
    have := c'.smallerThan_base
    have h₁ := c'.isFree_value h₀ (by simp)
    have h₂ : L.IndepFam C fun j : Fin (2 * k - 1) =>
        θ j '' argsOf z₀ D.x ∪ range (θ j ∘ G.q z₀) := by
      refine c'.indepFam_args.1.attach fun j => ?_
      have h₃ := h₁.forkIndep (s := {j}) (t := {j}ᶜ) disjoint_compl_right
      rw [biUnion_singleton] at h₃
      refine (h₃.mono_base (C' := C ∪ θ j '' argsOf z₀ D.x) subset_union_left
        (union_subset_union_right C ?_)).mono_right (iUnion₂_subset fun j' hj' =>
          union_subset ?_ ?_)
      · exact ((subset_iUnion (fun j : Fin (2 * k - 1) => θ j '' argsOf z₀ D.x) j).trans
          subset_union_right).trans subset_union_left
      · exact ((subset_iUnion (fun j : Fin (2 * k - 1) => θ j '' argsOf z₀ D.x) j').trans
          subset_union_right).trans subset_union_left
      · exact (subset_biUnion_of_mem (u := fun j : Fin (2 * k - 1) => range (θ j ∘ G.q z₀))
          hj').trans subset_union_right
    simp only [← hd] at h₂
    refine h₂.forkIndep (s := {⟨i, hi⟩}) (t := {j | j.1 < i}) (by simp) (by simp) ?_
    rintro _ ⟨j, hj, p, rfl⟩
    exact .inr (mem_iUnion₂.2 ⟨⟨j, (show j < i from hj).trans hi⟩, hj, p, rfl⟩)
  · -- the whole sequence is not a Morley sequence
    have h₁ : L.IsMorleySequenceOver C d := isMorleySequenceOver_iff.2 ⟨hind.mono hCH, hall⟩
    have h₂ := h₁.forkIndep_of_isIndiscernibleSeq (D := G.params D.τ)
      (by rwa [union_eq_right.2 hCH])
    have h₃ := (h₂.mono_right (range_subset_entries (mem_univ 0))).image_of_fixes
      forkSmall_isInvariant ((hθ 0).mono hCH).symm
    rw [(hθ 0).symm.image_eq, hd, image_union, Equiv.symm_image_image, ← range_comp,
      Equiv.symm_comp_comp, union_comm] at h₃
    exact D.not_forkIndep h₀ (ForkIndep.symm h₃)

end Columns

end FirstOrder.Language
