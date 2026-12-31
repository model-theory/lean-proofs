module

public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Topology.UnitInterval
public import PaperLib.Order.BooleanAlgebra.Probability
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Finitely additive probabilities on all subsets

A finitely additive probability on `Ω` that is defined on all subsets of `Ω` is a finitely additive
probability measure on the Boolean algebra `Set Ω` in the sense of PaperLib. The advantage over
measures is that there are no questions of measurability, and that limits along ultrafilters exist
without any effort.

* `P0091.FinProb.map`, `P0091.FinProb.dirac`, `P0091.FinProb.mix`: the image under a map, the
  probability that is concentrated in one point, and convex combinations.
* `P0091.FinProb.exists_tendsto`: every family of probabilities converges along every ultrafilter.
* `P0091.FinProb.exists_marginal`: let `f : Ω → C` be a map to a finite set. If the images of two
  probabilities `ν` and `ρ` under `f` are close to each other, then `ν` can be changed a little such
  that its image is the image of `ρ`.
* `P0091.FinProb.exists_fiberProduct`: two probabilities with the same image in a finite set are the
  marginals of a probability that is concentrated on the fibre product. The second one lives on a
  finite set.
-/

@[expose] public noncomputable section

namespace P0091

open BooleanAlgebra Filter Set Topology

/-- A finitely additive probability that is defined on all subsets of `Ω`. -/
abbrev FinProb (Ω : Type*) := ProbMeasure (Set Ω)

namespace FinProb

variable {Ω Ω' ι : Type*}

theorem union (μ : FinProb Ω) {A B : Set Ω} (h : Disjoint A B) : μ (A ∪ B) = μ A + μ B :=
  μ.map_sup_disjoint h

theorem empty (μ : FinProb Ω) : μ ∅ = 0 := μ.map_bot

theorem univ (μ : FinProb Ω) : μ Set.univ = 1 := μ.map_top

/-- Sets that differ only by a set of probability `0` have the same probability. -/
theorem congr_of_null (μ : FinProb Ω) {E A B : Set Ω} (hE : μ E = 0)
    (h : ∀ x ∉ E, (x ∈ A ↔ x ∈ B)) : μ A = μ B := by
  have key (A : Set Ω) : μ A = μ (A ∩ Eᶜ) := by
    have h₁ : μ (A ∩ E) = 0 := le_antisymm (hE ▸ μ.mono inter_subset_right) (μ.nonneg _)
    have h₂ : μ (A ∩ E) + μ (A ∩ Eᶜ) = μ A := μ.map_inf_add_map_inf_compl A E
    linarith
  rw [key A, key B]
  exact congrArg μ (Set.ext fun x => and_congr_left fun hx => h x hx)

/-! ### Constructions -/

/-- The image of a probability under a map. -/
def map (μ : FinProb Ω) (f : Ω → Ω') : FinProb Ω' :=
  ProbMeasure.ofDisjoint (fun A => μ (f ⁻¹' A)) μ.map_top (fun _ => μ.nonneg _)
    fun _ _ h => μ.union (h.preimage f)

@[simp] theorem map_apply (μ : FinProb Ω) (f : Ω → Ω') (A : Set Ω') : μ.map f A = μ (f ⁻¹' A) := rfl

open Classical in
/-- The probability that is concentrated in the point `x`. -/
def dirac (x : Ω) : FinProb Ω :=
  ProbMeasure.ofDisjoint (fun A => if x ∈ A then 1 else 0) (ite_eq_left (mem_univ x))
    (fun A => by positivity) fun A B h => by
      by_cases hA : x ∈ A
      · have hB : x ∉ B := Set.disjoint_left.1 h hA
        simp [hA, hB]
      · simp [hA]

open Classical in
theorem dirac_apply (x : Ω) (A : Set Ω) : dirac x A = if x ∈ A then 1 else 0 := rfl

/-- The convex combination `(1 - s) μ + s ν`. -/
def mix (s : unitInterval) (μ ν : FinProb Ω) : FinProb Ω :=
  ProbMeasure.ofDisjoint (fun A => (1 - s) * μ A + s * ν A)
    (by rw [μ.map_top, ν.map_top]; ring)
    (fun A => add_nonneg (mul_nonneg (unitInterval.one_sub_nonneg s) (μ.nonneg A))
      (mul_nonneg (unitInterval.nonneg s) (ν.nonneg A)))
    fun A B h => by
      rw [μ.map_sup_disjoint h, ν.map_sup_disjoint h]
      ring

@[simp] theorem mix_apply (s : unitInterval) (μ ν : FinProb Ω) (A : Set Ω) :
    mix s μ ν A = (1 - s) * μ A + s * ν A := rfl

/-- A convex combination of finitely many probabilities with the weights `w c`. -/
def mixture {C : Type*} [Fintype C] (w : C → ℝ) (hw : ∀ c, 0 ≤ w c) (hw' : ∑ c, w c = 1)
    (μ : C → FinProb Ω) : FinProb Ω :=
  ProbMeasure.ofDisjoint (fun A => ∑ c, w c * μ c A)
    (by simpa only [ProbMeasure.map_top, mul_one] using hw')
    (fun A => Finset.sum_nonneg fun c _ => mul_nonneg (hw c) ((μ c).nonneg A))
    fun A B h => by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ => by rw [(μ c).map_sup_disjoint h, mul_add]

@[simp] theorem mixture_apply {C : Type*} [Fintype C] (w : C → ℝ) (hw : ∀ c, 0 ≤ w c)
    (hw' : ∑ c, w c = 1) (μ : C → FinProb Ω) (A : Set Ω) :
    mixture w hw hw' μ A = ∑ c, w c * μ c A := rfl

/-- The conditional probability under the condition `B`. -/
def cond (μ : FinProb Ω) (B : Set Ω) (hB : μ B ≠ 0) : FinProb Ω :=
  ProbMeasure.ofDisjoint (fun A => μ (A ∩ B) / μ B)
    (by rw [Set.top_eq_univ, univ_inter, div_self hB])
    (fun A => div_nonneg (μ.nonneg _) (μ.nonneg _))
    fun A B' h => by
      rw [← add_div, union_inter_distrib_right,
        μ.union (h.mono inter_subset_left inter_subset_left)]

@[simp] theorem cond_apply (μ : FinProb Ω) (B : Set Ω) (hB : μ B ≠ 0) (A : Set Ω) :
    μ.cond B hB A = μ (A ∩ B) / μ B := rfl

/-! ### Limits -/

/-- Every family of probabilities converges along every ultrafilter. -/
theorem exists_tendsto (U : Ultrafilter ι) (μ : ι → FinProb Ω) :
    ∃ ν : FinProb Ω, ∀ A, Tendsto (fun i => μ i A) U (𝓝 (ν A)) := by
  have h (A : Set Ω) : ∃ x : ℝ, Tendsto (fun i => μ i A) U (𝓝 x) := by
    obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).ultrafilter_le_nhds'
      (U.map fun i => μ i A) (mem_map.2 (univ_mem' fun i => (μ i).mem_Icc A))
    exact ⟨x, hx⟩
  choose x hx using h
  refine ⟨ProbMeasure.ofDisjoint x ?_ (fun A => ?_) fun A B h => ?_, hx⟩
  · exact tendsto_nhds_unique (hx _) (tendsto_const_nhds.congr fun i => (μ i).map_top.symm)
  · exact ge_of_tendsto' (hx A) fun i => (μ i).nonneg A
  · exact tendsto_nhds_unique (hx _)
      (((hx A).add (hx B)).congr fun i => ((μ i).map_sup_disjoint h).symm)

/-! ### Maps to finite sets -/

section Fintype

variable {C D : Type*} [Fintype C] [Fintype D]

/-- The probability of a set is the sum of the probabilities of its parts. -/
theorem sum_inter_fiber (μ : FinProb Ω) (f : Ω → C) (A : Set Ω) :
    ∑ c, μ (A ∩ f ⁻¹' {c}) = μ A := by
  rw [← ProbMeasure.map_finset_sup_disjoint μ Finset.univ fun c => A ∩ f ⁻¹' {c}]
  · congr 1
    ext x
    simp
  · intro c _ c' _ h
    exact Set.disjoint_left.2 fun x hx hx' => h (hx.2.symm.trans hx'.2)

/-- The probabilities of the fibres of a map to a finite set have the sum `1`. -/
theorem sum_fiber (μ : FinProb Ω) (f : Ω → C) : ∑ c, μ (f ⁻¹' {c}) = 1 := by
  simpa only [univ_inter, μ.univ] using μ.sum_inter_fiber f Set.univ

omit [Fintype C] in
/-- If two probabilities have the same image in a finite set, then the preimages of the subsets of
this finite set have the same probabilities. -/
theorem preimage_congr [Finite C] {f : Ω → C} {g : Ω' → C} {μ : FinProb Ω} {ν : FinProb Ω'}
    (h : ∀ c, μ (f ⁻¹' {c}) = ν (g ⁻¹' {c})) (S : Set C) : μ (f ⁻¹' S) = ν (g ⁻¹' S) := by
  classical
  cases nonempty_fintype C
  have hf (c : C) : μ (f ⁻¹' S ∩ f ⁻¹' {c}) = if c ∈ S then μ (f ⁻¹' {c}) else 0 := by
    rw [← preimage_inter]
    split_ifs with hc
    · rw [inter_eq_right.2 (singleton_subset_iff.2 hc)]
    · rw [inter_singleton_eq_empty.2 hc, preimage_empty, μ.empty]
  have hg (c : C) : ν (g ⁻¹' S ∩ g ⁻¹' {c}) = if c ∈ S then ν (g ⁻¹' {c}) else 0 := by
    rw [← preimage_inter]
    split_ifs with hc
    · rw [inter_eq_right.2 (singleton_subset_iff.2 hc)]
    · rw [inter_singleton_eq_empty.2 hc, preimage_empty, ν.empty]
  rw [← μ.sum_inter_fiber f, ← ν.sum_inter_fiber g]
  exact Finset.sum_congr rfl fun c _ => by rw [hf, hg, h]

/-- **Prescribing the image in a finite set.** Let `f : Ω → C` be a map to a finite set, and let `ν`
and `ρ` be probabilities on `Ω`. Then there is a probability `ν'` with the same image under `f` as
`ρ` that differs from `ν` by at most the sum of the differences of the images. -/
theorem exists_marginal (f : Ω → C) (ν ρ : FinProb Ω) :
    ∃ ν' : FinProb Ω, (∀ c, ν' (f ⁻¹' {c}) = ρ (f ⁻¹' {c})) ∧
      ∀ A, |ν' A - ν A| ≤ ∑ c, |ρ (f ⁻¹' {c}) - ν (f ⁻¹' {c})| := by
  classical
  -- the conditional probabilities on the fibres, taken from `ρ` where `ν` gives no information
  let κ (c : C) : FinProb Ω :=
    if h : ν (f ⁻¹' {c}) ≠ 0 then ν.cond _ h else if h : ρ (f ⁻¹' {c}) ≠ 0 then ρ.cond _ h else ν
  have hκ (c : C) (h : ρ (f ⁻¹' {c}) ≠ 0) (c' : C) :
      κ c (f ⁻¹' {c'}) = if c = c' then 1 else 0 := by
    have key (μ : FinProb Ω) (hμ : μ (f ⁻¹' {c}) ≠ 0) :
        μ.cond _ hμ (f ⁻¹' {c'}) = if c = c' then 1 else 0 := by
      rw [cond_apply]
      split_ifs with hc
      · rw [hc, inter_self, div_self (hc ▸ hμ)]
      · rw [show f ⁻¹' {c'} ∩ f ⁻¹' {c} = ∅ from
          Set.eq_empty_of_forall_notMem fun x hx => hc (hx.2.symm.trans hx.1), μ.empty, zero_div]
    by_cases h' : ν (f ⁻¹' {c}) ≠ 0
    · simpa only [κ, dite_eq_left h'] using key ν h'
    · simpa only [κ, dite_eq_right h', dite_eq_left h] using key ρ h
  refine ⟨mixture (fun c => ρ (f ⁻¹' {c})) (fun c => ρ.nonneg _) (ρ.sum_fiber f) κ,
    fun c' => ?_, fun A => ?_⟩
  · rw [mixture_apply, Finset.sum_eq_single c']
    · by_cases h : ρ (f ⁻¹' {c'}) = 0
      · rw [h, zero_mul]
      · rw [hκ c' h, ite_eq_left rfl, mul_one]
    · intro c _ hc
      by_cases h : ρ (f ⁻¹' {c}) = 0
      · rw [h, zero_mul]
      · rw [hκ c h, ite_eq_right hc, mul_zero]
    · simp
  · rw [mixture_apply, ← ν.sum_inter_fiber f A, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    have h₀ := (κ c).nonneg A
    have h₁ := (κ c).le_one A
    by_cases h : ν (f ⁻¹' {c}) = 0
    · have h' : ν (A ∩ f ⁻¹' {c}) = 0 :=
        le_antisymm (h ▸ ν.mono inter_subset_right) (ν.nonneg _)
      rw [h, h', sub_zero, sub_zero, abs_mul, abs_of_nonneg h₀]
      exact mul_le_of_le_one_right (abs_nonneg _) h₁
    · have h' : ν (A ∩ f ⁻¹' {c}) = ν (f ⁻¹' {c}) * κ c A := by
        simp only [κ, dite_eq_left (show ν (f ⁻¹' {c}) ≠ 0 from h), cond_apply]
        field_simp
      rw [h', ← sub_mul, abs_mul, abs_of_nonneg h₀]
      exact mul_le_of_le_one_right (abs_nonneg _) h₁

/-- **The fibre product.** Let `f : Ω → C` and `g : D → C` be maps to a finite set, where `D` is
finite, too. If the probabilities `μ` on `Ω` and `w` on `D` have the same image in `C`, then they
are the marginals of a probability on `Ω × D` that is concentrated on the pairs `(x, d)` with
`f x = g d`. -/
theorem exists_fiberProduct (f : Ω → C) (g : D → C) (μ : FinProb Ω) (w : FinProb D)
    (h : ∀ c, μ (f ⁻¹' {c}) = w (g ⁻¹' {c})) :
    ∃ κ : FinProb (Ω × D), (∀ A, κ (Prod.fst ⁻¹' A) = μ A) ∧ (∀ B, κ (Prod.snd ⁻¹' B) = w B) ∧
      κ {x | f x.1 ≠ g x.2} = 0 := by
  classical
  have hw (d : D) (hd : w {d} ≠ 0) : μ (f ⁻¹' {g d}) ≠ 0 := by
    rw [h]
    exact ((lt_of_le_of_ne (w.nonneg _) hd.symm).trans_le
      (w.mono (singleton_subset_iff.2 rfl))).ne'
  let κ (d : D) : FinProb (Ω × D) :=
    if h : μ (f ⁻¹' {g d}) ≠ 0 then (μ.cond _ h).map fun x => (x, d) else μ.map fun x => (x, d)
  have hκ (d : D) (hd : w {d} ≠ 0) (S : Set (Ω × D)) :
      κ d S = μ ({x | (x, d) ∈ S} ∩ f ⁻¹' {g d}) / μ (f ⁻¹' {g d}) := by
    simp only [κ, dite_eq_left (hw d hd)]
    rfl
  have hsum : ∑ d, w {d} = 1 := by simpa using w.sum_fiber id
  refine ⟨mixture (fun d => w {d}) (fun d => w.nonneg _) hsum κ, fun A => ?_, fun B => ?_, ?_⟩
  · rw [mixture_apply, ← μ.sum_inter_fiber f A, ← Finset.sum_fiberwise Finset.univ g]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : μ (f ⁻¹' {c}) = 0
    · rw [le_antisymm (hc ▸ μ.mono inter_subset_right) (μ.nonneg (A ∩ f ⁻¹' {c}))]
      refine Finset.sum_eq_zero fun d hd => ?_
      obtain rfl := (Finset.mem_filter.1 hd).2
      rw [show w {d} = 0 from by_contra fun h' => hw d h' hc, zero_mul]
    · have h' : ∑ d with g d = c, w {d} = μ (f ⁻¹' {c}) := by
        rw [h, ← w.sum_inter_fiber id, Finset.sum_filter]
        refine Finset.sum_congr rfl fun d _ => ?_
        split_ifs with hd
        · exact congrArg w (inter_eq_right.2 (singleton_subset_iff.2 hd)).symm
        · rw [show g ⁻¹' {c} ∩ id ⁻¹' {d} = ∅ from Set.eq_empty_of_forall_notMem
            fun x hx => hd ((congrArg g hx.2).symm.trans hx.1), w.empty]
      have key : ∀ d ∈ Finset.univ.filter (g · = c), w {d} * κ d (Prod.fst ⁻¹' A) =
          w {d} * (μ (A ∩ f ⁻¹' {c}) / μ (f ⁻¹' {c})) := fun d hd => by
        obtain rfl := (Finset.mem_filter.1 hd).2
        by_cases hd' : w {d} = 0
        · rw [hd', zero_mul, zero_mul]
        · rw [hκ d hd']
          rfl
      rw [Finset.sum_congr rfl key, ← Finset.sum_mul, h', mul_div_cancel₀ _ hc]
  · rw [mixture_apply, ← w.sum_inter_fiber id B]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hd : w {d} = 0
    · rw [hd, zero_mul]
      exact (le_antisymm (hd ▸ w.mono inter_subset_right) (w.nonneg _)).symm
    · rw [hκ d hd]
      by_cases hdB : d ∈ B
      · rw [show {x : Ω | (x, d) ∈ (Prod.snd ⁻¹' B : Set (Ω × D))} = Set.univ from
          Set.eq_univ_of_forall fun x => hdB, univ_inter, div_self (hw d hd), mul_one]
        exact congrArg w (inter_eq_right.2 (singleton_subset_iff.2 hdB)).symm
      · rw [show {x : Ω | (x, d) ∈ (Prod.snd ⁻¹' B : Set (Ω × D))} = ∅ from
          Set.eq_empty_of_forall_notMem fun x => hdB, empty_inter, μ.empty, zero_div, mul_zero]
        rw [show B ∩ id ⁻¹' {d} = ∅ from Set.eq_empty_of_forall_notMem
          fun x hx => hdB ((show x = d from hx.2) ▸ hx.1), w.empty]
  · rw [mixture_apply]
    refine Finset.sum_eq_zero fun d _ => ?_
    by_cases hd : w {d} = 0
    · rw [hd, zero_mul]
    · rw [hκ d hd, show {x : Ω | (x, d) ∈ {y : Ω × D | f y.1 ≠ g y.2}} ∩ f ⁻¹' {g d} = ∅ from
        Set.eq_empty_of_forall_notMem fun x hx => hx.1 hx.2, μ.empty, zero_div, mul_zero]

end Fintype

end FinProb

end P0091
