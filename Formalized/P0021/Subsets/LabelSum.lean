module

public import Formalized.P0021.Subsets.LabelCalculus
import Formalized.Common.Trichotomy.ExcellentRelations
import Formalized.P0021.Subsets.CurveCalculation
import Formalized.P0021.Subsets.NearDifference

/-!
# The label of a sum

Let `ξ` and `η` be infinitely near to zero and independent. The theorem
`P0021.BigPair.Flag.label_add_mem` says that the label of `ξ + η` is algebraic in the strongly
minimal structure `M` over the label of `ξ` and parameters that depend only on `η`.

Let `x` be infinitely near to `p`, and let `w`, `y`, `z` be the values at `x` of the curves with the
parameters `(b₁, b₂)` and with the labels of `ξ` and `η`. The coordinates of these values in a chart
are approximately `c`, `c + ξ` and `c + η`. The structure `M` has an operation that gives from `y`,
`w` and `z` an element `m` with a coordinate that is approximately `c + ξ + η`
(`P0021.BigPair.Flag.exists_sub_eq`, `Trichotomy.ExcellentFamily.addition`). So `m` is approximately
the value at `x` of the curve with the label of `ξ + η`, and `P0021.BigPair.mem_acl_of_calculation`
can be applied.
-/

@[expose] public section

open Set Cardinal FirstOrder FirstOrder.Language FieldClosure TauCeti Trichotomy
open ClosureOperator (mem_closure_trans)

universe u u' v' w'

namespace P0021

namespace BigPair

variable {K : Type u} [Field K] [ValuedField K] [IsAlgClosed K] {κ : Cardinal.{u}}
  {L' : Language.{u', v'}} {M : Type u} [L'.Structure M] {n : ℕ} {BP : BigPair K κ L' M n}
  {F : ExcellentFamily L' M}

namespace Flag

variable {B : Flag BP F} {E' : Subfield K}

omit [IsAlgClosed K] in
/-- Let `t` be an element of `M` with coordinates in `E'` that do not all belong to the
algebraically closed subfield `E₀`, and let `x` have coordinates that do not all belong to `E'`.
Then `x` and `t` have rank two over `E₀`. -/
theorem two_le_rk {E₀ : Subfield K} [IsAlgClosed E₀] [IsAlgClosed E'] (hE : E₀ ≤ E') {x t : M}
    (hx : x ∉ BP.pts E') (ht : t ∈ BP.pts E') (ht₀ : t ∉ BP.pts E₀) :
    2 ≤ (fcl K).rk E₀ (BP.crds {x, t}) := by
  have hK := isPregeometry_fcl K
  have hfin (m : M) := finite_crds (BP := BP) (finite_singleton m)
  have h₁ {D : Subfield K} [IsAlgClosed D] {m : M} (hm : m ∉ BP.pts D) :
      1 ≤ (fcl K).rk D (BP.crds {m}) := by
    refine hK.one_le_rk (hfin m) fun h => hm ?_
    rw [fcl_eq_self] at h
    exact crds_subset_iff.1 h rfl
  have h₂ := h₁ ht₀
  have h₃ := h₁ hx
  have h₄ : (fcl K).rk E' (BP.crds {x}) ≤ (fcl K).rk (E₀ ∪ BP.crds {t}) (BP.crds {x}) := by
    refine hK.rk_anti (hfin x) (Subset.trans (union_subset hE ?_) ((fcl K).le_closure _))
    exact crds_subset_iff.2 (singleton_subset_iff.2 ht)
  rw [pair_comm, ← singleton_union, crds_union, hK.rk_union (hfin t) (hfin x)]
  omega

/-- **The label of a sum.** Let `ξ` and `η` be infinitely near to zero over `Eb`, and let `ξ` be
transcendental over `Eb` and `η`. Then the label of `ξ + η` is algebraic in `M` over the label of
`ξ`, the label of `η`, and the elements `p`, `q`, `b₁`, `b₂`. -/
theorem label_add_mem [IsAlgClosed E'] (C : B.Chart E') (hE : B.Eb ≤ E') (hE' : #E' < κ) {ξ η : K}
    (hξ : Near B.Eb ξ 0) (hη : Near B.Eb η 0) (hξE : ξ ∈ E') (hηE : η ∈ E')
    (hind : ξ ∉ B.adj {η}) {t₂ t₂' t₃ t₃' t₄ t₄' : M} (h₂ : B.IsLabel C.c ξ t₂ t₂')
    (h₃ : B.IsLabel C.c η t₃ t₃') (h₄ : B.IsLabel C.c (ξ + η) t₄ t₄') :
    t₄ ∈ L'.acl M (insert t₂ {B.p, B.q, B.b₁, B.b₂, t₃, t₃'}) := by
  have hPE := B.EP_le_Eb.trans hE
  have hEE := B.E_le_EP.trans hPE
  have htop := coarse_ne_top BP.isMonster.isSaturated BP.aleph0_lt.le hE'
  have hp : B.p ∈ BP.pts E' := fun l => hPE (B.p_mem_EP l)
  have hq : B.q ∈ BP.pts E' := fun l => hPE (B.q_mem_EP l)
  have hb₁ : B.b₁ ∈ BP.pts E' := fun l => hE (B.b₁_mem_Eb l)
  have hb₂ : B.b₂ ∈ BP.pts E' := fun l => hE (B.b₂_mem_Eb l)
  have hξη : Near B.Eb (ξ + η) 0 := by simpa using hξ.add hη
  obtain ⟨ht₂, ht₂'⟩ := h₂.mem_pts C.c_mem C.c_notMem hξ hE hξE
  obtain ⟨ht₃, ht₃'⟩ := h₃.mem_pts C.c_mem C.c_notMem hη hE hηE
  obtain ⟨ht₄, ht₄'⟩ := h₄.mem_pts C.c_mem C.c_notMem hξη hE (E'.add_mem hξE hηE)
  have hx := C.near_x
  have hw := C.near_w
  have hr₀ := NearM.refl (BP := BP) (E' := E')
  -- the values at `x` of the curves with the labels of `ξ` and `η`
  obtain ⟨y, hy, hyI⟩ := h₂.gen.exists_near_y hEE hp hq ht₂ ht₂' htop hx (hr₀ _) (hr₀ _)
  obtain ⟨z, hz, hzI⟩ := h₃.gen.exists_near_y hEE hp hq ht₃ ht₃' htop hx (hr₀ _) (hr₀ _)
  -- the element `m`
  obtain ⟨r₁, hr₁, hr₁I⟩ := B.gen.exists_near_fst hEE hp hq hb₁ hb₂ htop (hr₀ _) hy (hr₀ _)
  obtain ⟨r₂, hr₂, hr₂I⟩ := B.gen.exists_near_fst hEE hp hq hb₁ hb₂ htop (hr₀ _) hw (hr₀ _)
  obtain ⟨l, hl, hlI⟩ := B.gen.exists_near_snd hEE hp hq hb₁ hb₂ htop (hr₀ _) hz hr₂
  obtain ⟨m, hm, hmI⟩ := B.gen.exists_near_y hEE hp hq hb₁ hb₂ htop (hr₀ _) hr₁ hl
  obtain ⟨θ, hθ, hθm⟩ := exists_sub_eq hE hy hw hm hz hr₁ hr₂ hl (hr₀ _) hr₁I hr₂I hlI hmI
  -- its coordinate is approximately `c + ξ + η`
  have hvy := C.near_val hE h₂ hξ ht₂ hy hyI
  have hvz := C.near_val hE h₃ hη ht₃ hz hzI
  have hcE := hE C.c_mem
  have hvm : Near E' (C.val m) (C.c + (ξ + η)) := by
    have h₅ : C.val m = C.val z + θ * (C.val y - C.val C.w) := by
      have := C.h_ne
      rw [Chart.val, Chart.val, Chart.val, Chart.val]
      field_simp
      linear_combination hθm
    have h₆ := hvz.add (hθ.mul (hvy.sub C.near_c) (one_mem _)
      (mem_coarse_of_mem (E'.sub_mem (E'.add_mem hcE hξE) hcE)))
    rw [h₅, show C.c + (ξ + η) = C.c + η + 1 * (C.c + ξ - C.c) by ring]
    exact h₆
  obtain ⟨s₄, s₄', hs₄, hs₄', hs₄I, hs₄P⟩ := C.exists_param hE hE' h₄ hξη (E'.add_mem hξE hηE) hm
    hvm
  -- the parameters
  set A : Set M := {B.p, B.q, B.b₁, B.b₂, t₃, t₃'} with hA
  set E₀ : Subfield K := fclSubfield K (BP.E ∪ BP.crds A) with hE₀
  have h₀ : BP.E ≤ E₀ := subset_union_left.trans ((fcl K).le_closure _)
  have hAE₀ {a : M} (ha : a ∈ A) : a ∈ BP.pts E₀ := mem_pts_fclSubfield ha
  have hE₀η : E₀ ≤ B.adj {η} := by
    have hEb : B.Eb ≤ B.adj {η} := subset_union_left.trans ((fcl K).le_closure _)
    have h₅ := h₃.mem_pts C.c_mem C.c_notMem hη hEb
      ((fcl K).le_closure (B.Eb ∪ {η}) (.inr rfl))
    change fcl K (BP.E ∪ BP.crds A) ⊆ B.adj {η}
    rw [← fcl_eq_self (B.adj {η})]
    refine (fcl K).monotone (union_subset ((B.E_le_EP.trans B.EP_le_Eb).trans hEb)
      (crds_subset_iff.2 ?_))
    rintro a (rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [fun l => hEb (B.EP_le_Eb (B.p_mem_EP l)), fun l => hEb (B.EP_le_Eb (B.q_mem_EP l)),
      fun l => hEb (B.b₁_mem_Eb l), fun l => hEb (B.b₂_mem_Eb l), h₅.1, h₅.2]
  have hE₀E : E₀ ≤ E' := by
    refine hE₀η.trans ?_
    change fcl K (B.Eb ∪ {η}) ⊆ E'
    rw [← fcl_eq_self E']
    exact (fcl K).monotone (union_subset hE (singleton_subset_iff.2 hηE))
  -- the label of `ξ` is not algebraic over the parameters
  have ht₂₀ : t₂ ∉ BP.pts E₀ := fun h => by
    have hEb : B.Eb ≤ B.adj {η} := subset_union_left.trans ((fcl K).le_closure _)
    have h₅ : C.c + ξ ∈ B.adj {η} := by
      have h₆ := (fcl K).monotone (union_subset (B.EP_le_Eb.trans hEb)
        (Subset.trans (crds_subset_iff.2 (singleton_subset_iff.2 h)) hE₀η)) (h₂.add_mem C.c_mem hξ)
      rwa [fcl_eq_self] at h₆
    refine hind ?_
    have h₆ := (B.adj {η}).sub_mem h₅ (hEb C.c_mem)
    rwa [add_sub_cancel_left] at h₆
  refine mem_acl_of_calculation (A := A) (toFinite _) (p := B.p) (q := B.q) (by simp [hA])
    (by simp [hA]) (J := F.addition B.p B.b₁ B.b₂ t₃ t₃')
    (ExcellentFamily.isDefinableSetOver_addition (by simp [hA]) (by simp [hA]) (by simp [hA])
      (by simp [hA]) (by simp [hA]))
    (fun x y m h => ExcellentFamily.mem_acl_of_mem_addition (by simp [hA]) (by simp [hA])
      (by simp [hA]) (by simp [hA]) (by simp [hA]) h)
    h₂.gen h₄.gen hE₀E ht₂ ht₂' ht₄ ht₄'
    (ρ := ![B.q, B.q, B.b₁, B.b₁, B.b₂, B.b₁, B.b₂, t₃, t₃'])
    (g := ![z, C.w, r₁, r₂, l, B.b₁, B.b₂, t₃, t₃']) ?_ ?_ ?_ hx hy hm (hr₀ _) (hr₀ _) hs₄ hs₄'
    hyI h₂.mem hs₄I hs₄P (two_le_rk hE₀E C.x_notMem ht₂ ht₂₀) ?_ ?_
  · intro i
    fin_cases i <;> simp [hA]
  · have hq₁ := B.gen.one_le_rk 1
    have hb₁₁ := B.gen.one_le_rk 2
    have hb₂₁ := B.gen.one_le_rk 3
    intro i
    fin_cases i
    exacts [hq₁, hq₁, hb₁₁, hb₁₁, hb₂₁, hb₁₁, hb₂₁, h₃.gen.one_le_rk 2, h₃.gen.one_le_rk 3]
  · intro i
    fin_cases i
    exacts [hz, hw, hr₁, hr₂, hl, hr₀ _, hr₀ _, hr₀ _, hr₀ _]
  · exact fun h => ht₂₀ (mem_pts_of_mem_acl h₀ (fun a ha => hAE₀ ha) h)
  · intro E'' τ g' _ _ _ hc hp' hq' hT _
    have hc₅ : g' 5 = B.b₁ := hc 5 (hAE₀ (by simp [hA]))
    have hc₆ : g' 6 = B.b₂ := hc 6 (hAE₀ (by simp [hA]))
    have hc₇ : g' 7 = t₃ := hc 7 (hAE₀ (by simp [hA]))
    have hc₈ : g' 8 = t₃' := hc 8 (hAE₀ (by simp [hA]))
    have hT₁ := hT (.inl 0) (.inr 1) (.inr 5) (.inr 6) B.gen C.mem_w
    have hT₂ := hT (.inl 0) (.inr 0) (.inr 7) (.inr 8) h₃.gen hzI
    have hT₃ := hT (.inl 7) (.inl 1) (.inr 2) (.inr 6) B.gen hr₁I
    have hT₄ := hT (.inl 7) (.inr 1) (.inr 3) (.inr 6) B.gen hr₂I
    have hT₅ := hT (.inl 7) (.inr 0) (.inr 3) (.inr 4) B.gen hlI
    have hT₆ := hT (.inl 7) (.inl 2) (.inr 2) (.inr 4) B.gen hmI
    simp only [Sum.elim_inl, Sum.elim_inr, hc₅, hc₆, hc₇, hc₈, hp'] at hT₁ hT₂ hT₃ hT₄ hT₅ hT₆
    exact ⟨g' 1, g' 0, g' 2, g' 3, g' 4, hT₁, hT₂, hT₃, hT₄, hT₅, hT₆⟩

end Flag

end BigPair

end P0021
