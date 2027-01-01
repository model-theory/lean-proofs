module

public import Formalized.P0021.Subsets.Chart
import Formalized.Common.Trichotomy.ExcellentRelations

/-!
# Parameters of curves as labels

Let `(p, q)` be a generic point on the curve with the generic parameter `(b₁, b₂)`, and let `c` be
the standard part of the coordinate of this curve in a chart (`P0021.BigPair.Flag.Chart`). Over the
coordinates of `p` and `q`, the element `c` is algebraic over the parameter, and the parameter is
algebraic over `c`. For every element `ξ` that is infinitely near to zero there is exactly one
parameter near `(b₁, b₂)` that corresponds to `c + ξ` in the same way
(`P0021.BigPair.Flag.exists_isLabel`, `P0021.BigPair.Flag.IsLabel.unique`). It is the *label* of
`ξ`.

The label of `ξ` has a geometric meaning: the curve with this parameter contains `(p, q)`, and its
value at `x` has a coordinate that is infinitely near to `c + ξ`
(`P0021.BigPair.Flag.Chart.near_val`). Conversely, let the coordinate of an element `m` be
infinitely near to `c + ξ`. Then some curve through `(p, q)` and `(x, m)` has a parameter that is
infinitely near to the label of `ξ` (`P0021.BigPair.Flag.Chart.exists_param`).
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

variable (B : Flag BP F) {E' : Subfield K} {c ξ : K} {t₁ t₂ t₁' t₂' : M}

/-- The parameter `(t₁, t₂)` is infinitely near to `(b₁, b₂)` over the field `Eb`, and it
corresponds to `c + ξ` in the same way as `(b₁, b₂)` corresponds to `c`: the point
`(c + ξ, t₁, t₂)` satisfies the polynomial relations over `EP` that hold for `(c, b₁, b₂)`. We say
that `(t₁, t₂)` is the *label* of `ξ`. -/
def IsLabel (c ξ : K) (t₁ t₂ : M) : Prop :=
  BP.NearM B.Eb t₁ B.b₁ ∧ BP.NearM B.Eb t₂ B.b₂ ∧
    ideal B.EP (Sum.elim (fun _ : Unit => c) (BP.tup ![B.b₁, B.b₂])) ≤
      ideal B.EP (Sum.elim (fun _ : Unit => c + ξ) (BP.tup ![t₁, t₂]))

variable {B}

omit [IsAlgClosed K] in
theorem near_add (hξ : Near B.Eb ξ 0) : Near B.Eb (c + ξ) c := by
  rw [near_iff_sub]
  simpa using hξ

omit [IsAlgClosed K] in
theorem add_notMem (hc : c ∈ B.Eb) (hc' : c ∉ B.EP) (hξ : Near B.Eb ξ 0) : c + ξ ∉ B.EP :=
  fun h => hc' ((near_add hξ).eq (B.EP_le_Eb h) hc ▸ h)

theorem coarse_Eb_ne_top : coarse B.Eb ≠ ⊤ :=
  coarse_ne_top BP.isMonster.isSaturated BP.aleph0_lt.le B.mk_Eb_lt

/-- An element outside of the algebraically closed field `EP` has rank one over `EP`. -/
theorem one_le_rk_singleton (hc' : c ∉ B.EP) : 1 ≤ (fcl K).rk B.EP {c} := by
  refine (isPregeometry_fcl K).one_le_rk (finite_singleton _) fun h => hc' ?_
  have h₁ := h rfl
  rwa [fcl_eq_self] at h₁

/-- Every element that is infinitely near to zero over `Eb` has a label. -/
theorem exists_isLabel (hc : c ∈ B.Eb) (hc' : c ∉ B.EP) (hξ : Near B.Eb ξ 0) :
    ∃ t₁ t₂, B.IsLabel c ξ t₁ t₂ := by
  have hb (i) : (![B.b₁, B.b₂] : Fin 2 → M) i ∈ BP.pts B.Eb := by
    fin_cases i
    exacts [B.b₁_mem_Eb, B.b₂_mem_Eb]
  have hid : ideal B.EP (fun _ : Unit => c + ξ) = ideal B.EP fun _ : Unit => c := by
    refine ideal_eq_of_near B.EP_le_Eb (fun _ => hc) (fun _ => near_add hξ) ?_
    rw [range_const, range_const]
    refine (ClosureOperator.rk_le_ncard (finite_singleton _)).trans ?_
    rw [ncard_singleton]
    exact one_le_rk_singleton hc'
  obtain ⟨z, hz, hzid⟩ := exists_near_lift B.EP_le_Eb coarse_Eb_ne_top (fun _ => hc) (tup_mem hb)
    (fun _ => near_add hξ) hid.ge
  obtain ⟨t, rfl, -⟩ := exists_tup_eq_of_near B.E_le_EP B.EP_le_Eb hb hz
    (ideal_comp_le hzid Sum.inr)
  have ht : t = ![t 0, t 1] := by
    funext i
    fin_cases i <;> rfl
  exact ⟨t 0, t 1, fun l => hz (0, l), fun l => hz (1, l), ht ▸ hzid⟩

section IsLabel

variable (h : B.IsLabel c ξ t₁ t₂)

include h

/-- The curve with the parameter `(t₁, t₂)` contains the point `(p, q)`. -/
theorem IsLabel.mem : ((B.p, B.q), (t₁, t₂)) ∈ F.I := by
  have hS : L'.IsDefinableSetOver ({B.p, B.q} : Set M) {ω : Fin 2 → M |
      ((B.p, B.q), (ω 0, ω 1)) ∈ F.I} := by
    have hp' : B.p ∈ L'.dcl M {B.p, B.q} := (L'.dcl M).le_closure _ (by simp)
    have hq' : B.q ∈ L'.dcl M {B.p, B.q} := (L'.dcl M).le_closure _ (by simp)
    exact F.definableOver_mem (by fun_prop (disch := assumption))
  refine (mem_iff_of_tup_near B.E_le_EP B.EP_le_Eb (t := ![B.b₁, B.b₂]) (t' := ![t₁, t₂]) ?_ ?_
    (ideal_comp_le h.2.2 Sum.inr) ?_ hS).2 B.gen.1
  · intro i
    fin_cases i
    exacts [B.b₁_mem_Eb, B.b₂_mem_Eb]
  · intro i
    fin_cases i
    exacts [h.1, h.2.1]
  · rintro m (rfl | rfl)
    exacts [B.p_mem_EP, B.q_mem_EP]

/-- The point `(p, q)` is generic on the curve with the parameter `(t₁, t₂)`. -/
theorem IsLabel.gen : BP.Gen F ![B.p, B.q, t₁, t₂] := by
  refine B.gen.of_near (B.E_le_EP.trans B.EP_le_Eb) ?_ ?_ h.mem
  · intro i
    fin_cases i
    exacts [fun l => B.EP_le_Eb (B.p_mem_EP l), fun l => B.EP_le_Eb (B.q_mem_EP l), B.b₁_mem_Eb,
      B.b₂_mem_Eb]
  · intro i
    fin_cases i
    exacts [NearM.refl _, NearM.refl _, h.1, h.2.1]

/-- The point that is formed by `c + ξ` and the label of `ξ` has rank at most one. -/
theorem IsLabel.rk_le (hc : c ∈ B.Eb) (hξ : Near B.Eb ξ 0) :
    (fcl K).rk B.EP ({c + ξ} ∪ BP.crds {t₁, t₂}) ≤ 1 := by
  have hK := isPregeometry_fcl K
  have hself := (fcl K).le_closure (B.EP ∪ BP.crds {B.b₁})
  have hid : ideal B.EP (Sum.elim (fun _ : Unit => c + ξ) (BP.tup ![t₁, t₂])) =
      ideal B.EP (Sum.elim (fun _ : Unit => c) (BP.tup ![B.b₁, B.b₂])) := by
    refine le_antisymm (ideal_le_of_near B.EP_le_Eb ?_ ?_) h.2.2
    · rintro (i | ⟨i, l⟩)
      · exact hc
      · fin_cases i
        exacts [B.b₁_mem_Eb l, B.b₂_mem_Eb l]
    · rintro (i | ⟨i, l⟩)
      · exact near_add hξ
      · fin_cases i
        exacts [h.1 l, h.2.1 l]
  have h₁ := rk_eq_of_ideal_eq hid
  rw [Sum.elim_range, Sum.elim_range, range_const, range_const, range_tup, range_tup,
    Matrix.range_cons_cons_empty, Matrix.range_cons_cons_empty] at h₁
  rw [h₁]
  -- everything is algebraic over the coordinates of `b₁`
  have h₂ : BP.crds {B.b₁, B.b₂} ⊆ fcl K (B.EP ∪ BP.crds {B.b₁}) := by
    have hE : (B.EP : Set K) ⊆ fcl K (B.EP ∪ BP.crds {B.b₁}) := subset_union_left.trans hself
    have hb₁ : BP.crds {B.b₁} ⊆ fcl K (B.EP ∪ BP.crds {B.b₁}) := subset_union_right.trans hself
    rw [crds_insert, ← crds_singleton]
    refine union_subset hb₁ (crds_quad_subset (τ := ![B.p, B.q, B.b₁, B.b₂]) B.gen.1 3
      (Subset.trans B.E_le_EP hE) fun l hl => ?_)
    fin_cases l
    · exact Subset.trans (crds_subset_iff.2 (singleton_subset_iff.2 B.p_mem_EP)) hE
    · exact Subset.trans (crds_subset_iff.2 (singleton_subset_iff.2 B.q_mem_EP)) hE
    · exact hb₁
    · exact absurd rfl hl
  have h₃ : (B.Eb : Set K) ⊆ fcl K (B.EP ∪ BP.crds {B.b₁}) := by
    refine (fcl K).closure_min (union_subset ?_ ?_) ((fcl K).isClosed_closure _)
    · exact Subset.trans B.E_le_EP (subset_union_left.trans hself)
    · rw [show ({B.p, B.q, B.b₁, B.b₂} : Set M) = {B.p, B.q} ∪ {B.b₁, B.b₂} by
        rw [insert_union, singleton_union], crds_union]
      refine union_subset (Subset.trans ?_ (subset_union_left.trans hself)) h₂
      rw [crds_subset_iff]
      rintro m (rfl | rfl)
      exacts [B.p_mem_EP, B.q_mem_EP]
  refine (hK.rk_mono (finite_crds (toFinite _)) (union_subset
    (singleton_subset_iff.2 (h₃ hc)) h₂)).trans ?_
  refine (rk_crds_le_ncard B.E_le_EP (toFinite _)).trans ?_
  rw [dim_eq_one, ncard_singleton]

/-- The coordinates of the label of `ξ` are algebraic over `c + ξ`. -/
theorem IsLabel.crds_subset (hc : c ∈ B.Eb) (hc' : c ∉ B.EP) (hξ : Near B.Eb ξ 0) :
    BP.crds {t₁, t₂} ⊆ fcl K (B.EP ∪ {c + ξ}) := by
  have hK := isPregeometry_fcl K
  have h₁ := h.rk_le hc hξ
  have h₂ := one_le_rk_singleton (add_notMem hc hc' hξ)
  rw [hK.rk_union (finite_singleton _) (finite_crds (toFinite _))] at h₁
  exact (hK.rk_eq_zero_iff (finite_crds (toFinite _))).1 (by omega)

omit h [IsAlgClosed K] in
/-- The first entry of the parameter of a curve near the curve with the parameter `(b₁, b₂)` does
not have coordinates in `EP`. -/
theorem coord_notMem (h : BP.NearM B.Eb t₁ B.b₁) : BP.emb t₁ B.k ∉ B.EP := fun h₁ =>
  B.hk ((h B.k).eq (B.EP_le_Eb h₁) (B.b₁_mem_Eb B.k) ▸ h₁)

/-- The element `c + ξ` is algebraic over the coordinates of the first entry of the label of
`ξ`. -/
theorem IsLabel.add_mem (hc : c ∈ B.Eb) (hξ : Near B.Eb ξ 0) :
    c + ξ ∈ fcl K (B.EP ∪ BP.crds {t₁}) := by
  have hK := isPregeometry_fcl K
  have hfin := finite_crds (BP := BP) (finite_singleton t₁)
  have h₁ : (fcl K).rk B.EP (BP.crds {t₁} ∪ {c + ξ}) ≤ 1 := by
    refine (hK.rk_mono ((finite_singleton _).union (finite_crds (toFinite _))) (Subset.trans ?_
      (subset_union_right.trans ((fcl K).le_closure _)))).trans (h.rk_le hc hξ)
    rw [union_comm]
    exact union_subset_union_right _ (crds_mono (by simp))
  have h₂ : 1 ≤ (fcl K).rk B.EP (BP.crds {t₁}) := by
    refine hK.one_le_rk hfin fun h₃ => coord_notMem h.1 ?_
    have h₄ := h₃ (by rw [crds_singleton]; exact mem_range_self B.k)
    rwa [fcl_eq_self] at h₄
  rw [hK.rk_union hfin (finite_singleton _)] at h₁
  exact (hK.rk_eq_zero_iff (finite_singleton _)).1 (by omega) rfl

/-- If `ξ` belongs to an algebraically closed field that contains `Eb`, then the coordinates of the
label of `ξ` belong to this field. -/
theorem IsLabel.mem_pts [IsAlgClosed E'] (hc : c ∈ B.Eb) (hc' : c ∉ B.EP) (hξ : Near B.Eb ξ 0)
    (hE : B.Eb ≤ E') (hξE : ξ ∈ E') : t₁ ∈ BP.pts E' ∧ t₂ ∈ BP.pts E' := by
  have h₁ : ({t₁, t₂} : Set M) ⊆ BP.pts E' := by
    rw [← crds_subset_iff, ← fcl_eq_self E']
    refine (h.crds_subset hc hc' hξ).trans ((fcl K).monotone (union_subset
      (B.EP_le_Eb.trans hE) (singleton_subset_iff.2 (E'.add_mem (hE hc) hξE))))
  exact ⟨h₁ (.inl rfl), h₁ (.inr rfl)⟩

/-- The label is unique. -/
theorem IsLabel.unique (hc : c ∈ B.Eb) (hc' : c ∉ B.EP) (hξ : Near B.Eb ξ 0)
    (h' : B.IsLabel c ξ t₁' t₂') : t₁ = t₁' ∧ t₂ = t₂' := by
  have h₁ := h.crds_subset hc hc' hξ
  have h₂ := h'.crds_subset hc hc' hξ
  have hr : (fcl K).rk B.EP (range fun _ : Unit => c + ξ) ≤
      (fcl K).rk B.EP (range fun _ : Unit => c) := by
    rw [range_const, range_const]
    refine (ClosureOperator.rk_le_ncard (finite_singleton _)).trans ?_
    rw [ncard_singleton]
    exact one_le_rk_singleton hc'
  have key {m m' m₀ : M} (hm₀ : m₀ ∈ BP.pts B.Eb) (hm : BP.NearM B.Eb m m₀)
      (hm' : BP.NearM B.Eb m' m₀) (h₃ : BP.crds {m} ⊆ fcl K (B.EP ∪ {c + ξ}))
      (h₄ : BP.crds {m'} ⊆ fcl K (B.EP ∪ {c + ξ})) : m = m' := by
    rw [crds_singleton] at h₃ h₄
    refine BP.injective (funext fun l => eq_of_near B.EP_le_Eb (fun _ : Unit => hc)
      (fun _ => near_add hξ) hr (hm₀ l) (hm l) (hm' l) ?_ ?_)
    · rw [range_const]
      exact h₃ (mem_range_self l)
    · rw [range_const]
      exact h₄ (mem_range_self l)
  exact ⟨key B.b₁_mem_Eb h.1 h'.1 ((crds_mono (by simp)).trans h₁)
    ((crds_mono (by simp)).trans h₂), key B.b₂_mem_Eb h.2.1 h'.2.1
      ((crds_mono (by simp)).trans h₁) ((crds_mono (by simp)).trans h₂)⟩

end IsLabel

/-! ### Labels and the coordinate of a chart -/

variable (C : B.Chart E')

/-- The coordinate of the element `m` near `q` in the chart `C`. -/
def Chart.val (m : M) : K := (BP.emb m B.j - C.g) / C.h

omit [IsAlgClosed K] in
theorem coarse_mono {E₁ E₂ : Subfield K} (hE : E₁ ≤ E₂) {z : K} (hz : z ∈ coarse E₁) :
    z ∈ coarse E₂ := by
  obtain ⟨e, he, h⟩ := hz
  exact ⟨e, hE he, h⟩

omit [IsAlgClosed K] in
theorem not_mem_fcl_of_EP {z : K} [IsAlgClosed BP.E] (hz : z ∉ B.EP) : z ∉ fcl K BP.E := by
  rw [fcl_eq_self]
  exact fun h => hz (B.E_le_EP h)

/-- **The coordinate of a point on a near curve.** Let `(t₁, t₂)` be the label of an element `ξ`,
with coordinates in `E'`. The point of the curve with the parameter `(t₁, t₂)` near `(p, q)` with
the first coordinate `x` has a coordinate in the chart that is infinitely near to `c + ξ` over
`E'`. -/
theorem Chart.near_val [IsAlgClosed E'] (hE : B.Eb ≤ E') (ht : B.IsLabel C.c ξ t₁ t₂)
    (hξ : Near B.Eb ξ 0) (ht₁ : t₁ ∈ BP.pts E') {y : M} (hy : BP.NearM E' y B.q)
    (hI : ((C.x, y), (t₁, t₂)) ∈ F.I) : Near E' (C.val y) (C.c + ξ) := by
  have hK := isPregeometry_fcl K
  have := BP.isAlgClosed_E
  have hPE := B.EP_le_Eb.trans hE
  have hEb := B.E_le_EP.trans B.EP_le_Eb
  have hx := C.near_x.mono hE
  have hw := C.near_w.mono hE
  have hy' := hy.mono hE
  have hp : B.p ∈ BP.pts B.Eb := fun l => B.EP_le_Eb (B.p_mem_EP l)
  have hq : B.q ∈ BP.pts B.Eb := fun l => B.EP_le_Eb (B.q_mem_EP l)
  -- lift the point `(w, b₁, b₂)` and its coordinate to the curve with the parameter `(t₁, t₂)`
  have hval : Near B.Eb (C.val C.w) C.c := C.near_c.mono hE
  let b : (Fin 3 × Fin n) ⊕ Unit → K :=
    Sum.elim (BP.tup ![C.w, B.b₁, B.b₂]) fun _ => C.val C.w
  have hb (i) : b i ∈ coarse B.Eb := by
    rcases i with ⟨i, l⟩ | i
    · fin_cases i
      exacts [(hw l).mem_coarse (mem_coarse_of_mem (hq l)), mem_coarse_of_mem (B.b₁_mem_Eb l),
        mem_coarse_of_mem (B.b₂_mem_Eb l)]
    · exact hval.mem_coarse (mem_coarse_of_mem C.c_mem)
  obtain ⟨b', hb', hid⟩ := exists_near_lift_of_residue (E := B.EP) (k := B.Ex C.x)
    coarse_Eb_ne_top B.EP_le_Eb (exists_near_EP B.EP_le_Eb hx) (B.b₁_mem_Eb B.k)
    (coord_notMem (NearM.refl B.b₁)) (Near.refl (BP.emb B.b₁ B.k)) (ht.1 B.k) hb
  obtain ⟨y', t₁', t₂', hz, hy₁, ht₁', ht₂', hI₁, hI₂⟩ := exists_of_ideal_le B.EP_le_Eb hx hw
    B.b₁_mem_Eb B.b₂_mem_Eb B.gen C.mem_w (z := b' ∘ .inl) (fun l => hb' (.inl l))
    (ideal_comp_le hid (Sum.inr ∘ Sum.inl))
  -- the lifted parameter is `(t₁, t₂)`
  have h₁ : t₁' = t₁ := by
    refine NearM.eq_of_coord hEb B.b₁_mem_Eb ht₁' ht.1
      (not_mem_fcl_of_EP (coord_notMem (NearM.refl B.b₁))) ?_
    have h₂ := hid (show MvPolynomial.X (.inr (.inl (1, B.k))) - MvPolynomial.X (.inl ()) ∈
      ideal (B.Ex C.x) (Sum.elim (fun _ : Unit => BP.emb B.b₁ B.k) b) by
        rw [mem_ideal, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
        exact sub_self _)
    rw [mem_ideal, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_X] at h₂
    exact (congrFun hz (1, B.k)).trans (sub_eq_zero.1 h₂)
  subst h₁
  have h₁ : t₂' = t₂ := Gen.snd_eq B.gen hEb hp hq B.b₁_mem_Eb B.b₂_mem_Eb (NearM.refl _)
    (NearM.refl _) ht.1 ht₂' ht.2.1 hI₂ ht.mem
  subst h₁
  -- the lifted point is `y`, and the lifted coordinate is the coordinate of `y`
  have h₁ : y' = y := Gen.y_eq B.gen hEb hp hq B.b₁_mem_Eb B.b₂_mem_Eb hx hy₁ hy' ht.1 ht.2.1
    hI₁ hI
  subst h₁
  have h₁ : b' (.inr ()) = C.val y' := by
    have h₂ := hid (show MvPolynomial.C ⟨C.h, C.h_mem⟩ * MvPolynomial.X (.inr (.inr ())) -
      MvPolynomial.X (.inr (.inl (0, B.j))) + MvPolynomial.C ⟨C.g, C.g_mem⟩ ∈
        ideal (B.Ex C.x) (Sum.elim (fun _ : Unit => BP.emb B.b₁ B.k) b) by
          rw [mem_ideal]
          simp only [map_add, map_sub, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
          change C.h * ((BP.emb C.w B.j - C.g) / C.h) - BP.emb C.w B.j + C.g = 0
          rw [mul_div_cancel₀ _ C.h_ne]
          ring)
    rw [mem_ideal] at h₂
    simp only [map_add, map_sub, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C] at h₂
    have h₃ : b' (.inl (0, B.j)) = BP.emb y' B.j := (congrFun hz (0, B.j)).symm
    change C.h * b' (.inr ()) - b' (.inl (0, B.j)) + C.g = 0 at h₂
    rw [h₃] at h₂
    rw [Chart.val, eq_div_iff C.h_ne]
    linear_combination h₂
  have hn : Near B.Eb (C.val y') C.c := h₁ ▸ (hb' (.inr ())).trans hval
  -- the coordinate has a standard part that is algebraic over `t₁`
  let Et : Subfield K := fclSubfield K (B.EP ∪ BP.crds {t₁'})
  have hEt₀ : (B.EP ∪ BP.crds {t₁'} : Set K) ⊆ Et := (fcl K).le_closure _
  have hEPt : B.EP ≤ Et := subset_union_left.trans hEt₀
  have hEt : Et ≤ E' := by
    change fcl K (B.EP ∪ BP.crds {t₁'}) ⊆ E'
    rw [← fcl_eq_self E']
    refine (fcl K).monotone (union_subset hPE ?_)
    exact crds_subset_iff.2 (singleton_subset_iff.2 ht₁)
  have hself := (fcl K).le_closure (Et ∪ {BP.emb C.x B.i})
  have hEt' : (Et : Set K) ⊆ fcl K (Et ∪ {BP.emb C.x B.i}) := subset_union_left.trans hself
  have hEx : (B.Ex C.x : Set K) ⊆ fcl K (Et ∪ {BP.emb C.x B.i}) :=
    (Ex_subset hPE C.near_x).trans ((fcl K).monotone (union_subset_union_left _ hEPt))
  have hcrds {m : M} (hm : m ∈ BP.pts Et) : BP.crds {m} ⊆ fcl K (Et ∪ {BP.emb C.x B.i}) :=
    Subset.trans (crds_subset_iff.2 (singleton_subset_iff.2 hm)) hEt'
  have ht₁t : t₁' ∈ BP.pts Et :=
    crds_subset_iff.1 (subset_union_right.trans hEt₀) rfl
  have ht₂t : t₂' ∈ BP.pts Et := by
    have h₂ := crds_quad_subset (τ := ![B.p, B.q, t₁', t₂']) hI₂ 3 (D := Et)
      (Subset.trans (B.E_le_EP.trans hEPt) ((fcl K).le_closure _)) fun l hl => by
        refine Subset.trans (crds_subset_iff.2 (singleton_subset_iff.2 ?_))
          ((fcl K).le_closure (Et : Set K))
        fin_cases l
        exacts [fun l => hEPt (B.p_mem_EP l), fun l => hEPt (B.q_mem_EP l), ht₁t, absurd rfl hl]
    rw [fcl_eq_self] at h₂
    exact crds_subset_iff.1 h₂ rfl
  have hyt : BP.emb y' B.j ∈ fcl K (Et ∪ {BP.emb C.x B.i}) := by
    refine crds_quad_subset (τ := ![C.x, y', t₁', t₂']) hI 1
      (Subset.trans (B.E_le_EP.trans hEPt) hEt') (fun l hl => ?_)
      (by change _ ∈ BP.crds {y'}; rw [crds_singleton]; exact mem_range_self _)
    fin_cases l
    · exact Subset.trans (crds_subset_iff.2 (singleton_subset_iff.2 (B.x_mem_Ex C.x))) hEx
    · exact absurd rfl hl
    · exact hcrds ht₁t
    · exact hcrds ht₂t
  obtain ⟨e, he, hen⟩ := exists_near_of_mem_fcl hEt (hEPt (B.p_mem_EP B.i)) (C.near_x B.i)
    (u := C.val y') ((fclSubfield K (Et ∪ {BP.emb C.x B.i})).div_mem
      ((fclSubfield K _).sub_mem hyt (hEx C.g_mem)) (hEx C.h_mem))
    (coarse_mono hE (hn.mem_coarse (mem_coarse_of_mem C.c_mem)))
  have h₂ : e = C.c + ξ := by
    have h₃ := ht.add_mem C.c_mem hξ
    refine eq_of_near B.EP_le_Eb (a := BP.emb B.b₁) (a' := BP.emb t₁') B.b₁_mem_Eb ht.1 ?_
      C.c_mem ((hen.symm.mono hE).trans hn) (near_add hξ) ?_ ?_
    · refine (rk_emb_le B.E_le_EP t₁').trans ?_
      rw [dim_eq_one]
      refine hK.one_le_rk (finite_range _) fun h => coord_notMem (NearM.refl B.b₁) ?_
      have h₄ := h (mem_range_self B.k)
      rwa [fcl_eq_self] at h₄
    · rw [← crds_singleton]
      exact he
    · rwa [← crds_singleton]
  rwa [← h₂]

/-- **Curves through points with a given coordinate.** Let `(t₁, t₂)` be the label of an element `ξ`
of `E'`, and let `m` be an element near `q` with a coordinate in the chart that is infinitely near
to `c + ξ` over `E'`. Then there is a parameter `(t₁', t₂')` infinitely near to `(t₁, t₂)` over `E'`
such that the points `(p, q)` and `(x, m)` lie on the curve with this parameter. -/
theorem Chart.exists_param [IsAlgClosed E'] (hE : B.Eb ≤ E') (hE' : #E' < κ)
    (ht : B.IsLabel C.c ξ t₁ t₂) (hξ : Near B.Eb ξ 0) (hξE : ξ ∈ E') {m : M}
    (hm : BP.NearM E' m B.q) (hval : Near E' (C.val m) (C.c + ξ)) :
    ∃ t₁' t₂', BP.NearM E' t₁' t₁ ∧ BP.NearM E' t₂' t₂ ∧ ((C.x, m), (t₁', t₂')) ∈ F.I ∧
      ((B.p, B.q), (t₁', t₂')) ∈ F.I := by
  have hPE := B.EP_le_Eb.trans hE
  have hEE := B.E_le_EP.trans hPE
  have htop := coarse_ne_top BP.isMonster.isSaturated BP.aleph0_lt.le hE'
  have hp : B.p ∈ BP.pts E' := fun l => hPE (B.p_mem_EP l)
  have hq : B.q ∈ BP.pts E' := fun l => hPE (B.q_mem_EP l)
  obtain ⟨ht₁, ht₂⟩ := ht.mem_pts C.c_mem C.c_notMem hξ hE hξE
  -- the point `(x, y)` on the curve with the parameter `(t₁, t₂)`
  obtain ⟨y, hy, hI⟩ := ht.gen.exists_near_y hEE hp hq ht₁ ht₂ htop C.near_x (NearM.refl _)
    (NearM.refl _)
  have hvy := C.near_val hE ht hξ ht₁ hy hI
  have hcξ : C.c + ξ ∈ E' := E'.add_mem (hE C.c_mem) hξE
  -- lift the point `(y, t₁, t₂)` when the coordinate of `y` is replaced by the coordinate of `m`
  obtain ⟨z, hz, hid⟩ := exists_near_lift_of_residue (E := B.EP) (k := B.Ex C.x)
    htop hPE (exists_near_EP hPE C.near_x) hcξ (add_notMem C.c_mem C.c_notMem hξ) hvy hval
    (b := BP.tup ![y, t₁, t₂]) (by
      rintro ⟨i, l⟩
      fin_cases i
      exacts [(hy l).mem_coarse (mem_coarse_of_mem (hq l)), mem_coarse_of_mem (ht₁ l),
        mem_coarse_of_mem (ht₂ l)])
  obtain ⟨y', t₁', t₂', hz', hy', ht₁', ht₂', hI₁, hI₂⟩ := exists_of_ideal_le hPE C.near_x hy
    ht₁ ht₂ ht.gen hI hz (ideal_comp_le hid Sum.inr)
  have h₁ : y' = m := by
    refine NearM.eq_of_coord hEE hq hy' hm B.hj ?_
    have h₂ := hid (show MvPolynomial.C ⟨C.h, C.h_mem⟩ * MvPolynomial.X (.inl ()) -
      MvPolynomial.X (.inr (0, B.j)) + MvPolynomial.C ⟨C.g, C.g_mem⟩ ∈
        ideal (B.Ex C.x) (Sum.elim (fun _ : Unit => C.val y) (BP.tup ![y, t₁, t₂])) by
          rw [mem_ideal]
          simp only [map_add, map_sub, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
          change C.h * ((BP.emb y B.j - C.g) / C.h) - BP.emb y B.j + C.g = 0
          rw [mul_div_cancel₀ _ C.h_ne]
          ring)
    rw [mem_ideal] at h₂
    simp only [map_add, map_sub, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C] at h₂
    have h₃ : z (0, B.j) = BP.emb y' B.j := (congrFun hz' (0, B.j)).symm
    change C.h * ((BP.emb m B.j - C.g) / C.h) - z (0, B.j) + C.g = 0 at h₂
    rw [h₃, mul_div_cancel₀ _ C.h_ne] at h₂
    linear_combination -h₂
  subst h₁
  exact ⟨t₁', t₂', ht₁', ht₂', hI₁, hI₂⟩

end Flag

end BigPair

end P0021
