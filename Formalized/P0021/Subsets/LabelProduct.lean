module

public import Formalized.P0021.Subsets.LabelSum
import Formalized.Common.Trichotomy.ExcellentRelations
import Formalized.P0021.Subsets.CurveCalculation
import Formalized.P0021.Subsets.NearDifference
import Formalized.P0021.Subsets.ProductRelation

/-!
# The label of a product with a scalar

Let `ω` and `ζ` be infinitely near to zero, and let `l` be a scalar such that `l * ω` and `l * ζ`
are infinitely near to zero as well. The theorem `P0021.BigPair.Flag.label_mul_mem` says that the
label of `l * ζ` is algebraic in the strongly minimal structure `M` over the label of `ζ` and
parameters that depend only on `l` and `ω`, if `ζ` is transcendental over `l` and `ω`.

Let `f`, `g`, `g'` be the functions whose graphs near `(p, q)` are the curves with the parameters
`(b₁, b₂)` and with the labels of `ω` and `l * ω`. The quotient of `g' - f` and `g - f` has the
limit `l` at `p`. Let `x` be infinitely near to `p`. We choose `x'` near `p` such that `g x' - f x'`
is approximately `y - f x`, where `y` is approximately the value at `x` of the curve with the label
of `ζ`. Then `f x + g' x' - f x'` is approximately the value at `x` of the curve with the label of
`l * ζ`. This is a relation in `M` (`P0021.product`), and `P0021.BigPair.mem_acl_of_calculation` can
be applied.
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

/-! ### Two lemmas on ranks -/

/-- Let `t` have coordinates in `E'` that do not all belong to the smaller field `E₀`. If `s` is
infinitely near to `t`, and if `x` is infinitely near to `p` and different from `p`, where `p` has
coordinates in `E₀`, then `x` and `s` have rank two over `E₀`. -/
theorem two_le_rk_of_near {E₀ E' : Subfield K} [IsAlgClosed E₀] (h₀ : BP.E ≤ E₀) (hE : E₀ ≤ E')
    {t s x p : M} (ht : t ∈ BP.pts E') (ht₀ : t ∉ BP.pts E₀) (hs : BP.NearM E' s t)
    (hp : p ∈ BP.pts E₀) (hx : BP.NearM E' x p) (hxp : x ≠ p) :
    2 ≤ (fcl K).rk E₀ (BP.crds {x, s}) := by
  have hK := isPregeometry_fcl K
  have hfin (m : M) := finite_crds (BP := BP) (finite_singleton m)
  have h₁ {m : M} (hm : m ∉ BP.pts E₀) : 1 ≤ (fcl K).rk E₀ (BP.crds {m}) := by
    refine hK.one_le_rk (hfin m) fun h => hm ?_
    rw [fcl_eq_self] at h
    exact crds_subset_iff.1 h rfl
  have h₂ : 1 ≤ (fcl K).rk E₀ (BP.crds {s}) := by
    refine h₁ fun h => ht₀ ?_
    rwa [← hs.eq (fun l => hE (h l)) ht]
  have h₃ : 1 ≤ (fcl K).rk (E₀ ∪ BP.crds {s}) (BP.crds {x}) := by
    refine hK.one_le_rk (hfin x) fun h => hxp ?_
    refine NearM.eq_of_subset hE (t := fun _ : Unit => t) (t' := fun _ => s) (fun _ => ht)
      (fun _ => hs) ?_ (fun l => hE (hp l)) hx (NearM.refl p) ?_ ?_
    · rw [range_const, range_const]
      refine le_trans ?_ (h₁ ht₀)
      refine (rk_crds_le_ncard h₀ (finite_singleton _)).trans ?_
      rw [dim_eq_one, ncard_singleton]
    · rwa [range_const]
    · exact Subset.trans (crds_subset_iff.2 (singleton_subset_iff.2 hp))
        (subset_union_left.trans ((fcl K).le_closure _))
  rw [pair_comm, ← singleton_union, crds_union, hK.rk_union (hfin s) (hfin x)]
  omega

/-- Let the points `(p, q)` and `(x, y)` lie on the curve with the parameter `(s, s')`. If `x` and
`s` have rank two over a field that contains the coordinates of `p` and `q`, then `x` and `y` have
rank two over this field. -/
theorem two_le_rk_of_mem {E₀ : Subfield K} [IsAlgClosed E₀] (h₀ : BP.E ≤ E₀) {p q x y s s' : M}
    (hp : p ∈ BP.pts E₀) (hq : q ∈ BP.pts E₀) (h₁ : ((p, q), (s, s')) ∈ F.I)
    (h₂ : ((x, y), (s, s')) ∈ F.I) (h : 2 ≤ (fcl K).rk E₀ (BP.crds {x, s})) :
    2 ≤ (fcl K).rk E₀ (BP.crds {x, y}) := by
  have hK := isPregeometry_fcl K
  have hself := (fcl K).le_closure (E₀ ∪ BP.crds {x, y})
  have hE₀ : (E₀ : Set K) ⊆ fcl K (E₀ ∪ BP.crds {x, y}) := subset_union_left.trans hself
  have hxy : BP.crds {x, y} ⊆ fcl K (E₀ ∪ BP.crds {x, y}) := subset_union_right.trans hself
  have hpq : ({p, q} : Set M) ⊆ BP.pts E₀ := by
    rintro z (rfl | rfl) <;> assumption
  have hx : x ∉ L'.acl M {p, q} := fun hx => by
    have hx' := mem_pts_of_mem_acl h₀ hpq hx
    have h₃ : (fcl K).rk E₀ (BP.crds {x, s}) ≤ 1 := by
      refine (hK.rk_mono (T := BP.crds {s}) (finite_crds (toFinite _)) ?_).trans
        ((rk_crds_le_ncard h₀ (toFinite _)).trans ?_)
      · rw [crds_insert, ← crds_singleton]
        exact union_subset (Subset.trans (crds_subset_iff.2 (singleton_subset_iff.2 hx'))
          (subset_union_left.trans ((fcl K).le_closure _)))
          (subset_union_right.trans ((fcl K).le_closure _))
      · rw [dim_eq_one, ncard_singleton]
    omega
  refine h.trans (hK.rk_mono (finite_crds (toFinite _)) ?_)
  have h₄ := F.params_subset_acl BP.sm h₁ h₂ fun h => hx (h (.inl rfl))
  have h₅ : BP.crds {s, s'} ⊆ fcl K (E₀ ∪ BP.crds {x, y}) := by
    refine crds_subset_of_subset_acl (Subset.trans h₀ hE₀) ?_ h₄
    rw [crds_union]
    exact union_subset (Subset.trans (crds_subset_iff.2 hpq) hE₀) hxy
  rw [show ({x, s} : Set M) = {x} ∪ {s} from (singleton_union).symm, crds_union]
  exact union_subset ((crds_mono (by simp)).trans hxy) ((crds_mono (by simp)).trans h₅)

/-! ### Statements on the members of an explicit finite family -/

omit [Field K] [ValuedField K] [IsAlgClosed K] [L'.Structure M] in
/-- A statement on all members of an explicit family follows from the statement on the first member
and the statement on the others. -/
theorem forall_vecCons {m : ℕ} {P : M → Prop} {a : M} {f : Fin m → M} (h₀ : P a)
    (h : ∀ i, P (f i)) (i : Fin (m + 1)) : P (Matrix.vecCons a f i) := Fin.cases h₀ h i

omit [Field K] [ValuedField K] [IsAlgClosed K] [L'.Structure M] in
/-- A relation between corresponding members of two explicit families follows from the relation
between the first members and the relation between the others. -/
theorem forall_vecCons₂ {m : ℕ} {R : M → M → Prop} {a b : M} {f g : Fin m → M} (h₀ : R a b)
    (h : ∀ i, R (f i) (g i)) (i : Fin (m + 1)) :
    R (Matrix.vecCons a f i) (Matrix.vecCons b g i) := Fin.cases h₀ h i

namespace Flag

variable {B : Flag BP F} {E' : Subfield K}

/-- **A second point with proportional differences.** Let `w`, `y₅`, `y₆` be the values at `x` of
the curves with the parameters `(b₁, b₂)`, `(t₅, t₅')`, `(t₆, t₆')`. Suppose that the quotient of
the differences of `y₅` and `w` and of `y₆` and `w` is infinitely near to `l`. Then for every
nonzero element `μ` of `E'` there is an element `x'` near `p` such that the difference of the values
of the curves with the parameters `(t₆, t₆')` and `(b₁, b₂)` at `x'` is `μ` times the difference at
`x`, and the quotient of the differences at `x'` is infinitely near to `l` as well. -/
theorem Chart.exists_second_point (C : B.Chart E') (hE : B.Eb ≤ E') (hE' : #E' < κ)
    {t₅ t₅' t₆ t₆' y₅ y₆ : M} (h₅ : BP.Gen F ![B.p, B.q, t₅, t₅'])
    (h₆ : BP.Gen F ![B.p, B.q, t₆, t₆']) (ht₅ : t₅ ∈ BP.pts E') (ht₅' : t₅' ∈ BP.pts E')
    (ht₆ : t₆ ∈ BP.pts E') (ht₆' : t₆' ∈ BP.pts E') (hy₅ : BP.NearM E' y₅ B.q)
    (hy₆ : BP.NearM E' y₆ B.q) (hy₅I : ((C.x, y₅), (t₅, t₅')) ∈ F.I)
    (hy₆I : ((C.x, y₆), (t₆, t₆')) ∈ F.I) (hne : BP.emb y₆ B.j - BP.emb C.w B.j ≠ 0) {l : K}
    (hl : l ∈ E')
    (hquot : Near E' ((BP.emb y₅ B.j - BP.emb C.w B.j) / (BP.emb y₆ B.j - BP.emb C.w B.j)) l)
    {μ : K} (hμ : μ ∈ E') (hμ₀ : μ ≠ 0) :
    ∃ x' w' y₅' y₆' : M, BP.NearM E' x' B.p ∧ BP.NearM E' w' B.q ∧ BP.NearM E' y₅' B.q ∧
      BP.NearM E' y₆' B.q ∧ ((x', w'), (B.b₁, B.b₂)) ∈ F.I ∧ ((x', y₅'), (t₅, t₅')) ∈ F.I ∧
      ((x', y₆'), (t₆, t₆')) ∈ F.I ∧
      BP.emb y₆' B.j - BP.emb w' B.j = μ * (BP.emb y₆ B.j - BP.emb C.w B.j) ∧
      ∃ σ, Near E' σ l ∧
        BP.emb y₅' B.j - BP.emb w' B.j = σ * (μ * (BP.emb y₆ B.j - BP.emb C.w B.j)) := by
  have hPE := B.EP_le_Eb.trans hE
  have hEE := B.E_le_EP.trans hPE
  have htop := coarse_ne_top BP.isMonster.isSaturated BP.aleph0_lt.le hE'
  have hp : B.p ∈ BP.pts E' := fun l => hPE (B.p_mem_EP l)
  have hq : B.q ∈ BP.pts E' := fun l => hPE (B.q_mem_EP l)
  have hb₁ : B.b₁ ∈ BP.pts E' := fun l => hE (B.b₁_mem_Eb l)
  have hb₂ : B.b₂ ∈ BP.pts E' := fun l => hE (B.b₂_mem_Eb l)
  set u := BP.emb y₆ B.j - BP.emb C.w B.j with hu
  have hu₀ : Near E' u 0 := by
    have h := (hy₆ B.j).sub (C.near_w B.j)
    rwa [sub_self] at h
  have hu₁ : Near E' (μ * u) 0 := hu₀.mul_zero (mem_coarse_of_mem hμ)
  -- the configuration at `x`
  let ρ : Fin 10 → M := ![B.p, B.q, B.q, B.q, B.b₁, B.b₂, t₅, t₅', t₆, t₆']
  let g : Fin 10 → M := ![C.x, C.w, y₅, y₆, B.b₁, B.b₂, t₅, t₅', t₆, t₆']
  have hρ (i) : ρ i ∈ BP.pts E' := by
    fin_cases i <;> assumption
  have hg (i) : BP.NearM E' (g i) (ρ i) := by
    fin_cases i
    exacts [C.near_x, C.near_w, hy₅, hy₆, NearM.refl _, NearM.refl _, NearM.refl _, NearM.refl _,
      NearM.refl _, NearM.refl _]
  have hρ₁ (i) : 1 ≤ (fcl K).rk BP.E (BP.crds {ρ i}) := by
    have hp₁ := B.gen.one_le_rk 0
    have hq₁ := B.gen.one_le_rk 1
    fin_cases i
    exacts [hp₁, hq₁, hq₁, hq₁, B.gen.one_le_rk 2, B.gen.one_le_rk 3, h₅.one_le_rk 2,
      h₅.one_le_rk 3, h₆.one_le_rk 2, h₆.one_le_rk 3]
  let b : (Fin 10 × Fin n) ⊕ Unit → K :=
    Sum.elim (BP.tup g) fun _ => (BP.emb y₅ B.j - BP.emb C.w B.j) / u
  have hb (i) : b i ∈ coarse E' := by
    rcases i with ⟨i, l⟩ | i
    · exact (hg i l).mem_coarse (mem_coarse_of_mem (hρ i l))
    · exact hquot.mem_coarse (mem_coarse_of_mem hl)
  -- replace `u` by `μ * u`
  obtain ⟨b', hb', hid⟩ := exists_near_lift_of_near_zero htop hu₀ hne hu₁ (mul_ne_zero hμ₀ hne) hb
  obtain ⟨g', hg', hnear, hc, hinc⟩ := exists_family_of_ideal_le (F := F) hEE hEE hEE hρ hρ hρ₁ hg
    (z := b' ∘ .inl) (fun l => (hb' (.inl l)).trans (hg l.1 l.2))
    (ideal_comp_le hid (Sum.inr ∘ Sum.inl))
  have hcoord (i : Fin 10) : b' (.inl (i, B.j)) = BP.emb (g' i) B.j := (congrFun hg' (i, B.j)).symm
  have hI (i₁ i₂ i₃ i₄ : Fin 10) (h : BP.Gen F ![ρ i₁, ρ i₂, ρ i₃, ρ i₄])
      (h' : ((g i₁, g i₂), (g i₃, g i₄)) ∈ F.I) : ((g' i₁, g' i₂), (g' i₃, g' i₄)) ∈ F.I := by
    refine hinc ![i₁, i₂, i₃, i₄] ?_ h'
    have h₇ : ρ ∘ ![i₁, i₂, i₃, i₄] = ![ρ i₁, ρ i₂, ρ i₃, ρ i₄] := by
      funext j
      fin_cases j <;> rfl
    rwa [h₇]
  have hI₁ := hI 0 1 4 5 B.gen C.mem_w
  have hI₂ := hI 0 2 6 7 h₅ hy₅I
  have hI₃ := hI 0 3 8 9 h₆ hy₆I
  rw [hc 4 hb₁, hc 5 hb₂] at hI₁
  rw [hc 6 ht₅, hc 7 ht₅'] at hI₂
  rw [hc 8 ht₆, hc 9 ht₆'] at hI₃
  -- the relations between the coordinates
  have h₇ := hid (show MvPolynomial.X (.inr (.inl (3, B.j))) - MvPolynomial.X (.inr (.inl (1, B.j)))
      - MvPolynomial.X (.inl ()) ∈ ideal E' (Sum.elim (fun _ : Unit => u) b) by
        rw [mem_ideal]
        simp only [map_sub, MvPolynomial.aeval_X]
        exact sub_self _)
  have h₈ := hid (show MvPolynomial.X (.inr (.inl (2, B.j))) - MvPolynomial.X (.inr (.inl (1, B.j)))
      - MvPolynomial.X (.inr (.inr ())) * MvPolynomial.X (.inl ()) ∈
        ideal E' (Sum.elim (fun _ : Unit => u) b) by
          rw [mem_ideal]
          simp only [map_sub, map_mul, MvPolynomial.aeval_X]
          change BP.emb y₅ B.j - BP.emb C.w B.j - (BP.emb y₅ B.j - BP.emb C.w B.j) / u * u = 0
          rw [div_mul_cancel₀ _ hne, sub_self])
  rw [mem_ideal] at h₇ h₈
  simp only [map_sub, map_mul, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr] at h₇ h₈
  rw [hcoord, hcoord] at h₇ h₈
  exact ⟨g' 0, g' 1, g' 2, g' 3, hnear 0, hnear 1, hnear 2, hnear 3, hI₁, hI₂, hI₃,
    sub_eq_zero.1 h₇, b' (.inr ()), (hb' (.inr ())).trans hquot, sub_eq_zero.1 h₈⟩

/-- **The label of a product with a scalar.** Let `ω`, `l * ω`, `ζ` and `l * ζ` be infinitely near
to zero over `Eb`, and let `ζ` be transcendental over `Eb`, `l` and `ω`. Then the label of `l * ζ`
is algebraic in `M` over the label of `ζ`, the labels of `ω` and `l * ω`, and the elements `p`, `q`,
`b₁`, `b₂`. -/
theorem label_mul_mem [IsAlgClosed E'] (C : B.Chart E') (hE : B.Eb ≤ E') (hE' : #E' < κ)
    {l ω ζ : K} (hω : Near B.Eb ω 0) (hlω : Near B.Eb (l * ω) 0) (hζ : Near B.Eb ζ 0)
    (hlζ : Near B.Eb (l * ζ) 0) (hlE : l ∈ E') (hωE : ω ∈ E') (hζE : ζ ∈ E') (hω₀ : ω ≠ 0)
    (hl₀ : l ≠ 0) (hind : ζ ∉ B.adj {l, ω}) {t₅ t₅' t₆ t₆' t₂ t₂' t₇ t₇' : M}
    (h₅ : B.IsLabel C.c (l * ω) t₅ t₅') (h₆ : B.IsLabel C.c ω t₆ t₆')
    (h₂ : B.IsLabel C.c ζ t₂ t₂') (h₇ : B.IsLabel C.c (l * ζ) t₇ t₇') :
    t₇ ∈ L'.acl M (insert t₂ {B.p, B.q, B.b₁, B.b₂, t₅, t₅', t₆, t₆'}) := by
  have hPE := B.EP_le_Eb.trans hE
  have hEE := B.E_le_EP.trans hPE
  have htop := coarse_ne_top BP.isMonster.isSaturated BP.aleph0_lt.le hE'
  have hp : B.p ∈ BP.pts E' := fun l => hPE (B.p_mem_EP l)
  have hq : B.q ∈ BP.pts E' := fun l => hPE (B.q_mem_EP l)
  have hb₁ : B.b₁ ∈ BP.pts E' := fun l => hE (B.b₁_mem_Eb l)
  have hb₂ : B.b₂ ∈ BP.pts E' := fun l => hE (B.b₂_mem_Eb l)
  have hcE := hE C.c_mem
  have hlωE := E'.mul_mem hlE hωE
  have hlζE := E'.mul_mem hlE hζE
  obtain ⟨ht₂, ht₂'⟩ := h₂.mem_pts C.c_mem C.c_notMem hζ hE hζE
  obtain ⟨ht₅, ht₅'⟩ := h₅.mem_pts C.c_mem C.c_notMem hlω hE hlωE
  obtain ⟨ht₆, ht₆'⟩ := h₆.mem_pts C.c_mem C.c_notMem hω hE hωE
  obtain ⟨ht₇, ht₇'⟩ := h₇.mem_pts C.c_mem C.c_notMem hlζ hE hlζE
  have hx := C.near_x
  have hw := C.near_w
  have hr₀ := NearM.refl (BP := BP) (E' := E')
  -- the values at `x` of the curves with the labels of `l * ω` and `ω`
  obtain ⟨y₅, hy₅, hy₅I⟩ := h₅.gen.exists_near_y hEE hp hq ht₅ ht₅' htop hx (hr₀ _) (hr₀ _)
  obtain ⟨y₆, hy₆, hy₆I⟩ := h₆.gen.exists_near_y hEE hp hq ht₆ ht₆' htop hx (hr₀ _) (hr₀ _)
  have hv₅ : Near E' (C.val y₅ - C.val C.w) (l * ω) := by
    have h := (C.near_val hE h₅ hlω ht₅ hy₅ hy₅I).sub C.near_c
    rwa [add_sub_cancel_left] at h
  have hv₆ : Near E' (C.val y₆ - C.val C.w) ω := by
    have h := (C.near_val hE h₆ hω ht₆ hy₆ hy₆I).sub C.near_c
    rwa [add_sub_cancel_left] at h
  have hωn := not_near_zero hωE hω₀
  have hv₆₀ : C.val y₆ - C.val C.w ≠ 0 := ne_zero_of_not_near (hv₆.not_near_zero hωn)
  have hh := C.h_ne
  have hsub (m : M) : BP.emb m B.j - BP.emb C.w B.j = C.h * (C.val m - C.val C.w) := by
    rw [Chart.val, Chart.val]
    field_simp
    ring
  have hne : BP.emb y₆ B.j - BP.emb C.w B.j ≠ 0 := by
    rw [hsub]
    exact mul_ne_zero hh hv₆₀
  have hquot : Near E' ((BP.emb y₅ B.j - BP.emb C.w B.j) / (BP.emb y₆ B.j - BP.emb C.w B.j))
      l := by
    have h := hv₅.div hv₆ (mem_coarse_of_mem hlωE) hωn
    rwa [mul_div_cancel_right₀ _ hω₀, ← mul_div_mul_left _ _ hh, ← hsub, ← hsub] at h
  -- the second point
  have hζ₀ : ζ ≠ 0 := by
    rintro rfl
    exact hind (B.adj {l, ω}).zero_mem
  obtain ⟨x', w', y₅', y₆', hx', hw', hy₅', hy₆', hw'I, hy₅'I, hy₆'I, hd₆, σ, hσ, hd₅⟩ :=
    C.exists_second_point hE hE' h₅.gen h₆.gen ht₅ ht₅' ht₆ ht₆' hy₅ hy₆ hy₅I hy₆I hne hlE hquot
      (E'.div_mem hζE hωE) (div_ne_zero hζ₀ hω₀)
  -- the elements `y` and `m` with approximately proportional differences to the value `w`
  obtain ⟨r₂, hr₂, hr₂I⟩ := B.gen.exists_near_fst hEE hp hq hb₁ hb₂ htop (hr₀ _) hw (hr₀ _)
  obtain ⟨l₁, hl₁, hl₁I⟩ := B.gen.exists_near_snd hEE hp hq hb₁ hb₂ htop (hr₀ _) hw' hr₂
  obtain ⟨r₁, hr₁, hr₁I⟩ := B.gen.exists_near_fst hEE hp hq hb₁ hb₂ htop (hr₀ _) hy₆' hl₁
  obtain ⟨y, hy, hyI⟩ := B.gen.exists_near_y hEE hp hq hb₁ hb₂ htop (hr₀ _) hr₁ (hr₀ _)
  obtain ⟨r₃, hr₃, hr₃I⟩ := B.gen.exists_near_fst hEE hp hq hb₁ hb₂ htop (hr₀ _) hy₅' hl₁
  obtain ⟨m, hm, hmI⟩ := B.gen.exists_near_y hEE hp hq hb₁ hb₂ htop (hr₀ _) hr₃ (hr₀ _)
  obtain ⟨θ, hθ, hθy⟩ := exists_sub_eq hE hy hw hy₆' hw' hr₁ hr₂ hl₁ (hr₀ _) hyI hr₂I hl₁I hr₁I
  obtain ⟨θ', hθ', hθm⟩ := exists_sub_eq hE hm hw hy₅' hw' hr₃ hr₂ hl₁ (hr₀ _) hmI hr₂I hl₁I hr₃I
  have h1 : ¬ Near E' (1 : K) 0 := not_near_zero E'.one_mem one_ne_zero
  have h1' : (1 : K) ∈ coarse E' := one_mem _
  have hθ₀ : θ ≠ 0 := ne_zero_of_not_near (hθ.not_near_zero h1)
  have hθ₀' : θ' ≠ 0 := ne_zero_of_not_near (hθ'.not_near_zero h1)
  have hvy : Near E' (C.val y) (C.c + ζ) := by
    have h₈ : C.val y = C.val C.w + ζ / ω * (C.val y₆ - C.val C.w) / θ := by
      rw [hθy, hsub, hsub] at hd₆
      have h₉ : C.h * (θ * (C.val y - C.val C.w)) =
          C.h * (ζ / ω * (C.val y₆ - C.val C.w)) := by linear_combination hd₆
      have h₁₀ := mul_left_cancel₀ hh h₉
      rw [eq_comm, ← h₁₀, mul_div_cancel_left₀ _ hθ₀]
      ring
    have h₉ := C.near_c.add ((((Near.refl (ζ / ω)).mul hv₆
      (mem_coarse_of_mem (E'.div_mem hζE hωE)) (mem_coarse_of_mem hωE))).div hθ
        (mem_coarse_of_mem (E'.mul_mem (E'.div_mem hζE hωE) hωE)) h1)
    rw [div_mul_cancel₀ _ hω₀, div_one] at h₉
    rw [h₈]
    exact h₉
  have hvm : Near E' (C.val m) (C.c + l * ζ) := by
    have h₈ : C.val m = C.val C.w + σ * (ζ / ω * (C.val y₆ - C.val C.w)) / θ' := by
      rw [hθm, hsub, hsub] at hd₅
      have h₉ : C.h * (θ' * (C.val m - C.val C.w)) =
          C.h * (σ * (ζ / ω * (C.val y₆ - C.val C.w))) := by linear_combination hd₅
      have h₁₀ := mul_left_cancel₀ hh h₉
      rw [eq_comm, ← h₁₀, mul_div_cancel_left₀ _ hθ₀']
      ring
    have h₉ := C.near_c.add ((hσ.mul ((Near.refl (ζ / ω)).mul hv₆
      (mem_coarse_of_mem (E'.div_mem hζE hωE)) (mem_coarse_of_mem hωE)) (mem_coarse_of_mem hlE)
        (mem_coarse_of_mem (E'.mul_mem (E'.div_mem hζE hωE) hωE))).div hθ'
          (mem_coarse_of_mem (E'.mul_mem hlE (E'.mul_mem (E'.div_mem hζE hωE) hωE))) h1)
    rw [div_mul_cancel₀ _ hω₀, div_one] at h₉
    rw [h₈]
    exact h₉
  obtain ⟨s₂, s₂', hs₂, hs₂', hs₂I, hs₂P⟩ := C.exists_param hE hE' h₂ hζ hζE hy hvy
  obtain ⟨s₇, s₇', hs₇, hs₇', hs₇I, hs₇P⟩ := C.exists_param hE hE' h₇ hlζ hlζE hm hvm
  -- the parameters
  set A : Set M := {B.p, B.q, B.b₁, B.b₂, t₅, t₅', t₆, t₆'} with hA
  set E₀ : Subfield K := fclSubfield K (BP.E ∪ BP.crds A) with hE₀
  have h₀ : BP.E ≤ E₀ := subset_union_left.trans ((fcl K).le_closure _)
  have hAE₀ {a : M} (ha : a ∈ A) : a ∈ BP.pts E₀ := mem_pts_fclSubfield ha
  have hEb : B.Eb ≤ B.adj {l, ω} := subset_union_left.trans ((fcl K).le_closure _)
  have hadj : ({l, ω} : Set K) ⊆ B.adj {l, ω} := subset_union_right.trans ((fcl K).le_closure _)
  have hlA : l ∈ B.adj {l, ω} := hadj (by simp)
  have hωA : ω ∈ B.adj {l, ω} := hadj (by simp)
  have hE₀A : E₀ ≤ B.adj {l, ω} := by
    have h₈ := h₅.mem_pts C.c_mem C.c_notMem hlω hEb ((B.adj {l, ω}).mul_mem hlA hωA)
    have h₉ := h₆.mem_pts C.c_mem C.c_notMem hω hEb hωA
    change fcl K (BP.E ∪ BP.crds A) ⊆ B.adj {l, ω}
    rw [← fcl_eq_self (B.adj {l, ω})]
    refine (fcl K).monotone (union_subset ((B.E_le_EP.trans B.EP_le_Eb).trans hEb)
      (crds_subset_iff.2 ?_))
    rintro a (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [fun l => hEb (B.EP_le_Eb (B.p_mem_EP l)), fun l => hEb (B.EP_le_Eb (B.q_mem_EP l)),
      fun l => hEb (B.b₁_mem_Eb l), fun l => hEb (B.b₂_mem_Eb l), h₈.1, h₈.2, h₉.1, h₉.2]
  have hE₀E : E₀ ≤ E' := by
    refine hE₀A.trans ?_
    change fcl K (B.Eb ∪ {l, ω}) ⊆ E'
    rw [← fcl_eq_self E']
    refine (fcl K).monotone (union_subset hE ?_)
    rintro z (rfl | rfl) <;> assumption
  -- the labels of `ζ` and `l * ζ` are not algebraic over the parameters
  have hlabel {z : K} {t t' : M} (hz : Near B.Eb z 0) (h : B.IsLabel C.c z t t')
      (hzA : z ∉ B.adj {l, ω}) : t ∉ BP.pts E₀ := fun ht => by
    have h₈ : C.c + z ∈ B.adj {l, ω} := by
      have h₉ := (fcl K).monotone (union_subset (B.EP_le_Eb.trans hEb)
        (Subset.trans (crds_subset_iff.2 (singleton_subset_iff.2 ht)) hE₀A)) (h.add_mem C.c_mem hz)
      rwa [fcl_eq_self] at h₉
    refine hzA ?_
    have h₉ := (B.adj {l, ω}).sub_mem h₈ (hEb C.c_mem)
    rwa [add_sub_cancel_left] at h₉
  have ht₂₀ := hlabel hζ h₂ hind
  have ht₇₀ := hlabel hlζ h₇ fun h => hind (by
    have h₈ := (B.adj {l, ω}).div_mem h hlA
    rwa [mul_div_cancel_left₀ _ hl₀] at h₈)
  have hpA : B.p ∈ A := by simp [hA]
  have hqA : B.q ∈ A := by simp [hA]
  have hb₁A : B.b₁ ∈ A := by simp [hA]
  have hb₂A : B.b₂ ∈ A := by simp [hA]
  have ht₅A : t₅ ∈ A := by simp [hA]
  have ht₅A' : t₅' ∈ A := by simp [hA]
  have ht₆A : t₆ ∈ A := by simp [hA]
  have ht₆A' : t₆' ∈ A := by simp [hA]
  have hxp : C.x ≠ B.p := fun h => C.x_notMem (h ▸ hp)
  have hrk₂ := two_le_rk_of_near h₀ hE₀E ht₂ ht₂₀ hs₂ (hAE₀ hpA) hx hxp
  have hrk₇ := two_le_rk_of_near h₀ hE₀E ht₇ ht₇₀ hs₇ (hAE₀ hpA) hx hxp
  have hrky := two_le_rk_of_mem h₀ (hAE₀ hpA) (hAE₀ hqA) hs₂P hs₂I hrk₂
  have hrkm := two_le_rk_of_mem h₀ (hAE₀ hpA) (hAE₀ hqA) hs₇P hs₇I hrk₇
  refine mem_acl_of_calculation (A := A) (toFinite _) hpA hqA
    (J := product F B.p B.b₁ B.b₂ t₆ t₆' t₅ t₅')
    (isDefinableSetOver_product BP.sm hpA hb₁A hb₂A ht₆A ht₆A' ht₅A ht₅A')
    (fun x y m h => mem_acl_of_mem_product hpA hb₁A hb₂A ht₆A ht₆A' ht₅A ht₅A' h)
    h₂.gen h₇.gen hE₀E ht₂ ht₂' ht₇ ht₇'
    (ρ := ![B.p, B.q, B.q, B.q, B.q, B.b₁, B.b₁, B.b₁, B.b₂, B.b₁, B.b₂, t₅, t₅', t₆, t₆'])
    (g := ![x', C.w, w', y₅', y₆', r₁, r₃, r₂, l₁, B.b₁, B.b₂, t₅, t₅', t₆, t₆']) ?_ ?_ ?_ hx hy hm
    hs₂ hs₂' hs₇ hs₇' hs₂I hs₂P hs₇I hs₇P hrk₂ ?_ ?_
  · have hA' {a : M} (ha : a ∈ A) : a ∈ A ∪ {t₂, t₂', t₇, t₇'} := .inl ha
    exact forall_vecCons (P := (· ∈ A ∪ {t₂, t₂', t₇, t₇'})) (hA' hpA) <|
      forall_vecCons (hA' hqA) <| forall_vecCons (hA' hqA) <| forall_vecCons (hA' hqA) <|
      forall_vecCons (hA' hqA) <| forall_vecCons (hA' hb₁A) <| forall_vecCons (hA' hb₁A) <|
      forall_vecCons (hA' hb₁A) <| forall_vecCons (hA' hb₂A) <| forall_vecCons (hA' hb₁A) <|
      forall_vecCons (hA' hb₂A) <| forall_vecCons (hA' ht₅A) <| forall_vecCons (hA' ht₅A') <|
      forall_vecCons (hA' ht₆A) <| forall_vecCons (hA' ht₆A') fun i => i.elim0
  · have hp₁ : 1 ≤ (fcl K).rk BP.E (BP.crds {B.p}) := B.gen.one_le_rk 0
    have hq₁ : 1 ≤ (fcl K).rk BP.E (BP.crds {B.q}) := B.gen.one_le_rk 1
    have hb₁₁ : 1 ≤ (fcl K).rk BP.E (BP.crds {B.b₁}) := B.gen.one_le_rk 2
    have hb₂₁ : 1 ≤ (fcl K).rk BP.E (BP.crds {B.b₂}) := B.gen.one_le_rk 3
    have h₅₁ : 1 ≤ (fcl K).rk BP.E (BP.crds {t₅}) := h₅.gen.one_le_rk 2
    have h₅₂ : 1 ≤ (fcl K).rk BP.E (BP.crds {t₅'}) := h₅.gen.one_le_rk 3
    have h₆₁ : 1 ≤ (fcl K).rk BP.E (BP.crds {t₆}) := h₆.gen.one_le_rk 2
    have h₆₂ : 1 ≤ (fcl K).rk BP.E (BP.crds {t₆'}) := h₆.gen.one_le_rk 3
    have cons {m : ℕ} {a : M} {f : Fin m → M} (h : 1 ≤ (fcl K).rk BP.E (BP.crds {a}))
        (h' : ∀ i, 1 ≤ (fcl K).rk BP.E (BP.crds {f i})) (i : Fin (m + 1)) :
        1 ≤ (fcl K).rk BP.E (BP.crds {Matrix.vecCons a f i}) :=
      forall_vecCons (P := fun m => 1 ≤ (fcl K).rk BP.E (BP.crds {m})) h h' i
    exact cons hp₁ <| cons hq₁ <| cons hq₁ <| cons hq₁ <| cons hq₁ <| cons hb₁₁ <| cons hb₁₁ <|
      cons hb₁₁ <| cons hb₂₁ <| cons hb₁₁ <| cons hb₂₁ <| cons h₅₁ <| cons h₅₂ <| cons h₆₁ <|
      cons h₆₂ fun i => i.elim0
  · exact forall_vecCons₂ (R := BP.NearM E') hx' <| forall_vecCons₂ hw <| forall_vecCons₂ hw' <|
      forall_vecCons₂ hy₅' <| forall_vecCons₂ hy₆' <| forall_vecCons₂ hr₁ <| forall_vecCons₂ hr₃ <|
      forall_vecCons₂ hr₂ <| forall_vecCons₂ hl₁ <| forall_vecCons₂ (hr₀ _) <|
      forall_vecCons₂ (hr₀ _) <| forall_vecCons₂ (hr₀ _) <| forall_vecCons₂ (hr₀ _) <|
      forall_vecCons₂ (hr₀ _) <| forall_vecCons₂ (hr₀ _) fun i => i.elim0
  · exact fun h => ht₂₀ (mem_pts_of_mem_acl h₀ (fun a ha => hAE₀ ha) h)
  · intro E'' τ g' hac hE'' hA'' hc hp' hq' hT hR
    have hc₉ : g' 9 = B.b₁ := hc 9 (hAE₀ hb₁A)
    have hc₁₀ : g' 10 = B.b₂ := hc 10 (hAE₀ hb₂A)
    have hc₁₁ : g' 11 = t₅ := hc 11 (hAE₀ ht₅A)
    have hc₁₂ : g' 12 = t₅' := hc 12 (hAE₀ ht₅A')
    have hc₁₃ : g' 13 = t₆ := hc 13 (hAE₀ ht₆A)
    have hc₁₄ : g' 14 = t₆' := hc 14 (hAE₀ ht₆A')
    have hT₁ := hT (.inl 0) (.inr 1) (.inr 9) (.inr 10) B.gen C.mem_w
    have hT₂ := hT (.inr 0) (.inr 2) (.inr 9) (.inr 10) B.gen hw'I
    have hT₃ := hT (.inr 0) (.inr 3) (.inr 11) (.inr 12) h₅.gen hy₅'I
    have hT₄ := hT (.inr 0) (.inr 4) (.inr 13) (.inr 14) h₆.gen hy₆'I
    have hT₅ := hT (.inl 7) (.inr 1) (.inr 7) (.inr 10) B.gen hr₂I
    have hT₆ := hT (.inl 7) (.inr 2) (.inr 7) (.inr 8) B.gen hl₁I
    have hT₇ := hT (.inl 7) (.inl 1) (.inr 5) (.inr 10) B.gen hyI
    have hT₈ := hT (.inl 7) (.inr 4) (.inr 5) (.inr 8) B.gen hr₁I
    have hT₉ := hT (.inl 7) (.inl 2) (.inr 6) (.inr 10) B.gen hmI
    have hT₁₀ := hT (.inl 7) (.inr 3) (.inr 6) (.inr 8) B.gen hr₃I
    simp only [Sum.elim_inl, Sum.elim_inr, hc₉, hc₁₀] at hT₁ hT₂
    simp only [Sum.elim_inr, hc₁₁, hc₁₂] at hT₃
    simp only [Sum.elim_inr, hc₁₃, hc₁₄] at hT₄
    simp only [Sum.elim_inl, Sum.elim_inr, hc₁₀, hp'] at hT₅ hT₆ hT₇ hT₈ hT₉ hT₁₀
    -- the pairs `(τ 0, τ 1)` and `(τ 0, τ 2)` are independent in `M`
    have hind' {t : M} (h : 2 ≤ (fcl K).rk E'' (BP.crds {τ 0, t})) :
        2 ≤ (L'.acl M).rk A {τ 0, t} := by
      have h₈ := h.trans (rk_crds_le hE'' hA'' (toFinite _))
      rwa [dim_eq_one, one_mul] at h₈
    have hsmall (t : M) : L'.acl M (A ∪ {τ 0, t}) ≠ Set.univ :=
      BP.acl_ne_univ _ ((toFinite _).mk_lt_aleph0.trans BP.aleph0_lt)
    exact ⟨⟨g' 0, ⟨g' 1, g' 2, g' 4, g' 5, g' 7, g' 8, hT₁, hT₂, hT₄, hT₅, hT₆, hT₇, hT₈⟩,
      ⟨g' 1, g' 2, g' 3, g' 6, g' 7, g' 8, hT₁, hT₂, hT₃, hT₅, hT₆, hT₉, hT₁₀⟩⟩,
      finite_transport BP.sm hpA hb₁A hb₂A ht₆A ht₆A' (hsmall _)
        (hind' (hrky.trans (hR (.inl 0) (.inl 1)))),
      finite_transport BP.sm hpA hb₁A hb₂A ht₅A ht₅A' (hsmall _)
        (hind' (hrkm.trans (hR (.inl 0) (.inl 2))))⟩

end Flag

end BigPair

end P0021
