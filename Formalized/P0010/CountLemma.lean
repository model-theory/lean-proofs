module

public import Formalized.Common.Generic.StrictDeriv
public import Formalized.Common.Trichotomy.ExcellentRelations
public import Formalized.P0010.BigPair
import Formalized.Common.SortOver
import Formalized.Common.Trichotomy.Pairs
import Formalized.Common.Trichotomy.StronglyMinimal
import Formalized.P0010.CountLemmaAux

/-!
# The counting lemma

Let `M` be a strongly minimal structure whose elements are points of `K^d` (`P0010.BigPair`), and
let `X` be a subset of `M × M × M` that is definable in `M` over a small set `A`. Suppose that `X`
consists of points `(x₀, x₁, x₂)` such that `x₁` and `x₂` are algebraic over each other together
with `x₀` and `A`. If a point `(p, x₁, x₂)` belongs to `X`, then `x₂` is algebraic over `A`, `p` and
`x₁`. The counting lemma `P0010.BigPair.mem_acl_of_count` says that the same is true if
`(p, x₁, x₂)` is only a limit of points of `X`, under the following conditions: `p` belongs to `A`,
the pairs `(p, x₁)` and `(p, x₂)` are generic, `x₁` is not algebraic over `A`, and in every
neighbourhood of `(p, x₁, x₂)` there are points `y` of `X` such that `(y₀, y₁)` is generic over any
given small set.

## The proof

Suppose that `x₂` is not algebraic over `A` and `x₁`. Choose two curves `C_{u₁}` and `C_{u₂}` of an
excellent family such that `(p, x₁) ∈ C_{u₁}` and `(p, x₂) ∈ C_{u₂}`, as generic as possible. A
computation of ranks (`ExcellentFamily.rk_eq_two`) shows that the pair `u = (u₁, u₂)` of parameters
has rank four over `A`. Let `X_u` be the set of all points `y ∈ X` with `(y₀, y₁) ∈ C_{u₁}` and
`(y₀, y₂) ∈ C_{u₂}`. For all `u` of rank four the set `X_u` is finite and has the same number of
elements, because all tuples of rank four over `A` belong to the same sets that are definable over
`A`.

The points of `X_u` are generic, and they are zeros of a definable map with an invertible derivative
that depends on the parameter `u`. So they persist if `u` is replaced by a parameter `u'` near `u`
(`CoordSpace.HasSD.exists_zero`). The point `(p, x₁, x₂)` is not one of them, because `p ∈ A`. Now
choose a point `y ∈ X` very near `(p, x₁, x₂)` and a parameter `u'` near `u` of rank four such that
`y ∈ X_{u'}`. Then `X_{u'}` has at least one element more than `X_u`: a contradiction.
-/

@[expose] public section

open Set Filter Topology Cardinal FirstOrder FirstOrder.Language CoordSpace Trichotomy
open ClosureOperator (mem_closure_trans)

universe u v u' v' w

namespace P0010

variable {L : Language.{u, v}} {K : Type w} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [OrderTopology K] [L.IsOrdered] [L.Structure K] [L.OrderedStructure K]
  [L.IsOMinimal K] [DefinableField L K] {κ : Cardinal.{w}}
  {L' : Language.{u', v'}} {M : Type w} [L'.Structure M] {d : ℕ}

namespace BigPair

variable {BP : BigPair L K κ L' M d} {A B : Set M}

/-! ### The points on two curves persist -/

/-- Let `(x, y)` be a point on the curve with the parameter `s` such that `(x, s)` is generic. Then
the curves with parameters near `s` are near this point the graphs of a function `g (·, s)`, where
`g` is definable without parameters and strictly differentiable at `(x, s)`. -/
theorem exists_curve_function (E : ExcellentFamily L' M) {x y s₁ s₂ : M}
    (h : ((x, y), (s₁, s₂)) ∈ E.I)
    (hgen : IsGen L (∅ : Set K) (BP.emb x, (BP.emb s₁, BP.emb s₂))) :
    ∃ (g : (Fin d → K) × ((Fin d → K) × (Fin d → K)) → Fin d → K)
      (G : Matrix (Idx K (Fin d → K)) (Idx K ((Fin d → K) × ((Fin d → K) × (Fin d → K)))) K),
      L.DefinableOver (∅ : Set K) g ∧ g (BP.emb x, (BP.emb s₁, BP.emb s₂)) = BP.emb y ∧
      HasSD g G (BP.emb x, (BP.emb s₁, BP.emb s₂)) ∧
      ∀ᶠ z in 𝓝 (BP.emb x, (BP.emb s₁, BP.emb s₂)), ∃ x y s₁ s₂ : M, z.1 = BP.emb x ∧
        g z = BP.emb y ∧ z.2.1 = BP.emb s₁ ∧ z.2.2 = BP.emb s₂ ∧ ((x, y), (s₁, s₂)) ∈ E.I := by
  refine exists_branch BP.big (BP.big.mk_lt_of_finite finite_empty) hgen
    (crd_subset_of_mem_acl ?_ (E.y_mem_acl h))
    (P := fun z y => ∃ x y' s₁ s₂ : M, z.1 = BP.emb x ∧ y = BP.emb y' ∧ z.2.1 = BP.emb s₁ ∧
      z.2.2 = BP.emb s₂ ∧ ((x, y'), (s₁, s₂)) ∈ E.I) ?_ ⟨x, y, s₁, s₂, rfl, rfl, rfl, rfl, h⟩
  · rw [crds_insert, crds_insert, crds_singleton, crd_prodMk, crd_prodMk, empty_union]
    exact (L.dcl K).le_closure _
  · exact definableOver_mem_I E (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

/-- Let `w` be a point of `X` on the two curves with the parameters `u.1` and `u.2`. Under
conditions which say that `w` and `u` are sufficiently generic, for all parameters near `u` there is
a point of `X` near `w` on the two curves with these parameters. -/
theorem eventually_exists_mem_meet (E : ExcellentFamily L' M) (hB : #(BP.crds B) < κ) (hAB : A ⊆ B)
    {X : Set (M × (M × M))} (hXA : L'.IsDefinableSetOver A X)
    (hX : ∀ y₀ y₁ y₂, (y₀, (y₁, y₂)) ∈ X →
      y₂ ∈ L'.acl M (A ∪ {y₀, y₁}) ∧ y₁ ∈ L'.acl M (A ∪ {y₀, y₂}))
    {u₁ u₂ v₁ v₂ w₀ w₁ w₂ : M} (hw : (w₀, (w₁, w₂)) ∈ E.meet X ((u₁, v₁), (u₂, v₂)))
    (hgen : IsGen L (BP.crds B) (BP.emb u₁, BP.emb u₂))
    (h₁ : u₁ ∈ L'.acl M (B ∪ {w₀, w₁})) (h₂ : u₂ ∈ L'.acl M (B ∪ {w₀, w₂}))
    (h₃ : v₁ ∈ L'.acl M (B ∪ {u₁})) (h₄ : v₂ ∈ L'.acl M (B ∪ {u₂}))
    (h₅ : w₀ ∈ L'.acl M (B ∪ {u₁, u₂}))
    (h₆ : IsGen L (∅ : Set K) (BP.emb u₁, BP.emb v₁))
    (h₇ : IsGen L (∅ : Set K) (BP.emb u₂, BP.emb v₂))
    {W : Set ((Fin d → K) × ((Fin d → K) × (Fin d → K)))}
    (hW : W ∈ 𝓝 (BP.emb w₀, (BP.emb w₁, BP.emb w₂))) :
    ∀ᶠ z in 𝓝 ((BP.emb u₁, BP.emb v₁), (BP.emb u₂, BP.emb v₂)), ∀ u : (M × M) × (M × M),
      ((BP.emb u.1.1, BP.emb u.1.2), (BP.emb u.2.1, BP.emb u.2.2)) = z →
      ∃ y ∈ E.meet X u, (BP.emb y.1, (BP.emb y.2.1, BP.emb y.2.2)) ∈ W := by
  have hK := BP.big
  obtain ⟨hwX, hI₁, hI₂⟩ := hw
  dsimp only at hI₁ hI₂
  have hle := fun S : Set M => (L'.acl M).le_closure S
  have hw₂ : w₂ ∈ L'.acl M (B ∪ {w₀, w₁}) :=
    (L'.acl M).monotone (union_subset_union_left _ hAB) (hX _ _ _ hwX).1
  have hw₁ : w₁ ∈ L'.acl M (B ∪ {w₀, w₂}) :=
    (L'.acl M).monotone (union_subset_union_left _ hAB) (hX _ _ _ hwX).2
  -- the pairs `(w₀, w₁)`, `(w₀, w₂)`, `(w₀, u₁)`, `(w₀, u₂)` are generic over `B`
  have h₈ : IsGen L (BP.crds B) (BP.emb w₀, BP.emb w₁) := by
    refine isGen_pair_of_mem_acl hgen h₁ (mem_closure_trans ?_ h₂)
    rintro x (hx | rfl | rfl)
    exacts [hle _ (.inl hx), hle _ (by simp), hw₂]
  have h₉ : IsGen L (BP.crds B) (BP.emb w₀, BP.emb w₂) :=
    isGen_pair_of_mem_acl h₈ (hle _ (by simp)) hw₁
  have h₁₀ : w₁ ∈ L'.acl M (B ∪ {w₀, u₁}) := by
    refine mem_closure_trans ?_ (E.y_mem_acl hI₁)
    rintro x (rfl | rfl | rfl)
    exacts [hle _ (by simp), hle _ (by simp), (L'.acl M).monotone (by
      rintro x (hx | rfl) <;> simp [*]) h₃]
  have h₁₁ : w₂ ∈ L'.acl M (B ∪ {w₀, u₂}) := by
    refine mem_closure_trans ?_ (E.y_mem_acl hI₂)
    rintro x (rfl | rfl | rfl)
    exacts [hle _ (by simp), hle _ (by simp), (L'.acl M).monotone (by
      rintro x (hx | rfl) <;> simp [*]) h₄]
  have h₁₂ := isGen_prod_comm.1 (isGen_pair_of_mem_acl h₈ (hle _ (by simp)) h₁₀)
  have h₁₃ := isGen_pair_of_mem_acl h₉ (hle _ (by simp)) h₁₁
  -- so `w₀` is generic over each of the two parameters
  have key : ∀ {u v : M}, v ∈ L'.acl M (B ∪ {u}) →
      IsGen L (BP.crds B) (BP.emb u, BP.emb w₀) → IsGen L (∅ : Set K) (BP.emb u, BP.emb v) →
      IsGen L (∅ : Set K) (BP.emb w₀, (BP.emb u, BP.emb v)) := by
    intro u v hv hu huv
    refine isGen_prod_comm.1 (isGen_prod_iff.2 ⟨huv, (isGen_prod_iff.1 hu).2.mono ?_⟩)
    rw [empty_union, crd_prodMk]
    exact union_subset (subset_union_right.trans ((L.dcl K).le_closure _))
      (crd_subset_of_mem_acl_union hv)
  -- the curves near `w` as graphs, and `X` near `w` as a graph
  obtain ⟨g₁, G₁, hg₁, hg₁w, hG₁, hP₁⟩ := exists_curve_function E hI₁ (key h₃ h₁₂ h₆)
  obtain ⟨g₂, G₂, hg₂, hg₂w, hG₂, hP₂⟩ :=
    exists_curve_function E hI₂ (key h₄ (isGen_prod_comm.1 h₁₃) h₇)
  obtain ⟨H, GH, hH, hHw, hGH, hPH⟩ := exists_branch hK hB h₈ (crd_subset_of_mem_acl_pair hw₂)
    (P := fun z y => ∃ y₀ y₁ y₂ : M, z.1 = BP.emb y₀ ∧ z.2 = BP.emb y₁ ∧ y = BP.emb y₂ ∧
      (y₀, (y₁, y₂)) ∈ X)
    (definableOver_mem_triple hXA ((crds_mono hAB).trans ((L.dcl K).le_closure _))
      (by fun_prop) (by fun_prop) (by fun_prop)) ⟨w₀, w₁, w₂, rfl, rfl, rfl, hwX⟩
  -- the derivative of `z ↦ g₂ (z, (u₂, v₂)) - H (z, g₁ (z, (u₁, v₁)))` at `w₀` is invertible
  have hv₂ : crd (BP.emb v₂) ⊆ L.dcl K (BP.crds B ∪ crd (BP.emb u₂)) :=
    crd_subset_of_mem_acl_union h₄
  obtain ⟨k, hk, hku⟩ := exists_definableOver_eq hv₂
  have hB' : #(BP.crds (B ∪ {u₁})) < κ := by
    rw [crds_union, crds_singleton]
    exact hK.mk_union_lt hB (hK.mk_crd_lt _)
  have hBB' : BP.crds B ⊆ L.dcl K (BP.crds (B ∪ {u₁})) :=
    (crds_mono subset_union_left).trans ((L.dcl K).le_closure _)
  have hunit : ∀ D : Matrix (Idx K (Fin d → K)) (Idx K (Fin d → K)) K,
      HasSD (fun z => g₂ (z, (BP.emb u₂, BP.emb v₂)) -
        H (z, g₁ (z, (BP.emb u₁, BP.emb v₁)))) D (BP.emb w₀) → IsUnit D.det := by
    intro D hD
    refine isUnit_det_of_eq hK hB hB' hBB' (a := BP.emb w₀) (r := BP.emb u₂)
      (γ := fun z => g₂ (z.1, (z.2, k z.2)))
      (φ := fun z => H (z, g₁ (z, (BP.emb u₁, BP.emb v₁)))) ?_ h₁₃ ?_ ?_ ?_ ?_ ?_ ?_
      (B := D) (by simpa only [hku] using hD)
    · have hg₂ := hg₂.mono (empty_subset (BP.crds B))
      fun_prop
    · simp only [hku, hg₂w]
      rw [union_assoc, ← crd_prodMk]
      exact crd_subset_of_mem_acl_pair h₂
    · have hH := hH.mono_dcl hBB'
      have hg₁ := hg₁.mono (empty_subset (BP.crds (B ∪ {u₁})))
      have hu₁ := emb_apply_mem_dcl (BP := BP) (hle (B ∪ {u₁}) (.inr rfl))
      have hv₁ := emb_apply_mem_dcl (BP := BP) h₃
      fun_prop (disch := assumption)
    · simp only [hku, hg₂w, hg₁w, hHw]
    · rw [crds_union, crds_singleton]
      exact (isGen_prod_iff.1 h₁₂).2
    · refine crd_subset_of_mem_acl_union (mem_closure_trans ?_ h₂)
      rintro x (hx | rfl | rfl)
      · exact hle _ (by simp [hx])
      · exact hle _ (by simp)
      · refine mem_closure_trans ?_ hw₂
        rintro x (hx | rfl | rfl)
        · exact hle _ (by simp [hx])
        · exact hle _ (by simp)
        · refine (L'.acl M).monotone ?_ h₁₀
          rintro x (hx | rfl | rfl) <;> simp [*]
    · refine crd_subset_of_mem_acl_union ((L'.acl M).monotone ?_ h₅)
      rintro x (hx | rfl | rfl) <;> simp [*]
  -- a point `(z, g₁ (z, u.1), g₂ (z, u.2))` belongs to `X` if `g₂ (z, u.2) = H (z, g₁ (z, u.1))`
  filter_upwards [eventually_exists_eq (hg₁.mono (empty_subset _)) (hg₂.mono (empty_subset _))
    (hH.mono (subset_univ _)) hG₁ hG₂ hg₁w hGH (by rw [hg₂w, hHw]) hunit hP₁ hP₂ hPH
    (by rw [hg₂w]; exact hW)] with u hu u' hu'
  subst hu'
  obtain ⟨z, ⟨x, y, s₁, s₂, hx, hy, hs₁, hs₂, hI⟩, ⟨x', y', s₁', s₂', hx', hy', hs₁', hs₂', hI'⟩,
    ⟨y₀, y₁, y₂, hy₀, hy₁, hy₂, hyX⟩, hzW, hz⟩ := hu
  dsimp only at hx hs₁ hs₂ hx' hs₁' hs₂' hy₀ hy₁
  obtain rfl : y₀ = x := BP.injective (hy₀.symm.trans hx)
  obtain rfl : y₀ = x' := BP.injective (hy₀.symm.trans hx')
  obtain rfl : y₁ = y := BP.injective (hy₁.symm.trans hy)
  obtain rfl : y₂ = y' := BP.injective (hy₂.symm.trans (hz.symm.trans hy'))
  obtain rfl := BP.injective hs₁
  obtain rfl := BP.injective hs₂
  obtain rfl := BP.injective hs₁'
  obtain rfl := BP.injective hs₂'
  refine ⟨(y₀, (y₁, y₂)), ⟨hyX, hI, hI'⟩, ?_⟩
  rwa [← hy₀, ← hy₁, ← hy']

end BigPair

/-! ### The counting lemma -/

/-- **The counting lemma.** Let `E` be an excellent family in `M`, let `A` be a small subset of `M`
with `p ∈ A`, and let `X` be a set of triples that is definable over `A` in `M` such that for
`(y₀, y₁, y₂) ∈ X` each of `y₁` and `y₂` is algebraic over `A`, `y₀` and the other one. Suppose that
every neighbourhood of the point `(p, x₁, x₂)` contains, for every small set `D`, a point
`(y₀, y₁, y₂) ∈ X` such that `(y₀, y₁)` is generic over `D`, that `(p, x₁)` and `(p, x₂)` are
generic, and that `x₁` is not algebraic over `A`. Then `x₂` is algebraic over `A` and `x₁`. -/
theorem BigPair.mem_acl_of_count (BP : BigPair L K κ L' M d) (E : ExcellentFamily L' M) {A : Set M}
    (hA : #A < κ) {p x₁ x₂ : M} (hp : p ∈ A) {X : Set (M × (M × M))}
    (hX : L'.IsDefinableSetOver A X)
    (h₁ : ∀ y₀ y₁ y₂, (y₀, (y₁, y₂)) ∈ X →
      y₂ ∈ L'.acl M (A ∪ {y₀, y₁}) ∧ y₁ ∈ L'.acl M (A ∪ {y₀, y₂}))
    (h₂ : ∀ D : Set K, #D < κ → ∀ U ∈ 𝓝 (BP.emb p, (BP.emb x₁, BP.emb x₂)),
      ∃ y₀ y₁ y₂, (y₀, (y₁, y₂)) ∈ X ∧ (BP.emb y₀, (BP.emb y₁, BP.emb y₂)) ∈ U ∧
        IsGen L D (BP.emb y₀, BP.emb y₁))
    (h₃ : IsGen L (∅ : Set K) (BP.emb p, BP.emb x₁) ∧ IsGen L (∅ : Set K) (BP.emb p, BP.emb x₂))
    (h₄ : x₁ ∉ L'.acl M A) : x₂ ∈ L'.acl M (insert x₁ A) := by
  by_contra h₅
  have hK := BP.big
  have hM := BP.sm
  have hc := hM.isPregeometry_acl
  have hle := fun S : Set M => (L'.acl M).le_closure S
  have hsmall : ∀ F : Set M, F.Finite → #(A ∪ F : Set M) < κ := fun F hF =>
    (mk_union_le _ _).trans_lt
      (add_lt_of_lt hK.aleph0_lt.le hA (hF.mk_lt_aleph0.trans hK.aleph0_lt))
  have hA' : ∀ F : Set M, F.Finite → L'.acl M (A ∪ F) ≠ Set.univ := fun F hF =>
    BP.acl_ne_univ (hsmall F hF)
  -- two generic elements `u₁`, `u₂`, and curves with parameters `(u₁, v₁)`, `(u₂, v₂)` that contain
  -- `(p, x₁)` and `(p, x₂)`
  set B : Set M := A ∪ {x₁, x₂} with hBdef
  have hpB : p ∈ B := .inl hp
  have hx₁B : x₁ ∈ B := .inr (.inl rfl)
  have hx₂B : x₂ ∈ B := .inr (.inr rfl)
  have hB : #(BP.crds B) < κ := BP.mk_crds_lt (hsmall _ (toFinite _))
  obtain ⟨u₁, -, hu₁⟩ := BP.exists_isGen hB isOpen_univ
    (by simpa using BP.interior_nonempty)
  obtain ⟨u₂, -, hu₂⟩ := BP.exists_isGen (hK.mk_union_lt hB (hK.mk_crd_lt (BP.emb u₁)))
    isOpen_univ (by simpa using BP.interior_nonempty)
  have hgen : IsGen L (BP.crds B) (BP.emb u₁, BP.emb u₂) := isGen_prod_iff.2 ⟨hu₁, hu₂⟩
  have hu₂' : IsGen L (BP.crds B) (BP.emb u₂) := hu₂.mono
    (subset_union_left.trans ((L.dcl K).le_closure _))
  obtain ⟨v₁, hv₁⟩ := exists_param E h₃.1 hu₁ hpB hx₁B
  obtain ⟨v₂, hv₂⟩ := exists_param E h₃.2 hu₂' hpB hx₂B
  obtain ⟨hg₁, hg₁'⟩ := isGen_param E hv₁ h₃.1 hu₁ hpB hx₁B
  obtain ⟨hg₂, hg₂'⟩ := isGen_param E hv₂ h₃.2 hu₂' hpB hx₂B
  have hv₁B : v₁ ∈ L'.acl M (B ∪ {u₁}) := (L'.acl M).monotone (by
    rintro x (rfl | rfl | rfl) <;> simp [*]) (E.snd_mem_acl hv₁)
  have hv₂B : v₂ ∈ L'.acl M (B ∪ {u₂}) := (L'.acl M).monotone (by
    rintro x (rfl | rfl | rfl) <;> simp [*]) (E.snd_mem_acl hv₂)
  obtain ⟨hu₁A, hu₂A⟩ := notMem_acl_of_isGen_pair hgen
  -- the pair of the parameters has rank four over `A`
  have hABp : A ∪ {p, x₁, x₂} ⊆ B := by
    rintro x (hx | rfl | rfl | rfl)
    exacts [.inl hx, hpB, hx₁B, hx₂B]
  have hx₂u : x₂ ∉ L'.acl M (A ∪ {u₁, v₁}) := by
    intro h
    have h₆ : x₂ ∈ L'.acl M (insert x₁ A ∪ {u₁}) := by
      refine mem_closure_trans ?_ h
      rintro x (hx | rfl | rfl)
      · exact hle _ (by simp [hx])
      · exact hle _ (by simp)
      · refine (L'.acl M).monotone ?_ (E.snd_mem_acl hv₁)
        rintro x (rfl | rfl | rfl) <;> simp [*]
    refine hu₁A ((L'.acl M).monotone ?_ (hc.hasSteinitzExchange _ ⟨h₆, h₅⟩))
    rintro x ((rfl | hx) | rfl)
    exacts [hx₁B, .inl hx, hx₂B]
  obtain ⟨hr₁, hr₂⟩ := ExcellentFamily.rk_params (u := ((u₁, v₁), (u₂, v₂)))
    (y := (p, (x₁, x₂))) hM hA' hv₁ hv₂ (hc.one_le_rk (toFinite _) fun h => h₄ (h (.inr rfl)))
    (fun h => hu₁A ((L'.acl M).monotone hABp h))
    (fun h => hu₂A ((L'.acl M).monotone (union_subset_union_left _ hABp) h))
    (hc.one_le_rk (toFinite _) fun h => hx₂u (h (.inr rfl)))
  -- the finite set `S` of the points of `X` on the two curves does not contain `(p, x₁, x₂)`
  set S := E.meet X ((u₁, v₁), (u₂, v₂)) with hSdef
  have hS : S.Finite := ExcellentFamily.finite_meet hM hA' hX h₁ hr₁ hr₂
  have hpA : ∀ x, (L'.acl M).rk A {p, x} ≤ 1 := fun x => by
    rw [pair_comm]
    exact hc.rk_pair_le_one (hle _ (by simp [hp]))
  have hxS : (p, (x₁, x₂)) ∉ S := fun h => by
    have := (ExcellentFamily.of_mem_meet hM h₁ hr₁ hr₂ h).2.1
    have := hpA x₁
    dsimp only at *
    omega
  -- disjoint neighbourhoods of these points
  let e : M × (M × M) → (Fin d → K) × ((Fin d → K) × (Fin d → K)) := fun y =>
    (BP.emb y.1, (BP.emb y.2.1, BP.emb y.2.2))
  have he : Function.Injective e := fun y y' h => by
    simp only [e, Prod.mk.injEq] at h
    exact Prod.ext (BP.injective h.1) (Prod.ext (BP.injective h.2.1) (BP.injective h.2.2))
  obtain ⟨U, hU, hUd⟩ := ((hS.insert (p, (x₁, x₂))).image e).t2_separation
  -- the points of `S` persist
  have hpers : ∀ᶠ z in 𝓝 ((BP.emb u₁, BP.emb v₁), (BP.emb u₂, BP.emb v₂)), ∀ w ∈ S,
      ∀ u : (M × M) × (M × M),
        ((BP.emb u.1.1, BP.emb u.1.2), (BP.emb u.2.1, BP.emb u.2.2)) = z →
        ∃ y ∈ E.meet X u, e y ∈ U (e w) := by
    refine (eventually_all_finite hS).2 fun w hw => ?_
    obtain ⟨hw₁, hw₂, hw₃⟩ := ExcellentFamily.of_mem_meet hM h₁ hr₁ hr₂ hw
    have key : ∀ {x y r s : M}, ((p, x), (r, s)) ∈ E.I → ((w.1, y), (r, s)) ∈ E.I →
        (L'.acl M).rk A {w.1, y} = 2 → x ∈ B → r ∈ L'.acl M (B ∪ {w.1, y}) := by
      intro x y r s h h' hr hx
      refine (L'.acl M).monotone (union_subset_union_left _ ?_)
        (E.params_subset_acl hM h h' (fun h₆ => ?_) (.inl rfl))
      · rintro z (rfl | rfl) <;> assumption
      · have := hc.rk_mono (A := A) (T := {p, x}) (toFinite _)
          (h₆.trans ((L'.acl M).monotone subset_union_right))
        have := hpA x
        dsimp only at *
        omega
    refine BP.eventually_exists_mem_meet E hB subset_union_left hX h₁ hw hgen
      (key hv₁ hw.2.1 hw₂ hx₁B) (key hv₂ hw.2.2 hw₃ hx₂B) hv₁B hv₂B
      (mem_closure_trans ?_ (hw₁ (.inl rfl))) hg₁' hg₂' ((hU (e w)).2.mem_nhds (hU (e w)).1)
    rintro x (hx | (rfl | rfl) | rfl | rfl)
    · exact hle _ (.inl (.inl hx))
    · exact hle _ (by simp)
    · exact (L'.acl M).monotone (union_subset_union_right _ (by simp)) hv₁B
    · exact hle _ (by simp)
    · exact (L'.acl M).monotone (union_subset_union_right _ (by simp)) hv₂B
  -- for all `z` near `(p, x₁, x₂)` there are curves through `(z₀, z₁)` and `(z₀, z₂)` whose
  -- parameters have the first components `u₁`, `u₂` and are near `(u₁, v₁)`, `(u₂, v₂)`
  obtain ⟨Q₁, hQ₁, hQc₁, hQe₁⟩ := exists_param_function E hv₁ hg₁
  obtain ⟨Q₂, hQ₂, hQc₂, hQe₂⟩ := exists_param_function E hv₂ hg₂
  have ht₁ : Tendsto (fun z : (Fin d → K) × ((Fin d → K) × (Fin d → K)) =>
      ((z.1, z.2.1), BP.emb u₁)) (𝓝 (e (p, (x₁, x₂)))) (𝓝 ((BP.emb p, BP.emb x₁), BP.emb u₁)) :=
    (by fun_prop : Continuous fun z : (Fin d → K) × ((Fin d → K) × (Fin d → K)) =>
      ((z.1, z.2.1), BP.emb u₁)).tendsto' _ _ rfl
  have ht₂ : Tendsto (fun z : (Fin d → K) × ((Fin d → K) × (Fin d → K)) =>
      ((z.1, z.2.2), BP.emb u₂)) (𝓝 (e (p, (x₁, x₂)))) (𝓝 ((BP.emb p, BP.emb x₂), BP.emb u₂)) :=
    (by fun_prop : Continuous fun z : (Fin d → K) × ((Fin d → K) × (Fin d → K)) =>
      ((z.1, z.2.2), BP.emb u₂)).tendsto' _ _ rfl
  have hφ : Tendsto (fun z : (Fin d → K) × ((Fin d → K) × (Fin d → K)) =>
      ((BP.emb u₁, Q₁ ((z.1, z.2.1), BP.emb u₁)), (BP.emb u₂, Q₂ ((z.1, z.2.2), BP.emb u₂))))
      (𝓝 (e (p, (x₁, x₂)))) (𝓝 ((BP.emb u₁, BP.emb v₁), (BP.emb u₂, BP.emb v₂))) := by
    refine (tendsto_const_nhds.prodMk_nhds ?_).prodMk_nhds (tendsto_const_nhds.prodMk_nhds ?_)
    · rw [← hQ₁]; exact hQc₁.tendsto.comp ht₁
    · rw [← hQ₂]; exact hQc₂.tendsto.comp ht₂
  -- a generic point `y` of `X` very near `(p, x₁, x₂)`
  have hB' : #(BP.crds (B ∪ {u₁, u₂})) < κ := BP.mk_crds_lt (by
    rw [hBdef, union_assoc]; exact hsmall _ (toFinite _))
  have hev : ∀ᶠ z in 𝓝 (e (p, (x₁, x₂))), z ∈ U (e (p, (x₁, x₂))) :=
    (hU (e (p, (x₁, x₂)))).2.mem_nhds (hU _).1
  obtain ⟨y₀, y₁, y₂, hyX, ⟨hyU, hyp, hyQ₁, hyQ₂⟩, hy⟩ := h₂ _ hB' _
    (hev.and ((hφ.eventually hpers).and ((ht₁.eventually hQe₁).and (ht₂.eventually hQe₂))))
  -- the curves with the parameters `(u₁, s₁)` and `(u₂, s₂)` contain `(y₀, y₁)` and `(y₀, y₂)`
  obtain ⟨a₀, a₁, r₁, s₁, ha₀, ha₁, hr₁', hs₁, hI₁⟩ := hyQ₁
  obtain ⟨b₀, b₂, r₂, s₂, hb₀, hb₂, hr₂', hs₂, hI₂⟩ := hyQ₂
  obtain rfl := BP.injective ha₀
  obtain rfl := BP.injective ha₁
  obtain rfl := BP.injective hr₁'
  obtain rfl := BP.injective hb₀
  obtain rfl := BP.injective hb₂
  obtain rfl := BP.injective hr₂'
  -- the pair of these parameters has rank four over `A` as well
  obtain ⟨hy₀, hy₁⟩ := notMem_acl_of_isGen_pair hy
  have hyA : (L'.acl M).rk A {y₀, y₁} = 2 := by
    refine hc.rk_pair_eq_two (fun h => hy₀ ((L'.acl M).monotone ?_ h))
      (fun h => hy₁ ((L'.acl M).monotone ?_ h))
    · exact subset_union_left.trans subset_union_left
    · exact union_subset_union_left _ (subset_union_left.trans subset_union_left)
  have hy' : IsGen L (BP.crds (B ∪ {y₀, y₁})) (BP.emb u₁, BP.emb u₂) := by
    rw [crds_union_pair] at hy ⊢
    exact (isGen_prod_iff.1 (isGen_prod_comm.1 (isGen_prod_iff.2 ⟨hgen, hy⟩))).2
  obtain ⟨hu₁y, hu₂y⟩ := notMem_acl_of_isGen_pair hy'
  have hyB : A ∪ {y₀, y₁, y₂} ⊆ L'.acl M (B ∪ {y₀, y₁}) := by
    rintro x (hx | rfl | rfl | rfl)
    · exact hle _ (.inl (.inl hx))
    · exact hle _ (by simp)
    · exact hle _ (by simp)
    · exact (L'.acl M).monotone (union_subset_union_left _ subset_union_left) (h₁ _ _ _ hyX).1
  have hyu : 1 ≤ (L'.acl M).rk (A ∪ {u₁, s₁}) {y₀, y₂} := by
    have h₆ := hc.rk_add_rk_comm (A := A) (S := {y₀, y₁}) (T := {u₁, s₁}) (toFinite _) (toFinite _)
    have h₇ : 1 ≤ (L'.acl M).rk (A ∪ {y₀, y₁}) {u₁, s₁} :=
      hc.one_le_rk (toFinite _) fun h => hu₁y ((L'.acl M).monotone
        (union_subset_union_left _ subset_union_left) (h (.inl rfl)))
    have h₈ := (L'.acl M).rk_pair_le_two A u₁ s₁
    have h₉ : (L'.acl M).rk (A ∪ {u₁, s₁}) {y₀, y₁} ≤ (L'.acl M).rk (A ∪ {u₁, s₁}) {y₀, y₂} := by
      refine hc.rk_mono (toFinite _) ?_
      rintro x (rfl | rfl)
      · exact hle _ (by simp)
      · exact (L'.acl M).monotone (union_subset_union_left _ subset_union_left) (h₁ _ _ _ hyX).2
    omega
  obtain ⟨hr₃, hr₄⟩ := ExcellentFamily.rk_params (u := ((u₁, s₁), (u₂, s₂)))
    (y := (y₀, (y₁, y₂))) hM hA' hI₁ hI₂ (by dsimp only; omega)
    (fun h => hu₁y (mem_closure_trans hyB h))
    (fun h => hu₂y (mem_closure_trans (union_subset
      (hyB.trans ((L'.acl M).monotone subset_union_left)) (subset_union_right.trans (hle _))) h))
    hyu
  -- so there are not more points of `X` on these curves than elements of `S`
  have hle₁ : (E.meet X ((u₁, s₁), (u₂, s₂))).encard ≤ (S.ncard : ℕ) :=
    ExcellentFamily.encard_meet_le hM hX hr₁ hr₂ hr₃ hr₄ hS.cast_ncard_eq.symm.le
  -- but there is one point near every element of `S`, and the point `y`
  have hf : ∀ t ∈ insert (p, (x₁, x₂)) S, ∃ y ∈ E.meet X ((u₁, s₁), (u₂, s₂)), e y ∈ U (e t) := by
    rintro t (rfl | ht)
    · exact ⟨(y₀, (y₁, y₂)), ⟨hyX, hI₁, hI₂⟩, hyU⟩
    · refine hyp t ht ((u₁, s₁), (u₂, s₂)) ?_
      rw [hs₁, hs₂]
  choose! f hf hfU using hf
  have hle₂ : (insert (p, (x₁, x₂)) S).encard ≤ (E.meet X ((u₁, s₁), (u₂, s₂))).encard := by
    refine encard_le_encard_of_injOn (f := f) (fun t ht => hf t ht) fun t ht t' ht' h => ?_
    by_contra hne
    refine (hUd (mem_image_of_mem e ht) (mem_image_of_mem e ht') (he.ne hne)).le_bot
      ⟨hfU t ht, ?_⟩
    rw [h]
    exact hfU t' ht'
  rw [encard_insert_of_notMem hxS, ← hS.cast_ncard_eq] at hle₂
  have h₆ : ((S.ncard + 1 : ℕ) : ℕ∞) ≤ (S.ncard : ℕ) := by
    exact_mod_cast hle₂.trans hle₁
  exact absurd (by exact_mod_cast h₆) (Nat.not_succ_le_self S.ncard)

end P0010
