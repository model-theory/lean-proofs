module

public import Formalized.Common.Generic.Monad
public import Formalized.P0010.Curves
import Formalized.Common.Generic.Continuity
import Formalized.Common.Generic.Nhds
import Formalized.P0010.VectorLemma

/-!
# The curves through a point, parametrized by the image of a vector

Let `(p, q)`, `b` and `F` be as in `P0010.BigPair.Curves`. The curves of the family through the
point `(p, q)` whose parameter is near `b = (b₁, b₂)` have the parameters `(t, kap t)`, where `kap`
is a function that is definable over `p` and `q` with `kap b₁ = b₂`. We write `T₀` for the set of
these `t`, and `der t` for the slope of the curve with the parameter `(t, kap t)` at `p`.

Fix a vector `v` that is generic over `p`, `q`, `b`, and let `w` be the image of `v` under the slope
`der b₁`. Since a generic vector and its image determine a curve, there is a function `θ` that is
definable over `p` and `q` such that for all `(v', w')` near `(v, w)` the element `t = θ(v', w')` is
the parameter near `b₁` with `der t v' = w'`. These data form the structure `P0010.BigPair.Theta`.

Let `D₀` be the set of the coordinates of `p`, `q`, `b` and `v`. Instead of "near `(v, w)`" the
statements refer to the infinitesimal neighbourhoods over `D₀`: `Theta.of_mem_mon` collects what we
need for the points near `(v, w)`, and `Theta.of_mem_mon'` for the points near `(v, b₁)`.
-/

@[expose] public section

open Set Filter Topology Cardinal FirstOrder FirstOrder.Language CoordSpace Trichotomy

universe u v u' v' w

namespace P0010

namespace BigPair

section Defs

variable {L : Language.{u, v}} {K : Type w} [Field K] [LinearOrder K] [TopologicalSpace K]
  [L.Structure K] {κ : Cardinal.{w}} {L' : Language.{u', v'}} {M : Type w} [L'.Structure M] {d : ℕ}
  {BP : BigPair L K κ L' M d} {E : ExcellentFamily L' M}

/-- A function `kap` that parametrizes the curves through `(p, q)` near the curve with the parameter
`b`, a generic vector `v` and its image `w` under the slope of this curve, and the function `θ` that
finds the parameter of a curve from a vector and its image under the slope. -/
structure Theta (C : BP.Curves E) where
  /-- The curve through `(p, q)` whose parameter has the first component `t` near `b₁` has the
  parameter `(t, kap t)`. -/
  kap : (Fin d → K) → Fin d → K
  definable_kap : L.DefinableOver C.crdP kap
  kap_b : kap (BP.emb C.b.1) = BP.emb C.b.2
  /-- A generic vector. -/
  v : Fin d → K
  /-- The image of the vector `v` under the slope of the curve with the parameter `b`. -/
  w : Fin d → K
  gen_v : IsGen L (C.crdP ∪ crd (BP.emb C.b.1, BP.emb C.b.2)) v
  w_eq : w = (C.slope (BP.emb C.p, (BP.emb C.b.1, BP.emb C.b.2))).mulVec v
  /-- The parameter of a curve as a function of a vector and its image under the slope. -/
  θ : (Fin d → K) × (Fin d → K) → Fin d → K
  definable_θ : L.DefinableOver C.crdP θ
  θ_b : θ (v, w) = BP.emb C.b.1

namespace Theta

variable {C : BP.Curves E} (Θ : Theta C)

/-- The set of the parameters `t` such that the curve with the parameter `(t, kap t)` contains the
point `(p, q)`. -/
def T₀ : Set (Fin d → K) :=
  {t | (BP.emb C.p, (t, Θ.kap t)) ∈ C.O ∧ C.F (BP.emb C.p, (t, Θ.kap t)) = BP.emb C.q}

/-- The slope of the curve with the parameter `(t, kap t)` at `p`. -/
def der (t : Fin d → K) : Matrix (Fin d) (Fin d) K := C.slope (BP.emb C.p, (t, Θ.kap t))

/-- The set of the coordinates of `p`, `q`, `b` and `v`. -/
def D₀ : Set K := C.crdP ∪ crd (BP.emb C.b.1, BP.emb C.b.2) ∪ crd Θ.v

/-- The set `D₀` has fewer than `κ` elements. -/
theorem mk_D₀_lt : #Θ.D₀ < κ :=
  BP.big.mk_union_lt (BP.big.mk_union_lt C.mk_crdP_lt (BP.big.mk_crd_lt _)) (BP.big.mk_crd_lt _)

/-- The coordinates of `p` and `q` belong to `D₀`. -/
theorem crdP_subset : C.crdP ⊆ Θ.D₀ := subset_union_left.trans subset_union_left

/-- The coordinates of `p` are definable over the set of the coordinates of `p` and `q`. -/
private theorem emb_p_mem (i : Fin d) : BP.emb C.p i ∈ L.dcl K C.crdP :=
  (L.dcl K).le_closure _ (by rw [Curves.crdP, crd_prodMk]; exact .inl (mem_range_self i))

/-- The coordinates of `q` are definable over the set of the coordinates of `p` and `q`. -/
private theorem emb_q_mem (i : Fin d) : BP.emb C.q i ∈ L.dcl K C.crdP :=
  (L.dcl K).le_closure _ (by rw [Curves.crdP, crd_prodMk]; exact .inr (mem_range_self i))

/-- The set `T₀` is definable over `p` and `q`. -/
theorem definable_T₀ : L.IsDefinableSetOver C.crdP Θ.T₀ := by
  have hp : ∀ i, BP.emb C.p i ∈ L.dcl K C.crdP := emb_p_mem
  have hq : ∀ i, BP.emb C.q i ∈ L.dcl K C.crdP := emb_q_mem
  have hO := C.definable_O.mono (empty_subset C.crdP)
  have hF := C.definable_F.mono (empty_subset C.crdP)
  have hκ := Θ.definable_kap
  change L.DefinableOver _ fun t => (BP.emb C.p, (t, Θ.kap t)) ∈ C.O ∧
    C.F (BP.emb C.p, (t, Θ.kap t)) = BP.emb C.q
  fun_prop (disch := assumption)

/-- The slope `der t` is definable over `p` and `q` as a function of `t`. -/
theorem definableOver_der : L.DefinableOver C.crdP fun t i j => Θ.der t i j := by
  have hp : ∀ i, BP.emb C.p i ∈ L.dcl K C.crdP := emb_p_mem
  have hκ := Θ.definable_kap
  exact (C.definableOver_slope.mono (empty_subset C.crdP)).comp
    (g := fun t => (BP.emb C.p, (t, Θ.kap t))) (by fun_prop (disch := assumption))

/-- The parameter `b₁` belongs to `T₀`. -/
private theorem b_mem_T₀ : BP.emb C.b.1 ∈ Θ.T₀ := by
  refine ⟨?_, ?_⟩
  · rw [Θ.kap_b]
    exact C.mem_O
  · rw [Θ.kap_b]
    exact C.F_apply

/-- The slope at `b₁` maps `v` to `w`. -/
private theorem der_b_mulVec : (Θ.der (BP.emb C.b.1)).mulVec Θ.v = Θ.w := by
  rw [der, Θ.kap_b, Θ.w_eq]

/-- For `t ∈ T₀` the components of `(t, kap t)` are elements of `M`, and the point `(p, q)` lies on
the curve with this parameter. -/
theorem exists_of_mem_T₀ {t : Fin d → K} (ht : t ∈ Θ.T₀) :
    ∃ s₁ s₂ : M, t = BP.emb s₁ ∧ Θ.kap t = BP.emb s₂ ∧ ((C.p, C.q), (s₁, s₂)) ∈ E.I := by
  obtain ⟨x, y, s, h, hF, hI⟩ := C.curve _ ht.1
  obtain ⟨h₁, h₂, h₃⟩ : BP.emb C.p = BP.emb x ∧ t = BP.emb s.1 ∧ Θ.kap t = BP.emb s.2 := by
    simpa [Prod.ext_iff] using h
  refine ⟨s.1, s.2, h₂, h₃, ?_⟩
  rw [BP.injective h₁, BP.injective (ht.2.symm.trans hF)]
  exact hI

end Theta

end Defs

variable {L : Language.{u, v}} {K : Type w} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [OrderTopology K] [L.IsOrdered] [L.Structure K] [L.OrderedStructure K]
  [L.IsOMinimal K] [DefinableField L K] {κ : Cardinal.{w}}
  {L' : Language.{u', v'}} {M : Type w} [L'.Structure M] {d : ℕ}
  {BP : BigPair L K κ L' M d} {E : ExcellentFamily L' M} {C : BP.Curves E}

omit [OrderTopology K] [DefinableField L K] in
/-- The parameter `b₁` is generic over `p` and `q`. -/
private theorem gen_fst : IsGen L C.crdP (BP.emb C.b.1) := by
  have h := isGen_prod_iff.1 C.gen
  have h' := (isGen_prod_iff.1 h.2).2
  rwa [union_assoc, empty_union, ← crd_prodMk] at h'

variable (C) in
/-- The functions `kap` and `θ` exist. -/
theorem Curves.exists_theta : Nonempty (Theta C) := by
  obtain ⟨kap, hkap, hkb⟩ : ∃ kap : (Fin d → K) → Fin d → K,
      L.DefinableOver C.crdP kap ∧ kap (BP.emb C.b.1) = BP.emb C.b.2 := by
    refine exists_definableOver_eq (crd_subset_of_mem_acl ?_ (E.snd_mem_acl C.mem))
    rw [crds_insert, crds_insert, crds_singleton, Curves.crdP, crd_prodMk, union_assoc]
    exact (L.dcl K).le_closure _
  have hD : #(C.crdP ∪ crd (BP.emb C.b.1, BP.emb C.b.2) : Set K) < κ :=
    BP.big.mk_union_lt C.mk_crdP_lt (BP.big.mk_crd_lt _)
  obtain ⟨v, -, hv⟩ := BP.big.exists_isGen hD (isOpen_univ (X := Fin d → K)) ⟨0, mem_univ _⟩
  -- the pair `(b₁, v)` is generic over `p` and `q`, so `b₁` is a function of `v` and its image
  have hbv : IsGen L C.crdP (BP.emb C.b.1, v) := by
    refine isGen_prod_iff.2 ⟨gen_fst, hv.mono (Subset.trans ?_ ((L.dcl K).le_closure _))⟩
    rw [crd_prodMk]
    exact union_subset_union_right _ subset_union_left
  obtain ⟨θ, hθ, hθb⟩ := exists_definableOver_eq
    (C.recover ((L.dcl K).le_closure _) C.mem_O C.F_apply hbv).1
  exact ⟨{
    kap := kap
    definable_kap := hkap
    kap_b := hkb
    v := v
    w := _
    gen_v := hv
    w_eq := rfl
    θ := θ
    definable_θ := hθ
    θ_b := hθb }⟩

namespace Theta

variable (Θ : Theta C)

omit [OrderTopology K] [DefinableField L K] in
/-- The pair `(v, b₁)` is generic over `p` and `q`. -/
private theorem gen_vb : IsGen L C.crdP (Θ.v, BP.emb C.b.1) := by
  refine isGen_prod_comm.1 (isGen_prod_iff.2 ⟨gen_fst, Θ.gen_v.mono ?_⟩)
  refine Subset.trans ?_ ((L.dcl K).le_closure _)
  rw [crd_prodMk]
  exact union_subset_union_right _ subset_union_left

omit [IsStrictOrderedRing K] [OrderTopology K] [L.IsOrdered] [L.OrderedStructure K]
  [L.IsOMinimal K] in
/-- The coordinates of the vector `w` are definable over `D₀`. -/
theorem crd_w_subset : crd Θ.w ⊆ L.dcl K Θ.D₀ := by
  have h₁ : L.DefinableOver (∅ : Set K)
      fun x : ((Fin d → K) × ((Fin d → K) × (Fin d → K))) × (Fin d → K) =>
        (C.slope x.1).mulVec x.2 := .mulVec (C.definableOver_slope.comp .fst) .snd
  have h₂ := h₁.crd_subset ((BP.emb C.p, (BP.emb C.b.1, BP.emb C.b.2)), Θ.v)
  rw [Θ.w_eq]
  refine h₂.trans ((L.dcl K).monotone ?_)
  rw [empty_union, crd_prodMk, crd_prodMk]
  refine union_subset_union (union_subset_union_left _ ?_) subset_rfl
  rw [Curves.crdP, crd_prodMk]
  exact subset_union_left

/-- The pair `(v, w)` is generic over `p` and `q`. -/
theorem gen_vw : IsGen L C.crdP (Θ.v, Θ.w) := by
  rw [Θ.w_eq]
  exact (C.recover ((L.dcl K).le_closure _) C.mem_O C.F_apply (isGen_prod_comm.1 Θ.gen_vb)).2

/-- For all `(v', w')` that are infinitesimally near `(v, w)`, the function `θ` is continuous at
`(v', w')`, and its value is a parameter `t ∈ T₀` infinitesimally near `b₁` such that the slope of
the curve with the parameter `(t, kap t)` maps `v'` to `w'`. -/
theorem of_mem_mon {z : (Fin d → K) × (Fin d → K)} (hz : z ∈ mon L Θ.D₀ (Θ.v, Θ.w)) :
    Θ.θ z ∈ Θ.T₀ ∧ Θ.θ z ∈ mon L Θ.D₀ (BP.emb C.b.1) ∧ (Θ.der (Θ.θ z)).mulVec z.1 = z.2 ∧
      ContinuousAt Θ.θ z := by
  have hD : crd (Θ.v, Θ.w) ⊆ L.dcl K Θ.D₀ := by
    rw [crd_prodMk]
    exact union_subset (subset_union_right.trans ((L.dcl K).le_closure _)) Θ.crd_w_subset
  -- a condition that is definable over `p` and `q` and that holds at `(v, w)` also holds near it
  have key : ∀ {P : (Fin d → K) × (Fin d → K) → Prop}, L.DefinableOver C.crdP P →
      P (Θ.v, Θ.w) → ∀ z ∈ mon L Θ.D₀ (Θ.v, Θ.w), P z := fun hP h z hz =>
    Θ.gen_vw.of_mem_mon BP.big C.mk_crdP_lt hP h
      (union_subset (Θ.crdP_subset.trans ((L.dcl K).le_closure _)) hD) hz
  have hθ := Θ.definable_θ
  have hc := key (P := fun z => ContinuousAt Θ.θ z)
    (.continuousAt (F := fun _ => Θ.θ) (hθ.comp .snd) .id)
    (Θ.gen_vw.eventually_continuousAt BP.big C.mk_crdP_lt hθ).self_of_nhds
  refine ⟨key (P := fun z => Θ.θ z ∈ Θ.T₀) (Θ.definable_T₀.comp hθ) ?_ z hz, ?_,
    key (P := fun z => (Θ.der (Θ.θ z)).mulVec z.1 = z.2) ?_ ?_ z hz, hc z hz⟩
  · rw [Θ.θ_b]
    exact Θ.b_mem_T₀
  · rw [← Θ.θ_b]
    exact map_mem_mon (hθ.mono Θ.crdP_subset) hD (hc _ (mem_mon_self _)) hz
  · exact .eq_tuple (.mulVec (Θ.definableOver_der.comp hθ) .fst) .snd
  · rw [Θ.θ_b]
    exact Θ.der_b_mulVec

/-- For all `t` that are infinitesimally near `b₁` and all `v'` that are infinitesimally near `v`,
the element `t` belongs to `T₀`, the functions `der` and `kap` are continuous at `t`, the image of
`v'` under `der t` is infinitesimally near `w`, and `θ` finds `t` from `v'` and this image. -/
theorem of_mem_mon' {v t : Fin d → K} (hv : v ∈ mon L Θ.D₀ Θ.v)
    (ht : t ∈ mon L Θ.D₀ (BP.emb C.b.1)) :
    t ∈ Θ.T₀ ∧ ContinuousAt (fun t i j => Θ.der t i j) t ∧ ContinuousAt Θ.kap t ∧
      (v, (Θ.der t).mulVec v) ∈ mon L Θ.D₀ (Θ.v, Θ.w) ∧ Θ.θ (v, (Θ.der t).mulVec v) = t := by
  have hD : crd (Θ.v, BP.emb C.b.1) ⊆ L.dcl K Θ.D₀ := by
    refine Subset.trans ?_ ((L.dcl K).le_closure _)
    rw [D₀, crd_prodMk, crd_prodMk]
    exact union_subset subset_union_right (subset_union_left.trans
      (subset_union_right.trans subset_union_left))
  -- a condition that is definable over `p` and `q` and that holds at `(v, b₁)` also holds near it
  have key : ∀ {P : (Fin d → K) × (Fin d → K) → Prop}, L.DefinableOver C.crdP P →
      P (Θ.v, BP.emb C.b.1) → ∀ z ∈ mon L Θ.D₀ (Θ.v, BP.emb C.b.1), P z := fun hP h z hz =>
    Θ.gen_vb.of_mem_mon BP.big C.mk_crdP_lt hP h
      (union_subset (Θ.crdP_subset.trans ((L.dcl K).le_closure _)) hD) hz
  have hz : (v, t) ∈ mon L Θ.D₀ (Θ.v, BP.emb C.b.1) := prodMk_mem_mon_iff.2 ⟨hv, ht⟩
  -- the function `(v, t) ↦ (v, der t v)`
  have hf : L.DefinableOver C.crdP fun z : (Fin d → K) × (Fin d → K) =>
      (z.1, (Θ.der z.2).mulVec z.1) := .prodMk .fst (.mulVec (Θ.definableOver_der.comp .snd) .fst)
  refine ⟨key (P := fun z => z.2 ∈ Θ.T₀) (Θ.definable_T₀.comp .snd) Θ.b_mem_T₀ _ hz, ?_, ?_, ?_,
    key (P := fun z => Θ.θ (z.1, (Θ.der z.2).mulVec z.1) = z.2)
      (.eq_tuple (Θ.definable_θ.comp hf) .snd) ?_ _ hz⟩
  · -- regard the matrix `der t` as a tuple
    have h₁ : L.DefinableOver C.crdP fun t (i : Fin d × Fin d) => Θ.der t i.1 i.2 :=
      .pi fun i => (DefinableOver.apply i.2).comp
        ((DefinableOver.apply i.1).comp Θ.definableOver_der)
    have h₂ := key (P := fun z => ContinuousAt (fun t (i : Fin d × Fin d) => Θ.der t i.1 i.2) z.2)
      (.continuousAt (F := fun _ t (i : Fin d × Fin d) => Θ.der t i.1 i.2) (h₁.comp .snd) .snd)
      (gen_fst.eventually_continuousAt BP.big C.mk_crdP_lt h₁).self_of_nhds _ hz
    exact continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => continuousAt_pi.1 h₂ (i, j)
  · exact key (P := fun z => ContinuousAt Θ.kap z.2)
      (.continuousAt (F := fun _ => Θ.kap) (Θ.definable_kap.comp .snd) .snd)
      (gen_fst.eventually_continuousAt BP.big C.mk_crdP_lt Θ.definable_kap).self_of_nhds _ hz
  · have h := map_mem_mon (hf.mono Θ.crdP_subset) hD
      (Θ.gen_vb.eventually_continuousAt BP.big C.mk_crdP_lt hf).self_of_nhds hz
    rwa [Θ.der_b_mulVec] at h
  · change Θ.θ (Θ.v, (Θ.der (BP.emb C.b.1)).mulVec Θ.v) = _
    rw [Θ.der_b_mulVec, Θ.θ_b]

end Theta

end BigPair

end P0010
