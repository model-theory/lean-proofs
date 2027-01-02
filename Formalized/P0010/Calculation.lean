module

public import Formalized.P0010.Theta
import Formalized.Common.Generic.Nhds
import Formalized.Common.Trichotomy.ExcellentRelations
import Formalized.Common.Trichotomy.Pairs
import Formalized.P0010.CountLemma
import Formalized.P0010.CountLemmaAux
import Formalized.P0010.NearPoints
import Mathlib.Topology.Algebra.Order.Field

/-!
# Calculations with the slopes of curves are algebraic in the strongly minimal structure

Let `(p, q)`, `F` and `θ` be as in `P0010.BigPair.Curves` and `P0010.BigPair.Theta`. We fix a vector
`v`. A vector `v₁` near `w` is represented by the element `t₁ = θ(v, v₁)` of `M`, that is, by the
parameter of the curve through `(p, q)` whose slope at `p` maps `v` to `v₁`. We ask when the element
`t₂` that represents another vector `v₂` is algebraic over `t₁` in the strongly minimal structure
`M`.

The theorem `P0010.BigPair.Theta.mem_acl_of_firstOrder` gives a sufficient condition that can be
checked by differentiation. Let `J` be a relation between `x`, `y`, `m` that is definable in `M`
over a small set `A` and such that `y` and `m` are algebraic over each other together with `x` and
`A`. Suppose that `J` computes `v₂` from `v₁` to first order: if `x = p + ε w₁` and `y = q + ε w₂`
with `(w₁, w₂)` near `(v, v₁)` and small `ε > 0`, then `J` relates `x` and `y` to some
`m = q + ε w₃` with `w₃` near `v₂`. If `t₁` is not algebraic over `A`, then `t₂` is algebraic over
`A` and `t₁`.

For the proof consider all triples `(x, t, t')` such that the values `y` and `m` at `x` of the
curves through `(p, q)` with the parameters `t` and `t'` satisfy `J(x, y, m)`. The triple
`(p, t₁, t₂)` is a limit of such triples, because the points `(p + ε w₁, q + ε w₂)` and
`(p + ε w₁, q + ε w₃)` lie on curves through `(p, q)` with parameters near `t₁` and `t₂`
(`Theta.exists_near`). So the counting lemma can be applied.

The paper on P0010 proceeds in the same way (Lemmas 4.2 and 4.4 there).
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
  {BP : BigPair L K κ L' M d} {E : ExcellentFamily L' M} {C : BP.Curves E}

namespace BigPair.Theta

/-! ### Curves through `(p, q)` and a point near it -/

/-- If the pair `z = (v, w)` is generic over a set over which `p` and `q` are definable, then so is
the pair of `v` and the parameter `θ(v, w)`. -/
theorem isGen_theta (Θ : Theta C) {D : Set K} (hD : C.crdP ⊆ L.dcl K D)
    {z : (Fin d → K) × (Fin d → K)} (hz : z ∈ mon L Θ.D₀ (Θ.v, Θ.w)) (h : IsGen L D z) :
    IsGen L D (z.1, Θ.θ z) := by
  refine h.of_crd_subset rfl ?_
  have h₁ := Θ.definableOver_der.mono_dcl hD
  have h₂ : L.DefinableOver D fun p : (Fin d → K) × (Fin d → K) =>
      (p.1, (Matrix.of fun i j => Θ.der p.2 i j).mulVec p.1) := by fun_prop
  have h₃ := h₂.crd_subset (z.1, Θ.θ z)
  rwa [show (z.1, (Matrix.of fun i j => Θ.der (Θ.θ z) i j).mulVec z.1) = z from
    Prod.ext rfl (Θ.of_mem_mon hz).2.2.1] at h₃

/-- Let `z = (v, w)` be a generic pair of vectors infinitesimally near the fixed pair, and let `N`
be a neighbourhood of the parameter `θ(v, w)`. For all `(w₁, w₂)` near `(v, w)` and all small
`ε > 0` the following holds. If the two components of the point `(x, y) = (p + ε w₁, q + ε w₂)` are
elements of `M`, then this point lies on a curve through `(p, q)` with a parameter `(t, s)` such
that `t ∈ N`, and `y` is the value of `F` at `x` for this curve. -/
theorem exists_param (Θ : Theta C) {z : (Fin d → K) × (Fin d → K)}
    (hz : z ∈ mon L Θ.D₀ (Θ.v, Θ.w)) (hgen : IsGen L C.crdP z) {N : Set (Fin d → K)}
    (hN : N ∈ 𝓝 (Θ.θ z)) : ∃ W ∈ 𝓝 z, ∃ ε₀ > (0 : K), ∀ w ∈ W, ∀ ε, 0 < ε → ε < ε₀ →
      ∀ x y : M, BP.emb x = BP.emb C.p + ε • w.1 → BP.emb y = BP.emb C.q + ε • w.2 →
        ∃ t s : M, BP.emb t ∈ N ∧ ((C.p, C.q), (t, s)) ∈ E.I ∧ ((x, y), (t, s)) ∈ E.I ∧
          C.F (BP.emb x, (BP.emb t, Θ.kap (BP.emb t))) = BP.emb y := by
  obtain ⟨hT, hθ, -, -⟩ := Θ.of_mem_mon hz
  have hkap := (Θ.of_mem_mon' (mem_mon_self _) hθ).2.2.1
  -- near `(p, θ z)` the points `(x, (τ, kap τ))` belong to `O`
  have h₁ : ∀ᶠ r : (Fin d → K) × (Fin d → K) in 𝓝 (BP.emb C.p, Θ.θ z),
      (r.1, (r.2, Θ.kap r.2)) ∈ C.O := by
    have h₂ : ContinuousAt (fun r : (Fin d → K) × (Fin d → K) => (r.1, (r.2, Θ.kap r.2)))
        (BP.emb C.p, Θ.θ z) :=
      continuousAt_fst.prodMk (continuousAt_snd.prodMk
        (ContinuousAt.comp (f := Prod.snd) (g := Θ.kap) hkap continuousAt_snd))
    exact h₂.eventually (C.isOpen_O.mem_nhds hT.1)
  obtain ⟨U₀, hU₀, N', hN', hO⟩ := mem_nhds_prod_iff.1 h₁
  -- and `p + ε w₁` is near `p`
  have h₂ : ∀ᶠ r : K × ((Fin d → K) × (Fin d → K)) in 𝓝 (0, z),
      BP.emb C.p + r.1 • r.2.1 ∈ U₀ := by
    have h₃ : Continuous fun r : K × ((Fin d → K) × (Fin d → K)) =>
        BP.emb C.p + r.1 • r.2.1 := by fun_prop
    exact h₃.continuousAt.eventually (by simpa using hU₀)
  obtain ⟨V₀, hV₀, V, hV, hVU⟩ := mem_nhds_prod_iff.1 h₂
  obtain ⟨ε₁, hε₁, hV₀⟩ := (mem_nhds_iff_exists_box (K := K)).1 hV₀
  obtain ⟨W, hW, ε₀, hε₀, h⟩ := Θ.exists_near C.mk_crdP_lt ((L.dcl K).le_closure _) hz hgen
    (Filter.inter_mem hN hN')
  refine ⟨W ∩ V, Filter.inter_mem hW hV, min ε₀ ε₁, lt_min hε₀ hε₁,
    fun w hw ε hε hε' x y hx hy => ?_⟩
  obtain ⟨τ, hτ, hτT, hF⟩ := h w hw.1 ε hε (hε'.trans_le (min_le_left _ _))
  obtain ⟨t, s, rfl, hs, hI⟩ := Θ.exists_of_mem_T₀ hτT
  rw [← hx, ← hy] at hF
  refine ⟨t, s, hτ.1, hI, C.mem_of_eq ?_ (by rw [← hs]; exact hF), hF⟩
  rw [← hs]
  refine hO (a := (BP.emb x, BP.emb t)) ⟨?_, hτ.2⟩
  change BP.emb x ∈ U₀
  rw [hx]
  refine hVU (a := (ε, w)) ⟨hV₀ ε fun _ => ?_, hw.2⟩
  simpa [abs_of_pos hε] using hε'.trans_le (min_le_right _ _)

/-! ### The theorem on calculations with slopes -/

/-- **Calculations with slopes.** Let `t₁` and `t₂` be the parameters of the curves through `(p, q)`
whose slopes map the fixed vector `v` to `v₁` and to `v₂`, and let `(v, v₁)` and `(v, v₂)` be
generic over `p` and `q`. Let `J` be a relation that is definable in `M` over a small set `A` that
contains `p` and `q`, such that for `(x, y, m) ∈ J` each of `y` and `m` is algebraic over `A`, `x`
and the other one. Suppose that `J` computes `v₂` from `v₁` to first order: for every neighbourhood
`W` of `(v, v₂)`, for all `(w₁, w₂)` near `(v, v₁)` and all small `ε > 0` there is `w₃` with
`(w₁, w₃) ∈ W` such that `(p + ε w₁, q + ε w₂, q + ε w₃)` satisfies `J`. If `t₁` is not algebraic
over `A`, then `t₂` is algebraic over `A` and `t₁`. -/
theorem mem_acl_of_firstOrder (Θ : Theta C) {A : Set M} (hA : #A < κ)
    (hp : C.p ∈ A) (hq : C.q ∈ A) {J : Set (M × (M × M))} (hJ : L'.IsDefinableSetOver A J)
    (h₁ : ∀ x y m, (x, (y, m)) ∈ J →
      m ∈ L'.acl M (A ∪ {x, y}) ∧ y ∈ L'.acl M (A ∪ {x, m}))
    {v₁ v₂ : Fin d → K} (hv₁ : (Θ.v, v₁) ∈ mon L Θ.D₀ (Θ.v, Θ.w))
    (hv₂ : (Θ.v, v₂) ∈ mon L Θ.D₀ (Θ.v, Θ.w)) (hg₁ : IsGen L C.crdP (Θ.v, v₁))
    (hg₂ : IsGen L C.crdP (Θ.v, v₂)) {t₁ t₂ : M} (ht₁ : BP.emb t₁ = Θ.θ (Θ.v, v₁))
    (ht₂ : BP.emb t₂ = Θ.θ (Θ.v, v₂))
    (h₂ : ∀ W ∈ 𝓝 (Θ.v, v₂), ∃ W₁ ∈ 𝓝 (Θ.v, v₁), ∃ ε₁ > (0 : K), ∀ w ∈ W₁, ∀ ε, 0 < ε → ε < ε₁ →
      ∃ w₃, (w.1, w₃) ∈ W ∧ ∃ x y m : M, (x, (y, m)) ∈ J ∧
        BP.emb x = BP.emb C.p + ε • w.1 ∧ BP.emb y = BP.emb C.q + ε • w.2 ∧
        BP.emb m = BP.emb C.q + ε • w₃)
    (h₃ : t₁ ∉ L'.acl M A) : t₂ ∈ L'.acl M (insert t₁ A) := by
  have hK := BP.big
  have hpq : C.crdP ⊆ L.dcl K C.crdP := (L.dcl K).le_closure _
  have hcrd : BP.crds {C.p, C.q} = C.crdP := by
    rw [crds_insert, crds_singleton, Curves.crdP, crd_prodMk]
  -- `(p, t₁)` and `(p, t₂)` are generic
  have hgp : IsGen L (∅ : Set K) (BP.emb C.p) := (isGen_prod_iff.1 C.gen).1
  have hgt : ∀ {v' : Fin d → K} {t : M}, (Θ.v, v') ∈ mon L Θ.D₀ (Θ.v, Θ.w) →
      IsGen L C.crdP (Θ.v, v') → BP.emb t = Θ.θ (Θ.v, v') →
      IsGen L (∅ : Set K) (BP.emb C.p, BP.emb t) := by
    intro v' t hv' hg ht
    refine isGen_prod_iff.2 ⟨hgp, ?_⟩
    rw [ht]
    refine (isGen_prod_iff.1 (Θ.isGen_theta hpq hv' hg)).2.mono ?_
    rw [empty_union]
    refine Subset.trans ?_ (subset_union_left.trans ((L.dcl K).le_closure _))
    rw [Curves.crdP, crd_prodMk]
    exact subset_union_left
  refine BP.mem_acl_of_count E hA hp (X := E.calculation (C.p, C.q) J)
    (ExcellentFamily.isDefinableSetOver_calculation BP.sm hp hq hJ)
    (fun x t t' h => ExcellentFamily.mem_acl_of_mem_calculation hp hq h₁ h) ?_
    ⟨hgt hv₁ hg₁ ht₁, hgt hv₂ hg₂ ht₂⟩ h₃
  -- triples near `(p, t₁, t₂)`
  intro D hD U hU
  obtain ⟨U₀, hU₀, U', hU', hUU⟩ := mem_nhds_prod_iff.1 hU
  obtain ⟨N₁, hN₁, N₂, hN₂, hNU⟩ := mem_nhds_prod_iff.1 hU'
  obtain ⟨W₂, hW₂, ε₂, hε₂, H₂⟩ := Θ.exists_param hv₂ hg₂ (ht₂ ▸ hN₂)
  obtain ⟨W₁, hW₁, ε₁, hε₁, H₁⟩ := Θ.exists_param hv₁ hg₁ (ht₁ ▸ hN₁)
  obtain ⟨W, hW, ε₀, hε₀, H⟩ := h₂ W₂ hW₂
  -- for `w` near `(v, v₁)` and small `ε` the point `p + ε w₁` is near `p`
  have h₄ : ∀ᶠ r : K × ((Fin d → K) × (Fin d → K)) in 𝓝 (0, (Θ.v, v₁)),
      BP.emb C.p + r.1 • r.2.1 ∈ U₀ := by
    have h₃ : Continuous fun r : K × ((Fin d → K) × (Fin d → K)) =>
        BP.emb C.p + r.1 • r.2.1 := by fun_prop
    exact h₃.continuousAt.eventually (by simpa using hU₀)
  obtain ⟨V₀, hV₀, V, hV, hVU⟩ := mem_nhds_prod_iff.1 h₄
  obtain ⟨ε₃, hε₃, hV₀⟩ := (mem_nhds_iff_exists_box (K := K)).1 hV₀
  obtain ⟨ε, hε, hεε⟩ := exists_between (lt_min (lt_min hε₀ hε₁) (lt_min hε₂ hε₃))
  obtain ⟨⟨hεε₀, hεε₁⟩, hεε₂, hεε₃⟩ : (ε < ε₀ ∧ ε < ε₁) ∧ ε < ε₂ ∧ ε < ε₃ := by
    simpa only [lt_min_iff] using hεε
  -- choose `w` generic, and take the point `(x, y, m)` of `J`
  set D' : Set K := D ∪ C.crdP ∪ {ε} with hD'
  have hD'κ : #D' < κ := hK.mk_union_lt (hK.mk_union_lt hD C.mk_crdP_lt)
    (hK.mk_lt_of_finite (finite_singleton ε))
  obtain ⟨w, hw, hwg⟩ := hK.exists_isGen hD'κ (U := interior (W ∩ W₁ ∩ V)) isOpen_interior
    ⟨(Θ.v, v₁), mem_interior_iff_mem_nhds.2 (Filter.inter_mem (Filter.inter_mem hW hW₁) hV)⟩
  obtain ⟨⟨hwW, hwW₁⟩, hwV⟩ := interior_subset hw
  obtain ⟨w₃, hw₃, x, y, m, hJxy, hx, hy, hm⟩ := H w hwW ε hε hεε₀
  obtain ⟨t, s, htN, hs₁, hs₂, hF⟩ := H₁ w hwW₁ ε hε hεε₁ x y hx hy
  obtain ⟨t', s', ht'N, hs₁', hs₂', -⟩ := H₂ (w.1, w₃) hw₃ ε hε hεε₂ x m hx hm
  -- `w` is definable over `D'` and `(x, t)`, so `(x, t)` is generic
  have hgen : IsGen L D' (BP.emb x, BP.emb t) := by
    refine hwg.of_crd_subset rfl ?_
    have hle : ∀ c ∈ D', c ∈ L.dcl K D' := fun c hc => (L.dcl K).le_closure _ hc
    have hεD : ε ∈ L.dcl K D' := hle _ (.inr rfl)
    have hpD : ∀ i, BP.emb C.p i ∈ L.dcl K D' := fun i =>
      hle _ (.inl (.inr (by rw [Curves.crdP, crd_prodMk]; exact .inl ⟨i, rfl⟩)))
    have hqD : ∀ i, BP.emb C.q i ∈ L.dcl K D' := fun i =>
      hle _ (.inl (.inr (by rw [Curves.crdP, crd_prodMk]; exact .inr ⟨i, rfl⟩)))
    have hF' := C.definable_F.mono (empty_subset D')
    have hkap := Θ.definable_kap.mono
      (show C.crdP ⊆ D' from subset_union_right.trans subset_union_left)
    have hf : L.DefinableOver D' fun r : (Fin d → K) × (Fin d → K) =>
        (ε⁻¹ • (r.1 - BP.emb C.p), ε⁻¹ • (C.F (r.1, (r.2, Θ.kap r.2)) - BP.emb C.q)) := by
      fun_prop (disch := assumption)
    have h₅ := hf.crd_subset (BP.emb x, BP.emb t)
    simp only [hF] at h₅
    rwa [hx, hy, add_sub_cancel_left, add_sub_cancel_left, inv_smul_smul₀ hε.ne',
      inv_smul_smul₀ hε.ne', ← hx] at h₅
  have hxP : x ∉ L'.acl M {C.p, C.q} := by
    refine notMem_acl ?_ (isGen_prod_iff.1 hgen).1
    rw [hcrd]
    exact Subset.trans (subset_union_right.trans subset_union_left) ((L.dcl K).le_closure _)
  have hfin : ∀ y : M, {r | ((C.p, C.q), r) ∈ E.I ∧ ((x, y), r) ∈ E.I}.Finite := fun y => by
    by_contra h
    exact hxP (E.subset_acl_of_infinite BP.sm h (.inl rfl))
  refine ⟨x, t, t', ⟨s, s', y, m, hs₁, hs₁', hs₂, hs₂', hJxy, hfin y, hfin m⟩,
    hUU (a := (BP.emb x, (BP.emb t, BP.emb t')))
      ⟨?_, hNU (a := (BP.emb t, BP.emb t')) ⟨htN, ht'N⟩⟩, hgen.mono ?_⟩
  · change BP.emb x ∈ U₀
    rw [hx]
    refine hVU (a := (ε, w)) ⟨hV₀ ε fun _ => ?_, hwV⟩
    simpa [abs_of_pos hε] using hεε₃
  · exact (subset_union_left.trans subset_union_left).trans ((L.dcl K).le_closure _)

end BigPair.Theta

end P0010
