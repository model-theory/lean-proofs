module

public import Formalized.P0010.Theta
import Formalized.Common.Generic.Nhds
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Points near a point on curves with a given direction

Let `(p, q)`, `F` and `θ` be as in `P0010.BigPair.Curves` and `P0010.BigPair.Theta`, and let
`(v, w)` be a pair of vectors near the fixed pair. Then `θ(v, w)` is the parameter of a curve
through `(p, q)` whose slope at `p` maps `v` to `w`. So the points of this curve near `(p, q)` are
approximately of the form `(p + ε v, q + ε w)`. In this file we prove a converse: for all `(w₁, w₂)`
near `(v, w)` and all small `ε > 0` the point `(p + ε w₁, q + ε w₂)` lies on a curve through
`(p, q)` whose parameter is near `θ(v, w)` (`Theta.exists_near`).

The proof uses that `(v, w)` is generic. If the statement were false at `(v, w)`, it would be false
for all pairs near `(v, w)` and all small `ε`, uniformly. But for the curve with the parameter
`θ(v, w)` itself the point with the first coordinate `p + ε v` has the second coordinate
`q + ε w'` with `w'` near `w`.
-/

@[expose] public section

open Set Filter Topology Cardinal FirstOrder FirstOrder.Language CoordSpace Trichotomy

universe u v u' v' w

namespace P0010

variable {L : Language.{u, v}} {K : Type w} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [OrderTopology K] [L.IsOrdered] [L.Structure K] [L.OrderedStructure K]
  [L.IsOMinimal K] [DefinableField L K] {κ : Cardinal.{w}}
  {L' : Language.{u', v'}} {M : Type w} [L'.Structure M] {d : ℕ}
  {BP : BigPair L K κ L' M d} {E : ExcellentFamily L' M} {C : BP.Curves E}

/-- Let `z` be generic over `D`, and let `P` be a condition that is definable over `D`. If `P z ε`
holds for all small positive `ε`, then `P w ε` holds for all `w` near `z` and all small positive
`ε`, uniformly. -/
private theorem exists_nhds_forall_of_eventually {X : Type w} [AddCommGroup X] [Module K X]
    [TopologicalSpace X] [CoordSpace K X] [PlotSpace L K X] [DefinableCoord L K X]
    (hK : IsBig L K κ) {D : Set K} (hD : #D < κ) {z : X} (hz : IsGen L D z) {P : X → K → Prop}
    (hP : L.DefinableOver D fun p : X × K => P p.1 p.2) (h : ∀ᶠ ε in 𝓝[>] (0 : K), P z ε) :
    ∃ W ∈ 𝓝 z, ∃ ε₀ > (0 : K), ∀ w ∈ W, ∀ ε : K, 0 < ε → ε < ε₀ → P w ε := by
  obtain ⟨η, hη, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  -- choose a small `ε₀` over which `z` is still generic
  obtain ⟨ε₀, hε₀, h₀⟩ := hK.exists_mem_Ioo_notMem_dcl (hK.mk_union_lt hD (hK.mk_crd_lt z)) hη
  have hD' : #(insert ε₀ D : Set K) < κ := by
    rw [insert_eq]
    exact hK.mk_union_lt (hK.mk_lt_of_finite (finite_singleton _)) hD
  refine ⟨{w | ∀ ε, 0 < ε → ε < ε₀ → P w ε}, (hz.insert h₀).eventually hK hD' ?_ ?_, ε₀, hε₀.1,
    fun w hw => hw⟩
  · have hP := hP.mono (subset_insert ε₀ D)
    have h₁ : ε₀ ∈ L.dcl K (insert ε₀ D) := (L.dcl K).le_closure _ (mem_insert _ _)
    exact .forall_elem (.imp (by fun_prop) (.imp (.lt .snd (.const h₁)) hP))
  · exact fun ε h₁ h₂ => h ⟨h₁, h₂.trans hε₀.2⟩

/-- Let `z = (v, w)` be a pair of vectors infinitesimally near the fixed pair that is generic over a
small set `D` over which `p` and `q` are definable, and let `N` be a neighbourhood of the parameter
`θ(v, w)`. Then for all `(w₁, w₂)` near `(v, w)` and all small `ε > 0` there is a parameter `τ ∈ N`
of a curve through `(p, q)` that contains the point `(p + ε w₁, q + ε w₂)`. -/
theorem BigPair.Theta.exists_near (Θ : Theta C) {D : Set K} (hD : #D < κ)
    (hP : C.crdP ⊆ L.dcl K D) {z : (Fin d → K) × (Fin d → K)}
    (hz : z ∈ mon L Θ.D₀ (Θ.v, Θ.w)) (hgen : IsGen L D z) {N : Set (Fin d → K)}
    (hN : N ∈ 𝓝 (Θ.θ z)) :
    ∃ W ∈ 𝓝 z, ∃ ε₀ > (0 : K), ∀ w ∈ W, ∀ ε : K, 0 < ε → ε < ε₀ → ∃ τ ∈ N, τ ∈ Θ.T₀ ∧
      C.F (BP.emb C.p + ε • w.1, (τ, Θ.kap τ)) = BP.emb C.q + ε • w.2 := by
  obtain ⟨ht, -, hder, -⟩ := Θ.of_mem_mon hz
  -- replace `N` by a definable neighbourhood `Q`
  obtain ⟨D', hDD', hD', hgen', Q, hQ, hQN, hQD⟩ :=
    hgen.exists_definable_nhds BP.big hD (Θ.θ z) hN
  let P : (Fin d → K) × (Fin d → K) → K → Prop := fun w ε => ∃ τ ∈ Q, τ ∈ Θ.T₀ ∧
    C.F (BP.emb C.p + ε • w.1, (τ, Θ.kap τ)) = BP.emb C.q + ε • w.2
  have hP : L.DefinableOver D' fun x : ((Fin d → K) × (Fin d → K)) × K => P x.1 x.2 := by
    have hP' : C.crdP ⊆ L.dcl K D' := hP.trans ((L.dcl K).monotone hDD')
    have hpq : crd (BP.emb C.p) ∪ crd (BP.emb C.q) ⊆ L.dcl K D' := by
      rwa [Curves.crdP, crd_prodMk] at hP'
    have hp : ∀ i, BP.emb C.p i ∈ L.dcl K D' := fun i => hpq (.inl (mem_range_self i))
    have hq : ∀ i, BP.emb C.q i ∈ L.dcl K D' := fun i => hpq (.inr (mem_range_self i))
    have hF := C.definable_F.mono (empty_subset D')
    have hκ := Θ.definable_kap.mono_dcl hP'
    have hT := Θ.definable_T₀.mono_dcl hP'
    fun_prop (disch := assumption)
  have hPz : L.DefinableOver (Set.univ : Set K) (P z) :=
    (hP.mono (subset_univ _)).comp (g := fun ε => (z, ε))
      (.prodMk (.const_point ((subset_univ _).trans ((L.dcl K).le_closure _))) .id)
  rcases eventually_or_eventually_not hPz with h | h
  · obtain ⟨W, hW, ε₀, hε₀, h⟩ := exists_nhds_forall_of_eventually BP.big hD' hgen' hP h
    exact ⟨W, hW, ε₀, hε₀, fun w hw ε h₁ h₂ => (h w hw ε h₁ h₂).imp
      fun τ hτ => ⟨hQN hτ.1, hτ.2⟩⟩
  -- otherwise the statement is false for all `w` near `z` and all small `ε`
  exfalso
  obtain ⟨W, hW, ε₀, hε₀, h⟩ := exists_nhds_forall_of_eventually BP.big hD' hgen'
    (P := fun w ε => ¬ P w ε) hP.not h
  obtain ⟨δ, hδ, hδW⟩ := (mem_nhds_iff_exists_box (K := K)).1 hW
  -- but the curve with the parameter `θ z` contains a point of this form: let `R` be a bound for
  -- the vector `z.1`, and choose a small `ε`
  obtain ⟨R, hR, hRz⟩ : ∃ R > (0 : K), ∀ i, |z.1 i| ≤ R :=
    ⟨1 + ∑ i, |z.1 i|, add_pos_of_pos_of_nonneg one_pos
      (Finset.sum_nonneg fun i _ => abs_nonneg (z.1 i)), fun i => by
      have := Finset.single_le_sum (fun i _ => abs_nonneg (z.1 i)) (Finset.mem_univ i)
      linarith⟩
  obtain ⟨δ', hδ', hSD⟩ := (C.hasSD _ ht.1).partial_fst (δ / (2 * R)) (by positivity)
  obtain ⟨ε, hε, hε'⟩ := exists_between (lt_min hε₀ (div_pos hδ' hR))
  obtain ⟨hεε₀, hεδ'⟩ := lt_min_iff.1 hε'
  rw [lt_div_iff₀ hR] at hεδ'
  let u : Fin d → K := C.F (BP.emb C.p + ε • z.1, (Θ.θ z, Θ.kap (Θ.θ z))) - BP.emb C.q
  have hu : ∀ j, |u j - ε * z.2 j| ≤ δ / (2 * R) * (ε * R) := by
    have h₁ : ∀ i, |ε * z.1 i| ≤ ε * R := fun i => by
      rw [abs_mul, abs_of_pos hε]
      exact mul_le_mul_of_nonneg_left (hRz i) hε.le
    have h₂ := hSD (BP.emb C.p + ε • z.1) (BP.emb C.p) (fun i => ?_) (fun i => ?_) (ε * R)
      (mul_pos hε hR).le (fun i => ?_)
    · intro j
      have h₃ : |(u - (Θ.der (Θ.θ z)).mulVec (BP.emb C.p + ε • z.1 - BP.emb C.p)) j| ≤
          δ / (2 * R) * (ε * R) := by
        have h₄ := h₂ j
        beta_reduce at h₄
        rwa [ht.2] at h₄
      rwa [add_sub_cancel_left, Matrix.mulVec_smul, hder] at h₃
    · simpa using (h₁ i).trans_lt hεδ'
    · simpa using hδ'
    · simpa using h₁ i
  refine h (z.1, ε⁻¹ • u) (hδW _ ?_) ε hε hεε₀ ⟨Θ.θ z, mem_of_mem_nhds hQ, ht, ?_⟩
  · rintro (i | j)
    · change |z.1 i - z.1 i| < δ
      simpa using hδ
    · have h₁ : (ε⁻¹ • u) j - z.2 j = ε⁻¹ * (u j - ε * z.2 j) := by
        simp only [Pi.smul_apply, smul_eq_mul]
        field_simp
      change |(ε⁻¹ • u) j - z.2 j| < δ
      rw [h₁, abs_mul, abs_of_pos (inv_pos.2 hε)]
      calc ε⁻¹ * |u j - ε * z.2 j| ≤ ε⁻¹ * (δ / (2 * R) * (ε * R)) :=
            mul_le_mul_of_nonneg_left (hu j) (inv_pos.2 hε).le
        _ = δ / 2 := by field_simp
        _ < δ := half_lt_self hδ
  · simp [u, smul_inv_smul₀ hε.ne']

end P0010
