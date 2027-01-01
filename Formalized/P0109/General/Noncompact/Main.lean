module

public import Formalized.P0109.General.Criterion
public import Formalized.P0109.General.Criterion.RegularFunctions
public import Formalized.P0109.General.Noncompact.RankOne
import Formalized.P0109.General.Noncompact.FiniteOrbits
import Formalized.P0109.General.Noncompact.Split

/-!
# Groups with a semisimple quotient whose Killing form is not negative definite

Let `Q` be a definably connected tame group with a definable homomorphism `φ` to the automorphism
group of a semisimple Lie algebra `𝔰` over a definable real closed field, such that the image has
finite index and the Killing form of `𝔰` takes a positive value. We show that `Q` is `Nice`, if all
tame groups of smaller dimension are (`nice_of_hasNoncompactQuotient`).

There is a split element `h ≠ 0` of `𝔰`. Let `H` be the preimage in `Q` of the parabolic subgroup
`stab (eig h (Iic 0))`. We use the criterion `nice_of_linked` for `H` and finitely many subgroups
`K i`. In rank at least two, these are the preimages of the parabolic subgroups of
`Noncompact.exists_parabolics`, and in rank one they are the preimages of the opposite parabolic
subgroup and of the group of the even part. If `B` is the intersection of all `K i`, then
finitely many double cosets of `H` and `B` cover the points of `Q` where some regular functions do
not vanish.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set Module
open scoped Pointwise

universe u v w

namespace P0109.General

open Noncompact

/-! ### Regular functions for the big cell -/

section Regular

variable {F 𝔰 Q : Type*} [Field F] [LieRing 𝔰] [LieAlgebra F 𝔰] [Module.Finite F 𝔰] [Group Q]
  (φ : Q →* (𝔰 ≃ₗ⁅F⁆ 𝔰))

/-- Let `T q` be `φ q` or `(φ q)⁻¹`. For complementary subspaces `p` and `n` there is a regular
function `a ≠ 0` such that `T q` maps no element `x ≠ 0` of `p` to `n` if `a q ≠ 0`. -/
private theorem exists_regular_aux {p n : Submodule F 𝔰} (hpn : IsCompl p n)
    {T : Q → 𝔰 ≃ₗ⁅F⁆ 𝔰} (hT : IsRegularMap φ fun q => autToEnd (T q)) (hT1 : T 1 = 1) :
    ∃ a ∈ regularFunctions φ, a ≠ 0 ∧ ∀ q, a q ≠ 0 → ∀ x ∈ p, T q x ∈ n → x = 0 := by
  -- The projections to the two subspaces.
  let P : Module.End F 𝔰 := LinearMap.ofIsCompl hpn p.subtype 0
  let N : Module.End F 𝔰 := LinearMap.ofIsCompl hpn 0 n.subtype
  have hPp : ∀ x ∈ p, P x = x := fun x hx => LinearMap.ofIsCompl_apply_left hpn ⟨x, hx⟩
  have hPn : ∀ x ∈ n, P x = 0 := fun x hx => LinearMap.ofIsCompl_apply_right hpn ⟨x, hx⟩
  have hNp : ∀ x ∈ p, N x = 0 := fun x hx => LinearMap.ofIsCompl_apply_left hpn ⟨x, hx⟩
  have hNn : ∀ x ∈ n, N x = x := fun x hx => LinearMap.ofIsCompl_apply_right hpn ⟨x, hx⟩
  have hPN : P + N = 1 := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1
      (hpn.sup_eq_top ▸ Submodule.mem_top : x ∈ p ⊔ n)
    rw [LinearMap.add_apply, map_add, map_add, hPp y hy, hPn z hz, hNp y hy, hNn z hz, add_zero,
      zero_add]
    rfl
  let a : Q → F := fun q => LinearMap.det (autToEnd (T q) * P + N)
  have ha1 : a 1 = 1 := by
    have h₁ : autToEnd (1 : 𝔰 ≃ₗ⁅F⁆ 𝔰) = 1 := rfl
    change LinearMap.det (autToEnd (T 1) * P + N) = 1
    rw [hT1, h₁, one_mul, hPN, map_one]
  refine ⟨a, ((hT.mul (.const P)).add (.const N)).det, fun h₀ => ?_, fun q hq x hx hxn => ?_⟩
  · rw [h₀] at ha1
    exact zero_ne_one ha1
  · have h₁ : (autToEnd (T q) * P + N) (x - T q x) = 0 := by
      have e₁ : P (x - T q x) = x := by rw [map_sub, hPp x hx, hPn _ hxn, sub_zero]
      have e₂ : N (x - T q x) = -T q x := by rw [map_sub, hNp x hx, hNn _ hxn, zero_sub]
      rw [LinearMap.add_apply, mul_apply_eq_comp, e₁, e₂, autToEnd_apply, add_neg_cancel]
    have h₂ : x - T q x = 0 := by
      have h₃ := LinearEquiv.injective (LinearMap.equivOfDetNeZero _ hq)
      exact h₃ (h₁.trans (map_zero _).symm)
    refine Submodule.disjoint_def.1 hpn.disjoint x hx ?_
    rwa [sub_eq_zero.1 h₂]

/-- For complementary subspaces `p` and `n` there is a regular function `a ≠ 0` such that `φ q` maps
no element `x ≠ 0` of `p` to `n` if `a q ≠ 0`. -/
theorem exists_regular_of_isCompl {p n : Submodule F 𝔰} (hpn : IsCompl p n) :
    ∃ a ∈ regularFunctions φ, a ≠ 0 ∧ ∀ q, a q ≠ 0 → ∀ x ∈ p, φ q x ∈ n → x = 0 :=
  exists_regular_aux φ hpn isRegularMap_coe (map_one φ)

/-- The same for the inverse of `φ q`. -/
theorem exists_regular_of_isCompl_inv {p n : Submodule F 𝔰} (hpn : IsCompl p n) :
    ∃ a ∈ regularFunctions φ, a ≠ 0 ∧ ∀ q, a q ≠ 0 → ∀ x ∈ p, (φ q)⁻¹ x ∈ n → x = 0 := by
  obtain ⟨a, ha, ha0, h⟩ := exists_regular_aux φ hpn isRegularMap_inv (by simp)
  exact ⟨a, ha, ha0, fun q hq x hx hx' => h q hq x hx (by rwa [map_inv])⟩

end Regular

/-- The parabolic subgroup of a split element `x ≠ 0` does not contain all exponentials. -/
theorem exists_expAd_notMem_stab {F 𝔰 : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [LieRing 𝔰] [LieAlgebra F 𝔰] [Module.Finite F 𝔰] [LieAlgebra.IsKilling F 𝔰] {x : 𝔰}
    (hx : IsSplit F x) (hx0 : x ≠ 0) : ∃ z, expAd F z ∉ stab (eig x (Ici (0 : F))) := by
  -- There is an eigenvector with a negative eigenvalue.
  obtain ⟨c, hc, z, hz, hz0⟩ : ∃ c : F, c < 0 ∧ ∃ z ∈ eig x {c}, z ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h₁ : ∀ c : F, c ≠ 0 → eig x {c} = ⊥ := fun c hc => by
      rcases hc.lt_or_gt with h | h
      · exact (Submodule.eq_bot_iff _).2 (hcon c h)
      · refine (Submodule.eq_bot_iff _).2 fun X hX => ?_
        by_contra hX0
        obtain ⟨H, Y, t, -, hY⟩ := exists_isSl2Triple_of_mem_eig hx hc hX hX0
        exact t.f_ne_zero (hcon (-c) (neg_neg_of_pos h) Y hY)
    have h₂ : (⊤ : Submodule F 𝔰) ≤ eig x {(0 : F)} := by
      rw [← hx]
      exact eig_le_of_forall fun c _ hc => by
        by_contra h₀
        exact hc (h₁ c h₀)
    have h₃ : x ∈ LieAlgebra.center F 𝔰 := by
      rw [LieModule.mem_maxTrivSubmodule]
      intro v
      rw [← lie_skew, neg_eq_zero]
      simpa using mem_eig_singleton.1 (h₂ (Submodule.mem_top (x := v)))
    rw [LieAlgebra.center_eq_bot, LieSubmodule.mem_bot] at h₃
    exact hx0 h₃
  refine ⟨z, fun h => hz0 ?_⟩
  have h₁ : ⁅z, x⁆ = -(c • z) := by rw [← lie_skew, mem_eig_singleton.1 hz]
  have h₂ : expAd F z x = x - c • z := by
    rw [expAd_apply_of_lie_lie_eq_zero (isNilpotent_ad_of_mem_eig hc.ne hz) (by rw [h₁]; simp), h₁,
      sub_eq_add_neg]
  have h₃ : x ∈ eig x (Ici (0 : F)) := self_mem_eig (mem_Ici.2 le_rfl)
  have h₄ : c • z ∈ eig x (Ici (0 : F)) := by
    have h₅ := sub_mem h₃ ((h x).2 h₃)
    rwa [h₂, sub_sub_cancel] at h₅
  have h₅ : z ∈ eig x (Ici (0 : F)) := by
    have h₆ := Submodule.smul_mem _ c⁻¹ h₄
    rwa [inv_smul_smul₀ hc.ne] at h₆
  refine Submodule.disjoint_def.1 (disjoint_eig (Set.disjoint_left.2 fun d hd hd' => ?_)) z h₅ hz
  rw [mem_singleton_iff.1 hd'] at hd
  exact absurd hd (not_le.2 hc)

variable {L : Language.{u, v}} {M : Type w} [LinearOrder M] [DenselyOrdered M] [NoMinOrder M]
  [NoMaxOrder M] [L.IsOrdered] [L.Structure M] [L.OrderedStructure M] [L.IsOMinimal M]
  {Q : Type w} [Group Q] {D : L.InterpGroup M Q} {F : Type w} [Field F] [LinearOrder F]
  {C : DefField L M F} {𝔰 : Type w} [LieRing 𝔰] [LieAlgebra F 𝔰] {φ : Q →* (𝔰 ≃ₗ⁅F⁆ 𝔰)}

omit [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [L.IsOMinimal M] in
/-- The preimage of the stabilizer of a subspace is definable. -/
theorem isDefinable_comap_stab (hφ : IsSemisimpleQuotient C D φ) (p : Submodule F 𝔰) :
    D.IsDefinable (((stab p).comap φ : Subgroup Q) : Set Q) := by
  have := hφ.finite
  let := C.plotSpace
  have := C.isFieldSort
  let := vectorPlotSpace L M F 𝔰
  have : IsVectorSort L M F 𝔰 := isVectorSort_vectorPlotSpace
  have := IsVectorSort.isLieSort (L := L) (M := M) F (𝔰 := 𝔰)
  let := plots D
  have := isSort_plots D
  have hφ' := C.isDefinableRep_iff.1 hφ.isDefinableRep
  rw [isDefinable_iff_plots]
  change L.DefinableOver (univ : Set M) fun q : Q => ∀ x, φ q x ∈ p ↔ x ∈ p
  fun_prop

/-- **The common part of the two cases.** Let `h ≠ 0` be a split element, and let `K i` be finitely
many groups of automorphisms, one of them the parabolic subgroup `stab (eig h (Ici 0))`. Suppose
that their preimages in `Q` are definable, that none of them contains the image of `Q`, and that the
exponentials of the eigenvectors of `ad h` with eigenvalues `≠ 0` are products of a bounded number
of elements of these preimages. Suppose also that finitely many double cosets of the preimages of
`stab (eig h (Iic 0))` and of the intersection of the `K i` contain the points of `Q` at which some
regular functions do not vanish. Then `Q` is `Nice`. -/
theorem nice_of_bigCell (hD : IsTame D) (hc : IsDefinablyConnected D)
    (ih : ∀ (Q' : Type w) [Group Q'] (D' : L.InterpGroup M Q'), IsTame D' → dim D' < dim D →
      Nice D')
    (hφ : IsSemisimpleQuotient C D φ) {h : 𝔰} (hh : IsSplit F h) (h0 : h ≠ 0) {ι : Type*}
    [Finite ι] {K : ι → Subgroup (𝔰 ≃ₗ⁅F⁆ 𝔰)}
    (hKD : ∀ i, D.IsDefinable (((K i).comap φ : Subgroup Q) : Set Q))
    (hK : ∀ i, ∃ g ∈ φ.range, g ∉ K i) {i₀ : ι} (hi₀ : K i₀ = stab (eig h (Ici (0 : F)))) {N : ℕ}
    (hN : ∀ c : F, c ≠ 0 → ∀ z ∈ eig h {c}, ∃ q ∈ (⋃ i, ((K i).comap φ : Set Q)) ^ N,
      φ q = haveI := hφ.isStrictOrderedRing; expAd F z)
    {X : Set Q} (hX : X.Finite)
    (hcell : ∀ F' : Filter Q, (∀ a ∈ regularFunctions φ, a ≠ 0 → {q | a q ≠ 0} ∈ F') →
      {q | ∃ η ∈ (stab (eig h (Iic (0 : F)))).comap φ, ∃ x ∈ X, ∃ b ∈ ⨅ i, (K i).comap φ,
        q = η * x * b} ∈ F') : Nice D := by
  have := hφ.isStrictOrderedRing
  have := hφ.finite
  have := hφ.isKilling
  have := hφ.finiteIndex
  obtain ⟨F', hF'₁, hF'₂, hF'₃⟩ := exists_filter_regularFunctions hφ.isDefinableRep hc
  -- The small subgroups.
  have hIic : eig (-h) (Ici (0 : F)) = eig h (Iic (0 : F)) := by
    rw [eig_neg]
    congr 1
    ext c
    simp
  have hH : IsSmall D ((stab (eig h (Iic (0 : F)))).comap φ) := by
    refine isSmall_of_ne_top hD hc ih (isDefinable_comap_stab hφ _) fun h₀ => ?_
    obtain ⟨z, hz⟩ := exists_expAd_notMem_stab hh.neg (neg_ne_zero.2 h0)
    obtain ⟨q, hq⟩ := expAd_mem_of_finiteIndex φ.range z
    refine hz ?_
    rw [hIic, ← hq]
    exact Subgroup.mem_comap.1 (h₀ ▸ Subgroup.mem_top q)
  have hKs : ∀ i, IsSmall D ((K i).comap φ) := fun i => by
    refine isSmall_of_ne_top hD hc ih (hKD i) fun h₀ => ?_
    obtain ⟨_, ⟨q, rfl⟩, hq⟩ := hK i
    exact hq (Subgroup.mem_comap.1 (h₀ ▸ Subgroup.mem_top q))
  have hB : D.IsDefinable ((⨅ i, (K i).comap φ : Subgroup Q) : Set Q) := by
    have h₁ : ∀ i, letI := plots D; L.DefinableOver (univ : Set M) fun q : Q => φ q ∈ K i :=
      fun i => isDefinable_iff_plots.1 (hKD i)
    rw [isDefinable_iff_plots]
    let := plots D
    refine (DefinableOver.forall_finite h₁).congr' fun q => propext ?_
    simp
  -- The generation of `Q`.
  set 𝒦 : Set Q := ⋃ i, ((K i).comap φ : Set Q)
  have h1 : (1 : Q) ∈ 𝒦 := mem_iUnion.2 ⟨i₀, one_mem _⟩
  have hinv : 𝒦⁻¹ = 𝒦 := by
    ext q
    simp [𝒦]
  obtain ⟨a, ha, ha0, hacell⟩ := exists_regular_of_isCompl φ (hh.isCompl
    (I := Ici (0 : F)) (J := Iio (0 : F)) (by rw [← compl_Iio]; exact isCompl_compl.symm))
  let n₀ := {d : F | d < 0 ∧ eig h {d} ≠ ⊥}.ncard
  have hlist : ∀ l : List 𝔰, (∀ z ∈ l, ∃ d : F, d < 0 ∧ z ∈ eig h {d}) →
      ∃ q ∈ 𝒦 ^ (l.length * N), φ q = (l.map (expAd F)).prod := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨1, by simp, by simp⟩
    | cons z l ih' =>
      intro hl
      obtain ⟨q, hq, hq'⟩ := ih' fun z hz => hl z (List.mem_cons_of_mem _ hz)
      obtain ⟨d, hd, hz⟩ := hl z List.mem_cons_self
      obtain ⟨q₁, hq₁, hq₁'⟩ := hN d hd.ne z hz
      refine ⟨q₁ * q, ?_, by rw [map_mul, hq₁', hq', List.map_cons, List.prod_cons]⟩
      rw [List.length_cons, add_mul, one_mul, add_comm, pow_add]
      exact mul_mem_mul hq₁ hq
  have hU : ∀ q, a q ≠ 0 → q ∈ 𝒦 ^ (n₀ * N + 1) := by
    intro q hq
    obtain ⟨l, hl, hl', hl''⟩ := exists_prod_expAd_mul_mem_stab hh (hacell q hq)
    obtain ⟨q', hq', hq''⟩ := hlist l hl'
    have h₂ : q' * q ∈ 𝒦 := by
      refine mem_iUnion.2 ⟨i₀, ?_⟩
      change φ (q' * q) ∈ K i₀
      rwa [map_mul, hq'', hi₀]
    have h₃ : q'⁻¹ ∈ 𝒦 ^ (n₀ * N) := by
      rw [← hinv, inv_pow, Set.inv_mem_inv]
      exact pow_subset_pow_right h1 (Nat.mul_le_mul_right N hl) hq'
    rw [pow_succ, ← inv_mul_cancel_left q' q]
    exact mul_mem_mul h₃ h₂
  have hgen : 𝒦 ^ ((n₀ * N + 1) + (n₀ * N + 1)) = univ := by
    refine eq_univ_of_forall fun q => ?_
    obtain ⟨v, hv, hv'⟩ := hF'₁.nonempty_of_mem
      (Filter.inter_mem (hF'₃ a ha ha0) (hF'₂ q (hF'₃ a ha ha0)))
    rw [pow_add, ← inv_mul_cancel_left v q]
    refine mul_mem_mul ?_ (hU _ hv')
    rw [← hinv, inv_pow, Set.inv_mem_inv]
    exact hU v hv
  exact nice_of_linked F' hF'₂ hH hKs i₀ (fun i => .single ⟨_, X, hB, iInf_le _ i₀, iInf_le _ i, hX,
    hcell F' hF'₃⟩) hgen

/-- Products of `N` elements of the image of `Q` that lie in the groups `K i` can be lifted to
products of `N` elements of the preimages. -/
private theorem exists_lift_of_mem_pow {G : Type*} [Group G] {φ : Q →* G} {ι : Type*}
    {K : ι → Subgroup G} {N : ℕ} {g : G} (hg : g ∈ {g | g ∈ φ.range ∧ ∃ i, g ∈ K i} ^ N) :
    ∃ q ∈ (⋃ i, ((K i).comap φ : Set Q)) ^ N, φ q = g := by
  have h₁ : {g | g ∈ φ.range ∧ ∃ i, g ∈ K i} = φ '' ⋃ i, ((K i).comap φ : Set Q) := by
    ext g
    constructor
    · rintro ⟨⟨q, rfl⟩, i, hi⟩
      exact ⟨q, mem_iUnion.2 ⟨i, hi⟩, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 hq
      exact ⟨⟨q, rfl⟩, i, hi⟩
  rw [h₁, ← Set.image_pow] at hg
  exact hg

/-- **Rank at least two.** -/
theorem nice_of_higherRank (hD : IsTame D) (hc : IsDefinablyConnected D)
    (ih : ∀ (Q' : Type w) [Group Q'] (D' : L.InterpGroup M Q'), IsTame D' → dim D' < dim D →
      Nice D')
    (hφ : IsSemisimpleQuotient C D φ) {𝔞 : Submodule F 𝔰} (h𝔞 : IsMaxSplit 𝔞)
    (hrank : ∀ x : 𝔞, Submodule.span F {x} ≠ ⊤) : Nice D := by
  have := hφ.isStrictOrderedRing
  have := hφ.finite
  have := hφ.isKilling
  have := hφ.finiteIndex
  have hS := expAd_mem_of_finiteIndex (F := F) φ.range
  obtain ⟨h, s, hs, hhs, hs₁, hs₂, N, hN⟩ := exists_parabolics h𝔞 hrank φ.range hS
  have := hs.to_subtype
  obtain ⟨h0, hh⟩ := hs₁ h hhs
  refine nice_of_bigCell hD hc ih hφ hh h0 (ι := s) (K := fun x => stab (eig (x : 𝔰) (Ici (0 : F))))
    (fun x => isDefinable_comap_stab hφ _) (fun x => ?_) (i₀ := ⟨h, hhs⟩) rfl (N := N)
    (fun c hc z hz => ?_) (finite_singleton (1 : Q)) fun F' hF' => ?_
  · obtain ⟨z, hz⟩ := exists_expAd_notMem_stab (hs₁ x x.2).2 (hs₁ x x.2).1
    exact ⟨_, hS z, hz⟩
  · refine exists_lift_of_mem_pow (pow_subset_pow_left ?_ (hN c hc z hz))
    rintro g ⟨hg, x, hx, hgx⟩
    exact ⟨hg, ⟨x, hx⟩, hgx⟩
  -- The big cell for `-h`, applied to the inverse.
  · have hIic : eig (-h) (Ici (0 : F)) = eig h (Iic (0 : F)) := by
      rw [eig_neg]
      congr 1
      ext c
      simp
    have hIoi : eig (-h) (Iio (0 : F)) = eig h (Ioi (0 : F)) := by
      rw [eig_neg]
      congr 1
      ext c
      simp
    obtain ⟨a, ha, ha0, hacell⟩ := exists_regular_of_isCompl_inv φ (hh.isCompl
      (I := Iic (0 : F)) (J := Ioi (0 : F)) (by rw [← compl_Iic]; exact isCompl_compl))
    refine Filter.mem_of_superset (hF' a ha ha0) fun q hq => ?_
    obtain ⟨l, -, hl, hl'⟩ := exists_prod_expAd_mul_mem_stab hh.neg (g := (φ q)⁻¹) (by
      rw [hIic, hIoi]
      exact hacell q hq)
    rw [hIic] at hl'
    have hlS : (l.map (expAd F)).prod ∈ φ.range := Subgroup.list_prod_mem _ fun g hg => by
      obtain ⟨z, -, rfl⟩ := List.mem_map.1 hg
      exact hS z
    obtain ⟨b, hb⟩ := hlS
    refine ⟨q * b⁻¹, ?_, 1, rfl, b, ?_, by group⟩
    · rw [Subgroup.mem_comap, map_mul, map_inv, hb]
      have h₁ := inv_mem hl'
      rwa [mul_inv_rev, inv_inv] at h₁
    · refine Subgroup.mem_iInf.2 fun x => ?_
      rw [Subgroup.mem_comap, hb]
      refine Subgroup.list_prod_mem _ fun g hg => ?_
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hg
      obtain ⟨d, hd, hzd⟩ := hl z hz
      refine hs₂ x x.2 (-d) (neg_pos.2 hd) z ?_
      rw [eig_neg] at hzd
      refine eig_mono (fun c hc => ?_) hzd
      rw [mem_singleton_iff, ← mem_singleton_iff.1 hc, neg_neg]

/-- **Rank one.** -/
theorem nice_of_rankOne (hD : IsTame D) (hc : IsDefinablyConnected D)
    (ih : ∀ (Q' : Type w) [Group Q'] (D' : L.InterpGroup M Q'), IsTame D' → dim D' < dim D →
      Nice D')
    (hφ : IsSemisimpleQuotient C D φ) {h : 𝔰}
    (hr : haveI := hφ.isStrictOrderedRing; IsRankOne (F := F) h) : Nice D := by
  have := hφ.isStrictOrderedRing
  have := hφ.finite
  have := hφ.isKilling
  have := hφ.finiteIndex
  have hS := expAd_mem_of_finiteIndex (F := F) φ.range
  obtain ⟨X₀, hX₀, hX₀0, -⟩ := hr.exists_ne_zero
  have hdisj : ∀ {I J : Set F} {x : 𝔰}, Disjoint I J → x ∈ eig h I → x ∈ eig h J → x = 0 :=
    fun hIJ hx hx' => Submodule.disjoint_def.1 (disjoint_eig hIJ) _ hx hx'
  have h0 : h ≠ 0 := fun h₀ => hX₀0 <| by
    have h₁ := mem_eig_singleton.1 hX₀
    rwa [h₀, zero_lie, one_smul, eq_comm] at h₁
  -- Finitely many orbits on the eigenspace for the eigenvalue `1`.
  obtain ⟨T, hT, hT₁, hT₂⟩ := exists_finite_orbits hφ (h := h) fun X hX hX0 z hz => by
    obtain ⟨y, hy, hy'⟩ := hr.exists_lie_eq X (mem_eig_singleton.2 (by rwa [one_smul])) hX0 z
      (mem_eig_singleton.2 (by rwa [one_smul]))
    exact ⟨y, by simpa using mem_eig_singleton.1 hy, hy'⟩
  choose x hx using hS
  refine nice_of_bigCell hD hc ih hφ hr.isSplit h0 (ι := Bool)
    (K := fun i => bif i then stab (eig h (Ici (0 : F))) else evenGroup (F := F) h)
    (fun i => ?_) (fun i => ?_) (i₀ := true) rfl (N := 3) (fun c hc z hz => ?_) (hT.image x)
    fun F' hF' => ?_
  · cases i with
    | true => exact isDefinable_comap_stab hφ _
    | false =>
      have h₁ := isDefinable_iff_plots.1 (isDefinable_comap_stab hφ (eig h ({-2, 0, 2} : Set F)))
      have h₂ := isDefinable_iff_plots.1 (isDefinable_comap_stab hφ (eig h ({-1, 1} : Set F)))
      rw [isDefinable_iff_plots]
      let := plots D
      exact h₁.and h₂
  · cases i with
    | true =>
      obtain ⟨z, hz⟩ := exists_expAd_notMem_stab hr.isSplit h0
      exact ⟨_, ⟨x z, hx z⟩, hz⟩
    | false =>
      -- `exp (ad X₀)` maps `h` to `h - X₀`.
      refine ⟨_, ⟨x X₀, hx X₀⟩, fun h₁ => hX₀0 ?_⟩
      have h₂ : ⁅X₀, h⁆ = -X₀ := by rw [← lie_skew, mem_eig_singleton.1 hX₀, one_smul]
      have h₃ : expAd F X₀ h = h - X₀ := by
        rw [expAd_apply_of_lie_lie_eq_zero (isNilpotent_ad_of_mem_eig (one_ne_zero (α := F)) hX₀)
          (by rw [h₂]; simp), h₂, sub_eq_add_neg]
      have h₄ : h ∈ eig h ({-2, 0, 2} : Set F) := self_mem_eig (by simp)
      have h₅ := sub_mem h₄ ((h₁.1 h).2 h₄)
      rw [h₃, sub_sub_cancel] at h₅
      refine hdisj (Set.disjoint_left.2 fun c hc hc' => ?_) h₅ hX₀
      rw [mem_singleton_iff.1 hc'] at hc
      rcases hc with h₆ | h₆ | h₆ <;> norm_num at h₆
  · refine exists_lift_of_mem_pow (pow_subset_pow_left ?_
      (hr.expAd_mem_pow (S := φ.range) (fun z => ⟨x z, hx z⟩) hc hz))
    rintro g ⟨hg, hg' | hg'⟩
    · exact ⟨hg, true, hg'⟩
    · exact ⟨hg, false, hg'⟩
  · obtain ⟨a, ha, ha0, hacell⟩ := exists_regular_of_isCompl_inv φ (hr.isSplit.isCompl
      (I := Iic (0 : F)) (J := Ioi (0 : F)) (by rw [← compl_Iic]; exact isCompl_compl))
    -- A regular function that vanishes if the factor for the eigenvalue `1` is missing.
    obtain ⟨E, hE, hE'⟩ := hr.exists_projection
    obtain ⟨ℓ, hℓ, hℓ'⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
      (IsRankOne.apply_projection_notMem hE hE' hX₀ hX₀0) inferInstance
    let a' : Q → F := fun q => ℓ ((autToEnd (φ q) * E * autToEnd (φ q⁻¹)) h)
    have ha' : a' ∈ regularFunctions φ :=
      ((isRegularMap_coe.mul (.const E)).mul isRegularMap_inv) ℓ h
    have ha'q : ∀ q, a' q = ℓ (φ q (E ((φ q)⁻¹ h))) := fun q => by
      rw [← map_inv]
      rfl
    have ha'0 : a' ≠ 0 := fun h₀ => hℓ <| by
      have h₁ := congrFun h₀ (x X₀)
      rwa [ha'q, hx] at h₁
    refine Filter.mem_of_superset (Filter.inter_mem (hF' a ha ha0) (hF' a' ha' ha'0)) ?_
    rintro q ⟨hq, hq'⟩
    obtain ⟨η, hη, z₁, hz₁, z₂, hz₂, hq₁⟩ := hr.exists_mul_expAd_mul_expAd (hacell q hq)
    have hz₁0 : z₁ ≠ 0 := fun h₀ => hq' <| by
      rw [h₀, expAd_zero, mul_one] at hq₁
      have h₁ := hr.apply_projection_mem hE hE' hη hz₂ hq₁
      have h₂ := Submodule.mem_map_of_mem (f := ℓ) h₁
      rw [hℓ', Submodule.mem_bot] at h₂
      exact (ha'q q).trans h₂
    obtain ⟨X, hX, r, hr₁, hr₂⟩ := hT₂ z₁ (by simpa using mem_eig_singleton.1 hz₁) hz₁0
    -- `exp (ad z₁)` is conjugate to one of finitely many elements.
    have h₁ : expAd F z₁ = φ r * expAd F X * (φ r)⁻¹ := by
      rw [mul_expAd, hr₂, mul_inv_cancel_right]
    have h₂ : φ q = η * φ r * expAd F X * ((φ r)⁻¹ * expAd F z₂) := by
      rw [hq₁, h₁]
      group
    refine ⟨q * (r⁻¹ * x z₂)⁻¹ * (x X)⁻¹, ?_, x X, mem_image_of_mem x hX, r⁻¹ * x z₂, ?_, by group⟩
    · have h₃ : φ (q * (r⁻¹ * x z₂)⁻¹ * (x X)⁻¹) = η * φ r := by
        simp only [map_mul, map_inv, hx, h₂]
        group
      rw [Subgroup.mem_comap, h₃]
      exact mul_mem hη (mem_stab_eig_of_apply_eq hr₁ _)
    · refine Subgroup.mem_iInf.2 fun i => ?_
      rw [Subgroup.mem_comap, map_mul, map_inv, hx]
      cases i with
      | true =>
        exact mul_mem (inv_mem (mem_stab_eig_of_apply_eq hr₁ _)) (expAd_mem_stab fun y hy =>
          lie_mem_eig hz₂ hy fun a ha b hb => by
            rw [mem_singleton_iff.1 ha]
            exact add_nonneg two_pos.le hb)
      | false =>
        exact mul_mem (inv_mem ⟨mem_stab_eig_of_apply_eq hr₁ _, mem_stab_eig_of_apply_eq hr₁ _⟩)
          (hr.expAd_mem_evenGroup (.inl rfl) hz₂)

/-- **Groups with a semisimple quotient whose Killing form takes a positive value.** -/
theorem nice_of_hasNoncompactQuotient (hD : IsTame D) (hc : IsDefinablyConnected D)
    (h : HasNoncompactQuotient D)
    (ih : ∀ (Q' : Type w) [Group Q'] (D' : L.InterpGroup M Q'), IsTame D' → dim D' < dim D →
      Nice D') : Nice D := by
  obtain ⟨F, _, _, C, 𝔰, _, _, φ, hφ, x, hx⟩ := h
  have := hφ.isStrictOrderedRing
  have := hφ.isRealClosed
  have := hφ.finite
  have := hφ.isKilling
  obtain ⟨h, h0, hh⟩ := exists_isSplit_ne_zero hx
  obtain ⟨𝔞, h𝔞, hh𝔞⟩ := exists_isMaxSplit hh
  by_cases hrank : ∀ y : 𝔞, Submodule.span F {y} ≠ ⊤
  · exact nice_of_higherRank hD hc ih hφ h𝔞 hrank
  · push Not at hrank
    obtain ⟨y, hy⟩ := hrank
    have hy0 : y ≠ 0 := fun h₀ => h0 <| by
      have h₁ : (⟨h, hh𝔞⟩ : 𝔞) ∈ Submodule.span F {y} := hy ▸ Submodule.mem_top
      rw [h₀, Submodule.span_zero_singleton, Submodule.mem_bot] at h₁
      exact congrArg Subtype.val h₁
    obtain ⟨h', hr⟩ := exists_isRankOne h𝔞 hy0 hy
    exact nice_of_rankOne hD hc ih hφ hr

end P0109.General
