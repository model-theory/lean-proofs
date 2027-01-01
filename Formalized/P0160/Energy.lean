module

public import Formalized.P0160.FamilySymmetry
public import Formalized.P0160.LinearForms

/-!
# The mutual energy of the points for two positions

Let `T` be a field of elements with the position `0`. We say that the integrals over `T` are
symmetric if for finitely many functions `z i` of the position with constants in `T` the integral of
`log (max i, |z i p|)` is the same for positions `p` on both sides of `0` (`P0160.System.IsSymm`).

Let `P r` be finitely many points of a curve over the common field of all positions, as in
`P0160.System.RationalPoints`. Let `E p q` be the sum of the integrals of the functions that measure
how near the images of the points for the positions `p` and `q` are, over the places that are
trivial on the field of the position `0`. If the integrals are symmetric for smaller intervals, over
fields that contain the images of the points for a fixed position outside of the smaller interval,
then `E p q` is the same for all pairs of different positions
(`P0160.System.RationalPoints.exists_energy_eq`).
-/

@[expose] public section

open P0102 MeasureTheory Function

universe w

namespace P0160

section Near

variable {L : Type*} [Field L] {v : AbsoluteValue L ℝ}

theorem abv_sub_eq_of_lt (hv : IsNonarchimedean v) {c d : L} (h : v c < v d) : v (c - d) = v d := by
  refine le_antisymm ?_ ?_
  · rw [sub_eq_add_neg]
    refine (hv _ _).trans ?_
    rw [v.map_neg]
    exact max_le h.le le_rfl
  · have h1 := hv c (-(c - d))
    rw [show c + -(c - d) = d by ring, v.map_neg] at h1
    exact (le_max_iff.1 h1).resolve_left (not_le.2 h)

/-- How near two points are, if one of them is integral. -/
theorem near_eq (hv : IsNonarchimedean v) {x y : Fin 2 → L} (hxy : x ≠ y)
    (h : (v (x 0) ≤ 1 ∧ v (x 1) ≤ 1) ∨ (v (y 0) ≤ 1 ∧ v (y 1) ≤ 1)) :
    max 0 (-Real.log (max (v (x 0 - y 0)) (v (x 1 - y 1)))) =
      Real.log (max 1 (max (v (x 0)) (v (x 1)))) + Real.log (max 1 (max (v (y 0)) (v (y 1)))) -
        Real.log (max (v (x 0 - y 0)) (v (x 1 - y 1))) := by
  have key {x y : Fin 2 → L} (hxy : x ≠ y) (h : v (x 0) ≤ 1 ∧ v (x 1) ≤ 1) :
      max 0 (-Real.log (max (v (x 0 - y 0)) (v (x 1 - y 1)))) =
        Real.log (max 1 (max (v (x 0)) (v (x 1)))) + Real.log (max 1 (max (v (y 0)) (v (y 1)))) -
          Real.log (max (v (x 0 - y 0)) (v (x 1 - y 1))) := by
    have hpos : 0 < max (v (x 0 - y 0)) (v (x 1 - y 1)) := by
      by_contra hcon
      rw [not_lt] at hcon
      have h2 := v.eq_zero.1 (le_antisymm ((le_max_left _ _).trans hcon) (v.nonneg _))
      have h3 := v.eq_zero.1 (le_antisymm ((le_max_right _ _).trans hcon) (v.nonneg _))
      refine hxy (funext fun k => ?_)
      fin_cases k
      exacts [sub_eq_zero.1 h2, sub_eq_zero.1 h3]
    rw [max_eq_left (max_le h.1 h.2), Real.log_one, zero_add]
    have hle (k : Fin 2) (hk : v (x k) ≤ 1) : v (x k - y k) ≤ max 1 (v (y k)) := by
      rw [sub_eq_add_neg]
      refine (hv _ _).trans ?_
      rw [v.map_neg]
      exact max_le_max hk le_rfl
    by_cases hy : max (v (y 0)) (v (y 1)) ≤ 1
    · rw [max_eq_left hy, Real.log_one, zero_sub, max_eq_right]
      refine neg_nonneg.2 (Real.log_nonpos hpos.le (max_le ((hle 0 h.1).trans ?_)
        ((hle 1 h.2).trans ?_)))
      · exact max_le le_rfl ((le_max_left _ _).trans hy)
      · exact max_le le_rfl ((le_max_right _ _).trans hy)
    · rw [not_le] at hy
      have h1 : max (v (x 0 - y 0)) (v (x 1 - y 1)) = max (v (y 0)) (v (y 1)) := by
        refine le_antisymm (max_le ((hle 0 h.1).trans ?_) ((hle 1 h.2).trans ?_)) ?_
        · exact max_le hy.le (le_max_left _ _)
        · exact max_le hy.le (le_max_right _ _)
        · rcases le_total (v (y 0)) (v (y 1)) with h2 | h2
          · rw [max_eq_right h2] at hy ⊢
            rw [← abv_sub_eq_of_lt hv (h.2.trans_lt hy)]
            exact le_max_right _ _
          · rw [max_eq_left h2] at hy ⊢
            rw [← abv_sub_eq_of_lt hv (h.1.trans_lt hy)]
            exact le_max_left _ _
      rw [h1, max_eq_right hy.le, sub_self, max_eq_left]
      exact neg_nonpos.2 (Real.log_nonneg hy.le)
  rcases h with h | h
  · exact key hxy h
  · have h1 := key hxy.symm h
    rw [v.map_sub (y 0), v.map_sub (y 1)] at h1
    rw [h1]
    ring

end Near

namespace System

variable {e : ℝ} {S : System.{w} e} {a b : ℚ} {T : Subfield S.L}

/-- The integrals of the functions of the position with constants in `T` are symmetric. -/
def IsSymm (R : S.H.Repr) (a b : ℚ) (T : Subfield S.L) : Prop :=
  ∀ {k : ℕ} (z : Fin k → Pos a b → S.L), (∀ i, z i ∈ rep S a b T) → ∀ p q : Pos a b, 0 < p.1 →
    q.1 < 0 → ∫ w, Real.log (⨆ i, R.abv w (z i p)) ∂R.ν = ∫ w, Real.log (⨆ i, R.abv w (z i q)) ∂R.ν

variable [Countable S.L] (R : S.H.Repr)

open Classical in
/-- Symmetry of the integral over the places that are trivial on a given field of elements with the
position `0`. -/
theorem IsSymm.integral_trivial_eq {R : S.H.Repr} (hS : S.IsClosed) (h0 : a < 0 ∧ 0 < b)
    (hT : T ≤ S.sector a b {0}) (h : IsSymm R a b T) {L₀ : Subfield S.L}
    (hL₀ : L₀ ≤ S.sector a b {0}) {k : ℕ} {z : Fin k → Pos a b → S.L}
    (hz : ∀ i, z i ∈ rep S a b T) {p q : Pos a b} (hp : 0 < p.1) (hq : q.1 < 0) :
    ∫ w, (if ∀ c ∈ L₀, lg R w c = 0 then Real.log (⨆ i, R.abv w (z i p)) else 0) ∂R.ν =
      ∫ w, (if ∀ c ∈ L₀, lg R w c = 0 then Real.log (⨆ i, R.abv w (z i q)) else 0) ∂R.ν := by
  obtain ⟨d, hd⟩ := exists_surjective_nat L₀
  have hiff (w) : (∀ c ∈ L₀, lg R w c = 0) ↔ ¬ ∃ i, lg R w (d i) ≠ 0 := by
    push Not
    refine ⟨fun h i => h _ (d i).2, fun h c hc => ?_⟩
    obtain ⟨i, hi⟩ := hd ⟨c, hc⟩
    have h1 := h i
    rwa [hi] at h1
  have hset : MeasurableSet {w | ∃ i, lg R w (d i) ≠ 0} := by
    have h1 : {w | ∃ i, lg R w (d i) ≠ 0} = ⋃ i, {w | lg R w (d i) = 0}ᶜ := by
      ext w
      simp
    rw [h1]
    exact MeasurableSet.iUnion fun i => (measurable_lg R _ (measurableSet_singleton 0)).compl
  have key (p : Pos a b) : ∫ w, (if ∀ c ∈ L₀, lg R w c = 0 then
      Real.log (⨆ i, R.abv w (z i p)) else 0) ∂R.ν = ∫ w, Real.log (⨆ i, R.abv w (z i p)) ∂R.ν -
        ∫ w, (if ∃ i, lg R w (d i) ≠ 0 then Real.log (⨆ i, R.abv w (z i p)) else 0) ∂R.ν := by
    have hi := integrable_log_iSup R fun i => z i p
    have hi' : Integrable (fun w => if ∃ i, lg R w (d i) ≠ 0 then
        Real.log (⨆ i, R.abv w (z i p)) else 0) R.ν := by
      have h1 := hi.indicator hset
      refine h1.congr (.of_forall fun w => ?_)
      rw [Set.indicator_apply]
      rfl
    rw [← integral_sub hi hi']
    refine integral_congr_ae (.of_forall fun w => ?_)
    simp only [hiff]
    by_cases h1 : ∃ i, lg R w (d i) ≠ 0
    · rw [ite_eq_right (not_not.2 h1), ite_eq_left h1, sub_self]
    · rw [ite_eq_left h1, ite_eq_right h1, sub_zero]
  rw [key p, key q, h z hz p q hp hq, integral_of_exists_ne_zero_eq R hS h0
    (fun i => rep_mono hT (hz i)) hp hq fun i => hL₀ (d i).2]

omit [Countable S.L] in
theorem sector_le_sector {a' b' : ℚ} (ha : a ≤ a') (hb : b' ≤ b) (J : Finset ℚ) :
    S.sector a b J ≤ S.sector a' b' J := fun _ ⟨F, hF, hc⟩ =>
  ⟨F, fun f hf => (hF f hf).imp (fun h => h.trans_le ha) fun h => hb.trans_lt h, hc⟩

omit [Countable S.L] in
theorem integrable_log_size (c d : S.L) :
    Integrable (fun w => Real.log (max 1 (max (R.abv w c) (R.abv w d)))) R.ν := by
  refine (integrable_log_iSup R ![1, c, d]).congr (.of_forall fun w => congrArg Real.log ?_)
  refine le_antisymm (ciSup_le fun j => ?_) (max_le ?_ (max_le ?_ ?_))
  · fin_cases j
    · exact le_max_of_le_left (map_one _).le
    · exact le_max_of_le_right (le_max_left _ _)
    · exact le_max_of_le_right (le_max_right _ _)
  · rw [← map_one (R.abv w)]
    exact le_ciSup (f := fun j : Fin 3 => R.abv w ((![1, c, d] : Fin 3 → S.L) j))
      (Set.finite_range _).bddAbove 0
  · exact le_ciSup (f := fun j : Fin 3 => R.abv w ((![1, c, d] : Fin 3 → S.L) j))
      (Set.finite_range _).bddAbove 1
  · exact le_ciSup (f := fun j : Fin 3 => R.abv w ((![1, c, d] : Fin 3 → S.L) j))
      (Set.finite_range _).bddAbove 2

namespace RationalPoints

variable {Γ : GenericPoint S a b T} {𝔄 : Amalgam S a b T} (𝔓 : RationalPoints Γ 𝔄)

/-- The position `p` in the larger interval. -/
def extendPos {a' b' : ℚ} (ha : a ≤ a') (hb : b' ≤ b) (p : Pos a' b') : Pos a b :=
  ⟨p, ⟨ha.trans_lt p.2.1.1, p.2.1.2.trans_le hb⟩, p.2.2⟩

open Classical in
/-- The sum of the functions that measure how near the points for the position `q` are to one point
for the position `p`, at almost every place. -/
theorem ae_sum_nearTrivial_eq (hS : S.IsClosed) (h0 : a < 0 ∧ 0 < b) (hT : T ≤ S.sector a b {0})
    {Y : CurveFamily S a b (Fin 𝔓.s)} (hY : ∀ (p : Pos a b) r k, Y.pt (p.1, r) k = 𝔓.pt p r k)
    {p q : Pos a b} (hpq : p ≠ q) (r : Fin 𝔓.s) :
    ∀ᵐ w ∂R.ν, ∑ r', Y.nearTrivial R (p.1, r) (q.1, r') w =
      (if ∀ c ∈ S.sector a b {0}, lg R w c = 0 then
        Real.log (⨆ j, R.abv w (𝔓.sizeFun 1 j q)) else 0) +
      (if ∀ c ∈ S.sector a b {0}, lg R w c = 0 then
        𝔓.s * Real.log (max 1 (max (R.abv w (𝔓.pt p r 0)) (R.abv w (𝔓.pt p r 1)))) else 0) -
      (if ∀ c ∈ S.sector a b {0}, lg R w c = 0 then
        Real.log (⨆ j, R.abv w (𝔓.distFun 1 (𝔓.pt p r) j q)) else 0) := by
  have hpq' : p.1 ≠ q.1 := fun h => hpq (Subtype.ext h)
  filter_upwards [ae_isTrivial_insert_or R h0 (J := {p.1}) (J' := {q.1}) (by
    intro i hi
    rcases Finset.mem_union.1 hi with hi | hi
    · rw [Finset.mem_singleton.1 hi]
      exact p.2.1
    · rw [Finset.mem_singleton.1 hi]
      exact q.2.1) (by
    simp only [Finset.mem_union, Finset.mem_singleton, not_or]
    exact ⟨p.2.2.symm, q.2.2.symm⟩) (Finset.disjoint_singleton.2 hpq')] with w hw
  have hpt (p : Pos a b) (r) : Y.pt (p.1, r) = 𝔓.pt p r := funext (hY p r)
  by_cases h : ∀ c ∈ S.sector a b {0}, lg R w c = 0
  · simp only [ite_eq_left h]
    have hv : IsNonarchimedean (R.abv w) := IsTrivial.isNonarchimedean (J := {0}) h
    have hne (r') : 𝔓.pt p r ≠ 𝔓.pt q r' := fun h1 => by
      have h2 := Y.pt_ne h0 (x := (p.1, r)) (y := (q.1, r')) p.2 q.2 hpq'
      rw [hpt, hpt, h1] at h2
      exact h2 rfl
    have hint {p : Pos a b} (hp : IsTrivial R a b {0, p.1} w) (r k) :
        R.abv w (𝔓.pt p r k) ≤ 1 :=
      hp.abv_le_one (acomp_le_sector hS hT _ (𝔄.θ_mem p _))
    have h1 (r') : Y.nearTrivial R (p.1, r) (q.1, r') w =
        Real.log (max 1 (max (R.abv w (𝔓.pt p r 0)) (R.abv w (𝔓.pt p r 1)))) +
          Real.log (max 1 (max (R.abv w (1 * 𝔓.pt q r' 0)) (R.abv w (1 * 𝔓.pt q r' 1)))) -
            Real.log (max (R.abv w (𝔓.pt p r 0 - 𝔓.pt q r' 0))
              (R.abv w (1 * (𝔓.pt p r 1 - 𝔓.pt q r' 1)))) := by
      rw [CurveFamily.nearTrivial, ite_eq_left (show IsTrivial R a b {0} w from h), ptNear, ptDist,
        hpt, hpt]
      simp only [one_mul]
      refine near_eq hv (hne r') ?_
      rcases hw h with h2 | h2
      · exact .inl ⟨hint h2 _ _, hint h2 _ _⟩
      · exact .inr ⟨hint h2 _ _, hint h2 _ _⟩
    simp only [h1]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, 𝔓.log_iSup_sizeFun _ hv,
      𝔓.log_iSup_distFun _ hv one_ne_zero hne, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  · simp only [ite_eq_right h, add_zero, sub_zero]
    exact Finset.sum_eq_zero fun r' _ => ite_eq_right h

/-- The energy does not change if one of the positions crosses `0`, but not the other position. -/
theorem sum_integral_nearTrivial_eq (hS : S.IsClosed) (h0 : a < 0 ∧ 0 < b)
    (hT : T ≤ S.sector a b {0}) {Y : CurveFamily S a b (Fin 𝔓.s)}
    (hY : ∀ (p : Pos a b) r k, Y.pt (p.1, r) k = 𝔓.pt p r k) {a' b' : ℚ} (ha : a ≤ a')
    (hb : b' ≤ b) (h0' : a' < 0 ∧ 0 < b') {p : Pos a b} (hp : p.1 < a' ∨ b' < p.1)
    {T' : Subfield S.L} (hTT' : T ≤ T') (hpT' : S.acomp a b T p ≤ T')
    (hT' : T' ≤ S.sector a' b' {0}) (hsymm : IsSymm R a' b' T') {q q' : Pos a' b'} (hq : 0 < q.1)
    (hq' : q'.1 < 0) : ∑ r, ∑ r', ∫ w, Y.nearTrivial R (p.1, r) (q.1, r') w ∂R.ν =
      ∑ r, ∑ r', ∫ w, Y.nearTrivial R (p.1, r) (q'.1, r') w ∂R.ν := by
  classical
  have hL₀ : S.sector a b {0} ≤ S.sector a' b' {0} := sector_le_sector ha hb _
  have hset : MeasurableSet {w | ∀ c ∈ S.sector a b {0}, lg R w c = 0} :=
    measurableSet_isTrivial R {0}
  have hint {f : R.Ω → ℝ} (hf : Integrable f R.ν) :
      Integrable (fun w => if ∀ c ∈ S.sector a b {0}, lg R w c = 0 then f w else 0) R.ν := by
    refine (hf.indicator hset).congr (.of_forall fun w => ?_)
    rw [Set.indicator_apply]
    rfl
  refine Finset.sum_congr rfl fun r _ => ?_
  have hx (k) : 𝔓.pt p r k ∈ T' := hpT' (𝔄.θ_mem p _)
  have key (q : Pos a' b') : ∑ r', ∫ w, Y.nearTrivial R (p.1, r) (q.1, r') w ∂R.ν =
      ∫ w, (if ∀ c ∈ S.sector a b {0}, lg R w c = 0 then
        Real.log (⨆ j, R.abv w (𝔓.sizeFun 1 j (extendPos ha hb q))) else 0) ∂R.ν +
      ∫ w, (if ∀ c ∈ S.sector a b {0}, lg R w c = 0 then
        𝔓.s * Real.log (max 1 (max (R.abv w (𝔓.pt p r 0)) (R.abv w (𝔓.pt p r 1)))) else 0) ∂R.ν -
      ∫ w, (if ∀ c ∈ S.sector a b {0}, lg R w c = 0 then
        Real.log (⨆ j, R.abv w (𝔓.distFun 1 (𝔓.pt p r) j (extendPos ha hb q))) else 0) ∂R.ν := by
    have hne : p ≠ extendPos ha hb q := fun h => by
      have h1 : p.1 = q.1 := congrArg Subtype.val h
      rcases hp with hp | hp
      · linarith [q.2.1.1]
      · linarith [q.2.1.2]
    have h1 : Integrable (fun w => (𝔓.s : ℝ) * Real.log (max 1 (max (R.abv w (𝔓.pt p r 0))
        (R.abv w (𝔓.pt p r 1))))) R.ν := (integrable_log_size R _ _).const_mul _
    rw [← integral_finsetSum _ fun r' _ => Y.integrable_nearTrivial R _ _]
    refine (integral_congr_ae (𝔓.ae_sum_nearTrivial_eq R hS h0 hT hY hne r)).trans ?_
    have k1 : HasInt R.ν (fun w => if ∀ c ∈ S.sector a b {0}, lg R w c = 0 then
        Real.log (⨆ j, R.abv w (𝔓.sizeFun 1 j (extendPos ha hb q))) else 0) _ :=
      ⟨hint (integrable_log_iSup R _), rfl⟩
    have k2 : HasInt R.ν (fun w => if ∀ c ∈ S.sector a b {0}, lg R w c = 0 then
        𝔓.s * Real.log (max 1 (max (R.abv w (𝔓.pt p r 0)) (R.abv w (𝔓.pt p r 1)))) else 0) _ :=
      ⟨hint h1, rfl⟩
    have k3 : HasInt R.ν (fun w => if ∀ c ∈ S.sector a b {0}, lg R w c = 0 then
        Real.log (⨆ j, R.abv w (𝔓.distFun 1 (𝔓.pt p r) j (extendPos ha hb q))) else 0) _ :=
      ⟨hint (integrable_log_iSup R _), rfl⟩
    exact ((k1.add k2).sub k3).2
  have h1 := hsymm.integral_trivial_eq hS h0' hT' hL₀
    (z := fun j q => 𝔓.sizeFun 1 j (extendPos ha hb q))
    (fun j => restrict_mem_rep ha hb h0' hTT' (𝔓.sizeFun_mem le_rfl (one_mem _) j)) hq hq'
  have h2 := hsymm.integral_trivial_eq hS h0' hT' hL₀
    (z := fun j q => 𝔓.distFun 1 (𝔓.pt p r) j (extendPos ha hb q))
    (fun j => restrict_mem_rep ha hb h0' le_rfl (𝔓.distFun_mem hTT' (one_mem _) hx j)) hq hq'
  rw [key q, key q', h1, h2]

/-- **The energy is the same for all pairs of different positions.** -/
theorem exists_energy_eq (hS : S.IsClosed) (h0 : a < 0 ∧ 0 < b) (hT : T ≤ S.sector a b {0})
    {Y : CurveFamily S a b (Fin 𝔓.s)} (hY : ∀ (p : Pos a b) r k, Y.pt (p.1, r) k = 𝔓.pt p r k)
    (hsymm : ∀ a' b' : ℚ, a ≤ a' → b' ≤ b → a' < 0 ∧ 0 < b' → ∀ p : Pos a b,
      p.1 < a' ∨ b' < p.1 → ∃ T' : Subfield S.L, T ≤ T' ∧ S.acomp a b T p ≤ T' ∧
        T' ≤ S.sector a' b' {0} ∧ IsSymm R a' b' T') :
    ∃ I : ℝ, ∀ p q : ℚ, (a < p ∧ p < b) ∧ p ≠ 0 → (a < q ∧ q < b) ∧ q ≠ 0 → p ≠ q →
      ∑ r, ∑ r', ∫ w, Y.nearTrivial R (p, r) (q, r') w ∂R.ν = I := by
  let E (p q : ℚ) : ℝ := ∑ r, ∑ r', ∫ w, Y.nearTrivial R (p, r) (q, r') w ∂R.ν
  have hcomm (p q : ℚ) : E p q = E q p := by
    change ∑ r, ∑ r', _ = ∑ r, ∑ r', _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => ?_
    exact integral_congr_ae (.of_forall fun w => Y.nearTrivial_comm R _ _ w)
  have hcross {a' b' : ℚ} (ha : a ≤ a') (hb : b' ≤ b) (h0' : a' < 0 ∧ 0 < b') {p q q' : ℚ}
      (hp : (a < p ∧ p < b) ∧ p ≠ 0) (hp' : p < a' ∨ b' < p) (hq : 0 < q ∧ q < b')
      (hq' : a' < q' ∧ q' < 0) : E p q = E p q' := by
    obtain ⟨T', h1, h2, h3, h4⟩ := hsymm a' b' ha hb h0' ⟨p, hp⟩ hp'
    exact 𝔓.sum_integral_nearTrivial_eq R hS h0 hT hY ha hb h0' (p := ⟨p, hp⟩) hp' h1 h2 h3 h4
      (q := ⟨q, ⟨h0'.1.trans hq.1, hq.2⟩, hq.1.ne'⟩)
      (q' := ⟨q', ⟨hq'.1, hq'.2.trans h0'.2⟩, hq'.2.ne⟩) hq.1 hq'.2
  -- two positions on the right side
  have h1 {p q : ℚ} (hq : 0 < q) (hqp : q < p) (hp : p < b) : E p q = E (b / 2) (b / 3) := by
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => ?_
    refine Y.integral_nearTrivial_eq R h0 ⟨.inr ⟨hq.trans hqp, hp, ?_, ?_⟩,
      .inr ⟨hq, hqp.trans hp, ?_, ?_⟩, hqp.ne', ?_, ?_⟩ r r'
    · linarith
    · linarith
    · linarith
    · linarith
    · intro h
      linarith
    · exact ⟨fun h => absurd h hqp.not_gt, fun h => by linarith⟩
  -- positions on different sides
  have h2 {p q : ℚ} (hp : 0 < p) (hpb : p < b) (hq : q < 0) (hqa : a < q) :
      E p q = E (b / 2) (b / 3) := by
    rw [← hcross le_rfl (b' := 3 * p / 4) (by linarith) ⟨h0.1, by linarith⟩
      ⟨⟨h0.1.trans hp, hpb⟩, hp.ne'⟩ (.inr (by linarith)) (q := p / 2)
        ⟨by linarith, by linarith⟩ ⟨hqa, hq⟩]
    exact h1 (by linarith) (by linarith) hpb
  -- two positions on the left side
  have h3 {p q : ℚ} (hp : a < p) (hpq : p < q) (hq : q < 0) : E p q = E (b / 2) (b / 3) := by
    rw [← hcross (a' := (p + q) / 2) (by linarith) le_rfl ⟨by linarith, h0.2⟩
      ⟨⟨hp, by linarith⟩, by linarith⟩ (.inl (by linarith)) (q := b / 2)
        ⟨by linarith, by linarith⟩ ⟨by linarith, hq⟩, hcomm]
    exact h2 (by linarith) (by linarith) (by linarith) hp
  refine ⟨E (b / 2) (b / 3), fun p q hp hq hpq => ?_⟩
  change E p q = _
  rcases hp.2.lt_or_gt with hp0 | hp0 <;> rcases hq.2.lt_or_gt with hq0 | hq0
  · rcases hpq.lt_or_gt with h | h
    · exact h3 hp.1.1 h hq0
    · rw [hcomm]
      exact h3 hq.1.1 h hp0
  · rw [hcomm]
    exact h2 hq0 hq.1.2 hp0 hp.1.1
  · exact h2 hp0 hp.1.2 hq0 hq.1.1
  · rcases hpq.lt_or_gt with h | h
    · rw [hcomm]
      exact h1 hp0 h hq.1.2
    · exact h1 hq0 h hp.1.2

end RationalPoints

end System

end P0160
