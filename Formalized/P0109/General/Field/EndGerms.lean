module

public import Formalized.P0109.General.Field.AdditiveGerms
public import Formalized.P0109.General.Structure
import Formalized.P0109.General.Field.ChartInterval
import Formalized.P0109.General.Field.DivisionRing
import Formalized.P0109.General.Field.ImplicitFunction
import Formalized.P0109.General.Field.IntervalLemmas
import Mathlib.Algebra.Group.Subgroup.Order

/-!
# A field from endomorphisms of an ordered group

Let `V` be an ordered abelian group with a chart from an interval of the o-minimal structure `M`.
Consider the germs at `0` of all definable functions from `V` to `V` that are additive near `0`
(`IntervalChart.IsEndGerm`). With the addition and the composition they form an ordered division
ring `D` (`IntervalChart.exists_endGerms`), because such a function vanishes near `0`, or it is
strictly monotone near `0` and has an inverse function (`IntervalChart.IsEndGerm.exists_inverse`).

Suppose that `D` contains an infinite definable family. Then an interval of `D` is parametrized by
an interval of `M`: the functions in the family and their sums are determined by their values at one
point. So we get a definable field (`IntervalChart.exists_defField`) from the theorem on division
rings (`IsRingChart.exists_defField` in the file `DivisionRing`).

This is the last step of the construction of the field. In the file `OfNiceFamily` the endomorphisms
are lines through a point, and in the file `SlopeGroup` they are substitutions of the variable.

The idea to regard the endomorphisms as a field is used in Section 7 of Y. Peterzil and S.
Starchenko, *A trichotomy theorem for o-minimal structures*, Proc. London Math. Soc. (3) 77 (1998),
481–523.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set Filter Topology

universe u v w

namespace P0109.General

variable {L : Language.{u, v}} {M : Type w} [LinearOrder M] [DenselyOrdered M] [L.IsOrdered]
  [L.Structure M] [L.OrderedStructure M] [L.IsOMinimal M] {V : Type w} [AddCommGroup V]
  [LinearOrder V] [IsOrderedAddMonoid V] [TopologicalSpace V] [OrderTopology V]

namespace IntervalChart

variable (κ : IntervalChart L M V)

section OddExt

omit [IsOrderedAddMonoid V] [TopologicalSpace V] [OrderTopology V] in
/-- The odd extension of a function on the elements `x ≥ 0`. -/
def oddExt {V : Type*} [AddCommGroup V] [LinearOrder V] (l : V → V) (x : V) : V :=
  if 0 ≤ x then l x else -l (-x)

variable {l : V → V}

omit [TopologicalSpace V] [OrderTopology V] in
theorem oddExt_add {δ : V} (hadd : IsAddUpTo δ l) {x y : V} (hxy : |x| + |y| < δ) :
    oddExt l (x + y) = oddExt l x + oddExt l y := by
  have hδ : 0 < δ := (add_nonneg (abs_nonneg x) (abs_nonneg y)).trans_lt hxy
  have h₀ := hadd.apply_zero hδ
  have hge : ∀ {x}, 0 ≤ x → oddExt l x = l x := fun hx => ite_eq_left hx
  have hle : ∀ {x}, x ≤ 0 → oddExt l x = -l (-x) := fun {x} hx => by
    rcases hx.eq_or_lt with rfl | hx
    · rw [hge le_rfl, neg_zero, h₀, neg_zero]
    · exact ite_eq_right hx.not_ge
  -- arguments of different signs
  have key : ∀ {x y}, 0 ≤ x → y ≤ 0 → |x| + |y| < δ →
      oddExt l (x + y) = oddExt l x + oddExt l y := fun {x y} hx hy h₁ => by
    rw [abs_of_nonneg hx, abs_of_nonpos hy] at h₁
    rcases le_total 0 (x + y) with h₂ | h₂
    · have h₃ := hadd (x + y) (-y) h₂ (neg_nonneg.2 hy) (by
        rw [add_neg_cancel_right]
        exact (le_add_of_nonneg_right (neg_nonneg.2 hy)).trans_lt h₁)
      rw [add_neg_cancel_right] at h₃
      rw [hge h₂, hge hx, hle hy, h₃, add_neg_cancel_right]
    · have h₃ := hadd x (-(x + y)) hx (neg_nonneg.2 h₂) (by
        rw [neg_add, add_neg_cancel_left]
        exact (le_add_of_nonneg_left hx).trans_lt h₁)
      rw [neg_add, add_neg_cancel_left] at h₃
      rw [hle h₂, hge hx, hle hy, h₃, neg_add]
      abel
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hx, abs_of_nonneg hy] at hxy
    rw [hge hx, hge hy, hge (add_nonneg hx hy), hadd x y hx hy hxy]
  · exact key hx hy hxy
  · rw [add_comm x, add_comm (oddExt l x)]
    exact key hy hx (by rwa [add_comm])
  · rw [abs_of_nonpos hx, abs_of_nonpos hy] at hxy
    rw [hle hx, hle hy, hle (add_nonpos hx hy), neg_add x,
      hadd _ _ (neg_nonneg.2 hx) (neg_nonneg.2 hy) hxy, neg_add]

omit [TopologicalSpace V] [OrderTopology V] in
/-- The odd extension of an additive function is additive near `0`. -/
theorem isEndGerm_oddExt (hl : letI := κ.plotSpace; L.DefinableOver (univ : Set M) l) {δ : V}
    (hδ : 0 < δ) (hadd : IsAddUpTo δ l) :
    κ.IsEndGerm (oddExt l) := by
  let := κ.plotSpace
  have := κ.definableOrderedAdd
  have := κ.densely
  obtain ⟨z, hz₀, hz⟩ := exists_between hδ
  refine ⟨κ.definableOver_ite (κ.definableOver_const_zero.le_ordered .id) hl
    (hl.comp (DefinableOver.id.neg_ordered)).neg_ordered, min z (δ - z),
      lt_min hz₀ (sub_pos.2 hz), fun x y hx hy => oddExt_add hadd ?_⟩
  refine (add_lt_add (hx.trans_le (min_le_left _ _)) (hy.trans_le (min_le_right _ _))).trans_eq ?_
  abel

end OddExt

/-- **The ordered division ring of the germs of additive functions.** Here `g l` is the germ of
`l`. -/
theorem exists_endGerms :
    ∃ (D : Type w) (_ : DivisionRing D) (_ : LinearOrder D) (_ : IsStrictOrderedRing D)
      (g : (V → V) → D), (∀ l l', κ.IsEndGerm l → κ.IsEndGerm l' →
        g (fun x => l x + l' x) = g l + g l' ∧ g (l ∘ l') = g l * g l' ∧
          (g l ≤ g l' ↔ ∀ᶠ x in 𝓝[>] (0 : V), l x ≤ l' x)) ∧
        ∀ d, ∃ l, κ.IsEndGerm l ∧ g l = d := by
  classical
  let := κ.plotSpace
  have := κ.definableOrderedAdd
  have := κ.neBot_nhdsGT_zero
  -- the germs of additive functions are a subgroup `D` of the group of all germs
  obtain ⟨W, _, _, _, g₀, hg₀, -⟩ := κ.exists_germs
  have hadd : ∀ {l l'}, κ.IsEndGerm l → κ.IsEndGerm l' →
      g₀ (fun x => l x + l' x) = g₀ l + g₀ l' := fun h h' => (hg₀ _ _ h.definable h'.definable).1
  have hzero : g₀ (fun _ => 0) = 0 := by
    simpa only [add_zero, left_eq_add] using hadd IsEndGerm.zero IsEndGerm.zero
  let D : AddSubgroup W :=
    { carrier := {γ | ∃ l, κ.IsEndGerm l ∧ g₀ l = γ}
      add_mem' := by
        rintro - - ⟨l, hl, rfl⟩ ⟨l', hl', rfl⟩
        exact ⟨_, hl.add hl', hadd hl hl'⟩
      zero_mem' := ⟨_, .zero, hzero⟩
      neg_mem' := by
        rintro - ⟨l, hl, rfl⟩
        refine ⟨_, hl.neg, eq_neg_of_add_eq_zero_left ?_⟩
        rw [← hadd hl.neg hl]
        simpa only [neg_add_cancel] using hzero }
  let G : (V → V) → D := fun l => if h : κ.IsEndGerm l then ⟨g₀ l, l, h, rfl⟩ else 0
  have hG : ∀ {l}, κ.IsEndGerm l → (G l : W) = g₀ l := fun {l} h => by
    have h₁ : G l = ⟨g₀ l, l, h, rfl⟩ := dite_eq_left h
    rw [h₁]
  have hGs : ∀ d : D, ∃ l, κ.IsEndGerm l ∧ G l = d := by
    rintro ⟨-, l, hl, rfl⟩
    exact ⟨l, hl, Subtype.ext (hG hl)⟩
  have hGadd : ∀ {l l'}, κ.IsEndGerm l → κ.IsEndGerm l' →
      G (fun x => l x + l' x) = G l + G l' := fun h h' => Subtype.ext (by
    rw [hG (h.add h'), AddSubgroup.coe_add, hG h, hG h', hadd h h'])
  have hGle : ∀ {l l'}, κ.IsEndGerm l → κ.IsEndGerm l' →
      (G l ≤ G l' ↔ ∀ᶠ x in 𝓝[>] (0 : V), l x ≤ l' x) := fun h h' => by
    rw [← Subtype.coe_le_coe, hG h, hG h']
    exact (hg₀ _ _ h.definable h'.definable).2
  have hGeq : ∀ {l l'}, κ.IsEndGerm l → κ.IsEndGerm l' →
      (G l = G l' ↔ ∀ᶠ x in 𝓝 (0 : V), l x = l' x) := fun h h' => by
    rw [le_antisymm_iff, hGle h h', hGle h' h, ← eventually_and]
    refine ⟨fun h₁ => h.eventually_eq_of_nhdsGT h' (h₁.mono fun x hx => hx.1.antisymm hx.2),
      fun h₁ => (h₁.filter_mono nhdsWithin_le_nhds).mono fun x hx => ⟨hx.le, hx.ge⟩⟩
  have hGzero : G (fun _ => 0) = 0 := Subtype.ext ((hG .zero).trans hzero)
  have hGpos : ∀ {l}, κ.IsEndGerm l → (0 < G l ↔ ∀ᶠ x in 𝓝[>] (0 : V), 0 < l x) := fun {l} h => by
    rw [← not_le, ← hGzero, hGle h .zero]
    constructor
    · intro h₁
      exact ((κ.eventually_nhdsGT_or (P := fun x => l x ≤ 0)
        (h.definable.le_ordered IsEndGerm.zero.definable)).resolve_left h₁).mono
          fun x hx => not_le.1 hx
    · intro h₁ h₂
      obtain ⟨x, hx₁, hx₂⟩ := (h₁.and h₂).exists
      exact hx₂.not_gt hx₁
  -- the multiplication is the composition
  choose rep hrep hGrep using hGs
  let : Mul D := ⟨fun d d' => G (rep d ∘ rep d')⟩
  have hGmul : ∀ {l l'}, κ.IsEndGerm l → κ.IsEndGerm l' → G (l ∘ l') = G l * G l' :=
    fun {l l'} h h' => by
      refine (hGeq (h.comp h') ((hrep _).comp (hrep _))).2 ?_
      filter_upwards [h'.tendsto.eventually ((hGeq h (hrep (G l))).1 (hGrep _).symm),
        (hGeq h' (hrep (G l'))).1 (hGrep _).symm] with x h₁ h₂
      exact h₁.trans (congrArg _ h₂)
  replace hGs : ∀ d : D, ∃ l, κ.IsEndGerm l ∧ G l = d := fun d => ⟨rep d, hrep d, hGrep d⟩
  let : Ring D :=
    { (inferInstance : AddCommGroup D) with
      mul := (· * ·)
      one := G fun x => x
      left_distrib := fun d d' d'' => by
        obtain ⟨l, hl, rfl⟩ := hGs d
        obtain ⟨l', hl', rfl⟩ := hGs d'
        obtain ⟨l'', hl'', rfl⟩ := hGs d''
        rw [← hGadd hl' hl'', ← hGmul hl (hl'.add hl''), ← hGmul hl hl', ← hGmul hl hl'',
          ← hGadd (hl.comp hl') (hl.comp hl''),
          hGeq (hl.comp (hl'.add hl'')) ((hl.comp hl').add (hl.comp hl''))]
        obtain ⟨δ, hδ, h₁⟩ := hl.exists_add
        have h₂ : ∀ᶠ x in 𝓝 (0 : V), |x| < δ := by
          simpa only [sub_zero] using eventually_abs_sub_lt 0 hδ
        filter_upwards [hl'.tendsto.eventually h₂, hl''.tendsto.eventually h₂] with x hx hx'
        exact h₁ _ _ hx hx'
      right_distrib := fun d d' d'' => by
        obtain ⟨l, hl, rfl⟩ := hGs d
        obtain ⟨l', hl', rfl⟩ := hGs d'
        obtain ⟨l'', hl'', rfl⟩ := hGs d''
        rw [← hGadd hl hl', ← hGmul (hl.add hl') hl'', ← hGmul hl hl'', ← hGmul hl' hl'',
          ← hGadd (hl.comp hl'') (hl'.comp hl'')]
        rfl
      zero_mul := fun d => by
        obtain ⟨l, hl, rfl⟩ := hGs d
        rw [← hGzero, ← hGmul .zero hl]
        rfl
      mul_zero := fun d => by
        obtain ⟨l, hl, rfl⟩ := hGs d
        rw [← hGzero, ← hGmul hl .zero]
        exact congrArg G (funext fun _ => hl.apply_zero)
      mul_assoc := fun d d' d'' => by
        obtain ⟨l, hl, rfl⟩ := hGs d
        obtain ⟨l', hl', rfl⟩ := hGs d'
        obtain ⟨l'', hl'', rfl⟩ := hGs d''
        rw [← hGmul hl hl', ← hGmul (hl.comp hl') hl'', ← hGmul hl' hl'',
          ← hGmul hl (hl'.comp hl'')]
        rfl
      one_mul := fun d => by
        obtain ⟨l, hl, rfl⟩ := hGs d
        exact (hGmul .id hl).symm
      mul_one := fun d => by
        obtain ⟨l, hl, rfl⟩ := hGs d
        exact (hGmul hl .id).symm }
  have hone : (1 : D) = G fun x => x := rfl
  have : Nontrivial D := ⟨1, 0, fun h => by
    rw [hone, ← hGzero, hGeq .id .zero] at h
    obtain ⟨x, hx, hx₀⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi (0 : V) ∈ 𝓝[>] 0)).exists
    exact hx₀.ne' hx⟩
  have : ZeroLEOneClass D := ⟨((hGpos .id).2 self_mem_nhdsWithin).le⟩
  have : IsOrderedAddMonoid D := D.toIsOrderedAddMonoid
  have hord : IsStrictOrderedRing D := .of_mul_pos fun d d' hd hd' => by
    obtain ⟨l, hl, rfl⟩ := hGs d
    obtain ⟨l', hl', rfl⟩ := hGs d'
    rw [hGpos hl] at hd
    rw [hGpos hl'] at hd'
    rw [← hGmul hl hl', hGpos (hl.comp hl')]
    exact (tendsto_nhdsWithin_iff.2
      ⟨hl'.tendsto.mono_left nhdsWithin_le_nhds, hd'⟩).eventually hd
  -- every element that is not zero has an inverse
  have hunit : ∀ d : D, IsUnit d ∨ d = 0 := fun d => by
    obtain ⟨l, hl, rfl⟩ := hGs d
    by_cases h : ∀ᶠ x in 𝓝[>] (0 : V), l x = 0
    · exact .inr (((hGeq hl .zero).2 (hl.eventually_eq_of_nhdsGT .zero h)).trans hGzero)
    · obtain ⟨l', hl', h₁, h₂⟩ := hl.exists_inverse h
      refine .inl ⟨⟨G l, G l', ?_, ?_⟩, rfl⟩
      · rw [← hGmul hl hl', hone, hGeq (hl.comp hl') .id]
        exact h₁
      · rw [← hGmul hl' hl, hone, hGeq (hl'.comp hl) .id]
        exact h₂
  exact ⟨D, .ofIsUnitOrEqZero hunit, inferInstance, hord, G,
    fun l l' hl hl' => ⟨hGadd hl hl', hGmul hl hl', hGle hl hl'⟩, hGs⟩

/-- **An interval of additive functions.** An infinite definable family of additive functions gives
a family `B q` of additive functions such that `B q x₁ = κ q` for a fixed point `x₁` and all `q` in
a neighbourhood of the zero of the chart. -/
theorem exists_family {P : Set M} (hP : IsInterval P) {δ : V} (hδ : 0 < δ) {Λ : M → V → V}
    (hΛ : letI := κ.plotSpace; L.DefinableOver (univ : Set M) fun p : M × V => Λ p.1 p.2)
    (hadd : ∀ p ∈ P, IsAddUpTo δ (Λ p))
    (hlt : ∀ p ∈ P, ∀ p' ∈ P, p < p' → ∀ᶠ x in 𝓝[>] (0 : V), Λ p x < Λ p' x)
    {lo hi : M} (hlo : lo < κ.zero) (hhi : κ.zero < hi) :
    ∃ (lo' hi' : M) (x₁ δ₁ : V) (B : M → V → V), lo ≤ lo' ∧ hi' ≤ hi ∧ κ.zero ∈ Ioo lo' hi' ∧
      Ioo lo' hi' ⊆ κ.source ∧ x₁ ∈ Ioo 0 δ₁ ∧ δ₁ ∈ κ.target ∧
      (letI := κ.plotSpace; L.DefinableOver (univ : Set M) fun p : M × V => B p.1 p.2) ∧
      (∀ q ∈ Ioo lo' hi', IsAddUpTo δ₁ (B q)) ∧
      ∀ q ∈ Ioo lo' hi', B q x₁ = κ.toFun q := by
  classical
  let := κ.plotSpace
  have := κ.definableOrderedAdd
  have := κ.densely
  have hκ := κ.definableOver_toFun
  have hIoo : ∀ a b : M, L.DefinableOver (univ : Set M) fun m : M => m ∈ Ioo a b :=
    isDefinableSetOver_Ioo
  -- the interval `[0, δ₁)` and the point `x₁`
  obtain ⟨d, hd, -, hd₀, hdδ⟩ := κ.exists_apply_lt hδ
  obtain ⟨a₁, ha₁, -, ha₀, had⟩ := κ.exists_apply_lt hd₀
  have hδ₁ : κ.toFun d ∈ κ.target := ⟨d, hd, rfl⟩
  have hadd₁ : ∀ p ∈ P, IsAddUpTo (κ.toFun d) (Λ p) := fun p hp => (hadd p hp).mono hdδ.le
  have hΛp : ∀ p, L.DefinableOver (univ : Set M) (Λ p) := fun p =>
    hΛ.comp (g := fun x : V => (p, x)) ((DefinableOver.const_sort p).prodMk .id)
  let f : M → V := fun p => Λ p (κ.toFun a₁)
  have hf : L.DefinableOver (univ : Set M) f := hΛ.comp (g := fun p : M => (p, κ.toFun a₁))
    (DefinableOver.id.prodMk (hκ.comp (.const_sort a₁)))
  have hfmono : StrictMonoOn f P := fun p hp p' hp' hpp' => by
    have h₁ := strictMonoOn_of_eventually_pos (κ := κ) (l := fun x => Λ p' x - Λ p x)
      ((hΛp p').sub_ordered (hΛp p)) hd₀ hδ₁ ((hadd₁ p' hp').sub (hadd₁ p hp))
      ((hlt p hp p' hp' hpp').mono fun x hx => sub_pos.2 hx)
    have h₂ := h₁ ⟨le_rfl, hd₀⟩ ⟨ha₀.le, had⟩ ha₀
    simp only [(hadd₁ p hp).apply_zero hd₀, (hadd₁ p' hp').apply_zero hd₀, sub_self] at h₂
    exact sub_pos.1 h₂
  -- the values are multiples of points of the chart
  obtain ⟨n, r, hr, hfr⟩ : ∃ (n : ℕ) (r : M → M), L.DefinableOver (univ : Set M) r ∧
      ∀ p, r p ∈ κ.source ∧ f p = (2 ^ n : ℕ) • κ.toFun (r p) := by
    obtain ⟨n, q, hq, h₁⟩ := definableOver_univ_iff.1 hf (Fin 1) (fun v => v 0)
      (definableOver_iff_definableFun.1 (.apply 0))
    exact ⟨n, fun p => q fun _ => p, (definableOver_iff_definableFun.2 hq).comp (.pi fun _ => .id),
      fun p => h₁ fun _ => p⟩
  have hpow : (2 ^ n : ℕ) ≠ 0 := pow_ne_zero n two_ne_zero
  have hrmono : StrictMonoOn r P := fun p hp p' hp' hpp' => by
    have h₁ := hfmono hp hp' hpp'
    rw [(hfr p).2, (hfr p').2] at h₁
    exact (κ.strictMonoOn.lt_iff_lt (hfr p).1 (hfr p').1).1 (lt_of_nsmul_lt_nsmul_right _ h₁)
  -- an interval of values
  obtain ⟨m₁, m₂, hm, hmP⟩ : ∃ m₁ m₂, m₁ < m₂ ∧ Ioo m₁ m₂ ⊆ r '' P := by
    have h₁ : L.IsDefinableSetOver (univ : Set M) (r '' P) := by
      obtain ⟨p₁, p₂, -, rfl⟩ := hP
      exact .exists_elem (P := fun m p => p ∈ Ioo p₁ p₂ ∧ r p = m)
        (.and ((hIoo p₁ p₂).comp .snd) (.eq (hr.comp .snd) .fst))
    refine exists_Ioo_subset_of_infinite h₁ (Infinite.image hrmono.injOn ?_)
    obtain ⟨p₁, p₂, h₂, rfl⟩ := hP
    exact Ioo_infinite h₂
  obtain ⟨m₀, h₀₁, h₀₂⟩ := exists_between hm
  obtain ⟨p₀, hp₀, hrp₀⟩ := hmP ⟨h₀₁, h₀₂⟩
  have hsrc : Ioo m₁ m₂ ⊆ κ.source := fun m hm => by
    obtain ⟨p, -, rfl⟩ := hmP hm
    exact (hfr p).1
  have hm₀ : m₀ ∈ κ.source := hsrc ⟨h₀₁, h₀₂⟩
  obtain ⟨m₃, h₃₁, h₃₂⟩ := exists_between h₀₁
  obtain ⟨m₄, h₄₁, h₄₂⟩ := exists_between h₀₂
  have hm₃ : m₃ ∈ κ.source := hsrc ⟨h₃₁, h₃₂.trans h₀₂⟩
  have hm₄ : m₄ ∈ κ.source := hsrc ⟨h₀₁.trans h₄₁, h₄₂⟩
  -- a symmetric neighbourhood of the zero of the chart
  obtain ⟨lo₁, hlo₁, hlo₂⟩ := exists_between (max_lt hlo κ.lo_lt_zero)
  obtain ⟨hi₁, hhi₁, hhi₂⟩ := exists_between (lt_min hhi κ.zero_lt_hi)
  have hlo₃ : lo₁ ∈ κ.source := ⟨(le_max_right _ _).trans_lt hlo₁, hlo₂.trans κ.zero_lt_hi⟩
  have hhi₃ : hi₁ ∈ κ.source := ⟨κ.lo_lt_zero.trans hhi₁, hhi₂.trans_le (min_le_right _ _)⟩
  have hlo₄ : κ.toFun lo₁ < 0 := κ.map_zero ▸ κ.strictMonoOn hlo₃ κ.zero_mem_source hlo₂
  have hhi₄ : 0 < κ.toFun hi₁ := κ.map_zero ▸ κ.strictMonoOn κ.zero_mem_source hhi₃ hhi₁
  obtain ⟨e, he, hze, he₀, heb⟩ := κ.exists_apply_lt (v := min (min (κ.toFun m₄ - κ.toFun m₀)
    (κ.toFun m₀ - κ.toFun m₃)) (min (κ.toFun hi₁) (-κ.toFun lo₁)))
      (lt_min (lt_min (sub_pos.2 (κ.strictMonoOn hm₀ hm₄ h₄₁)) (sub_pos.2
        (κ.strictMonoOn hm₃ hm₀ h₃₂))) (lt_min hhi₄ (neg_pos.2 hlo₄)))
  simp only [lt_min_iff] at heb
  obtain ⟨⟨heb₁, heb₂⟩, heb₃, heb₄⟩ := heb
  obtain ⟨e', he', hee'⟩ := κ.neg_mem _ ⟨e, he, rfl⟩
  have hsub : Ioo e' e ⊆ κ.source := Ioo_subset_Ioo he'.1.le he.2.le
  have hloe : lo ≤ e' := by
    have h₁ : lo₁ < e' := by
      rw [← κ.strictMonoOn.lt_iff_lt hlo₃ he', hee']
      exact lt_neg_of_lt_neg heb₄
    exact ((le_max_left _ _).trans_lt (hlo₁.trans h₁)).le
  have hhie : e ≤ hi := by
    have h₁ : e < hi₁ := (κ.strictMonoOn.lt_iff_lt he hhi₃).1 heb₃
    exact (h₁.trans (hhi₂.trans_le (min_le_left _ _))).le
  have hzero : κ.zero ∈ Ioo e' e := by
    refine ⟨?_, hze⟩
    rw [← κ.strictMonoOn.lt_iff_lt he' κ.zero_mem_source, hee', κ.map_zero]
    exact neg_lt_zero.2 he₀
  -- the values near `0` are taken
  have hex : ∀ q ∈ Ioo e' e, ∃ p ∈ P, f p = f p₀ + κ.toFun q := by
    intro q hq
    obtain ⟨q', hq', h₂⟩ := κ.exists_two_pow_nsmul_eq n (hsub hq)
    have h₃ : |κ.toFun q'| < κ.toFun e := by
      refine lt_of_le_of_lt ?_ (abs_lt.2 ⟨?_, κ.strictMonoOn (hsub hq) he hq.2⟩ :
        |κ.toFun q| < κ.toFun e)
      · rw [← h₂, abs_nsmul]
        exact le_self_nsmul (abs_nonneg _) hpow
      · rw [← hee']
        exact κ.strictMonoOn he' (hsub hq) hq.1
    obtain ⟨h₄, h₅⟩ := abs_lt.1 h₃
    have h₆ : κ.toFun m₃ < κ.toFun m₀ + κ.toFun q' := by
      rw [← sub_lt_iff_lt_add']
      refine lt_trans ?_ h₄
      rw [← neg_sub]
      exact neg_lt_neg heb₂
    have h₇ : κ.toFun m₀ + κ.toFun q' < κ.toFun m₄ :=
      lt_sub_iff_add_lt'.1 (h₅.trans heb₁)
    obtain ⟨m, hm, hmw⟩ := κ.ordConnected.out ⟨m₃, hm₃, rfl⟩ ⟨m₄, hm₄, rfl⟩ ⟨h₆.le, h₇.le⟩
    rw [← hmw] at h₆ h₇
    obtain ⟨p, hp, hpm⟩ := hmP ⟨h₃₁.trans ((κ.strictMonoOn.lt_iff_lt hm₃ hm).1 h₆),
      ((κ.strictMonoOn.lt_iff_lt hm hm₄).1 h₇).trans h₄₂⟩
    refine ⟨p, hp, ?_⟩
    rw [(hfr p).2, (hfr p₀).2, hpm, hrp₀, hmw, nsmul_add, h₂]
  have : Nonempty M := ⟨p₀⟩
  obtain ⟨π, hπdef, hπu⟩ := exists_definableOver_of_unique (L := L) (M := M) (X := M)
    (P := fun q p => p ∈ P ∧ f p = f p₀ + κ.toFun q) (.and (hP.isDefinableSetOver.comp .snd)
      (.eq_ordered (hf.comp .snd) ((hf.comp (.const_sort p₀)).add_ordered (hκ.comp .fst))))
  have hπ : ∀ q ∈ Ioo e' e, π q ∈ P ∧ f (π q) = f p₀ + κ.toFun q := fun q hq => by
    obtain ⟨p, hp, hpq⟩ := hex q hq
    rw [hπu q p ⟨hp, hpq⟩ fun p' hp' => hfmono.injOn hp'.1 hp (hp'.2.trans hpq.symm)]
    exact ⟨hp, hpq⟩
  refine ⟨e', e, κ.toFun a₁, κ.toFun d, fun q x => Λ (π q) x - Λ p₀ x, hloe, hhie, hzero, hsub,
    ⟨ha₀, had⟩, hδ₁, (hΛ.comp ((hπdef.comp .fst).prodMk .snd)).sub_ordered ((hΛp p₀).comp .snd),
    fun q hq => (hadd₁ _ (hπ q hq).1).sub (hadd₁ _ hp₀),
    fun q hq => sub_eq_iff_eq_add'.2 (hπ q hq).2⟩

section Family

variable {κ} {lo hi : M} {x₁ δ : V} {B : M → V → V}

/-- In a family with `B q x₁ = κ q`, the functions increase with `q`. -/
theorem apply_lt_apply_of_family (hsub : Ioo lo hi ⊆ κ.source) (hx₁ : x₁ ∈ Ioo 0 δ)
    (hδ : δ ∈ κ.target) (hB : letI := κ.plotSpace; ∀ q, L.DefinableOver (univ : Set M) (B q))
    (hadd : ∀ q ∈ Ioo lo hi, IsAddUpTo δ (B q))
    (hval : ∀ q ∈ Ioo lo hi, B q x₁ = κ.toFun q) {q q' : M} (hq : q ∈ Ioo lo hi)
    (hq' : q' ∈ Ioo lo hi) (hlt : q < q') {x : V} (hx : x ∈ Ioo 0 δ) : B q x < B q' x := by
  let := κ.plotSpace
  have := κ.definableOrderedAdd
  have hδ₀ : 0 < δ := hx.1.trans hx.2
  have h₁ := strictMonoOn_of_apply_pos (κ := κ) (l := fun x => B q' x - B q x)
    ((hB q').sub_ordered (hB q)) hδ ((hadd q' hq').sub (hadd q hq)) hx₁ (by
      rw [hval q hq, hval q' hq']
      exact sub_pos.2 (κ.strictMonoOn (hsub hq) (hsub hq') hlt))
  have h₂ := h₁ ⟨le_rfl, hδ₀⟩ ⟨hx.1.le, hx.2⟩ hx.1
  simp only [(hadd q hq).apply_zero hδ₀, (hadd q' hq').apply_zero hδ₀, sub_self] at h₂
  exact sub_pos.1 h₂

/-- In a family with `B q x₁ = κ q`, the functions are additive in `κ q`. -/
theorem apply_add_apply_of_family (hx₁ : x₁ ∈ Ioo 0 δ)
    (hδ : δ ∈ κ.target) (hB : letI := κ.plotSpace; ∀ q, L.DefinableOver (univ : Set M) (B q))
    (hadd : ∀ q ∈ Ioo lo hi, IsAddUpTo δ (B q))
    (hval : ∀ q ∈ Ioo lo hi, B q x₁ = κ.toFun q) {q q' q'' : M} (hq : q ∈ Ioo lo hi)
    (hq' : q' ∈ Ioo lo hi) (hq'' : q'' ∈ Ioo lo hi)
    (heq : κ.toFun q + κ.toFun q' = κ.toFun q'') {x : V} (hx : x ∈ Ioo 0 δ) :
    B q x + B q' x = B q'' x := by
  let := κ.plotSpace
  have := κ.definableOrderedAdd
  exact eqOn_of_apply_eq (κ := κ) (l := fun x => B q x + B q' x) (l' := B q'')
    ((hB q).add_ordered (hB q')) (hB q'') hδ ((hadd q hq).add (hadd q' hq')) (hadd q'' hq'') hx₁
      (by rw [hval q hq, hval q' hq', hval q'' hq'', heq]) ⟨hx.1.le, hx.2⟩

variable (κ) in
/-- The values of the functions in a family with `B q x₁ = κ q` at another point `x₂`: if the value
`l x₂` of a definable function lies between two of them, then it is one of them. -/
theorem exists_apply_eq_of_family (hsub : Ioo lo hi ⊆ κ.source) (hzero : κ.zero ∈ Ioo lo hi)
    (hx₁ : x₁ ∈ Ioo 0 δ) (hδ : δ ∈ κ.target)
    (hB : letI := κ.plotSpace; L.DefinableOver (univ : Set M) fun p : M × V => B p.1 p.2)
    (hadd : ∀ q ∈ Ioo lo hi, IsAddUpTo δ (B q))
    (hval : ∀ q ∈ Ioo lo hi, B q x₁ = κ.toFun q) {x₂ : V} (hx₂ : x₂ ∈ Ioo 0 δ) {q₁ q₂ : M}
    (hq₁ : q₁ ∈ Ioo lo hi) (hq₂ : q₂ ∈ Ioo lo hi) {l : V → V}
    (hl : letI := κ.plotSpace; L.DefinableOver (univ : Set M) l) (h₁ : B q₁ x₂ < l x₂)
    (h₂ : l x₂ < B q₂ x₂) : ∃ q ∈ Ioo lo hi, B q x₂ = l x₂ := by
  let := κ.plotSpace
  have := κ.definableOrderedAdd
  have hBq : ∀ q, L.DefinableOver (univ : Set M) (B q) := fun q =>
    hB.comp (g := fun x : V => (q, x)) ((DefinableOver.const_sort q).prodMk .id)
  have hx₂κ : x₂ ∈ κ.target := κ.mem_target_of_mem_Icc κ.zero_mem_target hδ ⟨hx₂.1.le, hx₂.2.le⟩
  have hlt : κ.toFun q₁ < κ.toFun q₂ := by
    by_contra! h
    obtain h | h := ((κ.strictMonoOn.le_iff_le (hsub hq₂) (hsub hq₁)).1 h).eq_or_lt
    · exact (h₁.trans h₂).ne (h ▸ rfl)
    · exact (h₁.trans h₂).not_gt
        (apply_lt_apply_of_family hsub hx₁ hδ hBq hadd hval hq₂ hq₁ h hx₂)
  -- the value at `x₂` is an additive function `β` of `κ q`
  let β : V → V := fun v => B (κ.symm v) x₂
  have hβ : L.DefinableOver (univ : Set M) β :=
    hB.comp (κ.definableOver_symm.prodMk (κ.definableOver_const hx₂κ))
  have hsymm : ∀ v ∈ κ.toFun '' Ioo lo hi, κ.symm v ∈ Ioo lo hi ∧ κ.toFun (κ.symm v) = v := by
    rintro - ⟨q, hq, rfl⟩
    rw [κ.symm_apply (hsub hq)]
    exact ⟨hq, rfl⟩
  have hβadd : ∀ v ∈ κ.toFun '' Ioo lo hi, ∀ v' ∈ κ.toFun '' Ioo lo hi,
      v + v' ∈ κ.toFun '' Ioo lo hi → β (v + v') = β v + β v' := fun v hv v' hv' hvv' => by
    refine (apply_add_apply_of_family hx₁ hδ hBq hadd hval (hsymm v hv).1 (hsymm v' hv').1
      (hsymm _ hvv').1 ?_ hx₂).symm
    rw [(hsymm v hv).2, (hsymm v' hv').2, (hsymm _ hvv').2]
  -- so it is continuous, and we can use the intermediate value theorem
  obtain ⟨hlo, hhi⟩ := (Ioo_subset_Ioo_iff (hq₁.1.trans hq₁.2)).1 hsub
  have hconv := κ.ordConnected_image hlo hhi
  obtain ⟨d, hd₁, hd₂⟩ := exists_between hzero.2
  have hd : d ∈ Ioo lo hi := ⟨hzero.1.trans hd₁, hd₂⟩
  have hsmall : ∀ y, 0 ≤ y → y < κ.toFun d → y ∈ κ.toFun '' Ioo lo hi := fun y hy hyd =>
    hconv.out ⟨κ.zero, hzero, κ.map_zero⟩ ⟨d, hd, rfl⟩ ⟨hy, hyd.le⟩
  have hcont : ContinuousOn β (κ.toFun '' Ioo lo hi) := by
    refine continuousOn_of_sub_eq hβ ((κ.apply_pos_iff (hsub hd)).2 hd₁) (fun x y hx hy hxy => ?_)
      fun x hx x' hx' h h' => sub_eq_iff_eq_add'.2 ?_
    · exact hβadd x (hsmall x hx ((le_add_of_nonneg_right hy).trans_lt hxy)) y
        (hsmall y hy ((le_add_of_nonneg_left hx).trans_lt hxy)) (hsmall _ (add_nonneg hx hy) hxy)
    · rw [← hβadd x hx _ (hsmall _ (sub_nonneg.2 h) h') (by rwa [add_sub_cancel]), add_sub_cancel]
  obtain ⟨v, hv, hv'⟩ := κ.exists_apply_eq_zero (g := fun v => β v - l x₂)
    (hβ.sub_ordered (hl.comp (κ.definableOver_const hx₂κ))) (κ.apply_mem_target (hsub hq₁))
    (κ.apply_mem_target (hsub hq₂)) hlt.le
    ((hcont.mono (hconv.out ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, rfl⟩)).sub continuousOn_const)
    (by simpa [β, κ.symm_apply (hsub hq₁)] using h₁.le)
    (by simpa [β, κ.symm_apply (hsub hq₂)] using h₂.le)
  exact ⟨κ.symm v, (hsymm v (hconv.out ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, rfl⟩ hv)).1, sub_eq_zero.1 hv'⟩

end Family

/-- **A field from endomorphisms.** Let `Λ p`, for `p` in an interval, be a definable family of
functions on `[0, δ)` that are additive and pairwise different. Then there is a definable field
whose universe is a neighbourhood of the zero of the chart in `M`. The neighbourhood can be chosen
as small as we want. -/
theorem exists_defField {P : Set M} (hP : IsInterval P) {δ : V} (hδ : 0 < δ) {Λ : M → V → V}
    (hΛ : letI := κ.plotSpace; L.DefinableOver (univ : Set M) fun p : M × V => Λ p.1 p.2)
    (hadd : ∀ p ∈ P, IsAddUpTo δ (Λ p))
    (hlt : ∀ p ∈ P, ∀ p' ∈ P, p < p' → ∀ᶠ x in 𝓝[>] (0 : V), Λ p x < Λ p' x)
    {lo hi : M} (hlo : lo < κ.zero) (hhi : κ.zero < hi) :
    ∃ (F : Type w) (_ : Field F) (_ : LinearOrder F) (C : DefField L M F),
      IsStrictOrderedRing F ∧ range C.code ⊆ Ioo lo hi := by
  let := κ.plotSpace
  have := κ.definableOrderedAdd
  have := κ.neBot_nhdsGT_zero
  obtain ⟨lo', hi', x₁, δ₁, B, hlo', hhi', hzero, hsub, hx₁, hδ₁, hB, hBadd, hBval⟩ :=
    κ.exists_family hP hδ hΛ hadd hlt hlo hhi
  obtain ⟨D, _, _, _, g, hg, hgs⟩ := κ.exists_endGerms
  have hδ₀ : 0 < δ₁ := hx₁.1.trans hx₁.2
  have hBq : ∀ q, L.DefinableOver (univ : Set M) (B q) := fun q =>
    hB.comp (g := fun x : V => (q, x)) ((DefinableOver.const_sort q).prodMk .id)
  have hend : ∀ q ∈ Ioo lo' hi', κ.IsEndGerm (oddExt (B q)) := fun q hq =>
    κ.isEndGerm_oddExt (hBq q) hδ₀ (hBadd q hq)
  -- the order and the equality of germs
  have hgle : ∀ {l l'}, κ.IsEndGerm l → κ.IsEndGerm l' →
      (g l ≤ g l' ↔ ∀ᶠ x in 𝓝[>] (0 : V), l x ≤ l' x) := fun h h' => (hg _ _ h h').2.2
  have hgeq : ∀ {l l'}, κ.IsEndGerm l → κ.IsEndGerm l' →
      (g l = g l' ↔ ∀ᶠ x in 𝓝[>] (0 : V), l x = l' x) := fun h h' => by
    rw [le_antisymm_iff, hgle h h', hgle h' h, ← eventually_and]
    exact eventually_congr (.of_forall fun x => le_antisymm_iff.symm)
  have hglt : ∀ {l l'}, κ.IsEndGerm l → κ.IsEndGerm l' →
      (g l < g l' ↔ ∀ᶠ x in 𝓝[>] (0 : V), l x < l' x) := fun {l l'} h h' => by
    rw [← not_le, hgle h' h]
    constructor
    · intro h₁
      exact ((κ.eventually_nhdsGT_or (P := fun x => l' x ≤ l x)
        (h'.definable.le_ordered h.definable)).resolve_left h₁).mono fun x hx => not_le.1 hx
    · intro h₁ h₂
      obtain ⟨x, hx₁, hx₂⟩ := (h₁.and h₂).exists
      exact hx₂.not_gt hx₁
  have hodd : ∀ (l : V → V), ∀ᶠ x in 𝓝[>] (0 : V), oddExt l x = l x := fun l =>
    eventually_mem_nhdsWithin.mono fun x hx => ite_eq_left (le_of_lt hx)
  -- the interval of the division ring
  let ι : M → D := fun q => g (oddExt (B q))
  have hBlt : ∀ q ∈ Ioo lo' hi', ∀ q' ∈ Ioo lo' hi', q < q' → ∀ x ∈ Ioo 0 δ₁, B q x < B q' x :=
    fun q hq q' hq' h x hx => apply_lt_apply_of_family hsub hx₁ hδ₁ hBq hBadd hBval hq hq' h hx
  have hιmono : StrictMonoOn ι (Ioo lo' hi') := fun q hq q' hq' hqq' => by
    refine (hglt (hend q hq) (hend q' hq')).2 ?_
    filter_upwards [hodd (B q), hodd (B q'), Ioo_mem_nhdsGT hδ₀] with x h₁ h₂ hx
    rw [h₁, h₂]
    exact hBlt q hq q' hq' hqq' x hx
  have hι₀ : ι κ.zero = 0 := by
    have he := hend _ hzero
    have h₁ : EqOn (B κ.zero) (fun _ => 0) (Ico 0 δ₁) := eqOn_of_apply_eq (hBq _)
      κ.definableOver_const_zero hδ₁ (hBadd _ hzero) (fun _ _ _ _ _ => (add_zero _).symm) hx₁
        ((hBval _ hzero).trans κ.map_zero)
    have h₂ : g (fun x => oddExt (B κ.zero) x + oddExt (B κ.zero) x) = g (oddExt (B κ.zero)) := by
      refine (hgeq (he.add he) he).2 ?_
      filter_upwards [hodd (B κ.zero), Ioo_mem_nhdsGT hδ₀] with x h₃ hx
      rw [h₃, h₁ ⟨hx.1.le, hx.2⟩, add_zero]
    rw [(hg _ _ he he).1] at h₂
    exact add_eq_left.1 h₂
  have hconv : (ι '' Ioo lo' hi').OrdConnected := by
    refine ⟨?_⟩
    rintro - ⟨q₁, hq₁, rfl⟩ - ⟨q₂, hq₂, rfl⟩ d ⟨hd₁, hd₂⟩
    obtain hd₁ | hd₁ := hd₁.eq_or_lt
    · exact ⟨q₁, hq₁, hd₁⟩
    obtain hd₂ | hd₂ := hd₂.eq_or_lt
    · exact ⟨q₂, hq₂, hd₂.symm⟩
    obtain ⟨l, hl, rfl⟩ := hgs d
    obtain ⟨δ₂, hδ₂, hladd⟩ := hl.exists_add
    obtain ⟨a, ha, -, ha₀, haδ⟩ := κ.exists_apply_lt (lt_min hδ₀ hδ₂)
    have ha₁ : κ.toFun a < δ₁ := haδ.trans_le (min_le_left _ _)
    have ha₂ : κ.toFun a < δ₂ := haδ.trans_le (min_le_right _ _)
    obtain ⟨x₂, ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, hx₂⟩ := (((((hglt (hend q₁ hq₁) hl).1 hd₁).and
      ((hglt hl (hend q₂ hq₂)).1 hd₂)).and (hodd (B q₁))).and (hodd (B q₂))).and
        (Ioo_mem_nhdsGT ha₀) |>.exists
    rw [h₃] at h₁
    rw [h₄] at h₂
    obtain ⟨q, hq, hqx⟩ := κ.exists_apply_eq_of_family hsub hzero hx₁ hδ₁ hB hBadd hBval
      ⟨hx₂.1, hx₂.2.trans ha₁⟩ hq₁ hq₂ hl.definable h₁ h₂
    have h₅ : EqOn (B q) l (Ico 0 (κ.toFun a)) := eqOn_of_apply_eq (hBq q) hl.definable
      ⟨a, ha, rfl⟩ ((hBadd q hq).mono ha₁.le) ((IsAddUpTo.of_abs hladd).mono ha₂.le) hx₂ hqx
    refine ⟨q, hq, (hgeq (hend q hq) hl).2 ?_⟩
    filter_upwards [hodd (B q), Ioo_mem_nhdsGT ha₀] with x h₆ hx
    rw [h₆, h₅ ⟨hx.1.le, hx.2⟩]
  -- the relation between products of three elements
  let O : M → V → V := fun q => oddExt (B q)
  have hO : L.DefinableOver (univ : Set M) fun p : M × V => O p.1 p.2 :=
    κ.definableOver_ite (κ.definableOver_const_zero.le_ordered .snd) hB
      (hB.comp (DefinableOver.fst.prodMk (DefinableOver.snd.neg_ordered))).neg_ordered
  let G : (Fin 3 → M) → V → V := fun p x => O (p 0) (O (p 1) (O (p 2) x))
  have hG : ∀ p : Fin 3 → M, (∀ i, p i ∈ Ioo lo' hi') → κ.IsEndGerm (G p) ∧
      g (G p) = ι (p 0) * ι (p 1) * ι (p 2) := fun p hp => by
    have h₁ := (hend _ (hp 0)).comp (hend _ (hp 1))
    refine ⟨h₁.comp (hend _ (hp 2)), ?_⟩
    refine (hg _ _ h₁ (hend _ (hp 2))).2.1.trans (congrArg (· * ι (p 2)) ?_)
    exact (hg _ _ (hend _ (hp 0)) (hend _ (hp 1))).2.1
  have hGdef : ∀ {X : Type w} [PlotSpace L M X] {p : X → Fin 3 → M},
      L.DefinableOver (univ : Set M) p →
        L.DefinableOver (univ : Set M) fun z : X × V => G (p z.1) z.2 := fun {X} _ p hp => by
    have h₁ : ∀ i, L.DefinableOver (univ : Set M) fun z : X × V => p z.1 i := fun i =>
      (DefinableOver.apply i).comp (hp.comp .fst)
    exact hO.comp ((h₁ 0).prodMk (hO.comp ((h₁ 1).prodMk (hO.comp ((h₁ 2).prodMk .snd)))))
  have hIoo : L.DefinableOver (univ : Set M) fun p : Fin 3 → M => ∀ i, p i ∈ Ioo lo' hi' :=
    .forall_finite fun i => definableOver_mem_Ioo (.apply i) lo' hi'
  have hchart : IsRingChart L lo' hi' κ.zero ι := by
    refine ⟨hzero, hιmono, hι₀, hconv, ?_⟩
    have h₁ : L.DefinableOver (univ : Set M)
        fun p : (Fin 3 → M) × (Fin 3 → M) × (Fin 3 → M) => ∀ᶠ x in 𝓝[>] (0 : V),
          G p.1 x + G p.2.1 x = G p.2.2 x := κ.definableOver_eventually_nhdsGT
      (.eq_ordered ((hGdef .fst).add_ordered (hGdef (.comp .fst .snd)))
        (hGdef (.comp .snd .snd)))
    refine (congrArg _ (funext fun p => propext (and_congr_right fun hp => ?_))).mp
      (DefinableOver.and (.and (hIoo.comp .fst) (.and (hIoo.comp (.comp .fst .snd))
        (hIoo.comp (.comp .snd .snd)))) h₁)
    obtain ⟨h₂, h₃⟩ := hG p.1 hp.1
    obtain ⟨h₄, h₅⟩ := hG p.2.1 hp.2.1
    obtain ⟨h₆, h₇⟩ := hG p.2.2 hp.2.2
    rw [← h₃, ← h₅, ← h₇, ← (hg _ _ h₂ h₄).1]
    exact (hgeq (h₂.add h₄) h₆).symm
  obtain ⟨F, _, _, C, hF, hC⟩ := hchart.exists_defField
  exact ⟨F, _, _, C, hF, hC.trans (Ioo_subset_Ioo hlo' hhi')⟩

end IntervalChart

end P0109.General
