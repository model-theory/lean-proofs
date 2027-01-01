module

public import Formalized.P0109.General.Field.MulChart
import Formalized.Common.FieldSort
import Formalized.P0109.General.Field.QuotientOrder

/-!
# Families of letters in an ordered group

Let `Γ` be a group with a total order that is invariant under all translations. Let `x a`, for `a`
in an interval of `M`, be a strictly increasing family of elements of `Γ`, the letters. Suppose that
every quotient `x d * (x c)⁻¹` with `c < d` is larger than all quotients `x b * (x a)⁻¹` for a given
`a` if `b > a` is close to `a`, and similar conditions (`IsLetterFamily`).

* `IsNegligible`: the elements that are smaller than all quotients `x d * (x c)⁻¹` with `c < d`.
  They form a convex subgroup (`IsLetterFamily.negligible`), and this subgroup is normalized by the
  elements `x a` (`IsLetterFamily.mem_normalizer`).
* `IsLetterFamily.exists_isNegligible_mul_inv`: an element between two elements of the family is
  equal to some `x a`, up to a negligible element.
* `IsLetterFamily.exists_isMulChart`: in the quotient by the negligible elements, the family becomes
  a chart.

In the first application `Γ` is the group of the germs of increasing functions at a point (file
`GermGroup`), and the letters are the lines of a nice family through this point. In the second one
the letters are the slopes of a function (file `SlopeGroup`), and `Γ` is commutative.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set Filter Topology

universe u v w

namespace P0109.General

section Letters

variable {M : Type w} [LinearOrder M]

/-- The hypotheses on the family `x`. -/
structure IsLetterFamily {Γ : Type w} [Group Γ] [LinearOrder Γ] (I : Set M) (x : M → Γ) : Prop where
  strictMonoOn : StrictMonoOn x I
  exists_gt_right : ∀ a ∈ I, ∀ c ∈ I, ∀ d ∈ I, c < d →
    ∃ b ∈ I, a < b ∧ x b * (x a)⁻¹ ≤ x d * (x c)⁻¹
  exists_lt_right : ∀ a ∈ I, ∀ c ∈ I, ∀ d ∈ I, c < d →
    ∃ b ∈ I, b < a ∧ x a * (x b)⁻¹ ≤ x d * (x c)⁻¹
  exists_gt_left : ∀ a ∈ I, ∀ c ∈ I, ∀ d ∈ I, c < d →
    ∃ b ∈ I, a < b ∧ (x a)⁻¹ * x b ≤ (x c)⁻¹ * x d
  exists_lt_left : ∀ a ∈ I, ∀ c ∈ I, ∀ d ∈ I, c < d →
    ∃ b ∈ I, b < a ∧ (x b)⁻¹ * x a ≤ (x c)⁻¹ * x d

/-- The elements `g` such that `g` and `g⁻¹` are smaller than all quotients `x d * (x c)⁻¹` with
`c < d`. -/
def IsNegligible {Γ : Type w} [Group Γ] [LinearOrder Γ] (I : Set M) (x : M → Γ) (g : Γ) : Prop :=
  ∀ c ∈ I, ∀ d ∈ I, c < d → g < x d * (x c)⁻¹ ∧ g⁻¹ < x d * (x c)⁻¹

namespace IsLetterFamily

variable {Γ : Type w} [Group Γ] [LinearOrder Γ] [MulLeftStrictMono Γ] [MulRightStrictMono Γ]
  {lo hi o : M} {x : M → Γ}

omit [MulLeftStrictMono Γ] in
theorem one_lt (hx : IsLetterFamily (Ioo lo hi) x) {c d : M} (hc : c ∈ Ioo lo hi)
    (hd : d ∈ Ioo lo hi) (hcd : c < d) : 1 < x d * (x c)⁻¹ := by
  rw [lt_mul_inv_iff_mul_lt, one_mul]
  exact hx.strictMonoOn hc hd hcd

/-- The negligible elements form a subgroup. -/
def negligible [DenselyOrdered M] (hx : IsLetterFamily (Ioo lo hi) x) : Subgroup Γ where
  carrier := {g | IsNegligible (Ioo lo hi) x g}
  one_mem' c hc d hd hcd := by
    rw [inv_one]
    exact ⟨hx.one_lt hc hd hcd, hx.one_lt hc hd hcd⟩
  mul_mem' {g h} hg hh c hc d hd hcd := by
    obtain ⟨e, hce, hed⟩ := exists_between hcd
    have he : e ∈ Ioo lo hi := ⟨hc.1.trans hce, hed.trans hd.2⟩
    have h₁ : x d * (x c)⁻¹ = x d * (x e)⁻¹ * (x e * (x c)⁻¹) := by
      rw [mul_assoc, inv_mul_cancel_left]
    rw [h₁, mul_inv_rev]
    exact ⟨mul_lt_mul_of_lt_of_lt (hg e he d hd hed).1 (hh c hc e he hce).1,
      mul_lt_mul_of_lt_of_lt (hh e he d hd hed).2 (hg c hc e he hce).2⟩
  inv_mem' {g} hg c hc d hd hcd := by
    rw [inv_inv]
    exact (hg c hc d hd hcd).symm

theorem ordConnected_negligible [DenselyOrdered M] (hx : IsLetterFamily (Ioo lo hi) x) :
    (hx.negligible : Set Γ).OrdConnected := by
  have : MulLeftMono Γ := mulLeftMono_of_mulLeftStrictMono Γ
  have : MulRightMono Γ := mulRightMono_of_mulRightStrictMono Γ
  refine ⟨fun g hg h hh k hk c hc d hd hcd => ⟨hk.2.trans_lt (hh c hc d hd hcd).1, ?_⟩⟩
  exact (inv_le_inv_iff.2 hk.1).trans_lt (hg c hc d hd hcd).2

omit [MulLeftStrictMono Γ] [MulRightStrictMono Γ] in
/-- The definition of negligible elements does not change if we use left quotients. -/
theorem isNegligible_iff (hx : IsLetterFamily (Ioo lo hi) x) (ho : o ∈ Ioo lo hi) (hone : x o = 1)
    {g : Γ} : IsNegligible (Ioo lo hi) x g ↔ ∀ c ∈ Ioo lo hi, ∀ d ∈ Ioo lo hi, c < d →
      g < (x c)⁻¹ * x d ∧ g⁻¹ < (x c)⁻¹ * x d := by
  constructor
  · intro hg c hc d hd hcd
    obtain ⟨b, hb, hob, h₁⟩ := hx.exists_gt_left o ho c hc d hd hcd
    have h₂ := hg o ho b hb hob
    rw [hone, inv_one, one_mul] at h₁
    rw [hone, inv_one, mul_one] at h₂
    exact ⟨h₂.1.trans_le h₁, h₂.2.trans_le h₁⟩
  · intro hg c hc d hd hcd
    obtain ⟨b, hb, hob, h₁⟩ := hx.exists_gt_right o ho c hc d hd hcd
    have h₂ := hg o ho b hb hob
    rw [hone, inv_one, mul_one] at h₁
    rw [hone, inv_one, one_mul] at h₂
    exact ⟨h₂.1.trans_le h₁, h₂.2.trans_le h₁⟩

/-- The elements `x a` normalize the subgroup of the negligible elements. -/
theorem mem_normalizer [DenselyOrdered M] (hx : IsLetterFamily (Ioo lo hi) x) (ho : o ∈ Ioo lo hi)
    (hone : x o = 1) {a : M} (ha : a ∈ Ioo lo hi) :
    x a ∈ Subgroup.normalizer (hx.negligible : Set Γ) := by
  have h₁ : ∀ {g c d}, IsNegligible (Ioo lo hi) x g → c ∈ Ioo lo hi → d ∈ Ioo lo hi → c < d →
      x a * g * (x a)⁻¹ < x d * (x c)⁻¹ := fun {g c d} hg hc hd hcd => by
    obtain ⟨b, hb, hab, h₂⟩ := hx.exists_gt_right a ha c hc d hd hcd
    refine lt_of_lt_of_le ?_ h₂
    exact mul_lt_mul_left (lt_inv_mul_iff_mul_lt.1
      (((hx.isNegligible_iff ho hone).1 hg) a ha b hb hab).1) _
  have h₂ : ∀ {g c d}, IsNegligible (Ioo lo hi) x g → c ∈ Ioo lo hi → d ∈ Ioo lo hi → c < d →
      (x a)⁻¹ * g * x a < (x c)⁻¹ * x d := fun {g c d} hg hc hd hcd => by
    obtain ⟨b, hb, hab, h₂⟩ := hx.exists_gt_left a ha c hc d hd hcd
    refine lt_of_lt_of_le ?_ h₂
    rw [mul_assoc]
    exact mul_lt_mul_right (lt_mul_inv_iff_mul_lt.1 (hg a ha b hb hab).1) _
  have h₃ : ∀ g, (x a * g * (x a)⁻¹)⁻¹ = x a * g⁻¹ * (x a)⁻¹ := fun g => by
    rw [mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]
  refine Subgroup.mem_normalizer_iff.2 fun g => ⟨fun hg c hc d hd hcd => ⟨h₁ hg hc hd hcd, ?_⟩,
    fun hg => (hx.isNegligible_iff ho hone).2 fun c hc d hd hcd => ?_⟩
  · rw [h₃]
    exact h₁ (hx.negligible.inv_mem hg) hc hd hcd
  · have h₄ := h₂ hg hc hd hcd
    have h₅ := h₂ (hx.negligible.inv_mem hg) hc hd hcd
    rw [h₃] at h₅
    simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] at h₄ h₅
    exact ⟨h₄, h₅⟩

end IsLetterFamily

end Letters

variable {L : Language.{u, v}} {M : Type w} [LinearOrder M] [DenselyOrdered M] [L.IsOrdered]
  [L.Structure M] [L.OrderedStructure M] [L.IsOMinimal M] {Γ : Type w} [Group Γ] [LinearOrder Γ]
  [MulLeftStrictMono Γ] [MulRightStrictMono Γ] {lo hi o : M} {x : M → Γ}

namespace IsLetterFamily

/-- Every element between two elements of the family `x` differs from some `x a` only by a
negligible element. -/
theorem exists_isNegligible_mul_inv (hx : IsLetterFamily (Ioo lo hi) x) {g : Γ}
    (hsup : L.DefinableOver (univ : Set M) fun a : M => a ∈ Ioo lo hi ∧ x a ≤ g) {a b : M}
    (ha : a ∈ Ioo lo hi) (hb : b ∈ Ioo lo hi) (hag : x a ≤ g) (hgb : g ≤ x b) :
    ∃ s ∈ Icc a b, IsNegligible (Ioo lo hi) x (g * (x s)⁻¹) := by
  have : MulLeftMono Γ := mulLeftMono_of_mulLeftStrictMono Γ
  have : MulRightMono Γ := mulRightMono_of_mulRightStrictMono Γ
  obtain ⟨s, hs⟩ := (hsup.comp (.apply (0 : Fin 1))).definable_oMinimalStructure.exists_isLUB
    (A := {a | a ∈ Ioo lo hi ∧ x a ≤ g}) ⟨a, ha, hag⟩ ⟨b, fun c hc =>
      (hx.strictMonoOn.le_iff_le hc.1 hb).1 (hc.2.trans hgb)⟩
  have hsab : s ∈ Icc a b := ⟨hs.1 ⟨ha, hag⟩, hs.2 fun c hc =>
    (hx.strictMonoOn.le_iff_le hc.1 hb).1 (hc.2.trans hgb)⟩
  have hs' : s ∈ Ioo lo hi := ⟨ha.1.trans_le hsab.1, hsab.2.trans_lt hb.2⟩
  refine ⟨s, hsab, fun c hc d hd hcd => ⟨?_, ?_⟩⟩
  · obtain ⟨e, he, hse, h₁⟩ := hx.exists_gt_right s hs' c hc d hd hcd
    have h₂ : g < x e := not_le.1 fun h₂ => (hs.1 ⟨he, h₂⟩).not_gt hse
    exact (mul_lt_mul_left h₂ _).trans_le h₁
  · obtain ⟨r, hcr, hrd⟩ := exists_between hcd
    have hr : r ∈ Ioo lo hi := ⟨hc.1.trans hcr, hrd.trans hd.2⟩
    obtain ⟨e, he, hes, h₁⟩ := hx.exists_lt_right s hs' r hr d hd hrd
    obtain ⟨f, hf, hef, -⟩ := hs.exists_between hes
    have h₂ : x e ≤ g := ((hx.strictMonoOn he hf.1 hef).le).trans hf.2
    rw [mul_inv_rev, inv_inv]
    calc x s * g⁻¹ ≤ x s * (x e)⁻¹ := mul_le_mul_right (inv_le_inv_iff.2 h₂) _
      _ ≤ x d * (x r)⁻¹ := h₁
      _ < x d * (x c)⁻¹ := mul_lt_mul_right (inv_lt_inv_iff.2 (hx.strictMonoOn hc hr hcr)) _

/-- **The quotient by the negligible elements.** If the negligible elements form a normal subgroup,
then the quotient `V` is an ordered group, and the family `x` defines a chart of `V` on a smaller
interval. -/
theorem exists_isMulChart (hx : IsLetterFamily (Ioo lo hi) x) (ho : o ∈ Ioo lo hi) (hone : x o = 1)
    (hsup : ∀ g : Γ, L.DefinableOver (univ : Set M) fun a : M => a ∈ Ioo lo hi ∧ x a ≤ g)
    (hrel : L.DefinableOver (univ : Set M) fun p : (M × M) × (M × M) × M × M =>
      ((p.1.1 ∈ Ioo lo hi ∧ p.1.2 ∈ Ioo lo hi) ∧ (p.2.1.1 ∈ Ioo lo hi ∧ p.2.1.2 ∈ Ioo lo hi) ∧
        p.2.2.1 ∈ Ioo lo hi ∧ p.2.2.2 ∈ Ioo lo hi) ∧
      x p.1.1 * x p.1.2 ≤ x p.2.2.2 * (x p.2.2.1)⁻¹ * (x p.2.1.1 * x p.2.1.2))
    (hnormal : ∀ g n, IsNegligible (Ioo lo hi) x n → IsNegligible (Ioo lo hi) x (g * n * g⁻¹)) :
    ∃ (V : Type w) (_ : Group V) (_ : LinearOrder V) (_ : MulLeftStrictMono V)
      (_ : MulRightStrictMono V) (π : Γ →* V) (lo' hi' : M), lo ≤ lo' ∧ hi' ≤ hi ∧ Monotone π ∧
        Function.Surjective π ∧ (∀ g, π g = 1 ↔ IsNegligible (Ioo lo hi) x g) ∧
        IsMulChart L lo' hi' o fun a => π (x a) := by
  have : MulLeftMono Γ := mulLeftMono_of_mulLeftStrictMono Γ
  have : MulRightMono Γ := mulRightMono_of_mulRightStrictMono Γ
  obtain ⟨V, _, _, _, _, π, hmono, hsurj, hker⟩ := exists_orderedQuotient hx.negligible
    ⟨fun n hn g => hnormal g n hn⟩ hx.ordConnected_negligible
  have : MulLeftMono V := mulLeftMono_of_mulLeftStrictMono V
  have : MulRightMono V := mulRightMono_of_mulRightStrictMono V
  have heq : ∀ {g h}, IsNegligible (Ioo lo hi) x (g * h⁻¹) → π g = π h := fun hgh => by
    have h₁ := (hker _).2 hgh
    rwa [map_mul, map_inv, mul_inv_eq_one] at h₁
  -- the family is strictly increasing in the quotient, and its image is convex
  have hκ : StrictMonoOn (fun a => π (x a)) (Ioo lo hi) := fun a ha b hb hab => by
    refine lt_of_le_of_ne (hmono (hx.strictMonoOn ha hb hab).le) fun h₁ => ?_
    have h₂ : x b * (x a)⁻¹ ∈ hx.negligible := (hker _).1 (by
      rw [map_mul, map_inv, mul_inv_eq_one]
      exact h₁.symm)
    exact (h₂ a ha b hb hab).1.ne rfl
  have hone' : π (x o) = 1 := by rw [hone, map_one]
  have hval : ∀ {a b : M}, a ∈ Ioo lo hi → b ∈ Ioo lo hi → ∀ v ∈ Icc (π (x a)) (π (x b)),
      ∃ s ∈ Icc a b, π (x s) = v := fun {a b} ha hb v hv => by
    have hab : a ≤ b := (hκ.le_iff_le ha hb).1 (hv.1.trans hv.2)
    rcases eq_or_lt_of_le hv.1 with h₁ | h₁
    · exact ⟨a, ⟨le_rfl, hab⟩, h₁⟩
    rcases eq_or_lt_of_le hv.2 with h₂ | h₂
    · exact ⟨b, ⟨hab, le_rfl⟩, h₂.symm⟩
    obtain ⟨g, rfl⟩ := hsurj v
    obtain ⟨s, hs, hsg⟩ := hx.exists_isNegligible_mul_inv (hsup g) ha hb (hmono.reflect_lt h₁).le
      (hmono.reflect_lt h₂).le
    exact ⟨s, hs, (heq hsg).symm⟩
  -- a symmetric interval
  obtain ⟨b₀, hob, hb⟩ := exists_between ho.2
  obtain ⟨a₀, ha, hao⟩ := exists_between ho.1
  have hb' : b₀ ∈ Ioo lo hi := ⟨ho.1.trans hob, hb⟩
  have ha' : a₀ ∈ Ioo lo hi := ⟨ha, hao.trans ho.2⟩
  have h₁ : 1 < π (x b₀) := hone'.symm.trans_lt (hκ ho hb' hob)
  have h₂ : π (x a₀) < 1 := (hκ ha' ho hao).trans_eq hone'
  obtain ⟨v, hv, hvb, hva⟩ : ∃ v, 1 < v ∧ v ≤ π (x b₀) ∧ v ≤ (π (x a₀))⁻¹ :=
    ⟨min (π (x b₀)) (π (x a₀))⁻¹, lt_min h₁ (Left.one_lt_inv_iff.2 h₂), min_le_left _ _,
      min_le_right _ _⟩
  have hv' : v⁻¹ < 1 := Left.inv_lt_one_iff.2 hv
  obtain ⟨hi', hhi, hhiv⟩ := hval ho hb' v ⟨hone'.trans_le hv.le, hvb⟩
  obtain ⟨lo', hlo, hlov⟩ := hval ha' ho v⁻¹ ⟨le_inv_of_le_inv hva, hv'.le.trans_eq hone'.symm⟩
  have hhi' : hi' ∈ Ioo lo hi := ⟨ho.1.trans_le hhi.1, hhi.2.trans_lt hb'.2⟩
  have hlo' : lo' ∈ Ioo lo hi := ⟨ha'.1.trans_le hlo.1, hlo.2.trans_lt ho.2⟩
  have hsub : Ioo lo' hi' ⊆ Ioo lo hi := Ioo_subset_Ioo hlo'.1.le hhi'.2.le
  have hmem : ∀ {m}, m ∈ Ioo lo hi → (m ∈ Ioo lo' hi' ↔ v⁻¹ < π (x m) ∧ π (x m) < v) :=
    fun hm => by
      rw [← hlov, ← hhiv]
      exact and_congr (hκ.lt_iff_lt hlo' hm).symm (hκ.lt_iff_lt hm hhi').symm
  -- the order of the quotient
  have hle : ∀ g h : Γ, π g ≤ π h ↔ ∀ c ∈ Ioo lo hi, ∀ d ∈ Ioo lo hi, c < d →
      g ≤ x d * (x c)⁻¹ * h := fun g h => by
    constructor
    · intro h₁ c hc d hd hcd
      rcases le_or_gt g h with h₂ | h₂
      · exact h₂.trans (le_mul_of_one_le_left' (hx.one_lt hc hd hcd).le)
      · refine (mul_inv_lt_iff_lt_mul.1 ((hker (g * h⁻¹)).1 ?_ c hc d hd hcd).1).le
        rw [map_mul, map_inv, mul_inv_eq_one]
        exact h₁.antisymm (hmono h₂.le)
    · intro h₁
      by_contra h₂
      refine (not_le.1 h₂).ne' (heq fun c hc d hd hcd => ⟨?_, ?_⟩)
      · obtain ⟨e, hce, hed⟩ := exists_between hcd
        have he : e ∈ Ioo lo hi := ⟨hc.1.trans hce, hed.trans hd.2⟩
        exact (mul_inv_le_iff_le_mul.2 (h₁ e he d hd hed)).trans_lt
          (mul_lt_mul_right (inv_lt_inv_iff.2 (hx.strictMonoOn hc he hce)) _)
      · rw [mul_inv_rev, inv_inv]
        refine lt_trans ?_ (hx.one_lt hc hd hcd)
        rw [mul_inv_lt_iff_lt_mul, one_mul]
        exact hmono.reflect_lt (not_le.1 h₂)
  refine ⟨V, _, _, ‹_›, ‹_›, π, lo', hi', hlo'.1.le, hhi'.2.le, hmono, hsurj, hker, ?_⟩
  refine ⟨(hmem ho).2 ⟨hv'.trans_eq hone'.symm, hone'.trans_lt hv⟩, hone', hκ.mono hsub, ⟨?_⟩,
    fun a ha => ?_, ?_⟩
  · rintro - ⟨a, ha, rfl⟩ - ⟨b, hb, rfl⟩ w hw
    obtain ⟨s, hs, hsw⟩ := hval (hsub ha) (hsub hb) w hw
    exact ⟨s, ⟨ha.1.trans_le hs.1, hs.2.trans_lt hb.2⟩, hsw⟩
  · have h₃ := (hmem (hsub ha)).1 ha
    obtain ⟨s, hs, hsw⟩ := hval hlo' hhi' (π (x a))⁻¹ ⟨hlov.trans_le (inv_le_inv_iff.2 h₃.2.le),
      (inv_le_of_inv_le h₃.1.le).trans_eq hhiv.symm⟩
    refine ⟨s, (hmem ⟨hlo'.1.trans_le hs.1, hs.2.trans_lt hhi'.2⟩).2 ?_, hsw⟩
    rw [hsw]
    exact ⟨inv_lt_inv_iff.2 h₃.2, inv_lt_of_inv_lt h₃.1⟩
  · -- the order of the quotient is definable
    have hI : ∀ p q : M, L.DefinableOver (univ : Set M) fun m => m ∈ Ioo p q :=
      isDefinableSetOver_Ioo
    have h₃ : L.DefinableOver (univ : Set M) fun q : (M × M) × M × M =>
        ∀ c d, (c ∈ Ioo lo hi ∧ d ∈ Ioo lo hi ∧ c < d) →
          ((q.1.1 ∈ Ioo lo hi ∧ q.1.2 ∈ Ioo lo hi) ∧ (q.2.1 ∈ Ioo lo hi ∧ q.2.2 ∈ Ioo lo hi) ∧
            c ∈ Ioo lo hi ∧ d ∈ Ioo lo hi) ∧
              x q.1.1 * x q.1.2 ≤ x d * (x c)⁻¹ * (x q.2.1 * x q.2.2) :=
      .forall_elem (.forall_elem (.imp (.and ((hI lo hi).comp (.comp .snd .fst))
        (.and ((hI lo hi).comp .snd) (.lt (.comp .snd .fst) .snd)))
          (hrel.comp (g := fun z : (((M × M) × M × M) × M) × M => (z.1.1.1, z.1.1.2, z.1.2, z.2))
            (.prodMk (.comp .fst (.comp .fst .fst)) (.prodMk (.comp .snd (.comp .fst .fst))
              (.prodMk (.comp .snd .fst) .snd))))))
    refine (DefinableOver.and (.and (.and ((hI lo' hi').comp (.comp .fst .fst))
      ((hI lo' hi').comp (.comp .snd .fst))) (.and ((hI lo' hi').comp (.comp .fst .snd))
        ((hI lo' hi').comp (.comp .snd .snd)))) h₃).congr' fun q =>
          propext (and_congr_right fun hq => ?_)
    rw [← map_mul, ← map_mul, hle]
    exact ⟨fun h c hc d hd hcd => (h c d ⟨hc, hd, hcd⟩).2, fun h c d hcd =>
      ⟨⟨⟨hsub hq.1.1, hsub hq.1.2⟩, ⟨hsub hq.2.1, hsub hq.2.2⟩, hcd.1, hcd.2.1⟩,
        h c hcd.1 d hcd.2.1 hcd.2.2⟩⟩

end IsLetterFamily

end P0109.General
