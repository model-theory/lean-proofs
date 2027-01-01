module

public import Formalized.P0109.General.Field.ChartedGroup
public import Formalized.P0109.General.Field.LetterFamily
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Formalized.Common.FieldSort
import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# Ordered groups with a chart as quotients

Let `Γ` be a group with a total order that is invariant under all translations, and let `x a`, for
`a` in an interval of `M`, be a strictly increasing family of elements of `Γ`. Suppose that every
quotient `x d * (x c)⁻¹` with `c < d` is larger than all quotients `x b * (x a)⁻¹` for a given `a`
if `b > a` is close to `a`, and similar conditions (`IsLetterFamily`). Then we divide by the
elements that are smaller than all `x d * (x c)⁻¹`. In the quotient, the family becomes a chart.

* `exists_intervalChart_of_letters`: we get an ordered abelian group with a chart. Here `Γ` need not
  be commutative, but in the quotient the elements of the chart commute with each other
  (`IsMulChart.commute`).
* `exists_intervalChart_of_letters_add`: if the group is commutative, then we get the chart on the
  whole quotient, together with the projection.

In both cases the interval of the chart may be smaller, because it has to be symmetric.

The first theorem gives the group of the slopes of a nice family (file `OfNiceFamily`), and the
second one the group of the slopes of a function (file `SlopeGroup`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set Filter Topology

universe u v w

namespace P0109.General

variable {L : Language.{u, v}} {M : Type w} [LinearOrder M] [DenselyOrdered M] [NoMinOrder M]
  [NoMaxOrder M] [L.IsOrdered] [L.Structure M] [L.OrderedStructure M] [L.IsOMinimal M]

omit [NoMinOrder M] in
/-- **An ordered abelian group from a family in an ordered group.** The group `Γ` need not be
commutative. -/
theorem exists_intervalChart_of_letters {Γ : Type w} [Group Γ] [LinearOrder Γ]
    [MulLeftStrictMono Γ] [MulRightStrictMono Γ] {lo hi o : M} (ho : o ∈ Ioo lo hi) {x : M → Γ}
    (hx : IsLetterFamily (Ioo lo hi) x) (hone : x o = 1)
    (hsup : ∀ g : Γ, L.DefinableOver (univ : Set M) fun a : M => a ∈ Ioo lo hi ∧ x a ≤ g)
    (hrel : L.DefinableOver (univ : Set M) fun p : (M × M) × (M × M) × M × M =>
      ((p.1.1 ∈ Ioo lo hi ∧ p.1.2 ∈ Ioo lo hi) ∧ (p.2.1.1 ∈ Ioo lo hi ∧ p.2.1.2 ∈ Ioo lo hi) ∧
        p.2.2.1 ∈ Ioo lo hi ∧ p.2.2.2 ∈ Ioo lo hi) ∧
      x p.1.1 * x p.1.2 ≤ x p.2.2.2 * (x p.2.2.1)⁻¹ * (x p.2.1.1 * x p.2.1.2)) :
    ∃ (V : Type w) (_ : AddCommGroup V) (_ : LinearOrder V) (_ : IsOrderedAddMonoid V)
      (κ : IntervalChart L M V), lo ≤ κ.lo ∧ κ.hi ≤ hi ∧ κ.zero = o := by
  classical
  let : TopologicalSpace M := Preorder.topology M
  have : OrderTopology M := ⟨rfl⟩
  -- the family in the normalizer of the negligible elements
  let G : Subgroup Γ := Subgroup.normalizer (hx.negligible : Set Γ)
  let y : M → G := fun a => if h : a ∈ Ioo lo hi then ⟨x a, hx.mem_normalizer ho hone h⟩ else 1
  have hy : ∀ a ∈ Ioo lo hi, (y a : Γ) = x a := fun a ha => congrArg Subtype.val (dite_eq_left ha)
  have : MulLeftStrictMono G := ⟨fun a b c h => mul_lt_mul_right (α := Γ) h a⟩
  have : MulRightStrictMono G := ⟨fun a b c h => mul_lt_mul_left (α := Γ) h a⟩
  have hyr : ∀ {a b c d}, a ∈ Ioo lo hi → b ∈ Ioo lo hi → c ∈ Ioo lo hi → d ∈ Ioo lo hi →
      x b * (x a)⁻¹ ≤ x d * (x c)⁻¹ → y b * (y a)⁻¹ ≤ y d * (y c)⁻¹ := fun ha hb hc hd h => by
    change (y _ : Γ) * (y _ : Γ)⁻¹ ≤ (y _ : Γ) * (y _ : Γ)⁻¹
    rwa [hy _ ha, hy _ hb, hy _ hc, hy _ hd]
  have hyl : ∀ {a b c d}, a ∈ Ioo lo hi → b ∈ Ioo lo hi → c ∈ Ioo lo hi → d ∈ Ioo lo hi →
      (x a)⁻¹ * x b ≤ (x c)⁻¹ * x d → (y a)⁻¹ * y b ≤ (y c)⁻¹ * y d := fun ha hb hc hd h => by
    change (y _ : Γ)⁻¹ * (y _ : Γ) ≤ (y _ : Γ)⁻¹ * (y _ : Γ)
    rwa [hy _ ha, hy _ hb, hy _ hc, hy _ hd]
  have hletters : IsLetterFamily (Ioo lo hi) y := by
    refine ⟨fun a ha b hb hab => ?_, fun a ha c hc d hd hcd => ?_, fun a ha c hc d hd hcd => ?_,
      fun a ha c hc d hd hcd => ?_, fun a ha c hc d hd hcd => ?_⟩
    · change (y a : Γ) < y b
      rw [hy a ha, hy b hb]
      exact hx.strictMonoOn ha hb hab
    · obtain ⟨b, hb, hab, h⟩ := hx.exists_gt_right a ha c hc d hd hcd
      exact ⟨b, hb, hab, hyr ha hb hc hd h⟩
    · obtain ⟨b, hb, hab, h⟩ := hx.exists_lt_right a ha c hc d hd hcd
      exact ⟨b, hb, hab, hyr hb ha hc hd h⟩
    · obtain ⟨b, hb, hab, h⟩ := hx.exists_gt_left a ha c hc d hd hcd
      exact ⟨b, hb, hab, hyl ha hb hc hd h⟩
    · obtain ⟨b, hb, hab, h⟩ := hx.exists_lt_left a ha c hc d hd hcd
      exact ⟨b, hb, hab, hyl hb ha hc hd h⟩
  have hneg : ∀ g : G, IsNegligible (Ioo lo hi) y g ↔ IsNegligible (Ioo lo hi) x (g : Γ) :=
    fun g => forall₂_congr fun c hc => forall₂_congr fun d hd => forall_congr' fun _ => by
      change ((g : Γ) < (y d : Γ) * (y c : Γ)⁻¹ ∧ (g : Γ)⁻¹ < (y d : Γ) * (y c : Γ)⁻¹) ↔ _
      rw [hy c hc, hy d hd]
  obtain ⟨V, _, _, _, _, π, lo', hi', hlo, hhi, -, -, -, hκ⟩ :=
    hletters.exists_isMulChart (L := L) ho (Subtype.ext ((hy o ho).trans hone))
      (fun g => (hsup g).congr' fun a => propext (and_congr_right fun ha => by
        change x a ≤ g ↔ (y a : Γ) ≤ g
        rw [hy a ha]))
      (hrel.congr' fun p => propext (and_congr_right fun hp => by
        change _ ↔ (y p.1.1 : Γ) * y p.1.2 ≤
          y p.2.2.2 * (y p.2.2.1 : Γ)⁻¹ * (y p.2.1.1 * y p.2.1.2)
        rw [hy _ hp.1.1, hy _ hp.1.2, hy _ hp.2.1.1, hy _ hp.2.1.2, hy _ hp.2.2.1, hy _ hp.2.2.2]))
      fun g n hn => (hneg _).2 ((Subgroup.mem_normalizer_iff.1 g.2 n).1 ((hneg n).1 hn))
  -- the image of the chart generates a commutative subgroup of the quotient
  let C : Subgroup V := Subgroup.closure ((fun a => π (y a)) '' Ioo lo' hi')
  have hC : IsMulCommutative C := Subgroup.isMulCommutative_closure (by
    rintro - ⟨a, ha, rfl⟩ - ⟨b, hb, rfl⟩ -
    exact hκ.commute ha hb)
  let : CommGroup C := { (inferInstance : Group C) with mul_comm := mul_comm' }
  have : MulLeftMono V := mulLeftMono_of_mulLeftStrictMono V
  have : MulRightMono V := mulRightMono_of_mulRightStrictMono V
  have : IsOrderedMonoid C := ⟨fun a b h c => mul_le_mul_left (α := V) h c,
    fun a b h c => mul_le_mul_right (α := V) h c⟩
  obtain ⟨κ, hκlo, hκhi, hκo, -⟩ := hκ.exists_intervalChart (W := Additive C)
    (C.subtype.comp (MulEquiv.multiplicativeAdditive C).toMonoidHom) (fun _ _ h => h)
    fun a ha => ⟨.ofAdd (.ofMul ⟨_, Subgroup.subset_closure ⟨a, ha, rfl⟩⟩), rfl⟩
  exact ⟨Additive C, inferInstance, inferInstance, inferInstance, κ, hlo.trans_eq hκlo.symm,
    hκhi.trans_le hhi, hκo⟩

omit [NoMinOrder M] [NoMaxOrder M] in
/-- **The commutative case.** Here the chart is defined by the projection `π` to the quotient, whose
kernel consists of the elements that are smaller than all `x d - x c` with `c < d`. -/
theorem exists_intervalChart_of_letters_add {W : Type w} [AddCommGroup W] [LinearOrder W]
    [IsOrderedAddMonoid W] {lo hi o : M} (ho : o ∈ Ioo lo hi) {x : M → W}
    (hx : StrictMonoOn x (Ioo lo hi))
    (hgt : ∀ a ∈ Ioo lo hi, ∀ c ∈ Ioo lo hi, ∀ d ∈ Ioo lo hi, c < d →
      ∃ b ∈ Ioo lo hi, a < b ∧ x b - x a ≤ x d - x c)
    (hlt : ∀ a ∈ Ioo lo hi, ∀ c ∈ Ioo lo hi, ∀ d ∈ Ioo lo hi, c < d →
      ∃ b ∈ Ioo lo hi, b < a ∧ x a - x b ≤ x d - x c)
    (hsup : ∀ g : W, L.DefinableOver (univ : Set M) fun a : M => a ∈ Ioo lo hi ∧ x a ≤ g)
    (hrel : L.DefinableOver (univ : Set M) fun p : (M × M) × (M × M) × M × M =>
      ((p.1.1 ∈ Ioo lo hi ∧ p.1.2 ∈ Ioo lo hi) ∧ (p.2.1.1 ∈ Ioo lo hi ∧ p.2.1.2 ∈ Ioo lo hi) ∧
        p.2.2.1 ∈ Ioo lo hi ∧ p.2.2.2 ∈ Ioo lo hi) ∧
      x p.1.1 + x p.1.2 ≤ x p.2.2.2 - x p.2.2.1 + (x p.2.1.1 + x p.2.1.2)) :
    ∃ (T : Type w) (_ : AddCommGroup T) (_ : LinearOrder T) (_ : IsOrderedAddMonoid T)
      (κ : IntervalChart L M T) (π : W →+ T), lo ≤ κ.lo ∧ κ.hi ≤ hi ∧ κ.zero = o ∧ Monotone π ∧
        Function.Surjective π ∧ (∀ a ∈ κ.source, κ.toFun a = π (x a - x o)) ∧
        ∀ g, π g = 0 ↔ ∀ c ∈ Ioo lo hi, ∀ d ∈ Ioo lo hi, c < d → |g| < x d - x c := by
  -- the family in the group `W`, written multiplicatively, with the value `1` at `o`
  let y (a : M) : Multiplicative W := .ofAdd (x a - x o)
  have hright (a b : M) : y b * (y a)⁻¹ = .ofAdd (x b - x a) :=
    congrArg Multiplicative.ofAdd (by abel : x b - x o + -(x a - x o) = x b - x a)
  have hleft (a b : M) : (y a)⁻¹ * y b = .ofAdd (x b - x a) := by rw [mul_comm, hright]
  have hy : IsLetterFamily (Ioo lo hi) y :=
    { strictMonoOn := fun a ha b hb hab => sub_lt_sub_right (hx ha hb hab) (x o)
      exists_gt_right := by simpa only [hright, Multiplicative.ofAdd_le] using hgt
      exists_lt_right := by simpa only [hright, Multiplicative.ofAdd_le] using hlt
      exists_gt_left := by simpa only [hleft, Multiplicative.ofAdd_le] using hgt
      exists_lt_left := by simpa only [hleft, Multiplicative.ofAdd_le] using hlt }
  have hle (a b c d r s : M) : x a + x b ≤ x s - x r + (x c + x d) ↔
      y a * y b ≤ y s * (y r)⁻¹ * (y c * y d) := by
    change _ ↔ x a - x o + (x b - x o) ≤ x s - x o + -(x r - x o) + (x c - x o + (x d - x o))
    rw [← sub_nonneg, ← sub_nonneg (b := x a - x o + (x b - x o))]
    exact iff_of_eq (congrArg (0 ≤ ·) (by abel))
  obtain ⟨V, _, _, _, _, π, lo', hi', hlo, hhi, hπ, hπs, hker, hchart⟩ :=
    hy.exists_isMulChart (L := L) ho (congrArg Multiplicative.ofAdd (sub_self (x o)))
      (fun g => (hsup (g.toAdd + x o)).congr' fun a =>
        propext (and_congr_right fun _ => sub_le_iff_le_add.symm))
      (hrel.congr' fun p => propext (and_congr_right fun _ => hle _ _ _ _ _ _))
      fun g n hn => by rwa [mul_inv_cancel_comm]
  have : MulRightMono V := mulRightMono_of_mulRightStrictMono V
  have hmono (a b : V) (hab : a ≤ b) (c : V) : a * c ≤ b * c := mul_le_mul_left hab c
  -- the quotient is commutative
  let _ : CommGroup V := { ‹Group V› with
    mul_comm := fun a b => by
      obtain ⟨a, rfl⟩ := hπs a
      obtain ⟨b, rfl⟩ := hπs b
      rw [← map_mul, ← map_mul, mul_comm] }
  obtain ⟨κ, h₁, h₂, h₃, h₄⟩ := hchart.exists_intervalChart (W := Additive V)
    (MulEquiv.multiplicativeAdditive V).toMonoidHom (fun _ _ h => h) fun a _ => ⟨_, rfl⟩
  refine ⟨Additive V, inferInstance, inferInstance, ?_, κ, π.toAdditiveRight, h₁ ▸ hlo, h₂ ▸ hhi,
    h₃, hπ, hπs, fun a ha => h₄ a ?_, fun g => (hker (.ofAdd g)).trans ?_⟩
  · exact { add_le_add_left := hmono }
  · rw [← h₁, ← h₂]
    exact ha
  · refine forall₂_congr fun c _ => forall₂_congr fun d _ => forall_congr' fun _ => ?_
    rw [hright]
    exact max_lt_iff.symm

end P0109.General
