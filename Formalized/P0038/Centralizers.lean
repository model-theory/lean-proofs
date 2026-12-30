module

public import Formalized.Common.StrictOrder
public import Formalized.P0038.LargeSets
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.Order.Filter.Cocardinal
import Formalized.Common.Monster.Size
import Mathlib.ModelTheory.Skolem
import Mathlib.Tactic.Group

/-!
# P0038: centralizers in groups with a notion of large sets

Let `G` be a group that is not abelian, with a proper filter of *large* subsets that is invariant
under translations. Suppose that, for every element `a` that is not central, the set of the elements
that do not commute with `a` is large and the conjugacy class of `a` is large. Then there are
elements `g` and `h` such that `h * g * h⁻¹ = g * g`, and `g * g` commutes with more elements than
`g` does (`P0038.exists_mul_eq_mul_self_mul`). So the centralizers of the elements
`hⁿ * g * h⁻ⁿ = g ^ 2 ^ n` are a strictly increasing sequence
(`P0038.strictMono_centralizer`). This is a form of an argument of J. Reineke, *Minimale
Gruppen*, Z. Math. Logik Grundlagen Math. 21 (1975), 357–359.

There are two applications. In the first one a set is large if it contains the complement of the
closure of a finite set, and in the second one if its complement is countable.

* `P0038.IsHomogeneousPregeometry.isConj_of_notMem_center`: in a group with a pregeometry of
  infinite dimension that has property (H), any two elements that are not central are conjugate.
* `P0038.IsHomogeneousPregeometry.not_isNSOP`, `P0038.IsNonclassical.not_isNSOP`: let `G` be a
  group with a pregeometry of infinite dimension that has property (H), for example a non-classical
  group. If `G` is not abelian, then its theory has the strict order property, with the formula
  `x * y = y * x`.
* `P0038.IsQuasiMinimal.not_isNSOP`: the theory of a quasi-minimal group that is not abelian has the
  strict order property, with the same formula.
* `P0038.IsQuasiMinimal.mul_comm_of_isSaturated`: a quasi-minimal group that is `ℵ₁`-saturated is
  abelian. So a group that is not abelian has no elementary extension that is both quasi-minimal and
  `ℵ₁`-saturated (`P0038.not_isSaturated_of_isQuasiMinimal`).

The strict order property is known, for non-classical groups and for quasi-minimal groups.
T. Hyttinen, O. Lessmann and S. Shelah find a strictly increasing sequence of centralizers in the
quotient of a non-classical group by its center (*Interpreting groups and fields in some
nonelementary classes*, J. Math. Log. 5 (2005), 1–47, proof of Theorem 1.10). H. Maesono proves the
property for quasi-minimal groups whose quotient by the center is not abelian (*On quasi-minimal
ω-stable groups*, RIMS Kôkyûroku 1555 (2007), 70–72, Proposition 4). L. Haykazyan states it for both
kinds of groups (*Groups with locally modular homogeneous pregeometries are commutative*, Proc.
Amer. Math. Soc. 146 (2018), 1325–1330, page 2 of arXiv:1702.06043v2).
-/

@[expose] public section

universe u v w

open FirstOrder FirstOrder.Language Set
open scoped Cardinal

namespace P0038

attribute [local instance] TauCeti.Group.structureOfGroup

/-! ### Reineke's argument -/

section Reineke

variable {G : Type u} [Group G] {F : Filter G}

/-- If the conjugacy classes of `b` and `b'` belong to a proper filter, then `b` and `b'` are
conjugate. -/
theorem exists_mul_eq_mul_of_mem [F.NeBot] {b b' : G} (hb : {x | ∃ c, c * b = x * c} ∈ F)
    (hb' : {x | ∃ c, c * b' = x * c} ∈ F) : ∃ c, c * b = b' * c := by
  obtain ⟨x, ⟨c, hc⟩, c', hc'⟩ := F.nonempty_of_mem (F.inter_mem hb hb')
  have hx : c'⁻¹ * x = b' * c'⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hc', mul_inv_cancel_right]
  exact ⟨c'⁻¹ * c, by rw [mul_assoc, hc, ← mul_assoc, hx, mul_assoc]⟩

/-- **Reineke's argument.** Let `F` be a proper filter on a group `G` that is not abelian. Suppose
that `F` is invariant under translations and that, for every `a` that is not central, it contains
the set of all elements that do not commute with `a` and the conjugacy class of `a`. Then there are
`g`, `h` and `a` such that `h * g * h⁻¹ = g * g` and such that `a` commutes with `g * g` but not
with `g`. -/
theorem exists_mul_eq_mul_self_mul [F.NeBot] (htrans : ∀ (g : G), ∀ X ∈ F, (g * ·) ⁻¹' X ∈ F)
    (hcent : ∀ a ∉ Subgroup.center G, {x | x * a ≠ a * x} ∈ F)
    (hconj : ∀ a ∉ Subgroup.center G, {x | ∃ c, c * a = x * c} ∈ F)
    (hG : ∃ a b : G, a * b ≠ b * a) :
    ∃ g h a : G, h * g = g * g * h ∧ a * (g * g) = g * g * a ∧ a * g ≠ g * a := by
  obtain ⟨a, ha⟩ : ∃ a : G, a ∉ Subgroup.center G := by
    obtain ⟨a, b, hab⟩ := hG
    exact ⟨a, fun h => hab (Subgroup.mem_center_iff.1 h b).symm⟩
  -- all elements that are not central are conjugate
  have hall {b b' : G} (hb : b ∉ Subgroup.center G) (hb' : b' ∉ Subgroup.center G) :
      ∃ c, c * b = b' * c := exists_mul_eq_mul_of_mem (hconj b hb) (hconj b' hb')
  have hcenter : {x | x ∉ Subgroup.center G} ∈ F := F.mem_of_superset (hcent a ha) fun x hx h =>
    hx (Subgroup.mem_center_iff.1 h a).symm
  -- the elements that are not central do not all have the same central square
  have hsq {z : G} (hz : z ∈ Subgroup.center G) : ¬ ∀ x ∉ Subgroup.center G, x * x = z := by
    intro h
    have hzc (x : G) : x * z = z * x := Subgroup.mem_center_iff.1 hz x
    let S : Set G := {y | y ∉ Subgroup.center G ∧ a * y ∉ Subgroup.center G}
    have hSF : S ∈ F := F.inter_mem hcenter (htrans a _ hcenter)
    have hS {y : G} (hy : y ∈ S) : z * (y * a) = a * y := by
      refine mul_right_cancel (b := z) ?_
      calc z * (y * a) * z = a * a * (y * a) * (y * y) := by rw [h a ha, h y hy.1]
        _ = a * (a * y * (a * y)) * y := by simp only [mul_assoc]
        _ = a * y * z := by rw [h _ hy.2, mul_assoc, mul_assoc, hzc]
    obtain ⟨y, hy, hya⟩ := F.nonempty_of_mem (F.inter_mem hSF (hcent a ha))
    obtain ⟨y', hy', hyy'⟩ := F.nonempty_of_mem (F.inter_mem hSF (htrans y _ hSF))
    have h₁ : z * (y * y' * a) = z * (z * (y * y' * a)) := by
      calc z * (y * y' * a) = a * (y * y') := hS hyy'
        _ = z * (y * a) * y' := by rw [hS hy, mul_assoc]
        _ = z * (y * (z * (y' * a))) := by rw [hS hy']; simp only [mul_assoc]
        _ = z * (z * (y * y' * a)) := by
          rw [← mul_assoc y z, hzc]
          simp only [mul_assoc]
    have hz₁ : z = 1 := by simpa using (mul_left_cancel h₁).symm
    have h₂ := hS hy
    rw [hz₁, one_mul] at h₂
    exact hya h₂
  have hconj_sq {b x c : G} (hc : c * b = x * c) : x * x = c * (b * b) * c⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← hc, ← mul_assoc, ← hc, mul_assoc]
  -- the elements `a` and `a⁻¹` are conjugate
  obtain ⟨g, hg⟩ := hall ha (fun h => ha (inv_mem_iff.1 h) : a⁻¹ ∉ Subgroup.center G)
  have hag : a * g = g * a⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, hg, mul_inv_cancel_left]
  have hag₁ : a * g ≠ g * a := by
    intro h
    have haa : a * a = 1 := by
      rw [mul_eq_one_iff_eq_inv]
      exact mul_right_cancel (h.trans hg)
    refine hsq (one_mem _) fun x hx => ?_
    obtain ⟨c, hc⟩ := hall ha hx
    rw [hconj_sq hc, haa, mul_one, mul_inv_cancel]
  have hg₁ : g ∉ Subgroup.center G := fun h => hag₁ (Subgroup.mem_center_iff.1 h a)
  have hg₂ : g * g ∉ Subgroup.center G := by
    refine fun hz => hsq hz fun x hx => ?_
    obtain ⟨c, hc⟩ := hall hg₁ hx
    rw [hconj_sq hc, Subgroup.mem_center_iff.1 hz c, mul_inv_cancel_right]
  obtain ⟨h, hh⟩ := hall hg₁ hg₂
  refine ⟨g, h, a, hh, ?_, hag₁⟩
  rw [← mul_assoc, hag, mul_assoc, ← hg, mul_assoc]

/-- If `h * g * h⁻¹ = g * g` and if `a` commutes with `g * g` but not with `g`, then the
centralizers of the elements `hⁿ * g * h⁻ⁿ` are strictly increasing. -/
theorem strictMono_centralizer {g h a : G} (hh : h * g = g * g * h)
    (ha : a * (g * g) = g * g * a) (ha' : a * g ≠ g * a) :
    StrictMono fun n : ℕ => {x | x * (h ^ n * g * (h ^ n)⁻¹) = h ^ n * g * (h ^ n)⁻¹ * x} := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  -- the next element is the square of the element before
  have hsq : h ^ (n + 1) * g * (h ^ (n + 1))⁻¹ =
      h ^ n * g * (h ^ n)⁻¹ * (h ^ n * g * (h ^ n)⁻¹) := by
    rw [pow_succ, mul_assoc (h ^ n) h g, hh]
    group
  have hsq' : h ^ (n + 1) * g * (h ^ (n + 1))⁻¹ = h ^ n * (g * g) * (h ^ n)⁻¹ := by
    rw [hsq]
    group
  refine ⟨fun x hx => ?_, fun hsub => ha' ?_⟩
  · have hx : x * (h ^ n * g * (h ^ n)⁻¹) = h ^ n * g * (h ^ n)⁻¹ * x := hx
    change x * (h ^ (n + 1) * g * (h ^ (n + 1))⁻¹) = h ^ (n + 1) * g * (h ^ (n + 1))⁻¹ * x
    rw [hsq, ← mul_assoc, hx, mul_assoc, hx]
    simp only [mul_assoc]
  · have h₁ : h ^ n * a * (h ^ n)⁻¹ * (h ^ (n + 1) * g * (h ^ (n + 1))⁻¹) =
        h ^ (n + 1) * g * (h ^ (n + 1))⁻¹ * (h ^ n * a * (h ^ n)⁻¹) := by
      calc _ = h ^ n * (a * (g * g)) * (h ^ n)⁻¹ := by rw [hsq']; group
        _ = _ := by rw [ha, hsq']; group
    have h₂ : h ^ n * a * (h ^ n)⁻¹ * (h ^ n * g * (h ^ n)⁻¹) =
        h ^ n * g * (h ^ n)⁻¹ * (h ^ n * a * (h ^ n)⁻¹) := hsub h₁
    have h₃ : h ^ n * (a * g) * (h ^ n)⁻¹ = h ^ n * (g * a) * (h ^ n)⁻¹ := by
      calc _ = h ^ n * a * (h ^ n)⁻¹ * (h ^ n * g * (h ^ n)⁻¹) := by group
        _ = _ := by rw [h₂]; group
    exact mul_left_cancel (mul_right_cancel h₃)

/-- Under the assumptions of `P0038.strictMono_centralizer` the centralizer of `g` is infinite. -/
theorem infinite_centralizer {g h a : G} (hh : h * g = g * g * h)
    (ha : a * (g * g) = g * g * a) (ha' : a * g ≠ g * a) : {x | x * g = g * x}.Infinite := by
  intro hfin
  -- conjugation with `h` maps the centralizer of `g` onto the centralizer of `g * g`
  have himage : {x | x * (g * g) = g * g * x} ⊆ (fun x => h * x * h⁻¹) '' {x | x * g = g * x} := by
    intro x hx
    have hx : x * (g * g) = g * g * x := hx
    have hgg : g * g = h * g * h⁻¹ := by rw [hh, mul_inv_cancel_right]
    refine ⟨h⁻¹ * x * h, ?_, by group⟩
    rw [hgg] at hx
    change h⁻¹ * x * h * g = g * (h⁻¹ * x * h)
    calc h⁻¹ * x * h * g = h⁻¹ * (x * (h * g * h⁻¹)) * h := by group
      _ = g * (h⁻¹ * x * h) := by rw [hx]; group
  have hlt : {x | x * g = g * x} ⊂ {x | x * (g * g) = g * g * x} := by
    refine ⟨fun x hx => ?_, fun hsub => ha' (hsub ha)⟩
    have hx : x * g = g * x := hx
    change x * (g * g) = g * g * x
    rw [← mul_assoc, hx, mul_assoc, hx, mul_assoc]
  have h₁ := ncard_lt_ncard hlt ((hfin.image _).subset himage)
  have h₂ := (ncard_le_ncard himage (hfin.image _)).trans (ncard_image_le hfin)
  omega

/-- If the centralizer of `a` belongs to a proper filter that is invariant under translations, then
`a` is central. -/
theorem mem_center_of_mem [F.NeBot] (htrans : ∀ (g : G), ∀ X ∈ F, (g * ·) ⁻¹' X ∈ F) {a : G}
    (ha : {x | x * a = a * x} ∈ F) : a ∈ Subgroup.center G := by
  refine Subgroup.mem_center_iff.2 fun g => ?_
  obtain ⟨x, hx, hgx⟩ := F.nonempty_of_mem (F.inter_mem ha (htrans g _ ha))
  have hx : x * a = a * x := hx
  have hgx : g * x * a = a * (g * x) := hgx
  refine mul_right_cancel (b := x) ?_
  rw [mul_assoc, ← hx, ← mul_assoc, hgx, mul_assoc]

end Reineke

/-! ### Groups with a homogeneous pregeometry -/

section Pregeometry

variable {G : Type u} [Group G] {cl : ClosureOperator (Set G)}

/-- The filter of all subsets of `G` that contain the complement of the closure of a finite set. -/
def IsHomogeneousPregeometry.largeSets (_ : IsHomogeneousPregeometry G cl) : Filter G where
  sets := {X | ∃ A : Set G, A.Finite ∧ (cl A)ᶜ ⊆ X}
  univ_sets := ⟨∅, finite_empty, subset_univ _⟩
  sets_of_superset := fun ⟨A, hA, hX⟩ hXY => ⟨A, hA, hX.trans hXY⟩
  inter_sets := fun ⟨A, hA, hX⟩ ⟨B, hB, hY⟩ => ⟨A ∪ B, hA.union hB, fun _ hx =>
    ⟨hX fun h => hx (cl.monotone subset_union_left h),
      hY fun h => hx (cl.monotone subset_union_right h)⟩⟩

namespace IsHomogeneousPregeometry

variable (h : IsHomogeneousPregeometry G cl)
include h

theorem neBot_largeSets : h.largeSets.NeBot := by
  refine ⟨fun hbot => ?_⟩
  obtain ⟨A, hA, hAe⟩ := Filter.empty_mem_iff_bot.2 hbot
  obtain ⟨x, hx⟩ := h.exists_notMem hA
  exact hAe hx

theorem preimage_mem_largeSets (g : G) (X : Set G) (hX : X ∈ h.largeSets) :
    (g * ·) ⁻¹' X ∈ h.largeSets := by
  obtain ⟨A, hA, hAX⟩ := hX
  refine ⟨insert g A, hA.insert g, fun x hx => hAX fun hgx => hx ?_⟩
  obtain ⟨H, hH⟩ := h.exists_subgroup (cl.isClosed_closure (insert g A))
  have hg : g ∈ H := hH.symm.subset (cl.le_closure _ (mem_insert g A))
  have hgx' : g * x ∈ H := hH.symm.subset (cl.monotone (subset_insert g A) hgx)
  exact hH.subset ((H.mul_mem_cancel_left hg).1 hgx')

/-- An element that is not central does not commute with the elements of a large set. -/
theorem setOf_mul_ne_mem_largeSets {a : G} (ha : a ∉ Subgroup.center G) :
    {x | x * a ≠ a * x} ∈ h.largeSets := by
  have := h.neBot_largeSets
  have hinv (σ : G ≃* G) (hσ : ∀ b ∈ ({a} : Set G), σ b = b) (x : G) (hx : x * a = a * x) :
      σ x * a = a * σ x := by
    have := congrArg σ hx
    rwa [map_mul, map_mul, hσ a rfl] at this
  refine (h.subset_or_compl_subset_of_forall (finite_singleton a) hinv).elim (fun hX => ?_)
    fun hX => absurd (mem_center_of_mem h.preimage_mem_largeSets
      ⟨{a}, finite_singleton a, hX⟩) ha
  exact ⟨{a}, finite_singleton a, fun x hx hxa => hx (hX hxa)⟩

/-- The conjugacy class of an element that is not central is large. -/
theorem setOf_exists_mul_eq_mem_largeSets {a : G} (ha : a ∉ Subgroup.center G) :
    {x | ∃ c, c * a = x * c} ∈ h.largeSets := by
  have := h.neBot_largeSets
  have hinv (σ : G ≃* G) (hσ : ∀ b ∈ ({a} : Set G), σ b = b) (x : G)
      (hx : ∃ c, c * a = x * c) : ∃ c, c * a = σ x * c := by
    obtain ⟨c, hc⟩ := hx
    refine ⟨σ c, ?_⟩
    have := congrArg σ hc
    rwa [map_mul, map_mul, hσ a rfl] at this
  refine (h.subset_or_compl_subset_of_forall (finite_singleton a) hinv).elim (fun hX => ?_)
    fun hX => ⟨{a}, finite_singleton a, hX⟩
  -- otherwise some `x` outside of the closure of `a` has a conjugate `d` of `a` in this closure
  exfalso
  obtain ⟨x, hx⟩ := h.exists_notMem (finite_singleton a)
  let d := x * a * x⁻¹
  have hd : d ∈ cl {a} := hX ⟨x, by simp [d]⟩
  have hcl : cl {a, d} = cl {a} := by
    refine le_antisymm (cl.closure_min ?_ (cl.isClosed_closure {a})) (cl.monotone (by simp))
    exact insert_subset (cl.le_closure _ rfl) (singleton_subset_iff.2 hd)
  -- the set of all `y` with `y * a * y⁻¹ = d` is large, and it is a coset of the centralizer
  have hD : (cl {a, d})ᶜ ⊆ {y | y * a = d * y} := by
    refine (h.subset_or_compl_subset_of_forall (toFinite {a, d}) fun σ hσ y hy => ?_).resolve_left
      fun hsub => hx (hcl.subset (hsub (show x * a = d * x by simp [d])))
    have hy : y * a = d * y := hy
    have := congrArg σ hy
    rwa [map_mul, map_mul, hσ a (by simp), hσ d (by simp)] at this
  refine ha (mem_center_of_mem h.preimage_mem_largeSets (h.largeSets.mem_of_superset
    (h.preimage_mem_largeSets x _ ⟨{a, d}, toFinite _, hD⟩) fun y hy => ?_))
  have hy : x * y * a = d * (x * y) := hy
  have hdx : d * x = x * a := by simp [d]
  refine mul_left_cancel (a := x) ?_
  rw [← mul_assoc, hy, ← mul_assoc, hdx, mul_assoc]

/-- **Conjugate elements.** In a group with a homogeneous pregeometry, any two elements that are not
central are conjugate. T. Hyttinen, O. Lessmann and S. Shelah prove this for the quotient of a
non-classical group by its center (*Interpreting groups and fields in some nonelementary classes*,
J. Math. Log. 5 (2005), Theorem 1.10). -/
theorem isConj_of_notMem_center {a b : G} (ha : a ∉ Subgroup.center G)
    (hb : b ∉ Subgroup.center G) : IsConj a b := by
  have := h.neBot_largeSets
  obtain ⟨c, hc⟩ := exists_mul_eq_mul_of_mem (h.setOf_exists_mul_eq_mem_largeSets ha)
    (h.setOf_exists_mul_eq_mem_largeSets hb)
  exact isConj_iff.2 ⟨c, by rw [hc, mul_inv_cancel_right]⟩

/-- In a group that is not abelian and has a homogeneous pregeometry there are `g`, `h` and `a` such
that `h * g * h⁻¹ = g * g` and such that `a` commutes with `g * g` but not with `g`. -/
theorem exists_mul_eq_mul_self_mul (hG : ∃ a b : G, a * b ≠ b * a) :
    ∃ g k a : G, k * g = g * g * k ∧ a * (g * g) = g * g * a ∧ a * g ≠ g * a :=
  have := h.neBot_largeSets
  P0038.exists_mul_eq_mul_self_mul h.preimage_mem_largeSets
    (fun _ => h.setOf_mul_ne_mem_largeSets) (fun _ => h.setOf_exists_mul_eq_mem_largeSets) hG

end IsHomogeneousPregeometry

end Pregeometry

/-! ### Quasi-minimal groups -/

section QuasiMinimal

/-- The set of all `x` that satisfy a formula `φ(x, b)` is definable with parameters. -/
theorem definable₁_solutions {L : Language.{u, v}} {M : Type w} [L.Structure M] {β : Type*}
    (φ : L.Formula (Unit ⊕ β)) (b : β → M) : (univ : Set M).Definable₁ L (solutions φ b) := by
  refine definable_iff_exists_formula_sum.2
    ⟨φ.relabel (Sum.elim (fun _ => .inr 0) fun i => .inl ⟨b i, mem_univ _⟩), ?_⟩
  ext v
  change φ.Realize (Sum.elim (fun _ => v 0) b) ↔ Formula.Realize _ _
  rw [Formula.realize_relabel]
  refine iff_of_eq (congrArg _ ?_)
  ext (i | i) <;> rfl

/-- The formula `x * y = y * x`, where `x` is one of the variables `α` and `y` is one of the
variables `β`. -/
def commuteFormula {α β : Type*} (x : α) (y : β) : Language.group.Formula (α ⊕ β) :=
  Term.equal (Term.var (.inl x) * Term.var (.inr y)) (Term.var (.inr y) * Term.var (.inl x))

theorem realize_commuteFormula {M : Type u} [Group M] {α β : Type*} {x : α} {y : β} {a : α → M}
    {b : β → M} : (commuteFormula x y).Realize (Sum.elim a b) ↔ a x * b y = b y * a x := by
  rw [commuteFormula, Formula.realize_equal, TauCeti.Group.realize_mul, TauCeti.Group.realize_mul]
  rfl

/-- The formula `∃ z, z * y = x * z`. It says that `x` and `y` are conjugate. -/
noncomputable def conjFormula : Language.group.Formula (Unit ⊕ Unit) :=
  Formula.iExs Unit (Term.equal (Term.var (.inr ()) * Term.var (.inl (.inr ())))
    (Term.var (.inl (.inl ())) * Term.var (.inr ())))

variable {M : Type u} [Group M]

theorem solutions_commuteFormula (a : M) :
    solutions (commuteFormula () ()) (fun _ : Unit => a) = {x | x * a = a * x} := by
  ext x
  exact realize_commuteFormula

theorem solutions_conjFormula (a : M) :
    solutions conjFormula (fun _ : Unit => a) = {x | ∃ c, c * a = x * c} := by
  ext x
  have key (c : Unit → M) : (Term.equal (Term.var (.inr ()) * Term.var (.inl (.inr ())))
      (Term.var (.inl (.inl ())) * Term.var (.inr ())) :
        Language.group.Formula ((Unit ⊕ Unit) ⊕ Unit)).Realize
          (Sum.elim (Sum.elim (fun _ => x) fun _ => a) c) ↔ c () * a = x * c () := by
    rw [Formula.realize_equal, TauCeti.Group.realize_mul, TauCeti.Group.realize_mul]
    rfl
  refine Formula.realize_iExs.trans ⟨?_, ?_⟩
  · rintro ⟨c, hc⟩
    exact ⟨c (), (key c).1 hc⟩
  · rintro ⟨c, hc⟩
    exact ⟨fun _ => c, (key fun _ => c).2 hc⟩

namespace IsQuasiMinimal

variable (hM : IsQuasiMinimal M)
include hM

theorem neBot_cocountable : (Filter.cocountable : Filter M).NeBot := by
  refine ⟨fun hbot => ?_⟩
  have h : (∅ : Set M)ᶜ.Countable := Filter.mem_cocountable.1 (Filter.empty_mem_iff_bot.2 hbot)
  rw [compl_empty, countable_univ_iff] at h
  exact not_countable_iff.2 hM.1 h

omit hM in
theorem preimage_mem_cocountable (g : M) (X : Set M) (hX : X ∈ (Filter.cocountable : Filter M)) :
    (g * ·) ⁻¹' X ∈ (Filter.cocountable : Filter M) := by
  rw [Filter.mem_cocountable] at hX ⊢
  exact hX.preimage (mul_right_injective g)

/-- In a quasi-minimal group, the centralizer of an element that is not central is countable. -/
theorem countable_setOf_mul_eq {a : M} (ha : a ∉ Subgroup.center M) :
    {x | x * a = a * x}.Countable := by
  have := hM.neBot_cocountable
  have hdef := definable₁_solutions (commuteFormula () ()) fun _ : Unit => a
  rw [solutions_commuteFormula] at hdef
  exact (hM.2 _ hdef).resolve_right fun hX =>
    ha (mem_center_of_mem preimage_mem_cocountable (Filter.mem_cocountable.2 hX))

/-- In a quasi-minimal group, the conjugacy class of an element that is not central has a countable
complement. -/
theorem countable_compl_setOf_exists_mul_eq {a : M} (ha : a ∉ Subgroup.center M) :
    {x | ∃ c, c * a = x * c}ᶜ.Countable := by
  have hdef := definable₁_solutions conjFormula fun _ : Unit => a
  rw [solutions_conjFormula] at hdef
  refine (hM.2 _ hdef).resolve_left fun hX => ?_
  -- otherwise the group is a countable union of cosets of the centralizer
  have hcoset (d : M) : {y | y * a = d * y}.Countable := by
    rcases {y | y * a = d * y}.eq_empty_or_nonempty with he | ⟨y₀, hy₀⟩
    · exact he ▸ countable_empty
    · refine ((hM.countable_setOf_mul_eq ha).preimage (mul_right_injective y₀⁻¹)).mono
        fun y hy => ?_
      have hy : y * a = d * y := hy
      have hy₀ : y₀ * a = d * y₀ := hy₀
      have h₁ : a * y₀⁻¹ = y₀⁻¹ * d := by
        rw [mul_inv_eq_iff_eq_mul, mul_assoc, ← hy₀, inv_mul_cancel_left]
      change y₀⁻¹ * y * a = a * (y₀⁻¹ * y)
      rw [mul_assoc, hy, ← mul_assoc, ← mul_assoc, h₁]
  have huniv : (univ : Set M).Countable := by
    refine (hX.biUnion fun d _ => hcoset d).mono fun y _ => ?_
    exact mem_biUnion (x := y * a * y⁻¹) ⟨y, by simp⟩ (show y * a = y * a * y⁻¹ * y by simp)
  exact not_countable_iff.2 hM.1 (countable_univ_iff.1 huniv)

/-- In a quasi-minimal group that is not abelian there are `g`, `h` and `a` such that
`h * g * h⁻¹ = g * g` and such that `a` commutes with `g * g` but not with `g`. -/
theorem exists_mul_eq_mul_self_mul (hG : ∃ a b : M, a * b ≠ b * a) :
    ∃ g h a : M, h * g = g * g * h ∧ a * (g * g) = g * g * a ∧ a * g ≠ g * a := by
  have := hM.neBot_cocountable
  refine P0038.exists_mul_eq_mul_self_mul (F := Filter.cocountable) preimage_mem_cocountable
    (fun a ha => Filter.mem_cocountable.2 ?_)
    (fun a ha => Filter.mem_cocountable.2 (hM.countable_compl_setOf_exists_mul_eq ha)) hG
  refine (hM.countable_setOf_mul_eq ha).mono fun x hx => ?_
  exact not_not.1 hx

/-- **A quasi-minimal group that is `ℵ₁`-saturated is abelian.** Otherwise there is an element whose
centralizer is infinite and countable. But in an `ℵ₁`-saturated structure every infinite definable
set is uncountable. -/
theorem mul_comm_of_isSaturated (hsat : Language.group.IsSaturated (ℵ₁ : Cardinal.{u}) M)
    (a b : M) :
    a * b = b * a := by
  by_contra hab
  obtain ⟨g, h, c, hh, hc, hc'⟩ := hM.exists_mul_eq_mul_self_mul ⟨a, b, hab⟩
  have hg : g ∉ Subgroup.center M := fun hg => hc' (Subgroup.mem_center_iff.1 hg c)
  have hdef := definable₁_solutions (commuteFormula () ()) fun _ : Unit => g
  rw [solutions_commuteFormula] at hdef
  have h₁ := hsat.le_mk_of_definable₁ Cardinal.aleph0_lt_aleph_one.le hdef
    (infinite_centralizer hh hc hc')
  exact h₁.not_gt ((Cardinal.le_aleph0_iff_set_countable.2
    (hM.countable_setOf_mul_eq hg)).trans_lt Cardinal.aleph0_lt_aleph_one)

end IsQuasiMinimal

/-- **No elementary extension of a group that is not abelian is both quasi-minimal and
`ℵ₁`-saturated.** The paper says this in the introduction, for the elementary extensions of the
group `G` in Theorem 1.3. It is true for all groups that are not abelian. -/
theorem not_isSaturated_of_isQuasiMinimal {G : Type v} [Group G] (hG : ∃ a b : G, a * b ≠ b * a)
    (f : G ↪ₑ[Language.group] M) (hM : IsQuasiMinimal M) :
    ¬ Language.group.IsSaturated (ℵ₁ : Cardinal.{u}) M := by
  intro hsat
  obtain ⟨a, b, hab⟩ := exists_mul_ne_mul f hG
  exact hab (hM.mul_comm_of_isSaturated hsat a b)

end QuasiMinimal

/-! ### The strict order property -/

section StrictOrder

/-- If a formula has the strict order property in the structure `M`, then the theory of `M` has the
strict order property. The definition for theories uses models in the universe of the language. The
structure `M` may be in another universe. -/
theorem not_isNSOP_of_hasStrictOrderPropertyIn {L : Language.{u, v}} {M : Type w} [L.Structure M]
    [Nonempty M] {m n : ℕ} {φ : L.Formula (Fin m ⊕ Fin n)} (h : φ.HasStrictOrderPropertyIn M) :
    ¬ (L.completeTheory M).IsNSOP := by
  obtain ⟨b, hb⟩ := h
  -- a small elementary substructure that contains the parameters
  let X : Set M := range fun p : ℕ × Fin n => b p.1 p.2
  let S₀ : (L.sum L.skolem₁).Substructure M := Substructure.closure _ X
  let S : L.ElementarySubstructure M := S₀.elementarySkolem₁Reduct
  have : Countable X := (countable_range _).to_subtype
  have : Small.{max u v} S := by
    rw [Substructure.coeSort_elementarySkolem₁Reduct]
    infer_instance
  let N : Type max u v := Shrink.{max u v} S
  let _ : L.Structure N := (equivShrink S).inducedStructure
  let e : S ≃[L] N := (equivShrink S).inducedStructureEquiv
  let j : N ↪ₑ[L] M := S.subtype.comp e.symm.toElementaryEmbedding
  have hj (x : M) (hx : x ∈ X) : ∃ y : N, j y = x := by
    have hxS : x ∈ S := Substructure.subset_closure hx
    refine ⟨e ⟨x, hxS⟩, ?_⟩
    exact congrArg Subtype.val (e.symm_apply_apply ⟨x, hxS⟩)
  choose c hc using fun (i : ℕ) (k : Fin n) => hj (b i k) ⟨(i, k), rfl⟩
  have : Nonempty N := Nonempty.map e inferInstance
  have : N ⊨ L.completeTheory M := (j.theory_model_iff _).2 inferInstance
  refine fun hT => hT m n φ ⟨N, inferInstance, inferInstance, this, c, fun i k hik => ?_⟩
  refine Formula.realize_ssubset.1 ((j.map_formula φ.ssubset _).1 ?_)
  have hjc : j ∘ Sum.elim (c i) (c k) = Sum.elim (b i) (b k) := by
    ext (x | x)
    exacts [hc i x, hc k x]
  rw [hjc]
  exact Formula.realize_ssubset.2 (hb i k hik)

variable {G : Type u} [Group G]

/-- If `h * g * h⁻¹ = g * g`, and if some element commutes with `g * g` but not with `g`, then the
formula `x * y = y * x` has the strict order property. -/
theorem hasStrictOrderPropertyIn_commuteFormula
    (hG : ∃ g h a : G, h * g = g * g * h ∧ a * (g * g) = g * g * a ∧ a * g ≠ g * a) :
    (commuteFormula (0 : Fin 1) (0 : Fin 1)).HasStrictOrderPropertyIn G := by
  obtain ⟨g, h, a, hh, ha, ha'⟩ := hG
  refine ⟨fun n _ => h ^ n * g * (h ^ n)⁻¹, fun i j hij => ?_⟩
  have hlt := strictMono_centralizer hh ha ha' hij
  have key (n : ℕ) (x : Fin 1 → G) :
      (commuteFormula (0 : Fin 1) (0 : Fin 1)).Realize
        (Sum.elim x fun _ => h ^ n * g * (h ^ n)⁻¹) ↔
      x 0 * (h ^ n * g * (h ^ n)⁻¹) = h ^ n * g * (h ^ n)⁻¹ * x 0 :=
    realize_commuteFormula (b := fun _ : Fin 1 => h ^ n * g * (h ^ n)⁻¹)
  exact ⟨fun x hx => (key j x).2 (hlt.1 ((key i x).1 hx)), fun hsub => hlt.2 fun x hx =>
    (key i fun _ => x).1 (hsub ((key j fun _ => x).2 hx))⟩

/-- **The strict order property.** Let `G` be a group that is not abelian, with a pregeometry of
infinite dimension that has property (H). Then the formula `x * y = y * x` has the strict order
property in `G`: there are elements `b₀, b₁, …` whose centralizers are strictly increasing. -/
theorem IsHomogeneousPregeometry.hasStrictOrderPropertyIn {cl : ClosureOperator (Set G)}
    (h : IsHomogeneousPregeometry G cl) (hG : ∃ a b : G, a * b ≠ b * a) :
    (commuteFormula (0 : Fin 1) (0 : Fin 1)).HasStrictOrderPropertyIn G :=
  hasStrictOrderPropertyIn_commuteFormula (h.exists_mul_eq_mul_self_mul hG)

/-- The theory of a group that is not abelian and has a homogeneous pregeometry has the strict order
property. -/
theorem IsHomogeneousPregeometry.not_isNSOP {cl : ClosureOperator (Set G)}
    (h : IsHomogeneousPregeometry G cl) (hG : ∃ a b : G, a * b ≠ b * a) :
    ¬ (Language.group.completeTheory G).IsNSOP :=
  not_isNSOP_of_hasStrictOrderPropertyIn (h.hasStrictOrderPropertyIn hG)

/-- **The theory of a non-classical group has the strict order property.** Non-classical groups
exist in all infinite cardinalities (`P0038.exists_isNonclassical`). -/
theorem IsNonclassical.not_isNSOP (hG : IsNonclassical G) :
    ¬ (Language.group.completeTheory G).IsNSOP :=
  let ⟨_, h, _⟩ := hG.exists_isHomogeneousPregeometry
  h.not_isNSOP hG.2.1

/-- The theory of a quasi-minimal group that is not abelian has the strict order property. This is
known; see the beginning of this file. -/
theorem IsQuasiMinimal.not_isNSOP (hM : IsQuasiMinimal G) (hG : ∃ a b : G, a * b ≠ b * a) :
    ¬ (Language.group.completeTheory G).IsNSOP :=
  not_isNSOP_of_hasStrictOrderPropertyIn
    (hasStrictOrderPropertyIn_commuteFormula (hM.exists_mul_eq_mul_self_mul hG))

end StrictOrder

end P0038
