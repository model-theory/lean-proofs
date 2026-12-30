module

public import Formalized.P0038.Group.Main
import Formalized.P0038.Centralizers

/-!
# The countable group: any two elements other than `1` are conjugate

The countable group with a homogeneous pregeometry that is constructed in
`Formalized.P0038.Group.Main` has two more properties: the closure of the empty set is `{1}`, and
any two elements other than `1` are conjugate. For the second one it is enough that the center is
trivial (`P0038.IsHomogeneousPregeometry.isConj_of_notMem_center`). Let `a` be central and `a ≠ 1`,
and take an element `b` outside of the closure of `a`. Then `b * a * b⁻¹` is not in the closure of
`a` (`P0038.Pair.conj_notMem_cl`), but it is `a`.
-/

@[expose] public section

namespace P0038

/-- Let `P` be a faithful pair for the group `G`, such that `G` is not the closure of one element.
Then the center of `G` is trivial. -/
theorem Pair.center_eq_bot {G : Type} [Group G] {P : Pair G} (hP : P.frame.Faithful)
    (h : ∀ a : G, ∃ b, b ∉ P.cl {a}) : Subgroup.center G = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun a ha => ?_
  by_contra ha₁
  obtain ⟨b, hb⟩ := h a
  have ha₂ : a ∈ P.cl {a} := P.cl.le_closure {a} rfl
  refine conj_notMem_cl hP ha₂ ha₁ hb ?_
  rwa [Subgroup.mem_center_iff.1 ha b, mul_inv_cancel_right]

/-- **A countable group with a homogeneous pregeometry.** There are a countable group that is not
abelian and a closure operator on this group that is a pregeometry of infinite dimension, such that
for every finite set `A` and all `x` and `y` outside of the closure of `A` some automorphism of the
group fixes `A` pointwise and maps `x` to `y`. Moreover, the closure of the empty set is `{1}`, and
any two elements of the group other than `1` are conjugate. -/
theorem exists_countable_isHomogeneousPregeometry :
    ∃ (G : Type) (_ : Group G) (cl : ClosureOperator (Set G)),
      Countable G ∧ IsHomogeneousPregeometry G cl ∧ (∃ a b : G, a * b ≠ b * a) ∧ cl ∅ = {1} ∧
        ∀ a b : G, a ≠ 1 → b ≠ 1 → IsConj a b := by
  obtain ⟨G, _, P, hG, hP, hI, hσ, hab⟩ := exists_homogeneous_pair
  have h : IsHomogeneousPregeometry G P.cl := ⟨P.isPregeometry_cl, hI, hσ⟩
  have hfaith := hP.faithful .refl
  have hcenter := Pair.center_eq_bot hfaith fun a => h.exists_notMem (Set.finite_singleton a)
  refine ⟨G, inferInstance, P.cl, hG, h, hab, Pair.cl_empty hfaith, fun a b ha hb => ?_⟩
  exact h.isConj_of_notMem_center (fun h' => ha (Subgroup.mem_bot.1 (hcenter ▸ h')))
    fun h' => hb (Subgroup.mem_bot.1 (hcenter ▸ h'))

end P0038
