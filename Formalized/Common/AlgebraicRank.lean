module

public import Formalized.Common.Supersimple
public import Formalized.Vendor.PaperLib.ModelTheory.DefinableClosure
import Formalized.Common.KimIndependence
import Formalized.Common.Monster
import Formalized.Common.Monster.Closure

/-!
# Types of rank zero

* `FirstOrder.Language.typeDivides_insert_of_notMem_acl`: if the element `a` is not algebraic over
  the set `C`, then the type of `a` over `C ∪ {a}` divides over `C`, because the formula `x = a`
  does.
* `FirstOrder.Language.suRankGE_one_iff`: the type of an element `a` over a set `C` has SU-rank at
  least `1` if and only if `a` is not algebraic over `C`.

There are no assumptions on the theory.
-/

@[expose] public section

universe u v w

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}}

/-- If the element `a` is not algebraic over the set `C`, then the type of `a` over `C ∪ {a}`
divides over `C`: the formula `x = a` divides over `C`, because `a` has infinitely many conjugates
over `C` in a monster model. -/
theorem typeDivides_insert_of_notMem_acl {M : Type w} [L.Structure M] {a : M} {C : Set M}
    (ha : a ∉ L.acl M C) : L.TypeDivides (fun _ : Fin 1 => a) (insert a C) C := by
  have : Nonempty M := ⟨a⟩
  obtain ⟨κ, hκ, hκM⟩ : ∃ κ : Cardinal.{max u v w}, ℵ₀ ≤ κ ∧ lift.{max u v w} #M < κ :=
    ⟨Order.succ (max ℵ₀ (lift.{max u v w} #M)), (le_max_left _ _).trans (Order.le_succ _),
      Order.lt_succ_of_le (le_max_right _ _)⟩
  obtain ⟨𝕄, _, ⟨j⟩, h𝕄⟩ := exists_isMonster.{u, v, w, 0} (L := L) M κ
  have hC : #(j '' C) < κ := by
    have h₁ := mk_image_le_lift (f := j) (s := C)
    rw [lift_id'.{w, max u v w}] at h₁
    exact (h₁.trans (lift_le.2 (mk_set_le C))).trans_lt hκM
  have horbit : {c | ∃ σ : 𝕄 ≃[L] 𝕄, (∀ y ∈ j '' C, σ y = y) ∧ σ (j a) = c}.Infinite := fun hfin =>
    ha (j.mem_acl_image_iff.1 ((h𝕄.mem_acl_iff_finite_orbit hκ hC).2 hfin))
  choose σ hσC hσ using fun i : ℕ => (horbit.natEmbedding _ i).2
  refine ⟨1, (Term.var (Sum.inl 0)).equal (Term.var (Sum.inr 0)), fun _ => a,
    fun _ => mem_insert a C, by simp, 𝕄, inferInstance, j, 2, fun i _ => σ i (j a), fun i => ?_,
    fun S hS => ?_⟩
  · have := ((σ i).sameType (Sum.elim (fun _ : Fin 1 => j a) fun y : j '' C => (y : 𝕄))).symm
    rwa [Sum.comp_elim, show σ i ∘ (fun y : j '' C => (y : 𝕄)) = fun y : j '' C => (y : 𝕄) from
      funext fun y => hσC i y y.2] at this
  · obtain ⟨i, i', hne, rfl⟩ := Finset.card_eq_two.1 hS
    rintro ⟨x, hx⟩
    have h₁ : x 0 = σ i (j a) := by simpa using hx i (by simp)
    have h₂ : x 0 = σ i' (j a) := by simpa using hx i' (by simp)
    exact hne ((horbit.natEmbedding _).injective (Subtype.ext
      ((hσ i).symm.trans ((h₁.symm.trans h₂).trans (hσ i')))))

/-- **Rank zero.** The type of the element `a` over the set `C` has SU-rank at least `1` if and only
if `a` is not algebraic over `C`. -/
theorem suRankGE_one_iff {M : Type (max u v)} [L.Structure M] {a : M} {C : Set M} :
    L.SURankGE 1 (fun _ : Fin 1 => a) C ↔ a ∉ L.acl M C := by
  constructor
  · rintro ⟨N, _, e, a', B, -, ha', ⟨n, φ, b, -, hφ, hf⟩, -⟩ ha
    refine Formula.not_forks_of_mem_acl (C := e '' C) (a := a') (fun i => ?_) hφ hf
    obtain ⟨D, hD, hfin, haD⟩ := mem_acl_iff.1 (e.mem_acl_image_iff.2 ha)
    refine mem_acl_iff.2 ⟨D, hD, hfin, ?_⟩
    obtain ⟨δ, hδ⟩ := definable_iff_exists_formula_sum.1 hD
    have h₁ (x : Fin 1 → N) : x 0 ∈ D ↔ (δ.relabel Sum.swap).Realize
        (Sum.elim x fun c : e '' C => (c : N)) := by
      rw [Formula.realize_relabel, Sum.elim_swap]
      exact Set.ext_iff.1 hδ x
    rw [Subsingleton.elim i 0, h₁]
    exact (ha' _).2 ((h₁ _).1 haD)
  · intro ha
    obtain ⟨n, φ, b, hb, hφ, h⟩ := typeDivides_insert_of_notMem_acl ha
    exact SURankGE.succ (n := 0) trivial ⟨n, φ, b, hb, hφ, h.forks⟩ (subset_insert _ _)

end FirstOrder.Language
