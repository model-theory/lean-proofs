module

public import Formalized.P0107.Classify
public import Formalized.P0107.Smooth

/-! A change of first-order axioms preserving all the structures on
the natural numbers preserves the standard Borel coding exactly. -/

@[expose] public section

set_option maxHeartbeats 2000000

namespace P0107

open FirstOrder Transfer VaughtChallenge Transfer.ModelBorel

/-- Changing axioms without changing the model set preserves the whole Borel coding. -/
theorem reaxiom {L : Language.{0,0}} [Countable L.Symbols] {T U : L.Theory}
    (h : ∀ M : L.Structure ℕ, @Language.Theory.Model L ℕ M T ↔
      @Language.Theory.Model L ℕ M U) :
    ∃ e : NatModel T ≃ᵐ NatModel U, ∀ M N, Isomorphic M N ↔ Isomorphic (e M) (e N) := by
  let up : NatModel T → NatModel U := fun M => ⟨M.val, (h _).mp M.property⟩
  let down : NatModel U → NatModel T := fun M => ⟨M.val, (h _).mpr M.property⟩
  have mup : Measurable up :=
    (tables_embedding U).measurable_comp_iff.mp (tables_embedding T).measurable
  have mdown : Measurable down :=
    (tables_embedding T).measurable_comp_iff.mp (tables_embedding U).measurable
  let e : NatModel T ≃ᵐ NatModel U := {
    toFun := up
    invFun := down
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    measurable_toFun := mup
    measurable_invFun := mdown
  }
  exact ⟨e, fun _ _ => Iff.rfl⟩

/-- Matching every finite prefix allows passage to the complete theory of a model. -/
theorem complete_reindex {S : Sorted.Signature} [Countable S.Idx]
    [∀ n, Countable (S.symbol n)] {T : S.lang.Theory}
    (hu : S.Unbounded) (ht : S.axioms ⊆ T)
    (hp : ∀ M N : NatModel T, ∀ k, S.Prefix M.val N.val k) (A : NatModel T) :
    let U := @Language.completeTheory S.lang ℕ A.val
    ∃ e : NatModel T ≃ᵐ NatModel U, ∀ M N, Isomorphic M N ↔ Isomorphic (e M) (e N) := by
  have := S.countable
  exact reaxiom fun M => (complete_models A (level := S.level)
    (fun N k => Sorted.Signature.match_of_prefix hu (Sorted.Signature.typed ht A)
      (Sorted.Signature.typed ht N) k (hp A N k)) M).symm

open Transfer.Sorted.Signature

/-- The whole theory is essentially countable but not smooth, and this
remains true on passing to the complete theory of any of its models. -/
theorem complete_classify {S : Sorted.Signature} [Countable S.Idx]
    [∀ n, Countable (S.symbol n)] {T : S.lang.Theory}
    (hu : S.Unbounded) (ht : S.axioms ⊆ T)
    (hp : ∀ M N : NatModel T, ∀ k, S.Prefix M.val N.val k)
    {D : Set (NatModel T)} (hD : MeasurableSet D)
    (hinv : ∀ M N : NatModel T, Isomorphic M N → (M ∈ D ↔ N ∈ D))
    (he : (cls '' ({M : NatModel T | Clean M} \ D)).Countable)
    (g : D → Bits) (hg : Measurable g)
    (hiso : ∀ x y : D, Isomorphic x.val y.val ↔ Agree (g x) (g y))
    (onto : ∀ y : Bits, ∃ x : D, Agree (g x) y) :
    ∃ A : S.lang.Structure ℕ,
      let U := @Language.completeTheory S.lang ℕ A
      (∃ f : NatModel U → Bits, Measurable f ∧ ∀ M N, Isomorphic M N ↔ Agree (f M) (f N)) ∧
      ¬ ∃ f : NatModel U → ℝ, Measurable f ∧ ∀ M N, Isomorphic M N ↔ f M = f N := by
  have := S.countable
  obtain ⟨a,_⟩ := onto (fun _ => false)
  obtain ⟨e,heq⟩ := complete_reindex hu ht hp a.val
  obtain ⟨r,mr,iso⟩ := classify hu ht hD hinv he g hg hiso
  refine ⟨a.val,⟨r ∘ e.symm,mr.comp e.symm.measurable,fun M N => ?_⟩,?_⟩
  · simpa only [Function.comp_apply,e.apply_symm_apply] using
      (heq (e.symm M) (e.symm N)).symm.trans (iso (e.symm M) (e.symm N))
  · rintro ⟨f,mf,hf⟩
    exact nonsmooth (descend_smooth hD g hg onto (fun x => f (e x.val))
      (mf.comp (e.measurable.comp measurable_subtypeVal))
      fun x y => (hiso x y).symm.trans ((heq x.val y.val).trans (hf _ _)))

end P0107
