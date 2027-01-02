module

public import Formalized.P0107.Clean
public import Formalized.P0107.Flip
public import Formalized.P0107.Analytic

/-! # Classification on all presentations

On deleting unused elements, a model is either in the principal Borel
domain or in a Borel set comprising countably many isomorphism classes.
Tag zero carries the principal code, positive tags the exceptional classes.
An outer tag records the size of the deleted set.
-/

@[expose] public section

set_option maxHeartbeats 2000000

namespace P0107

open Transfer VaughtChallenge Transfer.ModelBorel Transfer.Sorted.Signature
open scoped Classical

variable {S : Sorted.Signature} [Countable S.Idx] [∀ n, Countable (S.symbol n)]
  {T : S.lang.Theory}

/-- A Borel reduction on an invariant domain of sorted models extends
to all models when only countably many sorted classes are missing. -/
theorem classify (hu : S.Unbounded) (ht : S.axioms ⊆ T)
    {D : Set (NatModel T)} (hD : MeasurableSet D)
    (hinv : ∀ M N : NatModel T, Isomorphic M N → (M ∈ D ↔ N ∈ D))
    (he : (cls '' ({M : NatModel T | Clean M} \ D)).Countable)
    (g : D → Bits) (hg : Measurable g)
    (hiso : ∀ x y : D, Isomorphic x.val y.val ↔ Agree (g x) (g y)) :
    ∃ f : NatModel T → Bits, Measurable f ∧ ∀ M N, Isomorphic M N ↔ Agree (f M) (f N) := by
  have := S.countable
  obtain ⟨c,s,hc,hs,clean,reduce⟩ := clean_reduction hu ht
  obtain ⟨tag,mt,tag_iff⟩ := code_pair
  let E : Set (NatModel T) := {M | Clean M} \ D
  obtain ⟨k,mk,keq⟩ := small_reduction (D := E) (clean_measurableSet.diff hD) he
  let W : Set (NatModel T) := c ⁻¹' D
  have hW : MeasurableSet W := hc hD
  let a : W → D := fun x => ⟨c x.val,x.property⟩
  let b : ↥(Wᶜ : Set (NatModel T)) → E :=
    fun x => ⟨c x.val,clean x.val,x.property⟩
  have ma : Measurable a := (hc.comp measurable_subtypeVal).subtype_mk
  have mb : Measurable b := (hc.comp measurable_subtypeVal).subtype_mk
  let left : W → Bits := fun x => tag (0,g (a x))
  let right : ↥(Wᶜ : Set (NatModel T)) → Bits :=
    fun x => tag (k (b x) + 1,fun _ => false)
  have ml : Measurable left := mt.comp (measurable_const.prodMk (hg.comp ma))
  have mr : Measurable right :=
    mt.comp (((measurable_of_countable Nat.succ).comp (mk.comp mb)).prodMk measurable_const)
  let inner (M) := if h : M ∈ W then left ⟨M,h⟩ else right ⟨M,h⟩
  have mi : Measurable inner := ml.dite mr hW
  refine ⟨fun M => tag (s M,inner M), mt.comp (hs.prodMk mi), fun M N => ?_⟩
  rw [reduce,tag_iff]
  refine and_congr_right fun _ => ?_
  by_cases hm : M ∈ W <;> by_cases hn : N ∈ W
  · simp only [inner, dite_eq_left hm, dite_eq_left hn, left, tag_iff, true_and]
    exact hiso (a ⟨M,hm⟩) (a ⟨N,hn⟩)
  · simp only [inner, dite_eq_left hm, dite_eq_right hn, left, right, tag_iff]
    exact ⟨fun h => (hn ((hinv _ _ h).mp hm)).elim, fun h => (Nat.succ_ne_zero _ h.1.symm).elim⟩
  · simp only [inner, dite_eq_right hm, dite_eq_left hn, left, right, tag_iff]
    exact ⟨fun h => (hm ((hinv _ _ h).mpr hn)).elim, fun h => (Nat.succ_ne_zero _ h.1).elim⟩
  · simp only [inner, dite_eq_right hm, dite_eq_right hn, right, tag_iff, Nat.succ.injEq]
    exact (keq (b ⟨M,hm⟩) (b ⟨N,hn⟩)).trans
      ⟨fun h => ⟨h,agree_equivalence.refl _⟩, fun h => h.1⟩

end P0107
