module

public import Formalized.P0107.Section
public import Formalized.P0107.Residual
public import Formalized.P0107.Board
public import Formalized.P0107.Diagrams
public import Formalized.P0107.Conclusion
public import Mathlib.ModelTheory.Satisfiability

/-!
# Both Borel reductions for the same complete theory

The decoder hits every E₀ class on the sorted domain. We select lifts on a
residual subset of Cantor space and first embed E₀ into this subset. The
resulting reduction need not induce the inverse of the original decoder
on isomorphism classes.
-/

@[expose] public section

set_option maxHeartbeats 2000000

open Transfer VaughtChallenge FirstOrder Transfer.ModelBorel
namespace P0107

/-- An E₀ classification meeting every class also yields a reduction in reverse. -/
theorem lower_reduction {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    (g : X → Bits) (hg : Measurable g) (onto : ∀ y, ∃ x, Agree (g x) y) :
    ∃ f : Bits → X, Measurable f ∧ ∀ x y, Agree x y ↔ Agree (g (f x)) (g (f y)) := by
  obtain ⟨R,hR,f,hf,hc⟩ := generic_lift hg onto
  obtain ⟨j,hj,m,he⟩ := into_residual hR
  let k : Bits → R := fun x => ⟨j x,m x⟩
  refine ⟨f ∘ k,hf.comp hj.subtype_mk,fun x y => (he x y).symm.trans ?_⟩
  have hx := hc (k x)
  have hy := hc (k y)
  have t := @agree_equivalence.trans
  have s := @agree_equivalence.symm
  exact ⟨fun h => t (t hx h) (s hy), fun h => t (t (s hx) h) hy⟩

private theorem std_all {L : Language.{0,0}} [Countable L.Symbols] (T : L.Theory) :
    StandardBorelSpace (NatModel T) := by
  let D := (Set.univ : Set (NatModel T))
  have hD : StandardBorelSpace D := std_models MeasurableSet.univ
  have aux {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
      [StandardBorelSpace Y] (e : X ≃ᵐ Y) : StandardBorelSpace X := by
    let _ := upgradeStandardBorel Y
    let _ : TopologicalSpace X := TopologicalSpace.induced e inferInstance
    exact ⟨‹TopologicalSpace X›, e.measurableEmbedding.borelSpace ⟨rfl⟩,
      e.toEquiv.polishSpace_induced⟩
  exact @aux (NatModel T) D _ _ hD (MeasurableEquiv.Set.univ (NatModel T)).symm

/-- A Borel reduction from eventual equality to isomorphism on all models on ℕ. -/
def E0ReducesTo {L : Language.{0,0}} (T : L.Theory) : Prop :=
  ∃ f : Bits → NatModel T, Measurable f ∧ ∀ x y, Agree x y ↔ Isomorphic (f x) (f y)

/-- A reduction from E₀ rules out smoothness by composition. -/
theorem E0ReducesTo.not_smooth {L : Language.{0,0}} {T : L.Theory}
    (h : E0ReducesTo T) : ¬ Smooth T := by
  obtain ⟨f,hf,he⟩ := h
  rintro ⟨g,hg,hg'⟩
  exact nonsmooth ⟨g ∘ f,hg.comp hf,fun x y => (he x y).trans (hg' _ _)⟩

open Transfer.Normal Transfer.DiagramTypes Transfer.Concrete

/-- A complete theory in a countable language, with standard Borel model space
and isomorphism Borel bireducible with eventual equality. -/
theorem degree :
    ∃ (L : Language.{0,0}), Countable L.Symbols ∧ ∃ A : L.Structure ℕ,
      let T := @Language.completeTheory L ℕ A
      T.IsComplete ∧ StandardBorelSpace (NatModel T) ∧
        ReducesToE0 T ∧ E0ReducesTo T ∧ EssentiallyCountable T ∧ ¬ Smooth T := by
  obtain ⟨σ,hσ,hs⟩ := sentence
  obtain ⟨g,hg,hiso,onto⟩ := valid_reduction σ hs
  obtain ⟨a,_⟩ := onto (fun _ => false)
  obtain ⟨c⟩ := codes_exist σ
  obtain ⟨K⟩ := catalogue c (diagrams hσ hs) a
  let C := K.coding
  let T := C.menu.theory
  let D := Concrete.Readout.sortedDomain C T
  obtain ⟨hD,_,_,hinv,he,f,hf,hfe,hfo,_⟩ := Concrete.Readout.sorted_transfer C
  have hl : Countable signature.lang.Symbols := signature.countable
  have std : StandardBorelSpace D := std_models hD
  have red (M N : D) : Isomorphic M.val N.val ↔ Agree (g (f M)) (g (f N)) :=
    (hfe M N).trans (hiso _ _)
  have cover (y : Bits) : ∃ x : D, Agree (g (f x)) y := by
    obtain ⟨b,hb⟩ := onto y
    obtain ⟨x,hx⟩ := hfo b
    exact ⟨x,agree_equivalence.trans ((hiso _ _).mp hx) hb⟩
  obtain ⟨m,_⟩ := hfo a
  let A := m.val.val
  let U := @Language.completeTheory signature.lang ℕ A
  obtain ⟨e,heq⟩ := complete_reindex Concrete.unbounded C.menu.typing
    C.menu.all_segments m.val
  obtain ⟨r,mr,riso⟩ := classify Concrete.unbounded C.menu.typing hD hinv he
    (g ∘ f) (hg.comp hf) red
  have upper : ReducesToE0 U := by
    refine ⟨r ∘ e.symm,mr.comp e.symm.measurable,fun M N => ?_⟩
    simpa only [Function.comp_apply,e.apply_symm_apply] using
      (heq (e.symm M) (e.symm N)).symm.trans (riso (e.symm M) (e.symm N))
  have lower : E0ReducesTo U := by
    obtain ⟨j,mj,hj⟩ := lower_reduction (g ∘ f) (hg.comp hf) cover
    exact ⟨fun x => e (j x).val,e.measurable.comp (measurable_subtypeVal.comp mj),
      fun x y => (hj x y).trans ((red _ _).symm.trans (heq _ _))⟩
  have hU : U.IsComplete := by
    let _ : signature.lang.Structure ℕ := A
    exact Language.completeTheory.isComplete signature.lang ℕ
  exact ⟨signature.lang,hl,A,hU,std_all U,upper,lower,upper.essentiallyCountable,
    lower.not_smooth⟩

end P0107
