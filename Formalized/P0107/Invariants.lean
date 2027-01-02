module

public import Formalized.P0107.Degree

/-! A comparison with conventions using equality on Cantor space, or on an
arbitrary standard Borel space. -/

@[expose] public section

set_option maxHeartbeats 2000000

open FirstOrder VaughtChallenge Transfer.ModelBorel
namespace P0107

/-- E₀ admits no Borel complete invariant in Cantor space. -/
theorem no_bit_invariant :
    ¬ ∃ f : Bits → Bits, Measurable f ∧ ∀ x y, Agree x y ↔ f x = f y := by
  rintro ⟨f,hf,he⟩
  obtain ⟨x,y,hn,h⟩ := unseparated_pair
    (fun i : ℕ => (fun x => f x i) ⁻¹' {true})
    (fun i => (measurableSet_singleton true).preimage (hf.eval (a := i)))
    (fun _ a b e => by simp only [Set.mem_preimage,(he a b).mp e])
  refine hn ((he x y).mpr ?_)
  funext i
  have hi : f x i = true ↔ f y i = true := h i
  exact Bool.eq_iff_iff.mpr hi

variable {L : Language.{0,0}} {T : L.Theory}

/-- No countably separated target admits a Borel complete invariant for this relation. -/
theorem E0ReducesTo.no_invariant (h : E0ReducesTo T)
    (Y : Type*) [MeasurableSpace Y] [MeasurableSpace.CountablySeparated Y] :
    ¬ ∃ f : NatModel T → Y, Measurable f ∧ ∀ M N, Isomorphic M N ↔ f M = f N := by
  obtain ⟨j,hj,ij⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated Y
  obtain ⟨g,hg,eg⟩ := h
  rintro ⟨f,hf,ef⟩
  exact no_bit_invariant ⟨j ∘ f ∘ g, hj.comp (hf.comp hg),
    fun x y => (eg x y).trans ((ef (g x) (g y)).trans ij.eq_iff.symm)⟩

/-- A Borel reduction to E₀ gives a Borel isomorphism relation. -/
theorem ReducesToE0.borel_iso (h : ReducesToE0 T) :
    MeasurableSet {p : NatModel T × NatModel T | Isomorphic p.1 p.2} := by
  obtain ⟨f,hf,ef⟩ := h
  simp only [ef]
  exact ((hf.comp measurable_fst).prodMk (hf.comp measurable_snd)) agree_measurable

/-- One theory witnesses failure of smoothness for all standard Borel targets. -/
theorem standard_borel_counterexample :
    ∃ (L : Language.{0,0}), Countable L.Symbols ∧ ∃ A : L.Structure ℕ,
      let T := @Language.completeTheory L ℕ A
      T.IsComplete ∧ StandardBorelSpace (NatModel T) ∧
      MeasurableSet {p : NatModel T × NatModel T | Isomorphic p.1 p.2} ∧
      ReducesToE0 T ∧ E0ReducesTo T ∧ EssentiallyCountable T ∧
      ∀ (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y],
        ¬ ∃ f : NatModel T → Y, Measurable f ∧ ∀ M N, Isomorphic M N ↔ f M = f N := by
  obtain ⟨L,c,A,ct,bs,up,lo,ec,_⟩ := degree
  exact ⟨L,c,A,ct,bs,up.borel_iso,up,lo,ec,fun Y _ _ => lo.no_invariant Y⟩

/-- The Cantor-space formulation of nonsmoothness. -/
theorem cantor_counterexample :
    ∃ (L : Language.{0,0}), Countable L.Symbols ∧ ∃ A : L.Structure ℕ,
      let T := @Language.completeTheory L ℕ A
      T.IsComplete ∧ StandardBorelSpace (NatModel T) ∧
      ReducesToE0 T ∧ E0ReducesTo T ∧ EssentiallyCountable T ∧
      ¬ ∃ f : NatModel T → Bits, Measurable f ∧ ∀ M N, Isomorphic M N ↔ f M = f N := by
  obtain ⟨L,c,A,ct,bs,up,lo,ec,_⟩ := degree
  exact ⟨L,c,A,ct,bs,up,lo,ec,lo.no_invariant Bits⟩

end P0107
