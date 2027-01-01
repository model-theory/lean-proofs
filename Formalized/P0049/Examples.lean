module

public import Formalized.Common.Forking
public import Formalized.Common.IndependenceProperty
public import Formalized.P0045.Theory
public import Formalized.P0049.Defs
public import Mathlib.ModelTheory.Graph
import Mathlib.Data.List.ToFinsupp

/-!
# Two theories

* `P0049.not_isSimple_ultrametric`, `P0049.not_isNIP_ultrametric`: the theory `P0045.T` of the
  generic coloured ultrametric spaces is not simple, and it has the independence property. By
  `P0045.isNTP2_T` it is NTP₂.
* `P0049.arrayTheory`, `P0049.not_isNTP2_arrayTheory`: the theory of a graph that is not NTP₂.

In a coloured ultrametric space the balls form a tree, which gives the tree property, and the
colours of the balls around finitely many points can be prescribed at some height, which gives the
independence property.

The vertices of the graph are the finite sequences of natural numbers and the pairs of natural
numbers. A sequence `l` and a pair `(i, j)` are joined by an edge if the member of `l` with the
index `i` is `j`.
-/

public section

open Cardinal FirstOrder FirstOrder.Language Set

namespace P0049

/-! ### Coloured ultrametric spaces -/


/-- The point that belongs to a finite sequence of natural numbers: the function on the rational
numbers whose values at `0, 1, …` are the members of the sequence and whose other values are
zero. -/
noncomputable def point (s : List ℕ) : ℚ →₀ ℕ :=
  s.toFinsupp.embDomain ⟨((↑) : ℕ → ℚ), Nat.cast_injective⟩

theorem point_natCast (s : List ℕ) (i : ℕ) : point s i = s.getD i 0 := by
  rw [point, show (i : ℚ) = (⟨((↑) : ℕ → ℚ), Nat.cast_injective⟩ : ℕ ↪ ℚ) i from rfl,
    Finsupp.embDomain_apply_self, List.toFinsupp_apply]

instance : P0045.Carrier ⊨ P0045.T :=
  inferInstanceAs (P0045.Carrier ⊨ P0045.lang.completeTheory P0045.Carrier)

theorem isCountableComplete_ultrametric : P0045.T.IsCountableComplete :=
  ⟨P0045.card_lang_le, P0045.isComplete_T,
    .of P0045.T P0045.Carrier, inferInstanceAs (Infinite P0045.Carrier)⟩

/-- The relations of the explicit model of `P0045.T`. -/
theorem ofStructure_carrier : P0045.ofStructure P0045.Carrier = P0045.model P0045.labelling :=
  P0045.ofStructure_toStructure _

/-- The theory of the generic coloured ultrametric spaces is not simple: the formula "`x` and `y₁`
lie in the same ball of height `y₀`" has the tree property. -/
theorem not_isSimple_ultrametric : ¬ P0045.T.IsSimple := by
  let φ : P0045.lang.Formula (Fin 1 ⊕ Fin 2) := Relations.formula P0045.ERel
    ![Term.var (Sum.inr 0), Term.var (Sum.inr 1), Term.var (Sum.inl 0)]
  have hφ (a : Fin 1 → P0045.Carrier) (t : ℚ) (u : ℚ →₀ ℕ) :
      φ.Realize (Sum.elim a ![.inr t, .inl u]) ↔ ∃ x : ℚ →₀ ℕ, a 0 = .inl x ∧
        ∀ r ≤ t, u r = x r := by
    rw [Formula.realize_rel, P0045.relMap_E, ofStructure_carrier]
    change (P0045.model P0045.labelling).E (.inr t) (.inl u) (a 0) ↔ _
    rcases a 0 with x | x
    · simp [P0045.model]
    · simp [P0045.model]
  intro h
  refine h 1 2 φ ⟨P0045.Carrier, inferInstance, inferInstance, inferInstance, 2,
      fun s => ![.inr ((s.length : ℚ) - 1), .inl (point s)], fun s I hI => ?_, fun s => ?_⟩
  · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 hI
    rintro ⟨a, ha⟩
    obtain ⟨x, hx, hi⟩ := (hφ a _ _).1 (ha i (by simp))
    obtain ⟨y, hy, hj⟩ := (hφ a _ _).1 (ha j (by simp))
    obtain rfl : x = y := Sum.inl_injective (hx.symm.trans hy)
    have h₁ := hi s.length (by simp)
    have h₂ := hj s.length (by simp)
    rw [point_natCast] at h₁ h₂
    refine hij ?_
    simpa using h₁.trans h₂.symm
  · refine ⟨fun _ => .inl (point s), fun t ht hne => (hφ _ _ _).2 ⟨point s, rfl, fun r hr => ?_⟩⟩
    by_cases hr' : ∃ i : ℕ, (i : ℚ) = r
    · obtain ⟨i, rfl⟩ := hr'
      have hi : i < t.length := by
        have : (i : ℚ) < t.length := hr.trans_lt (sub_one_lt _)
        exact_mod_cast this
      rw [point_natCast, point_natCast]
      obtain ⟨l, rfl⟩ := ht
      simp [List.getD_eq_getElem?_getD, hi, List.getElem?_append_left hi]
    · rw [point, point, Finsupp.embDomain_of_notMem_range _ _ _ hr',
        Finsupp.embDomain_of_notMem_range _ _ _ hr']

/-- The theory of the generic coloured ultrametric spaces has the independence property: the formula
"the ball of height `x` around `y` is red" has it. -/
theorem not_isNIP_ultrametric : ¬ P0045.T.IsNIP := by
  classical
  let φ : P0045.lang.Formula (Fin 1 ⊕ Fin 1) := Relations.formula P0045.RRel
    ![Term.var (Sum.inr 0), Term.var (Sum.inl 0)]
  have hφ (t : ℚ) (u : ℚ →₀ ℕ) (hu : u t = 0) :
      φ.Realize (Sum.elim (fun _ => .inr t) fun _ => .inl u : Fin 1 ⊕ Fin 1 → P0045.Carrier) ↔
        ∃ p ∈ P0045.labelling t, ∀ r ≤ t, u r = p r := by
    rw [Formula.realize_rel, P0045.relMap_R, ofStructure_carrier]
    change (P0045.model P0045.labelling).R (.inl u) (.inr t) ↔ _
    simp [P0045.model, hu]
  intro h
  refine h 1 1 φ fun n => ⟨P0045.Carrier, inferInstance, inferInstance, inferInstance,
    fun i _ => .inl (Finsupp.single 0 i), fun I => ?_⟩
  obtain ⟨t, h₀, -, ht⟩ := P0045.exists_labelling.choose_spec
    (Finset.univ.filter (· ∈ I) |>.image fun i : Fin n => Finsupp.single (0 : ℚ) (i : ℕ)) 0 1
      zero_lt_one
  refine ⟨fun _ => .inr t, fun i => ?_⟩
  rw [hφ t _ (Finsupp.single_eq_of_ne h₀.ne'), P0045.labelling, ht]
  constructor
  · rintro ⟨p, hp, hpi⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hp
    have := hpi 0 h₀.le
    rw [Finsupp.single_eq_same, Finsupp.single_eq_same] at this
    rw [Fin.ext this]
    exact (Finset.mem_filter.1 hj).2
  · exact fun hi => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩),
      fun _ _ => rfl⟩

/-! ### A graph with an array -/

/-- The graph of the second example: the finite sequence `l` and the pair `(i, j)` are joined by an
edge if `j` is the member of `l` with the index `i`. -/
def arrayGraph : SimpleGraph (List ℕ ⊕ ℕ × ℕ) where
  Adj
    | .inl l, .inr p => l[p.1]? = some p.2
    | .inr p, .inl l => l[p.1]? = some p.2
    | _, _ => False
  symm := ⟨by rintro (l | p) (l' | p') h <;> exact h⟩
  loopless := ⟨by rintro (l | p) h <;> exact h⟩

/-- The graph as a structure. -/
instance : Language.graph.Structure (List ℕ ⊕ ℕ × ℕ) := arrayGraph.structure

/-- The complete theory of this graph. -/
def arrayTheory : Language.graph.Theory := Language.graph.completeTheory (List ℕ ⊕ ℕ × ℕ)

instance : (List ℕ ⊕ ℕ × ℕ) ⊨ arrayTheory :=
  inferInstanceAs ((List ℕ ⊕ ℕ × ℕ) ⊨ Language.graph.completeTheory (List ℕ ⊕ ℕ × ℕ))

theorem isCountableComplete_arrayTheory : arrayTheory.IsCountableComplete := by
  refine ⟨?_, completeTheory.isComplete _ _, .of arrayTheory (List ℕ ⊕ ℕ × ℕ),
    inferInstanceAs (Infinite (List ℕ ⊕ ℕ × ℕ))⟩
  have : IsEmpty (Σ l, Language.graph.Functions l) := ⟨fun f => nomatch f.2⟩
  have : Countable Language.graph.Symbols := inferInstanceAs
    (Countable ((Σ l, Language.graph.Functions l) ⊕ Σ l, Language.graph.Relations l))
  exact mk_le_aleph0

/-- The theory of the graph is not NTP₂: the formula "`x` and `y` are joined by an edge" has the
tree property of the second kind. -/
theorem not_isNTP2_arrayTheory : ¬ arrayTheory.IsNTP2 := by
  let φ : Language.graph.Formula (Fin 1 ⊕ Fin 1) := Relations.formula Language.adj
    ![Term.var (Sum.inl 0), Term.var (Sum.inr 0)]
  have hφ (a b : Fin 1 → List ℕ ⊕ ℕ × ℕ) :
      φ.Realize (Sum.elim a b) ↔ arrayGraph.Adj (a 0) (b 0) := by
    rw [Formula.realize_rel]
    rfl
  intro h
  refine h 1 1 φ ⟨List ℕ ⊕ ℕ × ℕ, inferInstance, inferInstance, inferInstance, 2,
    fun i j _ => .inr (i, j), fun i J hJ => ?_, fun f m => ?_⟩
  · obtain ⟨j, j', hjj', rfl⟩ := Finset.card_eq_two.1 hJ
    rintro ⟨a, ha⟩
    have h₁ : arrayGraph.Adj (a 0) (.inr (i, j)) := (hφ _ _).1 (ha j (by simp))
    have h₂ : arrayGraph.Adj (a 0) (.inr (i, j')) := (hφ _ _).1 (ha j' (by simp))
    generalize a 0 = v at h₁ h₂
    rcases v with l | p
    · exact hjj' (Option.some.inj (Eq.trans (Eq.symm h₁) h₂))
    · exact h₁
  · refine ⟨fun _ => .inl ((List.range m).map f), fun i hi => (hφ _ _).2 ?_⟩
    change ((List.range m).map f)[i]? = some (f i)
    simp [hi]

end P0049
