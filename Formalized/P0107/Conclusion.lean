module

public import Formalized.P0107.Reaxiom
public import Formalized.Vendor.VaughtTransfer.SortedTransfer

/-!
# Transfer of a classification by eventual equality

Use the Borel decoder and sorted-model classification of Conant, Freitag,
Harrison-Trainor and Terry. A real-valued invariant would descend to
Cantor space by analytic separation, contradicting the category argument.
-/

@[expose] public section

set_option maxHeartbeats 2000000

open VaughtChallenge FirstOrder Transfer Transfer.ModelBorel

namespace P0107

variable {L : Language.{0,0}} {T : L.Theory}

/-- A Borel reduction on the full space of presentations to equality on ℝ. -/
def Smooth (T : L.Theory) : Prop :=
  ∃ f : NatModel T → ℝ, Measurable f ∧ ∀ M N, Isomorphic M N ↔ f M = f N

/-- Reduction to a Borel equivalence relation with countable classes on
a standard Borel space. The measurable structure on models is induced
by the coordinates of their relation and function tables. -/
def EssentiallyCountable (T : L.Theory) : Prop :=
  ∃ (X : Type) (_ : MeasurableSpace X), StandardBorelSpace X ∧
    ∃ r : X → X → Prop, Equivalence r ∧ MeasurableSet {p : X × X | r p.1 p.2} ∧
      (∀ x, {y | r x y}.Countable) ∧
      ∃ f : NatModel T → X, Measurable f ∧ ∀ M N, Isomorphic M N ↔ r (f M) (f N)

/-- A reduction to E₀ specifically. -/
def ReducesToE0 (T : L.Theory) : Prop :=
  ∃ f : NatModel T → Bits, Measurable f ∧ ∀ M N, Isomorphic M N ↔ Agree (f M) (f N)

theorem ReducesToE0.essentiallyCountable (h : ReducesToE0 T) :
    EssentiallyCountable T :=
  ⟨Bits,inferInstance,inferInstance,Agree,agree_equivalence,agree_measurable,agree_countable,h⟩

open Transfer.Normal Transfer.DiagramTypes Transfer.Concrete

/-- An input sentence with countably many expanded finite diagrams,
a Borel reduction to E₀, and representatives of every E₀ class suffices. -/
theorem transfer {R : ℕ → Type} {σ : Formula R 0} (hd : CountableDiagrams σ)
    (g : Relational.models σ → Bits) (hg : Measurable g)
    (hiso : ∀ x y, (Relational.iso σ).r x y ↔ Agree (g x) (g y))
    (onto : ∀ y, ∃ x, Agree (g x) y) :
    ∃ (L : Language.{0,0}), Countable L.Symbols ∧ ∃ A : L.Structure ℕ,
      let T := @Language.completeTheory L ℕ A
      ReducesToE0 T ∧ ¬ Smooth T := by
  obtain ⟨a,_⟩ := onto (fun _ => false)
  obtain ⟨c⟩ := codes_exist σ
  obtain ⟨K⟩ := catalogue c hd a
  let C := K.coding
  let T := C.menu.theory
  let D := Concrete.Readout.sortedDomain C T
  obtain ⟨hD,_,_,hinv,he,f,hf,hfe,hfo,_⟩ := Concrete.Readout.sorted_transfer C
  have red (M N : D) : Isomorphic M.val N.val ↔ Agree (g (f M)) (g (f N)) :=
    (hfe M N).trans (hiso _ _)
  have cover (y : Bits) : ∃ x : D, Agree (g (f x)) y := by
    obtain ⟨b,hb⟩ := onto y
    obtain ⟨x,hx⟩ := hfo b
    exact ⟨x,agree_equivalence.trans ((hiso _ _).mp hx) hb⟩
  exact ⟨signature.lang,signature.countable,complete_classify Concrete.unbounded C.menu.typing
    C.menu.all_segments hD hinv he (g ∘ f) (hg.comp hf) red cover⟩

end P0107
