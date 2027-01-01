module

public import Formalized.Common.DefinableSort
public import Formalized.Vendor.TauCeti.ModelTheory.OMinimal.FirstOrder
public import PaperLib.ModelTheory.Geometric.OMinimal.Basic

/-!
# The o-minimal structure of an o-minimal first-order structure

There are two notions of o-minimality in the libraries that we use. An `L`-structure on a linear
order `M` is o-minimal (`FirstOrder.Language.IsOMinimal`) if every subset of `M` that is definable
with parameters is a finite union of points and open intervals. A `TauCeti.OMinimalStructure` is a
family of algebras of subsets of `Mⁿ` with some properties. In this file we show that the definable
sets of the first notion are an example of the second notion
(`FirstOrder.Language.oMinimalStructure`), and we translate definability to the calculus of
`Formalized.Common.DefinableSort`.
-/

@[expose] public section

open Set

namespace FirstOrder.Language

/-- An open interval, possibly unbounded or empty, is given by two endpoints in the order with a
least and a greatest element added. -/
theorem _root_.Set.IsOpenIntervalOrRay.exists_endpoints {M : Type*} [LinearOrder M] {I : Set M}
    (h : I.IsOpenIntervalOrRay) : ∃ p : WithBot M × WithTop M,
      I = {x : M | p.1 < (x : WithBot M) ∧ (x : WithTop M) < p.2} := by
  obtain rfl | rfl | ⟨b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩ := isOpenIntervalOrRay_iff.1 h
  · cases isEmpty_or_nonempty M with
    | inl hM => exact ⟨(⊥, ⊤), by ext x; exact hM.elim x⟩
    | inr hM =>
      obtain ⟨a⟩ := hM
      refine ⟨(a, a), ?_⟩
      ext x
      simp only [mem_empty_iff_false, mem_ofPred_eq, WithBot.coe_lt_coe, WithTop.coe_lt_coe,
        false_iff, not_and, not_lt]
      exact fun h => h.le
  · exact ⟨(⊥, ⊤), by ext x; simp⟩
  · exact ⟨(⊥, b), by ext x; simp⟩
  · exact ⟨(a, ⊤), by ext x; simp⟩
  · exact ⟨(a, b), by ext x; simp⟩

variable (L : Language) (M : Type*) [LinearOrder M] [L.IsOrdered] [L.Structure M]
  [L.OrderedStructure M] [L.IsOMinimal M]

/-- The definable sets of an o-minimal structure in a language `L`, as an o-minimal structure in the
sense of `TauCeti.OMinimalStructure`. Definable means definable with parameters. -/
noncomputable def oMinimalStructure : TauCeti.OMinimalStructure M :=
  .ofFirstOrder L
    (definableOver_iff_definable.1 (by fun_prop :
      L.DefinableOver (univ : Set M) fun x : Fin 2 → M => x 0 < x 1))
    (by
      classical
      intro s hs
      have h₀ (x : Fin 1 → M) : (fun _ => x 0) = x :=
        funext fun i => congrArg x (Subsingleton.elim 0 i)
      have hs' : (univ : Set M).Definable₁ L {t | (fun _ : Fin 1 => t) ∈ s} := by
        change (univ : Set M).Definable L {x : Fin 1 → M | (fun _ : Fin 1 => x 0) ∈ s}
        simpa only [h₀, ofPred_mem_eq] using hs
      obtain ⟨P, ℐ, hP, hℐ, hI, h⟩ := hs'.isFiniteUnionOfPointsAndIntervals
      choose! p hp using fun I hI' => (hI I hI').exists_endpoints
      refine ⟨hP.toFinset, hℐ.toFinset.image p, ?_⟩
      ext x
      have h₁ : x ∈ s ↔ x 0 ∈ P ∪ ⋃₀ ℐ := by
        rw [← h]
        exact iff_of_eq (congrArg (· ∈ s) (h₀ x)).symm
      refine h₁.trans ((or_congr hP.mem_toFinset.symm ⟨?_, ?_⟩ : _ ↔ x 0 ∈ hP.toFinset ∨
        ∃ q ∈ hℐ.toFinset.image p, q.1 < (x 0 : WithBot M) ∧ (x 0 : WithTop M) < q.2))
      · rintro ⟨I, hI', hx⟩
        rw [hp I hI'] at hx
        exact ⟨p I, Finset.mem_image_of_mem p (hℐ.mem_toFinset.2 hI'), hx⟩
      · rintro ⟨q, hq, hx⟩
        obtain ⟨I, hI', rfl⟩ := Finset.mem_image.1 hq
        refine ⟨I, hℐ.mem_toFinset.1 hI', ?_⟩
        rw [hp I (hℐ.mem_toFinset.1 hI')]
        exact hx)

variable {L M} {m n : ℕ}

/-- The definable sets are the sets that are definable in the language with parameters. -/
theorem definable_oMinimalStructure_iff {s : Set (Fin n → M)} :
    (L.oMinimalStructure M).Definable n s ↔ (univ : Set M).Definable L s :=
  TauCeti.OMinimalStructure.definable_ofFirstOrder_iff

/-- The definable sets are the definable sets in the calculus of definable maps. -/
theorem definable_oMinimalStructure_iff_definableOver {P : (Fin n → M) → Prop} :
    (L.oMinimalStructure M).Definable n {x | P x} ↔ L.DefinableOver (univ : Set M) P :=
  definable_oMinimalStructure_iff.trans definableOver_iff_definable.symm

theorem DefinableOver.definable_oMinimalStructure {P : (Fin n → M) → Prop}
    (h : L.DefinableOver (univ : Set M) P) : (L.oMinimalStructure M).Definable n {x | P x} :=
  definable_oMinimalStructure_iff_definableOver.2 h

theorem IsDefinableSetOver.definable_oMinimalStructure {s : Set (Fin n → M)}
    (h : L.IsDefinableSetOver (univ : Set M) s) : (L.oMinimalStructure M).Definable n s :=
  definable_oMinimalStructure_iff_definableOver.2 h

/-- A map between powers of `M` that is definable in the calculus of definable maps is definable on
every definable set. -/
theorem DefinableOver.definableMapOn_oMinimalStructure {f : (Fin m → M) → Fin n → M}
    (hf : L.DefinableOver (univ : Set M) f) {s : Set (Fin m → M)}
    (hs : L.IsDefinableSetOver (univ : Set M) s) :
    (L.oMinimalStructure M).DefinableMapOn f s :=
  (TauCeti.OMinimalStructure.definableMapOn_univ_ofFirstOrder_iff.2
    (definableOver_iff_definableMap.1 hf)).mono hs.definable_oMinimalStructure (subset_univ _)

end FirstOrder.Language
