module

public import Mathlib.ModelTheory.Types
public import Formalized.Common.Forking
public import Formalized.P0128.Functionals
import Formalized.Common.TreeProperty
import Formalized.P0128.FunctionalCopies
import Formalized.Vendor.PaperLib.ModelTheory.RyllNardzewski

/-!
# P0128: theories of spaces with forms and functionals

Let `K` be a finite field. This file is about theories `T` in any language whose models are infinite
vector spaces over `K` with alternating forms and linear functionals that satisfy (S), such that two
finite tuples in two models satisfy the same formulas if and only if they are isometric
(`P0128.IsSpaceTheory`). The symbols of the language do not matter for what follows.

* `P0128.MixedIsometric.sameType`: a back-and-forth argument. If isometric tuples always satisfy the
  same atomic formulas, then they satisfy the same formulas.
* `P0128.IsSpaceTheory.isComplete`, `P0128.IsSpaceTheory.nonempty_equiv`,
  `P0128.IsSpaceTheory.categorical`: if `T` has a model, then it is complete, and any two countable
  models are isomorphic.
* `P0128.IsSpaceTheory.isSimple`: `T` is simple. The proof is the one of `Formalized.P0128.Simple`.
-/

@[expose] public section

namespace P0128

open FirstOrder Language

universe w

variable {L : Language.{0, 0}} {K : Type} [Field K] {I J : Type} [Fintype I] [Fintype J]

/-! ### Back and forth -/

section BackAndForth

variable {V W : Type*} [L.Structure V] [L.Structure W]

variable (L) in
/-- The same atomic formulas are true for the tuples `v` and `w`. -/
structure SameAtomic {κ : Type*} (v : κ → V) (w : κ → W) : Prop where
  equal : ∀ s t : L.Term κ, s.realize v = t.realize v ↔ s.realize w = t.realize w
  rel : ∀ {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term κ),
    Structure.RelMap R (fun i => (ts i).realize v) ↔ Structure.RelMap R fun i => (ts i).realize w

variable [Finite K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [Infinite V]
  [Infinite W] {F : MixedForms K I J V} {H : MixedForms K I J W}

private theorem MixedIsometric.realize_iff (hF : F.Separates) (hH : H.Separates)
    (hat : ∀ {κ : Type} [Fintype κ] {v : κ → V} {w : κ → W}, MixedIsometric F H v w →
      SameAtomic L v w) {ι : Type} [Fintype ι] {m : ℕ} (φ : L.BoundedFormula ι m) {v : ι → V}
    {w : ι → W} {xs : Fin m → V} {ys : Fin m → W}
    (h : MixedIsometric F H (Sum.elim v xs) (Sum.elim w ys)) :
    φ.Realize v xs ↔ φ.Realize w ys := by
  induction φ with
  | falsum => exact Iff.rfl
  | equal s t => exact (hat h).equal s t
  | rel R ts => exact (hat h).rel R ts
  | imp _ _ ih₁ ih₂ => exact imp_congr (ih₁ h) (ih₂ h)
  | all _ ih =>
    refine ⟨fun hx y => ?_, fun hy x => ?_⟩
    · obtain ⟨x, hxy⟩ := h.symm.exists_snoc hF y
      exact (ih hxy.symm).1 (hx x)
    · obtain ⟨y, hxy⟩ := h.exists_snoc hH x
      exact (ih hxy).2 (hy y)

/-- **Back and forth.** Consider structures on two infinite spaces with (S) such that isometric
tuples always satisfy the same atomic formulas. Then isometric tuples satisfy the same formulas. -/
theorem MixedIsometric.sameType (hF : F.Separates) (hH : H.Separates)
    (hat : ∀ {κ : Type} [Fintype κ] {v : κ → V} {w : κ → W}, MixedIsometric F H v w →
      SameAtomic L v w) {ι : Type} [Fintype ι] {v : ι → V} {w : ι → W}
    (h : MixedIsometric F H v w) : L.SameType v w := fun φ => by
  refine MixedIsometric.realize_iff hF hH hat φ ?_
  convert h.comp (Sum.elim id Fin.elim0) using 1 <;> ext (j | j)
  exacts [rfl, j.elim0, rfl, j.elim0]

end BackAndForth

/-! ### Theories of spaces -/

/-- The theory `T` is a theory of spaces: every model of `T` is an infinite space with (S), and two
finite tuples in two models have the same type if and only if they are isometric. Here `Φ V F` means
that the structure on `V` is the one that belongs to the family `F` of forms and functionals. -/
structure IsSpaceTheory (T : L.Theory) (Φ : ∀ (V : Type w) [AddCommGroup V] [Module K V]
    [L.Structure V], MixedForms K I J V → Prop) : Prop where
  exists_space : ∀ (M : Type w) [L.Structure M] [Nonempty M], M ⊨ T →
    ∃ (_ : AddCommGroup M) (_ : Module K M) (F : MixedForms K I J M), Φ M F
  separates : ∀ {V : Type w} [AddCommGroup V] [Module K V] [L.Structure V]
    {F : MixedForms K I J V}, Φ V F → F.Separates
  infinite : ∀ {V : Type w} [AddCommGroup V] [Module K V] [L.Structure V]
    {F : MixedForms K I J V}, Φ V F → Infinite V
  sameType_iff : ∀ {V W : Type w} [AddCommGroup V] [Module K V] [L.Structure V]
    [AddCommGroup W] [Module K W] [L.Structure W] {F : MixedForms K I J V}
    {H : MixedForms K I J W}, Φ V F → Φ W H → ∀ {ι : Type} [Fintype ι] {v : ι → V}
    {w : ι → W}, L.SameType v w ↔ MixedIsometric F H v w

namespace IsSpaceTheory

open Theory

variable {T : L.Theory} {Φ : ∀ (V : Type w) [AddCommGroup V] [Module K V] [L.Structure V],
  MixedForms K I J V → Prop}

/-- **All models are infinite.** -/
theorem infinite_of_model (h : IsSpaceTheory T Φ) (M : Type w) [L.Structure M] [Nonempty M]
    (hM : M ⊨ T) : Infinite M := by
  obtain ⟨_, _, F, hF⟩ := h.exists_space M hM
  exact h.infinite hF

/-- In any two models the tuples without entries satisfy the same formulas. -/
theorem sameType_of_isEmpty (h : IsSpaceTheory T Φ) {M N : Type w} [L.Structure M] [L.Structure N]
    [Nonempty M] [Nonempty N] (hM : M ⊨ T) (hN : N ⊨ T) {ι : Type} [Finite ι] [IsEmpty ι]
    (v : ι → M) (w : ι → N) : L.SameType v w := by
  obtain ⟨_, _, F, hF⟩ := h.exists_space M hM
  obtain ⟨_, _, H, hH⟩ := h.exists_space N hN
  have := Fintype.ofFinite ι
  exact (h.sameType_iff hF hH).2
    ⟨⟨fun c => by simp, fun _ j => isEmptyElim j⟩, fun _ j => isEmptyElim j⟩

end IsSpaceTheory

section Complete

open Theory

variable {T : L.Theory} {Φ : ∀ (V : Type) [AddCommGroup V] [Module K V] [L.Structure V],
  MixedForms K I J V → Prop}

/-- A theory of spaces is **complete**. -/
theorem IsSpaceTheory.isComplete (h : IsSpaceTheory T Φ) (hT : T.IsSatisfiable) :
    T.IsComplete := by
  refine IsComplete.isComplete_iff_models_elementarily_equivalent.2 ⟨hT, fun M N => ?_⟩
  exact elementarilyEquivalent_iff.2 fun φ => h.sameType_of_isEmpty M.is_model N.is_model _ _ φ

/-- Tuples in models of a theory that satisfy the same formulas have the same complete type. -/
private theorem typeOf_eq_of_sameType {ι : Type*} {M N : Type*} [L.Structure M] [L.Structure N]
    [Nonempty M] [Nonempty N] [M ⊨ T] [N ⊨ T] {v : ι → M} {w : ι → N} (h : L.SameType v w) :
    T.typeOf v = T.typeOf w :=
  SetLike.ext fun φ => by
    rw [CompleteType.mem_typeOf, CompleteType.mem_typeOf]
    exact h _

variable [Finite K]

/-- There are only finitely many types of `k`-tuples, because the type of a tuple is determined by
the linear equations that it satisfies and by the values of the forms and functionals. -/
theorem IsSpaceTheory.finite_completeType (h : IsSpaceTheory T Φ) (k : ℕ) :
    Finite (T.CompleteType (Fin k)) := by
  have h₁ : ∀ q : T.CompleteType (Fin k), ∃ d : Set (Fin k → K) ×
      (I → Fin k → Fin k → K) × (J → Fin k → K), ∃ (M : T.ModelType)
        (_ : AddCommGroup M) (_ : Module K M) (F : MixedForms K I J M)
        (v : Fin k → M), Φ M F ∧ T.typeOf v = q ∧ d = ({c | ∑ j, c j • v j = 0},
          fun i j j' => F.B i (v j) (v j'), fun i j => F.f i (v j)) := by
    intro q
    obtain ⟨M, v, hv⟩ := exists_modelType_is_realized_in _ q
    obtain ⟨_, _, F, hF⟩ := h.exists_space M M.is_model
    exact ⟨_, M, _, _, F, v, hF, hv, rfl⟩
  choose d hd using h₁
  refine Finite.of_injective d fun q q' hqq' => ?_
  obtain ⟨M, _, _, F, v, hF, rfl, h₁⟩ := hd q
  obtain ⟨N, _, _, H, w, hH, rfl, h₂⟩ := hd q'
  rw [h₁, h₂, Prod.ext_iff, Prod.ext_iff] at hqq'
  obtain ⟨h₃, h₄, h₅⟩ := hqq'
  exact typeOf_eq_of_sameType ((h.sameType_iff hF hH).2 ⟨⟨fun c => Set.ext_iff.1 h₃ c,
    fun i j j' => congrFun (congrFun (congrFun h₄ i) j) j'⟩, fun i j => congrFun (congrFun h₅ i) j⟩)

/-- **Any two countable models are isomorphic.** -/
theorem IsSpaceTheory.nonempty_equiv (h : IsSpaceTheory T Φ) (M N : Type) [L.Structure M]
    [L.Structure N] [Nonempty M] [Nonempty N] [Countable M] [Countable N] (hM : M ⊨ T)
    (hN : N ⊨ T) : Nonempty (M ≃[L] N) := by
  obtain ⟨e, -⟩ := PaperLib.ModelTheory.exists_equiv_extending_of_finite_completeType
    h.finite_completeType (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N)
    (typeOf_eq_of_sameType (T := T) (h.sameType_of_isEmpty hM hN _ _))
  exact ⟨e⟩

/-- A theory of spaces is **countably categorical**, in the sense of Mathlib. -/
theorem IsSpaceTheory.categorical (h : IsSpaceTheory T Φ) :
    Cardinal.aleph0.{0}.Categorical T := by
  intro M N hM hN
  have : Countable M := Cardinal.mk_le_aleph0_iff.1 hM.le
  have : Countable N := Cardinal.mk_le_aleph0_iff.1 hN.le
  exact h.nonempty_equiv M N M.is_model N.is_model

/-- A theory of spaces is **simple**: no formula has the tree property. The combinatorics of the
tree property gives tuples `a`, `e` and `f₀, f₁, …` such that `φ(a; f₀)` is true, no tuple satisfies
`k` of the formulas `φ(x; fₗ)`, the tuples `(a, e)` and `(a, f₀)` have the same type, and all tuples
`(fₗ, e)` have the same type. By the lemma on common solutions some tuple does satisfy `k` of these
formulas. -/
theorem IsSpaceTheory.isSimple (h : IsSpaceTheory T Φ) : T.IsSimple := by
  intro m n φ hφ
  obtain ⟨N, _, _, hN, k, a, e, f, ha, hf, h₁, h₂, -⟩ := hφ.exists_row
  obtain ⟨_, _, F, hF⟩ := h.exists_space N hN
  have := h.infinite hF
  have h₁' := (h.sameType_iff hF hF).1 h₁
  have h₂' (l : ℕ) := (h.sameType_iff hF hF).1 (h₂ l)
  -- a common vector of the spans of `a` and `f 0` corresponds to the same vector for all `f l`
  have h₃ : ∀ (s : Fin m → K) (t : Fin n → K), ∑ i, s i • a i = ∑ i, t i • f 0 i →
      ∀ l, ∑ i, t i • f l i = ∑ i, t i • e i := fun s t hst l => by
    have h₄ : ∑ i, s i • a i = ∑ i, t i • e i := by
      simpa using (h₁'.sum_eq_sum_iff (Sum.elim s 0) (Sum.elim 0 t)).2 (by simpa using hst)
    simpa using ((h₂' l).sum_eq_sum_iff (Sum.elim t 0) (Sum.elim 0 t)).2
      (by simpa using hst.symm.trans h₄)
  obtain ⟨s, x, hs, hx⟩ := (h.separates hF).exists_common_copy a (f 0) f
    (fun l => ((h₂' l).comp Sum.inl).symm)
    (fun s t hst l l' => (h₃ s t hst l).trans (h₃ s t hst l').symm) k
  exact hf s hs ⟨x, fun l hl => ((h.sameType_iff hF hF).2 (hx l hl) φ).1 ha⟩

end Complete

end P0128
