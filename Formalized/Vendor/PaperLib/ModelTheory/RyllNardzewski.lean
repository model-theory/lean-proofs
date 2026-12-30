/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE of PaperLib
(Formalized/Vendor/PaperLib/LICENSE).
Authors: The PaperLib contributors
-/
module

public import Mathlib.ModelTheory.Types
import Mathlib.ModelTheory.Topology.Types
import Mathlib.Topology.Connected.Separation
import TauCeti.ModelTheory.BackAndForth.Countable

/-!
# Oligomorphic structures are countably categorical

Copied from PaperLib (<https://github.com/google-deepmind/formal-papers>, Apache-2.0), commit
`a83cc06f`, file `PaperLib/ModelTheory/TypeSpace/RyllNardzewski.lean`. The original file has no
copyright header; the one above is the usual header of those files of PaperLib that have one.
Changes: only the direction of the theorem of Engeler, Ryll-Nardzewski and Svenonius that starts
from finitely many orbits was kept, with the lemmas that it needs. The proofs were not changed. The
last theorem, `HasFinitelyManyOrbits.categorical`, was added: it states the result with the
definition of categoricity of Mathlib.

## Main declarations

* `PaperLib.ModelTheory.HasFinitelyManyOrbits`: the automorphism group of `M` has finitely many
  orbits on the `n`-tuples of elements of `M`, for every `n`. Such a structure is called
  oligomorphic.
* `PaperLib.ModelTheory.IsOmegaCategorical`: `M` is countably infinite, and every countable model of
  its complete theory is isomorphic to `M`.
* `PaperLib.ModelTheory.finite_completeType_of_hasFinitelyManyOrbits`: the complete theory of an
  oligomorphic structure has finitely many complete types in `n` variables.
* `PaperLib.ModelTheory.exists_equiv_extending_of_finite_completeType`: if a theory has finitely
  many complete types in every finite number of variables, then tuples of the same type in two
  countable models are conjugate under an isomorphism.
* `PaperLib.ModelTheory.HasFinitelyManyOrbits.isOmegaCategorical`: a countably infinite oligomorphic
  structure is countably categorical.
* `PaperLib.ModelTheory.HasFinitelyManyOrbits.categorical`: its complete theory is categorical in
  the cardinal `ℵ₀`.

## References

* W. Hodges, *Model Theory*, Encyclopedia of Mathematics and its Applications, Vol. 42,
  Cambridge University Press, 1993, Theorem 7.3.1.
* D. Marker, *Model Theory: An Introduction*, Graduate Texts in Mathematics, Vol. 217,
  Springer-Verlag, 2002, Theorem 4.3.18.
-/

@[expose] public section

universe u v w w'

namespace PaperLib.ModelTheory

open FirstOrder FirstOrder.Language

section Orbits

/-- The orbit equivalence relation on tuples `α → M` induced by `M ≃[L] M`. -/
def autOrbitSetoid (L : Language.{u, v}) (M : Type w) [L.Structure M] (α : Type*) :
    Setoid (α → M) where
  r a b := ∃ g : M ≃[L] M, g ∘ a = b
  iseqv := by
    refine ⟨fun a => ⟨Language.Equiv.refl L M, rfl⟩, ?_, ?_⟩
    · rintro a b ⟨g, rfl⟩
      exact ⟨g.symm, funext fun i => g.symm_apply_apply (a i)⟩
    · rintro a b c ⟨g₁, rfl⟩ ⟨g₂, rfl⟩
      exact ⟨g₂.comp g₁, rfl⟩

/-- A structure `M` has finitely many orbits (`Aut(M)` is oligomorphic) if `M ≃[L] M` has finitely
many orbits on `Fin n → M` for every `n : ℕ`. -/
def HasFinitelyManyOrbits (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  ∀ n : ℕ, Finite (Quotient (autOrbitSetoid L M (Fin n)))

end Orbits

section OmegaCategoricity

/-- A countably infinite `L`-structure `M` is $\omega$-categorical if every countable nonempty
model of `L.completeTheory M` in the same universe is `L`-isomorphic to `M`. -/
def IsOmegaCategorical (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  Countable M ∧ Infinite M ∧
    ∀ (N : Type w) [L.Structure N] [Countable N] [Nonempty N],
      N ⊨ L.completeTheory M → Nonempty (N ≃[L] M)

/-- Every model of the complete theory of an infinite structure is infinite. -/
theorem infinite_of_models_completeTheory {L : Language.{u, v}} {M : Type w} [L.Structure M]
    [Infinite M] {N : Type w'} [L.Structure N] [N ⊨ L.completeTheory M] : Infinite N := by
  have hM : M ⊨ L.infiniteTheory := (model_infiniteTheory_iff L).mpr ‹Infinite M›
  have hsub : L.infiniteTheory ⊆ L.completeTheory M :=
    Theory.model_iff_subset_completeTheory.mp hM
  have hN : N ⊨ L.infiniteTheory := Theory.Model.mono ‹N ⊨ L.completeTheory M› hsub
  exact (model_infiniteTheory_iff L).mp hN

/-- An $\omega$-categorical structure is isomorphic to every countable nonempty model of its
complete theory in any universe `w'`. -/
theorem IsOmegaCategorical.nonempty_equiv_univ {L : Language.{u, v}} {M : Type w}
    [L.Structure M] (hcat : IsOmegaCategorical L M) (N : Type w') [L.Structure N]
    [Countable N] (hN : N ⊨ L.completeTheory M) : Nonempty (N ≃[L] M) := by
  rcases hcat with ⟨hMc, hMi, hiso⟩
  have : Countable M := hMc
  have : Infinite M := hMi
  have : N ⊨ L.completeTheory M := hN
  have : Infinite N := infinite_of_models_completeTheory (L := L) (M := M)
  let _ : Encodable N := Encodable.ofCountable N
  let _ : Encodable M := Encodable.ofCountable M
  let e : N ≃ ULift.{0} M := (Denumerable.ofEncodableOfInfinite N).eqv.trans
    ((Denumerable.ofEncodableOfInfinite M).eqv.symm.trans _root_.Equiv.ulift.symm)
  let _ : L.Structure (ULift.{0} M) := _root_.Equiv.inducedStructure e
  let iso : N ≃[L] ULift.{0} M := _root_.Equiv.inducedStructureEquiv e
  have hM' : ULift.{0} M ⊨ L.completeTheory M := by
    rw [Theory.model_iff]
    intro φ hφ
    have hNφ : N ⊨ φ := hN.realize_of_mem φ hφ
    exact (StrongHomClass.realize_sentence iso φ).mp hNφ
  obtain ⟨g⟩ := hiso (ULift.{0} M) hM'
  exact ⟨g.comp iso⟩

private theorem typeOf_comp_equiv {L : Language.{u, v}} {T : L.Theory}
    {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T]
    {N : Type w'} [L.Structure N] [Nonempty N] [N ⊨ T]
    (e : M ≃[L] N) {α : Type*} (a : α → M) :
    T.typeOf (e ∘ a) = T.typeOf a := by
  refine SetLike.ext fun φ => ?_
  simp only [Theory.CompleteType.mem_typeOf]
  exact StrongHomClass.realize_formula e (Formula.equivSentence.symm φ)

/-- Complete types of tuples in a model are invariant under `L`-automorphisms. -/
theorem typeOf_autOrbit_invariant {L : Language.{u, v}} {T : L.Theory}
    {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T]
    (g : M ≃[L] M) {α : Type*} (a : α → M) :
    T.typeOf (g ∘ a) = T.typeOf a :=
  typeOf_comp_equiv g a

private theorem dense_realizedTypes_completeTheory {L : Language.{u, v}} {M : Type w}
    [L.Structure M] [Nonempty M] [M ⊨ L.completeTheory M] {n : ℕ} :
    Dense ((L.completeTheory M).realizedTypes M (Fin n)) := by
  rw [CompleteType.isTopologicalBasis_range_typesWith.dense_iff]
  rintro _ ⟨φ, rfl⟩ ⟨q, hq⟩
  rw [Theory.CompleteType.mem_typesWith_iff] at hq
  obtain ⟨N, v, rfl⟩ := Theory.exists_modelType_is_realized_in (L.completeTheory M) q
  rw [Theory.CompleteType.mem_typeOf] at hq
  let ψ : L.Formula (Fin n) := Formula.equivSentence.symm φ
  let σ : L.Sentence := (BoundedFormula.relabel Sum.inr ψ).exs
  have hexN : Sentence.Realize N σ := by
    dsimp [σ]
    rw [Sentence.Realize, BoundedFormula.realize_exs]
    exact ⟨v, (Formula.realize_relabel_sumInr ψ).mpr hq⟩
  have hmemT : σ ∈ L.completeTheory M := by
    rcases (completeTheory.isMaximal L M).mem_or_not_mem σ with h | h
    · exact h
    · exfalso
      exact (N.is_model.realize_of_mem _ h) hexN
  have hexM : Sentence.Realize M σ := hmemT
  dsimp [σ] at hexM
  rw [Sentence.Realize, BoundedFormula.realize_exs] at hexM
  obtain ⟨a, ha⟩ := hexM
  have ha' : ψ.Realize a :=
    (Formula.realize_relabel_sumInr ψ (v := default) (x := a)).mp ha
  refine ⟨(L.completeTheory M).typeOf a, ⟨?_, a, rfl⟩⟩
  rw [Theory.CompleteType.mem_typesWith_iff, Theory.CompleteType.mem_typeOf]
  exact ha'

/-- If `Aut(M)` has finitely many orbits on `Fin n → M`, then `(L.completeTheory M).CompleteType`
on `Fin n` is finite. -/
theorem finite_completeType_of_hasFinitelyManyOrbits {L : Language.{u, v}} {M : Type w}
    [L.Structure M] [Nonempty M] (horb : HasFinitelyManyOrbits L M) (n : ℕ) :
    Finite ((L.completeTheory M).CompleteType (Fin n)) := by
  let T := L.completeTheory M
  have : M ⊨ T := Theory.model_iff_subset_completeTheory.mpr Set.Subset.rfl
  have : Finite (Quotient (autOrbitSetoid L M (Fin n))) := horb n
  let f : Quotient (autOrbitSetoid L M (Fin n)) → T.CompleteType (Fin n) :=
    Quotient.lift T.typeOf fun a b ⟨g, hg⟩ => by
      rw [← hg]
      exact (typeOf_autOrbit_invariant g a).symm
  have hrange : T.realizedTypes M (Fin n) = Set.range f := by
    ext q
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨Quotient.mk _ a, rfl⟩
    · rintro ⟨x, rfl⟩
      exact Quotient.inductionOn x fun a => ⟨a, rfl⟩
  have hfin : (T.realizedTypes M (Fin n)).Finite := by
    rw [hrange]
    exact Set.finite_range f
  have hclosed : IsClosed (T.realizedTypes M (Fin n)) := hfin.isClosed
  have hdense : Dense (T.realizedTypes M (Fin n)) := dense_realizedTypes_completeTheory
  have huniv : T.realizedTypes M (Fin n) = Set.univ := by
    rw [← hclosed.closure_eq, hdense.closure_eq]
  exact Set.finite_univ_iff.mp (huniv ▸ hfin)

/-- In a finite complete-type space, every complete type is isolated by a single formula. -/
theorem exists_isolating_formula_of_finite_completeType {L : Language.{u, v}} (T : L.Theory)
    {n : ℕ} [Finite (T.CompleteType (Fin n))] (q : T.CompleteType (Fin n)) :
    ∃ θ : L.Formula (Fin n),
      T.typesWith (Formula.equivSentence θ) = {q} := by
  classical
  let _ : Fintype (T.CompleteType (Fin n)) := Fintype.ofFinite _
  have hsep : ∀ r : T.CompleteType (Fin n), r ≠ q →
      ∃ ψ : L[[Fin n]].Sentence, ψ ∈ q ∧ ψ ∉ r := by
    intro r hrq
    by_contra! hsub
    apply hrq
    refine SetLike.ext fun ψ => ?_
    constructor
    · intro hψr
      by_contra hψq
      have hnotq : ψ.not ∈ q := (q.not_mem_iff ψ).mpr hψq
      have hnotr : ψ.not ∈ r := hsub ψ.not hnotq
      exact ((r.not_mem_iff ψ).mp hnotr) hψr
    · exact hsub ψ
  let others : Finset (T.CompleteType (Fin n)) := Finset.univ.erase q
  choose ψ hψq hψr using fun r : others => hsep r.val (Finset.ne_of_mem_erase r.property)
  let S : Finset L[[Fin n]].Sentence := Finset.univ.image ψ
  let σ : L[[Fin n]].Sentence := S.toList.foldr (· ⊓ ·) ⊤
  have hσq : σ ∈ q := by
    rw [Theory.CompleteType.toList_foldr_inf_mem]
    intro ξ hξ
    rcases Finset.mem_image.mp hξ with ⟨r, _, rfl⟩
    exact hψq r
  refine ⟨Formula.equivSentence.symm σ, ?_⟩
  rw [_root_.Equiv.apply_symm_apply]
  ext r
  rw [Theory.CompleteType.mem_typesWith_iff, Set.mem_singleton_iff]
  constructor
  · intro hσr
    by_contra hrq
    have hmem : (S : L[[Fin n]].Theory) ⊆ ↑r :=
      Theory.CompleteType.toList_foldr_inf_mem.mp hσr
    exact hψr ⟨r, Finset.mem_erase.mpr ⟨hrq, Finset.mem_univ r⟩⟩
      (hmem (Finset.mem_image_of_mem ψ (Finset.mem_univ _)))
  · rintro rfl
    exact hσq

private noncomputable def fgEquivOfSameType {L : Language.{u, v}} {T : L.Theory}
    {N₁ : Type w} [L.Structure N₁] [Nonempty N₁] [N₁ ⊨ T]
    {N₂ : Type w'} [L.Structure N₂] [Nonempty N₂] [N₂ ⊨ T]
    {n : ℕ} (a : Fin n → N₁) (b : Fin n → N₂)
    (htype : T.typeOf a = T.typeOf b) : L.FGEquiv N₁ N₂ := by
  classical
  let domSub : L.Substructure N₁ := Substructure.closure L (Set.range a)
  let codSub : L.Substructure N₂ := Substructure.closure L (Set.range b)
  have hdom : ∀ x ∈ domSub, ∃ t : L.Term (Fin n), Term.realize a t = x := by
    intro x hx
    rw [Substructure.mem_closure_iff_exists_term] at hx
    obtain ⟨t, rfl⟩ := hx
    refine ⟨t.relabel fun s => s.property.choose, ?_⟩
    rw [Term.realize_relabel]
    congr 1
    ext s
    exact s.property.choose_spec
  have hcod : ∀ y ∈ codSub, ∃ t : L.Term (Fin n), Term.realize b t = y := by
    intro y hy
    rw [Substructure.mem_closure_iff_exists_term] at hy
    obtain ⟨t, rfl⟩ := hy
    refine ⟨t.relabel fun s => s.property.choose, ?_⟩
    rw [Term.realize_relabel]
    congr 1
    ext s
    exact s.property.choose_spec
  have hterm_eq : ∀ t₁ t₂ : L.Term (Fin n),
      Term.realize a t₁ = Term.realize a t₂ ↔ Term.realize b t₁ = Term.realize b t₂ := by
    intro t₁ t₂
    rw [← Formula.realize_equal, ← Theory.CompleteType.formula_mem_typeOf (T := T), htype,
      Theory.CompleteType.formula_mem_typeOf, Formula.realize_equal]
  have hb_mem : ∀ t : L.Term (Fin n), Term.realize b t ∈ codSub :=
    fun t => Term.realize_mem t b fun i => Substructure.subset_closure ⟨i, rfl⟩
  have ha_mem : ∀ t : L.Term (Fin n), Term.realize a t ∈ domSub :=
    fun t => Term.realize_mem t a fun i => Substructure.subset_closure ⟨i, rfl⟩
  let toFun : domSub → codSub := fun x =>
    ⟨Term.realize b (hdom x.val x.property).choose, hb_mem _⟩
  let invFun : codSub → domSub := fun y =>
    ⟨Term.realize a (hcod y.val y.property).choose, ha_mem _⟩
  have hleft : Function.LeftInverse invFun toFun := by
    intro x
    apply Subtype.ext
    dsimp [toFun, invFun]
    have h1 := (hcod (Term.realize b (hdom x.val x.property).choose) (hb_mem _)).choose_spec
    exact ((hterm_eq _ _).mpr h1).trans (hdom x.val x.property).choose_spec
  have hright : Function.RightInverse invFun toFun := by
    intro y
    apply Subtype.ext
    dsimp [toFun, invFun]
    have h1 := (hdom (Term.realize a (hcod y.val y.property).choose) (ha_mem _)).choose_spec
    exact ((hterm_eq _ _).mp h1).trans (hcod y.val y.property).choose_spec
  refine ⟨⟨domSub, codSub, {
    toFun := toFun
    invFun := invFun
    left_inv := hleft
    right_inv := hright
    map_fun' := ?_
    map_rel' := ?_
  }⟩, Substructure.fg_closure (Set.finite_range a)⟩
  · intro k f xs
    apply Subtype.ext
    change Term.realize b _ =
      Structure.funMap f fun i => Term.realize b (hdom (xs i).val (xs i).property).choose
    have hxs : Term.realize a (Term.func f fun i => (hdom (xs i).val (xs i).property).choose) =
        (Structure.funMap f xs : domSub).val := by
      change (Structure.funMap f fun i => Term.realize a (hdom (xs i).val (xs i).property).choose) =
        Structure.funMap f fun i => (xs i).val
      congr 1
      ext i
      exact (hdom (xs i).val (xs i).property).choose_spec
    have h2 :=
      (hdom (Structure.funMap f xs : domSub).val (Structure.funMap f xs).property).choose_spec
    have heq := (hterm_eq _ _).mp (h2.trans hxs.symm)
    simpa only [Term.realize] using heq
  · intro k R xs
    change Structure.RelMap R (fun i => Term.realize b (hdom (xs i).val (xs i).property).choose) ↔
      Structure.RelMap R fun i => (xs i).val
    let ts : Fin k → L.Term (Fin n) := fun i => (hdom (xs i).val (xs i).property).choose
    have hrel : (R.formula ts).Realize b ↔ (R.formula ts).Realize a := by
      rw [← Theory.CompleteType.formula_mem_typeOf (T := T), ← htype,
        Theory.CompleteType.formula_mem_typeOf]
    simp only [Formula.realize_rel] at hrel
    refine hrel.trans ?_
    refine iff_of_eq (congrArg (Structure.RelMap R) (funext fun i => ?_))
    exact (hdom (xs i).val (xs i).property).choose_spec

private theorem fgEquivOfSameType_apply {L : Language.{u, v}} {T : L.Theory}
    {N₁ : Type w} [L.Structure N₁] [Nonempty N₁] [N₁ ⊨ T]
    {N₂ : Type w'} [L.Structure N₂] [Nonempty N₂] [N₂ ⊨ T]
    {n : ℕ} (a : Fin n → N₁) (b : Fin n → N₂)
    (htype : T.typeOf a = T.typeOf b) (i : Fin n) :
    ((fgEquivOfSameType a b htype).val.toEquiv
      ⟨a i, Substructure.subset_closure ⟨i, rfl⟩⟩).val = b i := by
  classical
  change Term.realize b _ = b i
  let domSub : L.Substructure N₁ := Substructure.closure L (Set.range a)
  have hdom : ∀ x ∈ domSub, ∃ t : L.Term (Fin n), Term.realize a t = x := by
    intro x hx
    rw [Substructure.mem_closure_iff_exists_term] at hx
    obtain ⟨t, rfl⟩ := hx
    refine ⟨t.relabel fun s => s.property.choose, ?_⟩
    rw [Term.realize_relabel]
    congr 1
    ext s
    exact s.property.choose_spec
  have hspec := (hdom (a i) (Substructure.subset_closure ⟨i, rfl⟩)).choose_spec
  have h1 : Term.realize a (hdom (a i) (Substructure.subset_closure ⟨i, rfl⟩)).choose =
      Term.realize a (Term.var i : L.Term (Fin n)) := hspec
  rw [← Formula.realize_equal (L := L), ← Theory.CompleteType.formula_mem_typeOf (T := T), htype,
    Theory.CompleteType.formula_mem_typeOf, Formula.realize_equal] at h1
  exact h1

private theorem fgEquivOfSameType_le_snoc {L : Language.{u, v}} {T : L.Theory}
    {N₁ : Type w} [L.Structure N₁] [Nonempty N₁] [N₁ ⊨ T]
    {N₂ : Type w'} [L.Structure N₂] [Nonempty N₂] [N₂ ⊨ T]
    {k : ℕ} (u : Fin k → N₁) (v : Fin k → N₂) (h : T.typeOf u = T.typeOf v)
    (m : N₁) (m' : N₂) (hm : T.typeOf (Fin.snoc u m) = T.typeOf (Fin.snoc v m')) :
    fgEquivOfSameType u v h ≤ fgEquivOfSameType (Fin.snoc u m) (Fin.snoc v m') hm := by
  have hdom_le : (fgEquivOfSameType u v h).val.dom ≤
      (fgEquivOfSameType (Fin.snoc u m) (Fin.snoc v m') hm).val.dom := by
    apply Substructure.closure_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨i.castSucc, by simp⟩
  refine ⟨hdom_le, ?_⟩
  let sSub : Set.range u → (fgEquivOfSameType u v h).val.dom :=
    fun s => ⟨s.val, Substructure.subset_closure s.property⟩
  have hterm_all : ∀ t : L.Term (Set.range u),
      Term.realize ((↑) : Set.range u → N₁) t =
        ((Term.realize sSub t : (fgEquivOfSameType u v h).val.dom) : N₁) := by
    intro t
    induction t with
    | var s => rfl
    | func f ts ih =>
      change _ = Structure.funMap f fun j => ((Term.realize sSub (ts j) : _) : N₁)
      simp only [Term.realize]
      congr 1
      ext j
      exact ih j
  ext x
  have hx : x.val ∈ Substructure.closure L (Set.range u) := x.property
  rw [Substructure.mem_closure_iff_exists_term] at hx
  obtain ⟨t, htx⟩ := hx
  have hterm := hterm_all t
  let g1 : (fgEquivOfSameType u v h).val.dom →[L] N₂ :=
    (Substructure.subtype _).toHom.comp
      ((fgEquivOfSameType (Fin.snoc u m) (Fin.snoc v m') hm).val.toEquiv.toHom.comp
        (Substructure.inclusion hdom_le).toHom)
  let g2 : (fgEquivOfSameType u v h).val.dom →[L] N₂ :=
    (Substructure.subtype _).toHom.comp (fgEquivOfSameType u v h).val.toEquiv.toHom
  have hg12_gen : ∀ s : Set.range u, g1 (sSub s) = g2 (sSub s) := by
    intro s
    obtain ⟨i, hi⟩ := s.property
    have hgi2 := fgEquivOfSameType_apply u v h i
    change ((fgEquivOfSameType (Fin.snoc u m) (Fin.snoc v m') hm).val.toEquiv
      ⟨s.val, _⟩).val = ((fgEquivOfSameType u v h).val.toEquiv ⟨s.val, _⟩).val
    have hsnoc_u : Fin.snoc (α := fun _ => N₁) u m i.castSucc = u i := by simp
    have hs1 : (⟨s.val, hdom_le (Substructure.subset_closure s.property)⟩ :
        (fgEquivOfSameType (Fin.snoc u m) (Fin.snoc v m') hm).val.dom) =
        ⟨Fin.snoc (α := fun _ => N₁) u m i.castSucc,
          Substructure.subset_closure ⟨i.castSucc, rfl⟩⟩ :=
      Subtype.ext (hi.symm.trans hsnoc_u.symm)
    have hs2 : (⟨s.val, Substructure.subset_closure s.property⟩ :
        (fgEquivOfSameType u v h).val.dom) =
        ⟨u i, Substructure.subset_closure ⟨i, rfl⟩⟩ :=
      Subtype.ext hi.symm
    rw [hs1, hs2, fgEquivOfSameType_apply, hgi2]
    simp
  have hreal1 := HomClass.realize_term g1 (t := t) (v := sSub)
  have hreal2 := HomClass.realize_term g2 (t := t) (v := sSub)
  have hcomp : g1 ∘ sSub = g2 ∘ sSub := funext hg12_gen
  have heq_t : g1 (Term.realize sSub t) = g2 (Term.realize sSub t) := by
    rw [← hreal1, hcomp, hreal2]
  have hsub_eq : x = Term.realize sSub t := Subtype.ext (htx.symm.trans hterm)
  exact congrArg g1 hsub_eq |>.trans (heq_t.trans (congrArg g2 hsub_eq.symm))

private theorem exists_snoc_sameType_of_finite {L : Language.{u, v}} {T : L.Theory}
    {N₁ : Type w} [L.Structure N₁] [Nonempty N₁] [N₁ ⊨ T]
    {N₂ : Type w'} [L.Structure N₂] [Nonempty N₂] [N₂ ⊨ T]
    {n : ℕ} [Finite (T.CompleteType (Fin (n + 1)))]
    (a : Fin n → N₁) (b : Fin n → N₂) (htype : T.typeOf a = T.typeOf b) (m : N₁) :
    ∃ m' : N₂, T.typeOf (Fin.snoc a m) = T.typeOf (Fin.snoc b m') := by
  let q := T.typeOf (Fin.snoc a m)
  obtain ⟨θ, hθ⟩ := exists_isolating_formula_of_finite_completeType T q
  have hθa : θ.Realize (Fin.snoc a m) := by
    have hmem : Formula.equivSentence θ ∈ q := by
      have : q ∈ T.typesWith (Formula.equivSentence θ) := by rw [hθ]; rfl
      exact this
    exact (Theory.CompleteType.formula_mem_typeOf (T := T)).mp hmem
  let eVar : Fin (n + 1) → Fin n ⊕ Fin 1 :=
    Fin.lastCases (Sum.inr 0) Sum.inl
  let θ' : L.Formula (Fin n ⊕ Fin 1) := θ.relabel eVar
  let exθ : L.Formula (Fin n) := θ'.iExs (Fin 1)
  have hexa : exθ.Realize a := by
    rw [Formula.realize_iExs]
    refine ⟨![m], ?_⟩
    dsimp [θ']
    rw [Formula.realize_relabel]
    convert hθa using 2
    ext j
    cases j using Fin.lastCases <;> simp [eVar]
  have hexb : exθ.Realize b := by
    rw [← Theory.CompleteType.formula_mem_typeOf (T := T), ← htype,
      Theory.CompleteType.formula_mem_typeOf]
    exact hexa
  rw [Formula.realize_iExs] at hexb
  obtain ⟨u, hu⟩ := hexb
  refine ⟨u 0, ?_⟩
  have hθb : θ.Realize (Fin.snoc b (u 0)) := by
    dsimp [θ'] at hu
    rw [Formula.realize_relabel] at hu
    convert hu using 2
    ext j
    cases j using Fin.lastCases <;> simp [eVar]
  have hmem' : T.typeOf (Fin.snoc b (u 0)) ∈ T.typesWith (Formula.equivSentence θ) := by
    rw [Theory.CompleteType.mem_typesWith_iff, Theory.CompleteType.formula_mem_typeOf]
    exact hθb
  rw [hθ, Set.mem_singleton_iff] at hmem'
  exact hmem'.symm

/-- Between countable nonempty models of a theory with finite complete $n$-type spaces, every
tuple correspondence preserving complete types extends to an isomorphism. -/
theorem exists_equiv_extending_of_finite_completeType {L : Language.{u, v}} {T : L.Theory}
    (hfin : ∀ k : ℕ, Finite (T.CompleteType (Fin k)))
    {N₁ : Type w} [L.Structure N₁] [Countable N₁] [Nonempty N₁] [N₁ ⊨ T]
    {N₂ : Type w'} [L.Structure N₂] [Countable N₂] [Nonempty N₂] [N₂ ⊨ T]
    {n : ℕ} (a : Fin n → N₁) (b : Fin n → N₂) (htype : T.typeOf a = T.typeOf b) :
    ∃ e : N₁ ≃[L] N₂, e ∘ a = b := by
  let S : Set (L.FGEquiv N₁ N₂) :=
    {f | ∃ (k : ℕ) (u : Fin k → N₁) (v : Fin k → N₂) (h : T.typeOf u = T.typeOf v),
      f = fgEquivOfSameType u v h}
  have hforth : ∀ f ∈ S, ∀ m : N₁, ∃ g ∈ S, m ∈ g.val.dom ∧ f ≤ g := by
    rintro _ ⟨k, u, v, h, rfl⟩ m
    have := hfin (k + 1)
    obtain ⟨m', hm'⟩ := exists_snoc_sameType_of_finite u v h m
    exact ⟨fgEquivOfSameType (Fin.snoc u m) (Fin.snoc v m') hm',
      ⟨k + 1, Fin.snoc u m, Fin.snoc v m', hm', rfl⟩,
      Substructure.subset_closure ⟨Fin.last k, by simp⟩,
      fgEquivOfSameType_le_snoc u v h m m' hm'⟩
  have hback : ∀ f ∈ S, ∀ m' : N₂, ∃ g ∈ S, m' ∈ g.val.cod ∧ f ≤ g := by
    rintro _ ⟨k, u, v, h, rfl⟩ m'
    have := hfin (k + 1)
    obtain ⟨m, hm⟩ := exists_snoc_sameType_of_finite v u h.symm m'
    exact ⟨fgEquivOfSameType (Fin.snoc u m) (Fin.snoc v m') hm.symm,
      ⟨k + 1, Fin.snoc u m, Fin.snoc v m', hm.symm, rfl⟩,
      Substructure.subset_closure ⟨Fin.last k, by simp⟩,
      fgEquivOfSameType_le_snoc u v h m m' hm.symm⟩
  obtain ⟨e, he⟩ := TauCeti.exists_le_equiv_of_cg hforth hback ⟨n, a, b, htype, rfl⟩
    Structure.cg_of_countable Structure.cg_of_countable
  refine ⟨e, funext fun i => ?_⟩
  rcases he with ⟨hdom_le, heq⟩
  have happ := congrFun (congrArg DFunLike.coe heq)
    ⟨a i, Substructure.subset_closure ⟨i, rfl⟩⟩
  have hlhs : ((Substructure.subtype _).comp
      (e.toEmbedding.toPartialEquiv.toEquiv.toEmbedding.comp (Substructure.inclusion hdom_le)))
      ⟨a i, Substructure.subset_closure ⟨i, rfl⟩⟩ = e (a i) := rfl
  have hrhs : ((Substructure.subtype _).comp (fgEquivOfSameType a b htype).val.toEquiv.toEmbedding)
      ⟨a i, Substructure.subset_closure ⟨i, rfl⟩⟩ = b i :=
    fgEquivOfSameType_apply a b htype i
  exact hlhs.symm.trans (happ.trans hrhs)

/-- If `(L.completeTheory M).CompleteType (Fin n)` is finite for all `n`, then a countably
infinite structure `M` is $\omega$-categorical. -/
theorem isOmegaCategorical_of_finite_completeType {L : Language.{u, v}} {M : Type w}
    [L.Structure M] [Countable M] [Infinite M]
    (hfin : ∀ n : ℕ, Finite ((L.completeTheory M).CompleteType (Fin n))) :
    IsOmegaCategorical L M := by
  refine ⟨‹Countable M›, ‹Infinite M›, fun N _ _ _ hN => ?_⟩
  let T := L.completeTheory M
  have : M ⊨ T := Theory.model_iff_subset_completeTheory.mpr Set.Subset.rfl
  have : N ⊨ T := hN
  have h0 : T.typeOf (Fin.elim0 : Fin 0 → N) = T.typeOf (Fin.elim0 : Fin 0 → M) := by
    refine SetLike.ext fun φ => ?_
    simp only [Theory.CompleteType.mem_typeOf]
    let ψ : L.Sentence := (Formula.equivSentence.symm φ).relabel Fin.elim0
    have hNψ : (Formula.equivSentence.symm φ).Realize (Fin.elim0 : Fin 0 → N) ↔
        Sentence.Realize N ψ := by
      rw [Sentence.Realize, Formula.realize_relabel]
      exact iff_of_eq (congrArg _ (funext fun i => i.elim0))
    have hMψ : (Formula.equivSentence.symm φ).Realize (Fin.elim0 : Fin 0 → M) ↔
        Sentence.Realize M ψ := by
      rw [Sentence.Realize, Formula.realize_relabel]
      exact iff_of_eq (congrArg _ (funext fun i => i.elim0))
    rw [hNψ, hMψ]
    rcases (completeTheory.isMaximal L M).mem_or_not_mem ψ with hm | hm
    · exact iff_of_true (hN.realize_of_mem ψ hm) hm
    · exact iff_of_false (hN.realize_of_mem ψ.not hm) hm
  obtain ⟨e, _⟩ := exists_equiv_extending_of_finite_completeType hfin
    (Fin.elim0 : Fin 0 → N) (Fin.elim0 : Fin 0 → M) h0
  exact ⟨e⟩


/-- Over a countable signature, a countably infinite oligomorphic structure is
$\omega$-categorical. -/
theorem HasFinitelyManyOrbits.isOmegaCategorical {L : Language.{u, v}} {M : Type w}
    [L.Structure M]
    [Countable M] [Infinite M] (horb : HasFinitelyManyOrbits L M) :
    IsOmegaCategorical L M :=
  isOmegaCategorical_of_finite_completeType (finite_completeType_of_hasFinitelyManyOrbits horb)


/-- The complete theory of a countably infinite oligomorphic structure is categorical in the
cardinal `ℵ₀`. -/
theorem HasFinitelyManyOrbits.categorical {L : Language.{u, v}} {M : Type w} [L.Structure M]
    [Countable M] [Infinite M] (horb : HasFinitelyManyOrbits L M) :
    Cardinal.aleph0.{w'}.Categorical (L.completeTheory M) := by
  intro N₁ N₂ h₁ h₂
  have : Countable N₁ := Cardinal.mk_le_aleph0_iff.1 h₁.le
  have : Countable N₂ := Cardinal.mk_le_aleph0_iff.1 h₂.le
  obtain ⟨e₁⟩ := horb.isOmegaCategorical.nonempty_equiv_univ N₁ N₁.is_model
  obtain ⟨e₂⟩ := horb.isOmegaCategorical.nonempty_equiv_univ N₂ N₂.is_model
  exact ⟨e₂.symm.comp e₁⟩

end OmegaCategoricity

end PaperLib.ModelTheory
