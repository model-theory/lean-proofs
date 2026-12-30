module

public import TauCeti.ModelTheory.QuantifierElimination
public import Formalized.Common.DividingLines
public import Formalized.Common.SimpleNSOP
public import Formalized.P0128.MixedLanguage
public import Formalized.P0128.SpacesForking
import TauCeti.ModelTheory.QuantifierElimination.Embeddings
import Formalized.P0128.Existence

/-!
# P0128: the theories of spaces with forms and functionals

Let `K` be a finite field, and let `T = P0128.mixedTheory K n m` be the theory of all vector spaces
`V ≠ 0` over `K` with `n` alternating bilinear forms and `m` linear functionals that satisfy (S). It
has one axiom in a finite language. This file shows that `T` is complete, countably categorical and
supersimple of SU-rank one, if `n ≥ 2`, or if `n = 1` and `m ≥ 1` (`P0128.properties_mixedTheory`).
If `K` has `p` elements for a prime `p`, and `m = 0`, then this is the theorem
`P0128.properties_theory` on spaces with forms, in another language. If `K` has two elements and
`n = m = 1`, then the models are the same spaces as in the example of the finite sets with the
parity of intersections, see `Formalized.P0128.Parity`.

In the other cases, `n = 0` or `n = 1` and `m = 0`, the axiom has finite models of different sizes,
for example the nondegenerate alternating forms on finite spaces of even dimension if `n = 1` and
`m = 0`. So the theory `T` is not complete then. The theory of the infinite spaces with (S) is
treated in `Formalized.P0128.Pseudofinite`, for all `n` and `m`. Finite spaces with (S) for these
cases are constructed there, too (`P0128.exists_finite_mixedForms`).

* `P0128.exists_mixedModel`: the theory has a countable model, for all `n` and `m`. It is a space
  with `n + 1` forms that satisfies (S), in which the last form is replaced by the functionals
  `x ↦ B(x, cⱼ)` for linearly independent vectors `c₁, …, cₘ`.
* `P0128.isSpaceTheory_mixedTheory`: two finite tuples in two models satisfy the same formulas if
  and only if they are isometric. So the results of `Formalized.P0128.Spaces` and
  `Formalized.P0128.SpacesForking` apply.
* `P0128.hasQuantifierElimination_mixedTheory`: the theory has quantifier elimination.
-/

@[expose] public section

namespace P0128

open FirstOrder Language Structure

universe u w

/-! ### Atomic formulas -/

section Atomic

variable {L : Language.{0, 0}} {V W A κ : Type*} [L.Structure V] [L.Structure W] [L.Structure A]

/-- Tuples that satisfy the same formulas satisfy the same atomic formulas. -/
theorem SameAtomic.of_sameType {v : κ → V} {w : κ → W} (h : L.SameType v w) : SameAtomic L v w :=
  ⟨fun s t => by simpa only [Formula.realize_equal] using h (s.equal t),
    fun R ts => by simpa only [Formula.realize_rel] using h (R.formula ts)⟩

/-- The images of a tuple of a common substructure satisfy the same atomic formulas. -/
theorem SameAtomic.of_embeddings (f : A ↪[L] V) (g : A ↪[L] W) (a : κ → A) :
    SameAtomic L (f ∘ a) (g ∘ a) := by
  refine ⟨fun s t => ?_, fun R ts => ?_⟩
  · simp only [HomClass.realize_term, f.injective.eq_iff, g.injective.eq_iff]
  · simp only [HomClass.realize_term]
    exact (f.map_rel R _).trans (g.map_rel R _).symm

end Atomic

variable {K : Type} [Field K] {n m : ℕ}

section Terms

variable {ι : Type*} [Fintype ι]

/-- In every space the value of the term `t` at a tuple `v` is `∑ c j • v j`. -/
private def IsCombination (t : (mixedLang K n m).Term ι) (c : ι → K) : Prop :=
  ∀ {V : Type w} [AddCommGroup V] [Module K V] [(mixedLang K n m).Structure V]
    {F : MixedForms K (Fin n) (Fin m) V}, RepresentsMixed F → ∀ v : ι → V,
      t.realize v = ∑ j, c j • v j

private theorem exists_coeff (t : (mixedLang K n m).Term ι) : ∃ c, IsCombination.{w} t c := by
  classical
  induction t with
  | var j => exact ⟨Pi.single j 1, fun _ v => by simp [Pi.single_apply]⟩
  | func f ts ih =>
    match f, ts, ih with
    | .zero, ts, ih => exact ⟨0, fun hF v => (hF.funMap_zero _).trans (by simp)⟩
    | .add, ts, ih =>
      choose c hc using ih
      exact ⟨c 0 + c 1, fun hF v => (hF.funMap_add _).trans (by
        simp [hc _ hF, add_smul, Finset.sum_add_distrib])⟩
    | .smul d, ts, ih =>
      obtain ⟨c, hc⟩ := ih 0
      exact ⟨d • c, fun hF v => (hF.funMap_smul _ _).trans (by
        simp [hc hF, mul_smul, Finset.smul_sum])⟩

private theorem exists_term (c : ι → K) :
    ∃ t : (mixedLang K n m).Term ι, IsCombination.{w} t c := by
  classical
  let S : Submodule K (ι → K) :=
    { carrier := {c | ∃ t : (mixedLang K n m).Term ι, IsCombination.{w} t c}
      zero_mem' := ⟨0, fun hF v => by simp [hF.realize_zero]⟩
      add_mem' := by
        rintro c d ⟨s, hs⟩ ⟨t, ht⟩
        exact ⟨s + t, fun hF v => by
          simp [hF.realize_add, hs hF, ht hF, add_smul, Finset.sum_add_distrib]⟩
      smul_mem' := by
        rintro d c ⟨t, ht⟩
        exact ⟨d • t, fun hF v => by simp [hF.realize_smul, ht hF, mul_smul, Finset.smul_sum]⟩ }
  change c ∈ S
  rw [← Finset.univ_sum_single c]
  refine S.sum_mem fun j _ => ?_
  rw [show Pi.single j (c j) = c j • (Pi.single j 1 : ι → K) by simp [← Pi.single_smul] ]
  exact S.smul_mem _ ⟨.var j, fun _ v => by simp [Pi.single_apply]⟩

/-- Two tuples satisfy the same atomic formulas if and only if they are isometric. -/
theorem sameAtomic_iff_mixedIsometric {V W : Type w} [AddCommGroup V] [Module K V]
    [(mixedLang K n m).Structure V] [AddCommGroup W] [Module K W]
    [(mixedLang K n m).Structure W] {F : MixedForms K (Fin n) (Fin m) V}
    {H : MixedForms K (Fin n) (Fin m) W} (hF : RepresentsMixed F) (hH : RepresentsMixed H)
    {v : ι → V} {w : ι → W} : SameAtomic (mixedLang K n m) v w ↔ MixedIsometric F H v w := by
  refine ⟨fun h => ⟨⟨fun c => ?_, fun i j k => ?_⟩, fun j k => ?_⟩, fun h =>
    ⟨fun s t => ?_, fun {l} r ts => ?_⟩⟩
  · obtain ⟨t, ht⟩ := exists_term.{w} (n := n) (m := m) c
    have := h.equal t 0
    rwa [ht hF, ht hH, hF.realize_zero, hH.realize_zero] at this
  · exact (hF.relMap_form _ _ _).1 ((h.rel (l := 2) (MixedRel.form i (H.B i (w j) (w k)))
      ![.var j, .var k]).2 ((hH.relMap_form _ _ _).2 rfl))
  · exact (hF.relMap_func _ _ _).1 ((h.rel (l := 1) (MixedRel.func j (H.f j (w k)))
      ![.var k]).2 ((hH.relMap_func _ _ _).2 rfl))
  · obtain ⟨c, hc⟩ := exists_coeff.{w} s
    obtain ⟨d, hd⟩ := exists_coeff.{w} t
    rw [hc hF, hc hH, hd hF, hd hH]
    exact h.sum_eq_sum_iff c d
  · choose c hc using fun i => exists_coeff.{w} (ts i)
    match l, r, ts, c, hc with
    | _, .form i e, ts, c, hc =>
      refine (hF.relMap_form i e _).trans (Iff.trans ?_ (hH.relMap_form i e _).symm)
      rw [hc _ hF, hc _ hF, hc _ hH, hc _ hH, h.form_sum]
    | _, .func j e, ts, c, hc =>
      refine (hF.relMap_func j e _).trans (Iff.trans ?_ (hH.relMap_func j e _).symm)
      rw [hc _ hF, hc _ hH, h.func_sum]

end Terms

/-! ### The properties of the theory -/

/-- **There are no finite spaces** with (S), except for the space `0`, if there are at least two
forms, or one form and a functional. -/
theorem MixedForms.Separates.infinite_of_le {V : Type*} [AddCommGroup V] [Module K V]
    [Nontrivial V] {F : MixedForms K (Fin n) (Fin m) V} (hF : F.Separates)
    (h : 2 ≤ n ∨ n = 1 ∧ 1 ≤ m) : Infinite V := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain rfl | hm := Nat.eq_zero_or_pos m
  · have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 (by omega)
    refine Forms.Separates.infinite (F := F.toForms) fun a ha => ?_
    simpa using hF a 0 (.inl ha)
  · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    exact hF.infinite

variable [Finite K]

/-- **The theory is a theory of spaces**: its models are infinite spaces with (S), and two finite
tuples in two models satisfy the same formulas if and only if they are isometric. -/
theorem isSpaceTheory_mixedTheory (h : 2 ≤ n ∨ n = 1 ∧ 1 ≤ m) :
    IsSpaceTheory.{w} (K := K) (I := Fin n) (J := Fin m) (mixedTheory K n m)
      fun V _ _ _ F => RepresentsMixed F ∧ F.Separates ∧ Infinite V where
  exists_space M _ _ hM := by
    obtain ⟨_, _, F, hF, _, hS⟩ := model_mixedTheory_iff.1 hM
    exact ⟨_, _, F, hF, hS, hS.infinite_of_le h⟩
  separates hF := hF.2.1
  infinite hF := hF.2.2
  sameType_iff := by
    rintro V W _ _ _ _ _ _ F H ⟨hF, hF', _⟩ ⟨hH, hH', _⟩ ι _ v w
    exact ⟨fun h => (sameAtomic_iff_mixedIsometric hF hH).1 (.of_sameType h),
      fun h => h.sameType hF' hH' (sameAtomic_iff_mixedIsometric hF hH).2⟩

/-- The theory has **quantifier elimination**. -/
theorem hasQuantifierElimination_mixedTheory (h : 2 ≤ n ∨ n = 1 ∧ 1 ≤ m) :
    Theory.HasQuantifierElimination.{0} (mixedTheory K n m) := by
  refine (Theory.hasQuantifierElimination_iff_finite_isQFEquivalent _).2 fun {α} _ φ =>
    (Theory.isQFEquivalent_iff_realize_iff_of_embeddings φ).2 fun {M N A} _ _ _ hM hN _ _ f g a =>
      ?_
  have hT := isSpaceTheory_mixedTheory.{0} (K := K) h
  obtain ⟨_, _, F, hF⟩ := hT.exists_space M hM
  obtain ⟨_, _, H, hH⟩ := hT.exists_space N hN
  have := Fintype.ofFinite α
  exact (hT.sameType_iff hF hH).2
    ((sameAtomic_iff_mixedIsometric hF.1 hH.1).1 (.of_embeddings f g a)) φ

/-- **The theory has a countable model**, for all `n` and `m`. Take a space with `n + 1` forms that
satisfies (S) and linearly independent vectors `c₁, …, cₘ` of it, and replace the last form `B` by
the functionals `x ↦ B(x, cⱼ)`. -/
theorem exists_mixedModel (K : Type) [Field K] [Finite K] (n m : ℕ) :
    ∃ (M : Type) (_ : (mixedLang K n m).Structure M), Countable M ∧ M ⊨ mixedTheory K n m := by
  classical
  obtain ⟨W, _, _, H, g, hH, _, hW, hg, -⟩ := Forms.exists_extension (K := K)
    (I := Option (Fin n)) (V := Fin m → K) ⟨fun _ => 0, fun _ _ => rfl⟩
  let F : MixedForms K (Fin n) (Fin m) W :=
    ⟨⟨fun i => H.B (some i), fun i => H.alt (some i)⟩, fun j => (H.B none).flip (g (Pi.single j 1))⟩
  have hF : F.Separates := fun a l hal => by
    have hl : ∑ j, l j • g (Pi.single j 1) = g l := by
      simp only [← map_smul, ← map_sum, ← Pi.single_smul, smul_eq_mul, mul_one,
        Finset.univ_sum_single]
    obtain ⟨x, hx⟩ := hH (fun s => s.elim (g l) a) fun h0 => by
      refine hal.elim (fun ha => ha (funext fun i => congrFun h0 (some i))) fun hl => hl ?_
      exact hg ((congrFun h0 none).trans (map_zero g).symm)
    refine ⟨x, ?_⟩
    rw [Fintype.sum_option, add_comm] at hx
    simpa [F, ← hl] using hx
  exact ⟨W, mixedStructure F, hW inferInstance inferInstance, model_mixedStructure hF⟩

/-- The formula `B₁(x, y) = 1` has the **independence property**, because the values of `B₁` at
linearly independent vectors can be prescribed. -/
theorem not_isNIP_mixedTheory (h : 2 ≤ n ∨ n = 1 ∧ 1 ≤ m) : ¬ (mixedTheory K n m).IsNIP := by
  classical
  obtain ⟨M, _, -, hM⟩ := exists_mixedModel K n m
  obtain ⟨_, _, F, hF, _, hS⟩ := model_mixedTheory_iff.1 hM
  have := hS.infinite_of_le h
  refine fun hN => hN 1 1 (Relations.formula₂ (L := mixedLang K n m)
    (MixedRel.form ⟨0, by omega⟩ 1) (.var (.inl 0)) (.var (.inr 0))) fun k => ?_
  have hrank : Cardinal.aleph0 ≤ Module.rank K M := not_lt.1 fun hlt => by
    have := Module.rank_lt_aleph0_iff.1 hlt
    exact not_finite_iff_infinite.2 ‹Infinite M› (Module.finite_of_finite K)
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_rank
    ((Cardinal.natCast_lt_aleph0 (n := k)).le.trans hrank)
  refine ⟨M, inferInstance, ⟨0⟩, hM, fun j _ => v j, fun S => ?_⟩
  obtain ⟨x, hx, -⟩ := hS.exists_values v (fun _ j => if j ∈ S then 1 else 0) 0 fun i c hc => by
    simp [Fintype.linearIndependent_iff.1 hv c hc]
  refine ⟨fun _ => x, fun j => Formula.realize_rel₂.trans ((hF.relMap_form _ _ _).trans ?_)⟩
  refine Iff.trans (Eq.congr_left (hx _ j)) ?_
  split_ifs with hj <;> simp [hj]

/-- **Theorem.** Let `K` be a finite field, and let `n ≥ 2`, or `n = 1` and `m ≥ 1`. The theory of
all vector spaces `V ≠ 0` over `K` with `n` alternating bilinear forms and `m` linear functionals
that satisfy (S) has one axiom in a finite language, and it has the following properties.

1. It is complete and countably categorical, it has a countable model, all its models are infinite,
   and it has quantifier elimination.
2. It is supersimple, and it does not have the strict order property. The type of a single element
   `a` over a set `C` has SU-rank at most `1`, and it has SU-rank `0` if and only if `a` is
   algebraic over `C`. The theory is one-based: for all sets `A` and `B` in a model, the type of a
   finite tuple from `acl A` over `acl B` does not fork over `acl A ∩ acl B`. (In the usual
   definition the intersection of the algebraic closures in `M^eq` takes the place of
   `acl A ∩ acl B`. This statement is stronger.)
3. It has the independence property, and it is not stable. -/
theorem properties_mixedTheory (K : Type) [Field K] [Finite K] (n m : ℕ)
    (h : 2 ≤ n ∨ n = 1 ∧ 1 ≤ m) :
    Finite (mixedLang K n m).Symbols ∧ mixedTheory K n m = {mixedAxiom K n m} ∧
    -- 1.
    (mixedTheory K n m).IsComplete ∧ Cardinal.aleph0.{0}.Categorical (mixedTheory K n m) ∧
    (∃ (M : Type) (_ : (mixedLang K n m).Structure M), Countable M ∧ M ⊨ mixedTheory K n m) ∧
    (∀ (M : Type u) [(mixedLang K n m).Structure M], M ⊨ mixedTheory K n m → Infinite M) ∧
    Theory.HasQuantifierElimination.{0} (mixedTheory K n m) ∧
    -- 2.
    (mixedTheory K n m).IsSupersimple ∧ (mixedTheory K n m).IsNSOP ∧
    (∀ (M : Type) [(mixedLang K n m).Structure M], M ⊨ mixedTheory K n m → ∀ (a : M) (C : Set M),
      ¬ (mixedLang K n m).SURankGE 2 (fun _ : Fin 1 => a) C ∧
        ((mixedLang K n m).SURankGE 1 (fun _ : Fin 1 => a) C ↔ a ∉ (mixedLang K n m).acl M C)) ∧
    (∀ (M : Type) [(mixedLang K n m).Structure M], M ⊨ mixedTheory K n m → ∀ (A B : Set M) (k : ℕ)
      (a : Fin k → M), (∀ i, a i ∈ (mixedLang K n m).acl M A) → ¬ (mixedLang K n m).TypeForks a
        ((mixedLang K n m).acl M B) ((mixedLang K n m).acl M A ∩ (mixedLang K n m).acl M B)) ∧
    -- 3.
    ¬ (mixedTheory K n m).IsNIP ∧ ¬ (mixedTheory K n m).IsStable := by
  have hT := isSpaceTheory_mixedTheory.{0} (K := K) h
  have hne {M : Type u} [(mixedLang K n m).Structure M] (hM : M ⊨ mixedTheory K n m) :
      Infinite M := by
    obtain ⟨_, _, F, -, _, hS⟩ := model_mixedTheory_iff.1 hM
    exact hS.infinite_of_le h
  have hne' {M : Type} [(mixedLang K n m).Structure M] (hM : M ⊨ mixedTheory K n m) :
      Nonempty M := by
    obtain ⟨_, -⟩ := model_mixedTheory_iff.1 hM
    exact ⟨0⟩
  refine ⟨inferInstance, rfl, hT.isComplete ?_, hT.categorical, exists_mixedModel K n m,
    fun M _ => hne, hasQuantifierElimination_mixedTheory h, hT.isSupersimple, hT.isSimple.isNSOP,
    fun M _ hM a C => ?_, fun M _ hM A B k a ha => ?_, not_isNIP_mixedTheory h,
    fun hN => not_isNIP_mixedTheory h hN.isNIP⟩
  · obtain ⟨M, _, -, hM⟩ := exists_mixedModel K n m
    have := hne' hM
    exact Theory.Model.isSatisfiable M
  · have := hne' hM
    exact ⟨hT.not_suRankGE_two hM _ C, hT.suRankGE_one_iff hM a C⟩
  · have := hne' hM
    exact hT.not_typeForks_inter hM A B a ha

end P0128
