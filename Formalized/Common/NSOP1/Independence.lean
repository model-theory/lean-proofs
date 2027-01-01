module

public import Formalized.Common.NSOP1.Entries
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Independence relations that are given by small formulas

Three independence relations are used in the theory of NSOP₁ theories: being finitely satisfiable in
a model, nonforking, and Kim-independence. All of them are defined in the same way. For each set `C`
some formulas `φ(x; b)` with parameters are considered as small over `C`, and `A` is independent
from `B` over `C` if no formula with parameters from `C ∪ B` that is true for a finite tuple from
`A` is small over `C`. In this file we prove what follows from this form alone.

* `FirstOrder.Language.SmallnessNotion`: such a notion of smallness.
* `FirstOrder.Language.IndepOf`: the independence relation that belongs to it.
* `FirstOrder.Language.IndepOf.iUnion_left`, `FirstOrder.Language.IndepOf.entries_left` and their
  versions for the right side: independence from the union of a chain and from the entries of a
  family of tuples only has to be shown for its members and for finitely many of the tuples.
* `FirstOrder.Language.SmallnessNotion.IsInvariant`: the notion is invariant under automorphisms.
  Then the independence relation is invariant as well (`FirstOrder.Language.IndepOf.image`).
* `FirstOrder.Language.SmallnessNotion.IsIdealAt`: a formula that implies a finite disjunction of
  small formulas is small.
* `FirstOrder.Language.IndepOf.exists_fixes`: under this condition we have **extension**. If `A` is
  independent from `B` over `C`, and `B'` is another small set, then `A` has a copy over `C ∪ B`
  that is independent from `B ∪ B'` over `C`.
* `FirstOrder.Language.SmallnessNotion.IsIdealAt.exists_forall_realize`: the compactness argument
  behind this. Two other consequences are
  `FirstOrder.Language.SmallnessNotion.IsIdealAt.exists_fixes` and
  `FirstOrder.Language.SmallnessNotion.IsIdealAt.exists_realize`.
-/

@[expose] public section

universe u v w u₁

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄]

variable (L 𝕄) in
/-- A **notion of smallness**: for each set `C`, each formula `φ(x; y)` in finitely many variables
and each tuple `b` it is said whether `φ(x; b)` is small over `C`. -/
abbrev SmallnessNotion : Type (max u v w) :=
  Set 𝕄 → ∀ ⦃n m : ℕ⦄, L.Formula (Fin n ⊕ Fin m) → (Fin m → 𝕄) → Prop

variable {J : SmallnessNotion L 𝕄} {A A' B B' C : Set 𝕄}

variable (J) in
/-- The set `A` is **independent** from `B` over `C` with respect to the notion of smallness `J`: no
formula `φ(x; b)` with parameters `b` from `C ∪ B` that is true for a tuple from `A` is small over
`C`. -/
def IndepOf (C A B : Set 𝕄) : Prop :=
  ∀ ⦃n m : ℕ⦄ (φ : L.Formula (Fin n ⊕ Fin m)) (a : Fin n → 𝕄) (b : Fin m → 𝕄),
    (∀ i, a i ∈ A) → (∀ i, b i ∈ C ∪ B) → φ.Realize (Sum.elim a b) → ¬ J C φ b

namespace SmallnessNotion

variable (J) in
/-- The notion of smallness is invariant under automorphisms. -/
def IsInvariant : Prop :=
  ∀ (σ : 𝕄 ≃[L] 𝕄) (C : Set 𝕄) ⦃n m : ℕ⦄ (φ : L.Formula (Fin n ⊕ Fin m)) (b : Fin m → 𝕄),
    J C φ b → J (σ '' C) φ (σ ∘ b)

theorem IsInvariant.iff (hJ : J.IsInvariant) (σ : 𝕄 ≃[L] 𝕄) {n m : ℕ}
    {φ : L.Formula (Fin n ⊕ Fin m)} {b : Fin m → 𝕄} : J (σ '' C) φ (σ ∘ b) ↔ J C φ b := by
  refine ⟨fun h => ?_, hJ σ C φ b⟩
  have := hJ σ.symm _ φ _ h
  rwa [Equiv.symm_image_image, Equiv.symm_comp_comp] at this

/-- Whether `φ(x; b)` is small over `C` depends only on the type of `b` over `C`. -/
theorem IsInvariant.iff_of_conjOver (hJ : J.IsInvariant) {n m : ℕ}
    {φ : L.Formula (Fin n ⊕ Fin m)} {b b' : Fin m → 𝕄} (h : L.ConjOver C b b') :
    J C φ b' ↔ J C φ b := by
  obtain ⟨σ, hσ, rfl⟩ := h
  have := hJ.iff σ (C := C) (φ := φ) (b := b)
  rwa [hσ.image_eq] at this

variable (J) in
/-- The formulas that are small over `C` form an **ideal**: if `φ(x; b)` implies a disjunction of
finitely many formulas that are small over `C`, then it is small over `C`. The variables of the
formulas of the disjunction are among those of `φ`, but they need not be the same. -/
def IsIdealAt (C : Set 𝕄) : Prop :=
  ∀ ⦃n m : ℕ⦄ (φ : L.Formula (Fin n ⊕ Fin m)) (b : Fin m → 𝕄) (r : ℕ) (N K : Fin r → ℕ)
    (ψ : ∀ l, L.Formula (Fin (N l) ⊕ Fin (K l))) (f : ∀ l, Fin (N l) → Fin n)
    (d : ∀ l, Fin (K l) → 𝕄), (∀ l, J C (ψ l) (d l)) →
    (∀ a : Fin n → 𝕄, φ.Realize (Sum.elim a b) → ∃ l, (ψ l).Realize (Sum.elim (a ∘ f l) (d l))) →
    J C φ b

end SmallnessNotion

namespace IndepOf

/-! ### Monotonicity and finite character -/

theorem mono (h : IndepOf J C A B) (hA : A' ⊆ A) (hB : B' ⊆ C ∪ B) : IndepOf J C A' B' :=
  fun _ _ φ a b ha hb => h φ a b (fun i => hA (ha i)) fun i =>
    (hb i).elim (fun h => .inl h) fun h => hB h

theorem mono_left (h : IndepOf J C A B) (hA : A' ⊆ A) : IndepOf J C A' B :=
  h.mono hA subset_union_right

theorem mono_right (h : IndepOf J C A B) (hB : B' ⊆ B) : IndepOf J C A B' :=
  h.mono Subset.rfl (hB.trans subset_union_right)

/-- The base may be added on the right side. -/
theorem union_base (h : IndepOf J C A B) : IndepOf J C A (C ∪ B) := h.mono Subset.rfl Subset.rfl

/-- The relation has **finite character** on the left side. -/
theorem of_forall_finite_left (h : ∀ A₀ ⊆ A, A₀.Finite → IndepOf J C A₀ B) : IndepOf J C A B :=
  fun _ _ φ a b ha hb => h (range a) (range_subset_iff.2 ha) (Set.finite_range a) φ a b
    (fun i => mem_range_self i) hb

/-- The relation has **finite character** on the right side. -/
theorem of_forall_finite_right (h : ∀ B₀ ⊆ B, B₀.Finite → IndepOf J C A B₀) : IndepOf J C A B :=
  fun _ _ φ a b ha hb => h (range b ∩ B) inter_subset_right ((Set.finite_range b).inter_of_left B)
    φ a b ha fun i => (hb i).imp id fun hi => ⟨mem_range_self i, hi⟩

/-- Independence of the entries of a family can be tested on finite subfamilies. -/
theorem entries_left {I γ : Type*} {a : I → γ → 𝕄} {s : Set I}
    (h : ∀ t ⊆ s, t.Finite → IndepOf J C (entries a t) B) : IndepOf J C (entries a s) B :=
  .of_forall_finite_left fun _ hX hfin =>
    have ⟨t, hts, ht, hXt⟩ := exists_finite_subset_entries hX hfin
    (h t hts ht).mono_left hXt

/-- Independence from the entries of a family can be tested on finite subfamilies. -/
theorem entries_right {I γ : Type*} {b : I → γ → 𝕄} {s : Set I}
    (h : ∀ t ⊆ s, t.Finite → IndepOf J C A (entries b t)) : IndepOf J C A (entries b s) :=
  .of_forall_finite_right fun _ hX hfin =>
    have ⟨t, hts, ht, hXt⟩ := exists_finite_subset_entries hX hfin
    (h t hts ht).mono_right hXt

theorem iUnion_left {ι : Type*} [Nonempty ι] {A : ι → Set 𝕄} (hA : Directed (· ⊆ ·) A)
    (h : ∀ i, IndepOf J C (A i) B) : IndepOf J C (⋃ i, A i) B :=
  of_forall_finite_left fun A₀ hA₀ hfin => by
    obtain ⟨i, hi⟩ := hA.exists_mem_subset_of_finset_subset_biUnion (s := hfin.toFinset)
      (by simpa using hA₀)
    exact (h i).mono_left (by simpa using hi)

theorem iUnion_right {ι : Type*} [Nonempty ι] {B : ι → Set 𝕄} (hB : Directed (· ⊆ ·) B)
    (h : ∀ i, IndepOf J C A (B i)) : IndepOf J C A (⋃ i, B i) :=
  of_forall_finite_right fun B₀ hB₀ hfin => by
    obtain ⟨i, hi⟩ := hB.exists_mem_subset_of_finset_subset_biUnion (s := hfin.toFinset)
      (by simpa using hB₀)
    exact (h i).mono_right (by simpa using hi)

/-! ### Invariance -/

theorem image (hJ : J.IsInvariant) (h : IndepOf J C A B) (σ : 𝕄 ≃[L] 𝕄) :
    IndepOf J (σ '' C) (σ '' A) (σ '' B) := by
  intro n m φ a b ha hb hφ hsmall
  rw [← image_union] at hb
  choose a' ha' haa' using ha
  choose b' hb' hbb' using hb
  obtain rfl : σ ∘ a' = a := funext haa'
  obtain rfl : σ ∘ b' = b := funext hbb'
  rw [hJ.iff] at hsmall
  refine h φ a' b' ha' hb' ?_ hsmall
  rwa [← Sum.comp_elim, ← (σ.sameType _ φ)] at hφ

theorem image_iff (hJ : J.IsInvariant) (σ : 𝕄 ≃[L] 𝕄) :
    IndepOf J (σ '' C) (σ '' A) (σ '' B) ↔ IndepOf J C A B :=
  ⟨fun h => by simpa using h.image hJ σ.symm, fun h => h.image hJ σ⟩

/-- An automorphism that fixes the base. -/
theorem image_of_fixes (hJ : J.IsInvariant) (h : IndepOf J C A B) {σ : 𝕄 ≃[L] 𝕄}
    (hσ : σ.Fixes C) : IndepOf J C (σ '' A) (σ '' B) := by
  simpa only [hσ.image_eq] using h.image hJ σ

/-- An automorphism that fixes the base and the right side. -/
theorem image_left (hJ : J.IsInvariant) (h : IndepOf J C A B) {σ : 𝕄 ≃[L] 𝕄}
    (hσ : σ.Fixes (C ∪ B)) : IndepOf J C (σ '' A) B := by
  simpa only [hσ.image_eq_of_subset subset_union_right] using
    h.image_of_fixes hJ (hσ.mono subset_union_left)

/-- An automorphism that fixes the base and the left side. -/
theorem image_right (hJ : J.IsInvariant) (h : IndepOf J C A B) {σ : 𝕄 ≃[L] 𝕄}
    (hσ : σ.Fixes (C ∪ A)) : IndepOf J C A (σ '' B) := by
  simpa only [hσ.image_eq_of_subset subset_union_right] using
    h.image_of_fixes hJ (hσ.mono subset_union_left)

end IndepOf

/-! ### Extension -/

namespace SmallnessNotion

/-- In the definition of an ideal, the disjunction may be indexed by any finite type. -/
theorem IsIdealAt.of_finite (hJ : J.IsIdealAt C) {n m : ℕ} (φ : L.Formula (Fin n ⊕ Fin m))
    (b : Fin m → 𝕄) {R : Type*} [Finite R] {N K : R → ℕ}
    (ψ : ∀ l, L.Formula (Fin (N l) ⊕ Fin (K l))) (f : ∀ l, Fin (N l) → Fin n)
    (d : ∀ l, Fin (K l) → 𝕄) (hψ : ∀ l, J C (ψ l) (d l))
    (h : ∀ a : Fin n → 𝕄, φ.Realize (Sum.elim a b) →
      ∃ l, (ψ l).Realize (Sum.elim (a ∘ f l) (d l))) : J C φ b := by
  obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin R
  refine hJ φ b r _ _ (fun l => ψ (e.symm l)) (fun l => f (e.symm l)) (fun l => d (e.symm l))
    (fun l => hψ _) fun a ha => ?_
  obtain ⟨l, hl⟩ := h a ha
  exact ⟨e l, by rwa [e.symm_apply_apply]⟩

/-- A formula `φ(x; b)` with parameters from `P` that is small over `C`. Its variables are chosen
from the family `ι` of variables by the map `f`. This is only used in the next proof. -/
private structure SmallFormula (J : SmallnessNotion L 𝕄) (C P : Set 𝕄) (ι : Type u₁) where
  {n m : ℕ}
  φ : L.Formula (Fin n ⊕ Fin m)
  f : Fin n → ι
  b : Fin m → 𝕄
  mem (i : Fin m) : b i ∈ P
  small : J C φ b

variable {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ] [SmallerThan κ C]
  {D : Set 𝕄} [SmallerThan κ D]

/-- **Compactness.** Suppose that the formulas that are small over `C` form an ideal. Let `Φ` be a
set of formulas with parameters from the small set `D` in a small family of variables. If no formula
`φ(x; b)` with parameters from `D` that follows from finitely many members of `Φ` is small over `C`,
then some family `x` satisfies all members of `Φ` and is independent over `C` from `D` and any given
small set. -/
theorem IsIdealAt.exists_forall_realize (hJ : J.IsIdealAt C) {ι : Type u₁} [SmallerThan κ ι]
    (Φ : Set (L.Formula (D ⊕ ι)))
    (h : ∀ s : Finset (L.Formula (D ⊕ ι)), ↑s ⊆ Φ → ∀ ⦃n m : ℕ⦄ (φ : L.Formula (Fin n ⊕ Fin m))
      (f : Fin n → ι) (b : Fin m → 𝕄), (∀ i, b i ∈ D) →
        (∀ x : ι → 𝕄, (∀ χ ∈ s, χ.Realize (Sum.elim (↑) x)) → φ.Realize (Sum.elim (x ∘ f) b)) →
          ¬ J C φ b) (B : Set 𝕄) [SmallerThan κ B] :
    ∃ x : ι → 𝕄, (∀ χ ∈ Φ, χ.Realize (Sum.elim (↑) x)) ∧ IndepOf J C (range x) (D ∪ B) := by
  classical
  obtain hι | ⟨⟨x₀⟩⟩ := isEmpty_or_nonempty (ι → 𝕄)
  · -- if there is no family `x` at all, then each formula in one variable is small
    obtain ⟨⟨i⟩, h𝕄⟩ := isEmpty_fun.1 hι
    exact (h ∅ (by simp) (⊤ : L.Formula (Fin 1 ⊕ Fin 0)) (fun _ => i) Fin.elim0 (fun l => l.elim0)
      (fun x => hι.elim x) (hJ.of_finite (R := Empty) (N := Empty.elim) (K := Empty.elim) _ _
        (fun l => l.elim) (fun l => l.elim) (fun l => l.elim) (fun l => l.elim)
          fun a => h𝕄.elim (a 0))).elim
  let P : Set 𝕄 := C ∪ (D ∪ B)
  -- the family `x` has to lie in the following sets
  let X : Φ ⊕ SmallFormula J C P ι → Set (ι → 𝕄) :=
    Sum.elim (fun χ => {x | χ.1.Realize (Sum.elim (↑) x)})
      fun q => {x | q.φ.Realize (Sum.elim (x ∘ q.f) q.b)}ᶜ
  have hX (i : Φ ⊕ SmallFormula J C P ι) : P.Definable L (X i) := by
    rcases i with χ | q
    · exact (definable_iff_exists_formula_sum.2 ⟨χ.1, rfl⟩ : D.Definable L _).mono
        (subset_union_left.trans subset_union_right)
    · refine Definable.compl (definable_iff_exists_formula_sum.2
        ⟨q.φ.relabel (Sum.elim (Sum.inr ∘ q.f) fun i => Sum.inl ⟨q.b i, q.mem i⟩), ?_⟩)
      simp only [Formula.realize_relabel, Sum.comp_elim]
      rfl
  obtain ⟨x, hx⟩ := (BigMonster.isSaturated (L := L) (𝕄 := 𝕄)).iInter_nonempty
    RegularUncountable.aleph0_lt.le (SmallerThan.mk_lt κ P) (SmallerThan.lift_mk_lt κ ι) hX
    fun s => by
      by_contra H
      -- the conjunction of the members of `Φ` that occur in `s`
      obtain ⟨m, k, c, g, θ, -, -, hθ⟩ := (Formula.iInf fun χ : s.toLeft => χ.1.1).exists_fin_sum
      -- the tuple `e` contains all variables that occur
      obtain ⟨n, e, he, hF⟩ := ((finite_range g).union
        (finite_iUnion fun q : s.toRight => finite_range q.1.f)).fin_param
      choose p hp using fun i => show g i ∈ range e from hF ▸ .inl (mem_range_self i)
      choose p' hp' using fun (q : s.toRight) i => show q.1.f i ∈ range e from
        hF ▸ .inr (mem_iUnion.2 ⟨q, mem_range_self i⟩)
      let φ : L.Formula (Fin n ⊕ Fin m) := θ.relabel (Sum.elim Sum.inr (Sum.inl ∘ p))
      have hφ (x : ι → 𝕄) : φ.Realize (Sum.elim (x ∘ e) fun i => c i) ↔
          ∀ χ : s.toLeft, χ.1.1.Realize (Sum.elim (↑) x) := by
        rw [← Formula.realize_iInf, hθ 𝕄, Formula.realize_relabel, Sum.comp_elim,
          ← Function.comp_assoc, Sum.elim_comp_inr, Sum.elim_comp_inl, Function.comp_assoc,
          show e ∘ p = g from funext hp]
        exact Iff.rfl
      -- it follows from finitely many members of `Φ` and implies a disjunction of small formulas
      refine h (s.toLeft.image (↑)) (by simp) φ e (fun i => c i) (fun i => (c i).2)
        (fun x hx => (hφ x).2 fun χ => hx _ (Finset.mem_image_of_mem _ χ.2))
        (hJ.of_finite φ _ (fun q : s.toRight => q.1.φ) p' (fun q => q.1.b) (fun q => q.1.small)
          fun a ha => ?_)
      by_contra! Ha
      let x : ι → 𝕄 := Function.extend e a x₀
      have hxe : x ∘ e = a := funext fun i => he.extend_apply a _ i
      rw [← hxe] at ha Ha
      refine H ⟨x, mem_iInter₂.2 fun i hi => ?_⟩
      rcases i with χ | q
      · exact (hφ x).1 ha ⟨χ, Finset.mem_toLeft.2 hi⟩
      · have hq := Finset.mem_toRight.2 hi
        have := Ha ⟨q, hq⟩
        rwa [Function.comp_assoc, show e ∘ p' ⟨q, hq⟩ = q.f from funext (hp' ⟨q, hq⟩)] at this
  refine ⟨x, fun χ hχ => mem_iInter.1 hx (.inl ⟨χ, hχ⟩), fun n m φ a b ha hb hφ hsmall => ?_⟩
  choose f hf using ha
  obtain rfl : x ∘ f = a := funext hf
  exact mem_iInter.1 hx (.inr ⟨φ, f, b, hb, hsmall⟩) hφ

end SmallnessNotion

/-- **Extension**, in a more general form. Suppose that the formulas that are small over `C` form an
ideal, and that no formula with parameters from the small set `D` that is true for a tuple from `A`
is small over `C`. Then some automorphism over `D` maps `A` to a set that is independent over `C`
from `D` and any given small set. -/
theorem SmallnessNotion.IsIdealAt.exists_fixes {κ : Cardinal.{w}} [BigMonster L κ 𝕄]
    [RegularUncountable κ] [SmallerThan κ A] [SmallerThan κ C] (hJ : J.IsIdealAt C) {D : Set 𝕄}
    [SmallerThan κ D] (h : ∀ ⦃n m : ℕ⦄ (φ : L.Formula (Fin n ⊕ Fin m)) (a : Fin n → 𝕄)
      (b : Fin m → 𝕄), (∀ i, a i ∈ A) → (∀ i, b i ∈ D) → φ.Realize (Sum.elim a b) → ¬ J C φ b)
    (B : Set 𝕄) [SmallerThan κ B] :
    ∃ σ : 𝕄 ≃[L] 𝕄, σ.Fixes D ∧ IndepOf J C (σ '' A) (D ∪ B) := by
  -- we realize the type of `A` over `D`
  obtain ⟨x, hx, hi⟩ := hJ.exists_forall_realize
    {χ : L.Formula (D ⊕ A) | χ.Realize (Sum.elim ((↑) : D → 𝕄) ((↑) : A → 𝕄))}
    (fun s hs n m φ f b hb hφ => h φ (fun i => f i) b (fun i => (f i).2) hb
      (hφ (↑) fun χ hχ => hs hχ)) B
  have hAx := (SameType.of_forall_imp hx).comp (Sum.swap : A ⊕ D → D ⊕ A)
  rw [Sum.elim_swap, Sum.elim_swap] at hAx
  obtain ⟨σ, hσ, rfl⟩ : L.ConjOver D ((↑) : A → 𝕄) x := conjOver_iff_sameTypeOver.2 hAx
  rw [range_comp, Subtype.range_coe] at hi
  exact ⟨σ, hσ, hi⟩

/-- **Extension.** Suppose that the formulas that are small over `C` form an ideal. If `A` is
independent from `B` over `C` and `B'` is a further small set, then some automorphism over `C ∪ B`
maps `A` to a set that is independent from `B ∪ B'` over `C`. -/
theorem IndepOf.exists_fixes {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ]
    [SmallerThan κ A] [SmallerThan κ B] [SmallerThan κ C] (hJ : J.IsIdealAt C)
    (h : IndepOf J C A B) (B' : Set 𝕄) [SmallerThan κ B'] :
    ∃ σ : 𝕄 ≃[L] 𝕄, σ.Fixes (C ∪ B) ∧ IndepOf J C (σ '' A) (B ∪ B') := by
  obtain ⟨σ, hσ, hi⟩ := hJ.exists_fixes h B'
  exact ⟨σ, hσ, hi.mono_right (by rw [union_assoc]; exact subset_union_right)⟩

/-- Suppose that the formulas that are small over `C` form an ideal. A formula `φ(x; b)` that is not
small over `C` has a solution that is independent from `b` and any given small set over `C`. -/
theorem SmallnessNotion.IsIdealAt.exists_realize {κ : Cardinal.{w}} [BigMonster L κ 𝕄]
    [RegularUncountable κ] [SmallerThan κ C] (hJ : J.IsIdealAt C) {n m : ℕ}
    {φ : L.Formula (Fin n ⊕ Fin m)} {b : Fin m → 𝕄} (h : ¬ J C φ b) (B : Set 𝕄) [SmallerThan κ B] :
    ∃ a : Fin n → 𝕄, φ.Realize (Sum.elim a b) ∧ IndepOf J C (range a) (range b ∪ B) := by
  let φ' : L.Formula (range b ⊕ Fin n) :=
    φ.relabel (Sum.elim Sum.inr (Sum.inl ∘ rangeFactorization b))
  have hφ (a : Fin n → 𝕄) : φ'.Realize (Sum.elim (↑) a) ↔ φ.Realize (Sum.elim a b) := by
    rw [Formula.realize_relabel, Sum.comp_elim]
    exact Iff.rfl
  obtain ⟨a, ha, hi⟩ := hJ.exists_forall_realize {φ'} (fun s hs k l ψ f d _ hψ hsmall =>
    h (hJ.of_finite φ b (fun _ : Unit => ψ) (fun _ => f) (fun _ => d) (fun _ => hsmall) fun a ha =>
      ⟨(), hψ a fun χ hχ => by rw [hs hχ]; exact (hφ a).2 ha⟩)) B
  exact ⟨a, (hφ a).1 (ha _ rfl), hi⟩

end FirstOrder.Language
