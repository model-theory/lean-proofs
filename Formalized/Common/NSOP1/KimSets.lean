module

public import Formalized.Common.KimIndependence
public import Formalized.Common.NSOP1.HeirBase
public import Formalized.Common.NSOP1.TwoModels

/-!
# Kim-independence over arbitrary sets

Let `𝕄` be a monster model in which no formula has the property SOP₁. If the existence axiom is true
in `𝕄`, then Kim-independence over an arbitrary small set `E`, as defined in
`Formalized.Common.KimIndependence` by Morley sequences, has the usual properties. If `E` is a
model, then it is the relation `FirstOrder.Language.KimIndepModel`, and the existence axiom is not
needed. Some of the theorems are stated for both cases together. A set `E` is called a *good base*
if one of the two conditions is satisfied (`FirstOrder.Language.IsGoodBase`). In the other theorems
the existence axiom is assumed.

* `FirstOrder.Language.kimSmall_iff_kimSmall`: Kim-dividing of `φ(x; b)` is the same over all small
  models that contain `E` and are independent from `b` over `E` in the sense of nonforking.
* `FirstOrder.Language.kimDividesOver_iff_kimSmall`: let `P` be a small model that contains `E` such
  that the type of `P` over `E` and `b` does not fork over `E`. Then `φ(x; b)` Kim-divides over `E`
  if and only if it Kim-divides over `P`. So it does not matter which Morley sequence is used.
* `FirstOrder.Language.KimIndepSet E A B`: Kim-independence of sets; for tuples it is
  `FirstOrder.Language.KimIndependent` (`FirstOrder.Language.kimIndependent_iff`).
* `FirstOrder.Language.kimIndepSet_iff_kimIndepModel`: over a model the two notions of
  Kim-independence agree, in every NSOP₁ theory.
* `FirstOrder.Language.KimIndepSet.exists_isModelSet`: Kim-independence over `E` comes from
  Kim-independence over a model.
* `FirstOrder.Language.KimIndepSet.symm`, `FirstOrder.Language.KimIndepSet.trans`: symmetry and
  transitivity. The first one is stated for good bases, and so is the special case
  `FirstOrder.Language.KimIndepSet.trans_isModelSet` of the second one.
* `FirstOrder.Language.typeDefinable_setOf_kimIndepSet`: Kim-independence from a realization of a
  fixed type is type-definable, over good bases.

Kim's lemma and symmetry over arbitrary sets are due to J. Dobrowolski, B. Kim and N. Ramsey,
*Independence over arbitrary sets in NSOP₁ theories*, Ann. Pure Appl. Logic 173 (2022); see
Theorem 3.5 and Corollary 4.9 in arXiv:1909.08368v1. Transitivity and the characterization by models
are due to A. Chernikov, B. Kim and N. Ramsey, *Transitivity, lowness, and ranks in NSOP₁ theories*,
J. Symb. Log. 88 (2023); see Theorem 2.4 and Proposition 2.5 in arXiv:2006.10486v2.
Type-definability is Lemma 1.21 there. The proofs of the characterization by models and of
type-definability follow this paper. The other proofs are different: the papers use trees, and here
everything is reduced to the theorems over models.
-/

@[expose] public section

universe u v w u₁ u₂

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {E E' P A B C G X : Set 𝕄}
  {α : Type u₁} {γ : Type u₂}

/-! ### The definition -/

variable (L 𝕄) in
/-- A formula with parameters is small in this sense over `E` if it Kim-divides over `E`. -/
def kimSmallSet : SmallnessNotion L 𝕄 := fun E _ _ φ b => φ.KimDividesOver b E

variable (L) in
/-- `A` and `B` are **Kim-independent over the set `E`**: no formula in the type of `A` over `E ∪ B`
Kim-divides over `E`. -/
abbrev KimIndepSet (E A B : Set 𝕄) : Prop := IndepOf (kimSmallSet L 𝕄) E A B

/-- For tuples this is the usual notion. -/
theorem kimIndependent_iff {a : α → 𝕄} {b : γ → 𝕄} :
    L.KimIndependent E a b ↔ L.KimIndepSet E (range a) (range b) := by
  constructor
  · rintro h n m φ a' b' ha' hb' hφ ⟨c, hc, hc₀, hno⟩
    choose f hf using ha'
    obtain rfl : a ∘ f = a' := funext hf
    refine h m (φ.relabel (Sum.map f id)) b' hb' ?_ ⟨c, hc, hc₀, fun ⟨x, hx⟩ =>
      hno ⟨x ∘ f, fun i => ?_⟩⟩
    · rwa [Formula.realize_relabel, Sum.elim_comp_map]
    · have := hx i
      rwa [Formula.realize_relabel, Sum.elim_comp_map] at this
  · rintro h m φ d hd hφ ⟨c, hc, hc₀, hno⟩
    obtain ⟨n, k, f, g, φ', hf, -, hφ'⟩ := φ.exists_fin_sum
    refine h (φ'.relabel (Sum.map id g)) (a ∘ f) d (fun i => mem_range_self _) hd ?_
      ⟨c, hc, hc₀, fun ⟨x, hx⟩ => hno ⟨Function.extend f x a, fun i => ?_⟩⟩
    · rw [Formula.realize_relabel, Sum.elim_comp_map]
      exact (hφ' 𝕄 a d).1 hφ
    · have := hx i
      rw [Formula.realize_relabel, Sum.elim_comp_map] at this
      rw [hφ' 𝕄, Function.extend_comp hf]
      exact this

/-- An automorphism maps formulas that Kim-divide to formulas that Kim-divide. -/
theorem kimSmallSet_isInvariant : (kimSmallSet L 𝕄).IsInvariant := by
  rintro σ C n m φ _ ⟨c, hc, rfl, hno⟩
  refine ⟨fun i => σ ∘ c i, hc.image σ, rfl, fun ⟨a, ha⟩ => hno ⟨σ.symm ∘ a, fun i => ?_⟩⟩
  rw [σ.sameType _ φ, Sum.comp_elim, Equiv.comp_symm_comp]
  exact ha i

/-! ### Kim-independence over a model -/

section Model

variable {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ] [IsNSOP1In L 𝕄]

include κ

/-- Over a model `P`, the Morley sequences in the sense of nonforking and the coheir sequences give
the same notion of Kim-dividing. The existence axiom is not needed. This is a part of Theorem 7.7 of
I. Kaplan and N. Ramsey, *On Kim-independence*, J. Eur. Math. Soc. 22 (2020), in the numbering of
arXiv:1702.03894v2. -/
theorem kimDividesOver_iff_kimSmall_self [IsModelSet L P] [SmallerThan κ P] {n m : ℕ}
    {φ : L.Formula (Fin n ⊕ Fin m)} {b : Fin m → 𝕄} :
    φ.KimDividesOver b P ↔ kimSmall L 𝕄 P φ b := by
  constructor
  · rintro ⟨c, hc, rfl, hno⟩
    refine (kimSmall_iff_of_kimIndepModel_entries (fun j => hc.1.conjOver 0 j) fun j => ?_).2 hno
    exact ((isMorleySequenceOver_iff.1 hc).2 j).kimIndepModel
  · intro h
    obtain ⟨c, hc, rfl⟩ := FirstOrder.Language.exists_isCoheirSeq L P b
    exact ⟨c, isMorleySequenceOver_iff.2 ⟨hc.isIndiscernibleSeq, fun j =>
      (hc.coheirIndep j).forkIndep⟩, rfl, (kimSmall_iff_of_isCoheirSeq hc).1 h⟩

/-- Over a model the two definitions of Kim-independence agree. -/
theorem kimIndepSet_iff_kimIndepModel [IsModelSet L P] [SmallerThan κ P] :
    L.KimIndepSet P A B ↔ L.KimIndepModel P A B :=
  forall₅_congr fun _ _ _ _ _ => forall₃_congr fun _ _ _ =>
    not_congr kimDividesOver_iff_kimSmall_self

end Model

/-! ### Good bases -/

/-- The set `E` is a **good base** for Kim-independence if the existence axiom is true in `𝕄` or if
`E` is a model. In both cases each type over `E` has extensions that do not fork over `E`. Several
theorems below are stated for good bases. In the first case they are theorems on arbitrary sets, and
in the second case they are theorems on models in arbitrary NSOP₁ theories. -/
class IsGoodBase (L : Language.{u, v}) {𝕄 : Type w} [L.Structure 𝕄] (E : Set 𝕄) : Prop where
  hasExistenceIn_or_isModelSet : HasExistenceIn L 𝕄 ∨ IsModelSet L E

instance (priority := 100) IsGoodBase.of_hasExistenceIn [HasExistenceIn L 𝕄] : IsGoodBase L E :=
  ⟨.inl inferInstance⟩

instance (priority := 100) IsGoodBase.of_isModelSet [IsModelSet L E] : IsGoodBase L E :=
  ⟨.inr inferInstance⟩

variable (L E) in
/-- Over a good base no type forks over this base. -/
theorem IsGoodBase.forkIndep_empty [IsGoodBase L E] (A : Set 𝕄) : L.ForkIndep E A ∅ := by
  obtain _ | _ := IsGoodBase.hasExistenceIn_or_isModelSet (L := L) (E := E)
  · exact HasExistenceIn.forkIndep_empty E A
  · exact (coheirIndep_empty E A).forkIndep

variable {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ] [IsNSOP1In L 𝕄]
  [HasExistenceIn L 𝕄] [SmallerThan κ E] [SmallerThan κ E'] [SmallerThan κ A] [SmallerThan κ B]
  [SmallerThan κ C] [SmallerThan κ G] [SmallerThan κ X] [SmallerThan κ γ]

include κ

/-! ### Kim-dividing over two models -/

section TwoModels

variable {P' Q : Set 𝕄} [SmallerThan κ P] [SmallerThan κ P'] [SmallerThan κ Q]

omit [IsNSOP1In L 𝕄] in
/-- One step of the construction in `ForkIndep.exists_iUnion`: a small model that contains `Q` and
copies of `P` and `P'` over `E ∪ B`. -/
private theorem ForkIndep.exists_isModelSet_step (hP : L.ForkIndep E P B) (hP' : L.ForkIndep E P' B)
    (hQ : L.ForkIndep E Q B) (hEQ : E ⊆ Q) :
    ∃ (Q' : Set 𝕄) (σ τ : 𝕄 ≃[L] 𝕄), (IsModelSet L Q' ∧ SmallerThan κ Q' ∧ E ⊆ Q' ∧
        L.ForkIndep E Q' B) ∧ Q ⊆ Q' ∧ (σ.Fixes (E ∪ B) ∧ σ '' P ⊆ Q' ∧
        L.ForkIndep E Q (B ∪ σ '' P)) ∧
      (τ.Fixes (E ∪ B) ∧ τ '' P' ⊆ Q' ∧ L.ForkIndep E Q (B ∪ τ '' P')) := by
  obtain ⟨σ, hσ, h₁, h₂⟩ := hP.exists_fixes_union hQ
  obtain ⟨τ, hτ, h₃, h₄⟩ := hP'.exists_fixes_union h₂
  obtain ⟨Q', hQ', hsmall, hsub, hi⟩ := exists_isModelSet_forkIndep L (Q ∪ σ '' P ∪ τ '' P') B
  have hQQ' : Q ⊆ Q' := (subset_union_left.trans subset_union_left).trans hsub
  refine ⟨Q', σ, τ, ⟨hQ', hsmall, hEQ.trans hQQ', ?_⟩, hQQ', ⟨hσ,
    (subset_union_right.trans subset_union_left).trans hsub, h₁⟩, hτ,
    subset_union_right.trans hsub, h₃.mono_left subset_union_left⟩
  refine (ForkIndep.trans_left h₄ ?_).mono_left (subset_union_right (s := Q ∪ σ '' P ∪ τ '' P'))
  rwa [union_eq_self_of_subset_left (hEQ.trans (subset_union_left.trans subset_union_left))]

omit [IsNSOP1In L 𝕄] in
/-- Let `P` and `P₀ ⊆ P₁ ⊆ …` be small models that contain `E`, and let `σ₀, σ₁, …` be automorphisms
over `E ∪ B` such that each `Pₗ` is independent from `B` and the copy `σₗ(P)` over `E` in the sense
of nonforking, and such that `Pₗ₊₁` contains this copy. Then some copy of `P` over `E ∪ B` and the
union of the models `Pₗ` are contained in a small model `Q` that is independent from `B` over each
of them. -/
private theorem exists_isModelSet_forkIndep_iUnion [IsModelSet L P] (hEP : E ⊆ P) {R : ℕ → Set 𝕄}
    [∀ l, IsModelSet L (R l)] [∀ l, SmallerThan κ (R l)] (hR : Monotone R) (hER : E ⊆ R 0)
    {σ : ℕ → 𝕄 ≃[L] 𝕄} (hσ : ∀ l, (σ l).Fixes (E ∪ B)) (hσR : ∀ l, σ l '' P ⊆ R (l + 1))
    (hi : ∀ l, L.ForkIndep E (R l) (B ∪ σ l '' P)) :
    ∃ (ρ : 𝕄 ≃[L] 𝕄) (Q : Set 𝕄), ρ.Fixes (E ∪ B) ∧ IsModelSet L Q ∧ SmallerThan κ Q ∧
      (⋃ l, R l) ⊆ Q ∧ ρ '' P ⊆ Q ∧ L.ForkIndep (⋃ l, R l) Q B ∧ L.ForkIndep (ρ '' P) Q B := by
  -- the limit of the copies of `P`
  let z : ℕ → P → 𝕄 := fun l x => σ l x
  have hz (l : ℕ) : range (z l) = σ l '' P := by
    ext x
    simp [z]
  obtain ⟨y, hy⟩ := exists_realizesLimit L (seqLimit z) ((⋃ l, R l) ∪ B)
  have hE : E ⊆ ⋃ l, R l := hER.trans (subset_iUnion R 0)
  obtain ⟨ρ, hρ, hρy⟩ : L.ConjOver (E ∪ B) ((↑) : P → 𝕄) y :=
    hy.conjOver_of_eventually (union_subset_union_left _ hE)
      (eventually_seqLimit 0 fun l _ => ⟨σ l, hσ l, rfl⟩)
  have hρP : range y = ρ '' P := by
    rw [← hρy, range_comp, Subtype.range_coe]
  -- it is finitely satisfiable in the union, and the union is independent from it over `E`
  have h₁ : L.CoheirIndep (⋃ l, R l) (ρ '' P) B := by
    rw [← hρP]
    exact hy.coheirIndep (eventually_seqLimit 0 fun l _ x =>
      mem_iUnion.2 ⟨l + 1, hσR l (mem_image_of_mem _ x.2)⟩)
  have h₂ : L.ForkIndep E (⋃ l, R l) (B ∪ ρ '' P) := by
    rw [← hρP]
    refine hy.indepOf_right forkSmall_isInvariant (hE.trans subset_union_left) subset_union_left
      subset_union_right (eventually_seqLimit 0 fun l _ => ?_) fun X₀ hX₀ hfin => ?_
    · exact (ConjOver.symm ⟨σ l, hσ l, rfl⟩).trans ⟨ρ, hρ, hρy⟩
    · obtain ⟨l, hl⟩ := hR.directed_le.exists_mem_subset_of_finset_subset_biUnion
        (s := hfin.toFinset) (by simpa using hX₀)
      refine eventually_seqLimit l fun k hk => ?_
      rw [hz]
      exact (hi k).mono_left (Subset.trans (by simpa using hl) (hR hk))
  have hEN : E ⊆ ρ '' P := by
    rw [← (hρ.mono subset_union_left).image_eq]
    exact image_mono hEP
  have h₃ : L.ForkIndep (ρ '' P) (⋃ l, R l) B :=
    (h₂.mono_base hEN (subset_union_right.trans subset_union_right)).mono_right subset_union_left
  -- a model that contains both
  obtain ⟨Q, hQ, hsmall, hsub, h₄⟩ := exists_isModelSet_forkIndep L ((⋃ l, R l) ∪ ρ '' P) B
  refine ⟨ρ, Q, hρ, hQ, hsmall, subset_union_left.trans hsub, subset_union_right.trans hsub, ?_, ?_⟩
  · exact (h₁.forkIndep.trans_left h₄).mono_left subset_union_right
  · rw [union_comm] at h₄
    exact (h₃.trans_left h₄).mono_left subset_union_right

omit [IsNSOP1In L 𝕄] in
/-- Let `P` be a small model that contains `E`, let `P'` be a small set, and let both be independent
from `B` over `E` in the sense of nonforking. Then there are small models `P₀ ⊆ P₁ ⊆ …` that contain
`E` and automorphisms `σₗ` and `τₗ` over `E ∪ B` such that `Pₗ₊₁` contains the copies `σₗ(P)` and
`τₗ(P')` and such that `Pₗ` is independent from `B` and each of these two copies over `E`. -/
private theorem ForkIndep.exists_iUnion [IsModelSet L P] (hEP : E ⊆ P) (hP : L.ForkIndep E P B)
    (hP' : L.ForkIndep E P' B) :
    ∃ (R : ℕ → Set 𝕄) (σ τ : ℕ → 𝕄 ≃[L] 𝕄), (∀ l, IsModelSet L (R l)) ∧
      (∀ l, SmallerThan κ (R l)) ∧ Monotone R ∧ E ⊆ R 0 ∧
      (∀ l, (σ l).Fixes (E ∪ B) ∧ σ l '' P ⊆ R (l + 1) ∧ L.ForkIndep E (R l) (B ∪ σ l '' P)) ∧
      ∀ l, (τ l).Fixes (E ∪ B) ∧ τ l '' P' ⊆ R (l + 1) ∧ L.ForkIndep E (R l) (B ∪ τ l '' P') := by
  let S : Type _ := {R : Set 𝕄 // IsModelSet L R ∧ SmallerThan κ R ∧ E ⊆ R ∧ L.ForkIndep E R B}
  have step (R : S) : ∃ (R' : S) (σ τ : 𝕄 ≃[L] 𝕄), R.1 ⊆ R'.1 ∧
      (σ.Fixes (E ∪ B) ∧ σ '' P ⊆ R'.1 ∧ L.ForkIndep E R.1 (B ∪ σ '' P)) ∧
      (τ.Fixes (E ∪ B) ∧ τ '' P' ⊆ R'.1 ∧ L.ForkIndep E R.1 (B ∪ τ '' P')) := by
    have := R.2.2.1
    obtain ⟨R', σ, τ, h, h'⟩ := hP.exists_isModelSet_step hP' R.2.2.2.2 R.2.2.2.1
    exact ⟨⟨R', h⟩, σ, τ, h'⟩
  choose f σ τ hf hσ hτ using step
  let R : ℕ → S := fun l => Nat.rec ⟨P, ‹_›, ‹_›, hEP, hP⟩ (fun _ => f) l
  exact ⟨fun l => (R l).1, fun l => σ (R l), fun l => τ (R l), fun l => (R l).2.1,
    fun l => (R l).2.2.1, monotone_nat_of_le_succ fun l => hf (R l), hEP, fun l => hσ (R l),
    fun l => hτ (R l)⟩

/-- In the situation of `exists_isModelSet_forkIndep_iUnion`, Kim-dividing over the model `P` is the
same as Kim-dividing over the union of the models `Pₗ`. -/
private theorem kimSmall_iff_iUnion [IsModelSet L P] (hEP : E ⊆ P) {R : ℕ → Set 𝕄}
    [∀ l, IsModelSet L (R l)] [∀ l, SmallerThan κ (R l)] (hR : Monotone R) (hER : E ⊆ R 0)
    {n m : ℕ} {φ : L.Formula (Fin n ⊕ Fin m)} {b : Fin m → 𝕄} {σ : ℕ → 𝕄 ≃[L] 𝕄}
    (hσ : ∀ l, (σ l).Fixes (E ∪ range b) ∧ σ l '' P ⊆ R (l + 1) ∧
      L.ForkIndep E (R l) (range b ∪ σ l '' P)) :
    kimSmall L 𝕄 P φ b ↔ kimSmall L 𝕄 (⋃ l, R l) φ b := by
  obtain ⟨ρ, Q, hρ, hQ, hsmall, h₁, h₂, h₃, h₄⟩ := exists_isModelSet_forkIndep_iUnion hEP hR hER
    (fun l => (hσ l).1) (fun l => (hσ l).2.1) fun l => (hσ l).2.2
  have := IsModelSet.iUnion_of_monotone (L := L) hR
  have hb : ρ ∘ b = b := Equiv.fixes_range_iff.1 (hρ.mono subset_union_right)
  rw [kimSmall_iff_of_subset h₁ h₃.kimIndepModel.symm,
    ← kimSmall_iff_of_subset h₂ h₄.kimIndepModel.symm, ← kimSmall_isInvariant.iff ρ, hb]

/-- **Kim-dividing over two models.** Let `P` and `P'` be small models that contain `E` and are
independent from `b` over `E` in the sense of nonforking. Then `φ(x; b)` Kim-divides over `P` if and
only if it Kim-divides over `P'`. -/
theorem kimSmall_iff_kimSmall [IsModelSet L P] [IsModelSet L P'] (hEP : E ⊆ P) (hEP' : E ⊆ P')
    {n m : ℕ} {φ : L.Formula (Fin n ⊕ Fin m)} {b : Fin m → 𝕄} (hP : L.ForkIndep E P (range b))
    (hP' : L.ForkIndep E P' (range b)) : kimSmall L 𝕄 P φ b ↔ kimSmall L 𝕄 P' φ b := by
  obtain ⟨R, σ, τ, h₁, h₂, hR, hER, hσ, hτ⟩ := hP.exists_iUnion hEP hP'
  exact (kimSmall_iff_iUnion hEP hR hER hσ).trans (kimSmall_iff_iUnion hEP' hR hER hτ).symm

end TwoModels

/-! ### Kim's lemma over sets -/

/-- **Kim's lemma over sets.** Let `P` be a small model that contains `E` and is independent from
`b` over `E` in the sense of nonforking. Then `φ(x; b)` Kim-divides over `E` if and only if it
Kim-divides over the model `P`. -/
theorem kimDividesOver_iff_kimSmall [IsModelSet L P] [SmallerThan κ P] (hEP : E ⊆ P) {n m : ℕ}
    {φ : L.Formula (Fin n ⊕ Fin m)} {b : Fin m → 𝕄} (hP : L.ForkIndep E P (range b)) :
    φ.KimDividesOver b E ↔ kimSmall L 𝕄 P φ b := by
  -- Kim's lemma over a model for which the given Morley sequence is a coheir sequence
  have key (c : ℕ → Fin m → 𝕄) (hc : L.IsMorleySequenceOver E c) (hc₀ : c 0 = b) :
      kimSmall L 𝕄 P φ b ↔ ¬ ∃ a, ∀ i, φ.Realize (Sum.elim a (c i)) := by
    obtain ⟨M, Y, hM, hsmall, hEM, hY, -, hcM, hi⟩ := hc.exists_isCoheirSeq
    have hb : L.ForkIndep E M (range (c 0)) := hi.mono_right fun _ ⟨k, hk⟩ =>
      ⟨0, mem_univ _, (0, k), (hY 0 k).trans hk⟩
    subst hc₀
    rw [← kimSmall_iff_of_isCoheirSeq hcM, kimSmall_iff_kimSmall hEP hEM hP hb]
  constructor
  · rintro ⟨c, hc, hc₀, hno⟩
    exact (key c hc hc₀).2 hno
  · intro h
    obtain ⟨c, hc, hc₀⟩ := exists_isMorleySequenceOver L E b
    exact ⟨c, hc, hc₀, (key c hc hc₀).1 h⟩

/-- **Kim's lemma over sets.** It does not matter which Morley sequence over `E` is used to test
whether a formula Kim-divides over `E`. -/
theorem kimDividesOver_iff_of_isMorleySequenceOver {n m : ℕ} {φ : L.Formula (Fin n ⊕ Fin m)}
    {c : ℕ → Fin m → 𝕄} (hc : L.IsMorleySequenceOver E c) :
    φ.KimDividesOver (c 0) E ↔ ¬ ∃ a, ∀ i, φ.Realize (Sum.elim a (c i)) := by
  obtain ⟨M, Y, hM, hsmall, hEM, hY, -, hcM, hi⟩ := hc.exists_isCoheirSeq
  have hb : L.ForkIndep E M (range (c 0)) := hi.mono_right fun _ ⟨k, hk⟩ =>
    ⟨0, mem_univ _, (0, k), (hY 0 k).trans hk⟩
  rw [kimDividesOver_iff_kimSmall hEM hb, kimSmall_iff_of_isCoheirSeq hcM]

variable (E) in
omit [HasExistenceIn L 𝕄] in
/-- The formulas that Kim-divide over the good base `E` form an ideal. -/
theorem kimSmallSet_isIdealAt [IsGoodBase L E] : (kimSmallSet L 𝕄).IsIdealAt E := by
  intro n m φ b r N K ψ f d hd hφ
  obtain _ | _ := IsGoodBase.hasExistenceIn_or_isModelSet (L := L) (E := E)
  · obtain ⟨P, hP, hsmall, hEP, hi⟩ :=
      exists_isModelSet_forkIndep L E (range b ∪ ⋃ l, range (d l))
    refine (kimDividesOver_iff_kimSmall hEP (hi.mono_right subset_union_left)).2
      (kimSmall_isIdealAt P φ b r N K ψ f d (fun l => ?_) hφ)
    exact (kimDividesOver_iff_kimSmall hEP (hi.mono_right
      ((subset_iUnion (fun l => range (d l)) l).trans subset_union_right))).1 (hd l)
  · exact kimDividesOver_iff_kimSmall_self.2 (kimSmall_isIdealAt E φ b r N K ψ f d
      (fun l => kimDividesOver_iff_kimSmall_self.1 (hd l)) hφ)

omit [SmallerThan κ A] [SmallerThan κ B] in
/-- Kim-independence over a model `P` implies Kim-independence over a subset `E` of `P` if `P` is
independent from the right side over `E` in the sense of nonforking. -/
theorem KimIndepModel.kimIndepSet [IsModelSet L P] [SmallerThan κ P] (h : L.KimIndepModel P A B)
    (hEP : E ⊆ P) (hP : L.ForkIndep E P B) : L.KimIndepSet E A B := by
  intro n m φ a b ha hb hφ hdiv
  exact h φ a b ha (fun i => (hb i).imp (fun h => hEP h) id) hφ
    ((kimDividesOver_iff_kimSmall hEP (hP.mono Subset.rfl (range_subset_iff.2 hb))).1 hdiv)

namespace KimIndepSet

omit [SmallerThan κ A] in
/-- Kim-independence over `E'` implies Kim-independence over a subset `E` of `E'` if `E'` is
independent from the right side over `E` in the sense of nonforking. -/
theorem of_base (h : L.KimIndepSet E' A B) (hEE' : E ⊆ E') (hE' : L.ForkIndep E E' B) :
    L.KimIndepSet E A B := by
  intro n m φ a b ha hb hφ hdiv
  have hb' : range b ⊆ E' ∪ B := (range_subset_iff.2 hb).trans (union_subset_union_left _ hEE')
  obtain ⟨P, hP, hsmall, hEP, hi⟩ := exists_isModelSet_forkIndep L E' B
  have h₁ : L.ForkIndep E P B := by
    refine (hE'.trans_left ?_).mono_left (subset_union_right (s := E'))
    rwa [union_eq_self_of_subset_left hEE']
  refine h φ a b ha (range_subset_iff.1 hb') hφ
    ((kimDividesOver_iff_kimSmall hEP (hi.mono Subset.rfl hb')).2 ?_)
  exact (kimDividesOver_iff_kimSmall (hEE'.trans hEP)
    (h₁.mono Subset.rfl (range_subset_iff.2 hb))).1 hdiv

/-! ### Models that witness Kim-independence -/

/-- Let `Y₀, Y₁, …` be a coheir sequence over a small model `M` that contains `E` and is independent
from the sequence over `E` in the sense of nonforking. If `A` is Kim-independent from `Y₀` over `E`,
then `M` has a copy over `E` and `Y₀` that is independent from `A` and `Y₀` over `E` in the sense of
nonforking and over which `A` is Kim-independent from `Y₀`. -/
theorem exists_fixes_of_isCoheirSeq {M : Set 𝕄} [IsModelSet L M] [SmallerThan κ M] (hEM : E ⊆ M)
    {Y : ℕ → γ → 𝕄} (hY : L.IsCoheirSeq M Y) (hM : L.ForkIndep E M (entries Y univ))
    (h : L.KimIndepSet E A (range (Y 0))) :
    ∃ σ : 𝕄 ≃[L] 𝕄, σ.Fixes (E ∪ range (Y 0)) ∧ L.ForkIndep E (σ '' M) (A ∪ range (Y 0)) ∧
      L.KimIndepModel (σ '' M) A (range (Y 0)) := by
  -- a copy `A'` of `A` that has the same relation to all members of the sequence
  obtain ⟨A', hA'⟩ : ∃ A' : A → 𝕄, ∀ i, L.ConjOver E (Sum.elim (↑) (Y 0)) (Sum.elim A' (Y i)) := by
    refine exists_forall_conjOver fun n m φ f g hφ => ?_
    by_contra hno
    refine h φ _ _ (fun i => (f i).2) (sumElim_comp_mem g) hφ ((kimDividesOver_iff_kimSmall hEM
      ((hM.mono_right (range_subset_entries (mem_univ 0))).mono Subset.rfl ?_)).2
      ((kimSmall_iff_of_isCoheirSeq ((hY.sumElim_const fun x : E => hEM x.2).comp_right g)).2 hno))
    exact range_subset_iff.2 (sumElim_comp_mem g)
  -- first extraction: the sequence `Y₁` is indiscernible over `E` and `A'`
  obtain ⟨Y₁, hY₁⟩ := exists_isExtraction L Y (E ∪ range A')
  obtain ⟨σ₁, hσ₁, hσY₁⟩ := hY₁.exists_fixes (hY.isIndiscernibleSeq.mono hEM) subset_union_left
  have h₁ : L.IsCoheirSeq (σ₁ '' M) Y₁ := by simpa only [hσY₁] using hY.image σ₁
  have h₂ : L.ForkIndep E (σ₁ '' M) (entries Y₁ univ) := by
    simpa only [image_entries, hσY₁] using hM.image_of_fixes forkSmall_isInvariant hσ₁
  -- the model is moved over the sequence such that it is independent from `A'`
  obtain ⟨σ₂, hσ₂, h₃⟩ := h₂.exists_fixes (forkSmall_isIdealAt E) (range A')
  have hσY₂ (i : ℕ) : σ₂ ∘ Y₁ i = Y₁ i :=
    Equiv.fixes_range_iff.1
      (hσ₂.mono ((range_subset_entries (mem_univ i)).trans subset_union_right))
  have h₄ : L.IsCoheirSeq (σ₂ '' (σ₁ '' M)) Y₁ := by simpa only [hσY₂] using h₁.image σ₂
  set M₂ : Set 𝕄 := σ₂ '' (σ₁ '' M) with hM₂
  have hEM₂ : E ⊆ M₂ := by
    rw [hM₂, ← (hσ₂.mono subset_union_left).image_eq]
    refine image_mono ?_
    rw [← hσ₁.image_eq]
    exact image_mono hEM
  -- second extraction: the sequence `Y₂` is indiscernible over the model and `A'`
  obtain ⟨Y₂, hY₂⟩ := exists_isExtraction L Y₁ (M₂ ∪ range A')
  obtain ⟨σ₃, hσ₃, hσY₃⟩ := hY₂.exists_fixes h₄.isIndiscernibleSeq subset_union_left
  obtain ⟨σ₄, hσ₄, hσY₄⟩ := hY₂.exists_fixes hY₁.isIndiscernibleSeq
    (union_subset_union_left _ hEM₂)
  have h₅ : L.ForkIndep E M₂ (range A' ∪ entries Y₂ univ) :=
    hY₂.indepOf_right forkSmall_isInvariant hY₁.isIndiscernibleSeq (hEM₂.trans subset_union_left)
      subset_union_left subset_union_right (by rwa [union_comm])
  have h₆ : L.KimIndepModel M₂ (range A') (entries Y₂ univ) := by
    simpa using (h₄.of_isExtraction hY₂ subset_union_left).kimIndepModel hY₂.isIndiscernibleSeq 0
  -- everything is moved back to `A` and `Y₀`
  have h₇ : L.ConjOver (E ∪ range A') (Y 0) (Y₂ 0) :=
    (hY₁.conjOver (fun i => conjOver_sumElim_left_iff.1 ((hA' 0).symm.trans (hA' i)))
      Subset.rfl 0).trans ⟨σ₄, hσ₄, hσY₄ 0⟩
  obtain ⟨τ, hτ, hτ'⟩ : L.ConjOver E (Sum.elim A' (Y₂ 0)) (Sum.elim ((↑) : A → 𝕄) (Y 0)) :=
    (conjOver_sumElim_left_iff.2 h₇.symm).trans (hA' 0).symm
  rw [Sum.comp_elim, Sum.elim_eq_iff] at hτ'
  have hτA : τ '' range A' = A := by rw [← range_comp, hτ'.1, Subtype.range_coe]
  have hτY : τ '' range (Y₂ 0) = range (Y 0) := by rw [← range_comp, hτ'.2]
  have hsub : range (Y₂ 0) ⊆ entries Y₂ univ := range_subset_entries (mem_univ 0)
  have himage : (τ.comp (σ₃.comp (σ₂.comp σ₁))) '' M = τ '' M₂ := by
    rw [Equiv.image_comp, Equiv.image_comp, Equiv.image_comp, ← hM₂, hσ₃.image_eq]
  refine ⟨τ.comp (σ₃.comp (σ₂.comp σ₁)), .union (hτ.comp ((hσ₃.mono hEM₂).comp
    ((hσ₂.mono subset_union_left).comp hσ₁))) (Equiv.fixes_range_iff.2 ?_), ?_, ?_⟩
  · rw [Equiv.comp_comp, Equiv.comp_comp, Equiv.comp_comp, hσY₁, hσY₂, hσY₃, hτ'.2]
  · have := (h₅.mono_right (union_subset_union_right _ hsub)).image_of_fixes
      forkSmall_isInvariant hτ
    rwa [image_union, hτA, hτY, ← himage] at this
  · have := (h₆.mono_right hsub).image kimSmall_isInvariant τ
    rwa [hτA, hτY, ← himage] at this

/-- If `A` and `B` are Kim-independent over `E`, then they are Kim-independent over some small model
that contains `E` and is independent from `A ∪ B` over `E` in the sense of nonforking. -/
theorem exists_isModelSet (h : L.KimIndepSet E A B) :
    ∃ P : Set 𝕄, IsModelSet L P ∧ SmallerThan κ P ∧ E ⊆ P ∧ L.ForkIndep E P (A ∪ B) ∧
      L.KimIndepModel P A B := by
  obtain ⟨c, hc, hc₀⟩ := exists_isMorleySequenceOver L E ((↑) : B → 𝕄)
  obtain ⟨M, Y, hM, hsmall, hEM, hY, -, hcM, hi⟩ := hc.exists_isCoheirSeq
  have hB : range (c 0) = B := by rw [hc₀, Subtype.range_coe]
  obtain ⟨σ, hσ, h₁, h₂⟩ := exists_fixes_of_isCoheirSeq (A := A) hEM hcM (hi.mono_right
    fun _ ⟨i, _, k, hk⟩ => ⟨0, mem_univ _, (i, k), (hY i k).trans hk⟩) (by rwa [hB])
  rw [hB] at hσ h₁ h₂
  refine ⟨σ '' M, inferInstance, inferInstance, ?_, h₁, h₂⟩
  rw [← (hσ.mono subset_union_left).image_eq]
  exact image_mono hEM

/-- Let `P` be a small model that contains `E` and is independent from `B` over `E` in the sense of
nonforking. If `A` is Kim-independent from `B` over `E`, then `A` has a copy over `E ∪ B` that is
Kim-independent over `P` from `B` and any given small set. -/
theorem exists_fixes_kimIndepModel [IsModelSet L P] [SmallerThan κ P] (h : L.KimIndepSet E A B)
    (hEP : E ⊆ P) (hP : L.ForkIndep E P B) (B' : Set 𝕄) [SmallerThan κ B'] :
    ∃ σ : 𝕄 ≃[L] 𝕄, σ.Fixes (E ∪ B) ∧ L.KimIndepModel P (σ '' A) (B ∪ B') := by
  obtain ⟨σ, hσ, hi⟩ := (kimSmall_isIdealAt (L := L) P).exists_fixes (A := A) (D := E ∪ B)
    (fun n m φ a b ha hb hφ hsmall => h φ a b ha hb hφ ((kimDividesOver_iff_kimSmall hEP
      (hP.mono Subset.rfl (range_subset_iff.2 hb))).2 hsmall)) B'
  exact ⟨σ, hσ, hi.mono_right (union_subset_union_left _ subset_union_right)⟩

/-- If `A` is Kim-independent over `E` from a Morley sequence over `E`, then it is Kim-independent
from this sequence over some small model that contains `E`, that is independent from `A` and the
sequence over `E` in the sense of nonforking, and over which the sequence is indiscernible. -/
theorem exists_isModelSet_isIndiscernibleSeq {c : ℕ → γ → 𝕄}
    (h : L.KimIndepSet E A (entries c univ)) (hc : L.IsMorleySequenceOver E c) :
    ∃ P : Set 𝕄, IsModelSet L P ∧ SmallerThan κ P ∧ E ⊆ P ∧ L.ForkIndep E P (A ∪ entries c univ) ∧
      L.KimIndepModel P A (entries c univ) ∧ L.IsIndiscernibleSeq P c := by
  obtain ⟨M, Y, hM, hsmall, hEM, hY, hYM, hcM, hi⟩ := hc.exists_isCoheirSeq
  have hY₀ : range (Y 0) = entries c univ := by
    rw [entries_univ]
    exact congrArg range (funext fun p => hY p.1 p.2)
  obtain ⟨σ, hσ, h₁, h₂⟩ := exists_fixes_of_isCoheirSeq (A := A) hEM hYM hi (by rwa [hY₀])
  rw [hY₀] at hσ h₁ h₂
  refine ⟨σ '' M, inferInstance, inferInstance, ?_, h₁, h₂, ?_⟩
  · rw [← (hσ.mono subset_union_left).image_eq]
    exact image_mono hEM
  · have hσc (i : ℕ) : σ ∘ c i = c i := Equiv.fixes_range_iff.1
      (hσ.mono ((range_subset_entries (mem_univ i)).trans subset_union_right))
    simpa only [hσc] using hcM.isIndiscernibleSeq.image σ

/-! ### Symmetry and transitivity -/

omit [HasExistenceIn L 𝕄] in
/-- **Symmetry** over good bases. -/
theorem symm [IsGoodBase L E] (h : L.KimIndepSet E A B) : L.KimIndepSet E B A := by
  obtain _ | _ := IsGoodBase.hasExistenceIn_or_isModelSet (L := L) (E := E)
  · obtain ⟨P, hP, hsmall, hEP, h₁, h₂⟩ := h.exists_isModelSet
    exact h₂.symm.kimIndepSet hEP (h₁.mono_right subset_union_left)
  · exact kimIndepSet_iff_kimIndepModel.2 (kimIndepSet_iff_kimIndepModel.1 h).symm

/-- If `X` is Kim-independent from `A` over `E` and `G` is independent from `A` over `E ∪ X` in the
sense of nonforking, then `X ∪ G` is Kim-independent from `A` over `E`. -/
theorem union_of_forkIndep (h : L.KimIndepSet E X A) (h' : L.ForkIndep (E ∪ X) G A) :
    L.KimIndepSet E (X ∪ G) A := by
  obtain ⟨P, hP, hsmall, hEP, h₁, h₂⟩ := h.exists_isModelSet
  -- a copy of `G` over `E ∪ X ∪ A` that is independent from `P` as well
  obtain ⟨σ, hσ, h₃⟩ := h'.exists_fixes (forkSmall_isIdealAt (E ∪ X)) P
  have h₄ : L.ForkIndep (P ∪ X) (σ '' G) A :=
    (ForkIndep.mono_base h₃ (union_subset_union_left _ hEP) (union_subset
      (subset_union_right.trans subset_union_right)
      (subset_union_right.trans subset_union_left))).mono_right subset_union_left
  have h₅ := (h₂.union_of_forkIndep h₄).kimIndepSet hEP (h₁.mono_right subset_union_right)
  have h₆ := h₅.image_left kimSmallSet_isInvariant
    (hσ.symm.mono (union_subset_union_left _ subset_union_left))
  rwa [image_union, Equiv.symm_image_image, hσ.symm.image_eq_of_subset
    (subset_union_right.trans subset_union_left)] at h₆

omit [HasExistenceIn L 𝕄] in
/-- **Transitivity** over a good base `E` in the case where the middle set is a small model `P` that
contains `E`. -/
theorem trans_isModelSet [IsGoodBase L E] [IsModelSet L P] [SmallerThan κ P] (hEP : E ⊆ P)
    (h : L.KimIndepSet E A P) (h' : L.KimIndepModel P A C) : L.KimIndepSet E A (P ∪ C) := by
  obtain _ | _ := IsGoodBase.hasExistenceIn_or_isModelSet (L := L) (E := E)
  swap
  · exact kimIndepSet_iff_kimIndepModel.2 ((kimIndepSet_iff_kimIndepModel.1 h).trans hEP h')
  -- a model `N` for the first independence, and a model `Q` that contains `N` and `P`
  obtain ⟨N, hN, hNsmall, hEN, h₁, h₂⟩ := h.exists_isModelSet
  obtain ⟨Q, hQ, hQsmall, hsub, h₃⟩ := exists_isModelSet_forkIndep L (N ∪ P) A
  have hNQ : N ⊆ Q := subset_union_left.trans hsub
  have hPQ : P ⊆ Q := subset_union_right.trans hsub
  have h₄ : L.KimIndepModel N A Q :=
    KimIndepModel.symm ((h₂.symm.union_of_forkIndep h₃).mono_left subset_union_right)
  have h₅ : L.ForkIndep P N A := (h₁.mono_base hEP
    (subset_union_right.trans subset_union_right)).mono_right subset_union_left
  have h₆ : L.ForkIndep P Q A := by
    rw [union_comm] at h₃
    exact (h₅.trans_left h₃).mono_left subset_union_right
  have h₇ : L.KimIndepModel P (P ∪ A) Q := KimIndepModel.symm h₆.kimIndepModel.union_base
  -- a sequence that is a coheir sequence over `N` and Kim-independent over `Q`
  have hA : range ((↑) : A → 𝕄) = A := Subtype.range_coe
  obtain ⟨𝒰, h𝒰, ha⟩ := exists_ultrafilter_of_isModelSet L N ((↑) : A → 𝕄)
  obtain ⟨a, ha𝒰, ha₀, haQ, hai, -⟩ :=
    KimIndepModel.exists_isLimitSeq hNQ (a := ((↑) : A → 𝕄)) (by rwa [hA]) h𝒰 ha
  have haN : L.IsCoheirSeq N a := ha𝒰.isCoheirSeq h𝒰
  have hA₀ : range (a 0) = A := by rw [ha₀, hA]
  -- a copy `C'` of `C` that has the same relation over `P` to all members of this sequence
  obtain ⟨C', hC'⟩ : ∃ C' : C → 𝕄, ∀ i, L.ConjOver P (Sum.elim (↑) (a 0)) (Sum.elim C' (a i)) := by
    refine exists_forall_conjOver fun n m φ f g hφ => ?_
    let z : ℕ → Fin m → 𝕄 := fun i => Sum.elim ((↑) : P → 𝕄) (a i) ∘ g
    have hz (i : ℕ) : range (z i) ⊆ P ∪ range (a i) := range_subset_iff.2 (sumElim_comp_mem g)
    have h₈ : ¬ kimSmall L 𝕄 P φ (z 0) := by
      refine h'.symm φ _ _ (fun i => (f i).2) (fun k => ?_) hφ
      rw [← hA₀]
      exact hz 0 (mem_range_self k)
    rw [kimSmall_iff_of_subset hPQ (h₇.mono_left (by rw [← hA₀]; exact hz 0))] at h₈
    by_contra hno
    refine h₈ ((kimSmall_iff_of_kimIndepModel_entries (z := z) (fun j => ?_) fun j => ?_).2 hno)
    · obtain ⟨σ, hσ, hσ'⟩ := haQ.conjOver 0 j
      refine ⟨σ, hσ, ?_⟩
      simp only [z]
      rw [← Function.comp_assoc, Sum.comp_elim, hσ', hσ.comp_eq fun x : P => hPQ x.2]
    · have h₉ : L.KimIndepModel Q (Q ∪ range (a j)) (entries a (Iio j)) :=
        KimIndepModel.symm (hai j).symm.union_base
      refine h₉.mono ((hz j).trans (union_subset_union_left _ hPQ)) ?_
      rintro _ ⟨i, hi, k, rfl⟩
      exact (hz i (mem_range_self k)).imp (fun h => hPQ h) fun h => range_subset_entries hi h
  -- hence no formula over `E` in the type of `P ∪ C` over `E ∪ A` Kim-divides over `N`
  refine symm fun n m φ c b hc hb hφ hdiv => ?_
  rw [← hA₀] at hb
  obtain ⟨f, rfl⟩ := exists_sumElim_comp_eq (b := ((↑) : C → 𝕄)) (by simpa using hc)
  obtain ⟨g, rfl⟩ := exists_sumElim_comp_eq hb
  refine (kimSmall_iff_of_isCoheirSeq ((haN.sumElim_const fun x : E => hEN x.2).comp_right g)).1
    ((kimDividesOver_iff_kimSmall hEN (h₁.mono Subset.rfl ?_)).1 hdiv)
    ⟨Sum.elim (↑) C' ∘ f, fun i => ?_⟩
  · exact (range_subset_iff.2 hb).trans
      (union_subset_union_right _ (hA₀.subset.trans subset_union_left))
  · obtain ⟨σ, hσ, hσ'⟩ := hC' i
    rw [Sum.comp_elim, Sum.elim_eq_iff] at hσ'
    have := (σ.sameType _ φ).1 hφ
    rwa [Sum.comp_elim, ← Function.comp_assoc, ← Function.comp_assoc, Sum.comp_elim,
      Sum.comp_elim, hσ'.1, hσ'.2, hσ.comp_eq fun x : P => x.2,
      hσ.comp_eq fun x : E => hEP x.2] at this

/-- **Transitivity.** -/
theorem trans (h : L.KimIndepSet E A B) (h' : L.KimIndepSet (E ∪ B) A C) :
    L.KimIndepSet E A (B ∪ C) := by
  obtain ⟨P, hP, hsmall, hsub, h₁, h₂⟩ := h'.exists_isModelSet
  have h₃ : L.KimIndepSet E (B ∪ P) A :=
    h.symm.union_of_forkIndep (h₁.mono_right subset_union_left)
  have h₄ : L.KimIndepSet E P A := h₃.mono_left subset_union_right
  exact (trans_isModelSet (subset_union_left.trans hsub) h₄.symm h₂).mono_right
    (union_subset_union_left _ (subset_union_right.trans hsub))

end KimIndepSet

omit [IsNSOP1In L 𝕄] [HasExistenceIn L 𝕄] [SmallerThan κ A] [SmallerThan κ B] in
/-- Nonforking implies Kim-independence. -/
theorem ForkIndep.kimIndepSet (h : L.ForkIndep E A B) : L.KimIndepSet E A B :=
  fun _ _ φ a b ha hb hφ ⟨c, hc, hc₀, hno⟩ => h φ a b ha hb hφ
    (divides_iff_exists_isIndiscernibleSeq.2 ⟨c, hc.1, hc₀, hno⟩).forks

/-! ### Type-definability -/

variable (E) in
omit [HasExistenceIn L 𝕄] in
/-- Let `E` be a good base. The set of all pairs `(a, g)` such that `a` realizes a fixed type over
`E` and `a` is Kim-independent from `g` over `E` is type-definable over `E`. -/
theorem typeDefinable_setOf_kimIndepSet [IsGoodBase L E] {n m : ℕ} (p : Fin n → 𝕄) :
    E.TypeDefinable L {x : Fin n ⊕ Fin m → 𝕄 | L.SameTypeOver E (x ∘ Sum.inl) p ∧
      L.KimIndepSet E (range (x ∘ Sum.inl)) (range (x ∘ Sum.inr))} := by
  convert typeDefinable_setOf_indepOf (kimSmallSet_isInvariant (L := L)) E (β := Fin m) p using 4
  exact ⟨KimIndepSet.symm, KimIndepSet.symm⟩

end FirstOrder.Language
