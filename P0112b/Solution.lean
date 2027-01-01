module

public import Formalized.Common.Hyperimaginary.CanonicalBase
public import Formalized.P0112.Pseudolinearity

/-!
# Kim's pseudolinearity conjecture for simple theories

The theorems of `P0112b.Challenge` with their proofs. This file has three parts: the definitions of
`P0112b.Challenge` that are written for that file, word for word; proofs that they agree with the
definitions of the library; and the theorems, which are proved in `Formalized.P0112.Pseudolinearity`
and `Formalized.Common.Hyperimaginary.CanonicalBase`. The other definitions of `P0112b.Challenge`
are those of the library, in `Formalized.Common.Forking`, `Formalized.Common.Monster.Types` and
`Formalized.Common.Hyperimaginary`. The comparison of the two files checks that they are the same.

The second part also has a theorem that is not needed for the proof: every theory with an infinite
model has a monster model of the kind that is used here (`P0112b.exists_isMonster`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

universe u v w l u₁ u₂

/-! ### The definitions of `P0112b.Challenge` -/

namespace P0112b

variable (L : Language.{l, l}) (𝕄 : Type (l + 1)) [L.Structure 𝕄]

/-- The structure `𝕄` is a **monster model**: it is saturated and strongly homogeneous for small
sets. Every theory with an infinite model has an infinite monster model of this kind; there is a
proof in `Solution.lean` (`P0112b.exists_isMonster`). -/
structure IsMonster : Prop where
  /-- Let `S` be a set of formulas in a single variable with parameters from a small set `A`. If any
  finitely many formulas in `S` have a common solution, then all of them have a common solution. -/
  saturated (A : Set 𝕄) (S : Set (L.Formula (Fin 1 ⊕ A))) : Small.{l} A →
    (∀ s : Finset (L.Formula (Fin 1 ⊕ A)), (s : Set (L.Formula (Fin 1 ⊕ A))) ⊆ S →
      ∃ a : Fin 1 → 𝕄, ∀ φ ∈ s, φ.Realize (Sum.elim a fun c => (c : 𝕄))) →
    ∃ a : Fin 1 → 𝕄, ∀ φ ∈ S, φ.Realize (Sum.elim a fun c => (c : 𝕄))
  /-- If two small tuples satisfy the same formulas, then some automorphism maps the first one to
  the second one. -/
  homogeneous {ι : Type l} (a b : ι → 𝕄) : (∀ φ : L.Formula ι, φ.Realize a ↔ φ.Realize b) →
    ∃ σ : 𝕄 ≃[L] 𝕄, σ ∘ a = b

/-- The hyperimaginaries of `𝕄` that are given by small tuples. -/
abbrev Hyp := Hyperimaginary.{l, l, l + 1, l} L 𝕄

/-- The sort of the elements of `𝕄`: tuples with one entry, modulo equality. The last field is a
proof that equality is type-definable: it is defined by one formula. -/
def elementSort : HyperSort.{l, l, l + 1, l} L 𝕄 where
  Index := PUnit
  rel := ⊥
  typeDefinable := by
    refine ⟨{_}, fun Y hY => ?_, (Set.sInter_singleton _).symm⟩
    rw [Set.mem_singleton_iff.1 hY, Set.empty_definable_iff]
    refine ⟨(Term.var (Sum.inl PUnit.unit)).equal (Term.var (Sum.inr PUnit.unit)), ?_⟩
    ext x
    refine Iff.trans ?_ (Formula.realize_equal ..).symm
    exact ⟨fun h => congrFun h PUnit.unit, fun h => funext fun _ => h⟩

variable {L 𝕄}

/-! ### Independence -/

/-- The elements of the set `A`, regarded as hyperimaginaries. -/
def elements (A : Set 𝕄) : Set (Hyp L 𝕄) :=
  (fun x => Hyperimaginary.of (elementSort L 𝕄) fun _ => x) '' A

/-- The image of the hyperimaginary `e` under the automorphism `σ`: if `e` is the class of `a`, then
the image is the class of `σ a`. (`Quotient.out` chooses a representative `a` of the class. The
image does not depend on the choice, because automorphisms preserve sets that are type-definable
without parameters.) -/
noncomputable def image (σ : 𝕄 ≃[L] 𝕄) (e : Hyp L 𝕄) : Hyp L 𝕄 :=
  Hyperimaginary.of e.sort (σ ∘ e.cls.out)

/-- The automorphism `σ` fixes each member of the set `A` of hyperimaginaries. -/
def FixesAll (σ : 𝕄 ≃[L] 𝕄) (A : Set (Hyp L 𝕄)) : Prop := ∀ e ∈ A, image σ e = e

/-- The sequence `b₀, b₁, …` of families of hyperimaginaries is **indiscernible** over `S`: any two
finite subsequences `b_{i₁}, …, b_{iₙ}` and `b_{j₁}, …, b_{jₙ}`, with increasing indices, are
conjugate by an automorphism over `S`. (Definition 16.1.) -/
def IndiscernibleOver (S : Set (Hyp L 𝕄)) {B : Set (Hyp L 𝕄)} (b : ℕ → B → Hyp L 𝕄) : Prop :=
  ∀ (n : ℕ) (i j : Fin n ↪o ℕ),
    ∃ σ : 𝕄 ≃[L] 𝕄, FixesAll σ S ∧ ∀ m x, image σ (b (i m) x) = b (j m) x

/-- The type of `A` over `S ∪ B` **does not divide** over `S`: for each sequence `b` that is
indiscernible over `S` and starts with `B` there is a set `A'` such that `A'` together with any
member of the sequence has the same type over `S` as `A` together with `B`. Here the automorphism
`τ n` over `S` maps `A` to `A'` and `B` to `bₙ`. (Definition 16.5, Remark 16.7.) -/
def NotDivides (A S B : Set (Hyp L 𝕄)) : Prop :=
  ∀ b : ℕ → B → Hyp L 𝕄, (∀ e, b 0 e = e) → IndiscernibleOver S b →
    ∃ τ : ℕ → 𝕄 ≃[L] 𝕄, ∀ n, FixesAll (τ n) S ∧ (∀ e : B, image (τ n) e = b n e) ∧
      ∀ e ∈ A, image (τ n) e = image (τ 0) e

/-- `A` and `B` are **independent** over `S`: the type of `A` over `S ∪ B` does not fork over `S`.
That is, for each small set `B' ⊇ B` there is a set with the same type over `S ∪ B` as `A` whose
type over `S ∪ B'` does not divide over `S`. (In simple theories this is the independence of
Definition 16.5, because there a type forks if and only if it divides.) -/
def Independent (A S B : Set (Hyp L 𝕄)) : Prop :=
  ∀ B' : Set (Hyp L 𝕄), Small.{l} B' → B ⊆ B' →
    ∃ σ : 𝕄 ≃[L] 𝕄, FixesAll σ (S ∪ B) ∧ NotDivides (image σ '' A) S B'

/-! ### The SU-rank -/

/-- The type of `E` over `A` has **SU-rank at least `n`**. This is always true for `n = 0`. The rank
is at least `n + 1` if there is a small set `B ⊇ A` such that the type of `E` over `B` forks over
`A` and has rank at least `n`. (Definition 13.5, for types of finite tuples of elements over sets of
elements. The definition there speaks of all forking extensions of the type. They are the types of
conjugates of `E` over `A`, and an automorphism over `A` maps such a conjugate to `E`.) -/
def SURankGE : ℕ → Set (Hyp L 𝕄) → Set (Hyp L 𝕄) → Prop
  | 0, _, _ => True
  | n + 1, E, A => ∃ B : Set (Hyp L 𝕄),
      Small.{l} B ∧ A ⊆ B ∧ ¬ Independent E A B ∧ SURankGE n E B

/-- The **SU-rank** of the type of `E` over `A`, as an element of `ℕ∞`: the least upper bound of the
numbers `n` such that the rank is at least `n`. All infinite ranks have the value `∞` here. -/
noncomputable def suRank (E A : Set (Hyp L 𝕄)) : ℕ∞ :=
  ⨆ n ∈ {n : ℕ | SURankGE n E A}, (n : ℕ∞)

/-! ### Strong types and canonical bases -/

variable {γ δ : Type l}

variable (L) in
/-- The tuples `a` and `b` have the **same type** over the set `C`: they satisfy the same formulas
with parameters from `C`. -/
def SameTypeOver (C : Set 𝕄) (a b : γ → 𝕄) : Prop :=
  ∀ φ : L.Formula (γ ⊕ C),
    φ.Realize (Sum.elim a fun c => (c : 𝕄)) ↔ φ.Realize (Sum.elim b fun c => (c : 𝕄))

variable (L) in
/-- The tuples `a` and `b` have the **same Lascar strong type** over the set `B`: there is a finite
chain of tuples from `a` to `b` such that any two neighbours have the same type over some elementary
substructure of `𝕄` that contains `B`. (Definition 9.5 and Proposition 9.11.) -/
def SameLascarType (B : Set 𝕄) : (γ → 𝕄) → (γ → 𝕄) → Prop :=
  Relation.EqvGen fun a b =>
    ∃ N : L.ElementarySubstructure 𝕄, B ⊆ N ∧ SameTypeOver L (N : Set 𝕄) a b

variable (L) in
/-- The strong type of `a` over `B`, given by the pair `p = (a, B)`, and that of `a'` over `B'`,
given by `q = (a', B')`, have a **common nonforking extension**: some tuple `d` realizes both of
them and is independent from `B'` over `B` and from `B` over `B'`. -/
def HaveCommonExtension (p q : (γ → 𝕄) × Set 𝕄) : Prop :=
  ∃ d : γ → 𝕄, SameLascarType L p.2 p.1 d ∧ SameLascarType L q.2 q.1 d ∧
    Independent (L := L) (elements (Set.range d)) (elements p.2) (elements q.2) ∧
    Independent (L := L) (elements (Set.range d)) (elements q.2) (elements p.2)

variable (L) in
/-- Two strong types over small sets are **parallel**: there is a finite chain of strong types over
small sets from the first one to the second one such that any two neighbours have a common
nonforking extension. (Definition 17.1, where this is called the amalgamation class. There the chain
may also contain types over hyperimaginaries. This gives the same relation, because one can pass to
nonforking extensions over models.) -/
def Parallel : (γ → 𝕄) × Set 𝕄 → (γ → 𝕄) × Set 𝕄 → Prop :=
  Relation.TransGen fun p q => Small.{l} p.2 ∧ Small.{l} q.2 ∧ HaveCommonExtension L p q

/-- The hyperimaginary `e` is a **canonical base** of the strong type of `a` over `B`: an
automorphism fixes `e` if and only if it maps this strong type to a parallel one. (Definitions 17.8
and 17.13.) -/
def IsCanonicalBase (e : Hyp L 𝕄) (a : γ → 𝕄) (B : Set 𝕄) : Prop :=
  ∀ σ : 𝕄 ≃[L] 𝕄, image σ e = e ↔ Parallel L (σ ∘ a, σ '' B) (a, B)

/-! ### Curves and linearity -/

variable (L) in
/-- The set `D` of tuples is **`k`-linear**: if `a` and `b` belong to `D`, and `B` is a small set
such that the type of the pair `(a, b)` over `B` has SU-rank `1`, then the canonical base of the
strong type of `(a, b)` over `B` has SU-rank at most `k` over `∅`. (B. Kim, Definition 3.2, for
`k ≥ 1`.) -/
def IsLinear (k : ℕ) (D : Set (γ → 𝕄)) : Prop :=
  ∀ a ∈ D, ∀ b ∈ D, ∀ B : Set 𝕄, Small.{l} B →
    suRank (L := L) (elements (Set.range (Sum.elim a b))) (elements B) = 1 →
      ∀ e : Hyp L 𝕄, IsCanonicalBase e (Sum.elim a b) B → suRank {e} ∅ ≤ k

variable (L) in
/-- The strong type of `c` over `B` is a **curve** on the type of the tuple `p` over `A`: `B` is a
small set that contains `A`, the tuple `c` has the same type over `A` as `p`, and the type of `c`
over `B` has SU-rank `1`. -/
def IsCurve (A : Set 𝕄) (p c : γ → 𝕄) (B : Set 𝕄) : Prop :=
  Small.{l} B ∧ A ⊆ B ∧ SameTypeOver L A p c ∧
    suRank (L := L) (elements (Set.range c)) (elements B) = 1

/-! ### They agree with the definitions of the library

In the library a monster model is defined with a cardinal `κ` in place of "small", and saturation is
defined by complete types in a language with new constants. Here `κ` is the number of all cardinals
of sets in `Type l`; a set in `Type (l + 1)` is small if and only if it has fewer than `κ` elements.
The image of a hyperimaginary under an automorphism is defined in the library as a map on the
classes, and forking for sets of elements is defined by formulas. -/

section Monster

open Cardinal

/-- A monster model in the sense of `P0112b.Challenge` is a monster model in the sense of the
library. -/
theorem IsMonster.toLibrary [Nonempty 𝕄] (h : IsMonster L 𝕄) :
    L.IsMonster univ.{l, l + 1} 𝕄 := by
  classical
  refine ⟨⟨fun {ι} a ha => ?_⟩, fun {ι} a b hι hab => ?_⟩
  · have hs : Small.{l} (Set.range a) :=
      small_iff_mk_lt_univ.2 (mk_range_le.trans_lt ha)
    let : (constantsOn ι).Structure 𝕄 := constantsOn.structure a
    intro p
    -- the sentences of `p` as formulas with the variables `ι` for the parameters
    let c (σ : L[[ι]][[Unit]].Sentence) : L.Formula (ι ⊕ Unit) :=
      BoundedFormula.constantsVarsEquiv (Formula.equivSentence.symm σ)
    have hc (σ : L[[ι]][[Unit]].Sentence) (x : Unit → 𝕄) : (c σ).Realize (Sum.elim a x) ↔
        σ ∈ (L[[ι]].completeTheory 𝕄).typeOf x :=
      BoundedFormula.realize_constantsVarsEquiv.trans Theory.CompleteType.mem_typeOf.symm
    -- the same formulas with parameters from the range of `a`
    let g : ι ⊕ Unit → Fin 1 ⊕ Set.range a :=
      Sum.elim (fun i => .inr ⟨a i, i, rfl⟩) fun _ => .inl 0
    have hg (σ : L[[ι]][[Unit]].Sentence) (x : Fin 1 → 𝕄) :
        ((c σ).relabel g).Realize (Sum.elim x fun c => (c : 𝕄)) ↔
          σ ∈ (L[[ι]].completeTheory 𝕄).typeOf (fun _ : Unit => x 0) := by
      rw [Formula.realize_relabel, ← hc]
      refine iff_of_eq (congrArg _ (funext fun i => ?_))
      rcases i with i | i <;> rfl
    obtain ⟨x, hx⟩ := h.saturated (Set.range a) ((fun σ => (c σ).relabel g) '' {σ | σ ∈ p}) hs
      fun s hs => by
        obtain ⟨t, ht, rfl⟩ := Finset.subset_set_image_iff.1 hs
        obtain ⟨x, hx⟩ := p.exists_forall_mem_typeOf t ht
        refine ⟨fun _ => x (), fun ψ hψ => ?_⟩
        obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hψ
        exact (hg σ _).2 (hx σ hσ)
    have hx (σ : L[[ι]][[Unit]].Sentence) (hσ : σ ∈ p) :
        σ ∈ (L[[ι]].completeTheory 𝕄).typeOf (fun _ : Unit => x 0) :=
      (hg σ x).1 (hx _ ⟨σ, hσ, rfl⟩)
    refine ⟨inferInstance, fun _ => x 0, SetLike.ext fun σ => ⟨fun hσ => ?_, hx σ⟩⟩
    by_contra hn
    exact (Theory.CompleteType.not_mem_iff _ σ).1 (hx _ ((p.not_mem_iff σ).2 hn)) hσ
  · have : Small.{l} ι := small_iff_mk_lt_univ.2 hι
    let e := (equivShrink.{l} ι).symm
    obtain ⟨σ, hσ⟩ := h.homogeneous (a ∘ e) (b ∘ e) fun φ => by
      simpa only [Formula.realize_relabel] using hab (φ.relabel e)
    exact ⟨σ, fun i => by simpa [e] using congrFun hσ (equivShrink ι i)⟩

/-- A monster model in the sense of the library is a monster model in the sense of
`P0112b.Challenge`. -/
theorem IsMonster.ofLibrary (h : L.IsMonster univ.{l, l + 1} 𝕄) : IsMonster L 𝕄 := by
  classical
  refine ⟨fun A S hA hS => ?_, fun {ι} a b hab => ?_⟩
  · have hκ : ℵ₀ ≤ univ.{l, l + 1} := aleph0_lt_univ.le
    obtain ⟨x, hx⟩ := h.isSaturated.exists_realize_of_small hκ
      (lift_lt.2 (small_iff_mk_lt_univ.1 hA))
      (lift_mk_lt_of_finite (ι := Fin 1) hκ) (fun c : A => (c : 𝕄))
      ((fun φ => φ.relabel Sum.swap) '' S) fun s hs => by
        obtain ⟨t, ht, rfl⟩ := Finset.subset_set_image_iff.1 hs
        obtain ⟨x, hx⟩ := hS t ht
        refine ⟨x, fun ψ hψ => ?_⟩
        obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.1 hψ
        rw [Formula.realize_relabel, Sum.elim_swap]
        exact hx φ hφ
    refine ⟨x, fun φ hφ => ?_⟩
    have := hx _ ⟨φ, hφ, rfl⟩
    rwa [Formula.realize_relabel, Sum.elim_swap] at this
  · obtain ⟨σ, hσ⟩ := h.exists_equiv (a ∘ ULift.down.{l + 1}) (b ∘ ULift.down.{l + 1})
      (mk_lt_univ _) fun φ => by
        simpa only [Formula.realize_relabel] using hab (φ.relabel ULift.down)
    exact ⟨σ, funext fun i => hσ ⟨i⟩⟩

/-- Every theory with an infinite model has an infinite monster model. -/
theorem exists_isMonster {T : L.Theory} (M : Theory.ModelType.{l, l, l} T) [Infinite M] :
    ∃ 𝕄 : Theory.ModelType.{l, l, l + 1} T, Infinite 𝕄 ∧ IsMonster L 𝕄 :=
  let ⟨𝕄, h, h'⟩ := Theory.exists_isMonster_univ.{l, l} M
  ⟨𝕄, h, .ofLibrary h'⟩

end Monster

theorem elements_eq (A : Set 𝕄) : elements A = Hyperimaginary.ofSet L A := rfl

theorem image_eq_map (σ : 𝕄 ≃[L] 𝕄) (e : Hyp L 𝕄) : image σ e = e.map σ :=
  (Hyperimaginary.map_eq_of σ e).symm

theorem fixesAll_iff (σ : 𝕄 ≃[L] 𝕄) (A : Set (Hyp L 𝕄)) :
    FixesAll σ A ↔ FirstOrder.Language.FixesAll σ A := by
  simp only [FixesAll, image_eq_map]
  rfl

theorem indiscernibleOver_iff (S : Set (Hyp L 𝕄)) {B : Set (Hyp L 𝕄)} (b : ℕ → B → Hyp L 𝕄) :
    IndiscernibleOver S b ↔ FirstOrder.Language.IndiscernibleOver S b := by
  simp only [IndiscernibleOver, image_eq_map, fixesAll_iff]
  rfl

theorem notDivides_iff (A S B : Set (Hyp L 𝕄)) :
    NotDivides A S B ↔ FirstOrder.Language.NotDivides A S B := by
  simp only [NotDivides, image_eq_map, fixesAll_iff, indiscernibleOver_iff]
  rfl

theorem independent_iff (A S B : Set (Hyp L 𝕄)) :
    Independent A S B ↔ FirstOrder.Language.Independent A S B := by
  have h (σ : 𝕄 ≃[L] 𝕄) : image σ '' A = Hyperimaginary.map σ '' A :=
    Set.image_congr fun e _ => image_eq_map σ e
  simp only [Independent, fixesAll_iff, notDivides_iff, h]
  rfl

theorem suRankGE_iff {n : ℕ} {E A : Set (Hyp L 𝕄)} :
    SURankGE n E A ↔ Hyperimaginary.SURankGE n E A := by
  induction n generalizing A with
  | zero => exact Iff.rfl
  | succ n ih => simp only [SURankGE, Hyperimaginary.SURankGE, independent_iff, ih]

theorem suRank_eq (E A : Set (Hyp L 𝕄)) : suRank E A = Hyperimaginary.suRank E A := by
  simp only [suRank, Hyperimaginary.suRank, Set.mem_ofPred_eq, suRankGE_iff]

theorem haveCommonExtension_iff [BigMonster L Cardinal.univ.{l, l + 1} 𝕄] {p q : (γ → 𝕄) × Set 𝕄}
    (hp : Small.{l} p.2) (hq : Small.{l} q.2) :
    HaveCommonExtension L p q ↔ L.HaveCommonExtension p q := by
  have := smallerThan_univ_iff.2 hp
  have := smallerThan_univ_iff.2 hq
  simp only [HaveCommonExtension, independent_iff, elements_eq, independent_ofSet_iff]
  rfl

theorem parallel_iff [BigMonster L Cardinal.univ.{l, l + 1} 𝕄] {p q : (γ → 𝕄) × Set 𝕄} :
    Parallel L p q ↔ L.Parallel Cardinal.univ.{l, l + 1} p q := by
  refine iff_of_eq (congrArg (fun r => Relation.TransGen r p q) (funext₂ fun p q => propext ?_))
  rw [smallerThan_univ_iff, smallerThan_univ_iff]
  exact and_congr_right fun hp => and_congr_right fun hq => haveCommonExtension_iff hp hq

theorem isCanonicalBase_iff [BigMonster L Cardinal.univ.{l, l + 1} 𝕄] {e : Hyp L 𝕄} {a : γ → 𝕄}
    {B : Set 𝕄} : IsCanonicalBase e a B ↔ FirstOrder.Language.IsCanonicalBase e a B := by
  simp only [IsCanonicalBase, image_eq_map, parallel_iff]
  rfl

theorem isLinear_iff [BigMonster L Cardinal.univ.{l, l + 1} 𝕄] {k : ℕ} {D : Set (γ → 𝕄)} :
    IsLinear L k D ↔ P0112.IsLinear L D k := by
  simp only [IsLinear, suRank_eq, elements_eq, isCanonicalBase_iff]
  rfl

theorem isCurve_iff {A : Set 𝕄} {a : γ → 𝕄} {b : δ → 𝕄} {c : γ ⊕ δ → 𝕄} {B : Set 𝕄} :
    IsCurve L A (Sum.elim a b) c B ↔ P0112.IsCurve L A a b c B := by
  rw [IsCurve, suRank_eq]
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩, fun h =>
    ⟨h.small, h.subset, h.sameTypeOver, h.suRank_eq_one⟩⟩

/-! ### The theorems -/

variable {T : L.Theory} [Nonempty 𝕄] [𝕄 ⊨ T]

/-- **Kim's pseudolinearity conjecture.** Let `𝕄` be a monster model of a simple theory, and let `D`
be the set of all tuples with the same Lascar strong type over `∅` as the tuple `d`. If the type of
`d` over `∅` has SU-rank `1` and `D` is `k`-linear for some `k`, then `D` is `1`-linear. -/
theorem pseudolinearity_conjecture (hT : T.IsSimple) (h𝕄 : IsMonster L 𝕄) (d : γ → 𝕄)
    (hd : suRank (L := L) (elements (Set.range d)) ∅ = 1) (k : ℕ)
    (h : IsLinear L k {a | SameLascarType L ∅ d a}) :
    IsLinear L 1 {a | SameLascarType L ∅ d a} := by
  have := h𝕄.toLibrary.bigMonster
  rw [isLinear_iff] at h ⊢
  rw [suRank_eq, elements_eq] at hd
  exact P0112.pseudolinearity_conjecture hT h𝕄.toLibrary hd h

/-- **Curves on one type of pairs.** Let `𝕄` be a monster model of a simple theory, let `a` and `b`
be independent over the small set `A`, and let their types over `A` have SU-rank `1`. If the
SU-ranks over `A` of the canonical bases of all curves on the type of `(a, b)` over `A` have a
finite upper bound, then all of them are equal to `1`. -/
theorem suRank_canonicalBase_eq_one (hT : T.IsSimple) (h𝕄 : IsMonster L 𝕄) (A : Set 𝕄)
    (hA : Small.{l} A) (a : γ → 𝕄) (b : δ → 𝕄)
    (hab : Independent (L := L) (elements (Set.range a)) (elements A) (elements (Set.range b)))
    (ha : suRank (L := L) (elements (Set.range a)) (elements A) = 1)
    (hb : suRank (L := L) (elements (Set.range b)) (elements A) = 1)
    (h : ∃ k : ℕ, ∀ c B, IsCurve L A (Sum.elim a b) c B → ∀ e : Hyp L 𝕄, IsCanonicalBase e c B →
      suRank {e} (elements A) ≤ k) :
    ∀ c B, IsCurve L A (Sum.elim a b) c B → ∀ e : Hyp L 𝕄, IsCanonicalBase e c B →
      suRank {e} (elements A) = 1 := by
  have := h𝕄.toLibrary.bigMonster
  rw [independent_iff] at hab
  simp only [suRank_eq, isCurve_iff, isCanonicalBase_iff] at ha hb h ⊢
  obtain ⟨k, h⟩ := h
  exact fun c B hc e he => P0112.suRank_canonicalBase_eq_one hT h𝕄.toLibrary hab ha hb
    ⟨k, fun c B e hc he => h c B hc e he⟩ hc he

/-- **Canonical bases exist** in simple theories, for strong types of small tuples over small sets,
and their SU-rank over a set `S` does not depend on the choice. (Theorem 17.9, due to B. Hart,
B. Kim and A. Pillay.) -/
theorem exists_isCanonicalBase (hT : T.IsSimple) (h𝕄 : IsMonster L 𝕄) (a : γ → 𝕄) (B : Set 𝕄)
    (hB : Small.{l} B) : ∃ e : Hyp L 𝕄, IsCanonicalBase e a B ∧
      ∀ e' : Hyp L 𝕄, IsCanonicalBase e' a B → ∀ S, suRank {e'} S = suRank {e} S := by
  have := h𝕄.toLibrary.bigMonster
  have := hT.isSimpleIn (𝕄 := 𝕄)
  have : SmallerThan Cardinal.univ.{l, l + 1} γ := smallerThan_univ_iff.2 inferInstance
  have := smallerThan_univ_iff.2 hB
  obtain ⟨e, he⟩ := FirstOrder.Language.exists_isCanonicalBase L a B
  refine ⟨e, isCanonicalBase_iff.2 he, fun e' he' S => ?_⟩
  rw [suRank_eq, suRank_eq]
  exact (isCanonicalBase_iff.1 he').suRank_eq he S

end P0112b
