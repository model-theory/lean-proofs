module

public import Formalized.Common.ThornForkingStable
public import Formalized.Common.ThornIndependence
public import Formalized.P0041.Thorn
public import Formalized.P0041.Thorn.Independence
import Formalized.Common.Monster.Size
import Formalized.Common.NSOP1.ForkingCalculus
import Formalized.Common.Rounded.Simple
import Mathlib.Analysis.Normed.Field.Lemmas

/-!
# A simple theory in which forking and thorn-forking are different

The theorems of `P0041b.Challenge` with their proofs. This file has three parts: the definitions of
`P0041b.Challenge` that are written for that file, word for word; proofs that they agree with the
definitions of the library in `Formalized.Common.Forking` and `Formalized.Common.ThornForking`; and
the theorems, which are proved in `Formalized.P0041.Thorn` and in the files that it imports. The
definition of simple theories is that of the library. The comparison of the two files checks that it
is the same as in `P0041b.Challenge`.

The second part also contains the four theorems to which the explanations in `P0041b.Challenge`
refer. They are not compared.

* `P0041b.exists_isMonster`: every theory with an infinite model has an infinite monster model of
  the kind that is used here.
* `P0041b.thornDivides_iff_exists_finite`: in the definition of thorn-dividing, a finite set of
  additional parameters is enough.
* `P0041b.adler_iff_not_thornForks`: thorn-forking is the notion that H. Adler defines by algebraic
  closures in `T^eq`.
* `P0041b.thornForks_iff_forks_of_isStable`: in stable theories thorn-forking is the same as
  forking.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

/-! ### The definitions of `P0041b.Challenge` -/

namespace P0041b

/-! ### Monster models -/

section

variable (L : Language.{0, 0}) (𝕄 : Type 1) [L.Structure 𝕄]

/-- The structure `𝕄` is a **monster model**: it is saturated and strongly homogeneous for small
sets. (Onshuus, Section 1.2, takes a saturated model of a cardinality `κ`. It has these properties
for sets with fewer than `κ` elements.) Every theory with an infinite model has an infinite monster
model of the kind that is defined here; this is proved in `Solution.lean`
(`P0041b.exists_isMonster`). -/
structure IsMonster : Prop where
  /-- Let `S` be a set of formulas in a single variable with parameters from a small set `A`. If any
  finitely many formulas in `S` have a common solution, then all of them have a common solution. -/
  saturated (A : Set 𝕄) (S : Set (L.Formula (Fin 1 ⊕ A))) : Small.{0} A →
    (∀ s : Finset (L.Formula (Fin 1 ⊕ A)), (s : Set (L.Formula (Fin 1 ⊕ A))) ⊆ S →
      ∃ a : Fin 1 → 𝕄, ∀ φ ∈ s, φ.Realize (Sum.elim a fun c => (c : 𝕄))) →
    ∃ a : Fin 1 → 𝕄, ∀ φ ∈ S, φ.Realize (Sum.elim a fun c => (c : 𝕄))
  /-- If two small tuples satisfy the same formulas, then some automorphism maps the first one to
  the second one. -/
  homogeneous {ι : Type} (a b : ι → 𝕄) : (∀ φ : L.Formula ι, φ.Realize a ↔ φ.Realize b) →
    ∃ σ : 𝕄 ≃[L] 𝕄, σ ∘ a = b

/-! ### Imaginaries -/

/-- A **sort of imaginaries**: a number `n` and an equivalence relation on the tuples of length `n`
that is definable without parameters. -/
structure ImaginarySort where
  /-- The length of the tuples. -/
  length : ℕ
  /-- The equivalence relation. The set of its classes is `Quotient rel`. -/
  rel : Setoid (Fin length → 𝕄)
  /-- The equivalence relation is definable without parameters. -/
  definable : (∅ : Set 𝕄).Definable L
    {x : Fin length ⊕ Fin length → 𝕄 | rel (x ∘ Sum.inl) (x ∘ Sum.inr)}

/-- An **imaginary** is a class of the equivalence relation of some sort. All imaginaries together
are the structure `𝕄^eq`. -/
structure Imaginary where
  /-- The sort. -/
  sort : ImaginarySort L 𝕄
  /-- The class. -/
  cls : Quotient sort.rel

end

variable {L : Language.{0, 0}} {𝕄 : Type 1} [L.Structure 𝕄]

/-- The image of the class `d` under the automorphism `σ`: if `d` is the class of the tuple `b`,
then the image is the class of `σ b`. (`Quotient.out` chooses a representative `b` of the class. The
image does not depend on the choice, because automorphisms preserve all relations that are definable
without parameters.) -/
noncomputable def image {S : ImaginarySort L 𝕄} (σ : 𝕄 ≃[L] 𝕄) (d : Quotient S.rel) :
    Quotient S.rel :=
  Quotient.mk _ (σ ∘ d.out)

/-- The **conjugates** of the imaginary `d` over `A ∪ E`, where `A` is a set of elements of `𝕄` and
`E` is a set of imaginaries: the images of `d` under the automorphisms that fix all members of `A`
and of `E`. In a monster model, if `A` and `E` are small, these are the realizations of the type of
`d` over `A ∪ E`. -/
def conjugates {S : ImaginarySort L 𝕄} (d : Quotient S.rel) (A : Set 𝕄) (E : Set (Imaginary L 𝕄)) :
    Set (Quotient S.rel) :=
  {d' | ∃ σ : 𝕄 ≃[L] 𝕄,
    (∀ x ∈ A, σ x = x) ∧ (∀ e ∈ E, image σ e.cls = e.cls) ∧ image σ d = d'}

/-! ### Dividing and forking -/

variable {α : Type} {n : ℕ}

variable (L) in
/-- The tuples `a` and `b` have the **same type** over the set `C`: they satisfy the same formulas
with parameters from `C`. -/
def SameTypeOver (C : Set 𝕄) (a b : α → 𝕄) : Prop :=
  ∀ φ : L.Formula (α ⊕ C),
    φ.Realize (Sum.elim a fun c => (c : 𝕄)) ↔ φ.Realize (Sum.elim b fun c => (c : 𝕄))

/-- The formula `φ(x; b)` **divides** over the set `C`: for some number `k` there is an infinite
sequence `c₀, c₁, c₂, …` of tuples with the same type as `b` over `C` such that no tuple satisfies
`k` of the formulas `φ(x; cᵢ)`. (E. Casanovas, *Stable and simple theories*, lecture notes, version
of 5 September 2007, Definition 3.6. There `k ≥ 2`. If `φ(x; b)` has a solution, then so have all
formulas `φ(x; cᵢ)`, and `k ≥ 2` follows.) -/
def Divides (φ : L.Formula (α ⊕ Fin n)) (b : Fin n → 𝕄) (C : Set 𝕄) : Prop :=
  ∃ (k : ℕ) (c : ℕ → Fin n → 𝕄), (∀ i, SameTypeOver L C (c i) b) ∧
    ∀ s : Finset ℕ, s.card = k → ¬ ∃ a : α → 𝕄, ∀ i ∈ s, φ.Realize (Sum.elim a (c i))

/-- The formula `φ(x; b)` **forks** over the set `C`: it implies a disjunction of finitely many
formulas `ψ₁(x; d₁), …, ψᵣ(x; dᵣ)` each of which divides over `C`. (Casanovas, Definition 4.3.) -/
def Forks (φ : L.Formula (α ⊕ Fin n)) (b : Fin n → 𝕄) (C : Set 𝕄) : Prop :=
  ∃ (r : ℕ) (m : Fin r → ℕ) (ψ : ∀ l, L.Formula (α ⊕ Fin (m l))) (d : ∀ l, Fin (m l) → 𝕄),
    (∀ l, Divides (ψ l) (d l) C) ∧
    ∀ a : α → 𝕄, φ.Realize (Sum.elim a b) → ∃ l, (ψ l).Realize (Sum.elim a (d l))

variable (L) in
/-- The type of the tuple `a` over the set `B` **divides** over the set `C`: it contains a formula
`φ(x; b)`, where `b` is a finite tuple from `B`, that divides over `C`. (Casanovas, Definition
4.1.) -/
def TypeDivides (a : α → 𝕄) (B C : Set 𝕄) : Prop :=
  ∃ (n : ℕ) (φ : L.Formula (α ⊕ Fin n)) (b : Fin n → 𝕄),
    (∀ i, b i ∈ B) ∧ φ.Realize (Sum.elim a b) ∧ Divides φ b C

variable (L) in
/-- The type of the tuple `a` over the set `B` **forks** over the set `C`: it contains a formula
`φ(x; b)`, where `b` is a finite tuple from `B`, that forks over `C`. (Casanovas, Definition 4.3 and
Remark 4.4 (3).) -/
def TypeForks (a : α → 𝕄) (B C : Set 𝕄) : Prop :=
  ∃ (n : ℕ) (φ : L.Formula (α ⊕ Fin n)) (b : Fin n → 𝕄),
    (∀ i, b i ∈ B) ∧ φ.Realize (Sum.elim a b) ∧ Forks φ b C

/-! ### Thorn-forking -/

/-- The tuple `a` satisfies the formula `ψ(x, d)`, where `d` is a class of the sort `S`: some
representative `b` of `d` satisfies `ψ(a; b)`. -/
def RealizeAt {S : ImaginarySort L 𝕄} (ψ : L.Formula (α ⊕ Fin S.length)) (a : α → 𝕄)
    (d : Quotient S.rel) : Prop :=
  ∃ b : Fin S.length → 𝕄, Quotient.mk _ b = d ∧ ψ.Realize (Sum.elim a b)

/-- The formula `ψ(x, d)` **strongly divides** over `A ∪ E`, where `A` is a set of elements of `𝕄`
and `E` is a set of imaginaries: there are infinitely many conjugates of `d` over `A ∪ E`, and for
some number `k` no tuple satisfies `k` of the formulas `ψ(x, d')`, where `d'` runs through the
conjugates of `d` over `A ∪ E`. (Onshuus, Definition 2.1.) -/
def StronglyDivides {S : ImaginarySort L 𝕄} (ψ : L.Formula (α ⊕ Fin S.length))
    (d : Quotient S.rel) (A : Set 𝕄) (E : Set (Imaginary L 𝕄)) : Prop :=
  (conjugates d A E).Infinite ∧
    ∃ k : ℕ, ∀ s : Finset (Quotient S.rel), s.card = k → (∀ d' ∈ s, d' ∈ conjugates d A E) →
      ¬ ∃ a : α → 𝕄, ∀ d' ∈ s, RealizeAt ψ a d'

/-- The formula `ψ(x, d)` **thorn-divides** over the set `A`: it strongly divides over `A ∪ E` for
some small set `E` of imaginaries. (Onshuus, Definition 2.1, where `E` is the set of the entries of
a tuple; by Section 1.2 there, all tuples are small. Finite sets `E` give the same notion; this is
proved in `Solution.lean`, `P0041b.thornDivides_iff_exists_finite`.) -/
def ThornDivides {S : ImaginarySort L 𝕄} (ψ : L.Formula (α ⊕ Fin S.length)) (d : Quotient S.rel)
    (A : Set 𝕄) : Prop :=
  ∃ E : Set (Imaginary L 𝕄), Small.{0} E ∧ StronglyDivides ψ d A E

/-- The formula `φ(x; b)` **thorn-forks** over the set `A`: it implies a disjunction of finitely
many formulas `ψ₁(x, d₁), …, ψᵣ(x, dᵣ)`, with imaginary parameters `d₁, …, dᵣ`, each of which
thorn-divides over `A`. (Onshuus, Definition 2.1.) -/
def ThornForks (φ : L.Formula (α ⊕ Fin n)) (b : Fin n → 𝕄) (A : Set 𝕄) : Prop :=
  ∃ (r : ℕ) (S : Fin r → ImaginarySort L 𝕄) (ψ : ∀ l, L.Formula (α ⊕ Fin (S l).length))
    (d : ∀ l, Quotient (S l).rel), (∀ l, ThornDivides (ψ l) (d l) A) ∧
    ∀ a : α → 𝕄, φ.Realize (Sum.elim a b) → ∃ l, RealizeAt (ψ l) a (d l)

variable (L) in
/-- The type of the tuple `a` over the set `B` **thorn-forks** over the set `C`: it contains a
formula `φ(x; b)`, where `b` is a finite tuple from `B`, that thorn-forks over `C`. (Onshuus, after
Remark 2.1.1.) -/
def TypeThornForks (a : α → 𝕄) (B C : Set 𝕄) : Prop :=
  ∃ (n : ℕ) (φ : L.Formula (α ⊕ Fin n)) (b : Fin n → 𝕄),
    (∀ i, b i ∈ B) ∧ φ.Realize (Sum.elim a b) ∧ ThornForks φ b C

/-! ### They agree with the definitions of the library

In the library a monster model is defined with a cardinal `κ` in place of "small", and saturation is
defined by complete types in a language with new constants. Here `κ` is the number of all cardinals
of sets in `Type`; a set in `Type 1` is small if and only if it has fewer than `κ` elements. -/

section Monster

open Cardinal

/-- A monster model in the sense of `P0041b.Challenge` is a monster model in the sense of the
library. -/
theorem IsMonster.toLibrary [Nonempty 𝕄] (h : IsMonster L 𝕄) : L.IsMonster univ.{0, 1} 𝕄 := by
  classical
  refine ⟨⟨fun {ι} a ha => ?_⟩, fun {ι} a b hι hab => ?_⟩
  · have hs : Small.{0} (Set.range a) :=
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
  · have : Small.{0} ι := small_iff_mk_lt_univ.2 hι
    let e := (equivShrink.{0} ι).symm
    obtain ⟨σ, hσ⟩ := h.homogeneous (a ∘ e) (b ∘ e) fun φ => by
      simpa only [Formula.realize_relabel] using hab (φ.relabel e)
    exact ⟨σ, fun i => by simpa [e] using congrFun hσ (equivShrink ι i)⟩

/-- A monster model in the sense of the library is a monster model in the sense of
`P0041b.Challenge`. -/
theorem IsMonster.ofLibrary (h : L.IsMonster univ.{0, 1} 𝕄) : IsMonster L 𝕄 := by
  classical
  refine ⟨fun A S hA hS => ?_, fun {ι} a b hab => ?_⟩
  · have hκ : ℵ₀ ≤ univ.{0, 1} := aleph0_lt_univ.le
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
  · obtain ⟨σ, hσ⟩ := h.exists_equiv (a ∘ ULift.down.{1}) (b ∘ ULift.down.{1})
      (mk_lt_univ _) fun φ => by
        simpa only [Formula.realize_relabel] using hab (φ.relabel ULift.down)
    exact ⟨σ, funext fun i => hσ ⟨i⟩⟩

/-- Every theory with an infinite model has an infinite monster model. -/
theorem exists_isMonster {T : L.Theory} (M : Theory.ModelType.{0, 0, 0} T) [Infinite M] :
    ∃ 𝕄 : Theory.ModelType.{0, 0, 1} T, Infinite 𝕄 ∧ IsMonster L 𝕄 :=
  let ⟨𝕄, h, h'⟩ := Theory.exists_isMonster_univ.{0, 0} M
  ⟨𝕄, h, .ofLibrary h'⟩

/-! #### Dividing and forking

In the library the sequences and the additional parameters may lie in an elementary extension. In a
monster model this makes no difference. -/

theorem divides_iff [Finite α] (h : L.IsMonster univ.{0, 1} 𝕄) {φ : L.Formula (α ⊕ Fin n)}
    {b : Fin n → 𝕄} {C : Set 𝕄} [Small.{0} C] : Divides φ b C ↔ φ.Divides b C :=
  ⟨fun ⟨k, c, hc, hk⟩ => Formula.divides_of_forall_sameTypeOver k c hc hk,
    fun hφ => h.isSaturated.exists_sameTypeOver_of_divides aleph0_lt_univ (mk_lt_univ C) hφ⟩

theorem forks_iff {m : ℕ} (h : L.IsMonster univ.{0, 1} 𝕄) {φ : L.Formula (Fin m ⊕ Fin n)}
    {b : Fin n → 𝕄} {C : Set 𝕄} [Small.{0} C] : Forks φ b C ↔ φ.Forks b C := by
  obtain ⟨κ, -, _, _, _⟩ := h.exists_bigMonster aleph0_lt_univ (lift_mk_lt_lift_univ L.Symbols)
    (A := C) (mk_lt_univ _)
  rw [forks_iff_exists_divides]
  simp only [Forks, divides_iff h]

theorem typeDivides_iff [Finite α] (h : L.IsMonster univ.{0, 1} 𝕄) {a : α → 𝕄} {B C : Set 𝕄}
    [Small.{0} C] : TypeDivides L a B C ↔ L.TypeDivides a B C := by
  simp only [TypeDivides, FirstOrder.Language.TypeDivides, divides_iff h]

theorem typeForks_iff {m : ℕ} (h : L.IsMonster univ.{0, 1} 𝕄) {a : Fin m → 𝕄} {B C : Set 𝕄}
    [Small.{0} C] : TypeForks L a B C ↔ L.TypeForks a B C := by
  simp only [TypeForks, FirstOrder.Language.TypeForks, forks_iff h]

end Monster

/-! #### Imaginaries

In the library an imaginary is a hyperimaginary with a special property, and the tuples may be
indexed by any finite set. -/

section Imaginaries

variable {S : ImaginarySort L 𝕄} {d d' : Quotient S.rel} {ψ : L.Formula (α ⊕ Fin S.length)}

/-- A sort of imaginaries as a sort of hyperimaginaries of the library. -/
def ImaginarySort.toLibrary (S : ImaginarySort L 𝕄) : HyperSort.{0, 0, 1, 0} L 𝕄 :=
  ⟨Fin S.length, S.rel, S.definable.typeDefinable⟩

/-- An imaginary as a hyperimaginary of the library. -/
def toLibrary (d : Quotient S.rel) : Hyperimaginary.{0, 0, 1, 0} L 𝕄 := ⟨S.toLibrary, d⟩

theorem isImaginary_toLibrary (d : Quotient S.rel) : (toLibrary d).IsImaginary :=
  ⟨inferInstanceAs (Finite (Fin S.length)), S.definable⟩

theorem toLibrary_inj : toLibrary d = toLibrary d' ↔ d = d' :=
  ⟨fun h => eq_of_heq (Hyperimaginary.mk.inj h).2, congrArg toLibrary⟩

theorem toLibrary_image (σ : 𝕄 ≃[L] 𝕄) (d : Quotient S.rel) :
    toLibrary (image σ d) = (toLibrary d).map σ :=
  (Hyperimaginary.map_eq_of σ (toLibrary d)).symm

theorem image_mk (σ : 𝕄 ≃[L] 𝕄) (b : Fin S.length → 𝕄) :
    image σ (Quotient.mk S.rel b) = Quotient.mk S.rel (σ ∘ b) :=
  toLibrary_inj.1 (toLibrary_image σ _)

/-- The formula `ψ(x, d)` as a formula of the library. -/
def toFormula (ψ : L.Formula (α ⊕ Fin S.length)) (d : Quotient S.rel) :
    ImaginaryFormula.{0, 0, 0, 0} L 𝕄 α :=
  ⟨toLibrary d, isImaginary_toLibrary d, ψ⟩

theorem holds_map_toFormula_iff (σ : 𝕄 ≃[L] 𝕄) (a : α → 𝕄) :
    ((toFormula ψ d).map σ).Holds a ↔ RealizeAt ψ a (image σ d) := by
  refine exists_congr fun b => and_congr_left' ?_
  exact Iff.trans (iff_of_eq (congrArg (toLibrary (Quotient.mk S.rel b) = ·)
    (toLibrary_image σ d).symm)) toLibrary_inj

theorem holds_toFormula_iff (a : α → 𝕄) : (toFormula ψ d).Holds a ↔ RealizeAt ψ a d :=
  exists_congr fun _ => and_congr_left' toLibrary_inj

end Imaginaries

/-! #### Thorn-forking -/

section Thorn

open Cardinal

variable {S : ImaginarySort L 𝕄} {d : Quotient S.rel} {ψ : L.Formula (α ⊕ Fin S.length)}
  {A : Set 𝕄} {E : Set (Imaginary L 𝕄)} {A' : Set (Hyperimaginary.{0, 0, 1, 0} L 𝕄)}

/-- The members of the set `E` as hyperimaginaries of the library. -/
def setToLibrary (E : Set (Imaginary L 𝕄)) : Set (Hyperimaginary.{0, 0, 1, 0} L 𝕄) :=
  (fun e => toLibrary e.cls) '' E

/-- An automorphism fixes the members of `A` and of `E` in the sense of `P0041b.Challenge` if and
only if it fixes them in the sense of the library. -/
theorem fixes_iff_fixesAll (σ : 𝕄 ≃[L] 𝕄) :
    ((∀ x ∈ A, σ x = x) ∧ ∀ e ∈ E, image σ e.cls = e.cls) ↔
      FixesAll σ (Hyperimaginary.ofElem '' A ∪ setToLibrary E) := by
  rw [fixesAll_union, fixesAll_image_ofElem_iff]
  refine and_congr_right' ((forall₂_congr fun e _ => ?_).trans Set.forall_mem_image.symm)
  rw [← toLibrary_image, toLibrary_inj]

/-- Strong dividing depends only on the automorphisms that fix the parameters. -/
theorem stronglyDivides_toFormula_iff
    (hA : ∀ σ : 𝕄 ≃[L] 𝕄, ((∀ x ∈ A, σ x = x) ∧ ∀ e ∈ E, image σ e.cls = e.cls) ↔ FixesAll σ A') :
    (toFormula ψ d).StronglyDivides A' ↔ StronglyDivides ψ d A E := by
  classical
  have hconj : (toLibrary d).conjugates A' = toLibrary '' conjugates d A E := by
    ext e
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨_, ⟨σ, ((hA σ).2 hσ).1, ((hA σ).2 hσ).2, rfl⟩, toLibrary_image σ d⟩
    · rintro ⟨_, ⟨σ, hσ, hσ', rfl⟩, rfl⟩
      exact ⟨σ, (hA σ).1 ⟨hσ, hσ'⟩, (toLibrary_image σ d).symm⟩
  refine and_congr ?_ (exists_congr fun k => ⟨fun hk s hs hsd ⟨a, ha⟩ => ?_,
    fun hk σ hσ hinj ⟨a, ha⟩ => ?_⟩)
  · change ((toLibrary d).conjugates A').Infinite ↔ _
    rw [hconj]
    exact Set.infinite_image_iff fun _ _ _ _ => toLibrary_inj.1
  · choose! σ hσ hσ' hσd using hsd
    let e := (s.equivFinOfCardEq hs).symm
    refine hk (fun i => σ (e i)) (fun i => (hA _).1 ⟨hσ _ (e i).2, hσ' _ (e i).2⟩)
      (fun i j hij => ?_) ⟨a, fun i => (holds_map_toFormula_iff _ a).2 ?_⟩
    · have hij : (toLibrary d).map (σ (e i)) = (toLibrary d).map (σ (e j)) := hij
      rw [← toLibrary_image, ← toLibrary_image, toLibrary_inj, hσd _ (e i).2, hσd _ (e j).2] at hij
      exact e.injective (Subtype.ext hij)
    · rw [hσd _ (e i).2]
      exact ha _ (e i).2
  · have hinj' : Function.Injective fun i => image (σ i) d := fun i j hij => hinj <| by
      change (toLibrary d).map (σ i) = (toLibrary d).map (σ j)
      rw [← toLibrary_image, ← toLibrary_image]
      exact congrArg _ hij
    refine hk (Finset.univ.image fun i => image (σ i) d) ?_ ?_ ⟨a, ?_⟩
    · rw [Finset.card_image_of_injective _ hinj', Finset.card_univ, Fintype.card_fin]
    · intro d' hd'
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hd'
      exact ⟨σ i, ((hA _).2 (hσ i)).1, ((hA _).2 (hσ i)).2, rfl⟩
    · intro d' hd'
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hd'
      exact (holds_map_toFormula_iff _ a).1 (ha i)

/-- Two formulas of the library with imaginary parameters strongly divide over the same sets if the
automorphisms have the same effect on them. -/
theorem stronglyDivides_of_forall_iff {χ χ' : ImaginaryFormula.{0, 0, 0, 0} L 𝕄 α}
    (hχ : χ.StronglyDivides A')
    (h₁ : ∀ σ τ : 𝕄 ≃[L] 𝕄, χ.param.map σ = χ.param.map τ ↔ χ'.param.map σ = χ'.param.map τ)
    (h₂ : ∀ (σ : 𝕄 ≃[L] 𝕄) (a : α → 𝕄), (χ.map σ).Holds a ↔ (χ'.map σ).Holds a) :
    χ'.StronglyDivides A' := by
  obtain ⟨hinf, k, hk⟩ := hχ
  refine ⟨?_, k, fun σ hσ hinj ⟨a, ha⟩ => hk σ hσ (fun i j hij => hinj ((h₁ _ _).1 hij))
    ⟨a, fun i => (h₂ _ a).2 (ha i)⟩⟩
  have hc : ∀ e ∈ χ.param.conjugates A', ∃ σ : 𝕄 ≃[L] 𝕄, FixesAll σ A' ∧ χ.param.map σ = e :=
    fun e he => he
  choose! σ hσ hσe using hc
  refine Set.infinite_of_injOn_mapsTo (f := fun e => χ'.param.map (σ e))
    (fun e he e' he' hee' => ?_) (fun e he => ⟨σ e, hσ e he, rfl⟩) hinf
  rw [← hσe e he, ← hσe e' he']
  exact (h₁ _ _).2 hee'

/-- Every formula of the library with an imaginary parameter is given by a formula in the sense of
`P0041b.Challenge`. -/
theorem exists_toFormula (χ : ImaginaryFormula.{0, 0, 0, 0} L 𝕄 α) :
    ∃ (S : ImaginarySort L 𝕄) (ψ : L.Formula (α ⊕ Fin S.length)) (d : Quotient S.rel),
      (∀ a, χ.Holds a ↔ RealizeAt ψ a d) ∧
        ∀ A' : Set (Hyperimaginary.{0, 0, 1, 0} L 𝕄), χ.StronglyDivides A' →
          (toFormula ψ d).StronglyDivides A' := by
  have := χ.isImaginary.1
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin χ.param.sort.Index
  let S : ImaginarySort L 𝕄 :=
    { length := n
      rel := χ.param.sort.rel.comap fun x : Fin n → 𝕄 => x ∘ e
      definable := χ.isImaginary.2.preimage_comp (Sum.map e e) }
  let ψ : L.Formula (α ⊕ Fin S.length) := χ.formula.relabel (Sum.map id e)
  let d : Quotient S.rel := Quotient.mk S.rel (χ.param.rep ∘ e.symm)
  have hrel (x y : χ.param.sort.Index → 𝕄) : Quotient.mk S.rel (x ∘ e.symm) =
      Quotient.mk S.rel (y ∘ e.symm) ↔ χ.param.sort.rel x y := by
    refine Quotient.eq.trans ?_
    change χ.param.sort.rel ((x ∘ e.symm) ∘ e) ((y ∘ e.symm) ∘ e) ↔ _
    rw [Function.comp_assoc, Function.comp_assoc, e.symm_comp_self, Function.comp_id,
      Function.comp_id]
  have hd (σ : 𝕄 ≃[L] 𝕄) :
      image σ d = Quotient.mk S.rel ((σ ∘ χ.param.rep) ∘ e.symm) := image_mk σ _
  have hψ (a : α → 𝕄) (x : χ.param.sort.Index → 𝕄) :
      ψ.Realize (Sum.elim a (x ∘ e.symm)) ↔ χ.formula.Realize (Sum.elim a x) := by
    rw [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_assoc, e.symm_comp_self]
    rfl
  have key (y : χ.param.sort.Index → 𝕄) (a : α → 𝕄) :
      (∃ b, χ.param.sort.rel b y ∧ χ.formula.Realize (Sum.elim a b)) ↔
        RealizeAt ψ a (Quotient.mk S.rel (y ∘ e.symm)) := by
    constructor
    · rintro ⟨b, hb, h⟩
      exact ⟨b ∘ e.symm, (hrel _ _).2 hb, (hψ a b).2 h⟩
    · rintro ⟨b, hb, h⟩
      have hb' : b = (b ∘ e) ∘ e.symm := by
        rw [Function.comp_assoc, e.self_comp_symm, Function.comp_id]
      rw [hb'] at hb h
      exact ⟨b ∘ e, (hrel _ _).1 hb, (hψ a _).1 h⟩
  refine ⟨S, ψ, d, fun a => (χ.holds_iff a).trans (key _ a), fun A' h =>
    stronglyDivides_of_forall_iff h (fun σ τ => ?_) fun σ a =>
      ((χ.holds_map_iff σ a).trans (key _ a)).trans ?_⟩
  · change _ ↔ (toLibrary d).map σ = (toLibrary d).map τ
    rw [← toLibrary_image, ← toLibrary_image, toLibrary_inj, hd, hd, hrel, Hyperimaginary.map_eq_of,
      Hyperimaginary.map_eq_of, Hyperimaginary.of_eq_of]
  · rw [holds_map_toFormula_iff, hd]

/-- **Finitely many additional parameters are enough**, and they may be elements of `𝕄`. -/
theorem StronglyDivides.exists_finite (h : L.IsMonster univ.{0, 1} 𝕄) [Small.{0} A] [Small.{0} E]
    (hψ : StronglyDivides ψ d A E) :
    ∃ D : Set 𝕄, D.Finite ∧ (toFormula ψ d).StronglyDivides
      (Hyperimaginary.ofElem '' A ∪ Hyperimaginary.ofElem '' D) := by
  have : Small.{0} (setToLibrary E) := inferInstanceAs (Small.{0} (_ '' E))
  exact ((stronglyDivides_toFormula_iff fixes_iff_fixesAll).2 hψ).exists_finite_real h

/-- An element of `𝕄` as an imaginary: the class of a tuple of length one, modulo equality. -/
theorem exists_imaginary (x : 𝕄) :
    ∃ e : Imaginary L 𝕄, ∀ σ : 𝕄 ≃[L] 𝕄, image σ e.cls = e.cls ↔ σ x = x := by
  let S : ImaginarySort L 𝕄 :=
    { length := 1
      rel := ⟨Eq, eq_equivalence⟩
      definable := by
        rw [Set.empty_definable_iff]
        refine ⟨(Term.var (Sum.inl 0)).equal (Term.var (Sum.inr 0)), ?_⟩
        ext x
        refine Iff.trans ?_ (Formula.realize_equal ..).symm
        exact ⟨fun h => congrFun h 0, fun h => funext fun i => by rwa [Subsingleton.elim i 0]⟩ }
  refine ⟨⟨S, Quotient.mk S.rel fun _ => x⟩, fun σ => ?_⟩
  rw [image_mk]
  exact ⟨fun h => congrFun (Quotient.exact h : σ ∘ (fun _ : Fin 1 => x) = fun _ => x) (0 : Fin 1),
    fun h => congrArg _ (funext fun _ => h)⟩

/-- In the definition of thorn-dividing, a finite set of additional parameters is enough. -/
theorem exists_finite_of_toFormula {D : Set 𝕄} (hD : D.Finite)
    (hψ : (toFormula ψ d).StronglyDivides
      (Hyperimaginary.ofElem '' A ∪ Hyperimaginary.ofElem '' D)) :
    ∃ E : Set (Imaginary L 𝕄), E.Finite ∧ StronglyDivides ψ d A E := by
  choose f hf using exists_imaginary (L := L) (𝕄 := 𝕄)
  refine ⟨f '' D, hD.image f, (stronglyDivides_toFormula_iff fun σ => ?_).1 hψ⟩
  rw [fixesAll_union, fixesAll_image_ofElem_iff, fixesAll_image_ofElem_iff, Set.forall_mem_image]
  simp only [hf]

theorem thornDivides_toFormula_iff (h : L.IsMonster univ.{0, 1} 𝕄) [Small.{0} A] :
    (toFormula ψ d).ThornDivides (Hyperimaginary.ofElem '' A) ↔ ThornDivides ψ d A := by
  constructor
  · intro hψ
    obtain ⟨D, hD, hψ⟩ := (ImaginaryFormula.thornDivides_iff h).1 hψ
    obtain ⟨E, hE, hψ⟩ := exists_finite_of_toFormula hD hψ
    have := hE.to_subtype
    exact ⟨E, inferInstance, hψ⟩
  · rintro ⟨E, _, hψ⟩
    obtain ⟨D, hD, hψ⟩ := hψ.exists_finite h
    exact (ImaginaryFormula.thornDivides_iff h).2 ⟨D, hD, hψ⟩

theorem thornForks_iff (h : L.IsMonster univ.{0, 1} 𝕄) {φ : L.Formula (α ⊕ Fin n)}
    {b : Fin n → 𝕄} [Small.{0} A] : ThornForks φ b A ↔ φ.ThornForks b A := by
  constructor
  · rintro ⟨r, S, ψ, d, hψ, hφ⟩
    refine ⟨Set.range fun l => toFormula (ψ l) (d l), Set.finite_range _, ?_, fun a ha => ?_⟩
    · rintro _ ⟨l, rfl⟩
      exact (thornDivides_toFormula_iff h).2 (hψ l)
    · obtain ⟨l, hl⟩ := hφ a ha
      exact ⟨_, ⟨l, rfl⟩, (holds_toFormula_iff a).2 hl⟩
  · rintro ⟨Ψ, hΨ, hdiv, hφ⟩
    have := hΨ.to_subtype
    obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin Ψ
    choose S ψ d hd hψ using fun χ : ImaginaryFormula.{0, 0, 0, 0} L 𝕄 α => exists_toFormula χ
    refine ⟨r, fun l => S (e.symm l), fun l => ψ (e.symm l), fun l => d (e.symm l), fun l => ?_,
      fun a ha => ?_⟩
    · obtain ⟨E, hE, hE', hs⟩ := hdiv _ (e.symm l).2
      exact (thornDivides_toFormula_iff h).1 ⟨E, hE, hE', hψ _ _ hs⟩
    · obtain ⟨χ, hχ, hχa⟩ := hφ a ha
      refine ⟨e ⟨χ, hχ⟩, ?_⟩
      beta_reduce
      rw [e.symm_apply_apply]
      exact (hd χ a).1 hχa

/-- **The definition of thorn-forking in `P0041b.Challenge` agrees with that of the library.** -/
theorem typeThornForks_iff (h : L.IsMonster univ.{0, 1} 𝕄) {a : α → 𝕄} {B C : Set 𝕄} [Small.{0} B]
    [Small.{0} C] : TypeThornForks L a B C ↔ L.TypeThornForks a B C := by
  rw [typeThornForks_iff_exists_formula h]
  simp only [TypeThornForks, thornForks_iff h]

/-! #### The definition of thorn-forking is the usual one -/

/-- **Finitely many additional parameters are enough** in the definition of thorn-dividing. -/
theorem thornDivides_iff_exists_finite [Nonempty 𝕄] (h : IsMonster L 𝕄) [Small.{0} A] :
    ThornDivides ψ d A ↔ ∃ E : Set (Imaginary L 𝕄), E.Finite ∧ StronglyDivides ψ d A E := by
  refine ⟨fun ⟨E, _, hψ⟩ => ?_, fun ⟨E, hE, hψ⟩ => ?_⟩
  · obtain ⟨D, hD, hψ⟩ := hψ.exists_finite h.toLibrary
    exact exists_finite_of_toFormula hD hψ
  · have := hE.to_subtype
    exact ⟨E, inferInstance, hψ⟩

/-- **Adler's definition.** The type of the tuple `a` over `B ∪ C` does not thorn-fork over `C` if
and only if `a` and `B` are independent over `C` in the sense of H. Adler, *A geometric introduction
to forking and thorn-forking*, J. Math. Log. 9 (2009), 1–20, Section 4. This relation, in Lean
`ThornIndependent`, is defined by algebraic closures in `𝕄^eq`, without formulas; see
`Formalized.Common.ThornIndependence`. -/
theorem adler_iff_not_thornForks [Nonempty 𝕄] (h : IsMonster L 𝕄) (a : α → 𝕄) (B C : Set 𝕄)
    [Small.{0} B] [Small.{0} C] :
    ThornIndependent (L := L) (Hyperimaginary.ofElem '' Set.range a) (Hyperimaginary.ofElem '' C)
      (Hyperimaginary.ofElem '' B) ↔ ¬ TypeThornForks L a (B ∪ C) C :=
  (thornIndependent_iff_not_typeThornForks h.toLibrary).trans
    (typeThornForks_iff h.toLibrary).not.symm

/-- **Stable theories.** In a stable theory the type of a finite tuple `a` over `B` thorn-forks over
`C` if and only if it forks over `C`. (A. Onshuus, *Properties and consequences of
thorn-independence*, Corollary 5.1.3 in arXiv:math/0205004v2.) -/
theorem thornForks_iff_forks_of_isStable {T : L.Theory} (hT : T.IsStable) [Nonempty 𝕄] [𝕄 ⊨ T]
    (h : IsMonster L 𝕄) {m : ℕ} (a : Fin m → 𝕄) (B C : Set 𝕄) [Small.{0} B] [Small.{0} C] :
    TypeThornForks L a B C ↔ TypeForks L a B C := by
  rw [typeThornForks_iff h.toLibrary, typeForks_iff h.toLibrary]
  exact hT.typeThornForks_iff_typeForks h.toLibrary

end Thorn

/-! ### The theorems -/

section

open Cardinal Rounded

/-- The theory of rounded distances on the line, in Lean `Rounded.line.theory`, has the properties
of the counterexample. -/
theorem line_theory (𝕄 : Theory.ModelType.{0, 0, 1} line.theory) (h𝕄 : IsMonster line.lang 𝕄) :
    (∀ M : line.lang.ElementarySubstructure 𝕄, Small.{0} M →
      ∃ (N : line.lang.ElementarySubstructure 𝕄) (a : Fin 1 → 𝕄), Small.{0} N ∧ M ≤ N ∧
        TypeDivides line.lang a N M ∧ ¬ TypeThornForks line.lang a N M) ∧
    ∀ (α : Type) (a : α → 𝕄) (B C : Set 𝕄), Small.{0} B → Small.{0} C →
      (¬ TypeThornForks line.lang a (B ∪ C) C ↔
        (Substructure.closure line.lang (Set.range a) : Set 𝕄) ∩ Substructure.closure line.lang B ⊆
          Substructure.closure line.lang C) := by
  have h := h𝕄.toLibrary
  refine ⟨fun M _ => ?_, fun α a B C _ _ => ?_⟩
  · obtain ⟨N, a, hN, hMN, ha, ha'⟩ := P0041.exists_line_typeDivides_not_typeThornForks h M
    have : Small.{0} (N : Set 𝕄) := hN
    have : Small.{0} (M : Set 𝕄) := ‹Small.{0} M›
    exact ⟨N, fun _ => a, hN, hMN, (typeDivides_iff h).2 ha, (typeThornForks_iff h).not.2 ha'⟩
  · obtain ⟨F, hF⟩ := line.isRounded_of_model 𝕄
    rw [typeThornForks_iff h, P0041.not_typeThornForks_iff id (NormedField.exists_lt_norm ℝ) h hF]
    simp only [P0041.coe_closure_eq_gen hF]
    refine ⟨fun hABC x hx => hABC ⟨hx.1, ?_⟩, ?_⟩
    · exact (F.closed_gen _).gen_subset (Set.subset_union_left.trans (F.subset_gen _)) hx.2
    · -- the closed set that is generated by `B ∪ C` is the union of those of `B` and of `C`
      rintro hABC x ⟨hxa, y, hy | hy, u, rfl⟩
      exacts [hABC ⟨hxa, y, hy, u, rfl⟩, ⟨y, hy, u, rfl⟩]

/-- The theory of rounded distances on the line has infinite monster models. -/
theorem exists_monster_line :
    ∃ 𝕄 : Theory.ModelType.{0, 0, 1} line.theory, Infinite 𝕄 ∧ IsMonster line.lang 𝕄 := by
  obtain ⟨M, _, hM, _⟩ := line.exists_infinite_model
  have : Infinite (Theory.ModelType.of line.theory M) := hM
  exact exists_isMonster (.of line.theory M)

end

/-- **The answer to the question is no.** It is not true that in all complete simple theories, for
all finite tuples `a` and all small sets `C ⊆ B` in a monster model, the type of `a` over `B` forks
over `C` if and only if it thorn-forks over `C`. -/
theorem not_all_simple_forks_iff_thornForks :
    ¬ ∀ (L : Language.{0, 0}) (T : L.Theory), T.IsComplete → T.IsSimple →
      ∀ 𝕄 : Theory.ModelType.{0, 0, 1} T, IsMonster L 𝕄 →
        ∀ (n : ℕ) (a : Fin n → 𝕄) (B C : Set 𝕄), Small.{0} B → C ⊆ B →
          (TypeForks L a B C ↔ TypeThornForks L a B C) := by
  intro h
  obtain ⟨𝕄, -, h𝕄⟩ := exists_monster_line
  -- a small elementary submodel `M`
  obtain ⟨M, -, hM⟩ := h𝕄.toLibrary.isSaturated.exists_elementarySubstructure
    Cardinal.aleph0_lt_univ (Cardinal.lift_mk_lt_lift_univ Rounded.line.lang.Symbols)
    (A := (∅ : Set 𝕄)) (Cardinal.mk_lt_univ _)
  obtain ⟨N, a, hN, hMN, ⟨n, φ, b, hb, hφ, hd⟩, ha⟩ :=
    (line_theory 𝕄 h𝕄).1 M (Cardinal.small_iff_mk_lt_univ.2 hM)
  -- a formula that divides forks
  exact ha ((h _ _ Rounded.line.isComplete_theory Rounded.line.isSimple_theory 𝕄 h𝕄 1 a N M hN
    hMN).1 ⟨n, φ, b, hb, hφ, 1, fun _ => n, fun _ => φ, fun _ => b, fun _ => hd,
      fun _ hx => ⟨0, hx⟩⟩)

/-- **The counterexample.** There is a complete simple theory `T` in a countable language that has
infinite monster models and the following two properties in every monster model.

* For every small elementary submodel `M` there are a small elementary submodel `N` that contains
  `M` and an element `a` such that the type of `a` over `N` divides over `M`, but does not
  thorn-fork over `M`.
* Let `a` be a small tuple, and let `B` and `C` be small sets. The type of `a` over `B ∪ C` does not
  thorn-fork over `C` if and only if every common element of the substructures that are generated by
  `a` and by `B` lies in the substructure that is generated by `C`.

In the proof, the elements of a model have positions on lines, and the language contains the
distances between elements of the same line in rounded form. The element `a` has the position of an
element `b` of `N` whose line contains no element of `M`. The formula which says that `x` and `b`
have the rounded distance `0` divides over `M`, because `b` has infinitely many conjugates over `M`
on different lines. It does not strongly divide over `M`, because `b` also has infinitely many
conjugates over `M` that lie very close to `b`, and `a` satisfies the formula for all of them. The
proof has to consider all other formulas and all additional parameters as well. -/
theorem exists_simple_divides_not_thornForks :
    ∃ (L : Language.{0, 0}) (T : L.Theory), Countable L.Symbols ∧ T.IsComplete ∧ T.IsSimple ∧
      (∃ 𝕄 : Theory.ModelType.{0, 0, 1} T, Infinite 𝕄 ∧ IsMonster L 𝕄) ∧
      ∀ 𝕄 : Theory.ModelType.{0, 0, 1} T, IsMonster L 𝕄 →
        (∀ M : L.ElementarySubstructure 𝕄, Small.{0} M →
          ∃ (N : L.ElementarySubstructure 𝕄) (a : Fin 1 → 𝕄), Small.{0} N ∧ M ≤ N ∧
            TypeDivides L a N M ∧ ¬ TypeThornForks L a N M) ∧
        ∀ (α : Type) (a : α → 𝕄) (B C : Set 𝕄), Small.{0} B → Small.{0} C →
          (¬ TypeThornForks L a (B ∪ C) C ↔
            (Substructure.closure L (Set.range a) : Set 𝕄) ∩ Substructure.closure L B ⊆
              Substructure.closure L C) := by
  exact ⟨Rounded.line.lang, Rounded.line.theory, inferInstance, Rounded.line.isComplete_theory,
    Rounded.line.isSimple_theory, exists_monster_line, line_theory⟩

/-- **A type that thorn-forks also forks**, in every monster model. This was known (Onshuus, Section
5.1). So the question is only about the other direction. -/
theorem forks_of_thornForks [Nonempty 𝕄] (h𝕄 : IsMonster L 𝕄) (a : Fin n → 𝕄) (B C : Set 𝕄)
    (hB : Small.{0} B) (hC : Small.{0} C) (h : TypeThornForks L a B C) : TypeForks L a B C := by
  exact (typeForks_iff h𝕄.toLibrary).2 (((typeThornForks_iff h𝕄.toLibrary).1 h).typeForks
    h𝕄.toLibrary)

end P0041b
