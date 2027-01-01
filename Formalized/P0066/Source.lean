module

public import Formalized.Common.OMinimalCells
public import Formalized.P0066
public import Mathlib.FieldTheory.IsRealClosed.Real

/-!
# P0066: the conjecture and the answer in the terms of Conversano

The file `Formalized.P0066` shows that Conjecture 4.1 of A. Conversano, *Nilpotent groups, o-minimal
Euler characteristic, and linear algebraic groups*, J. Algebra 587 (2021), 295–309,
arXiv:1904.09738v2, is false. The theorem there speaks about structures on the real numbers, and it
uses the definable groups of `Formalized.Common.DefinableGroup` and the dimension `oDim` of
`Formalized.Common.ODim`, which is defined by projections. In this file we state the conjecture as
in the paper, for expansions of arbitrary real closed fields and with the usual definition of the
dimension by cells. We prove that the definitions agree in the case of the real numbers, and that
the conjecture is false.

## The definitions

In the paper, groups are definable with parameters in an o-minimal structure `M`, and it is assumed
that `M` expands a real closed field. The paper does not repeat the definitions of the basic
notions. We take them from a book in its references, L. van den Dries, *Tame topology and o-minimal
structures*, London Math. Soc. Lecture Note Ser. 248, Cambridge Univ. Press, 1998.

* `P0066.Source.IsOMinimal L M`: the structure `M` for the language `L` is o-minimal. This means
  that every definable subset of `M` is a finite union of points and intervals. Here the end points
  of an interval belong to `M ∪ {-∞, ∞}`.
* `P0066.Source.ExpandsField L M`: the order and the operations of the field `M` are definable
  without parameters.
* `P0066.Source.IsCell L d C`: the set `C ⊆ M ^ n` is a cell of dimension `d` (Chapter 3 of the
  book).
* `P0066.Source.HasDim L S d`: the set `S ⊆ M ^ n` has dimension `d`. This means that `d` is the
  largest dimension of a cell that is contained in `S` (Chapter 4 of the book).
* `P0066.Source.IsDefinableGroup L G`: the set `G ⊆ M ^ n` and its group operation are definable.
* `P0066.Source.IsDefinableSubgroup L H d`: the subgroup `H` of `G` is definable and has dimension
  `d`.

They differ from the book in two points.

* The book defines the cells in `M ^ n` by induction on `n`, beginning with the points and the
  intervals in `M`. Here the induction begins with `M ^ 0`, which has only one element. This makes
  no difference, by `P0066.Source.isCell_one_iff`.
* The empty set has the dimension `-∞` in the book. Here it has no dimension.

## Main results

* `P0066.Source.isOMinimal_iff`: the definition of o-minimal structures agrees with that in the
  library PaperLib, which is used in `Formalized.P0066`.
* `P0066.Source.hasDim_iff`: in an o-minimal expansion of the field of real numbers, the dimension
  of a nonempty definable set `S` is `oDim S`.
* `P0066.Source.exists_counterexample`: there is an o-minimal expansion of the field of real numbers
  with a definable abelian torsion-free group of dimension two that has only one definable subgroup
  of dimension one.
* `P0066.Source.conjecture_4_1_false`: the conjecture is false. This follows from the existence of
  such a group, because a group of dimension two is not the product of a subgroup of dimension one
  with itself.
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language
open Real.OMinimalStructure (IsSmoothCell)

namespace P0066.Source

/-! ### The definitions -/

section Definitions

/-- The set `M ∪ {-∞, ∞}`. -/
abbrev Extended (M : Type*) : Type _ := WithBot (WithTop M)

/-- The interval `(a, b) = {x ∈ M | a < x < b}`, where `a` and `b` belong to `M ∪ {-∞, ∞}`. -/
def interval {M : Type*} [LT M] (a b : Extended M) : Set M :=
  {x | a < (x : Extended M) ∧ (x : Extended M) < b}

variable (L : Language) (M : Type*) [L.Structure M] [LinearOrder M]

/-- The structure `M` is **o-minimal**: every subset of `M` that is definable with parameters is a
finite union of points and intervals. -/
def IsOMinimal : Prop :=
  ∀ S : Set M, (univ : Set M).Definable₁ L S →
    ∃ (P : Finset M) (I : Finset (Extended M × Extended M)),
      S = (P : Set M) ∪ ⋃ J ∈ I, interval J.1 J.2

/-- The structure `M` **expands the ordered field** `M`: the order, the addition and the
multiplication are definable without parameters. -/
structure ExpandsField [Field M] : Prop where
  lt : (∅ : Set M).Definable L {v : Fin 2 → M | v 0 < v 1}
  add : (∅ : Set M).Definable L {v : Fin 3 → M | v 0 + v 1 = v 2}
  mul : (∅ : Set M).Definable L {v : Fin 3 → M | v 0 * v 1 = v 2}

variable {M} [TopologicalSpace M] {n : ℕ}

/-- The set `C(X)` of all definable continuous functions `f : X → M`, where `X ⊆ M ^ n`. The
functions are defined on `M ^ n` here, but only their values on `X` matter. -/
def IsContDefinable (X : Set (Fin n → M)) (f : (Fin n → M) → M) : Prop :=
  (univ : Set M).Definable L
    {z : Fin (n + 1) → M | Fin.init z ∈ X ∧ z (Fin.last n) = f (Fin.init z)} ∧ ContinuousOn f X

/-- The set `C(X) ∪ {-∞, ∞}`: the definable continuous functions on `X`, and the two constant
functions on `X` with the values `-∞` and `∞`. -/
def IsBound (X : Set (Fin n → M)) (f : (Fin n → M) → Extended M) : Prop :=
  (∃ g, IsContDefinable L X g ∧ ∀ x ∈ X, f x = (g x : Extended M)) ∨
    (∀ x ∈ X, f x = ⊥) ∨ ∀ x ∈ X, f x = ⊤

/-- **Cells.** The condition `IsCell L d C` says that the set `C ⊆ M ^ n` is a cell of dimension
`d`. In the book this is an `(i₁, …, iₙ)`-cell with `i₁ + ⋯ + iₙ = d`. -/
inductive IsCell : {n : ℕ} → ℕ → Set (Fin n → M) → Prop
  /-- The set `M ^ 0`, whose only element is the empty tuple, is a cell of dimension `0`. -/
  | point : IsCell 0 (univ : Set (Fin 0 → M))
  /-- Let `X` be a cell of dimension `d`, and let `f` be a definable continuous function on `X`.
  Then the graph of `f` is a cell of dimension `d`. -/
  | graph {n d : ℕ} {X : Set (Fin n → M)} {f : (Fin n → M) → M} :
      IsCell d X → IsContDefinable L X f →
        IsCell d {z : Fin (n + 1) → M | Fin.init z ∈ X ∧ z (Fin.last n) = f (Fin.init z)}
  /-- Let `X` be a cell of dimension `d`, and let `f < g` be functions in `C(X) ∪ {-∞, ∞}`. Then
  the set of all `(x, t)` with `x ∈ X` and `f x < t < g x` is a cell of dimension `d + 1`. -/
  | band {n d : ℕ} {X : Set (Fin n → M)} {f g : (Fin n → M) → Extended M} :
      IsCell d X → IsBound L X f → IsBound L X g → (∀ x ∈ X, f x < g x) →
        IsCell (d + 1) {z : Fin (n + 1) → M |
          Fin.init z ∈ X ∧ z (Fin.last n) ∈ interval (f (Fin.init z)) (g (Fin.init z))}

/-- **Dimension.** The dimension of a nonempty definable set `S ⊆ M ^ n` is the largest dimension of
a cell that is contained in `S`. -/
def HasDim (S : Set (Fin n → M)) (d : ℕ) : Prop :=
  IsGreatest {e | ∃ C, IsCell L e C ∧ C ⊆ S} d

omit [LinearOrder M] [TopologicalSpace M] in
/-- **Definable groups.** The set `G ⊆ M ^ n` is a group, and `G` and the graph of the group
operation `G × G → G` are definable with parameters. -/
def IsDefinableGroup (G : Set (Fin n → M)) [Group G] : Prop :=
  (univ : Set M).Definable L G ∧
    (univ : Set M).Definable L {z : (Fin n ⊕ Fin n) ⊕ Fin n → M |
      ∃ x y : G, z = Sum.elim (Sum.elim x y) ((x * y : G) : Fin n → M)}

/-- The subgroup `H` of the group `G ⊆ M ^ n` is definable with parameters and has dimension `d`. -/
def IsDefinableSubgroup {G : Set (Fin n → M)} [Group G] (H : Subgroup G) (d : ℕ) : Prop :=
  (univ : Set M).Definable L (Subtype.val '' (H : Set G)) ∧
    HasDim L (Subtype.val '' (H : Set G)) d

end Definitions

/-! ### The cells of dimension zero and one in `M` -/

section Line

variable {L : Language} {M : Type*} [L.Structure M] [LinearOrder M] [TopologicalSpace M] {d : ℕ}

theorem isCell_zero_iff {C : Set (Fin 0 → M)} : IsCell L d C ↔ d = 0 ∧ C = univ := by
  constructor
  · rintro ⟨⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact .point

/-- The cells in `M ^ 1` are the points and the intervals `(a, b)` with `a < b`. -/
theorem isCell_one_iff {C : Set (Fin 1 → M)} :
    IsCell L d C ↔ (d = 0 ∧ ∃ a : M, C = {x | x 0 = a}) ∨
      d = 1 ∧ ∃ a b : Extended M, a < b ∧ C = {x | x 0 ∈ interval a b} := by
  have hf (a : M) : IsContDefinable L (univ : Set (Fin 0 → M)) fun _ ↦ a := by
    refine ⟨?_, continuousOn_const⟩
    simp only [mem_univ, true_and]
    exact definableMap_iff_definable.1 (by fun_prop)
  have hb (a : Extended M) : IsBound L (univ : Set (Fin 0 → M)) fun _ ↦ a := by
    induction a using WithBot.recBotCoe with
    | bot => exact .inr (.inl fun _ _ ↦ rfl)
    | coe a =>
      induction a using WithTop.recTopCoe with
      | top => exact .inr (.inr fun _ _ ↦ rfl)
      | coe a => exact .inl ⟨_, hf a, fun _ _ ↦ rfl⟩
  constructor
  · rintro (_ | @⟨_, _, X, f, hX, -⟩ | @⟨_, _, X, f, g, hX, -, -, hfg⟩)
    · obtain ⟨rfl, rfl⟩ := isCell_zero_iff.1 hX
      exact .inl ⟨rfl, f Fin.elim0, ext fun z ↦ by simp [Subsingleton.elim (Fin.init z) Fin.elim0]⟩
    · obtain ⟨rfl, rfl⟩ := isCell_zero_iff.1 hX
      exact .inr ⟨rfl, f Fin.elim0, g Fin.elim0, hfg _ (mem_univ _),
        ext fun z ↦ by simp [Subsingleton.elim (Fin.init z) Fin.elim0]⟩
  · rintro (⟨rfl, a, rfl⟩ | ⟨rfl, a, b, hab, rfl⟩)
    · convert IsCell.graph .point (hf a) using 1
      ext z
      simp
    · convert IsCell.band .point (hb a) (hb b) fun _ _ ↦ hab using 1
      ext z
      simp

end Line

/-! ### O-minimality -/

theorem isOpenIntervalOrRay_iff_interval {M : Type*} [LinearOrder M] {S : Set M} :
    S.IsOpenIntervalOrRay ↔ ∃ a b : Extended M, S = interval a b := by
  have ht (x : M) : (x : Extended M) < ⊤ := WithBot.coe_lt_coe.2 (WithTop.coe_lt_top x)
  rw [Set.isOpenIntervalOrRay_iff]
  constructor
  · rintro (rfl | rfl | ⟨b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩)
    · exact ⟨⊥, ⊥, by ext x; simp [interval]⟩
    · exact ⟨⊥, ⊤, by ext x; simp [interval, ht]⟩
    · exact ⟨⊥, b, by ext x; simp [interval]⟩
    · exact ⟨a, ⊤, by ext x; simp [interval, ht]⟩
    · exact ⟨a, b, by ext x; simp [interval]⟩
  · rintro ⟨a, b, rfl⟩
    induction a using WithBot.recBotCoe with
    | bot =>
      induction b using WithBot.recBotCoe with
      | bot => exact .inl (by ext x; simp [interval])
      | coe b =>
        induction b using WithTop.recTopCoe with
        | top => exact .inr (.inl (by ext x; simp [interval, ht]))
        | coe b => exact .inr (.inr (.inl ⟨b, by ext x; simp [interval]⟩))
    | coe a =>
      induction a using WithTop.recTopCoe with
      | top => exact .inl (by ext x; simp [interval])
      | coe a =>
        induction b using WithBot.recBotCoe with
        | bot => exact .inl (by ext x; simp [interval])
        | coe b =>
          induction b using WithTop.recTopCoe with
          | top => exact .inr (.inr (.inr (.inl ⟨a, by ext x; simp [interval, ht]⟩)))
          | coe b => exact .inr (.inr (.inr (.inr ⟨a, b, by ext x; simp [interval]⟩)))

/-- The definition of an o-minimal structure agrees with that of PaperLib. -/
theorem isOMinimal_iff {L : Language} {M : Type*} [L.Structure M] [LinearOrder M] :
    IsOMinimal L M ↔ L.IsOMinimal M := by
  classical
  rw [FirstOrder.Language.isOMinimal_iff]
  refine forall₂_congr fun S _ ↦ ⟨?_, ?_⟩
  · rintro ⟨P, I, rfl⟩
    refine ⟨P, (fun J : Extended M × Extended M ↦ interval J.1 J.2) '' I, P.finite_toSet,
      I.finite_toSet.image _, ?_, by simp [sUnion_image]⟩
    rintro _ ⟨J, -, rfl⟩
    exact isOpenIntervalOrRay_iff_interval.2 ⟨_, _, rfl⟩
  · rintro ⟨P, ℐ, hP, hℐ, h, rfl⟩
    choose! f g hfg using fun J (hJ : J ∈ ℐ) ↦ isOpenIntervalOrRay_iff_interval.1 (h J hJ)
    refine ⟨hP.toFinset, hℐ.toFinset.image fun J ↦ (f J, g J), ?_⟩
    ext x
    simp only [mem_union, mem_sUnion, mem_iUnion, Finset.mem_image, Finite.mem_toFinset,
      Finite.coe_toFinset, exists_prop]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨J, hJ, hx⟩
      exact ⟨_, ⟨J, hJ, rfl⟩, hfg J hJ ▸ hx⟩
    · rintro ⟨_, ⟨J, hJ, rfl⟩, hx⟩
      exact ⟨J, hJ, by rw [hfg J hJ]; exact hx⟩

/-! ### Cells and dimension -/

section Dimension

variable {L : Language} [L.Structure ℝ] {n d : ℕ}

/-- The definable sets of an o-minimal expansion of the field of real numbers, as an o-minimal
structure in the sense of PaperLib. -/
def oMinimalStructure (hf : ExpandsField L ℝ) (ho : IsOMinimal L ℝ) : Real.OMinimalStructure :=
  ⟨_, (isOMinimal_iff.1 ho).isOMinimalCollection (hf.lt.mono (empty_subset _))
    (hf.add.mono (empty_subset _)) (hf.mul.mono (empty_subset _))⟩

theorem IsCell.of_eq {C C' : Set (Fin n → ℝ)} (hC : IsCell L d C) (h : C = C') :
    IsCell L d C' := h ▸ hC

/-- The cells of the textbook are the cells of PaperLib that are defined with continuous
functions. -/
theorem isCell_iff (hf : ExpandsField L ℝ) (ho : IsOMinimal L ℝ) {C : Set (Fin n → ℝ)} :
    IsCell L d C ↔ ∃ τ, (oMinimalStructure hf ho).IsSmoothCell 0 τ C ∧ τ.dim = d := by
  have ht (x : ℝ) : (x : Extended ℝ) < ⊤ := WithBot.coe_lt_coe.2 (WithTop.coe_lt_top x)
  constructor
  · intro hC
    induction hC with
    | point => exact ⟨.nil, .nil, rfl⟩
    | graph _ hf ih =>
      obtain ⟨τ, hτ, rfl⟩ := ih
      exact ⟨.graph τ, .graph hτ (hτ.isCellFunOn_zero_iff.2 hf), rfl⟩
    | @band n d X f g _ hf hg hfg ih =>
      obtain ⟨τ, hτ, rfl⟩ := ih
      obtain ⟨x, hx⟩ := hτ.nonempty
      refine ⟨.band τ, ?_, rfl⟩
      rcases hf with ⟨f', hf', hf⟩ | hf | hf
      · have hf' := hτ.isCellFunOn_zero_iff.2 hf'
        rcases hg with ⟨g', hg', hg⟩ | hg | hg
        · refine (IsSmoothCell.bandBounded hτ hf' (hτ.isCellFunOn_zero_iff.2 hg') fun x hx ↦ by
            simpa [hf x hx, hg x hx] using hfg x hx).of_eq ?_
          exact ext fun z ↦ and_congr_right fun hz ↦ by simp [interval, hf _ hz, hg _ hz]
        · exact absurd (hfg x hx) (by simp [hg x hx])
        · refine (IsSmoothCell.bandLower hτ hf').of_eq ?_
          exact ext fun z ↦ and_congr_right fun hz ↦ by simp [interval, hf _ hz, hg _ hz, ht]
      · rcases hg with ⟨g', hg', hg⟩ | hg | hg
        · refine (IsSmoothCell.bandUpper hτ (hτ.isCellFunOn_zero_iff.2 hg')).of_eq ?_
          exact ext fun z ↦ and_congr_right fun hz ↦ by simp [interval, hf _ hz, hg _ hz]
        · exact absurd (hfg x hx) (by simp [hg x hx])
        · refine (IsSmoothCell.bandOpen hτ).of_eq ?_
          exact ext fun z ↦ (and_iff_left_of_imp fun hz ↦ by
            simp [interval, hf _ hz, hg _ hz, ht]).symm
      · exact absurd (hfg x hx) (by simp [hf x hx])
  · rintro ⟨τ, hC, rfl⟩
    induction hC with
    | nil => exact .point
    | graph hB hf ih => exact .graph ih (hB.isCellFunOn_zero_iff.1 hf)
    | bandOpen hB ih =>
      exact (IsCell.band ih (f := fun _ ↦ ⊥) (g := fun _ ↦ ⊤) (.inr (.inl fun _ _ ↦ rfl))
        (.inr (.inr fun _ _ ↦ rfl)) fun _ _ ↦ bot_lt_top).of_eq
          (ext fun z ↦ by simp [interval, ht])
    | @bandLower n τ B f hB hf ih =>
      exact (IsCell.band ih (f := fun x ↦ (f x : Extended ℝ)) (g := fun _ ↦ ⊤)
        (.inl ⟨f, hB.isCellFunOn_zero_iff.1 hf, fun _ _ ↦ rfl⟩) (.inr (.inr fun _ _ ↦ rfl))
        fun _ _ ↦ ht _).of_eq (ext fun z ↦ by simp [interval, ht])
    | @bandUpper n τ B g hB hg ih =>
      exact (IsCell.band ih (f := fun _ ↦ ⊥) (g := fun x ↦ (g x : Extended ℝ))
        (.inr (.inl fun _ _ ↦ rfl)) (.inl ⟨g, hB.isCellFunOn_zero_iff.1 hg, fun _ _ ↦ rfl⟩)
        fun _ _ ↦ WithBot.bot_lt_coe _).of_eq (ext fun z ↦ by simp [interval])
    | @bandBounded n τ B f g hB hf hg hfg ih =>
      exact (IsCell.band ih (f := fun x ↦ (f x : Extended ℝ)) (g := fun x ↦ (g x : Extended ℝ))
        (.inl ⟨f, hB.isCellFunOn_zero_iff.1 hf, fun _ _ ↦ rfl⟩)
        (.inl ⟨g, hB.isCellFunOn_zero_iff.1 hg, fun _ _ ↦ rfl⟩)
        fun x hx ↦ by simpa using hfg x hx).of_eq (ext fun z ↦ by simp [interval])

/-- The dimension of a nonempty definable set `S` in the sense of the textbook is `oDim S`. -/
theorem hasDim_iff {S : Set (Fin n → ℝ)} (hf : ExpandsField L ℝ) (ho : IsOMinimal L ℝ)
    (hS : (univ : Set ℝ).Definable L S) (hne : S.Nonempty) : HasDim L S d ↔ oDim S = d := by
  have h := Real.OMinimalStructure.IsDefinable.isGreatest_oDim (D := oMinimalStructure hf ho) hS hne
  have h1 : {e | ∃ C, IsCell L e C ∧ C ⊆ S} = {e | ∃ τ C,
      (oMinimalStructure hf ho).IsSmoothCell 0 τ C ∧ C ⊆ S ∧ τ.dim = e} := by
    ext e
    simp only [isCell_iff hf ho, mem_ofPred_eq]
    exact ⟨fun ⟨C, ⟨τ, h1, h2⟩, h3⟩ ↦ ⟨τ, C, h1, h3, h2⟩,
      fun ⟨τ, C, h1, h3, h2⟩ ↦ ⟨C, ⟨τ, h1, h2⟩, h3⟩⟩
  rw [HasDim, h1]
  exact ⟨fun h2 ↦ h.unique h2, fun h2 ↦ h2 ▸ h⟩

end Dimension

/-! ### Definable groups -/

/-- Let `D` be a definable group in the sense of `Formalized.Common.DefinableGroup` in which every
element is represented by a single tuple. Then the set of these tuples is a definable group in the
sense of the paper. -/
theorem exists_mulEquiv {L : Language} [L.Structure ℝ] {Γ : Type*} [CommGroup Γ]
    (D : L.InterpGroup ℝ Γ) (hD : D.IsDefinableGroup) :
    ∃ (_ : CommGroup D.carrier) (e : D.carrier ≃* Γ),
      (∀ x : D.carrier, e x = D.proj x) ∧ IsDefinableGroup L D.carrier := by
  let e : D.carrier ≃ Γ := .ofBijective (fun x ↦ D.proj x)
    ⟨fun x y h ↦ Subtype.ext (hD x.2 y.2 h), fun γ ↦
      let ⟨x, hx, h⟩ := D.surjOn (mem_univ γ); ⟨⟨x, hx⟩, h⟩⟩
  let := e.commGroup
  have he (x y : D.carrier) : e (x * y) = e x * e y := map_mul e.mulEquiv x y
  refine ⟨inferInstance, e.mulEquiv, fun _ ↦ rfl, D.definable_carrier, ?_⟩
  refine (congrArg _ ?_).mp D.definable_mul
  ext z
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h⟩
    have h4 : (⟨_, h1⟩ : D.carrier) * ⟨_, h2⟩ = ⟨_, h3⟩ := e.injective ((he _ _).trans h)
    refine ⟨⟨_, h1⟩, ⟨_, h2⟩, ?_⟩
    rw [h4]
    ext ((i | i) | i) <;> rfl
  · rintro ⟨x, y, rfl⟩
    exact ⟨⟨x.2, y.2, (x * y).2⟩, (he x y).symm⟩

/-! ### The answer -/

/-- **The counterexample.** There is an o-minimal expansion of the field of real numbers, and in it
a definable group `G` that is abelian and torsion-free, that has dimension two, and that has only
one definable subgroup of dimension one. -/
theorem exists_counterexample :
    ∃ (L : Language.{0, 0}) (_ : L.Structure ℝ), ExpandsField L ℝ ∧ IsOMinimal L ℝ ∧
      ∃ (n : ℕ) (G : Set (Fin n → ℝ)) (_ : CommGroup G), IsDefinableGroup L G ∧ HasDim L G 2 ∧
        (∀ g : G, ∀ k : ℕ, k ≠ 0 → g ^ k = 1 → g = 1) ∧
        ∃ V : Subgroup G, ∀ H : Subgroup G, IsDefinableSubgroup L H 1 ↔ H = V := by
  obtain ⟨a, -, -, homin, h, -⟩ := P0066.exists_counterexample
  let := str a
  have hf : ExpandsField Lc ℝ :=
    ⟨(Dfn.le (.var 1) (.var 0)).not.congr fun _ ↦ not_le, dfn_rel .add, dfn_rel .mul⟩
  have ho : IsOMinimal Lc ℝ := isOMinimal_iff.2 homin
  obtain ⟨_, e, he, hG⟩ := exists_mulEquiv (interp a) (isDefinableGroup_interp a)
  have himg (H : Subgroup (interp a).carrier) : Subtype.val '' (H : Set (interp a).carrier) =
      {x | x ∈ (interp a).carrier ∧ (interp a).proj x ∈ e.mapSubgroup H} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, y, hy, he y⟩
    · rintro ⟨hx, y, hy, hxy⟩
      have : y = ⟨x, hx⟩ := e.injective (hxy.trans (he ⟨x, hx⟩).symm)
      exact ⟨⟨x, hx⟩, this ▸ hy, rfl⟩
  refine ⟨Lc, str a, hf, ho, _, _, _, hG, (hasDim_iff hf ho hG.1 ⟨_, (1 : (interp a).carrier).2⟩).2
    (oDim_interp a), fun g k hk hg ↦ ?_, e.mapSubgroup.symm (Gr.vert a), fun H ↦ ?_⟩
  · refine e.injective ((Gr.eq_one_of_pow _ k hk ?_).trans (map_one e).symm)
    rw [← map_pow, hg, map_one]
  · rw [e.mapSubgroup.eq_symm_apply, ← h]
    have hne : (Subtype.val '' (H : Set (interp a).carrier)).Nonempty := ⟨_, 1, H.one_mem, rfl⟩
    rw [IsDefinableSubgroup, himg] at *
    exact and_congr_right fun hH ↦ hasDim_iff hf ho hH hne

/-- **Conjecture 4.1 of Conversano is false.** The conjecture says: let `M` be an o-minimal
expansion of a real closed field, and let `G` be a group definable in `M` that is abelian and
torsion-free and has dimension two; then `G` is the product of two definable subgroups `H` and `A`
of dimension one. By this we only mean that every element of `G` has the form `h * a` with `h ∈ H`
and `a ∈ A`. -/
theorem conjecture_4_1_false :
    ¬ ∀ (M : Type) [Field M] [LinearOrder M] [IsStrictOrderedRing M] [IsRealClosed M]
        [TopologicalSpace M] [OrderTopology M] (L : Language.{0, 0}) [L.Structure M],
        ExpandsField L M → IsOMinimal L M →
        ∀ (n : ℕ) (G : Set (Fin n → M)) [CommGroup G], IsDefinableGroup L G → HasDim L G 2 →
          (∀ g : G, ∀ k : ℕ, k ≠ 0 → g ^ k = 1 → g = 1) →
          ∃ H A : Subgroup G, IsDefinableSubgroup L H 1 ∧ IsDefinableSubgroup L A 1 ∧
            ∀ g : G, ∃ h ∈ H, ∃ a ∈ A, h * a = g := by
  intro conj
  obtain ⟨L, _, hf, ho, n, G, _, hG, hdim, htf, V, hV⟩ := exists_counterexample
  obtain ⟨H, A, hH, hA, hHA⟩ := conj ℝ L hf ho n G hG hdim htf
  obtain rfl := (hV H).1 hH
  obtain rfl := (hV A).1 hA
  have h : Subtype.val '' (A : Set G) = G := by
    refine subset_antisymm (by rintro _ ⟨g, -, rfl⟩; exact g.2) fun x hx ↦ ?_
    obtain ⟨g, hg, g', hg', h⟩ := hHA ⟨x, hx⟩
    exact ⟨⟨x, hx⟩, h ▸ A.mul_mem hg hg', rfl⟩
  have h1 := hA.2
  rw [h] at h1
  exact absurd (h1.unique hdim) (by norm_num)

end P0066.Source
