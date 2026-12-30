module

public import Formalized.Common.StrictOrder
public import Formalized.Common.Supersimple
public import Formalized.P0128.Spaces
public import Formalized.Vendor.PaperLib.ModelTheory.DefinableClosure
import Formalized.Common.AlgebraicRank
import Formalized.Common.FiniteBlock
import Formalized.Common.FinitelyManyTypes
import Formalized.Common.SimpleNSOP
import Formalized.Common.TreeProperty
import Formalized.P0128.FunctionalCopies
import Mathlib.Data.Nat.Nth

/-!
# P0128: finite covers of spaces with forms and functionals

Let `K` be a finite field. This file is about structures `N` that belong to a vector space `V` over
`K` with alternating bilinear forms and linear functionals, in the following way. There is a map `π`
from `N` onto `V`, every element `x` of `N` is determined by the vector `π(x)` and by a *label* from
a fixed finite set, and finite tuples satisfy the same atomic formulas if their images in the space
are isometric and their labels are the same. We say that `N` is a *finite cover* of the space. The
precise conditions are in `P0128.IsCoverTheory`. The examples are the groups in
`Formalized.P0128.GroupsCovers`, where `π` is the map to the quotient by a finite central subgroup.

* `P0128.IsCoverTheory.properties`: **a theory of finite covers of infinite spaces with (S) is
  supersimple, it has SU-rank one, and it is one-based**.

The steps are as follows. They are similar to the steps for the spaces themselves in
`Formalized.P0128.Spaces` and `Formalized.P0128.SpacesForking`.

* `P0128.IsCoverTheory.sameType`: two finite tuples with isometric images and with the same labels
  have the same type. So there are only finitely many types of tuples of a given length
  (`P0128.IsCoverTheory.finite_completeType`).
* `P0128.IsCoverTheory.exists_common_solution`: a lemma on common solutions of formulas `ψ(x; eₗ)`.
  Infinitely many of the tuples `eₗ` have isometric images and the same labels, and for these we use
  the lemma on common copies in the space (`P0128.MixedForms.Separates.exists_common_copy`).
* `P0128.IsCoverTheory.isSimple`, `P0128.IsCoverTheory.not_divides`,
  `P0128.IsCoverTheory.not_typeForks_of_span`: so the theory is simple, and if the spans of `π(a)`
  and of `π(B)` have only vectors of the span of `π(C)` in common, then the type of `a` over `B`
  does not fork over `C`.
* `P0128.IsCoverTheory.mem_acl_iff`: an element `x` is algebraic over a set `S` if and only if
  `π(x)` belongs to the span of `π(S)`.
-/

@[expose] public section

namespace P0128

open FirstOrder Language Cardinal

/-- A vector space `V` over `K` with alternating forms `Bᵢ`, for `i ∈ I`, and linear functionals
`fⱼ`, for `j ∈ J`, together with a map `π` from a set `N` to `V` and a map `lab` from `N` to a set
`A`. The element `lab(x)` of `A` is called the *label* of `x`. -/
structure Cover (K : Type) [Field K] (I J A N : Type) where
  /-- The vector space. -/
  V : Type
  [addCommGroup : AddCommGroup V]
  [module : Module K V]
  /-- The forms and the functionals. -/
  F : MixedForms K I J V
  /-- The map to the vector space. -/
  π : N → V
  /-- The labels. -/
  lab : N → A

attribute [instance] Cover.addCommGroup Cover.module

variable {L : Language.{0, 0}} {K : Type} [Field K] {I J A : Type} [Fintype I] [Fintype J]

/-- The data that determine the isometry type of a tuple `v`: the linear equations that it
satisfies, and the values of the forms and the functionals. -/
def MixedForms.data {V : Type*} [AddCommGroup V] [Module K V] (F : MixedForms K I J V) {ι : Type}
    [Fintype ι] (v : ι → V) : Set (ι → K) × (I → ι → ι → K) × (J → ι → K) :=
  ({s | ∑ i, s i • v i = 0}, fun i k l => F.B i (v k) (v l), fun j k => F.f j (v k))

omit [Fintype I] [Fintype J] in
theorem mixedIsometric_iff_data {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] {F : MixedForms K I J V} {H : MixedForms K I J W} {ι : Type} [Fintype ι]
    {v : ι → V} {w : ι → W} : MixedIsometric F H v w ↔ F.data v = H.data w := by
  refine ⟨fun h => Prod.ext (Set.ext h.lin) (Prod.ext ?_ ?_), fun h => ?_⟩
  · exact funext fun i => funext fun k => funext fun l => h.form i k l
  · exact funext fun j => funext fun k => h.func j k
  · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    obtain ⟨h₂, h₃⟩ := Prod.ext_iff.1 h₂
    exact ⟨⟨fun s => Set.ext_iff.1 h₁ s, fun i k l => congrFun (congrFun (congrFun h₂ i) k) l⟩,
      fun j k => congrFun (congrFun h₃ j) k⟩

/-- The theory `T` is a theory of *covers of spaces*. (In the theorems we assume that the field and
the set of labels are finite.) Here `Φ N c` is a relation between a structure `N` and a space with
two maps `π` and `lab` as in `P0128.Cover`. The conditions are the following.

1. Every nonempty model `N` of `T` is in the relation `Φ` with some `c`.
2. If `Φ N c` is true, then the space is infinite and satisfies (S), the map `π` is surjective, and
   an element `x` of `N` is determined by the vector `π(x)` and the label of `x`.
3. Let `Φ N c` and `Φ N' d` be true, let `x` be an element of `N`, and let `v` be a vector of the
   second space such that the functionals have the same values at `v` as at `π(x)`. Then there is an
   element of `N'` with the image `v` and with the same label as `x`.
4. Let `Φ N c` and `Φ N' d` be true, and let `x` and `y` be finite tuples in `N` and in `N'` such
   that their images in the spaces are isometric and their labels are the same. Then `x` and `y`
   satisfy the same atomic formulas.
5. If finite tuples in `N` and in `N'` have the same type, then their images satisfy the same linear
   equations. -/
structure IsCoverTheory (T : L.Theory) (Φ : ∀ (N : Type) [L.Structure N], Cover K I J A N → Prop) :
    Prop where
  exists_cover : ∀ (N : Type) [L.Structure N] [Nonempty N], N ⊨ T → ∃ c : Cover K I J A N, Φ N c
  separates : ∀ {N : Type} [L.Structure N] {c : Cover K I J A N}, Φ N c → c.F.Separates
  infinite : ∀ {N : Type} [L.Structure N] {c : Cover K I J A N}, Φ N c → Infinite c.V
  surjective : ∀ {N : Type} [L.Structure N] {c : Cover K I J A N}, Φ N c →
    Function.Surjective c.π
  injective : ∀ {N : Type} [L.Structure N] {c : Cover K I J A N}, Φ N c → ∀ x y, c.π x = c.π y →
    c.lab x = c.lab y → x = y
  exists_lift : ∀ {N N' : Type} [L.Structure N] [L.Structure N'] {c : Cover K I J A N}
    {d : Cover K I J A N'}, Φ N c → Φ N' d → ∀ (x : N) (v : d.V),
      (∀ j, d.F.f j v = c.F.f j (c.π x)) → ∃ y, d.π y = v ∧ d.lab y = c.lab x
  sameAtomic : ∀ {N N' : Type} [L.Structure N] [L.Structure N'] {c : Cover K I J A N}
    {d : Cover K I J A N'}, Φ N c → Φ N' d → ∀ {ι : Type} [Fintype ι] {x : ι → N} {y : ι → N'},
      MixedIsometric c.F d.F (c.π ∘ x) (d.π ∘ y) → c.lab ∘ x = d.lab ∘ y → SameAtomic L x y
  sum_eq_zero_iff : ∀ {N N' : Type} [L.Structure N] [L.Structure N'] {c : Cover K I J A N}
    {d : Cover K I J A N'}, Φ N c → Φ N' d → ∀ {ι : Type} [Fintype ι] {x : ι → N} {y : ι → N'},
      L.SameType x y → ∀ s : ι → K, ∑ i, s i • c.π (x i) = 0 ↔ ∑ i, s i • d.π (y i) = 0

namespace IsCoverTheory

variable {T : L.Theory} {Φ : ∀ (N : Type) [L.Structure N], Cover K I J A N → Prop} {N N' : Type}
  [L.Structure N] [L.Structure N'] {c : Cover K I J A N} {d : Cover K I J A N'}

/-! ### Types of tuples -/

section Types

variable [Finite K]

/-- One step of the back-and-forth argument: let two pairs of finite tuples have isometric images
and the same labels. For every element `a` of the first structure there is an element `b` of the
second one such that this remains true when `a` and `b` are added to the tuples. -/
private theorem exists_snoc (h : IsCoverTheory T Φ) (hc : Φ N c) (hd : Φ N' d) {ι : Type}
    [Fintype ι] {m : ℕ} {x : ι → N} {y : ι → N'} {xs : Fin m → N} {ys : Fin m → N'}
    (hxy : MixedIsometric c.F d.F (Sum.elim (c.π ∘ x) (c.π ∘ xs)) (Sum.elim (d.π ∘ y) (d.π ∘ ys)))
    (hl : c.lab ∘ xs = d.lab ∘ ys) (a : N) :
    ∃ b : N', MixedIsometric c.F d.F
      (Sum.elim (c.π ∘ x) (c.π ∘ (Fin.snoc xs a : Fin (m + 1) → N)))
      (Sum.elim (d.π ∘ y) (d.π ∘ (Fin.snoc ys b : Fin (m + 1) → N'))) ∧
        c.lab ∘ (Fin.snoc xs a : Fin (m + 1) → N) = d.lab ∘ (Fin.snoc ys b : Fin (m + 1) → N') := by
  have := h.infinite hd
  obtain ⟨v, hv⟩ := hxy.exists_snoc (h.separates hd) (c.π a)
  obtain ⟨b, hb, hb'⟩ := h.exists_lift hc hd a v fun j => by
    simpa using (hv.func j (Sum.inr (Fin.last _))).symm
  refine ⟨b, ?_, ?_⟩
  · rwa [Fin.comp_snoc, Fin.comp_snoc, hb]
  · rw [Fin.comp_snoc, Fin.comp_snoc, hl, hb']

private theorem realize_iff (h : IsCoverTheory T Φ) (hc : Φ N c) (hd : Φ N' d) {ι : Type}
    [Fintype ι] {m : ℕ} (φ : L.BoundedFormula ι m) {x : ι → N} {y : ι → N'} {xs : Fin m → N}
    {ys : Fin m → N'} (hxy : MixedIsometric c.F d.F (Sum.elim (c.π ∘ x) (c.π ∘ xs))
      (Sum.elim (d.π ∘ y) (d.π ∘ ys))) (hl : c.lab ∘ x = d.lab ∘ y)
    (hl' : c.lab ∘ xs = d.lab ∘ ys) : φ.Realize x xs ↔ φ.Realize y ys := by
  have hat {m : ℕ} {xs : Fin m → N} {ys : Fin m → N'} (hxy : MixedIsometric c.F d.F
      (Sum.elim (c.π ∘ x) (c.π ∘ xs)) (Sum.elim (d.π ∘ y) (d.π ∘ ys)))
      (hl' : c.lab ∘ xs = d.lab ∘ ys) : SameAtomic L (Sum.elim x xs) (Sum.elim y ys) :=
    h.sameAtomic hc hd (by rwa [Sum.comp_elim, Sum.comp_elim])
      (by rw [Sum.comp_elim, Sum.comp_elim, hl, hl'])
  induction φ with
  | falsum => exact Iff.rfl
  | equal s t => exact (hat hxy hl').equal s t
  | rel R ts => exact (hat hxy hl').rel R ts
  | imp _ _ ih₁ ih₂ => exact imp_congr (ih₁ hxy hl') (ih₂ hxy hl')
  | all _ ih =>
    refine ⟨fun hx b => ?_, fun hy a => ?_⟩
    · obtain ⟨a, ha, ha'⟩ := h.exists_snoc hd hc hxy.symm hl'.symm b
      exact (ih ha.symm ha'.symm).1 (hx a)
    · obtain ⟨b, hb, hb'⟩ := h.exists_snoc hc hd hxy hl' a
      exact (ih hb hb').2 (hy b)

/-- **Back and forth.** Let `x` and `y` be finite tuples in two models, such that `π(x)` and `π(y)`
are isometric, and such that the labels are the same. Then `x` and `y` have the same type. -/
theorem sameType (h : IsCoverTheory T Φ) (hc : Φ N c) (hd : Φ N' d) {ι : Type} [Fintype ι]
    {x : ι → N} {y : ι → N'} (hxy : MixedIsometric c.F d.F (c.π ∘ x) (d.π ∘ y))
    (hl : c.lab ∘ x = d.lab ∘ y) : L.SameType x y := fun φ => by
  refine h.realize_iff hc hd φ ?_ hl (Subsingleton.elim _ _)
  convert hxy.comp (Sum.elim id Fin.elim0) using 1 <;> ext (j | j)
  exacts [rfl, j.elim0, rfl, j.elim0]

/-- There are only finitely many types of `k`-tuples, because the type of a tuple `x` is determined
by the isometry type of `π(x)` and by the labels. -/
theorem finite_completeType [Finite A] (h : IsCoverTheory T Φ) (k : ℕ) :
    Finite (T.CompleteType (Fin k)) := by
  have h₁ (q : T.CompleteType (Fin k)) :
      ∃ D : (Set (Fin k → K) × (I → Fin k → Fin k → K) × (J → Fin k → K)) × (Fin k → A),
        ∃ (M : T.ModelType) (c : Cover K I J A M) (v : Fin k → M), Φ M c ∧ T.typeOf v = q ∧
          D = (c.F.data (c.π ∘ v), c.lab ∘ v) := by
    obtain ⟨M, v, hv⟩ := Theory.exists_modelType_is_realized_in _ q
    obtain ⟨c, hc⟩ := h.exists_cover M M.is_model
    exact ⟨_, M, c, v, hc, hv, rfl⟩
  choose D hD using h₁
  refine Finite.of_injective D fun q q' hqq' => ?_
  obtain ⟨M, c, v, hc, rfl, h₁⟩ := hD q
  obtain ⟨M', c', v', hc', rfl, h₂⟩ := hD q'
  rw [h₁, h₂, Prod.ext_iff] at hqq'
  have := h.sameType hc hc' (mixedIsometric_iff_data.2 hqq'.1) hqq'.2
  exact SetLike.ext fun φ => by
    rw [Theory.CompleteType.mem_typeOf, Theory.CompleteType.mem_typeOf]
    exact this _

end Types

/-- Tuples of the same type satisfy the same linear equations, in the image. -/
theorem sum_eq_sum_iff (h : IsCoverTheory T Φ) (hc : Φ N c) (hd : Φ N' d) {ι : Type} [Fintype ι]
    {x : ι → N} {y : ι → N'} (hxy : L.SameType x y) (s t : ι → K) :
    ∑ i, s i • c.π (x i) = ∑ i, t i • c.π (x i) ↔
      ∑ i, s i • d.π (y i) = ∑ i, t i • d.π (y i) := by
  simpa [sub_smul, Finset.sum_sub_distrib, sub_eq_zero] using
    h.sum_eq_zero_iff hc hd hxy (s - t)

/-! ### Common solutions -/

/-- Let `e₀, e₁, …` be finite tuples of the same length in a cover. For infinitely many of them the
isometry type of the images and the labels are the same. -/
private theorem exists_subsequence [Finite K] [Finite A] (c : Cover K I J A N) {β : Type}
    [Fintype β] (e : ℕ → β → N) : ∃ g : ℕ → ℕ, StrictMono g ∧ ∀ l l',
      MixedIsometric c.F c.F (c.π ∘ e (g l)) (c.π ∘ e (g l')) ∧
        c.lab ∘ e (g l) = c.lab ∘ e (g l') := by
  let f (l : ℕ) := (c.F.data (c.π ∘ e l), c.lab ∘ e l)
  obtain ⟨D, hD⟩ := Finite.exists_infinite_fiber f
  have hD : (f ⁻¹' {D}).Infinite := Set.infinite_coe_iff.1 hD
  have hg (l) : f (Nat.nth (· ∈ f ⁻¹' {D}) l) = D := Nat.nth_mem_of_infinite hD l
  refine ⟨_, Nat.nth_strictMono hD, fun l l' => ?_⟩
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 ((hg l).trans (hg l').symm)
  exact ⟨mixedIsometric_iff_data.2 h₁, h₂⟩

/-- **Common solutions.** Let `ψ(x; b)` be true for finite tuples `x` and `b` in a model, and let
`e₀, e₁, …` be tuples in a second model that have the same type as `b`. Suppose the following: if a
linear combination `∑ tᵢ π(bᵢ)` is also a linear combination of the entries of `π(x)`, then the
vector `∑ tᵢ π(eₗᵢ)` is the same for all `l`. Then for every number `k` there is a tuple `y` that
satisfies `k` of the formulas `ψ(y; eₗ)`. -/
theorem exists_common_solution [Finite K] [Finite A] (h : IsCoverTheory T Φ) (hN : N ⊨ T)
    (hN' : N' ⊨ T) [Nonempty N] [Nonempty N'] (hc : Φ N c) (hd : Φ N' d) {α β : Type} [Fintype α]
    [Fintype β] {x : α → N} {b : β → N} {e : ℕ → β → N'} (he : ∀ l, L.SameType b (e l))
    (hxb : ∀ (s : α → K) (t : β → K), ∑ i, s i • c.π (x i) = ∑ i, t i • c.π (b i) →
      ∀ l l', ∑ i, t i • d.π (e l i) = ∑ i, t i • d.π (e l' i))
    {ψ : L.Formula (α ⊕ β)} (hψ : ψ.Realize (Sum.elim x b)) (k : ℕ) :
    ∃ s : Finset ℕ, s.card = k ∧ ∃ y : α → N', ∀ l ∈ s, ψ.Realize (Sum.elim y (e l)) := by
  classical
  obtain ⟨g, hg, hg'⟩ := exists_subsequence d e
  have := h.infinite hd
  -- a tuple `x'` such that `(b, x)` and `(e (g 0), x')` have the same type
  obtain ⟨x', hx'⟩ := (he (g 0)).exists_extend h.finite_completeType hN hN' x
  have h₁ (s : α → K) (t : β → K) (hst : ∑ i, s i • (d.π ∘ x') i = ∑ i, t i • (d.π ∘ e (g 0)) i)
      (l l' : ℕ) : ∑ i, t i • (d.π ∘ e (g l)) i = ∑ i, t i • (d.π ∘ e (g l')) i := by
    refine hxb s t ?_ _ _
    simpa using (h.sum_eq_sum_iff hc hd hx' (Sum.elim 0 s) (Sum.elim t 0)).2 (by simpa using hst)
  -- common copies of its image, and tuples with this image
  obtain ⟨s, v, hs, hv⟩ := (h.separates hd).exists_common_copy (d.π ∘ x') (d.π ∘ e (g 0))
    (fun l => d.π ∘ e (g l)) (fun l => (hg' 0 l).1) h₁ k
  refine ⟨s.map ⟨g, hg.injective⟩, by rw [Finset.card_map, hs], ?_⟩
  obtain rfl | ⟨l₀, hl₀⟩ := s.eq_empty_or_nonempty
  · exact ⟨x', by simp⟩
  choose y hy hy' using fun i => h.exists_lift hd hd (x' i) (v i) fun j =>
    ((hv l₀ hl₀).func j (Sum.inl i)).symm
  refine ⟨y, fun l hl => ?_⟩
  obtain ⟨l, hl', rfl⟩ := Finset.mem_map.1 hl
  have h₂ : L.SameType (Sum.elim x' (e (g 0))) (Sum.elim y (e (g l))) := by
    refine h.sameType hd hd ?_ ?_
    · rw [Sum.comp_elim, Sum.comp_elim, show d.π ∘ y = v from funext hy]
      exact hv l hl'
    · rw [Sum.comp_elim, Sum.comp_elim, (hg' 0 l).2, show d.lab ∘ y = d.lab ∘ x' from funext hy']
  have h₃ : L.SameType (Sum.elim x b) (Sum.elim x' (e (g 0))) := by
    simpa only [Sum.elim_swap] using hx'.comp Sum.swap
  exact (h₂ ψ).1 ((h₃ ψ).1 hψ)

/-- A theory of covers is **simple**: no formula has the tree property. The combinatorics of the
tree property gives tuples `a`, `e` and `f₀, f₁, …` such that `φ(a; f₀)` is true, no tuple satisfies
`k` of the formulas `φ(x; fₗ)`, the tuples `(a, e)` and `(a, f₀)` have the same type, and all tuples
`(fₗ, e)` have the same type. By the lemma on common solutions some tuple does satisfy `k` of these
formulas. -/
theorem isSimple [Finite K] [Finite A] (h : IsCoverTheory T Φ) : T.IsSimple := by
  intro m n φ hφ
  obtain ⟨N, _, _, hN, k, a, e, f, ha, hf, h₁, h₂, -⟩ := hφ.exists_row
  obtain ⟨c, hc⟩ := h.exists_cover N hN
  have key (s : Fin m → K) (t : Fin n → K) (hst : ∑ i, s i • c.π (a i) = ∑ i, t i • c.π (f 0 i))
      (l : ℕ) : ∑ i, t i • c.π (f l i) = ∑ i, t i • c.π (e i) := by
    have h₃ : ∑ i, s i • c.π (a i) = ∑ i, t i • c.π (e i) := by
      simpa using (h.sum_eq_sum_iff hc hc h₁ (Sum.elim s 0) (Sum.elim 0 t)).2 (by simpa using hst)
    simpa using (h.sum_eq_sum_iff hc hc (h₂ l) (Sum.elim t 0) (Sum.elim 0 t)).2
      (by simpa using hst.symm.trans h₃)
  obtain ⟨s, hs, y, hy⟩ := h.exists_common_solution hN hN hc hc (e := f)
    (fun l => by simpa using ((h₂ l).comp Sum.inl).symm)
    (fun s t hst l l' => (key s t hst l).trans (key s t hst l').symm) ha k
  exact hf s hs ⟨y, hy⟩

/-! ### Formulas that do not divide -/

/-- Let `x` and `b` be finite tuples in a model, and let `C` be a set such that every vector that is
a linear combination of `π(x)` and also a linear combination of `π(b)` lies in the span of `π(C)`.
If `ψ(x; b)` is true, then the formula `ψ(x; b)` does not divide over `C`. -/
theorem not_divides [Finite K] [Finite A] [Nonempty N] (h : IsCoverTheory T Φ) (hN : N ⊨ T)
    (hc : Φ N c) {α β : Type} [Fintype α] [Fintype β] {x : α → N} {b : β → N} {C : Set N}
    (hxb : ∀ (s : α → K) (t : β → K), ∑ i, s i • c.π (x i) = ∑ i, t i • c.π (b i) →
      ∑ i, t i • c.π (b i) ∈ Submodule.span K (c.π '' C))
    {ψ : L.Formula (α ⊕ β)} (hψ : ψ.Realize (Sum.elim x b)) : ¬ ψ.Divides b C := by
  rintro ⟨N', _, j, k, e, he, hk⟩
  have : Nonempty N' := Nonempty.map j inferInstance
  have hN' : N' ⊨ T := (j.theory_model_iff _).1 hN
  obtain ⟨d, hd⟩ := h.exists_cover N' hN'
  -- the tuples `e l` have the type of `b` over `C`
  have key (l : ℕ) (q : Finset N) (hq : ↑q ⊆ C) :
      L.SameType (Sum.elim b fun i : q => (i : N)) (Sum.elim (e l) fun i : q => j i) := by
    refine (j.sameType _).trans fun φ => ?_
    rw [Sum.comp_elim]
    exact ((he l).realize_iff φ (fun i : q => j i) fun i => Set.mem_image_of_mem j (hq i.2)).symm
  obtain ⟨s, hs, y, hy⟩ := h.exists_common_solution hN hN' hc hd (e := e)
    (fun l => by simpa using (key l ∅ (by simp)).comp Sum.inl) (fun s t hst l l' => by
      obtain ⟨q, hq, r, hr⟩ := (Submodule.mem_span_image_iff_exists_fun K).1 (hxb s t hst)
      have h₁ (l : ℕ) : ∑ i, t i • d.π (e l i) = ∑ i, r i • d.π (j i) := by
        simpa using (h.sum_eq_sum_iff hc hd (key l q hq) (Sum.elim t 0) (Sum.elim 0 r)).1
          (by simpa using hr.symm)
      rw [h₁, h₁]) hψ k
  exact hk s hs ⟨y, hy⟩

/-- **Independent tuples.** Let `a` be a finite tuple and let `B` and `C` be sets in a model. If the
spans of `π(a)` and `π(B)` have only vectors of the span of `π(C)` in common, then the type of `a`
over `B` does not fork over `C`. -/
theorem not_typeForks_of_span [Finite K] [Finite A] [Nonempty N] (h : IsCoverTheory T Φ)
    (hN : N ⊨ T) (hc : Φ N c) {α : Type} [Finite α] {a : α → N} {B C : Set N}
    (ha : ∀ v ∈ Submodule.span K (Set.range (c.π ∘ a)), v ∈ Submodule.span K (c.π '' B) →
      v ∈ Submodule.span K (c.π '' C)) : ¬ L.TypeForks a B C := by
  classical
  rintro ⟨m, φ, b, hb, hφ, N', _, j, r, m', ψ, e, he, hψ⟩
  have := Fintype.ofFinite α
  have : Nonempty N' := Nonempty.map j inferInstance
  have hN' : N' ⊨ T := (j.theory_model_iff _).1 hN
  obtain ⟨d, hd⟩ := h.exists_cover N' hN'
  have := h.infinite hd
  -- a copy `x` of `a` over `b` that is independent from the tuples `e l`
  obtain ⟨v, hv, hv'⟩ := (h.separates hd).exists_independent_copy (d.π ∘ (j ∘ a)) (d.π ∘ (j ∘ b))
    fun q : Σ l, Fin (m' l) => d.π (e q.1 q.2)
  choose x hx hx' using fun i => h.exists_lift hd hd (j (a i)) (v i) fun k =>
    (hv.func k (Sum.inl i)).symm
  have h₁ : L.SameType (Sum.elim (j ∘ a) (j ∘ b)) (Sum.elim x (j ∘ b)) := by
    refine h.sameType hd hd ?_ ?_
    · rwa [Sum.comp_elim, Sum.comp_elim, show d.π ∘ x = v from funext hx]
    · rw [Sum.comp_elim, Sum.comp_elim, show d.lab ∘ x = d.lab ∘ (j ∘ a) from funext hx']
  obtain ⟨l, hl⟩ := hψ x ((h₁ φ).1 (by rwa [← Sum.comp_elim, j.map_formula]))
  refine h.not_divides hN' hd (fun s t hst => ?_) hl (he l)
  -- a common vector of the spans of `x` and `e l` belongs to the spans of `a` and `b`
  have hsum : ∑ q : Σ l, Fin (m' l), (∑ i, if q = ⟨l, i⟩ then t i else 0) • d.π (e q.1 q.2) =
      ∑ i, t i • d.π (e l i) := by
    simp_rw [Finset.sum_smul, ite_smul, zero_smul]
    rw [Finset.sum_comm]
    simp
  obtain ⟨h₂, h₃⟩ := hv' s _ ((Finset.sum_congr rfl fun i _ => by rw [hx]).trans
    (hst.trans hsum.symm))
  rw [hsum] at h₂
  -- so it comes from a vector that belongs to the spans of `a` and `B` in the first model
  have h₄ : L.SameType (Sum.elim a b) (Sum.elim (j ∘ a) (j ∘ b)) := by
    rw [← Sum.comp_elim]
    exact j.sameType _
  obtain ⟨t', ht'⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 h₃
  have h₅ : ∑ i, s i • c.π (a i) = ∑ i, t' i • c.π (b i) := by
    simpa using (h.sum_eq_sum_iff hc hd h₄ (Sum.elim s 0) (Sum.elim 0 t')).2
      (by simpa using ht'.symm)
  obtain ⟨q, hq, w, hw⟩ := (Submodule.mem_span_image_iff_exists_fun K).1 (ha (∑ i, s i • c.π (a i))
    (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    (h₅ ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨b i, hb i, rfl⟩)))
  have h₆ : L.SameType (Sum.elim a fun i : q => (i : N)) (Sum.elim (j ∘ a) fun i : q => j i) := by
    have := j.sameType (Sum.elim a fun i : q => (i : N))
    rwa [Sum.comp_elim] at this
  have h₇ : ∑ i, s i • d.π (j (a i)) = ∑ i, w i • d.π (j i) := by
    simpa using (h.sum_eq_sum_iff hc hd h₆ (Sum.elim s 0) (Sum.elim 0 w)).1
      (by simpa using hw.symm)
  rw [← h₂]
  refine h₇ ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨j i, ⟨i, hq i.2, rfl⟩, rfl⟩

/-! ### Algebraic closure -/

/-- **The algebraic closure** of a set `S` in a model consists of all elements `x` such that `π(x)`
belongs to the span of `π(S)`. -/
theorem mem_acl_iff [Finite K] [Finite A] [Nonempty N] (h : IsCoverTheory T Φ) (hN : N ⊨ T)
    (hc : Φ N c) {S : Set N} {x : N} :
    x ∈ L.acl N S ↔ c.π x ∈ Submodule.span K (c.π '' S) := by
  classical
  have := h.infinite hc
  constructor
  · rintro ⟨D, hD, hfin, hx⟩
    by_contra hx'
    -- the set `D` is defined by a formula `ψ(x; q)` with a finite tuple `q` of parameters
    obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.1 hD
    obtain ⟨m, r, ψ, -, hψ⟩ := (φ.relabel Sum.swap).exists_fin_realize_iff
    let q : Fin m → N := fun i => r i
    have hD' (y : N) : y ∈ D ↔ ψ.Realize (Sum.elim (fun _ => y) q) := by
      refine Iff.trans (Set.ext_iff.1 hφ fun _ => y) (Iff.trans ?_ (hψ N (fun _ => y) fun i => i))
      rw [Formula.realize_relabel, Sum.elim_swap]
      rfl
    have hq : ¬ ∃ s : Fin m → K, c.π x = ∑ i, s i • (c.π ∘ q) i := by
      rintro ⟨s, hs⟩
      exact hx' (hs ▸ Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨r i, (r i).2, rfl⟩))
    -- infinitely many vectors have the same isometry type over `π(q)` as `π(x)`
    refine (MixedIsometric.refl c.F (c.π ∘ q)).infinite_extend (h.separates hc) hq
      ((hfin.image c.π).subset fun v hv => ?_)
    obtain ⟨y, hy, hy'⟩ := h.exists_lift hc hc x v fun j => (hv.func j (Sum.inr ())).symm
    refine ⟨y, ?_, hy⟩
    rw [hD'] at hx ⊢
    refine (h.sameType hc hc (x := Sum.elim (fun _ : Fin 1 => x) q)
      (y := Sum.elim (fun _ : Fin 1 => y) q) ?_ ?_ ψ).1 hx
    · have := hv.comp (Sum.elim (fun _ : Fin 1 => Sum.inr ()) Sum.inl)
      convert this using 1 <;> ext (i | i)
      exacts [rfl, rfl, hy, rfl]
    · ext (i | i)
      exacts [hy'.symm, rfl]
  · intro hx
    obtain ⟨q, hq, w, hw⟩ := (Submodule.mem_span_image_iff_exists_fun K).1 hx
    -- the formula that isolates the type of `(x, q)` has only finitely many solutions
    obtain ⟨θ, hθ, hθ'⟩ := T.exists_formula_sameType h.finite_completeType hN
      (Sum.elim (fun _ : Fin 1 => x) fun i : q => (i : N))
    refine Language.mem_acl_iff.2 ⟨{y | θ.Realize (Sum.elim (fun _ : Fin 1 => y) fun i : q =>
      (i : N))}, ?_, ?_, hθ⟩
    · refine Set.definable_iff_exists_formula_sum.2
        ⟨θ.relabel (Sum.elim Sum.inr fun i : q => Sum.inl ⟨(i : N), hq i.2⟩), Set.ext fun y => ?_⟩
      refine Iff.trans (Iff.of_eq (congrArg θ.Realize ?_)) Formula.realize_relabel.symm
      ext (i | i)
      · simp [Subsingleton.elim i 0]
      · rfl
    · refine Set.Finite.of_finite_image (Set.toFinite (c.lab '' _)) fun y hy z hz hyz => ?_
      have key {y : N} (hy : θ.Realize (Sum.elim (fun _ : Fin 1 => y) fun i : q => (i : N))) :
          c.π y = c.π x := by
        have := (h.sum_eq_sum_iff hc hc (hθ' hN _ hy) (Sum.elim 1 0) (Sum.elim 0 w)).1
          (by simpa using hw.symm)
        exact (by simpa using this : c.π y = _).trans hw
      exact h.injective hc y z ((key hy).trans (key hz).symm) hyz

/-! ### Supersimple of SU-rank one, and one-based -/

/-- A theory of covers is **supersimple**. -/
theorem isSupersimple [Finite K] [Finite A] (h : IsCoverTheory T Φ) : T.IsSupersimple := by
  refine ⟨h.isSimple, fun M _ _ hM m a B => ?_⟩
  obtain ⟨c, hc⟩ := h.exists_cover M hM
  -- the common vectors of the spans of `π(a)` and of `π(B)` are finitely many
  let U := Submodule.span K (Set.range (c.π ∘ a))
  have : FiniteDimensional K U := FiniteDimensional.span_of_finite _ (Set.finite_range _)
  have : Finite U := Module.finite_of_finite K
  have hU : (U : Set c.V).Finite := Set.toFinite _
  have h₁ (v : c.V) : ∃ S ⊆ B, S.Finite ∧ (v ∈ Submodule.span K (c.π '' B) →
      v ∈ Submodule.span K (c.π '' S)) := by
    by_cases hv : v ∈ Submodule.span K (c.π '' B)
    · obtain ⟨q, hq, w, hw⟩ := (Submodule.mem_span_image_iff_exists_fun K).1 hv
      exact ⟨q, hq, q.finite_toSet, fun _ => (Submodule.mem_span_image_iff_exists_fun K).2
        ⟨q, subset_rfl, w, hw⟩⟩
    · exact ⟨∅, Set.empty_subset _, Set.finite_empty, fun h => (hv h).elim⟩
  choose S hS hfin hvS using h₁
  refine ⟨⋃ v ∈ U, S v, Set.iUnion₂_subset fun v _ => hS v, hU.biUnion fun v _ => hfin v,
    h.not_typeForks_of_span hM hc fun v hva hvB => ?_⟩
  exact Submodule.span_mono (Set.image_mono (Set.subset_biUnion_of_mem (u := S) hva)) (hvS v hvB)

/-- The type of a single element over any set has SU-rank at most `1`. So **the theory has SU-rank
one**. -/
theorem not_suRankGE_two [Finite K] [Finite A] (h : IsCoverTheory T Φ) {M : Type} [L.Structure M]
    [Nonempty M] (hM : M ⊨ T) (a : Fin 1 → M) (C : Set M) : ¬ L.SURankGE 2 a C := by
  rintro ⟨N, _, e, a', B, -, -, hfork, hrank⟩
  have : Nonempty N := Nonempty.map e inferInstance
  have hN : N ⊨ T := (e.theory_model_iff _).1 hM
  obtain ⟨c, hc⟩ := h.exists_cover N hN
  have ha' : (fun _ : Fin 1 => a' 0) = a' := funext fun i => congrArg a' (Subsingleton.elim 0 i)
  have h₁ := suRankGE_one_iff.1 (by rwa [ha'] : L.SURankGE 1 (fun _ : Fin 1 => a' 0) B)
  rw [h.mem_acl_iff hN hc] at h₁
  refine h.not_typeForks_of_span hN hc (fun v hv hvB => ?_) hfork
  obtain ⟨s, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hv
  rw [Fin.sum_univ_one] at hvB ⊢
  by_cases hs : s 0 = 0
  · simp [hs]
  · exact (h₁ ((Submodule.smul_mem_iff _ hs).1 hvB)).elim

/-- **A theory of covers is one-based**: for all sets `B₁` and `B₂` in a model, the type of every
finite tuple from `acl B₁` over `acl B₂` does not fork over `acl B₁ ∩ acl B₂`. -/
theorem not_typeForks_inter [Finite K] [Finite A] (h : IsCoverTheory T Φ) {M : Type}
    [L.Structure M] [Nonempty M] (hM : M ⊨ T) {α : Type} [Finite α] (B₁ B₂ : Set M) (a : α → M)
    (ha : ∀ i, a i ∈ L.acl M B₁) :
    ¬ L.TypeForks a (L.acl M B₂) (L.acl M B₁ ∩ L.acl M B₂) := by
  obtain ⟨c, hc⟩ := h.exists_cover M hM
  refine h.not_typeForks_of_span hM hc fun v hv hvB => ?_
  obtain ⟨y, rfl⟩ := h.surjective hc v
  refine Submodule.subset_span ⟨y, ⟨(h.mem_acl_iff hM hc).2 ?_, (h.mem_acl_iff hM hc).2 ?_⟩, rfl⟩
  · exact Submodule.span_le.2 (Set.range_subset_iff.2 fun i => (h.mem_acl_iff hM hc).1 (ha i)) hv
  · refine Submodule.span_le.2 ?_ hvB
    rintro _ ⟨z, hz, rfl⟩
    exact (h.mem_acl_iff hM hc).1 hz

/-- **Theorem.** Let `T` be a theory of finite covers of spaces, over a finite field and with a
finite set of labels.

1. `T` is supersimple. In particular, it does not have the strict order property.
2. The type of a single element `a` over any set `C` in a model of `T` has SU-rank at most `1`. It
   has rank `0` if and only if `a` is algebraic over `C`.
3. `T` is one-based: for all sets `B₁` and `B₂` in a model of `T`, the type of every finite tuple
   from `acl B₁` over `acl B₂` does not fork over `acl B₁ ∩ acl B₂`. -/
theorem properties [Finite K] [Finite A] (h : IsCoverTheory T Φ) :
    -- 1.
    T.IsSupersimple ∧ T.IsNSOP ∧
    -- 2.
    (∀ (M : Type) [L.Structure M] [Nonempty M], M ⊨ T → ∀ (a : M) (C : Set M),
      ¬ L.SURankGE 2 (fun _ : Fin 1 => a) C ∧
        (L.SURankGE 1 (fun _ : Fin 1 => a) C ↔ a ∉ L.acl M C)) ∧
    -- 3.
    ∀ (M : Type) [L.Structure M] [Nonempty M], M ⊨ T → ∀ (B₁ B₂ : Set M) (k : ℕ) (a : Fin k → M),
      (∀ i, a i ∈ L.acl M B₁) → ¬ L.TypeForks a (L.acl M B₂) (L.acl M B₁ ∩ L.acl M B₂) :=
  ⟨h.isSupersimple, h.isSimple.isNSOP, fun _ _ _ hM _ _ => ⟨h.not_suRankGE_two hM _ _,
    suRankGE_one_iff⟩, fun _ _ _ hM B₁ B₂ _ a ha => h.not_typeForks_inter hM B₁ B₂ a ha⟩

end IsCoverTheory

end P0128
