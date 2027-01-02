module

public import Formalized.P0010.General.Defs
public import Formalized.P0010.General.FieldData
public import Formalized.P0010.Setup.Basic
import Formalized.Common.ElementaryDefinable
import Formalized.Common.ElementaryTransfer
import Mathlib.Tactic.FinCases

/-!
# From the field in the extension to a field in the given structure, with a correspondence

Let `R` be an o-minimal expansion of an ordered field, `M` a strongly minimal structure that is a
reduct of a structure interpreted in `R`, and `K`, `M₁` elementary extensions as in `P0010.Setup`.
We show that if the field `K[i]` is interpretable in `M₁` by an interpretation that is definable in
`K`, then the field `R[i]` is interpretable in `M` by an interpretation that is definable in `R`. In
addition we transfer a definable correspondence between the field and `M₁`
(`P0010.IsCorrespondence`) to a correspondence between `R[i]` and `M`
(`P0010.Setup.exists_interpRing_correspondence`).

The set of representatives, the equality, the addition and the multiplication of the field in `M₁`,
and the correspondence, are members of families that are definable without parameters; let `c` be
the common parameter, a tuple from `M₁`. The graph of the isomorphism to `K[i]` is a member of a
family of relations on `K` with a parameter `e`, a tuple from `K`. The condition on `c` and `e` that
these members of the families are a field, a correspondence and an isomorphism to `K[i]` is a
definable condition on the coordinates of `c` and `e`, without parameters. It has a solution in `K`,
so it has a solution in the elementary substructure `R`. For such a solution `c` is a tuple from `M`
and `e` is a tuple from `R`. We restrict the relations to `M` and `R`.

The field `R[i]` is `QuadraticAlgebra R (-1) 0`, the set of all `a + b i` with `a, b ∈ R` and
`i² = -1`.
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language Trichotomy

universe u v u' v' w w'

namespace P0010

/-! ### Auxiliary lemmas on definability -/

section Curry

variable {L : Language.{u, v}} {K : Type w} [L.Structure K] {X : Type*} [PlotSpace L K X]
  {A : Set K} {α β : Type} [Finite α] [Finite β] {P : X → (α → β → K) → Prop}

/-- Quantification over finite families of tuples. -/
private theorem definableOver_exists_curry
    (hP : L.DefinableOver A fun x : X × (α → β → K) => P x.1 x.2) :
    L.DefinableOver A fun x => ∃ y, P x y := by
  have h : L.DefinableOver A fun x => ∃ y : α × β → K, P x fun a b => y (a, b) :=
    .exists_tuple (hP.comp (g := fun x : X × (α × β → K) => (x.1, fun a b => x.2 (a, b)))
      (by fun_prop))
  refine (congrArg _ (funext fun x => propext ?_)).mp h
  exact ⟨fun ⟨y, hy⟩ => ⟨_, hy⟩, fun ⟨y, hy⟩ => ⟨fun p => y p.1 p.2, hy⟩⟩

/-- Quantification over finite families of tuples. -/
private theorem definableOver_forall_curry
    (hP : L.DefinableOver A fun x : X × (α → β → K) => P x.1 x.2) :
    L.DefinableOver A fun x => ∀ y, P x y := by
  simpa using (definableOver_exists_curry (P := fun x y => ¬ P x y) hP.not).not

end Curry

attribute [local fun_prop] definableOver_exists_curry definableOver_forall_curry

/-- Finitely many relations are members of families with a common parameter tuple. -/
private theorem exists_family_finite {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {ι α : Type} [Finite ι] [Finite α] {S : ι → Set (α → M)}
    (hS : ∀ i, L.IsDefinableSetOver (univ : Set M) (S i)) :
    ∃ (γ : Type) (_ : Finite γ) (c : γ → M) (F : ι → (γ → M) → Set (α → M)),
      (∀ i, L.DefinableOver (∅ : Set M) (F i)) ∧ ∀ i, F i c = S i := by
  choose s c F _ hF hFc using fun i => (hS i).exists_family
  exact ⟨Σ i, Fin (s i), inferInstance, fun p => c p.1 p.2, fun i c' => F i fun l => c' ⟨i, l⟩,
    fun i => (hF i).comp (by fun_prop), hFc⟩

/-! ### Relations that represent the field `F[i]` -/

/-- The element `a 0 + a 1 i` of `F[i]`. -/
private def toC {F : Type*} [Field F] (a : Fin 2 → F) : QuadraticAlgebra F (-1) 0 := ⟨a 0, a 1⟩

/-- An element of `F[i]` is determined by its coordinates. -/
private theorem eq_toC_iff {F : Type*} [Field F] {x : QuadraticAlgebra F (-1) 0} {a : Fin 2 → F} :
    x = toC a ↔ x.re = a 0 ∧ x.im = a 1 :=
  QuadraticAlgebra.ext_iff

/-- Two elements of `F[i]` are equal if their coordinates are. -/
private theorem toC_eq_iff {F : Type*} [Field F] {a b : Fin 2 → F} :
    toC a = toC b ↔ a 0 = b 0 ∧ a 1 = b 1 :=
  QuadraticAlgebra.ext_iff

/-- The addition in coordinates. -/
private theorem toC_add_eq_iff {F : Type*} [Field F] {a b c : Fin 2 → F} :
    toC a + toC b = toC c ↔ a 0 + b 0 = c 0 ∧ a 1 + b 1 = c 1 :=
  QuadraticAlgebra.ext_iff

/-- The multiplication in coordinates. -/
private theorem toC_mul_eq_iff {F : Type*} [Field F] {a b c : Fin 2 → F} :
    toC a * toC b = toC c ↔ a 0 * b 0 - a 1 * b 1 = c 0 ∧ a 0 * b 1 + a 1 * b 0 = c 1 := by
  rw [QuadraticAlgebra.ext_iff, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
  simp [toC, sub_eq_add_neg]

/-- Every element of `F[i]` has the form `a 0 + a 1 i`. -/
private theorem toC_surjective {F : Type*} [Field F] :
    Function.Surjective (toC : (Fin 2 → F) → QuadraticAlgebra F (-1) 0) :=
  fun x => ⟨![x.re, x.im], rfl⟩

/-- Let `X` be a set with four relations `P 0`, …, `P 3` between three `n`-tuples. We regard the set
of the tuples `z` with `(z, z, z) ∈ P 0` as a set of representatives for the elements of a field,
and `P 1`, `P 2`, `P 3` as the equality, the addition and the multiplication of this field. The
relation `ρ z a` *represents* `F[i]` if it is an isomorphism of this field to `F[i]`: every
representative `z` has a value `a 0 + a 1 i`, every element of `F[i]` is a value, and the relations
between the representatives express the corresponding relations between the values. -/
private structure IsRep {X F : Type*} [Field F] {n : ℕ} (P : Fin 4 → Set (Fin 3 × Fin n → X))
    (ρ : (Fin n → X) → (Fin 2 → F) → Prop) : Prop where
  exists_value : ∀ z : Fin n → X, (fun p => z p.2) ∈ P 0 → ∃ a, ρ z a
  exists_tuple : ∀ a, ∃ z : Fin n → X, (fun p => z p.2) ∈ P 0 ∧ ρ z a
  iff : ∀ (x : Fin 3 × Fin n → X) (a : Fin 3 → Fin 2 → F),
    (∀ t, (fun p => x (t, p.2)) ∈ P 0) → (∀ t, ρ (fun l => x (t, l)) (a t)) →
      (x ∈ P 1 ↔ toC (a 0) = toC (a 1)) ∧ (x ∈ P 2 ↔ toC (a 0) + toC (a 1) = toC (a 2)) ∧
        (x ∈ P 3 ↔ toC (a 0) * toC (a 1) = toC (a 2))

/-- The condition `IsRep` is definable. -/
private theorem definableOver_isRep {L : Language.{u, v}} {K : Type w} [Field K] [L.Structure K]
    [DefinableField L K] {X : Type*} [PlotSpace L K X] {d n : ℕ} {A : Set K}
    {P : Fin 4 → X → Set (Fin 3 × Fin n → Fin d → K)} (hP : ∀ i, L.DefinableOver A (P i))
    {H : X → Set ((Fin n × Fin d) ⊕ Fin 2 → K)} (hH : L.DefinableOver A H) :
    L.DefinableOver A fun x => IsRep (fun i => P i x) fun z (a : Fin 2 → K) =>
      Sum.elim (fun q => z q.1 q.2) a ∈ H x := by
  have h₁ (x : X) : (IsRep (fun i => P i x) fun z (a : Fin 2 → K) =>
      Sum.elim (fun q => z q.1 q.2) a ∈ H x) ↔
      (∀ z : Fin n → Fin d → K, (fun p : Fin 3 × Fin n => z p.2) ∈ P 0 x →
        ∃ a : Fin 2 → K, Sum.elim (fun q => z q.1 q.2) a ∈ H x) ∧
      (∀ a : Fin 2 → K, ∃ z : Fin n → Fin d → K, (fun p : Fin 3 × Fin n => z p.2) ∈ P 0 x ∧
        Sum.elim (fun q => z q.1 q.2) a ∈ H x) ∧
      ∀ (z : Fin 3 × Fin n → Fin d → K) (a : Fin 3 → Fin 2 → K),
        (∀ t, (fun p : Fin 3 × Fin n => z (t, p.2)) ∈ P 0 x) →
        (∀ t, Sum.elim (fun q => z (t, q.1) q.2) (a t) ∈ H x) →
        (z ∈ P 1 x ↔ a 0 0 = a 1 0 ∧ a 0 1 = a 1 1) ∧
        (z ∈ P 2 x ↔ a 0 0 + a 1 0 = a 2 0 ∧ a 0 1 + a 1 1 = a 2 1) ∧
        (z ∈ P 3 x ↔ a 0 0 * a 1 0 - a 0 1 * a 1 1 = a 2 0 ∧
          a 0 0 * a 1 1 + a 0 1 * a 1 0 = a 2 1) := by
    simp only [← toC_eq_iff, ← toC_add_eq_iff, ← toC_mul_eq_iff]
    exact ⟨fun h => ⟨h.exists_value, h.exists_tuple, h.iff⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
  simp only [h₁]
  have hP₀ := hP 0
  have hP₁ := hP 1
  have hP₂ := hP 2
  have hP₃ := hP 3
  fun_prop

/-- The condition `IsRep` for relations on `X` is equivalent to the same condition for the images of
the relations under an injective map. -/
private theorem isRep_image_iff {X Y F : Type*} [Field F] {n : ℕ} {e : X → Y}
    (he : Function.Injective e) {P : Fin 4 → Set (Fin 3 × Fin n → X)}
    {ρ : (Fin n → Y) → (Fin 2 → F) → Prop} :
    IsRep (fun i => {y | ∃ x, (∀ p, e (x p) = y p) ∧ x ∈ P i}) ρ ↔
      IsRep P fun z => ρ fun l => e (z l) := by
  have h (i : Fin 4) (x : Fin 3 × Fin n → X) :
      (fun p => e (x p)) ∈ {y | ∃ x, (∀ p, e (x p) = y p) ∧ x ∈ P i} ↔ x ∈ P i :=
    ⟨fun ⟨x', hx', hx⟩ => by rwa [← show x' = x from funext fun p => he (hx' p)],
      fun hx => ⟨x, fun _ => rfl, hx⟩⟩
  have h' (u : Fin n → Y) (hu : (fun p : Fin 3 × Fin n => u p.2) ∈
      {y | ∃ x, (∀ p, e (x p) = y p) ∧ x ∈ P 0}) :
      ∃ z : Fin n → X, (fun l => e (z l)) = u ∧ (fun p => z p.2) ∈ P 0 := by
    obtain ⟨x, hx, hx'⟩ := hu
    refine ⟨fun l => x (0, l), funext fun l => hx (0, l), ?_⟩
    rwa [show (fun p : Fin 3 × Fin n => x (0, p.2)) = x from
      funext fun p => he ((hx (0, p.2)).trans (hx p).symm)]
  constructor
  · intro H
    refine ⟨fun z hz => H.exists_value _ ((h 0 fun p => z p.2).2 hz), fun a => ?_,
      fun x a hx hρ => ?_⟩
    · obtain ⟨u, hu, hρ⟩ := H.exists_tuple a
      obtain ⟨z, rfl, hz⟩ := h' u hu
      exact ⟨z, hz, hρ⟩
    · rw [← h 1, ← h 2, ← h 3]
      exact H.iff _ a (fun t => (h 0 fun p => x (t, p.2)).2 (hx t)) hρ
  · intro H
    refine ⟨fun u hu => ?_, fun a => ?_, fun y a hy hρ => ?_⟩
    · obtain ⟨z, rfl, hz⟩ := h' u hu
      exact H.exists_value z hz
    · obtain ⟨z, hz, hρ⟩ := H.exists_tuple a
      exact ⟨_, (h 0 fun p => z p.2).2 hz, hρ⟩
    · choose z hz hz' using fun t => h' (fun l => y (t, l)) (hy t)
      obtain rfl : (fun p : Fin 3 × Fin n => e (z p.1 p.2)) = y :=
        funext fun p => congrFun (hz p.1) p.2
      rw [h 1 fun p => z p.1 p.2, h 2 fun p => z p.1 p.2, h 3 fun p => z p.1 p.2]
      exact H.iff (fun p => z p.1 p.2) a hz' hρ

/-- A relation that represents `F[i]` gives a map to `F[i]`. -/
private theorem IsRep.exists_proj {X F : Type*} [Field F] {n : ℕ}
    {P : Fin 4 → Set (Fin 3 × Fin n → X)} {ρ : (Fin n → X) → (Fin 2 → F) → Prop}
    (h : IsRep P ρ) : ∃ proj : (Fin n → X) → QuadraticAlgebra F (-1) 0,
      (∀ z, ∃ z' : Fin n → X, (fun p => z' p.2) ∈ P 0 ∧ proj z' = z) ∧
      (∀ z : Fin n → X, (fun p => z p.2) ∈ P 0 → ∀ a, ρ z a ↔ proj z = toC a) ∧
      ∀ x : Fin 3 × Fin n → X, (∀ t, (fun p => x (t, p.2)) ∈ P 0) →
        (x ∈ P 1 ↔ proj (fun l => x (0, l)) = proj fun l => x (1, l)) ∧
        (x ∈ P 2 ↔ proj (fun l => x (0, l)) + proj (fun l => x (1, l)) = proj fun l => x (2, l)) ∧
        (x ∈ P 3 ↔ proj (fun l => x (0, l)) * proj (fun l => x (1, l)) =
          proj fun l => x (2, l)) := by
  classical
  -- two values of the same representative are equal
  have h₁ (z : Fin n → X) (hz : (fun p => z p.2) ∈ P 0) (a b : Fin 2 → F) (ha : ρ z a)
      (hb : ρ z b) : a = b := by
    have h₂ := (h.iff (fun p => z p.2) (fun _ => a) (fun _ => hz) fun _ => ha).1.2 rfl
    have h₃ := (h.iff (fun p => z p.2) ![a, b, b] (fun _ => hz) (by
      intro t; fin_cases t <;> assumption)).1.1 h₂
    exact funext (Fin.forall_fin_two.2 (toC_eq_iff.1 h₃))
  have h₂ (z : Fin n → X) (hz : (fun p => z p.2) ∈ P 0) (a : Fin 2 → F) :
      ρ z a ↔ (if h : ∃ a, ρ z a then toC h.choose else 0) = toC a := by
    have h₃ := h.exists_value z hz
    rw [dite_eq_left h₃]
    constructor
    · exact fun ha => congrArg toC (h₁ z hz _ _ h₃.choose_spec ha)
    · intro ha
      rw [← show h₃.choose = a from funext (Fin.forall_fin_two.2 (toC_eq_iff.1 ha))]
      exact h₃.choose_spec
  refine ⟨fun z => if h : ∃ a, ρ z a then toC h.choose else 0, fun b => ?_, h₂, fun x hx => ?_⟩
  · obtain ⟨a, rfl⟩ := toC_surjective b
    obtain ⟨z, hz, ha⟩ := h.exists_tuple a
    exact ⟨z, hz, (h₂ z hz a).1 ha⟩
  · choose a ha using fun t => h.exists_value (fun l => x (t, l)) (hx t)
    simp only [fun t => (h₂ _ (hx t) (a t)).1 (ha t)]
    exact h.iff x a hx ha

/-! ### Correspondences -/

section Correspondence

variable {L : Language.{u, v}} {N : Type w} {N' : Type w'} [L.Structure N] [L.Structure N']
  {l n : ℕ}

attribute [local fun_prop] definableOver_exists_curry definableOver_forall_curry

omit [L.Structure N] in
/-- A set has at most `l` elements if among any `l + 1` elements two are equal. -/
private theorem encard_le_of_forall_fin {S : Set N}
    (h : ∀ x : Fin (l + 1) → N, (∀ i, x i ∈ S) → ∃ i j, i ≠ j ∧ x i = x j) : S.encard ≤ l := by
  by_contra hS
  obtain ⟨x, hx, hx'⟩ := Set.encard_gt_iff_exists_fin.1 hS
  obtain ⟨i, j, hij, h₁⟩ := h x hx'
  exact hx i j hij h₁

/-- The condition `IsCorrespondence` is definable. -/
private theorem definableOver_isCorrespondence {X : Type*} [PlotSpace L N X] {A : Set N}
    {Car : X → Set (Fin n → N)} {Eq : X → Set (Fin n ⊕ Fin n → N)}
    {Rel : X → Set (Fin n ⊕ Fin 1 → N)} (hCar : L.DefinableOver A Car) (hEq : L.DefinableOver A Eq)
    (hRel : L.DefinableOver A Rel) : L.DefinableOver A fun x =>
      IsCorrespondence l (Car x) (fun z z' => Sum.elim z z' ∈ Eq x)
        fun z m => Sum.elim z (fun _ => m) ∈ Rel x := by
  have h (x : X) : IsCorrespondence l (Car x) (fun z z' => Sum.elim z z' ∈ Eq x)
      (fun z m => Sum.elim z (fun _ => m) ∈ Rel x) ↔
      (∀ z ∈ Car x, ∀ z' ∈ Car x, Sum.elim z z' ∈ Eq x → ∀ m : N,
        Sum.elim z (fun _ => m) ∈ Rel x → Sum.elim z' (fun _ => m) ∈ Rel x) ∧
      (∀ z ∈ Car x, ∀ m : Fin (l + 1) → N, (∀ i, Sum.elim z (fun _ => m i) ∈ Rel x) →
        ∃ i j, i ≠ j ∧ m i = m j) ∧
      (∀ m : N, ∀ z : Fin (l + 1) → Fin n → N, (∀ i, z i ∈ Car x) →
        (∀ i, Sum.elim (z i) (fun _ => m) ∈ Rel x) →
          ∃ i j, i ≠ j ∧ Sum.elim (z i) (z j) ∈ Eq x) ∧
      (∀ z : Fin (l + 1) → Fin n → N, (∀ i, z i ∈ Car x) →
        (∀ i j, i ≠ j → ¬ Sum.elim (z i) (z j) ∈ Eq x) →
          ∃ i, ∃ m : N, Sum.elim (z i) (fun _ => m) ∈ Rel x) ∧
      ∀ m : Fin (l + 1) → N, (∀ i j, i ≠ j → m i ≠ m j) →
        ∃ i, ∃ z ∈ Car x, Sum.elim z (fun _ => m i) ∈ Rel x :=
    ⟨fun h => ⟨h.congr, h.fst, h.snd, h.cofinite_fst, h.cofinite_snd⟩,
      fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩
  simp only [h]
  fun_prop

/-- A correspondence in an elementary extension that is definable over the substructure restricts to
a correspondence. -/
private theorem IsCorrespondence.comp (j : N ↪ₑ[L] N') {Car : Set (Fin n → N')}
    {Eq : (Fin n → N') → (Fin n → N') → Prop} {Rel : Set (Fin n ⊕ Fin 1 → N')}
    (hCar : L.IsDefinableSetOver (range j) Car) (hRel : L.IsDefinableSetOver (range j) Rel)
    (h : IsCorrespondence l Car Eq fun z m => Sum.elim z (fun _ => m) ∈ Rel) :
    IsCorrespondence l {z | j ∘ z ∈ Car} (fun z z' => Eq (j ∘ z) (j ∘ z'))
      fun z m => Sum.elim (j ∘ z) (fun _ => j m) ∈ Rel := by
  have hj (a : N) : j a ∈ L.dcl N' (range j) := (L.dcl N').le_closure _ (mem_range_self a)
  refine ⟨fun z hz z' hz' hzz' m => h.congr _ hz _ hz' hzz' _, fun z hz m hm => ?_,
    fun m z hz hzm => h.snd _ _ hz hzm, fun z hz hne => ?_, fun m hne => ?_⟩
  · obtain ⟨i, i', hi, h'⟩ := h.fst _ hz (fun i => j (m i)) hm
    exact ⟨i, i', hi, j.injective h'⟩
  · obtain ⟨i, m, hm⟩ := h.cofinite_fst _ hz hne
    obtain ⟨a, ha⟩ := j.exists_mem (S := {m | Sum.elim (j ∘ z i) (fun _ => m) ∈ Rel}) (by
      have h₁ : L.DefinableOver (range j) fun m : N' => Sum.elim (j ∘ z i) (fun _ : Fin 1 => m) :=
        .sumElim (.const_tuple fun k => hj _) (.pi fun _ => .id)
      change L.DefinableOver (range j) fun m : N' => Sum.elim (j ∘ z i) (fun _ => m) ∈ Rel
      exact DefinableOver.comp hRel h₁) ⟨m, hm⟩
    exact ⟨i, a, ha⟩
  · obtain ⟨i, z, hz, hm⟩ := h.cofinite_snd (fun i => j (m i)) fun i i' hi h' =>
      hne i i' hi (j.injective h')
    obtain ⟨a, ha⟩ := j.exists_comp_mem
      (S := {z | z ∈ Car ∧ Sum.elim z (fun _ => j (m i)) ∈ Rel}) (by
        have h₁ : L.DefinableOver (range j) fun z : Fin n → N' =>
            Sum.elim z (fun _ : Fin 1 => j (m i)) := .sumElim .id (.const_tuple fun _ => hj _)
        exact DefinableOver.and hCar (DefinableOver.comp hRel h₁)) ⟨z, hz, hm⟩
    exact ⟨i, a, ha.1, ha.2⟩

end Correspondence

/-! ### The restriction to `M` and `R` -/

variable {L : Language.{u, v}} {R : Type w} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [L.Structure R] {L' : Language.{u', v'}} {M : Type w'} [L'.Structure M]

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- If there is a field in `M₁` with an isomorphism to `K[i]` that is definable in `K` and a
correspondence with `M₁`, then there is a field in `M` with an isomorphism to `R[i]` that is
definable in `R` and a correspondence with `M`. -/
private theorem exists_isRep {I : InducedReduct L R L' M} (s : Setup I) (D : s.pair.FieldData)
    {l : ℕ} {Rel : (Fin D.n → s.M₁) → s.M₁ → Prop}
    (hRel : s.L₂.DefinableOver (univ : Set s.M₁) fun z : (Fin D.n → s.M₁) × s.M₁ => Rel z.1 z.2)
    (hcorr : IsCorrespondence l D.Car D.Eq Rel) :
    ∃ (P : Fin 4 → Set (Fin 3 × Fin D.n → M)) (H : Set ((Fin D.n × Fin s.d) ⊕ Fin 2 → R))
      (Q : Set (Fin D.n ⊕ Fin 1 → M)),
      (∀ i, L'.IsDefinableSetOver (univ : Set M) (P i)) ∧ L.IsDefinableSetOver (univ : Set R) H ∧
      L'.IsDefinableSetOver (univ : Set M) Q ∧
      (IsRep P fun z a => Sum.elim (fun q => s.emb₀ (z q.1) q.2) a ∈ H) ∧
      IsCorrespondence l {z | (fun p : Fin 3 × Fin D.n => z p.2) ∈ P 0}
        (fun z z' => (fun p : Fin 3 × Fin D.n => ![z, z', z'] p.1 p.2) ∈ P 1)
        fun z m => Sum.elim z (fun _ => m) ∈ Q := by
  classical
  -- the four relations on `M₁`, as members of families with a common parameter `c`
  let P₁ : Fin 4 → Set (Fin 3 × Fin D.n → s.M₁) :=
    ![{x | (fun l => x (0, l)) ∈ D.Car}, {x | D.Eq (fun l => x (0, l)) fun l => x (1, l)},
      {x | D.Add (fun l => x (0, l)) (fun l => x (1, l)) fun l => x (2, l)},
      {x | D.Mul (fun l => x (0, l)) (fun l => x (1, l)) fun l => x (2, l)}]
  have hP₁ : ∀ i, s.L₂.IsDefinableSetOver (univ : Set s.M₁) (P₁ i) := by
    intro i
    fin_cases i
    · exact DefinableOver.comp D.definable_Car
        (g := fun (x : Fin 3 × Fin D.n → s.M₁) l => x (0, l)) (by fun_prop)
    · exact D.definable_Eq.comp (g := fun x : Fin 3 × Fin D.n → s.M₁ =>
        (fun l => x (0, l), fun l => x (1, l))) (by fun_prop)
    · exact D.definable_Add.comp (g := fun x : Fin 3 × Fin D.n → s.M₁ =>
        ((fun l => x (0, l), fun l => x (1, l)), fun l => x (2, l))) (by fun_prop)
    · exact D.definable_Mul.comp (g := fun x : Fin 3 × Fin D.n → s.M₁ =>
        ((fun l => x (0, l), fun l => x (1, l)), fun l => x (2, l))) (by fun_prop)
  have h₁ : IsRep P₁ fun z a => D.Ψ (fun l => s.pair.emb (z l)) = toC a := by
    refine ⟨fun z _ => (toC_surjective (D.Ψ _)).imp fun a h => h.symm, fun a => D.onto (toC a),
      fun x a hx hρ => ?_⟩
    rw [← hρ 0, ← hρ 1, ← hρ 2]
    exact ⟨D.eq_iff _ (hx 0) _ (hx 1), D.add_iff _ (hx 0) _ (hx 1) _ (hx 2),
      D.mul_iff _ (hx 0) _ (hx 1) _ (hx 2)⟩
  obtain ⟨γ, _, c, F, hF, hFc⟩ := exists_family_finite hP₁
  -- the correspondence, as a member of a family with a parameter `c₁`
  have hQ₁ : s.L₂.IsDefinableSetOver (univ : Set s.M₁)
      {x : Fin D.n ⊕ Fin 1 → s.M₁ | Rel (fun l => x (.inl l)) (x (.inr 0))} :=
    hRel.comp (g := fun x : Fin D.n ⊕ Fin 1 → s.M₁ => (fun l => x (.inl l), x (.inr 0)))
      (by fun_prop)
  obtain ⟨t₁, c₁, FQ, -, hFQ, hFQc⟩ := hQ₁.exists_family
  -- the condition that the relations with the parameter `c'` are a correspondence
  let Corr : (γ ⊕ Fin t₁ → s.M₁) → Prop := fun c' =>
    IsCorrespondence l {z | (fun p : Fin 3 × Fin D.n => z p.2) ∈ F 0 fun g => c' (.inl g)}
      (fun z z' => (fun p : Fin 3 × Fin D.n => ![z, z', z'] p.1 p.2) ∈ F 1 fun g => c' (.inl g))
      fun z m => Sum.elim z (fun _ => m) ∈ FQ fun g => c' (.inr g)
  have hCorr : s.L₂.DefinableOver (∅ : Set s.M₁) Corr := by
    change s.L₂.DefinableOver (∅ : Set s.M₁) fun c' : γ ⊕ Fin t₁ → s.M₁ =>
      IsCorrespondence l {z | (fun p : Fin 3 × Fin D.n => z p.2) ∈ F 0 fun g => c' (.inl g)}
        (fun z z' => Sum.elim z z' ∈ {y : Fin D.n ⊕ Fin D.n → s.M₁ | (fun p : Fin 3 × Fin D.n =>
          ![fun l => y (.inl l), fun l => y (.inr l), fun l => y (.inr l)] p.1 p.2) ∈
            F 1 fun g => c' (.inl g)})
        fun z m => Sum.elim z (fun _ => m) ∈ FQ fun g => c' (.inr g)
    refine definableOver_isCorrespondence ?_ ?_ ?_
    · have h₂ := hF 0
      fun_prop
    · refine .ofPred (((hF 1).comp (g := fun x : (γ ⊕ Fin t₁ → s.M₁) ×
        (Fin D.n ⊕ Fin D.n → s.M₁) => fun g => x.1 (.inl g)) (by fun_prop)).mem (.pi ?_))
      rintro ⟨i, k⟩
      fin_cases i
      exacts [(DefinableOver.apply (Sum.inl k)).comp .snd,
        (DefinableOver.apply (Sum.inr k)).comp .snd, (DefinableOver.apply (Sum.inr k)).comp .snd]
    · exact hFQ.comp (by fun_prop)
  have hCorr₁ : Corr (Sum.elim c c₁) := by
    have h₂ : FQ c₁ = {x : Fin D.n ⊕ Fin 1 → s.M₁ | Rel (fun l => x (.inl l)) (x (.inr 0))} := hFQc
    change IsCorrespondence l {z | (fun p : Fin 3 × Fin D.n => z p.2) ∈ F 0 c}
      (fun z z' => (fun p : Fin 3 × Fin D.n => ![z, z', z'] p.1 p.2) ∈ F 1 c)
      fun z m => Sum.elim z (fun _ => m) ∈ FQ c₁
    rw [hFc, hFc, h₂]
    exact hcorr
  -- the graph of the isomorphism, as a member of a family with parameter `e`
  have hS : s.L₁.IsDefinableSetOver (univ : Set s.K) {w : (Fin D.n × Fin s.d) ⊕ Fin 2 → s.K |
      D.Ψ (fun l k => w (.inl (l, k))) = toC fun t => w (.inr t)} := by
    have h : s.L₁.DefinableOver (univ : Set s.K) fun w : (Fin D.n × Fin s.d) ⊕ Fin 2 → s.K =>
        (D.Ψ fun l k => w (.inl (l, k))).re = w (.inr 0) ∧
        (D.Ψ fun l k => w (.inl (l, k))).im = w (.inr 1) :=
      .and (.eq (D.definable_re.comp (g := fun (w : (Fin D.n × Fin s.d) ⊕ Fin 2 → s.K) l k =>
        w (.inl (l, k))) (by fun_prop)) (by fun_prop))
        (.eq (D.definable_im.comp (g := fun (w : (Fin D.n × Fin s.d) ⊕ Fin 2 → s.K) l k =>
        w (.inl (l, k))) (by fun_prop)) (by fun_prop))
    refine (congrArg _ (funext fun w => propext ?_)).mp h
    exact (eq_toC_iff (x := D.Ψ fun l k => w (.inl (l, k))) (a := fun t => w (.inr t))).symm
  obtain ⟨t, e, H, -, hH, hHe⟩ := hS.exists_family
  -- the images of the relations in `K`
  let G (i : Fin 4) (c' : γ → Fin s.d → s.K) : Set (Fin 3 × Fin D.n → Fin s.d → s.K) :=
    {z | ∃ x : γ ⊕ (Fin 3 × Fin D.n) → s.M₁, (∀ b, s.pair.emb (x b) = Sum.elim c' z b) ∧
      (fun p => x (.inr p)) ∈ F i fun g => x (.inl g)}
  have hG (i : Fin 4) : s.L₁.DefinableOver (∅ : Set s.K) (G i) := by
    have hFi := hF i
    exact .ofPred ((s.pair.definableOver_image (α := γ ⊕ (Fin 3 × Fin D.n)) (A := ∅)
      (P := fun x => (fun p => x (.inr p)) ∈ F i fun g => x (.inl g)) (by simp [BigPair.crds])
        (by fun_prop)).comp (g := fun p : (γ → Fin s.d → s.K) ×
          (Fin 3 × Fin D.n → Fin s.d → s.K) => Sum.elim p.1 p.2) (by fun_prop))
  have hG' (c' : γ → s.M₁) (i : Fin 4) : G i (fun g => s.pair.emb (c' g)) =
      {y | ∃ x, (∀ p, s.pair.emb (x p) = y p) ∧ x ∈ F i c'} := by
    ext z
    constructor
    · rintro ⟨x, hx, hx'⟩
      refine ⟨_, fun p => hx (.inr p), ?_⟩
      rwa [show c' = fun g => x (.inl g) from
        funext fun g => s.pair.injective (hx (.inl g)).symm]
    · rintro ⟨x, hx, hx'⟩
      exact ⟨Sum.elim c' x, Sum.rec (fun g => rfl) hx, hx'⟩
  -- the condition that the relations with parameter `c'` are a field and a correspondence and that
  -- the relation with parameter `e'` is an isomorphism to `K[i]`
  let W : Set (((γ ⊕ Fin t₁) × Fin s.d) ⊕ Fin t → s.K) := {w |
    (∃ c' : γ ⊕ Fin t₁ → s.M₁, (∀ g, s.pair.emb (c' g) = fun k => w (.inl (g, k))) ∧ Corr c') ∧
      IsRep (fun i => G i fun g k => w (.inl (.inl g, k))) fun z (a : Fin 2 → s.K) =>
        Sum.elim (fun q => z q.1 q.2) a ∈ H fun i => w (.inr i)}
  have hW : s.L₁.IsDefinableSetOver (∅ : Set s.K) W := by
    have h₂ := definableOver_isRep (X := (γ → Fin s.d → s.K) × (Fin t → s.K))
      (P := fun i p => G i p.1) (H := fun p => H p.2) (fun i => (hG i).comp .fst) (hH.comp .snd)
    have h₃ := s.pair.definableOver_image (α := γ ⊕ Fin t₁) (A := ∅) (D := ∅) (P := Corr)
      (by simp [BigPair.crds]) hCorr
    exact .and (h₃.comp (g := fun (w : ((γ ⊕ Fin t₁) × Fin s.d) ⊕ Fin t → s.K) g k =>
      w (.inl (g, k))) (by fun_prop)) (h₂.comp (g := fun w : ((γ ⊕ Fin t₁) × Fin s.d) ⊕ Fin t →
        s.K => (fun g k => w (.inl (.inl g, k)), fun i => w (.inr i))) (by fun_prop))
  have hW' : W.Nonempty := by
    refine ⟨Sum.elim (fun p => s.pair.emb (Sum.elim c c₁ p.1) p.2) e,
      ⟨Sum.elim c c₁, fun g => rfl, hCorr₁⟩, ?_⟩
    change IsRep (fun i => G i fun g => s.pair.emb (c g)) fun z (a : Fin 2 → s.K) =>
        Sum.elim (fun q => z q.1 q.2) a ∈ H e
    simp only [hG', hFc, hHe]
    exact (isRep_image_iff s.pair.injective).2 h₁
  -- so there are such parameters over `R`
  obtain ⟨v, ⟨c₂, hv, hcorr₂⟩, hv'⟩ := s.j.exists_comp_mem (hW.mono (empty_subset _)) hW'
  have hjM (x : M) : s.pair.emb (s.jM x) = fun k => s.j (s.emb₀ x k) := funext (s.emb_jM x)
  choose c₀ hc₀ using fun g => s.mem_of_emb_mem (fun k => v (.inl (g, k))) ⟨c₂ g, hv g⟩
  have hc₂ : c₂ = fun g => s.jM (c₀ g) := funext fun g => s.pair.injective (by
    rw [hv, hjM, hc₀]; rfl)
  have hc : (fun g k => (s.j ∘ v) (.inl (.inl g, k))) =
      fun g => s.pair.emb (s.jM (c₀ (.inl g))) :=
    funext fun g => by rw [hjM, hc₀]; rfl
  rw [hc] at hv'
  simp only [hG'] at hv'
  have h₂ := (isRep_image_iff s.pair.injective).1 hv'
  let e₀ : Fin t → s.K := fun i => s.j (v (.inr i))
  have hj (a : R) : s.j a ∈ s.L₁.dcl s.K (range s.j) :=
    (s.L₁.dcl s.K).le_closure _ (mem_range_self a)
  have hjM' (a : M) : s.jM a ∈ s.L₂.dcl s.M₁ (range s.jM) :=
    (s.L₂.dcl s.M₁).le_closure _ (mem_range_self a)
  have hH₀ : s.L₁.IsDefinableSetOver (range s.j) (H e₀) :=
    (hH.mono (empty_subset _)).isDefinableSetOver (.const_tuple fun i => hj _)
  have hval (z : Fin D.n → M) (a : Fin 2 → R) :
      s.j ∘ Sum.elim (fun q : Fin D.n × Fin s.d => s.emb₀ (z q.1) q.2) a =
        Sum.elim (fun q => s.pair.emb (s.jM (z q.1)) q.2) (s.j ∘ a) := by
    ext (q | i)
    · exact (s.emb_jM _ _).symm
    · rfl
  -- a set that is definable over `M` in `M₁` has a definable trace on `M`
  have hres {α : Type} [Finite α] {S : Set (α → s.M₁)}
      (hS : s.L₂.IsDefinableSetOver (range s.jM) S) :
      L'.IsDefinableSetOver (univ : Set M) {x | s.jM ∘ x ∈ S} := by
    rw [← image_univ] at hS
    exact isDefinableSetOver_iff_definable.2 ((definable_univ_iff s.definable_iff' _).1
      (isDefinableSetOver_iff_definable.1 (s.jM.isDefinableSetOver_comp hS)))
  have hFM (i : Fin 4) : s.L₂.IsDefinableSetOver (range s.jM) (F i fun g => s.jM (c₀ (.inl g))) :=
    ((hF i).mono (empty_subset _)).isDefinableSetOver (.const_tuple fun g => hjM' _)
  have hFQM : s.L₂.IsDefinableSetOver (range s.jM) (FQ fun g => s.jM (c₀ (.inr g))) :=
    (hFQ.mono (empty_subset _)).isDefinableSetOver (.const_tuple fun g => hjM' _)
  refine ⟨fun i => {x | s.jM ∘ x ∈ F i fun g => s.jM (c₀ (.inl g))}, {w | s.j ∘ w ∈ H e₀},
    {x | s.jM ∘ x ∈ FQ fun g => s.jM (c₀ (.inr g))}, fun i => hres (hFM i), ?_, hres hFQM,
    ⟨fun z hz => ?_, fun a => ?_, fun x a hx hρ => ?_⟩, ?_⟩
  · rw [← image_univ] at hH₀
    exact isDefinableSetOver_iff_definable.2 ((definable_univ_iff s.definable_iff _).1
      (isDefinableSetOver_iff_definable.1 (s.j.isDefinableSetOver_comp hH₀)))
  · -- every representative has a value in `K`, hence in `R`
    have h : s.L₁.DefinableOver (range s.j) fun a : Fin 2 → s.K =>
        Sum.elim (fun q : Fin D.n × Fin s.d => s.j (s.emb₀ (z q.1) q.2)) a ∈ H e₀ := by
      fun_prop (disch := first | assumption | apply hj)
    simp only [← s.emb_jM] at h
    obtain ⟨a, ha⟩ := s.j.exists_comp_mem (S := {a : Fin 2 → s.K |
      Sum.elim (fun q : Fin D.n × Fin s.d => s.pair.emb (s.jM (z q.1)) q.2) a ∈ H e₀}) h
        (h₂.exists_value (fun l => s.jM (z l)) hz)
    refine ⟨a, ?_⟩
    change s.j ∘ _ ∈ H e₀
    rw [hval]
    exact ha
  · -- every element of `R[i]` has a representative in `M₁`, hence in `M`
    have hG₀ : s.L₁.IsDefinableSetOver (range s.j) (G 0 fun g => s.pair.emb (s.jM (c₀ (.inl g)))) :=
      ((hG 0).mono (empty_subset _)).isDefinableSetOver (.pi fun g => .const_tuple fun k => by
        rw [s.emb_jM]; exact hj _)
    have h : s.L₁.DefinableOver (range s.j) fun u : Fin D.n × Fin s.d → s.K =>
        (fun (p : Fin 3 × Fin D.n) k => u (p.2, k)) ∈
          G 0 (fun g => s.pair.emb (s.jM (c₀ (.inl g)))) ∧
          Sum.elim u (fun i => s.j (a i)) ∈ H e₀ := by
      fun_prop (disch := first | assumption | apply hj)
    obtain ⟨z, hz, hza⟩ := h₂.exists_tuple (s.j ∘ a)
    obtain ⟨u, hu, hu'⟩ := s.j.exists_comp_mem (S := {u : Fin D.n × Fin s.d → s.K |
      (fun (p : Fin 3 × Fin D.n) k => u (p.2, k)) ∈ G 0 (fun g => s.pair.emb (s.jM (c₀ (.inl g)))) ∧
        Sum.elim u (fun i => s.j (a i)) ∈ H e₀}) h
      ⟨fun q => s.pair.emb (z q.1) q.2, by rw [hG']; exact ⟨_, fun p => rfl, hz⟩, hza⟩
    rw [hG'] at hu
    obtain ⟨x, hx, hx'⟩ := hu
    choose z₀ hz₀ using fun l => s.mem_of_emb_mem (fun k => u (l, k)) ⟨x (0, l), hx (0, l)⟩
    refine ⟨z₀, ?_, ?_⟩
    · have h₃ : (fun p : Fin 3 × Fin D.n => s.jM (z₀ p.2)) = x := funext fun p =>
        s.pair.injective (by rw [hjM, hz₀, hx]; rfl)
      change (fun p : Fin 3 × Fin D.n => s.jM (z₀ p.2)) ∈ F 0 fun g => s.jM (c₀ (.inl g))
      rwa [h₃]
    · have h₃ : (fun q : Fin D.n × Fin s.d => s.emb₀ (z₀ q.1) q.2) = u :=
        funext fun q => congrFun (hz₀ q.1) q.2
      change s.j ∘ Sum.elim (fun q : Fin D.n × Fin s.d => s.emb₀ (z₀ q.1) q.2) a ∈ H e₀
      rw [h₃, Sum.comp_elim]
      exact hu'
  · -- the relations express the field operations
    have h := h₂.iff (fun p => s.jM (x p)) (fun t => s.j ∘ a t) hx fun t => by
      rw [← hval fun l => x (t, l)]
      exact hρ t
    have hsub (x y : R) : s.j x - s.j y = s.j (x - y) :=
      sub_eq_of_eq_add (by rw [← s.j_add, sub_add_cancel])
    simp only [toC_eq_iff, toC_add_eq_iff, toC_mul_eq_iff, Function.comp_apply, ← s.j_add,
      ← s.j_mul, hsub, s.j.injective.eq_iff] at h ⊢
    exact h
  · -- the correspondence
    subst hc₂
    have h₀ : s.L₂.DefinableOver (range s.jM) fun z : Fin D.n → s.M₁ =>
        (fun p : Fin 3 × Fin D.n => z p.2) ∈ F 0 fun g => s.jM (c₀ (.inl g)) :=
      DefinableOver.comp (hFM 0) (by fun_prop)
    have h := IsCorrespondence.comp s.jM (Car := {z | (fun p : Fin 3 × Fin D.n => z p.2) ∈
      F 0 fun g => s.jM (c₀ (.inl g))}) (Rel := FQ fun g => s.jM (c₀ (.inr g))) h₀ hFQM hcorr₂
    have h₃ (z z' : Fin D.n → M) : (fun p : Fin 3 × Fin D.n =>
        ![s.jM ∘ z, s.jM ∘ z', s.jM ∘ z'] p.1 p.2) =
          s.jM ∘ fun p : Fin 3 × Fin D.n => ![z, z', z'] p.1 p.2 := by
      ext ⟨i, k⟩
      fin_cases i <;> rfl
    have h₄ (z : Fin D.n → M) (m : M) : (Sum.elim (s.jM ∘ z) fun _ => s.jM m : _ ⊕ Fin 1 → _) =
        s.jM ∘ Sum.elim z fun _ => m := by
      rw [Sum.comp_elim]
      rfl
    simp only [h₃, h₄] at h
    exact h

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- If the field `K[i]` is interpretable in the extension `M₁` by an interpretation that is
definable in `K`, and if there is a definable correspondence between this field and `M₁`, then the
field `R[i]` is interpretable in `M`, the isomorphism between the interpreted field and `R[i]` is
definable in `R`, and there is a definable correspondence between the field and `M`. -/
theorem Setup.exists_interpRing_correspondence {I : InducedReduct L R L' M} (s : Setup I)
    (D : s.pair.FieldData) {l : ℕ} {Rel : (Fin D.n → s.M₁) → s.M₁ → Prop}
    (hRel : s.L₂.DefinableOver (univ : Set s.M₁) fun z : (Fin D.n → s.M₁) × s.M₁ => Rel z.1 z.2)
    (hcorr : IsCorrespondence l D.Car D.Eq Rel) :
    ∃ D : InterpRing L' M (QuadraticAlgebra R (-1) 0),
      (univ : Set R).Definable L {z : (Fin D.n × Fin I.n) ⊕ Fin 2 → R |
        (∀ i, (fun j => z (.inl (i, j))) ∈ I.carrier) ∧
        (fun i => I.proj fun j => z (.inl (i, j))) ∈ D.carrier ∧
        D.proj (fun i => I.proj fun j => z (.inl (i, j))) = ⟨z (.inr 0), z (.inr 1)⟩} ∧
      ∃ Γ : Set (QuadraticAlgebra R (-1) 0 × M), D.IsDefinableRel Γ ∧
        (∀ x, {m | (x, m) ∈ Γ}.encard ≤ l) ∧ (∀ m, {x | (x, m) ∈ Γ}.encard ≤ l) ∧
          {x | ∃ m, (x, m) ∈ Γ}ᶜ.encard ≤ l ∧ {m | ∃ x, (x, m) ∈ Γ}ᶜ.encard ≤ l := by
  classical
  obtain ⟨P, H, Q, hP, hH, hQ, h, hc⟩ := exists_isRep s D hRel hcorr
  obtain ⟨proj, hsurj, hval, hrel⟩ := h.exists_proj
  let Car : Set (Fin D.n → M) := {z | (fun p => z p.2) ∈ P 0}
  have hCar : L'.IsDefinableSetOver (univ : Set M) Car := by
    have hP₀ := hP 0
    change L'.DefinableOver (univ : Set M) fun z : Fin D.n → M =>
      (fun p : Fin 3 × Fin D.n => z p.2) ∈ P 0
    fun_prop (disch := assumption)
  -- a relation between three tuples is definable
  have hP' (i : Fin 4) {α : Type} [Finite α] {f₀ f₁ f₂ : (α → M) → Fin D.n → M}
      (h₀ : L'.DefinableOver (univ : Set M) f₀) (h₁ : L'.DefinableOver (univ : Set M) f₁)
      (h₂ : L'.DefinableOver (univ : Set M) f₂) : L'.DefinableOver (univ : Set M)
        fun x => (fun p : Fin 3 × Fin D.n => ![f₀ x, f₁ x, f₂ x] p.1 p.2) ∈ P i := by
    refine DefinableOver.comp (hP i)
      (g := fun x (p : Fin 3 × Fin D.n) => ![f₀ x, f₁ x, f₂ x] p.1 p.2) (.pi ?_)
    rintro ⟨t, l⟩
    fin_cases t
    · exact (DefinableOver.apply l).comp h₀
    · exact (DefinableOver.apply l).comp h₁
    · exact (DefinableOver.apply l).comp h₂
  have hrel' (z₀ z₁ z₂ : Fin D.n → M) (h₀ : z₀ ∈ Car) (h₁ : z₁ ∈ Car) (h₂ : z₂ ∈ Car) :=
    hrel (fun p => ![z₀, z₁, z₂] p.1 p.2) (by intro t; fin_cases t; exacts [h₀, h₁, h₂])
  -- a class is related to the same elements as each of its representatives
  have hΓ (z : Fin D.n → M) (hz : z ∈ Car) (m : M) :
      (∃ z' ∈ Car, proj z' = proj z ∧ Sum.elim z' (fun _ => m) ∈ Q) ↔
        Sum.elim z (fun _ => m) ∈ Q := by
    refine ⟨?_, fun h => ⟨z, hz, rfl, h⟩⟩
    rintro ⟨z', hz', hzz', h⟩
    exact hc.congr z' hz' z hz ((hrel' _ _ _ hz' hz hz).1.2 hzz') m h
  refine ⟨{ n := D.n, carrier := Car, proj := proj, surjOn := fun z _ => hsurj z,
            definable_carrier := isDefinableSetOver_iff_definable.1 hCar
            definable_eq := ?_, definable_add := ?_, definable_mul := ?_ }, ?_,
          {p | ∃ z ∈ Car, proj z = p.1 ∧ Sum.elim z (fun _ => p.2) ∈ Q}, ?_, ?_⟩
  · have h₁ : L'.DefinableOver (univ : Set M) fun z : Fin D.n ⊕ Fin D.n → M =>
        ((fun l => z (.inl l)) ∈ Car ∧ (fun l => z (.inr l)) ∈ Car) ∧
          (fun p : Fin 3 × Fin D.n => ![fun l => z (.inl l), fun l => z (.inr l),
            fun l => z (.inr l)] p.1 p.2) ∈ P 1 :=
      .and (by fun_prop (disch := assumption)) (hP' 1 (by fun_prop) (by fun_prop) (by fun_prop))
    refine definableOver_iff_definable.1 ((congrArg _ (funext fun z => propext ?_)).mp h₁)
    exact and_congr_right fun hz => (hrel' _ _ _ hz.1 hz.2 hz.2).1
  · have h₁ : L'.DefinableOver (univ : Set M) fun z : (Fin D.n ⊕ Fin D.n) ⊕ Fin D.n → M =>
        ((fun l => z (.inl (.inl l))) ∈ Car ∧ (fun l => z (.inl (.inr l))) ∈ Car ∧
          (fun l => z (.inr l)) ∈ Car) ∧ (fun p : Fin 3 × Fin D.n => ![fun l => z (.inl (.inl l)),
            fun l => z (.inl (.inr l)), fun l => z (.inr l)] p.1 p.2) ∈ P 2 :=
      .and (by fun_prop (disch := assumption)) (hP' 2 (by fun_prop) (by fun_prop) (by fun_prop))
    refine definableOver_iff_definable.1 ((congrArg _ (funext fun z => propext ?_)).mp h₁)
    exact and_congr_right fun hz => (hrel' _ _ _ hz.1 hz.2.1 hz.2.2).2.1
  · have h₁ : L'.DefinableOver (univ : Set M) fun z : (Fin D.n ⊕ Fin D.n) ⊕ Fin D.n → M =>
        ((fun l => z (.inl (.inl l))) ∈ Car ∧ (fun l => z (.inl (.inr l))) ∈ Car ∧
          (fun l => z (.inr l)) ∈ Car) ∧ (fun p : Fin 3 × Fin D.n => ![fun l => z (.inl (.inl l)),
            fun l => z (.inl (.inr l)), fun l => z (.inr l)] p.1 p.2) ∈ P 3 :=
      .and (by fun_prop (disch := assumption)) (hP' 3 (by fun_prop) (by fun_prop) (by fun_prop))
    refine definableOver_iff_definable.1 ((congrArg _ (funext fun z => propext ?_)).mp h₁)
    exact and_congr_right fun hz => (hrel' _ _ _ hz.1 hz.2.1 hz.2.2).2.2
  · -- the isomorphism is definable in `R`
    have h₁ := isDefinableSetOver_iff_definable.2
      (I.definable D.n Car (isDefinableSetOver_iff_definable.1 hCar))
    have h₂ := isDefinableSetOver_iff_definable.2 s.definable_emb₀
    have h₃ : L.DefinableOver (univ : Set R) fun z : (Fin D.n × Fin I.n) ⊕ Fin 2 → R =>
        (fun q => z (.inl q)) ∈ {z : Fin D.n × Fin I.n → R | (∀ i, (fun j => z (i, j)) ∈
          I.carrier) ∧ (fun i => I.proj fun j => z (i, j)) ∈ Car} ∧
        ∃ u : Fin D.n × Fin s.d → R, (∀ i, Sum.elim (fun j => z (.inl (i, j)))
          (fun k => u (i, k)) ∈ {z : Fin I.n ⊕ Fin s.d → R | z ∘ Sum.inl ∈ I.carrier ∧
            s.emb₀ (I.proj (z ∘ Sum.inl)) = z ∘ Sum.inr}) ∧
          Sum.elim u (fun t => z (.inr t)) ∈ H := by
      fun_prop (disch := assumption)
    refine definableOver_iff_definable.1 ((congrArg _ (funext fun z => propext ?_)).mp h₃)
    constructor
    · rintro ⟨⟨hz, hz'⟩, u, hu, huH⟩
      refine ⟨hz, hz', (hval _ hz' fun t => z (.inr t)).1 ?_⟩
      have h₄ : (fun q : Fin D.n × Fin s.d => s.emb₀ (I.proj fun j => z (.inl (q.1, j))) q.2) =
          u := funext fun q => congrFun (hu q.1).2 q.2
      rwa [h₄]
    · rintro ⟨hz, hz', h₄⟩
      exact ⟨⟨hz, hz'⟩, fun q => s.emb₀ (I.proj fun j => z (.inl (q.1, j))) q.2,
        fun i => ⟨hz i, rfl⟩, (hval _ hz' fun t => z (.inr t)).2 h₄⟩
  · -- the correspondence is definable
    have h₁ : L'.DefinableOver (univ : Set M) fun z : Fin D.n ⊕ Fin 1 → M =>
        (fun l => z (.inl l)) ∈ Car ∧ Sum.elim (fun l => z (.inl l)) (fun _ => z (.inr 0)) ∈ Q := by
      fun_prop (disch := assumption)
    refine definableOver_iff_definable.1 ((congrArg _ (funext fun z => propext ?_)).mp h₁)
    exact and_congr_right fun hz => (hΓ _ hz _).symm
  · -- the bounds
    refine ⟨fun x => encard_le_of_forall_fin fun m hm => ?_,
      fun m => encard_le_of_forall_fin fun x hx => ?_, encard_le_of_forall_fin fun x hx => ?_,
      encard_le_of_forall_fin fun m hm => ?_⟩
    · obtain ⟨z, hz, rfl⟩ := hsurj x
      exact hc.fst z hz m fun i => (hΓ z hz _).1 (hm i)
    · choose z hz hzx hzm using hx
      obtain ⟨i, j, hij, h₁⟩ := hc.snd m z hz hzm
      exact ⟨i, j, hij, (hzx i).symm.trans
        (((hrel' _ _ _ (hz i) (hz j) (hz j)).1.1 h₁).trans (hzx j))⟩
    · choose z hz hzx using fun i => hsurj (x i)
      by_contra h₁
      push Not at h₁
      obtain ⟨i, m, hm⟩ := hc.cofinite_fst z hz fun i j hij h₂ => h₁ i j hij (by
        rw [← hzx i, ← hzx j]
        exact (hrel' _ _ _ (hz i) (hz j) (hz j)).1.1 h₂)
      exact hx i ⟨m, z i, hz i, hzx i, hm⟩
    · by_contra h₁
      push Not at h₁
      obtain ⟨i, z, hz, hzm⟩ := hc.cofinite_snd m h₁
      exact hm i ⟨proj z, z, hz, rfl, hzm⟩

end P0010
