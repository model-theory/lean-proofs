module

public import Mathlib.Algebra.Field.MinimalAxioms
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Tactic.MkIffOfInductiveProp
import Mathlib.Algebra.GroupWithZero.NeZero

/-!
# Fields that are given by relations

A field that is interpretable in a structure is given by three relations between tuples: the
relation that two tuples represent the same element, and the graphs of the addition and of the
multiplication. In this file we write down the conditions on three relations on a set `X` that say
that they define a field in this way, such that every condition is a first-order statement on the
elements of `X` (`P0021.IsFieldRel`), and we construct the field (`P0021.IsFieldRel.exists_field`).

We only consider fields in which every equation `x * x + x = a` has a solution. This condition is
first-order, it is true in all algebraically closed fields (`P0021.exists_mul_self_add_self`), and
it implies that the field is infinite (`P0021.infinite_of_exists_mul_self_add_self`): in a finite
field the map `x ↦ x * x + x` is not surjective, because it is not injective.
-/

@[expose] public section

universe u

namespace P0021

/-- If every equation `x * x + x = a` has a solution in the field `F`, then `F` is infinite. -/
theorem infinite_of_exists_mul_self_add_self {F : Type*} [Field F]
    (h : ∀ a : F, ∃ x, x * x + x = a) : Infinite F := by
  by_contra hF
  have : Finite F := not_infinite_iff_finite.1 hF
  have h₁ : Function.Injective fun x : F => x * x + x := Finite.injective_iff_surjective.2 h
  have h₂ : (0 : F) = -1 := h₁ (by simp)
  exact one_ne_zero (neg_eq_zero.1 h₂.symm)

/-- In an algebraically closed field every equation `x * x + x = a` has a solution. -/
theorem exists_mul_self_add_self {F : Type*} [Field F] [IsAlgClosed F] (a : F) :
    ∃ x, x * x + x = a := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (Polynomial.C 1 * Polynomial.X ^ 2 +
    Polynomial.C 1 * Polynomial.X + Polynomial.C (-a)) (by
      rw [Polynomial.degree_quadratic one_ne_zero]
      norm_num)
  refine ⟨x, ?_⟩
  simpa [Polynomial.IsRoot, pow_two, add_neg_eq_zero] using hx

variable {X : Type u}

/-- The relation `A` is the graph of a binary operation on the classes of the relation `E`. -/
@[mk_iff]
structure IsOpRel (E : X → X → Prop) (A : X → X → X → Prop) : Prop where
  mem : ∀ x y z, A x y z → E x x ∧ E y y ∧ E z z
  total : ∀ x y, E x x → E y y → ∃ z, A x y z
  unique : ∀ x y z x' y' z', A x y z → A x' y' z' → E x x' → E y y' → E z z'
  congr : ∀ x y z z', A x y z → E z z' → A x y z'

/-- The conditions on three relations `E`, `A` and `P` on a set `X` that say that they define a
field: the relation `E` is an equivalence relation on the set of all `x` with `E x x`, and `A` and
`P` are the graphs of the addition and of the multiplication of a field whose elements are the
classes of `E`. Moreover all equations `x * x + x = a` have a solution in this field. -/
@[mk_iff]
structure IsFieldRel (E : X → X → Prop) (A P : X → X → X → Prop) : Prop where
  symm : ∀ x y, E x y → E y x
  trans : ∀ x y z, E x y → E y z → E x z
  add : IsOpRel E A
  mul : IsOpRel E P
  add_assoc : ∀ x y z r s t, A x y r → A r z t → A y z s → A x s t
  mul_assoc : ∀ x y z r s t, P x y r → P r z t → P y z s → P x s t
  mul_comm : ∀ x y z, P x y z → P y x z
  left_distrib : ∀ x y z r s t s', A y z r → P x r t → P x y s → P x z s' → A s s' t
  exists_zero_one : ∃ o e, (E e e ∧ ¬ E o e) ∧ (∀ x, E x x → A o x x) ∧
    (∀ x, E x x → ∃ y, A y x o) ∧ (∀ x, E x x → P e x x) ∧ ∀ x, E x x → ¬ E x o → ∃ y, P x y e
  exists_root : ∀ a, E a a → ∃ x s, P x x s ∧ A s x a

/-- **The field.** Three relations that satisfy the conditions define a field. -/
theorem IsFieldRel.exists_field {E : X → X → Prop} {A P : X → X → X → Prop}
    (h : IsFieldRel E A P) : ∃ (F : Type u) (_ : Field F) (π : X → F),
      (∀ a, ∃ x, E x x ∧ π x = a) ∧
      (∀ x y, E x y ↔ (E x x ∧ E y y) ∧ π x = π y) ∧
      (∀ x y z, A x y z ↔ (E x x ∧ E y y ∧ E z z) ∧ π x + π y = π z) ∧
      (∀ x y z, P x y z ↔ (E x x ∧ E y y ∧ E z z) ∧ π x * π y = π z) ∧
      ∀ a : F, ∃ x, x * x + x = a := by
  classical
  have hE {x y : X} (hxy : E x y) : E x x ∧ E y y :=
    ⟨h.trans _ _ _ hxy (h.symm _ _ hxy), h.trans _ _ _ (h.symm _ _ hxy) hxy⟩
  let s : Setoid {x // E x x} := ⟨fun x y => E x y,
    ⟨fun x => x.2, fun hxy => h.symm _ _ hxy, fun hxy hyz => h.trans _ _ _ hxy hyz⟩⟩
  let F := Quotient s
  have hmk {x y : {x // E x x}} : (Quotient.mk s x : F) = Quotient.mk s y ↔ E x y := Quotient.eq
  have hrep (a : F) : ∃ x : {x // E x x}, Quotient.mk s x = a := Quotient.exists_rep a
  -- the operations
  have op {A : X → X → X → Prop} (hA : IsOpRel E A) : ∃ f : F → F → F,
      ∀ x y z : {x // E x x}, A x y z ↔ f (Quotient.mk s x) (Quotient.mk s y) =
        Quotient.mk s z := by
    choose g hg using fun x y : {x // E x x} => hA.total x y x.2 y.2
    let g' (x y : {x // E x x}) : {x // E x x} := ⟨g x y, (hA.mem _ _ _ (hg x y)).2.2⟩
    refine ⟨Quotient.map₂ g' fun x x' hx y y' hy =>
      hA.unique _ _ _ _ _ _ (hg x y) (hg x' y') hx hy, fun x y z => ?_⟩
    change A x y z ↔ (Quotient.mk s (g' x y) : F) = Quotient.mk s z
    rw [hmk]
    exact ⟨fun h => hA.unique _ _ _ _ _ _ (hg x y) h x.2 y.2, fun h => hA.congr _ _ _ _ (hg x y) h⟩
  obtain ⟨add, hadd⟩ := op h.add
  obtain ⟨mul, hmul⟩ := op h.mul
  obtain ⟨o, e, ⟨he, hoe⟩, hzero, hneg, hone, hinv⟩ := h.exists_zero_one
  have ho : E o o := (h.add.mem _ _ _ (hzero e he)).1
  let zero : F := Quotient.mk s ⟨o, ho⟩
  let one : F := Quotient.mk s ⟨e, he⟩
  have hneg' (a : F) : ∃ b, add b a = zero := by
    obtain ⟨x, rfl⟩ := hrep a
    obtain ⟨y, hy⟩ := hneg x x.2
    exact ⟨Quotient.mk s ⟨y, (h.add.mem _ _ _ hy).1⟩, (hadd ⟨y, _⟩ x ⟨o, ho⟩).1 hy⟩
  have hinv' (a : F) : ∃ b, (a ≠ zero → mul a b = one) ∧ (a = zero → b = zero) := by
    by_cases ha : a = zero
    · exact ⟨zero, fun h => (h ha).elim, fun _ => rfl⟩
    · obtain ⟨x, rfl⟩ := hrep a
      obtain ⟨y, hy⟩ := hinv x x.2 fun hx => ha (hmk.2 hx)
      exact ⟨Quotient.mk s ⟨y, (h.mul.mem _ _ _ hy).2.1⟩,
        fun _ => (hmul x ⟨y, _⟩ ⟨e, he⟩).1 hy, fun h => (ha h).elim⟩
  choose neg hneg using hneg'
  choose inv hinv using hinv'
  let _ : Add F := ⟨add⟩
  let _ : Mul F := ⟨mul⟩
  let _ : Neg F := ⟨neg⟩
  let _ : Inv F := ⟨inv⟩
  let _ : Zero F := ⟨zero⟩
  let _ : One F := ⟨one⟩
  let field : Field F := by
    refine Field.ofMinimalAxioms F (fun a b c => ?_) (fun a => ?_) hneg (fun a b c => ?_)
      (fun a b => ?_) (fun a => ?_) (fun a ha => (hinv a).1 ha) ((hinv zero).2 rfl)
      (fun a b c => ?_) ⟨zero, one, fun h => hoe (hmk.1 h)⟩
    · obtain ⟨x, rfl⟩ := hrep a
      obtain ⟨y, rfl⟩ := hrep b
      obtain ⟨z, rfl⟩ := hrep c
      obtain ⟨r, hr⟩ := hrep (add (Quotient.mk s x) (Quotient.mk s y))
      obtain ⟨t, ht⟩ := hrep (add (Quotient.mk s r) (Quotient.mk s z))
      obtain ⟨u, hu⟩ := hrep (add (Quotient.mk s y) (Quotient.mk s z))
      change add (add _ _) _ = add _ (add _ _)
      rw [← hr, ← ht, ← hu]
      exact ((hadd _ _ _).1 (h.add_assoc _ _ _ _ _ _ ((hadd _ _ _).2 hr.symm)
        ((hadd _ _ _).2 ht.symm) ((hadd _ _ _).2 hu.symm))).symm
    · obtain ⟨x, rfl⟩ := hrep a
      exact (hadd ⟨o, ho⟩ x x).1 (hzero x x.2)
    · obtain ⟨x, rfl⟩ := hrep a
      obtain ⟨y, rfl⟩ := hrep b
      obtain ⟨z, rfl⟩ := hrep c
      obtain ⟨r, hr⟩ := hrep (mul (Quotient.mk s x) (Quotient.mk s y))
      obtain ⟨t, ht⟩ := hrep (mul (Quotient.mk s r) (Quotient.mk s z))
      obtain ⟨u, hu⟩ := hrep (mul (Quotient.mk s y) (Quotient.mk s z))
      change mul (mul _ _) _ = mul _ (mul _ _)
      rw [← hr, ← ht, ← hu]
      exact ((hmul _ _ _).1 (h.mul_assoc _ _ _ _ _ _ ((hmul _ _ _).2 hr.symm)
        ((hmul _ _ _).2 ht.symm) ((hmul _ _ _).2 hu.symm))).symm
    · obtain ⟨x, rfl⟩ := hrep a
      obtain ⟨y, rfl⟩ := hrep b
      obtain ⟨r, hr⟩ := hrep (mul (Quotient.mk s y) (Quotient.mk s x))
      change mul _ _ = mul _ _
      rw [← hr]
      exact (hmul _ _ _).1 (h.mul_comm _ _ _ ((hmul _ _ _).2 hr.symm))
    · obtain ⟨x, rfl⟩ := hrep a
      exact (hmul ⟨e, he⟩ x x).1 (hone x x.2)
    · obtain ⟨x, rfl⟩ := hrep a
      obtain ⟨y, rfl⟩ := hrep b
      obtain ⟨z, rfl⟩ := hrep c
      obtain ⟨r, hr⟩ := hrep (add (Quotient.mk s y) (Quotient.mk s z))
      obtain ⟨t, ht⟩ := hrep (mul (Quotient.mk s x) (Quotient.mk s r))
      obtain ⟨u, hu⟩ := hrep (mul (Quotient.mk s x) (Quotient.mk s y))
      obtain ⟨u', hu'⟩ := hrep (mul (Quotient.mk s x) (Quotient.mk s z))
      change mul _ (add _ _) = add (mul _ _) (mul _ _)
      rw [← hr, ← ht, ← hu, ← hu']
      exact ((hadd _ _ _).1 (h.left_distrib _ _ _ _ _ _ _ ((hadd _ _ _).2 hr.symm)
        ((hmul _ _ _).2 ht.symm) ((hmul _ _ _).2 hu.symm) ((hmul _ _ _).2 hu'.symm))).symm
  let π (x : X) : F := if hx : E x x then Quotient.mk s ⟨x, hx⟩ else zero
  have hπ {x : X} (hx : E x x) : π x = Quotient.mk s ⟨x, hx⟩ := dite_eq_left hx
  refine ⟨F, field, π, fun a => ?_, fun x y => ?_, fun x y z => ?_, fun x y z => ?_, fun a => ?_⟩
  · obtain ⟨x, rfl⟩ := hrep a
    exact ⟨x, x.2, hπ x.2⟩
  · refine ⟨fun hxy => ⟨hE hxy, ?_⟩, fun ⟨⟨hx, hy⟩, hxy⟩ => ?_⟩
    · rw [hπ (hE hxy).1, hπ (hE hxy).2]
      exact hmk.2 hxy
    · rw [hπ hx, hπ hy] at hxy
      exact hmk.1 hxy
  · have key (hx : E x x) (hy : E y y) (hz : E z z) : A x y z ↔ π x + π y = π z := by
      rw [hπ hx, hπ hy, hπ hz]
      exact hadd ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩
    exact ⟨fun h' => ⟨h.add.mem _ _ _ h', (key (h.add.mem _ _ _ h').1 (h.add.mem _ _ _ h').2.1
      (h.add.mem _ _ _ h').2.2).1 h'⟩, fun h' => (key h'.1.1 h'.1.2.1 h'.1.2.2).2 h'.2⟩
  · have key (hx : E x x) (hy : E y y) (hz : E z z) : P x y z ↔ π x * π y = π z := by
      rw [hπ hx, hπ hy, hπ hz]
      exact hmul ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩
    exact ⟨fun h' => ⟨h.mul.mem _ _ _ h', (key (h.mul.mem _ _ _ h').1 (h.mul.mem _ _ _ h').2.1
      (h.mul.mem _ _ _ h').2.2).1 h'⟩, fun h' => (key h'.1.1 h'.1.2.1 h'.1.2.2).2 h'.2⟩
  · obtain ⟨x, rfl⟩ := hrep a
    obtain ⟨y, r, hy, hr⟩ := h.exists_root x x.2
    have hy' := h.mul.mem _ _ _ hy
    refine ⟨Quotient.mk s ⟨y, hy'.1⟩, ?_⟩
    change add (mul _ _) _ = _
    rw [(hmul ⟨y, hy'.1⟩ ⟨y, hy'.1⟩ ⟨r, hy'.2.2⟩).1 hy]
    exact (hadd ⟨r, hy'.2.2⟩ ⟨y, hy'.1⟩ x).1 hr

end P0021
