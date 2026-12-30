module

public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Finset.SymmDiff
public import Formalized.P0128.Spaces
import Mathlib.Algebra.Group.MinimalAxioms
import Formalized.P0128.Language

/-!
# P0128: finite sets with the parity of intersections

The language `P0128.parityLang` has one binary relation symbol `R`. The finite subsets of a set `S`
are a structure in this language: `R(X, Y)` means that `X ∩ Y` has an odd number of elements. We
consider three sentences.

1. `R(x, y)` implies `R(y, x)`.
2. For all `x` and `y` there is exactly one `z` such that for all `t`: `R(t, z)` holds if and only
   if exactly one of `R(t, x)` and `R(t, y)` holds.
3. For every `a` there is an `x` such that exactly one of `R(x, x)` and `R(x, a)` holds.

The results of this file are the following.

* `P0128.finset_model_parityAxioms_iff`: the finite subsets of `S` are a model of the three
  sentences if and only if `S` is infinite. The element `z` in (2) is the symmetric difference.
* `P0128.model_parityAxioms_iff`: a nonempty structure is a model of the three sentences if and only
  if it is a vector space over the field with two elements with a nondegenerate symmetric bilinear
  form `b` such that `R(x, y)` means `b(x, y) = 1`, and such that the function `b(x, x)` is not of
  the form `b(x, a)`.
* `P0128.MixedForms.separates_iff`: the function `f(x) = b(x, x)` is linear, and
  `B(x, y) = b(x, y) + f(x) f(y)` is an alternating form. The conditions on `b` say that `B` and `f`
  satisfy (S).
* `P0128.isSpaceTheory_parityAxioms`: two finite tuples in two models satisfy the same formulas if
  and only if they are isometric. So the results of `Formalized.P0128.Spaces` apply.
-/

@[expose] public section

namespace P0128

open FirstOrder Language Structure

universe w

/-! ### The language and the three sentences -/

/-- The only symbol of the language `P0128.parityLang` is a binary relation symbol. -/
inductive ParityRel : ℕ → Type
  | odd : ParityRel 2

/-- The language with one binary relation symbol `R`. -/
def parityLang : Language.{0, 0} := ⟨fun _ => Empty, ParityRel⟩

/-- The relation symbol `R`. -/
abbrev oddSymb : parityLang.Relations 2 := ParityRel.odd

/-- The language has only finitely many symbols. -/
instance : Finite parityLang.Symbols :=
  Finite.of_surjective (fun _ : Unit => Sum.inr ⟨2, oddSymb⟩) (by
    rintro (⟨_, f⟩ | ⟨_, ⟨⟩⟩)
    exacts [f.elim, ⟨(), rfl⟩])

/-- **The finite subsets of a set** with the relation "`X ∩ Y` has an odd number of elements". -/
instance finsetStructure (S : Type*) [DecidableEq S] : parityLang.Structure (Finset S) where
  funMap := fun f => f.elim
  RelMap := fun r => match r with
    | .odd => fun X => Odd (X 0 ∩ X 1).card

section Axioms

variable {α : Type*} {m : ℕ}

/-- The formula `R(s, t)`. -/
def odd (s t : parityLang.Term (α ⊕ Fin m)) : parityLang.BoundedFormula α m :=
  oddSymb.boundedFormula₂ s t

/-- The first sentence: `R(x, y)` implies `R(y, x)`. -/
def symmAxiom : parityLang.Sentence := ∀' ∀' (odd &0 &1 ⟹ odd &1 &0)

/-- The second sentence: for all `x` and `y` there is exactly one `z` such that for all `t`:
`R(t, z)` holds if and only if exactly one of `R(t, x)` and `R(t, y)` holds. That exactly one of two
formulas holds is written as the negation of their equivalence. In the formula `x`, `y` and `z` are
the variables `0`, `1` and `2`, and `t` is the last variable. The second half says that `z` is
unique: every element with the same property, here the variable `3`, is equal to `z`. -/
def sumAxiom : parityLang.Sentence :=
  ∀' ∀' ∃' ((∀' (odd &3 &2 ⇔ ∼(odd &3 &0 ⇔ odd &3 &1))) ⊓
    ∀' ((∀' (odd &4 &3 ⇔ ∼(odd &4 &0 ⇔ odd &4 &1))) ⟹ (&3 =' &2)))

/-- The third sentence: for every `a` there is an `x` such that exactly one of `R(x, x)` and
`R(x, a)` holds. In the formula `a` is the variable `0`, and `x` is the variable `1`. -/
def diagAxiom : parityLang.Sentence := ∀' ∃' ∼(odd &1 &1 ⇔ odd &1 &0)

/-- **The three sentences.** -/
def parityAxioms : parityLang.Theory := {symmAxiom, sumAxiom, diagAxiom}

end Axioms

/-! ### The meaning of the sentences -/

section Meaning

variable {M : Type*} [parityLang.Structure M]

/-- The relation `R(x, y)` of a structure. For finite sets it says that `x ∩ y` has an odd number of
elements. -/
def OddMeet (x y : M) : Prop := RelMap oddSymb ![x, y]

theorem finset_oddMeet_iff {S : Type*} [DecidableEq S] (X Y : Finset S) :
    OddMeet X Y ↔ Odd (X ∩ Y).card := Iff.rfl

private theorem relMap_iff (x : Fin 2 → M) : RelMap oddSymb x ↔ OddMeet (x 0) (x 1) := by
  rw [OddMeet, show x = ![x 0, x 1] from funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)]
  rfl

theorem realize_odd {α : Type*} {m : ℕ} (s t : parityLang.Term (α ⊕ Fin m)) (v : α → M)
    (xs : Fin m → M) : (odd s t).Realize v xs ↔
      OddMeet (s.realize (Sum.elim v xs)) (t.realize (Sum.elim v xs)) :=
  BoundedFormula.realize_rel₂

theorem realize_oddFormula {ι : Type*} (j k : ι) (v : ι → M) :
    (oddSymb.formula₂ (.var j) (.var k)).Realize v ↔ OddMeet (v j) (v k) :=
  Formula.realize_rel₂

/-- What the three sentences say. -/
theorem model_parityAxioms_iff_forall : M ⊨ parityAxioms ↔
    (∀ x y : M, OddMeet x y → OddMeet y x) ∧
      (∀ x y : M, ∃! z, ∀ t, OddMeet t z ↔ ¬ (OddMeet t x ↔ OddMeet t y)) ∧
      ∀ a : M, ∃ x, ¬ (OddMeet x x ↔ OddMeet x a) := by
  simp only [parityAxioms, Theory.model_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq]
  simp only [symmAxiom, sumAxiom, diagAxiom, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_not,
    BoundedFormula.realize_imp, BoundedFormula.realize_iff, BoundedFormula.realize_inf,
    BoundedFormula.realize_bdEqual, realize_odd]
  exact Iff.rfl

end Meaning

/-! ### Finite sets -/

theorem eq_one_iff_of_two {a b c : ZMod 2} :
    a = b + c ↔ (a = 1 ↔ ¬ (b = 1 ↔ c = 1)) := by
  revert a b c; decide

/-- The parity of the intersection is additive with respect to the symmetric difference. -/
theorem card_inter_symmDiff {S : Type*} [DecidableEq S] (T X Y : Finset S) :
    ((T ∩ symmDiff X Y).card : ZMod 2) = (T ∩ X).card + (T ∩ Y).card := by
  simp only [← Finset.filter_mem_eq_inter, ← Finset.sum_boole, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ X <;> by_cases h' : i ∈ Y <;> simp [Finset.mem_symmDiff, h, h']
  decide

/-- The set `T ∩ (X ∆ Y)` has an odd number of elements if and only if this is true for exactly one
of the sets `T ∩ X` and `T ∩ Y`. -/
theorem odd_card_inter_symmDiff {S : Type*} [DecidableEq S] (T X Y : Finset S) :
    Odd (T ∩ symmDiff X Y).card ↔ ¬ (Odd (T ∩ X).card ↔ Odd (T ∩ Y).card) := by
  simp only [← ZMod.natCast_eq_one_iff_odd]
  exact eq_one_iff_of_two.1 (card_inter_symmDiff T X Y)

/-- **The finite subsets of `S` satisfy the three sentences if and only if `S` is infinite.** If `S`
is finite, then (3) is false for `a = S`. -/
theorem finset_model_parityAxioms_iff (S : Type*) [DecidableEq S] :
    Finset S ⊨ parityAxioms ↔ Infinite S := by
  rw [model_parityAxioms_iff_forall]
  simp only [finset_oddMeet_iff]
  constructor
  · rintro ⟨-, -, h⟩
    by_contra hS
    rw [not_infinite_iff_finite] at hS
    have := Fintype.ofFinite S
    obtain ⟨X, hX⟩ := h Finset.univ
    simp at hX
  · intro hS
    have single (i : S) (X : Finset S) : Odd ({i} ∩ X).card ↔ i ∈ X := by
      by_cases h : i ∈ X <;> simp [h]
    refine ⟨fun X Y h => by rwa [Finset.inter_comm], fun X Y =>
      ⟨symmDiff X Y, fun T => odd_card_inter_symmDiff T X Y, fun Z hZ => ?_⟩, fun A => ?_⟩
    · ext i
      rw [← single i Z, ← single i (symmDiff X Y), hZ, odd_card_inter_symmDiff]
    · obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset A
      exact ⟨{i}, by simp [hi]⟩

/-! ### The symmetric form -/

/-- If a nonempty structure satisfies the first two sentences, then it is a vector space over the
field with two elements, and `R(x, y)` means `b(x, y) = 1` for a nondegenerate symmetric bilinear
form `b`. The sum of `x` and `y` is the element `z` in the second sentence. -/
theorem exists_symmForm {M : Type*} [parityLang.Structure M] [Nonempty M]
    (h₁ : ∀ x y : M, OddMeet x y → OddMeet y x)
    (h₂ : ∀ x y : M, ∃! z, ∀ t, OddMeet t z ↔ ¬ (OddMeet t x ↔ OddMeet t y)) :
    ∃ (_ : AddCommGroup M) (_ : Module (ZMod 2) M) (b : M →ₗ[ZMod 2] M →ₗ[ZMod 2] ZMod 2),
      (∀ x y, OddMeet x y ↔ b x y = 1) ∧ (∀ x y, b x y = b y x) ∧
        ∀ a, a ≠ 0 → ∃ x, b x a ≠ 0 := by
  classical
  let r : M → M → ZMod 2 := fun x y => if OddMeet x y then 1 else 0
  have hr (x y : M) : r x y = 1 ↔ OddMeet x y := by simp [r]
  have hsymm (x y : M) : r x y = r y x := by
    simp only [r, show OddMeet x y ↔ OddMeet y x from ⟨h₁ x y, h₁ y x⟩]
  choose add hadd huniq using h₂
  have hadd' (x y t : M) : r t (add x y) = r t x + r t y := by
    rw [eq_one_iff_of_two, hr, hr, hr]
    exact hadd x y t
  obtain ⟨x₀⟩ := ‹Nonempty M›
  have hz (t : M) : r t (add x₀ x₀) = 0 := (hadd' _ _ t).trans (CharTwo.add_self_eq_zero _)
  -- an element is determined by the function `r · x`
  have hinj (x y : M) (hxy : ∀ t, r t x = r t y) : x = y := by
    have h (z : M) (hzx : ∀ t, r t z = r t x) : z = add x (add x₀ x₀) := huniq _ _ z fun t => by
      rw [← hr, ← hr, ← hr, ← eq_one_iff_of_two, hzx, hz, add_zero]
    exact (h x fun _ => rfl).trans (h y fun t => (hxy t).symm).symm
  let _ : Zero M := ⟨add x₀ x₀⟩
  let _ : Add M := ⟨add⟩
  let _ : Neg M := ⟨id⟩
  have hzero (t : M) : r t 0 = 0 := hz t
  have hsum (t x y : M) : r t (x + y) = r t x + r t y := hadd' x y t
  have hself (x : M) : x + x = 0 := hinj _ _ fun t => by
    rw [hsum, hzero, CharTwo.add_self_eq_zero]
  let _ : AddCommGroup M :=
    { AddGroup.ofLeftAxioms (G := M) (fun x y z => hinj _ _ fun t => by simp only [hsum, add_assoc])
        (fun x => hinj _ _ fun t => by rw [hsum, hzero, zero_add]) hself with
      add_comm := fun x y => hinj _ _ fun t => by rw [hsum, hsum, add_comm] }
  let _ : Module (ZMod 2) M := AddCommGroup.zmodModule fun x => (two_nsmul x).trans (hself x)
  refine ⟨inferInstance, inferInstance, bilin r (fun x y z => ?_) hsum, fun x y => (hr x y).symm,
    hsymm, fun a ha => ?_⟩
  · rw [hsymm, hsum, hsymm z x, hsymm z y]
  · by_contra! h
    exact ha (hinj _ _ fun t => (h t).trans (hzero t).symm)

/-- **The models of the three sentences.** A nonempty structure satisfies the three sentences if and
only if it is a vector space over the field with two elements with a nondegenerate symmetric
bilinear form `b`, such that `R(x, y)` means `b(x, y) = 1`, and such that there is no `a` with
`b(x, x) = b(x, a)` for all `x`. -/
theorem model_parityAxioms_iff {M : Type*} [parityLang.Structure M] [Nonempty M] :
    M ⊨ parityAxioms ↔ ∃ (_ : AddCommGroup M) (_ : Module (ZMod 2) M)
      (b : M →ₗ[ZMod 2] M →ₗ[ZMod 2] ZMod 2), (∀ x y, OddMeet x y ↔ b x y = 1) ∧
        (∀ x y, b x y = b y x) ∧ (∀ a, a ≠ 0 → ∃ x, b x a ≠ 0) ∧ ∀ a, ∃ x, b x x ≠ b x a := by
  have hne {c d : ZMod 2} : c ≠ d ↔ ¬ (c = 1 ↔ d = 1) := by revert c d; decide
  rw [model_parityAxioms_iff_forall]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    obtain ⟨_, _, b, hb, hb', hb''⟩ := exists_symmForm h₁ h₂
    exact ⟨_, _, b, hb, hb', hb'', fun a => by simpa only [hne, ← hb] using h₃ a⟩
  · rintro ⟨_, _, b, hb, hb', hb'', h⟩
    refine ⟨fun x y => by simp [hb, hb' x y], fun x y => ⟨x + y, fun t => ?_, fun z hz => ?_⟩,
      fun a => by simpa only [hne, ← hb] using h a⟩
    · simp only [hb]
      exact eq_one_iff_of_two.1 (map_add _ _ _)
    · by_contra hzxy
      obtain ⟨t, ht⟩ := hb'' _ (sub_ne_zero.2 hzxy)
      have := hz t
      simp only [hb] at this
      rw [map_sub, eq_one_iff_of_two.2 this, map_add, sub_self] at ht
      exact ht rfl

/-! ### The alternating form and the functional -/

section Mixed

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- The symmetric form `b(x, y) = B(x, y) + f(x) f(y)` that belongs to an alternating form `B` and a
functional `f` over the field with two elements. -/
def MixedForms.symmForm (F : MixedForms (ZMod 2) Unit Unit V) :
    V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2 :=
  F.B () + (F.f ()).smulRight (F.f ())

theorem MixedForms.symmForm_apply (F : MixedForms (ZMod 2) Unit Unit V) (x y : V) :
    F.symmForm x y = F.B () x y + F.f () x * F.f () y := by
  simp [MixedForms.symmForm]

private theorem mul_self_of_two (c : ZMod 2) : c * c = c := by revert c; decide

theorem MixedForms.symmForm_self (F : MixedForms (ZMod 2) Unit Unit V) (x : V) :
    F.symmForm x x = F.f () x := by
  rw [F.symmForm_apply, F.alt, zero_add, mul_self_of_two]

/-- Every symmetric form `b` belongs to the functional `f(x) = b(x, x)` and to the alternating form
`B(x, y) = b(x, y) + f(x) f(y)`. -/
theorem exists_mixedForms (b : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) (hb : ∀ x y, b x y = b y x) :
    ∃ F : MixedForms (ZMod 2) Unit Unit V, F.symmForm = b := by
  have h2 (c d e : ZMod 2) : c + d + (d + e) = c + e := by revert c d e; decide
  let f : V →ₗ[ZMod 2] ZMod 2 := (AddMonoidHom.mk' (fun x => b x x) fun x y => by
    simp only [map_add, LinearMap.add_apply, hb y x, h2]).toZModLinearMap 2
  have hf (x : V) : f x = b x x := rfl
  refine ⟨⟨⟨fun _ => b + f.smulRight f, fun _ x => ?_⟩, fun _ => f⟩, ?_⟩
  · simp [hf, mul_self_of_two, CharTwo.add_self_eq_zero]
  · ext x y
    simp [MixedForms.symmForm_apply, add_assoc, CharTwo.add_self_eq_zero]

/-- The alternating form `B` and the functional `f` satisfy (S) if and only if the symmetric form
`b(x, y) = B(x, y) + f(x) f(y)` is nondegenerate and there is no `a` with `b(x, x) = b(x, a)` for
all `x`. The reason is that `B(x, a) + l f(x) = b(x, a) + (f(a) + l) f(x)`. -/
theorem MixedForms.separates_iff (F : MixedForms (ZMod 2) Unit Unit V) : F.Separates ↔
    (∀ a, a ≠ 0 → ∃ x, F.symmForm x a ≠ 0) ∧ ∀ a, ∃ x, F.symmForm x x ≠ F.symmForm x a := by
  have key (x a : V) (l : ZMod 2) : F.B () x a + l * F.f () x =
      F.symmForm x a + (F.f () a + l) * F.symmForm x x := by
    have h (c d e l : ZMod 2) : c + l * d = c + d * e + (e + l) * d := by revert c d e l; decide
    rw [F.symmForm_self, F.symmForm_apply, ← h]
  have h2 (c d : ZMod 2) : c + d ≠ 0 ↔ d ≠ c := by revert c d; decide
  constructor
  · refine fun h => ⟨fun a ha => ?_, fun a => ?_⟩
    · obtain ⟨x, hx⟩ := h (fun _ => a) (fun _ => F.f () a) (.inl fun h => ha (congrFun h ()))
      refine ⟨x, ?_⟩
      simpa [key, CharTwo.add_self_eq_zero] using hx
    · obtain ⟨x, hx⟩ := h (fun _ => a) (fun _ => F.f () a + 1) (by
        by_contra! h'
        have h₁ : a = 0 := congrFun h'.1 ()
        have h₂ : F.f () a + 1 = 0 := congrFun h'.2 ()
        simp [h₁] at h₂)
      refine ⟨x, (h2 _ _).1 ?_⟩
      simpa [key, ← add_assoc, CharTwo.add_self_eq_zero] using hx
  · rintro ⟨h₁, h₂⟩ a l hal
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, key]
    have h01 (c : ZMod 2) : c = 0 ∨ c = 1 := by revert c; decide
    rcases h01 (F.f () (a ()) + l ()) with h | h
    · obtain ⟨x, hx⟩ := h₁ (a ()) fun h0 => by
        rw [h0, map_zero, zero_add] at h
        exact hal.elim (fun h' => h' (funext fun _ => h0)) fun h' => h' (funext fun _ => h)
      exact ⟨x, by simpa [h] using hx⟩
    · obtain ⟨x, hx⟩ := h₂ (a ())
      exact ⟨x, by rw [h, one_mul]; exact (h2 _ _).2 hx⟩

/-- In a space with (S) a vector `x` is determined by the set of all `t` with `b(t, x) = 1`. -/
theorem MixedForms.eq_of_symmForm (F : MixedForms (ZMod 2) Unit Unit V) (hF : F.Separates)
    {x y : V} (h : ∀ t, F.symmForm t x = 1 ↔ F.symmForm t y = 1) : x = y := by
  have h01 {c d : ZMod 2} : (c = 1 ↔ d = 1) → c - d = 0 := by revert c d; decide
  by_contra hne
  obtain ⟨t, ht⟩ := (F.separates_iff.1 hF).1 _ (sub_ne_zero.2 hne)
  exact ht ((map_sub _ _ _).trans (h01 (h t)))

end Mixed

/-! ### Isometric tuples and formulas -/

/-- The structure on `V` is the one that belongs to the alternating form `B` and the functional `f`:
they satisfy (S), and `R(x, y)` means that `B(x, y) + f(x) f(y) = 1`. -/
def RepresentsParity (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] [parityLang.Structure V]
    (F : MixedForms (ZMod 2) Unit Unit V) : Prop :=
  F.Separates ∧ ∀ x y : V, OddMeet x y ↔ F.symmForm x y = 1

section Tuples

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V] [parityLang.Structure V]
  [AddCommGroup W] [Module (ZMod 2) W] [parityLang.Structure W]
  {F : MixedForms (ZMod 2) Unit Unit V} {H : MixedForms (ZMod 2) Unit Unit W} {ι : Type*}
  [Fintype ι] {v : ι → V} {w : ι → W}

/-- Isometric tuples satisfy the same atomic formulas. -/
theorem MixedIsometric.sameAtomic (hF : RepresentsParity V F) (hH : RepresentsParity W H)
    (h : MixedIsometric F H v w) : SameAtomic parityLang v w := by
  classical
  have hvar (t : parityLang.Term ι) : ∃ j, t = .var j := match t with
    | .var j => ⟨j, rfl⟩
    | .func f _ => f.elim
  refine ⟨fun s t => ?_, fun {l} r ts => ?_⟩
  · obtain ⟨j, rfl⟩ := hvar s
    obtain ⟨k, rfl⟩ := hvar t
    simpa [Pi.single_apply] using h.sum_eq_sum_iff (Pi.single j 1) (Pi.single k 1)
  · match l, r, ts with
    | _, .odd, ts =>
      obtain ⟨j, hj⟩ := hvar (ts 0)
      obtain ⟨k, hk⟩ := hvar (ts 1)
      rw [relMap_iff, relMap_iff, hF.2, hH.2, hj, hk]
      simp only [Term.realize_var, MixedForms.symmForm_apply, h.form, h.func]

/-- If two tuples have the same type and a linear combination of the second one is not zero, then
the same linear combination of the first one is not zero: a vector `t` with `b(t, ∑ cⱼ wⱼ) ≠ 0`
corresponds to a vector with the same values at the first tuple. -/
private theorem sum_ne_zero_of_sameType (hF : RepresentsParity V F) (hH : RepresentsParity W H)
    (h : parityLang.SameType v w) (c : ι → ZMod 2) (hc : ∑ j, c j • w j ≠ 0) :
    ∑ j, c j • v j ≠ 0 := by
  classical
  obtain ⟨t, ht⟩ := (H.separates_iff.1 hH.1).1 _ hc
  let φ : ι → parityLang.Formula (ι ⊕ Unit) := fun j =>
    oddSymb.formula₂ (.var (.inr ())) (.var (.inl j))
  obtain ⟨y, hy⟩ := h.symm.exists_forall_realize_sumElim
    (Finset.univ.image fun j => if OddMeet t (w j) then φ j else ∼(φ j)) (x := fun _ => t) (by
      intro ψ hψ
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hψ
      split_ifs with h
      · exact (realize_oddFormula _ _ _).2 h
      · exact fun h' => h ((realize_oddFormula _ _ _).1 h'))
  have hyt (j : ι) : F.symmForm (y ()) (v j) = H.symmForm t (w j) := by
    have h01 {c d : ZMod 2} : (c = 1 ↔ d = 1) → c = d := by revert c d; decide
    refine h01 ?_
    rw [← hF.2, ← hH.2]
    have := hy _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    split_ifs at this with h
    · exact iff_of_true ((realize_oddFormula _ _ _).1 this) h
    · exact iff_of_false (fun h' => this ((realize_oddFormula _ _ _).2 h')) h
  intro h0
  have h₁ : F.symmForm (y ()) (∑ j, c j • v j) = H.symmForm t (∑ j, c j • w j) := by
    simp only [map_sum, map_smul, hyt]
  rw [h0, map_zero] at h₁
  exact ht h₁.symm

omit [parityLang.Structure V] [parityLang.Structure W] in
/-- Two tuples are isometric if they satisfy the same linear equations, and if `b(x, y) = 1` is true
for the same pairs of entries. -/
theorem MixedIsometric.of_symmForm (h : ∀ c : ι → ZMod 2, ∑ j, c j • v j = 0 ↔ ∑ j, c j • w j = 0)
    (h' : ∀ j k, F.symmForm (v j) (v k) = 1 ↔ H.symmForm (w j) (w k) = 1) :
    MixedIsometric F H v w := by
  have h01 {c d : ZMod 2} : (c = 1 ↔ d = 1) → c = d := by revert c d; decide
  have hf (j : Unit) (k : ι) : F.f j (v k) = H.f j (w k) := by
    rw [← F.symmForm_self, ← H.symmForm_self, h01 (h' k k)]
  refine ⟨⟨h, fun i j k => ?_⟩, hf⟩
  have := h01 (h' j k)
  rw [F.symmForm_apply, H.symmForm_apply, hf, hf] at this
  exact add_right_cancel this

/-- Tuples that satisfy the same formulas are isometric. -/
theorem mixedIsometric_of_sameType (hF : RepresentsParity V F) (hH : RepresentsParity W H)
    (h : parityLang.SameType v w) : MixedIsometric F H v w := by
  refine .of_symmForm (fun c => ⟨?_, ?_⟩) fun j k => ?_
  · exact not_imp_not.1 (sum_ne_zero_of_sameType hF hH h c)
  · exact not_imp_not.1 (sum_ne_zero_of_sameType hH hF h.symm c)
  · rw [← hF.2, ← hH.2, ← realize_oddFormula, ← realize_oddFormula]
    exact h _

end Tuples

/-- **The theory of the three sentences is a theory of spaces** with one alternating form and one
functional over the field with two elements. -/
theorem isSpaceTheory_parityAxioms :
    IsSpaceTheory.{w} (K := ZMod 2) (I := Unit) (J := Unit) parityAxioms
      fun V _ _ _ F => RepresentsParity V F where
  exists_space M _ _ hM := by
    obtain ⟨_, _, b, hb, hb', hb'', h⟩ := model_parityAxioms_iff.1 hM
    obtain ⟨F, rfl⟩ := exists_mixedForms b hb'
    exact ⟨_, _, F, F.separates_iff.2 ⟨hb'', h⟩, hb⟩
  separates hF := hF.1
  infinite hF := hF.1.infinite
  sameType_iff hF hH := by
    refine ⟨mixedIsometric_of_sameType hF hH, fun h => ?_⟩
    have := hF.1.infinite
    have := hH.1.infinite
    exact h.sameType hF.1 hH.1 fun h' => h'.sameAtomic hF hH

end P0128
