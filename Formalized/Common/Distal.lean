module

public import Formalized.Common.ElementarilyEquivalentTuples
public import Formalized.Common.IndependenceProperty
public import Formalized.Common.Indiscernible
public import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Order.Interval.Set.Infinite

/-!
# Distal theories

An NIP theory `T` is *distal* if all its indiscernible sequences are distal. This notion is due to
P. Simon, *Distal and non-distal NIP theories*, Ann. Pure Appl. Logic 164 (2013), 294–318,
arXiv:1103.2239v2. We write `I₁ + b + I₂` for the sequence that consists of a sequence `I₁`, one
more tuple `b` and a sequence `I₂`. By Lemma 2.7 of this paper, the theory `T` is distal if and only
if the following is true in the models of `T`:

*Let `I₁` and `I₂` be nonempty sequences of tuples without first and last elements, let `b` be a
tuple, and let `B` be a set. If `I₁ + I₂` is indiscernible over `B`, and if `I₁ + b + I₂` is
indiscernible over the empty set, then `I₁ + b + I₂` is indiscernible over `B`.*

We take this as the definition.

* `FirstOrder.Language.Theory.IsDistal`: the definition. The sequence `I₁ + b + I₂` is given by one
  family of tuples that is indexed by a linear order `J`, and `b` is its member at the place `j₀`.
  Finite tuples are enough, because a formula has only finitely many variables. The models and the
  orders `J` are in the lowest possible universes. By the theorem of Löwenheim and Skolem this is no
  restriction.
* `FirstOrder.Language.Theory.IsDistal.isIndiscernibleSeq_of_two`: distal theories have the property
  that is the definition of distal sequences in the paper of Simon (Definition 2.1): if both
  `I₁ + b₁ + I₂ + I₃` and `I₁ + I₂ + b₂ + I₃` are indiscernible, then so is
  `I₁ + b₁ + I₂ + b₂ + I₃`. The other implication between the two properties needs that `T` is NIP,
  and it is not proved here.
* `FirstOrder.Language.Theory.isDistal_completeTheory`: a criterion for the complete theory of a
  structure `M`. It only speaks about tuples in `M` and finitely many formulas at a time.

The theory of an infinite set without further structure is NIP, but not distal. This is proved in
`Formalized.Common.DistalExample`.
-/

@[expose] public section

universe u v w

open Set

namespace FirstOrder.Language

variable {L : Language.{u, v}}

/-- A formula `φ(x; y)` contains only finitely many of the variables `y`. -/
theorem Formula.exists_fin_right {α β : Type*} (φ : L.Formula (α ⊕ β)) :
    ∃ (m : ℕ) (g : Fin m → β) (φ' : L.Formula (α ⊕ Fin m)), ∀ (M : Type w) [L.Structure M]
      (x : α → M) (y : β → M), φ'.Realize (Sum.elim x (y ∘ g)) ↔ φ.Realize (Sum.elim x y) := by
  classical
  let t := φ.freeVarFinset.toRight
  let e : φ.freeVarFinset → α ⊕ Fin t.card := fun x => match x with
    | ⟨.inl i, _⟩ => .inl i
    | ⟨.inr i, hi⟩ => .inr (t.equivFin ⟨i, Finset.mem_toRight.2 hi⟩)
  refine ⟨t.card, fun i => t.equivFin.symm i, φ.restrictFreeVar e, fun M _ x y => ?_⟩
  refine BoundedFormula.realize_restrictFreeVar (Sum.elim x y) ?_
  rintro ⟨i | i, hi⟩ <;> simp [e]

namespace Theory

/-- An NIP theory `T` is **distal** if it has the following property. Let `J` be a linear order, and
let `j₀` be an element such that the set of all `j < j₀` and the set of all `j > j₀` are not empty
and have neither a first nor a last element. Let `a` be a sequence of tuples in a model of `T` that
is indexed by `J`, and let `B` be a set of elements of this model. If the sequence `a` is
indiscernible over the empty set, and if it becomes indiscernible over `B` when the tuple at the
place `j₀` is omitted, then `a` is indiscernible over `B`. -/
def IsDistal (T : L.Theory) : Prop :=
  T.IsNIP ∧ ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T] (J : Type) [LinearOrder J]
    (j₀ : J) [Nonempty (Iio j₀)] [NoMinOrder (Iio j₀)] [NoMaxOrder (Iio j₀)]
    [Nonempty (Ioi j₀)] [NoMinOrder (Ioi j₀)] [NoMaxOrder (Ioi j₀)]
    (n : ℕ) (a : J → Fin n → M) (B : Set M),
      L.IsIndiscernibleSeq B (fun j : {j // j ≠ j₀} => a j) → L.IsIndiscernibleSeq ∅ a →
        L.IsIndiscernibleSeq B a

/-- **A criterion for distal theories.** Let `M` be a structure whose complete theory is NIP.
Suppose that for every formula `φ(x; y)` there are finitely many formulas `χₖ(x, x')` and
`ρₖ(x; y)` with the following property: if `(x, x')` and `(x', x'')` satisfy the same formulas
`χₖ`, and if `x` and `x''` satisfy the same formulas `ρₖ(x; y)` for a tuple `y`, then `φ(x; y)` and
`φ(x'; y)` are equivalent. Then the complete theory of `M` is distal. -/
theorem isDistal_completeTheory {M : Type w} [L.Structure M] [Nonempty M]
    (hNIP : (L.completeTheory M).IsNIP)
    (h : ∀ (n m : ℕ) (φ : L.Formula (Fin n ⊕ Fin m)), ∃ (κ κ' : Type) (_ : Finite κ)
      (_ : Finite κ') (χ : κ → L.Formula (Fin n ⊕ Fin n)) (ρ : κ' → L.Formula (Fin n ⊕ Fin m)),
      ∀ (x x' x'' : Fin n → M) (y : Fin m → M),
        (∀ k, (χ k).Realize (Sum.elim x x') ↔ (χ k).Realize (Sum.elim x' x'')) →
        (∀ k, (ρ k).Realize (Sum.elim x y) ↔ (ρ k).Realize (Sum.elim x'' y)) →
          (φ.Realize (Sum.elim x y) ↔ φ.Realize (Sum.elim x' y))) :
    (L.completeTheory M).IsDistal := by
  classical
  refine ⟨hNIP, fun U _ _ _ J _ j₀ _ _ _ _ _ _ n a B hB h₀ => ?_⟩
  -- the property of the formulas `φ(x; y)` holds for the tuples at the places `i < j₀ < j`
  have key {m : ℕ} (φ : L.Formula (Fin n ⊕ Fin m)) {i j : J} (hi : i < j₀) (hj : j₀ < j)
      {y : Fin m → U} (hy : ∀ ρ : L.Formula (Fin n ⊕ Fin m),
        ρ.Realize (Sum.elim (a i) y) ↔ ρ.Realize (Sum.elim (a j) y)) :
      φ.Realize (Sum.elim (a i) y) ↔ φ.Realize (Sum.elim (a j₀) y) := by
    obtain ⟨κ, κ', _, _, χ, ρ, hM⟩ := h n m φ
    -- finitely many formulas about the tuples at these three places and `y`
    let s (t t' : Fin 3) : Fin n ⊕ Fin n → (Fin 3 × Fin n) ⊕ Fin m :=
      Sum.elim (fun l => Sum.inl (t, l)) fun l => Sum.inl (t', l)
    let r (t : Fin 3) : Fin n ⊕ Fin m → (Fin 3 × Fin n) ⊕ Fin m :=
      Sum.elim (fun l => Sum.inl (t, l)) Sum.inr
    let ψ : (κ × Bool) ⊕ ((κ' × Bool) ⊕ Bool) → L.Formula ((Fin 3 × Fin n) ⊕ Fin m) :=
      Sum.elim (fun k => (χ k.1).relabel (bif k.2 then s 0 1 else s 1 2))
        (Sum.elim (fun k => (ρ k.1).relabel (bif k.2 then r 0 else r 2))
          fun b => φ.relabel (bif b then r 0 else r 1))
    have hMU : M ≅[L] U := ((completeTheory.isComplete L M).models_elementarily_equivalent U M).symm
    obtain ⟨d, hd⟩ := hMU.exists_forall_realize_iff ψ
      (Sum.elim (fun p => a (![i, j₀, j] p.1) p.2) y)
    have hχ (k : κ) (b : Bool) := hd (Sum.inl (k, b))
    have hρ (k : κ') (b : Bool) := hd (Sum.inr (Sum.inl (k, b)))
    have hφ (b : Bool) := hd (Sum.inr (Sum.inr b))
    have hij : i < j := hi.trans hj
    have hχ' (k : κ) : (χ k).Realize (Sum.elim (a i) (a j₀)) ↔
        (χ k).Realize (Sum.elim (a j₀) (a j)) := by
      have := sameTypeOver_empty_iff.1 (h₀.sameTypeOver (e := fun b : Bool => bif b then j₀ else i)
        (e' := fun b : Bool => bif b then j else j₀) (by
          rintro (_ | _) (_ | _) <;> simp [hi, hj, hi.not_gt, hj.not_gt]))
        ((χ k).relabel (Sum.elim (fun l => (false, l)) fun l => (true, l)))
      rw [Formula.realize_relabel, Formula.realize_relabel, Sum.comp_elim, Sum.comp_elim] at this
      exact this
    simp only [ψ, s, r, Sum.elim_inl, Sum.elim_inr, Formula.realize_relabel] at hχ hρ hφ
    have hχ₁ (k : κ) := hχ k true
    have hχ₂ (k : κ) := hχ k false
    have hρ₁ (k : κ') := hρ k true
    have hρ₂ (k : κ') := hρ k false
    have hφ₁ := hφ true
    have hφ₂ := hφ false
    simp only [Bool.cond_true, Bool.cond_false, Sum.comp_elim] at hχ₁ hχ₂ hρ₁ hρ₂ hφ₁ hφ₂
    have := hM (fun l => d (.inl (0, l))) (fun l => d (.inl (1, l))) (fun l => d (.inl (2, l)))
      (fun l => d (.inr l)) (fun k => (hχ₁ k).trans ((hχ' k).trans (hχ₂ k).symm))
      fun k => (hρ₁ k).trans ((hy (ρ k)).trans (hρ₂ k).symm)
    exact hφ₁.symm.trans (this.trans hφ₂)
  -- an increasing tuple that contains `j₀` has the same type over `B` as one that does not
  have havoid {k : ℕ} {f : Fin k → J} (hf : StrictMono f) : ∃ f' : Fin k → J, StrictMono f' ∧
      (∀ l, f' l ≠ j₀) ∧
        L.SameTypeOver B (fun x : Fin k × Fin n => a (f x.1) x.2) fun x => a (f' x.1) x.2 := by
    by_cases hf₀ : ∃ l, f l = j₀
    swap
    · exact ⟨f, hf, not_exists.1 hf₀, .refl _ _⟩
    obtain ⟨l₀, hl₀⟩ := hf₀
    -- elements `i < j₀ < j` that are close to `j₀`
    obtain ⟨i, hi, hfi⟩ : ∃ i < j₀, ∀ l < l₀, f l < i := by
      obtain ⟨b, hb⟩ := Finite.exists_le (α := Iio j₀)
        fun l : {l // l < l₀} => ⟨f l, hl₀ ▸ hf l.2⟩
      obtain ⟨c, hc⟩ := exists_gt b
      exact ⟨c, c.2, fun l hl => (hb ⟨l, hl⟩).trans_lt hc⟩
    obtain ⟨j, hj, hfj⟩ : ∃ j, j₀ < j ∧ ∀ l, l₀ < l → j < f l := by
      obtain ⟨b, hb⟩ := Finite.exists_ge (α := Ioi j₀)
        fun l : {l // l₀ < l} => ⟨f l, hl₀ ▸ hf l.2⟩
      obtain ⟨c, hc⟩ := exists_lt b
      exact ⟨c, c.2, fun l hl => hc.trans_le (hb ⟨l, hl⟩)⟩
    -- the tuple `f` with `t` in place of `j₀`
    let F (t : J) : Fin k → J := Function.update f l₀ t
    have hF₀ : F j₀ = f := Function.update_eq_self_iff.2 hl₀.symm
    have hmono {t : J} (h₁ : ∀ l < l₀, f l < t) (h₂ : ∀ l, l₀ < l → t < f l) :
        StrictMono (F t) := by
      intro l l' hl
      by_cases h : l = l₀
      · subst h
        simpa [F, Function.update_of_ne hl.ne'] using h₂ l' hl
      · by_cases h' : l' = l₀
        · subst h'
          simpa [F, Function.update_of_ne h] using h₁ l hl
        · simpa [F, Function.update_of_ne h, Function.update_of_ne h'] using hf hl
    have hne {t : J} (ht : t ≠ j₀) (l : Fin k) : F t l ≠ j₀ := by
      by_cases h : l = l₀
      · subst h
        simpa [F] using ht
      · simpa [F, Function.update_of_ne h, ← hl₀] using hf.injective.ne h
    have hFi : StrictMono (F i) := hmono hfi fun l hl => hi.trans (hl₀ ▸ hf hl)
    have hFj : StrictMono (F j) := hmono (fun l hl => (hl₀ ▸ hf hl : f l < j₀).trans hj) hfj
    have hij : L.SameTypeOver B (fun x : Fin k × Fin n => a (F i x.1) x.2)
        fun x => a (F j x.1) x.2 :=
      hB.sameTypeOver (e := fun l => ⟨F i l, hne hi.ne l⟩) (e' := fun l => ⟨F j l, hne hj.ne' l⟩)
        fun l l' => hFi.lt_iff_lt.trans hFj.lt_iff_lt.symm
    refine ⟨F i, hFi, hne hi.ne, fun φ => ?_⟩
    -- the other coordinates and the parameters
    let e : {x : Fin k × Fin n // x.1 ≠ l₀} ⊕ B → U := Sum.elim (fun x => a (f x.1.1) x.1.2) (↑)
    let q : (Fin k × Fin n) ⊕ B → Fin n ⊕ ({x : Fin k × Fin n // x.1 ≠ l₀} ⊕ B) :=
      Sum.elim (fun x => if h : x.1 = l₀ then .inl x.2 else .inr (.inl ⟨x, h⟩))
        fun b => .inr (.inr b)
    let q' : Fin n ⊕ ({x : Fin k × Fin n // x.1 ≠ l₀} ⊕ B) → (Fin k × Fin n) ⊕ B :=
      Sum.elim (fun t => .inl (l₀, t)) (Sum.elim (fun x => .inl x.1) .inr)
    have hq (t : J) : Sum.elim (a t) e ∘ q = Sum.elim (fun x => a (F t x.1) x.2) (↑) := by
      funext x
      rcases x with ⟨l, x⟩ | b
      · by_cases h : l = l₀
        · subst h
          simp [q, F]
        · simp [q, F, e, h]
      · rfl
    have hq' (t : J) : Sum.elim (fun x : Fin k × Fin n => a (F t x.1) x.2) (↑) ∘ q' =
        Sum.elim (a t) e := by
      funext x
      rcases x with x | ⟨⟨l, x⟩, h⟩ | b
      · simp [q', F]
      · simp only [q', F, e, Function.comp_apply, Sum.elim_inr, Sum.elim_inl]
        rw [Function.update_of_ne h]
      · rfl
    obtain ⟨m, g, φ', hφ'⟩ := (φ.relabel q).exists_fin_right
    have hφ (t : J) : φ.Realize (Sum.elim (fun x => a (F t x.1) x.2) (↑)) ↔
        φ'.Realize (Sum.elim (a t) (e ∘ g)) := by
      rw [hφ', Formula.realize_relabel, hq]
    have hρ (ρ : L.Formula (Fin n ⊕ Fin m)) (t : J) : ρ.Realize (Sum.elim (a t) (e ∘ g)) ↔
        (ρ.relabel (q' ∘ Sum.map id g)).Realize (Sum.elim (fun x => a (F t x.1) x.2) (↑)) := by
      rw [Formula.realize_relabel, ← Function.comp_assoc, hq', Sum.elim_comp_map, Function.comp_id]
    have := (hφ i).trans ((key φ' hi hj fun ρ => by rw [hρ, hρ]; exact hij _).trans (hφ j₀).symm)
    rw [hF₀] at this
    exact this.symm
  intro k f g hf hg
  obtain ⟨f', hf', hf₀, h⟩ := havoid hf
  obtain ⟨g', hg', hg₀, h'⟩ := havoid hg
  have hfg : L.SameTypeOver B (fun x : Fin k × Fin n => a (f' x.1) x.2) fun x => a (g' x.1) x.2 :=
    hB.sameTypeOver (e := fun l => ⟨f' l, hf₀ l⟩) (e' := fun l => ⟨g' l, hg₀ l⟩)
      fun l l' => hf'.lt_iff_lt.trans hg'.lt_iff_lt.symm
  exact sameTypeOver_iff_withConstants.1 (h.trans (hfg.trans h'.symm))

/-- **Two cuts.** Let `T` be a distal theory, and let `J` be a dense linear order without endpoints.
Let `a` be a sequence of tuples in a model of `T` that is indexed by `J`, and let `j₁ < j₂` be
elements of `J`. If the sequence is indiscernible without the tuple at the place `j₁`, and also
without the tuple at the place `j₂`, then the whole sequence is indiscernible. This is the
definition of distal sequences by Simon. -/
theorem IsDistal.isIndiscernibleSeq_of_two {T : L.Theory} (hT : T.IsDistal) {M : Type (max u v)}
    [L.Structure M] [Nonempty M] [M ⊨ T] {J : Type} [LinearOrder J] [DenselyOrdered J]
    [NoMinOrder J] [NoMaxOrder J] {j₁ j₂ : J} (hj : j₁ < j₂) {n : ℕ} {a : J → Fin n → M}
    (h₁ : L.IsIndiscernibleSeq ∅ fun j : {j // j ≠ j₁} => a j)
    (h₂ : L.IsIndiscernibleSeq ∅ fun j : {j // j ≠ j₂} => a j) : L.IsIndiscernibleSeq ∅ a := by
  classical
  -- the tuples at the places before `j₂`, over the entries of the tuples at the other places
  let B : Set M := {m | ∃ j, j₂ ≤ j ∧ ∃ t, a j t = m}
  have h₃ : L.IsIndiscernibleSeq B fun j : Iio j₂ => a j := by
    refine hT.2 M (Iio j₂) ⟨j₁, hj⟩ n (fun j => a j) B (fun k f g hf hg => ?_) ?_
    · have hne (j : {j : Iio j₂ // j ≠ ⟨j₁, hj⟩}) : ((j : Iio j₂) : J) ≠ j₁ := fun h =>
        j.2 (Subtype.ext h)
      have hne' (j : {j // j₂ ≤ j}) : (j : J) ≠ j₁ := (hj.trans_le j.2).ne'
      -- the two tuples together with all places from `j₂` on are ordered in the same way
      have h := sameTypeOver_empty_iff.1 (h₁.sameTypeOver (J := Fin k ⊕ {j // j₂ ≤ j})
        (e := Sum.elim (fun l => ⟨f l, hne _⟩) fun j => ⟨j, hne' j⟩)
        (e' := Sum.elim (fun l => ⟨g l, hne _⟩) fun j => ⟨j, hne' j⟩) (by
          rintro (l | j) (l' | j')
          · exact hf.lt_iff_lt.trans hg.lt_iff_lt.symm
          · exact iff_of_true ((f l).1.2.trans_le j'.2) ((g l).1.2.trans_le j'.2)
          · exact iff_of_false ((f l').1.2.trans_le j.2).not_gt ((g l').1.2.trans_le j.2).not_gt
          · exact Iff.rfl))
      choose p hp t ht using fun b : B => b.2
      have h := h.comp (Sum.elim (fun x => (.inl x.1, x.2)) fun b => (.inr ⟨p b, hp b⟩, t b) :
        (Fin k × Fin n) ⊕ B → (Fin k ⊕ {j // j₂ ≤ j}) × Fin n)
      refine sameTypeOver_iff_withConstants.1 ?_
      change L.SameType _ _
      convert h using 1 <;> funext x <;> rcases x with x | b <;> first | rfl | exact (ht b).symm
    · exact h₂.comp_strictMono (e := fun j : Iio j₂ => ⟨j, ne_of_lt j.2⟩) fun _ _ h => h
  -- an increasing tuple that contains `j₁` has the same type as one that does not
  have havoid {k : ℕ} {f : Fin k → J} (hf : StrictMono f) : ∃ f' : Fin k → J, StrictMono f' ∧
      (∀ l, f' l ≠ j₁) ∧
        L.SameType (fun x : Fin k × Fin n => a (f x.1) x.2) fun x => a (f' x.1) x.2 := by
    by_cases hf₀ : ∃ l, f l = j₁
    swap
    · exact ⟨f, hf, not_exists.1 hf₀, .refl _⟩
    obtain ⟨l₀, hl₀⟩ := hf₀
    obtain ⟨d, hd₁, hd₂, hd₃⟩ : ∃ d, j₁ < d ∧ d < j₂ ∧ ∀ l, l₀ < l → d < f l := by
      obtain ⟨b, hb⟩ := Finite.exists_ge (α := Ioi j₁)
        fun l : {l // l₀ < l} => ⟨f l, hl₀ ▸ hf l.2⟩
      obtain ⟨d, hd, hd'⟩ := exists_between (lt_min (show j₁ < b from b.2) hj)
      exact ⟨d, hd, hd'.trans_le (min_le_right _ _), fun l hl =>
        (hd'.trans_le (min_le_left _ _)).trans_le (hb ⟨l, hl⟩)⟩
    let F : Fin k → J := Function.update f l₀ d
    have hF₀ : F l₀ = d := by simp [F]
    have hF₁ {l : Fin k} (hl : l ≠ l₀) : F l = f l := Function.update_of_ne hl _ _
    have hF : StrictMono F := by
      intro l l' hl
      by_cases h : l = l₀
      · subst h
        rw [hF₀, hF₁ hl.ne']
        exact hd₃ l' hl
      · by_cases h' : l' = l₀
        · subst h'
          rw [hF₀, hF₁ h]
          exact (hl₀ ▸ hf hl : f l < j₁).trans hd₁
        · rw [hF₁ h, hF₁ h']
          exact hf hl
    have hlt {l : Fin k} (hl : f l < j₂) : F l < j₂ := by
      by_cases h : l = l₀
      · rw [h, hF₀]
        exact hd₂
      · rwa [hF₁ h]
    refine ⟨F, hF, fun l => ?_, ?_⟩
    · by_cases h : l = l₀
      · rw [h, hF₀]
        exact hd₁.ne'
      · rw [hF₁ h, ← hl₀]
        exact hf.injective.ne h
    have h := (h₃.sameTypeOver (J := {l // f l < j₂}) (e := fun l => ⟨f l, l.2⟩)
      (e' := fun l => ⟨F l, hlt l.2⟩) fun l l' => hf.lt_iff_lt.trans hF.lt_iff_lt.symm).comp
        (fun x : Fin k × Fin n => if h : f x.1 < j₂ then .inl (⟨x.1, h⟩, x.2)
          else .inr ⟨a (f x.1) x.2, f x.1, not_lt.1 h, x.2, rfl⟩ :
            Fin k × Fin n → ({l // f l < j₂} × Fin n) ⊕ B)
    convert h using 1 <;> funext x <;> by_cases hx : f x.1 < j₂
    · simp [hx]
    · simp [hx]
    · simp [hx]
    · have : x.1 ≠ l₀ := fun h => hx (by rw [h, hl₀]; exact hj)
      simp [hx, hF₁ this]
  refine isIndiscernibleSeq_empty_iff.2 fun k f g hf hg => ?_
  obtain ⟨f', hf', hf₀, h⟩ := havoid hf
  obtain ⟨g', hg', hg₀, h'⟩ := havoid hg
  have hfg := sameTypeOver_empty_iff.1 (h₁.sameTypeOver (e := fun l => ⟨f' l, hf₀ l⟩)
    (e' := fun l => ⟨g' l, hg₀ l⟩) fun l l' => hf'.lt_iff_lt.trans hg'.lt_iff_lt.symm)
  exact h.trans (hfg.trans h'.symm)

end Theory

end FirstOrder.Language
