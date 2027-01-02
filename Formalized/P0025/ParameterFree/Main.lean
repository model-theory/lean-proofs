module

public import Formalized.P0025.ParameterFree.Induction
public import Formalized.P0025.Sentences.Main

/-!
# P0025: the nonstandard models of parameter-free bounded existential induction

Let `M` be a nonstandard model of `PA⁻` that satisfies induction for all bounded existential
formulas without parameters. We show that `M` has a nonstandard initial segment that satisfies Peano
arithmetic (`P0025.hasPASegment_of_freeInduction`).

By `P0025.hasPASegment_of_tab`, it is enough to find a table of nonstandard length `l`, that is,
elements `a`, `b` with `Tab l a b`. Let `C(l, a, b, z)` be the bounded existential formula of
`P0025.TabCert`. In `ℕ` it implies `Tab l a b`, and for every `l` there are `a`, `b`, `z` with
`C(l, a, b, z)`. We say that `x` is *bad* if there are `l, a, b, z ≤ x` such that `C(l, a, b, z)` is
true and `Tab l a b` is false. This is expressed by a bounded existential formula. No standard `x`
is bad, because `C` implies `Tab` in `ℕ`. We say that `l` is *short* for `x` if `l ≤ x`, and there
are `a, b, z ≤ x` with `C(l, a, b, z)`. Every standard `l` is short for every nonstandard `x`.

So we need an element `x` that is not bad, and a nonstandard `l` that is short for `x`. For a fixed
nonstandard `x` that is not bad, induction with the parameter `x` would give such an `l`, because
otherwise the short elements would be exactly the standard ones. Without parameters we argue as
follows.

* If some element is bad, then there is an `x` such that `x + 1` is bad, but `x` is not. This `x` is
  nonstandard. Uniform induction for the formula "`x` is bad, or `x + 1` is bad and `l` is short for
  `x`" shows that for one of these `x` there is a nonstandard `l` that is short for `x`.
* If no element is bad, and the sentence `τ` is true, then we know the result already.
* If no element is bad, and the sentence `τ = ∀ v, θ(v)` is false, then uniform induction for the
  formula "`θ(v)`, or `l` is short for the sum of the elements `v`" gives a nonstandard `l`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

universe u

namespace P0025

open Question

/-! ### The formulas -/

section Formulas

variable {M : Type u} [PAMinus M] (C : Fml (Fin 4))

/-- The element `l` is *short* for `x`: we have `l ≤ x`, and there are `a, b, z ≤ x` with
`C(l, a, b, z)`. -/
def Short (l x : M) : Prop := l ≤ x ∧ ∃ a ≤ x, ∃ b ≤ x, ∃ z ≤ x, C.Holds ![l, a, b, z]

/-- The element `x` is *bad*: there are `l, a, b, z ≤ x` such that `C(l, a, b, z)` is true and
`Tab l a b` is false. -/
def Bad (x : M) : Prop :=
  ∃ l ≤ x, ∃ a ≤ x, ∃ b ≤ x, ∃ z ≤ x, C.Holds ![l, a, b, z] ∧ ¬ Tab l a b

/-- The formula that defines `P0025.Short`. The variable `none` is `l`, and `x` is the value of the
term `t`. -/
def shortFml {α : Type} (t : Trm α) : Fml (Option α) :=
  .and (.le (.var none) (t.map some)) (.bex (t.map some) (.bex (t.map (some ∘ some))
    (.bex (t.map (some ∘ some ∘ some))
      (C.map ![some (some (some none)), some (some none), some none, none]))))

/-- The formula that defines `P0025.Bad`. Here `x` is the value of the term `t`. -/
noncomputable def badFml {α : Type} (t : Trm α) : Fml α :=
  .bex t (.bex (t.map some) (.bex (t.map (some ∘ some)) (.bex (t.map (some ∘ some ∘ some))
    (.and (C.map ![some (some (some none)), some (some none), some none, none])
      (.not (tabFml.map ![some (some (some none)), some (some none), some none]))))))

theorem holds_shortFml {α : Type} (t : Trm α) (p : α → M) (l : M) :
    (shortFml C t).Holds (push l p) ↔ Short C l (t.val p) := by
  simp only [shortFml, Fml.Holds, Trm.val_map, Fml.holds_map, Short]
  refine and_congr Iff.rfl (exists_congr fun a => and_congr Iff.rfl (exists_congr fun b =>
    and_congr Iff.rfl (exists_congr fun z => and_congr Iff.rfl ?_)))
  refine iff_of_eq (congrArg C.Holds (funext fun i => ?_))
  fin_cases i <;> rfl

theorem holds_badFml {α : Type} (t : Trm α) (p : α → M) :
    (badFml C t).Holds p ↔ Bad C (t.val p) := by
  simp only [badFml, Fml.Holds, Trm.val_map, Fml.holds_map, Bad]
  refine exists_congr fun l => and_congr Iff.rfl (exists_congr fun a => and_congr Iff.rfl
    (exists_congr fun b => and_congr Iff.rfl (exists_congr fun z => and_congr Iff.rfl
      (and_congr ?_ (not_congr ((holds_tabFml _).trans Iff.rfl))))))
  refine iff_of_eq (congrArg C.Holds (funext fun i => ?_))
  fin_cases i <;> rfl

variable {C} in
theorem sg_shortFml (hC : C.sg true) {α : Type} (t : Trm α) : (shortFml C t).sg true := by
  simp [shortFml, Fml.sg, Fml.sg_map, hC]

variable {C} in
theorem sg_badFml (hC : C.sg true) {α : Type} (t : Trm α) : (badFml C t).sg true := by
  simp [badFml, Fml.sg, Fml.sg_map, hC, sg_tabFml]

end Formulas

variable {M : Type u} [PAMinus M] (T : TabCert)

/-! ### Standard elements -/

theorem not_bad_natCast (n : ℕ) : ¬ Bad T.C (n : M) := by
  rintro ⟨l, hl, a, ha, b, hb, z, hz, h₁, h₂⟩
  obtain ⟨l, _, rfl⟩ := exists_natCast_of_le hl
  obtain ⟨a, _, rfl⟩ := exists_natCast_of_le ha
  obtain ⟨b, _, rfl⟩ := exists_natCast_of_le hb
  obtain ⟨z, _, rfl⟩ := exists_natCast_of_le hz
  have h₃ : (Nat.castRingHom M) ∘ ![l, a, b, z] = ![(l : M), (a : M), (b : M), (z : M)] := by
    funext i; fin_cases i <;> rfl
  have h₄ := T.sound l a b z ((T.C.holds_comp_iff (isInitial_natCast M) _).1 (h₃ ▸ h₁))
  exact h₂ (((tabFml.holds_comp_iff (isInitial_natCast M) ![l, a, b]).2 h₄))

theorem short_natCast (l : ℕ) {x : M} (hx : ∀ n : ℕ, (n : M) < x) : Short T.C (l : M) x := by
  obtain ⟨a, b, z, h⟩ := T.total l
  refine ⟨(hx l).le, a, (hx a).le, b, (hx b).le, z, (hx z).le, ?_⟩
  have h₁ := Fml.holds_natCast (M := M) T.sg h
  convert h₁ using 1
  funext i; fin_cases i <;> rfl

theorem exists_natCast_eq {x : M} (hx : ¬ ∀ n : ℕ, (n : M) < x) : ∃ n : ℕ, (n : M) = x := by
  push Not at hx
  obtain ⟨n, hn⟩ := hx
  obtain ⟨m, _, hm⟩ := exists_natCast_of_le hn
  exact ⟨m, hm⟩

/-- If `l` is short for `x`, and `x` is not bad, then there is a table of length `l`. -/
theorem Short.exists_tab {l x : M} (h : Short T.C l x) (hx : ¬ Bad T.C x) : ∃ a b, Tab l a b := by
  obtain ⟨hl, a, ha, b, hb, z, hz, h⟩ := h
  by_contra! hn
  exact hx ⟨l, hl, a, ha, b, hb, z, hz, h, hn a b⟩

/-! ### Uniform induction gives short elements that are nonstandard -/

/-- If some element is bad, then there is an `x` such that `x + 1` is bad, but `x` is not. -/
theorem exists_bad_add_one (hM : FreeInduction M) {c : M} (hc : Bad T.C c) :
    ∃ x : M, Bad T.C (x + 1) ∧ ¬ Bad T.C x := by
  by_contra! hn
  have h0 : ¬ Bad T.C (0 : M) := by simpa using not_bad_natCast (M := M) T 0
  -- induction on `y` for the statement that `c - y` is bad
  let φ : Fml (Option (Fin 1)) := .or (.lt (.var (some 0)) (.var none)) (.bex (.var (some 0))
    (.and (.eq (.add (.var none) (.var (some none))) (.var (some (some 0))))
      (badFml T.C (.var none))))
  have hφ (c y : M) : φ.Holds (push y ![c]) ↔ c < y ∨ ∃ d ≤ c, d + y = c ∧ Bad T.C d :=
    or_congr Iff.rfl (exists_congr fun d => and_congr Iff.rfl (and_congr Iff.rfl
      (holds_badFml _ _ _)))
  have hs (p : Fin 1 → M) (y : M) (h : φ.Holds (push y p)) : φ.Holds (push (y + 1) p) := by
    obtain ⟨c, rfl⟩ : ∃ c, p = ![c] := ⟨p 0, funext fun i => by fin_cases i; rfl⟩
    refine (hφ _ _).2 ?_
    rcases (hφ _ _).1 h with h | ⟨d, _, rfl, hd'⟩
    · exact .inl (h.trans (lt_add_one_iff.2 le_rfl))
    · rcases eq_zero_or_eq_add_one d with rfl | ⟨d, rfl⟩
      · exact absurd hd' h0
      · refine .inr ⟨d, ?_, by ring, hn d hd'⟩
        rw [add_assoc]
        exact le_add_right le_rfl
  have h := uniform_induction hM (φ := φ)
    (by simp [φ, Fml.sg, sg_badFml T.sg]) hs
    ((hφ c 0).2 (.inr ⟨c, le_rfl, add_zero c, hc⟩)) c
  rcases (hφ _ _).1 h with h | ⟨d, _, hd, hd'⟩
  · exact lt_irrefl _ h
  · obtain rfl : d = 0 := add_eq_right.1 hd
    exact h0 hd'

/-- If some element is bad, then there is an `x` that is not bad, and a nonstandard `l` that is
short for `x`. -/
theorem exists_short_of_bad (hM : FreeInduction M) {c : M} (hc : Bad T.C c) :
    ∃ l x : M, (∀ n : ℕ, (n : M) < l) ∧ Short T.C l x ∧ ¬ Bad T.C x := by
  by_contra! hn
  have hns {x : M} (h₁ : Bad T.C (x + 1)) : ∀ n : ℕ, (n : M) < x := by
    by_contra hx
    obtain ⟨n, rfl⟩ := exists_natCast_eq hx
    exact not_bad_natCast (M := M) T (n + 1) (by exact_mod_cast h₁)
  let φ : Fml (Option (Fin 1)) := .or (badFml T.C (.var (some 0)))
    (.and (badFml T.C (.add (.var (some 0)) .one)) (shortFml T.C (.var 0)))
  have hφ (x l : M) : φ.Holds (push l ![x]) ↔
      Bad T.C x ∨ Bad T.C (x + 1) ∧ Short T.C l x :=
    or_congr (holds_badFml _ _ _) (and_congr (holds_badFml _ _ _) (holds_shortFml _ _ _ _))
  have hs (p : Fin 1 → M) (l : M) (h : φ.Holds (push l p)) : φ.Holds (push (l + 1) p) := by
    obtain ⟨x, rfl⟩ : ∃ x, p = ![x] := ⟨p 0, funext fun i => by fin_cases i; rfl⟩
    refine (hφ _ _).2 ?_
    rcases (hφ _ _).1 h with h | ⟨h₁, h₂⟩
    · exact .inl h
    · by_cases hx : Bad T.C x
      · exact .inl hx
      · by_cases hl : ∀ n : ℕ, (n : M) < l
        · exact absurd (hn l x hl h₂) hx
        · obtain ⟨n, rfl⟩ := exists_natCast_eq hl
          exact .inr ⟨h₁, by exact_mod_cast short_natCast T (n + 1) (hns h₁)⟩
  obtain ⟨x, hx, hx'⟩ := exists_bad_add_one T hM hc
  have h := uniform_induction hM (φ := φ)
    (by simp [φ, Fml.sg, sg_badFml T.sg, sg_shortFml T.sg]) hs
    ((hφ x 0).2 (.inr ⟨hx, by exact_mod_cast short_natCast T 0 (hns hx)⟩)) (x + 1)
  rcases (hφ _ _).1 h with h | ⟨-, h, -⟩
  · exact hx' h
  · exact (lt_add_one_iff.2 le_rfl).not_ge h

/-- A term that is an upper bound for finitely many variables. -/
theorem exists_trm_ge {β : Type} [Finite β] :
    ∃ t : Trm β, ∀ (v : β → M) (i : β), v i ≤ t.val v := by
  classical
  have := Fintype.ofFinite β
  have h (s : Finset β) : ∃ t : Trm β, ∀ v : β → M, ∀ i ∈ s, v i ≤ t.val v := by
    induction s using Finset.induction_on with
    | empty => exact ⟨.zero, fun v i hi => absurd hi (Finset.notMem_empty i)⟩
    | insert a s _ ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨.add (.var a) t, fun v i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact le_add_right le_rfl
      · exact (ht v i hi).trans (le_add_left le_rfl)
  obtain ⟨t, ht⟩ := h Finset.univ
  exact ⟨t, fun v i => ht v i (Finset.mem_univ i)⟩

/-- If some true `∀E₁` sentence is false in `M`, then there is a nonstandard `l` that is short for
some `x`. -/
theorem exists_short_of_not_holds (hM : FreeInduction M) {A : Fact} (hA : ¬ A.Holds M) :
    ∃ l x : M, (∀ n : ℕ, (n : M) < l) ∧ Short T.C l x := by
  by_contra! hn
  have _ := A.fin
  obtain ⟨t, ht⟩ := exists_trm_ge (M := M) (β := A.β)
  -- a counterexample to the sentence has a nonstandard component
  have hns {v : A.β → M} (hv : ¬ A.θ.Holds v) (n : ℕ) : (n : M) < t.val v := by
    by_contra! h
    have h₁ (i : A.β) : ∃ m : ℕ, (m : M) = v i := by
      obtain ⟨m, _, hm⟩ := exists_natCast_of_le ((ht v i).trans h)
      exact ⟨m, hm⟩
    choose w hw using h₁
    exact hv ((funext hw : (fun i => ((w i : ℕ) : M)) = v) ▸ Fml.holds_natCast A.sg (A.nat w))
  let φ : Fml (Option A.β) := .or (A.θ.map some) (shortFml T.C t)
  have hφ (v : A.β → M) (l : M) : φ.Holds (push l v) ↔ A.θ.Holds v ∨ Short T.C l (t.val v) :=
    or_congr ((A.θ.holds_map _ _).trans Iff.rfl) (holds_shortFml _ _ _ _)
  have hs (v : A.β → M) (l : M) (h : φ.Holds (push l v)) : φ.Holds (push (l + 1) v) := by
    refine (hφ _ _).2 ?_
    by_cases hv : A.θ.Holds v
    · exact .inl hv
    · have h₁ := ((hφ _ _).1 h).resolve_left hv
      by_cases hl : ∀ n : ℕ, (n : M) < l
      · exact absurd h₁ (hn l _ hl)
      · obtain ⟨n, rfl⟩ := exists_natCast_eq hl
        exact .inr (by exact_mod_cast short_natCast T (n + 1) (hns hv))
  obtain ⟨v, hv⟩ := not_forall.1 hA
  have h := uniform_induction hM (φ := φ)
    (by simp [φ, Fml.sg, Fml.sg_map, A.sg, sg_shortFml T.sg]) hs (p := v)
    ((hφ v 0).2 (.inr (by exact_mod_cast short_natCast T 0 (hns hv)))) (t.val v + 1)
  exact (lt_add_one_iff.2 le_rfl).not_ge (((hφ _ _).1 h).resolve_left hv).1

/-! ### Division with remainder -/

theorem factRem_of_freeInduction (hM : FreeInduction M) : factRem.Holds M := by
  let φ : Fml (Option (Fin 2)) := remFml.map ![none, some 0, some 1]
  have hφ (p : Fin 2 → M) (a : M) : φ.Holds (push a p) ↔ ∃ r ≤ a, Lk a (p 0) (p 1) r :=
    (remFml.holds_map _ _).trans (holds_remFml _)
  intro (v : Fin 3 → M)
  refine (hφ ![v 1, v 2] (v 0)).1 (uniform_induction_aux hM (φ := φ) rfl (fun p => (hφ p 0).2
    ⟨0, le_rfl, zero_le, 0, le_rfl, by simp⟩) (fun p a h => (hφ p _).2 ?_) _ _)
  obtain ⟨r, hr, h₁, q, hq, h₂⟩ := (hφ p a).1 h
  change ∃ r ≤ a + 1, r ≤ (p 1 + 1) * p 0 ∧ ∃ q ≤ a + 1, a + 1 = q * ((p 1 + 1) * p 0 + 1) + r
  generalize (p 1 + 1) * p 0 = m at *
  rcases h₁.lt_or_eq with h₁ | rfl
  · refine ⟨r + 1, by gcongr, add_one_le_iff.2 h₁, q, hq.trans (le_add_right le_rfl), ?_⟩
    rw [h₂, add_assoc]
  · refine ⟨0, zero_le, zero_le, q + 1, by gcongr, ?_⟩
    rw [h₂]
    ring

/-! ### The result -/

/-- **Parameter-free induction.** Every nonstandard model of `PA⁻` that satisfies induction for all
bounded existential formulas without parameters has a nonstandard initial segment that satisfies
Peano arithmetic. -/
theorem hasPASegment_of_freeInduction (hM : FreeInduction M) {y : M} (hy : ∀ n : ℕ, (n : M) < y) :
    @HasPASegment M (lstr M) := by
  obtain ⟨T⟩ := nonempty_tabCert
  have key {l x : M} (hl : ∀ n : ℕ, (n : M) < l) (h : Short T.C l x) (hx : ¬ Bad T.C x) :
      @HasPASegment M (lstr M) := by
    obtain ⟨a, b, hT⟩ := h.exists_tab T hx
    exact hasPASegment_of_tab hl (div_of_factRem (factRem_of_freeInduction hM) l a b) hT
  by_cases hbad : ∃ c : M, Bad T.C c
  · obtain ⟨c, hc⟩ := hbad
    obtain ⟨l, x, hl, h, hx⟩ := exists_short_of_bad T hM hc
    exact key hl h hx
  · by_cases hτ : tauFact.Holds M
    · let _ := lstr M
      exact hasPASegment_of_tau M (isModelPAMinus_lstr M) (Fact.models_sentence.2 hτ)
        ((isNonstandard_iff M).2 ⟨y, hy⟩)
    · obtain ⟨l, x, hl, h⟩ := exists_short_of_not_holds T hM hτ
      exact key hl h fun hx => hbad ⟨x, hx⟩

/-- A model of `PA⁻` that is not isomorphic to `ℕ` is nonstandard. -/
theorem exists_nonstandard_of_isEmpty_equiv
    (h : IsEmpty (@Language.Equiv lang ℕ M instStructureNat (lstr M))) :
    ∃ y : M, ∀ n : ℕ, (n : M) < y := by
  by_contra! hn
  let _ := lstr M
  have hsurj : Function.Surjective (Nat.cast : ℕ → M) := fun y => by
    obtain ⟨n, hn⟩ := hn y
    obtain ⟨m, _, hm⟩ := exists_natCast_of_le hn
    exact ⟨m, hm⟩
  refine h.false
    { toEquiv := Equiv.ofBijective _ ⟨Nat.cast_injective, hsurj⟩
      map_fun' := ?_
      map_rel' := ?_ }
  · intro n f x
    cases f with
    | zero => exact Nat.cast_zero
    | succ => exact Nat.cast_succ _
    | add => exact Nat.cast_add _ _
    | mul => exact Nat.cast_mul _ _
  · intro n r x
    cases r with
    | lt => exact Nat.cast_lt

end P0025
