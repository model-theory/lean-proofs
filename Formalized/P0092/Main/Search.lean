module

public import Formalized.P0092.Main.Internal
public import Formalized.P0092.Stage

/-!
# P0092: internal sequences, and the search for the best candidate

A sequence `q 0, q 1, q 2, …` is *internal* (`P0092.Main.IntSeq`) if `q n` is given in the models
`K n` by one formula, for almost all `n`. Let `L n` be internal lists of candidates. Suppose that
every candidate `z` has a number `c n z` of tuples and a weight `w n z > 0`, and that both are
internal functions. Then there is an internal sequence of candidates for which the quotient
`c n z / w n z` is maximal (`P0092.Main.exists_best`). So whenever we know that there are candidates
with a large density, there are also internal ones.

The rest of this file contains some properties of tuples that are internal.
-/

@[expose] public section

open Filter Finset

namespace P0092.Main

set_option linter.concreteInstances false

variable [Models] {X Y Z : Type*} [Primcodable X] [Primcodable Y] [Primcodable Z]

/-- The sequence `q` is *internal*: one formula defines `q n` in `K n`, for almost all `n`. -/
def IntSeq (q : ℕ → Y) : Prop := IntFun fun n (_ : Unit) => q n

theorem IntSeq.intFun {q : ℕ → Y} (hq : IntSeq q) : IntFun fun n (_ : X) => q n :=
  IntFun.comp (h := fun n (_ : Unit) => q n) hq (intFun_const ())

theorem IntFun.intSeq {f : ℕ → X → Y} (hf : IntFun f) {q : ℕ → X} (hq : IntSeq q) :
    IntSeq fun n => f n (q n) :=
  IntFun.comp (h := f) hf hq

theorem Internal.mem [Inhabited Y] {f : ℕ → X → Y} {L : ℕ → X → List Y} (hf : IntFun f)
    (hL : IntFun L) : Internal fun n x => f n x ∈ L n x := by
  have h : Internal fun n (p : X × Y) => p.2 = f n p.1 := hf
  exact (Internal.exists_mem (R := fun n x y => y = f n x) h hL).congr' fun n x => by simp

/-- **The best candidate.** Let `L n` be internal lists, let `V n z` be an internal condition that
is satisfied by some `z` in `L n`, and let `c n z` and `w n z` be internal numbers, where
`w n z > 0`. Then there is an internal sequence of candidates `q n` in `L n` that satisfy the
condition, such that the quotient `c n z / w n z` is maximal for `z = q n`. -/
theorem exists_best [Inhabited Z] {L : ℕ → List Z} (hL : IntSeq L) {V : ℕ → Z → Prop}
    (hV : Internal V) {c w : ℕ → Z → ℕ} (hc : IntFun c) (hw : IntFun w)
    (hw0 : ∀ᶠ n in 𝒰, ∀ z ∈ L n, V n z → 0 < w n z) (hex : ∀ᶠ n in 𝒰, ∃ z ∈ L n, V n z) :
    ∃ q : ℕ → Z, IntSeq q ∧ ∀ᶠ n in 𝒰, q n ∈ L n ∧ V n (q n) ∧
      ∀ z ∈ L n, V n z → c n z * w n (q n) ≤ c n (q n) * w n z := by
  let R : ℕ → Unit → Z → Prop := fun n _ q => q ∈ L n ∧ V n q ∧
    ∀ z ∈ L n, V n z → c n z * w n q ≤ c n q * w n z
  have h₁ : IntFun fun _ (p : (Unit × Z) × Z) => p.1.2 := intFun_of_computable (by comput)
  have h₂ : IntFun fun _ (p : (Unit × Z) × Z) => p.2 := intFun_of_computable (by comput)
  have h₃ : IntFun fun _ (p : Unit × Z) => p.2 := intFun_of_computable (by comput)
  have hR : Internal fun n (p : Unit × Z) => R n p.1 p.2 := by
    refine (Internal.mem h₃ hL.intFun).and ((hV.comp_intFun h₃).and ?_)
    refine Internal.forall_mem (R := fun n (p : Unit × Z) z =>
      V n z → c n z * w n p.2 ≤ c n p.2 * w n z) ?_ hL.intFun
    exact (hV.comp_intFun h₂).imp (((hc.comp h₂).mul (hw.comp h₁)).le
      ((hc.comp h₁).mul (hw.comp h₂)))
  obtain ⟨q, hq, h⟩ := hR.exists_intFun (R := R) (by
    filter_upwards [hw0, hex] with n h0 ⟨z₀, hz₀, hV₀⟩ _
    obtain ⟨q, ⟨hq, hVq⟩, hmax⟩ := Set.exists_max_image {z | z ∈ L n ∧ V n z}
      (fun z => (c n z : ℚ) / w n z) ((List.finite_toSet (L n)).subset fun z hz => hz.1)
      ⟨z₀, hz₀, hV₀⟩
    refine ⟨q, hq, hVq, fun z hz hVz => ?_⟩
    have h₁ : (0 : ℚ) < w n z := by exact_mod_cast h0 z hz hVz
    have h₂ : (0 : ℚ) < w n q := by exact_mod_cast h0 q hq hVq
    have := (div_le_div_iff₀ h₁ h₂).1 (hmax z ⟨hz, hVz⟩)
    exact_mod_cast this)
  exact ⟨fun n => q n (), hq, h.mono fun n hn => hn ()⟩

/-! ### Boxes and restrictions -/

omit [Models] in
theorem fs_mem_finsupp_iff {l : List ℕ} {E : Finset ℕ} {a b : ℕ → ℕ} :
    fs l ∈ E.finsupp (fun e => Ico (a e) (b e)) ↔
      (∀ i ∈ List.range l.length, i ∉ E → l.getD i 0 = 0) ∧
        ∀ e ∈ E, a e ≤ l.getD e 0 ∧ l.getD e 0 < b e := by
  rw [mem_finsupp_iff]
  refine and_congr ⟨fun h i _ hi => ?_, fun h i hi => ?_⟩ (by simp)
  · by_contra h0
    exact hi (h (Finsupp.mem_support_iff.2 h0))
  · by_contra hiE
    refine Finsupp.mem_support_iff.1 hi ?_
    by_cases hl : i < l.length
    · exact h i (List.mem_range.2 hl) hiE
    · simp [List.getD, not_lt.1 hl]

/-- The condition that a tuple lies in a box with internal endpoints is internal. -/
theorem internal_mem_finsupp (E : Finset ℕ) {a b : ℕ → ℕ → X → ℕ} {l : ℕ → X → List ℕ}
    (ha : ∀ e ∈ E, IntFun (a e)) (hb : ∀ e ∈ E, IntFun (b e)) (hl : IntFun l) :
    Internal fun n x => fs (l n x) ∈ E.finsupp fun e => Ico (a e n x) (b e n x) := by
  simp only [fs_mem_finsupp_iff]
  refine Internal.and ?_ (Internal.forall_finset E fun e he =>
    ((ha e he).le (hl.getD (intFun_const e))).and ((hl.getD (intFun_const e)).lt (hb e he)))
  have h₁ : IntFun fun _ (p : X × ℕ) => p.2 := intFun_of_computable (by comput)
  have h₂ : IntFun fun n (p : X × ℕ) => l n p.1 := hl.comp (intFun_of_computable (by comput))
  refine Internal.forall_mem (R := fun n x i => i ∉ E → (l n x).getD i 0 = 0) ?_ hl.length.range
  refine Internal.imp (Internal.not ?_) ((h₂.getD h₁).eq (intFun_const 0))
  exact (Internal.exists_finset E fun e _ => h₁.eq (intFun_const e)).congr' fun n p => by
    simp only [exists_eq_right']

/-- The list of length `M` whose entry with the number `i` is the entry of `l` with the number
`s i` if `i` belongs to `A`, and `0` otherwise. -/
def pull (A : Finset ℕ) (M : ℕ) (s : ℕ → ℕ) (l : List ℕ) : List ℕ :=
  List.ofFn fun i : Fin M => if (i : ℕ) ∈ A then l.getD (s i) 0 else 0

omit [Models] in
theorem fs_pull {A : Finset ℕ} {M : ℕ} (hA : ∀ i ∈ A, i < M) (s : ℕ → ℕ) (l : List ℕ) :
    fs (pull A M s l) = Finsupp.indicator A fun i _ => fs l (s i) := by
  ext i
  by_cases hi : i ∈ A
  · rw [Finsupp.indicator_of_mem hi]
    simp [pull, List.getD, hA i hi, hi]
  · rw [Finsupp.indicator_of_notMem hi]
    by_cases hM : i < M
    · simp [pull, List.getD, hM, hi]
    · simp [pull, List.getD, hM]

theorem IntFun.pull {l : ℕ → X → List ℕ} (hl : IntFun l) (A : Finset ℕ) (M : ℕ) (s : ℕ → ℕ) :
    IntFun fun n x => pull A M s (l n x) := by
  refine IntFun.ofFn fun i => ?_
  by_cases hi : (i : ℕ) ∈ A
  · simpa only [hi, ite_true] using hl.getD (intFun_const (s i))
  · simpa only [hi, ite_false] using intFun_const 0

end P0092.Main
