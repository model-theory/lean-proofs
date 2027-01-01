module

public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.List.Count

/-!
# P0092: lists of tuples

A search in a finite set is carried out in a list of all candidates. The list
`P0092.Main.tuples N l` consists of all lists of length `l` whose entries are smaller than `N`. It
is computed from `N` and `l` by a primitive recursive function (`P0092.Main.primrec₂_tuples`).

A tuple that is indexed by finitely many natural numbers is a function `ℕ →₀ ℕ` with finite support.
The list `l` gives the function `P0092.Main.fs l`, whose value at `i` is the entry of `l` with the
number `i`, or `0` if there is none. The cardinality of a set of such functions is counted in the
list of all tuples (`P0092.Main.card_eq_countP`).
-/

@[expose] public section

namespace P0092.Main

/-- The list of all lists of length `l` whose entries are smaller than `N`. -/
def tuples (N : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | l + 1 => (List.range N).flatMap fun a => (tuples N l).map (a :: ·)

theorem mem_tuples {N l : ℕ} {x : List ℕ} : x ∈ tuples N l ↔ x.length = l ∧ ∀ a ∈ x, a < N := by
  induction l generalizing x with
  | zero => simp only [tuples, List.mem_singleton, List.length_eq_zero_iff]; aesop
  | succ l ih =>
    cases x with
    | nil => simp [tuples]
    | cons a x => simp [tuples, ih]; tauto

theorem nodup_tuples (N l : ℕ) : (tuples N l).Nodup := by
  induction l with
  | zero => simp [tuples]
  | succ l ih =>
    refine List.nodup_flatMap.2 ⟨fun a _ => ih.map (List.cons_injective), ?_⟩
    refine List.nodup_range.imp fun {a b} hab => ?_
    simp only [Function.onFun, List.disjoint_left, List.mem_map]
    rintro _ ⟨x, _, rfl⟩ ⟨y, _, h⟩
    exact hab (List.cons_eq_cons.1 h).1.symm

theorem primrec₂_tuples : Primrec₂ tuples := by
  have h : Primrec₂ fun (N l : ℕ) => (Nat.rec [[]]
      (fun _ T => (List.range N).flatMap fun a => T.map (a :: ·)) l : List (List ℕ)) := by
    refine Primrec.nat_rec (f := fun _ => [[]]) (g := fun (N : ℕ) (p : ℕ × List (List ℕ)) =>
      (List.range N).flatMap fun a => p.2.map (a :: ·)) (Primrec.const _) ?_
    refine Primrec.list_flatMap (f := fun q : ℕ × ℕ × List (List ℕ) => List.range q.1)
      (g := fun q a => q.2.2.map (a :: ·)) (Primrec.list_range.comp Primrec.fst) ?_
    refine Primrec.list_map (f := fun r : (ℕ × ℕ × List (List ℕ)) × ℕ => r.1.2.2)
      (g := fun r x => r.2 :: x) (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) ?_
    exact Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  refine h.of_eq fun N l => ?_
  induction l with
  | zero => rfl
  | succ l ih => simp only [tuples, ← ih]

/-- The function with finite support that is given by the list `l`. -/
noncomputable def fs (l : List ℕ) : ℕ →₀ ℕ :=
  Finsupp.onFinset (Finset.range l.length) (fun i => l.getD i 0) fun i hi => by
    by_contra h
    have h' : l.length ≤ i := by simpa using h
    exact hi (by simp [List.getD, h'])

@[simp] theorem fs_apply (l : List ℕ) (i : ℕ) : fs l i = l.getD i 0 := rfl

theorem fs_injOn {l l' : List ℕ} (hl : l.length = l'.length) (h : fs l = fs l') : l = l' := by
  refine List.ext_getElem hl fun i h₁ h₂ => ?_
  have := DFunLike.congr_fun h i
  simpa [List.getD, h₁, h₂] using this

/-- Every function with values below `N` whose support is contained in `{0, …, M - 1}` is given by a
list in `tuples N M`. -/
theorem exists_fs {N M : ℕ} {x : ℕ →₀ ℕ} (hx : ∀ i, M ≤ i → x i = 0) (hN : ∀ i < M, x i < N) :
    ∃ l ∈ tuples N M, fs l = x := by
  refine ⟨(List.range M).map x, mem_tuples.2 ⟨by simp, by simpa using hN⟩, ?_⟩
  ext i
  by_cases hi : i < M
  · simp [List.getD, hi]
  · simp [List.getD, hi, hx i (not_lt.1 hi)]

theorem fs_surjective : Function.Surjective fs := fun x => by
  obtain ⟨l, -, h⟩ := exists_fs (N := (Finset.range (x.support.sup id + 1)).sup x + 1)
    (M := x.support.sup id + 1) (x := x) (fun i hi => Finsupp.notMem_support_iff.1 fun h =>
      absurd (Finset.le_sup (f := id) h) (not_le.2 (Nat.lt_of_succ_le hi)))
    fun i hi => Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_range.2 hi))
  exact ⟨l, h⟩

/-- **Counting.** Let `Γ` be a finite set of functions with values below `N` and with supports in
`{0, …, M - 1}`. Then the number of elements of `Γ` is the number of the lists in `tuples N M` that
give an element of `Γ`. -/
theorem card_eq_countP {N M : ℕ} {Γ : Finset (ℕ →₀ ℕ)} [DecidablePred fun l => fs l ∈ Γ]
    (h : ∀ x ∈ Γ, (∀ i, M ≤ i → x i = 0) ∧ ∀ i < M, x i < N) :
    Γ.card = (tuples N M).countP fun l => fs l ∈ Γ := by
  classical
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((nodup_tuples N M).filter _)]
  symm
  refine Finset.card_bij (fun l _ => fs l) (fun l hl => ?_) (fun l hl l' hl' h => ?_)
    fun x hx => ?_
  · simpa using (List.mem_filter.1 (List.mem_toFinset.1 hl)).2
  · have h₁ := (mem_tuples.1 (List.mem_filter.1 (List.mem_toFinset.1 hl)).1).1
    have h₂ := (mem_tuples.1 (List.mem_filter.1 (List.mem_toFinset.1 hl')).1).1
    exact fs_injOn (h₁.trans h₂.symm) h
  · obtain ⟨l, hl, rfl⟩ := exists_fs (h x hx).1 (h x hx).2
    exact ⟨l, List.mem_toFinset.2 (List.mem_filter.2 ⟨hl, by simpa using hx⟩), rfl⟩

end P0092.Main
