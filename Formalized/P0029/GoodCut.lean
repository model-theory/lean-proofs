module

public import Formalized.Common.PeanoAut
public import Formalized.Common.PeanoElementary
public import Formalized.Common.RecursiveFormulas
public import Formalized.P0029.FastClass
import Formalized.P0038.BackForth

/-!
# P0029: a cut on which no element codes a fast class

Let `M` be a countable recursively saturated model of Peano arithmetic. We construct a proper
initial segment `C` of `M` with the following properties (`P0029.exists_goodCut`).

* There is an elementary map from `M` to `M` whose image is `C`. So `C` is an elementary submodel
  that is isomorphic to `M`, and `M` is a proper end extension of `C`.
* No element `s` of `M` codes a fast class of `C`: either some `u` in `C` has no partner `w` in `C`
  with `⟪u, w⟫ ∈ s`, or `C` contains a pair `⟪u, w⟫ ∈ s` such that `w` does not exceed `u`
  (`P0029.IsFastOn`).

## The proof

We construct elements `a₀ < a₁ < …` and `b₀ ≥ b₁ ≥ …` such that `bₙ` and `aₙ₊₁` exceed `aₙ`, and
take for `C` the set of all elements that are at most `aₙ` for some `n`. Recursive saturation gives
room between `aₙ` and `bₙ` (`P0029.exists_exceeds_between`). Let `s` be the `n`-th element of `M`,
and let `w` be the least element with `⟪aₙ, w⟫ ∈ s`. If `w` exceeds `aₙ`, then we choose
`bₙ₊₁ ≤ w`. Then `w` does not belong to `C`, and so `aₙ` has no partner in `C`. If `w` does not
exceed `aₙ`, then nothing has to be done.

The set `C` is closed under all definable functions, and for every element of `C` there is one in
`C` that exceeds it. So the back-and-forth argument for recursively saturated models, with bounds
for the new elements (`P0029.exists_lt_sameOver_pair`), gives an elementary map of `M` onto `C`.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0029

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-! ### Elements that exceed others -/

/-- If `b` exceeds `a`, then `b` exceeds all elements below `a`. -/
theorem Exceeds.of_le {a b y : M} (h : Exceeds b a) (hy : y ≤ a) : Exceeds b y := by
  refine exceeds_iff.mpr fun t ht ↦ ?_
  -- the maximum of `t` on the elements up to `a`
  obtain ⟨T, hT, hT'⟩ := exists_least (P := fun v : Fin 2 → M ↦ ∀ z ≤ v 1, t z ≤ v 0)
    (by show_definable [ht.app₁])
  have h₁ : ∃ Y, ∀ z ≤ a, t z ≤ Y := by
    obtain ⟨B, hB⟩ := ht.exists_bound (k := 0) ![] (a + 1)
    exact ⟨B, fun z hz ↦ hB z (lt_succ_iff_le.mpr hz)⟩
  exact ((hT' ![a] h₁).1 y hy).trans_lt
    (exceeds_iff.mp h (fun x ↦ T ![x]) (by show_definable [hT.comp]))

/-- The formula with the number `m` does not contradict that `w` exceeds `u`. -/
def ExceedsAt (m : ℕ) (w u : M) : Prop :=
  (∃ y, M ⊧/![y, u] (nthFormula 2 m)) → ∃ y < w, M ⊧/![y, u] (nthFormula 2 m)

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
theorem exceeds_of_forall {w u : M} (h : ∀ m, ExceedsAt m w u) : Exceeds w u := fun φ hφ ↦ by
  have := h (Encodable.encode φ)
  rw [ExceedsAt, nthFormula_encode] at this
  exact this hφ

/-- For finitely many formulas there is a definable function whose values are large enough. -/
theorem exists_bound (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (m : ℕ) :
    ∃ T : M → M, (DefFun fun v : Fin 1 → M ↦ T (v 0)) ∧ ∀ u, ∀ m' ≤ m, ExceedsAt m' (T u) u := by
  have h₁ (u : M) : ∃ w, ∀ m' ≤ m, ExceedsAt m' w u := by
    induction m with
    | zero =>
      by_cases h : ∃ y, M ⊧/![y, u] (nthFormula 2 0)
      · obtain ⟨y, hy⟩ := h
        refine ⟨y + 1, fun m' hm' _ ↦ ⟨y, by simp, ?_⟩⟩
        rwa [Nat.le_zero.mp hm']
      · exact ⟨0, fun m' hm' h' ↦ absurd (Nat.le_zero.mp hm' ▸ h') h⟩
    | succ m ih =>
      obtain ⟨w, hw⟩ := ih
      have hmono {w' : M} (hw' : w ≤ w') {m' : ℕ} (hm' : m' ≤ m) : ExceedsAt m' w' u := fun h ↦ by
        obtain ⟨y, hy, hy'⟩ := hw m' hm' h
        exact ⟨y, hy.trans_le hw', hy'⟩
      by_cases h : ∃ y, M ⊧/![y, u] (nthFormula 2 (m + 1))
      · obtain ⟨y, hy⟩ := h
        refine ⟨max w (y + 1), fun m' hm' ↦ ?_⟩
        rcases Nat.le_succ_iff.mp hm' with hm' | rfl
        · exact hmono (le_max_left _ _) hm'
        · exact fun _ ↦ ⟨y, (succ_le_iff_lt.mp (le_max_right _ _)), hy⟩
      · refine ⟨w, fun m' hm' ↦ ?_⟩
        rcases Nat.le_succ_iff.mp hm' with hm' | rfl
        · exact hmono le_rfl hm'
        · exact fun h' ↦ absurd h' h
  obtain ⟨T, hT, hT'⟩ := exists_least (P := fun v : Fin 2 → M ↦ ∀ k : Fin (m + 1),
    (∃ y, M ⊧/![y, v 1] (nthFormula 2 k)) → ∃ y < v 0, M ⊧/![y, v 1] (nthFormula 2 k))
    (by show_definable)
  refine ⟨fun u ↦ T ![u], by show_definable [hT.comp], fun u m' hm' ↦ ?_⟩
  obtain ⟨w, hw⟩ := h₁ u
  exact (hT' ![u] ⟨w, fun k ↦ hw k (Nat.lt_succ_iff.mp k.2)⟩).1 ⟨m', Nat.lt_succ_of_le hm'⟩

/-- In a recursively saturated model, for every element there is one that exceeds it. -/
theorem exists_exceeds (hM : RecursivelySaturated ℒₒᵣ M) (a : M) : ∃ b, Exceeds b a := by
  obtain ⟨b, hb⟩ := exists_forall_of_recPred hM
    (P := fun m (v : Fin 2 → M) ↦ ExceedsAt m (v 0) (v 1)) (by show_definable [ExceedsAt])
      ![a] fun m ↦ by
        obtain ⟨T, -, hT⟩ := exists_bound M m
        exact ⟨T a, hT a⟩
  exact ⟨b, exceeds_of_forall hb⟩

/-- In a recursively saturated model there is room between `a` and an element `b` that exceeds
`a`. -/
theorem exists_exceeds_between (hM : RecursivelySaturated ℒₒᵣ M) {a b : M} (h : Exceeds b a) :
    ∃ c, Exceeds c a ∧ Exceeds b c := by
  obtain ⟨c, hc⟩ := exists_forall_of_recPred hM
    (P := fun m (v : Fin 3 → M) ↦ ExceedsAt m (v 0) (v 1) ∧ ExceedsAt m (v 2) (v 0))
    (by show_definable [ExceedsAt]) ![a, b] fun m ↦ by
      obtain ⟨T, hT, hT'⟩ := exists_bound M m
      refine ⟨T a, fun m' hm' ↦ ⟨hT' a m' hm', fun hy ↦ ?_⟩⟩
      obtain ⟨f, hf, hf'⟩ := exists_least (P := fun v : Fin 2 → M ↦
        M ⊧/![v 0, v 1] (nthFormula 2 m')) (by show_definable)
      exact ⟨f ![T a], exceeds_iff.mp h (fun x ↦ f ![T x]) (by show_definable [hf.comp, hT.app₁]),
        (hf' ![T a] hy).1⟩
  exact ⟨c, exceeds_of_forall fun m ↦ (hc m).1, exceeds_of_forall fun m ↦ (hc m).2⟩

/-! ### One step of the back-and-forth argument -/

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
theorem defPred_const (p : Prop) {n : ℕ} : DefPred fun _ : Fin n → M ↦ p := by
  by_cases hp : p
  · exact ⟨⊤, fun _ ↦ by simp [hp]⟩
  · exact ⟨⊥, fun _ ↦ by simp [hp]⟩

/-- Let `u` and `u'` satisfy the same formulas, and let `b` exceed `u'`. Then for every `x` there is
an `x' < b` such that `⟪u, x⟫` and `⟪u', x'⟫` satisfy the same formulas. -/
theorem exists_lt_sameOver_pair (hM : RecursivelySaturated ℒₒᵣ M) {u u' b : M}
    (hu : SameOver {0} u u') (hb : Exceeds b u') (x : M) :
    ∃ x' < b, SameOver {0} ⟪u, x⟫ ⟪u', x'⟫ := by
  -- the element `T` shows which formulas `⟪u, x⟫` satisfies
  obtain ⟨T, hT⟩ := exists_table_of_recPred hM
    (P := fun m (v : Fin 2 → M) ↦ M ⊧/![v 1, v 0] (nthFormula 2 m)) (by show_definable)
      ![⟪u, x⟫] 1
  obtain ⟨x', hx'⟩ := exists_forall_of_recPred hM
    (P := fun m (v : Fin 4 → M) ↦ v 0 < v 1 ∧
      (M ⊧/![⟪v 2, v 0⟫, 0] (nthFormula 2 m) ↔ ⟪(m : M), 0⟫ ∈ v 3)) (by show_definable)
      ![b, u', T] fun m ↦ by
    -- the first formulas, and which of them `⟪u, x⟫` satisfies
    obtain ⟨c, hc⟩ : ∃ c : ℕ → Prop, ∀ k, M ⊧/![⟪u, x⟫, 0] (nthFormula 2 k) ↔ c k :=
      ⟨_, fun _ ↦ Iff.rfl⟩
    have hcd (k n : ℕ) : DefPred fun _ : Fin n → M ↦ c k := defPred_const (c k)
    obtain ⟨f, hf, hf'⟩ := exists_least (P := fun v : Fin 2 → M ↦ ∀ k : Fin (m + 1),
      (M ⊧/![⟪v 1, v 0⟫, 0] (nthFormula 2 k) ↔ c k)) (by show_definable [hcd])
    have h₁ : ∃ x', ∀ k : Fin (m + 1), (M ⊧/![⟪u', x'⟫, 0] (nthFormula 2 k) ↔ c k) :=
      (hu.pred (P := fun v ↦ ∃ x', ∀ k : Fin (m + 1),
        (M ⊧/![⟪v 0, x'⟫, 0] (nthFormula 2 k) ↔ c k)) (by show_definable [hcd]) rfl).mp
          ⟨x, fun k ↦ hc k⟩
    refine ⟨f ![u'], fun m' hm' ↦ ⟨?_, ?_⟩⟩
    · exact exceeds_iff.mp hb (fun x ↦ f ![x]) (by show_definable [hf.comp])
    · exact ((hf' ![u'] h₁).1 ⟨m', Nat.lt_succ_of_le hm'⟩).trans
        ((hc m').symm.trans (hT m' 0 (by simp)).symm)
  refine ⟨x', (hx' 0).1, fun φ i hi ↦ ?_⟩
  obtain rfl : i = 0 := hi
  have h₁ := (hx' (Encodable.encode φ)).2
  have h₂ := hT (Encodable.encode φ) 0 (by simp)
  rw [nthFormula_encode] at h₁ h₂
  exact h₂.symm.trans h₁.symm

/-- In a countable recursively saturated model, elements that satisfy the same formulas are
conjugate under an automorphism. -/
theorem exists_aut_of_sameOver [Countable M] (hM : RecursivelySaturated ℒₒᵣ M) {u u' : M}
    (hu : SameOver {0} u u') : ∃ g ∈ aut M, g u = u' := by
  obtain ⟨g, hg, hgu⟩ := exists_stab_of_sameOver (I := ({0} : Set M)) rfl (fun {u u'} hu x ↦ by
    obtain ⟨b, hb⟩ := exists_exceeds hM u'
    obtain ⟨x', -, hx'⟩ := exists_lt_sameOver_pair hM hu hb x
    exact ⟨x', hx'⟩) hu
  exact ⟨g, stab_le_aut _ hg, hgu⟩

/-- The same for tuples. -/
theorem exists_aut_of_sameTuple [Countable M] (hM : RecursivelySaturated ℒₒᵣ M) {n : ℕ}
    {s t : Fin n → M} (h : ∀ φ : ArithmeticSemisentence n, M ⊧/s φ ↔ M ⊧/t φ) :
    ∃ g ∈ aut M, ∀ i, g (s i) = t i := by
  have hP {P : (Fin n → M) → Prop} (hP : DefPred P) : P s ↔ P t := by
    obtain ⟨φ, hφ⟩ := hP
    rw [← hφ, ← hφ]
    exact h φ
  obtain ⟨g, hg, hgs⟩ := exists_aut_of_sameOver hM (u := matrixToVec s) (u' := matrixToVec t)
    fun φ i hi ↦ by
      obtain rfl : i = 0 := hi
      exact hP (P := fun v ↦ M ⊧/![matrixToVec v, 0] φ) (by show_definable)
  refine ⟨g, hg, fun i ↦ ?_⟩
  obtain ⟨φ, hφ⟩ : DefPred fun v : Fin 2 → M ↦ v 1 = nth (v 0) ((i : ℕ) : M) := by show_definable
  have h₁ := (hφ ![matrixToVec s, s i]).mpr (by simp [matrixToVec_nth])
  rw [← eval_aut₂ hg, hgs] at h₁
  have h₂ := (hφ ![matrixToVec t, g (s i)]).mp h₁
  simpa [matrixToVec_nth] using h₂

/-- An automorphism preserves all formulas. -/
theorem sameOver_of_mem_aut {g : Equiv.Perm M} (hg : g ∈ aut M) (u : M) :
    SameOver {0} u (g u) := fun φ i hi ↦ by
  obtain rfl : i = 0 := hi
  rw [← eval_aut₂ hg, aut_zero hg]

/-! ### The cut -/

/-- The element `s` **codes a fast class of `C`**: for every `u` in `C` there is a `w` in `C` with
`⟪u, w⟫ ∈ s`, and for all such pairs of elements of `C`, `w` exceeds `u`. -/
def IsFastOn (s : M) (C : Set M) : Prop :=
  (∀ u ∈ C, ∃ w ∈ C, ⟪u, w⟫ ∈ s) ∧ ∀ u ∈ C, ∀ w ∈ C, ⟪u, w⟫ ∈ s → Exceeds w u

/-- The sequences `aₙ` and `bₙ`. -/
theorem exists_sequences [Countable M] (hM : RecursivelySaturated ℒₒᵣ M) :
    ∃ a b : ℕ → M, (∀ n, Exceeds (a (n + 1)) (a n)) ∧ (∀ n m, a n < b m) ∧
      ∀ s : M, ∃ n, ∀ w, ⟪a n, w⟫ ∈ s → (∀ z < w, ⟪a n, z⟫ ∉ s) → Exceeds w (a n) →
        b (n + 1) ≤ w := by
  have : Nonempty M := ⟨0⟩
  obtain ⟨en, hen⟩ := exists_surjective_nat M
  have step (n : ℕ) (p : {p : M × M // Exceeds p.2 p.1}) : ∃ q : {p : M × M // Exceeds p.2 p.1},
      Exceeds q.1.1 p.1.1 ∧ q.1.2 ≤ p.1.2 ∧ ∀ w, ⟪p.1.1, w⟫ ∈ en n →
        (∀ z < w, ⟪p.1.1, z⟫ ∉ en n) → Exceeds w p.1.1 → q.1.2 ≤ w := by
    obtain ⟨⟨a, b⟩, hab⟩ := p
    dsimp only at hab ⊢
    by_cases h : ∃ w, ⟪a, w⟫ ∈ en n ∧ (∀ z < w, ⟪a, z⟫ ∉ en n) ∧ Exceeds w a
    · obtain ⟨w, hw, hmin, hwa⟩ := h
      obtain ⟨c, hc, hc'⟩ := exists_exceeds_between hM (a := a) (b := min b w) (by
        rcases min_choice b w with h | h <;> rw [h] <;> assumption)
      refine ⟨⟨(c, min b w), hc'⟩, hc, min_le_left _ _, fun w' hw' hmin' _ ↦ ?_⟩
      exact (min_le_right _ _).trans (not_lt.mp fun h ↦ hmin w' h hw')
    · obtain ⟨c, hc, hc'⟩ := exists_exceeds_between hM hab
      exact ⟨⟨(c, b), hc'⟩, hc, le_rfl, fun w hw hmin hwa ↦ absurd ⟨w, hw, hmin, hwa⟩ h⟩
  choose next hn₁ hn₂ hn₃ using step
  obtain ⟨b₀, hb₀⟩ := exists_exceeds hM 0
  let p : ℕ → {p : M × M // Exceeds p.2 p.1} := fun n ↦ Nat.rec ⟨(0, b₀), hb₀⟩ next n
  have hlt {a b : M} (h : Exceeds b a) : a < b := exceeds_iff.mp h (fun x ↦ x) (.proj 0)
  have ha : Monotone fun n ↦ (p n).1.1 := monotone_nat_of_le_succ fun n ↦ (hlt (hn₁ n (p n))).le
  have hb : Antitone fun n ↦ (p n).1.2 := antitone_nat_of_succ_le fun n ↦ hn₂ n (p n)
  refine ⟨fun n ↦ (p n).1.1, fun n ↦ (p n).1.2, fun n ↦ hn₁ n (p n), fun n m ↦ ?_, fun s ↦ ?_⟩
  · exact (ha (le_max_left n m)).trans_lt ((hlt (p (max n m)).2).trans_le (hb (le_max_right n m)))
  · obtain ⟨n, rfl⟩ := hen s
    exact ⟨n, hn₃ n (p n)⟩

/-- **The good cut.** Every countable recursively saturated model `M` has an elementary map `f` to
itself whose image is a proper initial segment on which no element of `M` codes a fast class. -/
theorem exists_goodCut [Countable M] (hM : RecursivelySaturated ℒₒᵣ M) :
    ∃ f : M → M, P0028.IsElementary f ∧ (∀ x y, y < f x → y ∈ Set.range f) ∧
      (∃ b, ∀ x, f x < b) ∧ ∀ s : M, ¬IsFastOn s (Set.range f) := by
  obtain ⟨a, b, ha, hab, hs⟩ := exists_sequences hM
  let C : Set M := {y | ∃ n, y ≤ a n}
  have hlt {y n} (hy : y ≤ a n) {t : M → M} (ht : DefFun fun v : Fin 1 → M ↦ t (v 0)) :
      t y < a (n + 1) := exceeds_iff.mp ((ha n).of_le hy) t ht
  have hmono : Monotone a := monotone_nat_of_le_succ fun n ↦ (hlt (t := fun x ↦ x) le_rfl
    (.proj 0)).le
  have hpair {x y : M} (hx : x ∈ C) (hy : y ∈ C) : ⟪x, y⟫ ∈ C := by
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    refine ⟨max n m + 1, (pair_le_pair (hn.trans (hmono (le_max_left n m)))
      (hm.trans (hmono (le_max_right n m)))).trans ?_⟩
    exact (hlt (t := fun x ↦ ⟪x, x⟫) le_rfl (by show_definable)).le
  -- finitely many elements are determined by one element
  have hcode (g : Equiv.Perm M) (S : Finset M) (hS : ∀ s ∈ S, g s ∈ C) (hg : g ∈ aut M) :
      ∃ u, g u ∈ C ∧ ∀ g' ∈ aut M, g' u = g u → ∀ s ∈ S, g' s = g s := by
    classical
    induction S using Finset.induction_on with
    | empty => exact ⟨0, ⟨0, by simp [aut_zero hg]⟩, fun _ _ _ s hs ↦ absurd hs (by simp)⟩
    | insert s S _ ih =>
      obtain ⟨u, hu, hu'⟩ := ih fun s hs ↦ hS s (Finset.mem_insert_of_mem hs)
      refine ⟨⟪s, u⟫, aut_pair hg s u ▸ hpair (hS s (Finset.mem_insert_self _ _)) hu,
        fun g' hg' h ↦ ?_⟩
      rw [aut_pair hg', aut_pair hg, pair_ext_iff] at h
      intro s' hs'
      rcases Finset.mem_insert.mp hs' with rfl | hs'
      exacts [h.1, hu' g' hg' h.2 s' hs']
  obtain ⟨f, hfC, hf⟩ := P0038.exists_map_of_back_forth (X := M) (Y := M) (N := C)
    (Set.to_countable _) (Φ := {φ | ∃ g ∈ aut M, φ = g}) ⟨_, 1, one_mem _, rfl⟩
    (by
      rintro _ ⟨g, hg, rfl⟩ S hS x
      obtain ⟨u, hu, hu'⟩ := hcode g S hS hg
      obtain ⟨n, hn⟩ := hu
      obtain ⟨x', hx', hxx'⟩ := exists_lt_sameOver_pair hM (sameOver_of_mem_aut hg u)
        ((ha n).of_le hn) x
      obtain ⟨g', hg', h⟩ := exists_aut_of_sameOver hM hxx'
      rw [aut_pair hg', pair_ext_iff] at h
      exact ⟨g', ⟨g', hg', rfl⟩, hu' g' hg' h.1, h.2 ▸ ⟨n + 1, hx'.le⟩⟩)
    (by
      rintro _ ⟨g, hg, rfl⟩ S _ y _
      exact ⟨g, ⟨g, hg, rfl⟩, fun _ _ ↦ rfl, g.surjective y⟩)
  have hbC (n : ℕ) : b n ∉ C := fun ⟨m, hm⟩ ↦ (hab m n).not_ge hm
  refine ⟨f, fun n φ v ↦ ?_, fun x y hy ↦ ?_, ⟨b 0, fun x ↦ ?_⟩, fun s hfast ↦ ?_⟩
  · classical
    obtain ⟨_, ⟨g, hg, rfl⟩, h⟩ := hf (Finset.univ.image v)
    have h₁ : f ∘ v = g ∘ v := funext fun i ↦ h _ (Finset.mem_image_of_mem v (Finset.mem_univ i))
    rw [h₁]
    exact (eval_aut hg φ v).symm
  · obtain ⟨n, hn⟩ : f x ∈ C := hfC ▸ Set.mem_range_self x
    exact hfC ▸ ⟨n, hy.le.trans hn⟩
  · obtain ⟨n, hn⟩ : f x ∈ C := hfC ▸ Set.mem_range_self x
    exact hn.trans_lt (hab n 0)
  · rw [hfC] at hfast
    obtain ⟨n, hn⟩ := hs s
    obtain ⟨w, hwC, hw⟩ := hfast.1 (a n) ⟨n, le_rfl⟩
    -- the least partner of `aₙ`
    obtain ⟨w₀, hw₀, hmin⟩ := DefPred.exists_min (P := fun v : Fin 3 → M ↦ ⟪v 1, v 0⟫ ∈ v 2)
      (by show_definable) ![a n, s] ⟨w, hw⟩
    have hle : w₀ ≤ w := not_lt.mp fun h ↦ hmin w h hw
    have hw₀C : w₀ ∈ C := by
      obtain ⟨m, hm⟩ := hwC
      exact ⟨m, hle.trans hm⟩
    have h₁ := hn w₀ hw₀ hmin (hfast.2 _ ⟨n, le_rfl⟩ _ hw₀C hw₀)
    obtain ⟨m, hm⟩ := hw₀C
    exact hbC (n + 1) ⟨m, h₁.trans hm⟩

/-! ### Models with many copies of the cut -/

/-- An elementary map preserves the relation `P0029.Exceeds`. -/
theorem Exceeds.of_map {A N : Type} [ORingStructure A] [ORingStructure N] {g : A → N}
    (hg : P0028.IsElementary g) {w u : A} (h : Exceeds (g w) (g u)) : Exceeds w u := fun φ hφ ↦ by
  -- the formula that says that `w` exceeds `u` as far as `φ` is concerned
  let χ : ArithmeticSemisentence 2 :=
    “w u. (∃ y, !φ y u) → ∃ y, y < w ∧ !φ y u”
  have hχ {K : Type} [ORingStructure K] (w u : K) : K ⊧/![w, u] χ ↔
      ((∃ y, K ⊧/![y, u] φ) → ∃ y < w, K ⊧/![y, u] φ) := by
    simp [χ]
  have h₁ := (hg 2 χ ![w, u]).mpr (by
    rw [show g ∘ ![w, u] = ![g w, g u] by simp, hχ]
    exact h φ)
  exact (hχ w u).mp h₁ hφ

/-- Let `f : A → A` be an elementary map onto an initial segment of `A` on which no element of `A`
codes a fast class. Let `N` be a model with the following property: for every function `G : N → N`
there is an elementary map `g` from `A` onto an initial segment of `N` such that the image of
`g ∘ f` is closed under `G`. Then `N` has no fast class. -/
theorem not_isFastClass {A N : Type} [ORingStructure A] [A↓[ℒₒᵣ] ⊧* 𝗣𝗔] [ORingStructure N]
    [N↓[ℒₒᵣ] ⊧* 𝗣𝗔] {f : A → A} (hf : P0028.IsElementary f) {b : A} (hb : ∀ x, f x < b)
    (hgood : ∀ s : A, ¬IsFastOn s (Set.range f))
    (hN : ∀ G : N → N, ∃ g : A → N, P0028.IsElementary g ∧
      (∀ x, G (g (f x)) ∈ Set.range (g ∘ f)) ∧ ∀ x y, x < g y → x ∈ Set.range g) (X : Set N) :
    ¬IsFastClass X := by
  intro hX
  choose G hG using hX.total
  obtain ⟨g, hg, hgG, hinit⟩ := hN G
  -- an element that codes the part of `X` below `g b`
  obtain ⟨s, hs⟩ := hX.coded (g b)
  obtain ⟨t, ht⟩ := DefPred.exists_code (P := fun v : Fin 2 → N ↦ v 0 ∈ v 1) (by show_definable)
    ![s] (g b)
  have hexp : g (Exp.exp b) = Exp.exp (g b) := by
    simpa [Matrix.comp_vecCons'] using (hg 2 “y x. !expDef y x” ![Exp.exp b, b])
  obtain ⟨t, rfl⟩ := hinit t (Exp.exp b) (hexp ▸ lt_exp_iff.mpr fun z hz ↦ ((ht z).mp hz).1)
  have hmem (z : A) (hz : z < b) : z ∈ t ↔ g z ∈ X := by
    have h₁ : z ∈ t ↔ g z ∈ g t := by
      simpa [Matrix.comp_vecCons'] using (hg 2 “x y. x ∈ y” ![z, t])
    have h₂ := (hg.lt_iff z b).mpr hz
    exact h₁.trans ((ht _).trans ((and_iff_right h₂).trans (hs _ h₂)))
  have hpair (x y : A) : ⟪f x, f y⟫ < b := hf.map_pair x y ▸ hb _
  refine hgood t ⟨?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hgG x
    refine ⟨f y, ⟨y, rfl⟩, (hmem _ (hpair x y)).mpr ?_⟩
    rw [hg.map_pair, show g (f y) = G (g (f x)) from hy]
    exact hG _
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
    have h₁ := (hmem _ (hpair x y)).mp h
    rw [hg.map_pair] at h₁
    exact (hX.exceeds h₁).of_map hg

end P0029
