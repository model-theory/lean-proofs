module

public import Formalized.P0144.Paths
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Chains and the prediction of paths

Let `c` be a colouring of height `H`. We need the mixed ladders in which all rows have the same
type. The paper on P0144 calls them A-ladders and B-ladders. In order to treat both types at the
same time, we use *chains of colour `e`* (`P0144.IsChain`). A chain has rows `s 0, …, s (m - 1)` and
columns `v 0, …, v m`. The column `v j` lies above the child of `s i` that belongs to the bit `!e`
if `j ≤ i`, and `c (s i) (v j) = e` if `i < j`. So the chains of colour `true` are the A-ladders,
and the chains of colour `false` are the B-ladders, read from the last row and column to the first
ones (`P0144.MixedLadderBound.chainBound`).

The main result is the prediction lemma `P0144.exists_predictor`. Suppose that the chains of colour
`true` with rows in `S` and columns in `L` have length at most `a`, and those of colour `false` have
length at most `b`. Then the bits that the paths to the leaves in `L` take at the nodes in `S` can
be predicted with at most `2 * (choose (a + b) a - 1)` errors on each path.
-/

@[expose] public section

namespace P0144

/-- A chain of colour `e` and length `m`, with the rows `s 0, …, s (m - 1)` and the columns
`v 0, …, v m`: the column `v j` lies above the child `!e` of `s i` if `j ≤ i`, and the pair of `s i`
and `v j` has the colour `e` if `i < j`. -/
def IsChain (c : Node → Node → Bool) (e : Bool) (m : ℕ) (s v : ℕ → Node) : Prop :=
  ∀ i < m, (∀ j ≤ i, (!e) :: s i <:+ v j) ∧ ∀ j ≤ m, i < j → c (s i) (v j) = e

/-- All chains of colour `e` with rows in `S` and columns in `L` have length at most `a`. -/
def ChainBound (c : Node → Node → Bool) (e : Bool) (S L : Set Node) (a : ℕ) : Prop :=
  ∀ (m : ℕ) (s v : ℕ → Node), (∀ i < m, s i ∈ S) → (∀ j ≤ m, v j ∈ L) → IsChain c e m s v → m ≤ a

variable {c : Node → Node → Bool} {e : Bool} {S S' L L' : Set Node} {a a' m m' H : ℕ}
  {s v : ℕ → Node}

theorem IsChain.of_le (h : IsChain c e m s v) (hm : m' ≤ m) : IsChain c e m' s v := fun i hi =>
  ⟨(h i (hi.trans_le hm)).1, fun j hj hij => (h i (hi.trans_le hm)).2 j (hj.trans hm) hij⟩

theorem ChainBound.mono (h : ChainBound c e S L a) (hS : S' ⊆ S) (hL : L' ⊆ L) (ha : a ≤ a') :
    ChainBound c e S' L' a' := fun m s v hs hv hc =>
  (h m s v (fun i hi => hS (hs i hi)) (fun j hj => hL (hv j hj)) hc).trans ha

/-- We can add a row `r` and a column `z` at the end of a chain of colour `e` if all columns lie
above the child `!e` of `r`, and all rows, including `r`, have the colour `e` with `z`. -/
theorem ChainBound.succ_le (h : ChainBound c e S L a) {r z : Node} (hr : r ∈ S) (hz : z ∈ L)
    (hrz : c r z = e) (hs : ∀ i < m, s i ∈ S ∧ c (s i) z = e)
    (hv : ∀ j ≤ m, v j ∈ L ∧ (!e) :: r <:+ v j) (hc : IsChain c e m s v) : m + 1 ≤ a := by
  refine h (m + 1) (fun i => if i < m then s i else r) (fun j => if j ≤ m then v j else z)
    (fun i _ => ?_) (fun j _ => ?_) fun i hi => ?_
  · by_cases h1 : i < m
    · simp only [h1, ite_true, (hs i h1).1]
    · simp only [h1, ite_false, hr]
  · by_cases h1 : j ≤ m
    · simp only [h1, ite_true, (hv j h1).1]
    · simp only [h1, ite_false, hz]
  · by_cases h1 : i < m
    · refine ⟨fun j hj => ?_, fun j hj hij => ?_⟩
      · have h2 : j ≤ m := by omega
        simpa only [h1, h2, ite_true] using (hc i h1).1 j hj
      · by_cases h2 : j ≤ m
        · simpa only [h1, h2, ite_true] using (hc i h1).2 j h2 hij
        · simpa only [h1, h2, ite_true, ite_false] using (hs i h1).2
    · refine ⟨fun j hj => ?_, fun j hj hij => ?_⟩
      · have h2 : j ≤ m := by omega
        simpa only [h1, h2, ite_true, ite_false] using (hv j h2).2
      · have h2 : ¬ j ≤ m := by omega
        simpa only [h1, h2, ite_false] using hrz

/-- If there are leaves in `L` above both children of a node of `S`, then there is a chain of
colour `e` and length `1`. -/
theorem ChainBound.one_le (h : ChainBound c e S L a) (hc : IsColouring c H)
    (hL : ∀ u ∈ L, u.length = H) {r : Node} (hr : r ∈ S) {u : Bool → Node}
    (hu : ∀ b, u b ∈ L ∧ b :: r <:+ u b) : 1 ≤ a :=
  h.succ_le (m := 0) (s := fun _ => r) (v := fun _ => u (!e)) hr (hu e).1
    (hc r (u e) e (hL _ (hu e).1) (hu e).2) (fun i hi => absurd hi (Nat.not_lt_zero i))
    (fun _ _ => hu (!e)) fun i hi => absurd hi (Nat.not_lt_zero i)

/-- The number of errors in the prediction lemma: `2 * (choose (a + b) a - 1)`. In the paper on
P0144, this number is called `μ(a, b)`. -/
def errorBound (a b : ℕ) : ℕ := 2 * ((a + b).choose a - 1)

/-- The recursion formula for the number of errors. It follows from Pascal's rule. -/
theorem errorBound_succ (a b : ℕ) :
    errorBound (a + 1) (b + 1) = 2 + errorBound a (b + 1) + errorBound (a + 1) b := by
  have h1 : (a + 1 + (b + 1)).choose (a + 1) =
      (a + (b + 1)).choose a + (a + 1 + b).choose (a + 1) := by
    rw [show a + 1 + (b + 1) = a + (b + 1) + 1 by omega, Nat.choose_succ_succ,
      show a + 1 + b = a + (b + 1) by omega]
  have h2 : 0 < (a + (b + 1)).choose a := Nat.choose_pos (by omega)
  have h3 : 0 < (a + 1 + b).choose (a + 1) := Nat.choose_pos (by omega)
  simp only [errorBound, h1]
  omega

/-- If the chains of one colour have length `0`, then the prediction is possible without errors. -/
theorem exists_predictor_of_eq_zero (hc : IsColouring c H) (hL : ∀ u ∈ L, u.length = H)
    (h : ChainBound c e S L a) (ha : a = 0) {d : ℕ} :
    ∃ g : Node → Bool, ∀ u ∈ L, errors S g u ≤ d := by
  classical
  refine ⟨fun s => decide (∃ u ∈ L, true :: s <:+ u), fun u hu => ?_⟩
  rw [errors_eq_zero]
  · exact Nat.zero_le _
  intro s hs b hb
  cases b
  · refine decide_eq_false ?_
    rintro ⟨u', hu', h'⟩
    have := h.one_le hc hL hs (u := fun b => bif b then u' else u) (by
      rintro (_ | _)
      exacts [⟨hu, hb⟩, ⟨hu', h'⟩])
    omega
  · exact decide_eq_true ⟨u, hu, hb⟩

/-- **Prediction lemma.** Let `S` be a set of inner nodes and `L` a set of leaves. If the chains of
colour `e` with rows in `S` and columns in `L` have length at most `A e`, for both colours `e`, then
there is a function `g` that predicts the bits which the paths to the leaves in `L` take at the
nodes in `S`, with at most `2 * (choose (a + b) a - 1)` errors on each path, for `a = A true` and
`b = A false`.

We fix a leaf `z ∈ L` and consider the nodes `s ∈ S` with `c s z = e`, separately for both colours
`e`. We predict the bit `e` until the path takes the other bit at one of these nodes `r`. The chains
of colour `e` in the rest of the path can be extended by the row `r` and the column `z`, and so we
can use the induction hypothesis there. -/
theorem exists_predictor (hc : IsColouring c H) : ∀ (n : ℕ) (A : Bool → ℕ), A true + A false = n →
    ∀ S L : Set Node, (∀ u ∈ L, u.length = H) → (∀ e, ChainBound c e S L (A e)) →
      ∃ g : Node → Bool, ∀ u ∈ L, errors S g u ≤ errorBound (A true) (A false) := by
  classical
  intro n
  induction n with
  | zero =>
    intro A hA S L hL h
    exact exists_predictor_of_eq_zero hc hL (h true) (by omega)
  | succ n ih =>
    intro A hA S L hL h
    by_cases h0 : A true = 0
    · exact exists_predictor_of_eq_zero hc hL (h true) h0
    by_cases h1 : A false = 0
    · exact exists_predictor_of_eq_zero hc hL (h false) h1
    obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero h0
    obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero h1
    by_cases hne : L.Nonempty
    swap
    · exact ⟨fun _ => true, fun u hu => absurd ⟨u, hu⟩ hne⟩
    obtain ⟨z, hz⟩ := hne
    -- we predict the bits at the nodes `s` with `c s z = e`, for both `e` in parallel
    have step : ∀ e, ∃ g : Node → Bool, ∀ u ∈ L, errors {s ∈ S | c s z = e} g u ≤ 1 +
        errorBound (Function.update A e (A e - 1) true) (Function.update A e (A e - 1) false) := by
      intro e
      set T : Set Node := {s ∈ S | c s z = e} with hT
      have sub : ∀ s, ∃ g : Node → Bool, s ∈ T → ∀ u ∈ L, (!e) :: s <:+ u →
          errors {r ∈ T | (!e) :: s <:+ r} g u ≤ errorBound
            (Function.update A e (A e - 1) true) (Function.update A e (A e - 1) false) := by
        intro s
        by_cases hs : s ∈ T
        · obtain ⟨g, hg⟩ := ih (Function.update A e (A e - 1))
            (by cases e <;> simp <;> omega) {r ∈ T | (!e) :: s <:+ r} {u ∈ L | (!e) :: s <:+ u}
            (fun u hu => hL u hu.1) (fun e' => by
              by_cases he : e' = e
              · subst he
                rw [Function.update_self]
                intro m s' v' hs' hv' hc'
                have := (h e').succ_le hs.1 hz hs.2 (fun i hi => (hs' i hi).1) hv' hc'
                omega
              · rw [Function.update_of_ne he]
                exact (h e').mono (fun r hr => hr.1.1) (fun u hu => hu.1) le_rfl)
          exact ⟨g, fun _ u hu hsu => hg u ⟨hu, hsu⟩⟩
        · exact ⟨fun _ => true, fun h => absurd h hs⟩
      choose g hg using sub
      refine ⟨combine T (!e) g, fun u hu => ?_⟩
      obtain ⟨h2, h3⟩ := errors_combine_le T (!e) g u
      cases hst : stop T (!e) u with
      | none => exact (h2 hst).trans_le (Nat.zero_le _)
      | some s =>
        obtain ⟨h4, h5, -⟩ := stop_eq_some hst
        exact (h3 s hst).trans (Nat.add_le_add_left (hg s h4 u hu h5) 1)
    choose g hg using step
    refine ⟨fun s => g (c s z) s, fun u hu => ?_⟩
    have h2 := hg true u hu
    have h3 := hg false u hu
    rw [errors_split S (fun s => c s z) g u, ha, hb, errorBound_succ]
    simp [ha, hb] at h2 h3
    omega

end P0144
