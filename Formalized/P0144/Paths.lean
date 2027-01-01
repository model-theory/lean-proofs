module

public import Formalized.P0144.Defs

/-!
# Paths in the binary tree

A node of the binary tree is stored as the list of its bits with the *last* bit first
(`P0144.Node`). So the children of `s` are `false :: s` and `true :: s`, and `s <:+ u` says that `s`
lies on the path from the root to `u`. For a set `S` of nodes,

* `P0144.visits S u` is the number of nodes of `S` on the path to `u`;
* `P0144.errors S g u` is the number of nodes of `S` at which the path to `u` does not take the bit
  that is predicted by the function `g`;
* `P0144.exit S b u` is the node at which the path to `u` arrives when, for the first time, it takes
  the bit `b` at a node of `S`; it is `u` itself if this never happens. In the paper on P0144, the
  sequences `w_e(u, z)` are of this form.
-/

@[expose] public section

namespace P0144

/-! ### Counting along a path -/

open scoped Classical in
/-- The number of nodes in `S` on the path from the root to `u`, without `u` itself. -/
noncomputable def visits (S : Set Node) : Node → ℕ
  | [] => 0
  | _ :: u => visits S u + if u ∈ S then 1 else 0

open scoped Classical in
/-- The number of nodes `s ∈ S` on the path from the root to `u` at which the path does not take the
bit `g s`. -/
noncomputable def errors (S : Set Node) (g : Node → Bool) : Node → ℕ
  | [] => 0
  | b :: u => errors S g u + if u ∈ S ∧ g u ≠ b then 1 else 0

theorem visits_mono {S S' : Set Node} (h : S ⊆ S') : ∀ u, visits S u ≤ visits S' u
  | [] => le_rfl
  | _ :: u => by
    have := visits_mono h u
    by_cases hu : u ∈ S
    · simp only [visits, hu, h hu, ite_true]; omega
    · simp only [visits, hu, ite_false]; omega

theorem visits_univ : ∀ u, visits Set.univ u = u.length
  | [] => rfl
  | _ :: u => by simp [visits, visits_univ u]

theorem visits_le_length (S : Set Node) (u : Node) : visits S u ≤ u.length :=
  visits_univ u ▸ visits_mono (Set.subset_univ S) u

theorem errors_le_visits (S : Set Node) (g : Node → Bool) : ∀ u, errors S g u ≤ visits S u
  | [] => le_rfl
  | b :: u => by
    have := errors_le_visits S g u
    by_cases hu : u ∈ S <;> by_cases hb : g u = b <;> simp [visits, errors, hu, hb] <;> omega

theorem errors_cons_le (S : Set Node) (g : Node → Bool) (b : Bool) (u : Node) :
    errors S g (b :: u) ≤ errors S g u + 1 := by
  rw [errors]
  split_ifs <;> simp

theorem errors_cons_of_notMem {S : Set Node} {g : Node → Bool} {b : Bool} {u : Node}
    (h : u ∉ S) : errors S g (b :: u) = errors S g u := by
  simp [errors, h]

theorem visits_eq_zero {S : Set Node} : ∀ {u : Node}, (∀ s ∈ S, ∀ b, ¬ b :: s <:+ u) →
    visits S u = 0
  | [], _ => rfl
  | b :: u, h => by
    have hu : u ∉ S := fun hu => h u hu b List.suffix_rfl
    simp only [visits, hu, ite_false, Nat.add_zero]
    exact visits_eq_zero fun s hs b' hb' => h s hs b' (hb'.trans (List.suffix_cons _ _))

theorem errors_eq_zero {S : Set Node} {g : Node → Bool} : ∀ {u : Node},
    (∀ s ∈ S, ∀ b, b :: s <:+ u → g s = b) → errors S g u = 0
  | [], _ => rfl
  | b :: u, h => by
    have hu : ¬ (u ∈ S ∧ g u ≠ b) := fun hu => hu.2 (h u hu.1 b List.suffix_rfl)
    simp only [errors, hu, ite_false, Nat.add_zero]
    exact errors_eq_zero fun s hs b' hb' => h s hs b' (hb'.trans (List.suffix_cons _ _))

/-- If all nodes of `S` are extensions of `u`, then there is no node of `S` on the path to `u`. -/
theorem visits_eq_zero_of_suffix {S : Set Node} {u : Node} (h : ∀ s ∈ S, u <:+ s) :
    visits S u = 0 :=
  visits_eq_zero fun s hs b hb => by
    have h1 := (h s hs).length_le
    have h2 := hb.length_le
    simp only [List.length_cons] at h2
    omega

/-- If `S` is divided into two parts, then the numbers of nodes on a path add up. -/
theorem visits_split (S : Set Node) (k : Node → Bool) : ∀ u,
    visits S u = visits {s ∈ S | k s = true} u + visits {s ∈ S | k s = false} u
  | [] => rfl
  | b :: u => by
    have := visits_split S k u
    by_cases hu : u ∈ S <;> by_cases hk : k u = true <;> simp [visits, hu, hk] <;> omega

/-- If `S` is divided into two parts, with a prediction for each part, then the errors add up. -/
theorem errors_split (S : Set Node) (k : Node → Bool) (g : Bool → Node → Bool) : ∀ u,
    errors S (fun s => g (k s) s) u =
      errors {s ∈ S | k s = true} (g true) u + errors {s ∈ S | k s = false} (g false) u
  | [] => rfl
  | b :: u => by
    have := errors_split S k g u
    cases hk : k u <;> by_cases hu : u ∈ S <;> simp [errors, hu, hk] <;> omega

/-- The nodes of `S` on the path to `u` are those on the path to `s`, the node `s` itself, and those
that extend the child `b :: s` of `s`. -/
theorem visits_eq_add {S : Set Node} {s : Node} (hs : s ∈ S) {b : Bool} : ∀ {u : Node},
    b :: s <:+ u → visits S u = visits S s + 1 + visits {r ∈ S | b :: s <:+ r} u
  | [], h => by simp at h
  | b' :: u, h => by
    rcases List.suffix_cons_iff.1 h with h' | h'
    · obtain ⟨rfl, rfl⟩ := List.cons.inj h'
      rw [visits_eq_zero_of_suffix (S := {r ∈ S | b :: s <:+ r}) (fun r hr => hr.2)]
      simp [visits, hs]
    · have := visits_eq_add hs h'
      by_cases hu : u ∈ S <;> simp [visits, hu, h'] <;> omega

/-! ### The first exit from a set of nodes -/

open scoped Classical in
/-- The first node `s ∈ T` on the path from the root to `u` at which the path takes the bit `b`,
if there is one. -/
noncomputable def stop (T : Set Node) (b : Bool) : Node → Option Node
  | [] => none
  | x :: u =>
    match stop T b u with
    | some s => some s
    | none => if u ∈ T ∧ x = b then some u else none

variable {T : Set Node} {b : Bool} {u v s : Node}

theorem stop_of_suffix (hu : stop T b u = some s) : ∀ {v : Node}, u <:+ v → stop T b v = some s
  | [], h => by rwa [← List.suffix_nil.1 h]
  | x :: v, h => by
    rcases List.suffix_cons_iff.1 h with rfl | h
    · exact hu
    · rw [stop, stop_of_suffix hu h]

/-- If there is no exit, then the path does not take the bit `b` at any node of `T`. -/
theorem stop_eq_none : ∀ {u : Node}, stop T b u = none → ∀ s ∈ T, ¬ b :: s <:+ u
  | [], _, s, _, h => by simp at h
  | x :: u, hu, s, hs, h => by
    cases hu' : stop T b u with
    | some r => simp [stop, hu'] at hu
    | none =>
      rcases List.suffix_cons_iff.1 h with h' | h'
      · obtain ⟨rfl, rfl⟩ := List.cons.inj h'
        simp [stop, hu', hs] at hu
      · exact stop_eq_none hu' s hs h'

/-- At the first exit `s`, the path takes the bit `b`, and there is no exit before `s`. -/
theorem stop_eq_some : ∀ {u : Node}, stop T b u = some s →
    s ∈ T ∧ b :: s <:+ u ∧ stop T b s = none
  | [], h => by simp [stop] at h
  | x :: u, h => by
    cases hu : stop T b u with
    | some r =>
      obtain rfl : s = r := by simpa [stop, hu] using h.symm
      obtain ⟨h1, h2, h3⟩ := stop_eq_some hu
      exact ⟨h1, h2.trans (List.suffix_cons _ _), h3⟩
    | none =>
      by_cases hux : u ∈ T ∧ x = b
      · obtain rfl : u = s := by simpa [stop, hu, hux] using h
        obtain ⟨h1, rfl⟩ := hux
        exact ⟨h1, List.suffix_rfl, hu⟩
      · simp [stop, hu, hux] at h

theorem stop_cons_self (hs : s ∈ T) (h : stop T b s = none) : stop T b (b :: s) = some s := by
  simp [stop, h, hs]

/-- After its first exit, the path to `u` is at the node `exit T b u`. If there is no exit, then
this is `u` itself. -/
noncomputable def exit (T : Set Node) (b : Bool) (u : Node) : Node :=
  match stop T b u with
  | some s => b :: s
  | none => u

theorem exit_of_some (h : stop T b u = some s) : exit T b u = b :: s := by rw [exit, h]

theorem exit_of_none (h : stop T b u = none) : exit T b u = u := by rw [exit, h]

theorem exit_suffix (T : Set Node) (b : Bool) (u : Node) : exit T b u <:+ u := by
  cases h : stop T b u with
  | some s => exact exit_of_some h ▸ (stop_eq_some h).2.1
  | none => rw [exit_of_none h]

/-- All paths of the same length through the node `exit T b u` have the same first exit. -/
theorem exit_eq (h : exit T b u <:+ v) (hl : v.length = u.length) : exit T b v = exit T b u := by
  cases hu : stop T b u with
  | some s =>
    obtain ⟨h1, h2, h3⟩ := stop_eq_some hu
    rw [exit_of_some hu] at h ⊢
    exact exit_of_some (stop_of_suffix (stop_cons_self h1 h3) h)
  | none =>
    rw [exit_of_none hu] at h
    rw [h.eq_of_length hl.symm]

/-- On the path to `u`, the nodes of `T` before the first exit and those after it are all nodes
of `T`. -/
theorem visits_eq_exit (T : Set Node) (b : Bool) : ∀ u, visits T u =
    visits {s ∈ T | stop T b s = none} u + visits {s ∈ T | exit T b u <:+ s} u
  | [] => rfl
  | x :: u => by
    have ih := visits_eq_exit T b u
    cases hu : stop T b u with
    | some s =>
      have h1 : stop T b (x :: u) = some s := stop_of_suffix hu (List.suffix_cons _ _)
      have h2 := (stop_eq_some hu).2.1
      rw [exit_of_some hu] at ih
      rw [exit_of_some h1]
      by_cases huT : u ∈ T <;> simp [visits, huT, hu, h2] <;> omega
    | none =>
      have h3 : visits {s ∈ T | exit T b (x :: u) <:+ s} (x :: u) = 0 := by
        cases h1 : stop T b (x :: u) with
        | some s =>
          have h4 : s = u := by
            by_cases hux : u ∈ T ∧ x = b <;> simp [stop, hu, hux] at h1
            exact h1.symm
          subst h4
          have h5 : b = x := by
            by_contra hne
            simp [stop, hu, Ne.symm hne] at h1
          subst h5
          rw [exit_of_some h1]
          exact visits_eq_zero_of_suffix fun r hr => hr.2
        | none =>
          rw [exit_of_none h1]
          exact visits_eq_zero_of_suffix fun r hr => hr.2
      rw [exit_of_none hu, visits_eq_zero_of_suffix (S := {s ∈ T | u <:+ s}) fun r hr => hr.2] at ih
      rw [h3]
      by_cases huT : u ∈ T <;> simp [visits, huT, hu] <;> omega

/-- We combine predictions: before the first exit from `T` with the bit `b`, we predict the other
bit, and after the exit at `s`, we use the prediction `g s`. -/
noncomputable def combine (T : Set Node) (b : Bool) (g : Node → Node → Bool) (r : Node) : Bool :=
  match stop T b r with
  | some s => g s r
  | none => !b

/-- If there is no exit from `T`, then the combined prediction has no errors. Otherwise, it has at
most one error more than the prediction after the exit. -/
theorem errors_combine_le (T : Set Node) (b : Bool) (g : Node → Node → Bool) : ∀ u,
    (stop T b u = none → errors T (combine T b g) u = 0) ∧
    ∀ s, stop T b u = some s →
      errors T (combine T b g) u ≤ 1 + errors {r ∈ T | b :: s <:+ r} (g s) u
  | [] => ⟨fun _ => rfl, fun s hs => by simp [stop] at hs⟩
  | x :: u => by
    obtain ⟨ih1, ih2⟩ := errors_combine_le T b g u
    refine ⟨fun h => errors_eq_zero fun s hs b' hb' => ?_, fun s hs => ?_⟩
    · have h1 : stop T b s = none := by
        cases h2 : stop T b s with
        | none => rfl
        | some r =>
          rw [stop_of_suffix h2 ((List.suffix_cons _ _).trans hb')] at h
          exact absurd h (by simp)
      have h2 : b' ≠ b := by
        rintro rfl
        exact stop_eq_none h s hs hb'
      simp only [combine, h1]
      cases b <;> cases b' <;> simp_all
    · cases hu : stop T b u with
      | none =>
        have h1 := errors_cons_le T (combine T b g) x u
        rw [ih1 hu] at h1
        exact h1.trans (Nat.le_add_right _ _)
      | some r =>
        obtain rfl : r = s := by simpa [stop, hu] using hs
        have h1 := ih2 r hu
        have h2 := (stop_eq_some hu).2.1
        have h3 : combine T b g u = g r u := by simp only [combine, hu]
        by_cases huT : u ∈ T <;> by_cases hux : g r u = x <;> simp [errors, huT, h3, hux, h2] <;>
          omega

/-- Before the first exit, the path takes the other bit at each node of `T`, except possibly the
last one. -/
theorem errors_const_le_one (T : Set Node) (b : Bool) : ∀ u,
    errors {s ∈ T | stop T b s = none} (fun _ => !b) u ≤ 1
  | [] => Nat.zero_le 1
  | x :: u => by
    cases hu : stop T b u with
    | some s =>
      have h : u ∉ {s ∈ T | stop T b s = none} := fun h => by
        have := h.2
        rw [hu] at this
        cases this
      exact (errors_cons_of_notMem h).trans_le (errors_const_le_one T b u)
    | none =>
      have h : errors {s ∈ T | stop T b s = none} (fun _ => !b) u = 0 :=
        errors_eq_zero fun s hs b' hb' => by
          have h2 : b' ≠ b := by
            rintro rfl
            exact stop_eq_none hu s hs.1 hb'
          cases b <;> cases b' <;> simp_all
      exact (errors_cons_le _ _ x u).trans (by rw [h])

end P0144
