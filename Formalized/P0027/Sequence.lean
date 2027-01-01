module

public import Formalized.P0027.Names
public import Mathlib.Data.Set.Countable

/-!
# P0027: the branches that a sequence of tree maps determines

In the proof of Shelah's theorem a new branch `b` is constructed by countably many choices. One
chooses tree maps `φ₀, φ₁, …` one after the other. For `k ≤ l` let `φₖₗ = φₖ ∘ φₖ₊₁ ∘ ⋯ ∘ φₗ₋₁`. If
`φₗ(0) > 0` for infinitely many `l`, then for every `k` there is exactly one branch `bᵏ` that
contains all numbers `φₖₗ(0)`. The new branch is `b = b⁰`, and `bᵏ` is the same branch, seen in the
coordinates of the step `k`.

* `P0027.compFrom φ k n` is the map `φₖₗ` for `l = k + n`.
* `P0027.branch φ k` is the branch `bᵏ` (`P0027.isBranch_branch`).
* `P0027.val_branch`: if `F` is a name, then the value of `F` at `bᵏ` is the value of `F ∘ φₖₗ` at
  `bˡ`, for all `k ≤ l`. So `F ∘ φₖₗ` is the name `F` in the coordinates of the step `l`.
* `P0027.exists_sequence`: the bookkeeping. The maps `φₗ` can be chosen such that countably many
  tasks are carried out, each of them in some step.
-/

@[expose] public section

open Set

namespace P0027

/-- The composition `φₖₗ = φ k ∘ φ (k + 1) ∘ ⋯ ∘ φ (l - 1)`, where `l = k + n`. -/
def compFrom (φ : ℕ → ℕ → ℕ) (k : ℕ) : ℕ → ℕ → ℕ
  | 0 => id
  | n + 1 => compFrom φ k n ∘ φ (k + n)

theorem compFrom_isTreeMap {φ : ℕ → ℕ → ℕ} (hφ : ∀ l, IsTreeMap (φ l)) (k n : ℕ) :
    IsTreeMap (compFrom φ k n) := by
  induction n with
  | zero => exact .id
  | succ n ih => exact ih.comp (hφ _)

theorem compFrom_succ_left (φ : ℕ → ℕ → ℕ) (k n : ℕ) :
    compFrom φ k (n + 1) = φ k ∘ compFrom φ (k + 1) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [compFrom, ih, compFrom, Function.comp_assoc]
    congr 3
    omega

/-- The branch `bᵏ` that is determined by the maps `φ k, φ (k + 1), …`: it consists of the paths of
the numbers `φₖₗ(0)` for `l ≥ k`. -/
def branch (φ : ℕ → ℕ → ℕ) (k : ℕ) : Set ℕ := {p | ∃ n, Below p (compFrom φ k n 0)}

theorem compFrom_mono {φ : ℕ → ℕ → ℕ} (hφ : ∀ l, IsTreeMap (φ l)) (k : ℕ) {n n' : ℕ}
    (h : n ≤ n') : Below (compFrom φ k n 0) (compFrom φ k n' 0) := by
  induction n', h using Nat.le_induction with
  | base => exact .refl _
  | succ n' _ ih => exact ih.trans ((compFrom_isTreeMap hφ k n').below (.zero _))

/-- If `φₗ(0) > 0` for infinitely many `l`, then the set `bᵏ` is a branch. -/
theorem isBranch_branch {φ : ℕ → ℕ → ℕ} (hφ : ∀ l, IsTreeMap (φ l))
    (hpos : ∀ N, ∃ l ≥ N, 0 < φ l 0) (k : ℕ) : IsBranch (branch φ k) where
  zero := ⟨0, .zero _⟩
  par_mem := fun m ⟨n, h⟩ hm => ⟨n, (Below.par hm).trans h⟩
  inf := by
    have key : ∀ N, ∃ n, N ≤ compFrom φ k n 0 := by
      intro N
      induction N with
      | zero => exact ⟨0, Nat.zero_le _⟩
      | succ N ih =>
        obtain ⟨n, hn⟩ := ih
        obtain ⟨l, hl, h0⟩ := hpos (k + n)
        obtain ⟨n', rfl⟩ : ∃ n', l = k + n' := ⟨l - k, by omega⟩
        have h1 := (compFrom_mono hφ k (show n ≤ n' by omega)).le
        have h2 : compFrom φ k n' 0 < compFrom φ k (n' + 1) 0 :=
          (compFrom_isTreeMap hφ k n').zero_lt h0
        exact ⟨n' + 1, by omega⟩
    refine infinite_of_forall_exists_gt fun N => ?_
    obtain ⟨n, hn⟩ := key (N + 1)
    exact ⟨_, ⟨n, .refl _⟩, hn⟩
  chain := fun p ⟨n, h⟩ p' ⟨n', h'⟩ hpp' => by
    rcases le_total n n' with hn | hn
    · exact (h.trans (compFrom_mono hφ k hn)).comparable h' hpp'
    · exact h.comparable (h'.trans (compFrom_mono hφ k hn)) hpp'

theorem branch_eq_hat {φ : ℕ → ℕ → ℕ} (hφ : ∀ l, IsTreeMap (φ l)) (k : ℕ) :
    branch φ k = hat (φ k) (branch φ (k + 1)) := by
  ext p
  constructor
  · rintro ⟨n, h⟩
    refine ⟨compFrom φ (k + 1) n 0, ⟨n, .refl _⟩, ?_⟩
    have := h.trans (compFrom_mono hφ k (Nat.le_succ n))
    rwa [Nat.succ_eq_add_one, compFrom_succ_left] at this
  · rintro ⟨q, ⟨n, hq⟩, h⟩
    refine ⟨n + 1, ?_⟩
    rw [compFrom_succ_left]
    exact h.trans ((hφ k).below hq)

/-- The tree map `φₖₗ` takes the branch `bˡ` to the branch `bᵏ`, for all `k ≤ l`. -/
theorem branch_eq_hat_compFrom {φ : ℕ → ℕ → ℕ} (hφ : ∀ l, IsTreeMap (φ l))
    (hpos : ∀ N, ∃ l ≥ N, 0 < φ l 0) (k n : ℕ) :
    branch φ k = hat (compFrom φ k n) (branch φ (k + n)) := by
  refine (isBranch_branch hφ hpos k).eq_of_subset
    ((isBranch_branch hφ hpos _).hat (compFrom_isTreeMap hφ k n)) ?_
  rintro p ⟨i, h⟩
  have key : ∀ i, Below (compFrom φ k (n + i) 0) (compFrom φ k n (compFrom φ (k + n) i 0)) := by
    intro i
    suffices compFrom φ k (n + i) = compFrom φ k n ∘ compFrom φ (k + n) i by
      rw [this]; exact .refl _
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [← Nat.add_assoc, compFrom, ih, compFrom, Function.comp_assoc, Nat.add_assoc]
  exact ⟨_, ⟨i, .refl _⟩, (h.trans (compFrom_mono hφ k (Nat.le_add_left i n))).trans (key i)⟩

/-- The value of a name `F` at the branch `bᵏ` is the value of the name `F ∘ φₖₗ` at the branch
`bˡ`, for all `k ≤ l`. -/
theorem val_branch {φ : ℕ → ℕ → ℕ} (hφ : ∀ l, IsTreeMap (φ l))
    (hpos : ∀ N, ∃ l ≥ N, 0 < φ l 0) {F : ℕ → Set ℕ} (hF : IsName F) (k n : ℕ) :
    val F (branch φ k) = val (fun m => F (compFrom φ k n m)) (branch φ (k + n)) := by
  rw [val_comp hF (compFrom_isTreeMap hφ k n) (isBranch_branch hφ hpos _),
    ← branch_eq_hat_compFrom hφ hpos]

/-- **The bookkeeping.** Let `𝓣` be a set of functions that contains the identity and is closed
under composition, and let `𝓝` be a countable set of sequences of sets such that `F ∘ φ ∈ 𝓝` for all
`F ∈ 𝓝` and `φ ∈ 𝓣`. Let `D` be a countable set of tasks. That `Done d Ψ G ψ` is true means that `ψ`
is a correct choice for the task `d` in a step `l` in which `Ψ` is the map `φ₀ₗ` and `G` is the
given name in the coordinates of this step. Suppose that there is always a correct choice in `𝓣`.
Then there is a sequence of maps `φₗ ∈ 𝓣` such that for all `k`, all `F ∈ 𝓝` and all tasks `d` there
is a step `l ≥ k` in which `φₗ` is a correct choice for `d` and for the name `G = F ∘ φₖₗ`. -/
theorem exists_sequence {𝓣 : Set (ℕ → ℕ)} {𝓝 : Set (ℕ → Set ℕ)} (hid : id ∈ 𝓣)
    (hcomp : ∀ φ ∈ 𝓣, ∀ ψ ∈ 𝓣, φ ∘ ψ ∈ 𝓣)
    (hpull : ∀ F ∈ 𝓝, ∀ φ ∈ 𝓣, (fun m => F (φ m)) ∈ 𝓝)
    (hN : 𝓝.Countable) {D : Type*} [Countable D]
    (Done : D → (ℕ → ℕ) → (ℕ → Set ℕ) → (ℕ → ℕ) → Prop)
    (hDone : ∀ d, ∀ Ψ ∈ 𝓣, ∀ G ∈ 𝓝, ∃ ψ ∈ 𝓣, Done d Ψ G ψ) :
    ∃ φ : ℕ → ℕ → ℕ, (∀ l, φ l ∈ 𝓣) ∧ ∀ k, ∀ F ∈ 𝓝, ∀ d, ∃ n,
      Done d (compFrom φ 0 (k + n)) (fun m => F (compFrom φ k n m)) (φ (k + n)) := by
  classical
  have := hN.to_subtype
  rcases isEmpty_or_nonempty (ℕ × 𝓝 × D) with hE | hE
  · exact ⟨fun _ => id, fun _ => hid, fun k F hF d => (hE.false ⟨k, ⟨F, hF⟩, d⟩).elim⟩
  obtain ⟨t, ht⟩ := exists_surjective_nat (ℕ × 𝓝 × D)
  -- the choice in the step `l`, when the compositions `C k = φₖₗ` are given
  let ch (l : ℕ) (C : ℕ → ℕ → ℕ) : ℕ → ℕ :=
    let s := t (Nat.unpair l).1
    if h : s.1 ≤ l ∧ C 0 ∈ 𝓣 ∧ C s.1 ∈ 𝓣 then
      (hDone s.2.2 (C 0) h.2.1 (fun m => s.2.1.1 (C s.1 m)) (hpull _ s.2.1.2 _ h.2.2)).choose
    else id
  have hch (l : ℕ) (C : ℕ → ℕ → ℕ) : ch l C ∈ 𝓣 := by
    simp only [ch]
    split_ifs with h
    · exact (hDone _ _ h.2.1 _ (hpull _ (t (Nat.unpair l).1).2.1.2 _ h.2.2)).choose_spec.1
    · exact hid
  let C : ℕ → ℕ → ℕ → ℕ := fun l => Nat.rec (fun _ => id)
    (fun l C k => if k ≤ l then C k ∘ ch l C else id) l
  have hC (l k : ℕ) : C (l + 1) k = if k ≤ l then C l k ∘ ch l (C l) else id := rfl
  let φ : ℕ → ℕ → ℕ := fun l => ch l (C l)
  have hφ (l : ℕ) : φ l ∈ 𝓣 := hch _ _
  have hid' (k : ℕ) : C k k = id := by
    cases k with
    | zero => rfl
    | succ k => rw [hC, ite_eq_right (by omega)]
  have hCc (k n : ℕ) : C (k + n) k = compFrom φ k n := by
    induction n with
    | zero => exact hid' k
    | succ n ih => rw [← Nat.add_assoc, hC, ite_eq_left (Nat.le_add_right k n), ih]; rfl
  have hcE (k n : ℕ) : compFrom φ k n ∈ 𝓣 := by
    induction n with
    | zero => exact hid
    | succ n ih => exact hcomp _ ih _ (hφ _)
  refine ⟨φ, hφ, fun k F hF d => ?_⟩
  obtain ⟨i, hi⟩ := ht (k, ⟨F, hF⟩, d)
  obtain ⟨n, hn⟩ : ∃ n, Nat.pair i k = k + n := ⟨Nat.pair i k - k, by
    have := Nat.right_le_pair i k; omega⟩
  refine ⟨n, ?_⟩
  have hs : t (Nat.unpair (k + n)).1 = (k, ⟨F, hF⟩, d) := by rw [← hn, Nat.unpair_pair, hi]
  have h0 : C (k + n) 0 = compFrom φ 0 (k + n) := by simpa using hCc 0 (k + n)
  have hcond : (t (Nat.unpair (k + n)).1).1 ≤ k + n ∧ C (k + n) 0 ∈ 𝓣 ∧
      C (k + n) (t (Nat.unpair (k + n)).1).1 ∈ 𝓣 := by
    rw [hs, h0]
    exact ⟨Nat.le_add_right k n, hcE _ _, by simpa [hCc] using hcE k n⟩
  have key : Done (t (Nat.unpair (k + n)).1).2.2 (C (k + n) 0)
      (fun m => (t (Nat.unpair (k + n)).1).2.1.1 (C (k + n) (t (Nat.unpair (k + n)).1).1 m))
      (φ (k + n)) := by
    simp only [φ, ch]
    rw [dite_eq_left hcond]
    exact (hDone _ _ hcond.2.1 _
      (hpull _ (t (Nat.unpair (k + n)).1).2.1.2 _ hcond.2.2)).choose_spec.2
  rw [hs, h0] at key
  simpa [hCc] using key

end P0027
