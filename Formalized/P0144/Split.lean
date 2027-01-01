module

public import Formalized.P0144.Choice
public import Formalized.P0144.Density

/-!
# Splitting a position

A *position* (`P0144.IsPosition`) consists of a node `w`, a set `S` of nodes above `w`, and a dense
set `L` of leaves above `w`. It has the following parameters: bounds `A true` and `A false` for the
length of the chains of the two colours, a number `l`, which measures how much density has been
lost, and a number `n` such that the path to every leaf in `L` meets at least `n` nodes of `S`.

The main result is `P0144.HasPosition.split`. Suppose that all mixed ladders have length at most `K`
and that `A true + A false > K`. Then a position with a large `n` can be replaced by two positions.
In one of them `A true` is replaced by a smaller number `P true`, in the other one `A false` is
replaced by a smaller number `P false`, and `P true + P false = K - 1`. The sum of the two new
values of `n` is not much smaller than the old value.

The proof has three steps. First, there is a node `σ ∈ S` such that `L` is dense above both of its
children (`P0144.exists_split`). Second, for a given leaf `z ∈ L` above one child of `σ`, most of
the leaves in `L` above the other child are *good* (`P0144.Good`, `P0144.dens_not_good_le`): each of
them gives new positions. Hence there are two leaves, one above each child, that are good for each
other (`P0144.exists_pair`). Third, by `P0144.exists_cross` and `P0144.MixedLadderBound.add_le`, one
of these two leaves gives positions with `P true + P false = K - 1`.
-/

@[expose] public section

namespace P0144

variable {c : Node → Node → Bool} {H K : ℕ}

/-- **The first step.** We go up from `w`, always to the child above which `L` has the larger
density. If this path meets a node of `S` such that `L` has density at least `τ / 2` above both
children, then we stop there. At every other node of `S`, the density grows at least by the factor
`3 / 2`, and so the path meets only few of them. -/
theorem exists_split {S L : Set Node} {τ : ℝ} (hτ : 0 < τ) : ∀ (h : ℕ) (w : Node),
    (3 / 2) ^ visits S w * τ ≤ dens L h w →
      (∃ u ∈ L, w <:+ u ∧ u.length = w.length + h ∧ (3 / 2) ^ visits S u * τ ≤ 1) ∨
      ∃ σ ∈ S, ∃ h', w <:+ σ ∧ σ.length + 1 + h' = w.length + h ∧
        (∀ b, τ / 2 ≤ dens L h' (b :: σ)) ∧ (3 / 2) ^ visits S σ * τ ≤ 1
  | 0, w, H => by
    have h1 : 0 < dens L 0 w := lt_of_lt_of_le (by positivity) H
    obtain ⟨u, hu, h2, h3⟩ := exists_mem_of_dens_pos h1
    obtain rfl := h2.eq_of_length h3.symm
    exact Or.inl ⟨w, hu, h2, h3, H.trans (dens_le_one _ _ _)⟩
  | h + 1, w, H => by
    -- it suffices to go to one of the children
    have step : ∀ b, (3 / 2) ^ visits S (b :: w) * τ ≤ dens L h (b :: w) →
        (∃ u ∈ L, w <:+ u ∧ u.length = w.length + (h + 1) ∧ (3 / 2) ^ visits S u * τ ≤ 1) ∨
        ∃ σ ∈ S, ∃ h', w <:+ σ ∧ σ.length + 1 + h' = w.length + (h + 1) ∧
          (∀ b, τ / 2 ≤ dens L h' (b :: σ)) ∧ (3 / 2) ^ visits S σ * τ ≤ 1 := fun b hb => by
      have hl : (b :: w).length + h = w.length + (h + 1) := by rw [List.length_cons]; omega
      rcases exists_split hτ h (b :: w) hb with ⟨u, hu, h1, h2, h3⟩ | ⟨σ, hσ, h', h1, h2, h3⟩
      · exact Or.inl ⟨u, hu, (List.suffix_cons _ _).trans h1, h2.trans hl, h3⟩
      · exact Or.inr ⟨σ, hσ, h', (List.suffix_cons _ _).trans h1, h2.trans hl, h3⟩
    have h2 := H
    rw [dens_succ] at h2
    by_cases hw : w ∈ S
    · by_cases hb : ∀ b, τ / 2 ≤ dens L h (b :: w)
      · exact Or.inr ⟨w, hw, h, List.suffix_rfl, by omega, hb, H.trans (dens_le_one _ _ _)⟩
      · push Not at hb
        obtain ⟨b, hb⟩ := hb
        have h1 : 1 ≤ (3 / 2 : ℝ) ^ visits S w := one_le_pow₀ (by norm_num)
        have h3 : τ ≤ (3 / 2) ^ visits S w * τ := le_mul_of_one_le_left hτ.le h1
        refine step (!b) ?_
        rw [show visits S ((!b) :: w) = visits S w + 1 by simp [visits, hw], pow_succ]
        cases b <;> simp only [Bool.not_false, Bool.not_true] <;> linarith
    · by_cases h0 : dens L h (false :: w) ≤ dens L h (true :: w)
      · refine step true ?_
        rw [show visits S (true :: w) = visits S w by simp [visits, hw]]
        linarith
      · refine step false ?_
        rw [show visits S (false :: w) = visits S w by simp [visits, hw]]
        linarith

/-- If a density of at least `2 ^ (-l)` grows `m` times by the factor `3 / 2`, then `m ≤ 2 l`. -/
theorem le_two_mul_of_pow_le {l m : ℕ} (h : (3 / 2 : ℝ) ^ m * (1 / 2) ^ l ≤ 1) : m ≤ 2 * l := by
  by_contra hne
  have h1 : (3 / 2 : ℝ) ^ (2 * l + 1) ≤ (3 / 2) ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 : (3 / 2 : ℝ) ^ (2 * l + 1) * (1 / 2) ^ l = (9 / 8) ^ l * (3 / 2) := by
    rw [pow_succ, pow_mul, mul_right_comm, ← mul_pow]
    norm_num
  have h3 : (1 : ℝ) ≤ (9 / 8) ^ l := one_le_pow₀ (by norm_num)
  have h4 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ (1 / 2) ^ l by positivity)
  linarith

/-- A *position* with the parameters `A`, `l`, `n` in the binary tree of height `H` consists of
a node `w` with the remaining height `h`, a set `S` of nodes that extend `w` and a set `L` of leaves
that extend `w`, such that

* the density of `L` above `w` is at least `2 ^ (-l)`;
* the path to each leaf in `L` meets at least `n` nodes of `S`;
* the chains of colour `e` with rows in `S` and columns in `L` have length at most `A e`. -/
structure IsPosition (c : Node → Node → Bool) (H : ℕ) (A : Bool → ℕ) (l n h : ℕ) (w : Node)
    (S L : Set Node) : Prop where
  height : w.length + h = H
  row : ∀ s ∈ S, w <:+ s
  leaf : ∀ u ∈ L, w <:+ u ∧ u.length = H
  dens : (1 / 2) ^ l ≤ dens L h w
  count : ∀ u ∈ L, n ≤ visits S u
  chain : ∀ e, ChainBound c e S L (A e)

/-- There is a position with the parameters `A`, `l`, `n`. -/
def HasPosition (c : Node → Node → Bool) (H : ℕ) (A : Bool → ℕ) (l n : ℕ) : Prop :=
  ∃ h w S L, IsPosition c H A l n h w S L

/-- Let `σ` be a node of `S`, and let `z ∈ L` be a leaf above the child `!b` of `σ`. Let `S'` be the
set of all nodes in `S` above the child `b` of `σ` that have the colour `e` with `z`. A leaf `u ∈ L`
above the child `b` is *good* for `z` and `e` if there are `p < A e` and `n` such that

* there are robust chains of colour `e` and length `p` from `u`, with rows in `S'`;
* there is a position with the parameters `A`, `l + R`, `n`, where `A e` is replaced by `p`;
* the path to `u` meets at most `n + 4 l + 28` nodes of `S'`. -/
def Good (c : Node → Node → Bool) (H : ℕ) (A : Bool → ℕ) (l R M : ℕ) (S L : Set Node) (σ : Node)
    (b e : Bool) (z u : Node) : Prop :=
  ∃ p n, p < A e ∧
    Robust c e {s ∈ S | b :: σ <:+ s ∧ c s z = e} {v ∈ L | b :: σ <:+ v} z M u p ∧
    HasPosition c H (Function.update A e p) (l + R) n ∧
    visits {s ∈ S | b :: σ <:+ s ∧ c s z = e} u ≤ n + (4 * l + 28)

section Good

variable {A : Bool → ℕ} {l R M : ℕ} {S L : Set Node} {σ : Node} {b e : Bool} {z : Node}

/-- We follow the path to `u` until it leaves a node of `T` in the direction `!e` for the first
time. The robust chains from `u` with rows and columns above this point are shorter than `A e`,
because we can add this node as a row and `z` as a column. -/
theorem Robust.lt_of_exit (hcomp : IsColouring c H) (hL : ∀ u ∈ L, u.length = H)
    (hA : ∀ e, ChainBound c e S L (A e)) (hσ : σ ∈ S) (hz : z ∈ L) (hσz : (!b) :: σ <:+ z)
    {T : Set Node} (hT : T = {s ∈ S | b :: σ <:+ s ∧ c s z = e}) {u : Node} (hu : u ∈ L)
    (hσu : b :: σ <:+ u) {p : ℕ}
    (h : Robust c e {s ∈ T | exit T (!e) u <:+ s} {v ∈ L | exit T (!e) u <:+ v} z M u p) :
    p < A e := by
  obtain ⟨s, v, h0, h1, h2, h3⟩ := h ∅ (by simp) (by simp)
  cases hst : stop T (!e) u with
  | some r =>
    have hr := (stop_eq_some hst).1
    rw [exit_of_some hst] at h1 h2
    rw [hT] at h1 hr
    exact (hA e).succ_le hr.1 hz hr.2.2 (fun i hi => ⟨(h1 i hi).1.1, (h1 i hi).1.2.2⟩)
      (fun j hj => (h2 j hj).1) h3
  | none =>
    rw [exit_of_none hst] at h1
    have h4 : 1 ≤ A e := (hA e).one_le hcomp hL hσ (u := fun b' => if b' = b then u else z)
      fun b' => by
        by_cases hb : b' = b
        · subst hb
          simpa using ⟨hu, hσu⟩
        · obtain rfl : b' = !b := by cases b <;> cases b' <;> simp_all
          simpa using ⟨hz, hσz⟩
    rcases Nat.eq_zero_or_pos p with h5 | h5
    · omega
    · have h6 := (h1 0 h5).2.length_le
      have h7 := ((h3 0 h5).1 0 le_rfl).length_le
      rw [h0, List.length_cons] at h7
      omega

/-- **The second step.** Most leaves are good. Let `T` be the set of all nodes in `S` above `b :: σ`
that have the colour `e` with `z`. We divide the leaves `u` with the same first exit from `T` into
classes, according to the largest length `p` of the robust chains from `u`, a test set that shows
that `p` cannot be larger, and the number of nodes of `T` on the path after the exit. There are few
classes, and so most leaves lie in a class that is not small. Such a class is the set of leaves of
a new position. -/
theorem dens_not_good_le (hcomp : IsColouring c H) (hL : ∀ u ∈ L, u.length = H)
    (hA : ∀ e, ChainBound c e S L (A e)) (hAK : A e ≤ K) (hσ : σ ∈ S) (hz : z ∈ L)
    (hσz : (!b) :: σ <:+ z) (h : ℕ)
    (hR : (H + 2) ^ M * (K * (H + 1)) * 2 ^ 6 ≤ 2 ^ R) :
    dens {u ∈ L | ¬ Good c H A l R M S L σ b e z u} h (b :: σ) ≤ 2 * (1 / 2) ^ (l + 6) := by
  classical
  set T : Set Node := {s ∈ S | b :: σ <:+ s ∧ c s z = e} with hT
  -- for each leaf `u`, we choose the largest length `p` of robust chains and a set `D` of nodes
  -- on the path to `z` that shows that `p` cannot be larger
  have hex : ∀ u, u ∈ L ∧ b :: σ <:+ u → ∃ (p : ℕ) (D : Finset Node), p < A e ∧
      Robust c e {s ∈ T | exit T (!e) u <:+ s} {v ∈ L | exit T (!e) u <:+ v} z M u p ∧
      (∀ r ∈ D, r <:+ z ∧ c r u = !e) ∧ D.card ≤ M ∧
      ¬ ∃ s v : ℕ → Node, v 0 = u ∧ (∀ i < p + 1, s i ∈ {s ∈ T | exit T (!e) u <:+ s}) ∧
        (∀ j ≤ p + 1, v j ∈ {v ∈ L | exit T (!e) u <:+ v} ∧ ∀ r ∈ D, c r (v j) = !e) ∧
        IsChain c e (p + 1) s v := by
    rintro u ⟨hu, hσu⟩
    obtain ⟨p, h1, h2⟩ : ∃ p,
        Robust c e {s ∈ T | exit T (!e) u <:+ s} {v ∈ L | exit T (!e) u <:+ v} z M u p ∧
        ¬ Robust c e {s ∈ T | exit T (!e) u <:+ s} {v ∈ L | exit T (!e) u <:+ v} z M u (p + 1) := by
      by_contra hne
      push Not at hne
      have : ∀ p,
          Robust c e {s ∈ T | exit T (!e) u <:+ s} {v ∈ L | exit T (!e) u <:+ v} z M u p :=
        fun p => Nat.rec (robust_zero ⟨hu, exit_suffix _ _ _⟩) (fun p => hne p) p
      exact lt_irrefl _ ((this (A e)).lt_of_exit hcomp hL hA hσ hz hσz hT hu hσu)
    simp only [Robust, not_forall] at h2
    obtain ⟨D, h3, h4, h5⟩ := h2
    exact ⟨p, D, h1.lt_of_exit hcomp hL hA hσ hz hσz hT hu hσu, h1, h3, h4, h5⟩
  choose! p D hp using hex
  have hexit : ∀ u, b :: σ <:+ u → b :: σ <:+ exit T (!e) u := fun u hσu => by
    cases hst : stop T (!e) u with
    | some r =>
      rw [exit_of_some hst]
      exact (stop_eq_some hst).1.2.1.trans (List.suffix_cons _ _)
    | none => rwa [exit_of_none hst]
  -- the type of a leaf, and the class of the leaves above the same exit with the same type
  set κ : Node → Finset Node × ℕ × ℕ := fun u =>
    (D u, p u, visits {s ∈ T | exit T (!e) u <:+ s} u) with hκ
  set C : Node → Set Node := fun u => {v ∈ L | exit T (!e) u <:+ v ∧ κ v = κ u} with hC
  have good : ∀ u ∈ L, b :: σ <:+ u → visits {s ∈ T | stop T (!e) s = none} u ≤ 4 * l + 28 →
      (1 / 2) ^ (l + R) ≤ dens (C u) (H - (exit T (!e) u).length) (exit T (!e) u) →
      Good c H A l R M S L σ b e z u := by
    intro u hu hσu h1 h2
    obtain ⟨h3, h4, h5, h6, h7⟩ := hp u ⟨hu, hσu⟩
    have hsame : ∀ v ∈ C u, exit T (!e) v = exit T (!e) u := fun v hv =>
      exit_eq hv.2.1 (by rw [hL v hv.1, hL u hu])
    refine ⟨p u, visits {s ∈ T | exit T (!e) u <:+ s} u, h3, h4.mono (fun s hs => hs.1)
      (fun v hv => ⟨hv.1, (hexit u hσu).trans hv.2⟩), ⟨_, _, {s ∈ T | exit T (!e) u <:+ s}, C u,
      ?_, fun s hs => hs.2, fun v hv => ⟨hv.2.1, hL v hv.1⟩, h2, fun v hv => ?_, fun e' => ?_⟩, ?_⟩
    · have := (exit_suffix T (!e) u).length_le
      rw [hL u hu] at this
      omega
    · have := congrArg (fun x => x.2.2) hv.2.2
      simp only [hκ, hsame v hv] at this
      exact this.ge
    · by_cases he : e' = e
      · subst he
        rw [Function.update_self]
        intro m s v hs hv hc
        by_contra hm
        push Not at hm
        have hpD : ∀ j ≤ m, p (v j) = p u ∧ D (v j) = D u := fun j hj =>
          ⟨congrArg (fun x => x.2.1) (hv j hj).2.2, congrArg (fun x => x.1) (hv j hj).2.2⟩
        have hσv : ∀ j ≤ m, b :: σ <:+ v j := fun j hj => (hexit u hσu).trans (hv j hj).2.1
        have h0 := Nat.zero_le m
        obtain ⟨-, -, -, -, h8⟩ := hp (v 0) ⟨(hv 0 h0).1, hσv 0 h0⟩
        rw [hsame _ (hv 0 h0), (hpD 0 h0).1, (hpD 0 h0).2] at h8
        refine h8 ⟨s, v, rfl, fun i hi => hs i (by omega), fun j hj => ?_, hc.of_le hm⟩
        have hj' : j ≤ m := hj.trans hm
        refine ⟨⟨(hv j hj').1, (hv j hj').2.1⟩, fun r hr => ?_⟩
        rw [← (hpD j hj').2] at hr
        exact ((hp (v j) ⟨(hv j hj').1, hσv j hj'⟩).2.2.1 r hr).2
      · rw [Function.update_of_ne he]
        exact (hA e').mono (fun s hs => hs.1.1) (fun v hv => hv.1) le_rfl
    · have := visits_eq_exit T (!e) u
      rw [← hT]
      omega
  -- the leaves with many nodes of `T` before the exit
  have badA : dens {u | 4 * l + 29 ≤ visits {s ∈ T | stop T (!e) s = none} u} h (b :: σ) ≤
      (1 / 2) ^ (l + 6) := by
    by_contra hne
    have := le_of_errors_le (η := 1 / 2) (by norm_num) le_rfl
      (S := {s ∈ T | stop T (!e) s = none}) (g := fun _ => !!e) (n := 4 * l + 29) (d := 1)
      (fun s hs => hs.1.2.1) (le_of_not_ge hne) (fun u hu _ _ => hu)
      (fun u _ _ _ => errors_const_le_one T (!e) u)
    push_cast at this
    linarith
  -- the leaves in small classes
  set Bad : Set Node := {u ∈ L | b :: σ <:+ u ∧
    dens (C u) (H - (exit T (!e) u).length) (exit T (!e) u) < (1 / 2) ^ (l + R)} with hBad
  have badB : dens Bad h (b :: σ) ≤ (1 / 2) ^ (l + 6) := by
    refine dens_le_of_cover (by positivity) fun u hu hσu hlen => ?_
    have hwl := (exit_suffix T (!e) u).length_le
    rw [hL u hu.1] at hwl hlen
    refine ⟨H - (exit T (!e) u).length, exit T (!e) u, hexit u hσu, exit_suffix _ _ _, by omega, ?_⟩
    have hev : ∀ v ∈ L, exit T (!e) u <:+ v → exit T (!e) v = exit T (!e) u := fun v hv hwv =>
      exit_eq hwv (by rw [hL v hv, hL u hu.1])
    refine (dens_le_card_mul (A := Bad) (B := L) κ
      (small z.tails.toFinset M ×ˢ Finset.range K ×ˢ Finset.range (H + 1))
      (τ := (1 / 2) ^ (l + R)) (by positivity) (fun v hv _ _ => hv.1) (fun v hv _ _ => ?_)
      (fun v hv hwv _ => ?_)).trans ?_
    · obtain ⟨h3, -, h5, h6, -⟩ := hp v ⟨hv.1, hv.2.1⟩
      refine Finset.mem_product.2 ⟨mem_small.2 ⟨fun r hr => ?_, h6⟩, Finset.mem_product.2
        ⟨Finset.mem_range.2 (h3.trans_le hAK), Finset.mem_range.2 (Nat.lt_succ_of_le ?_)⟩⟩
      · simpa using (h5 r hr).1
      · exact (visits_le_length _ _).trans (hL v hv.1).le
    · have h3 := hv.2.2
      rw [hev v hv.1 hwv] at h3
      refine le_trans (dens_mono (B := C v) fun v' hv' hwv' _ => ⟨hv'.1, ?_, hv'.2⟩) h3.le
      rwa [hev v hv.1 hwv]
    · have h3 : (small z.tails.toFinset M ×ˢ Finset.range K ×ˢ Finset.range (H + 1)).card ≤
          (H + 2) ^ M * (K * (H + 1)) := by
        rw [Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_range]
        refine Nat.mul_le_mul_right _ ((card_small_le _ _).trans (Nat.pow_le_pow_left ?_ _))
        have := List.toFinset_card_le z.tails
        rw [List.length_tails, hL z hz] at this
        omega
      have h4 : ((small z.tails.toFinset M ×ˢ Finset.range K ×ˢ Finset.range (H + 1)).card : ℝ) *
          2 ^ 6 ≤ 2 ^ R := by exact_mod_cast (Nat.mul_le_mul_right _ h3).trans hR
      have h5 : (0 : ℝ) < (1 / 2) ^ l := by positivity
      have h6 : (2 : ℝ) ^ R * (1 / 2) ^ R = 1 := by rw [← mul_pow]; norm_num
      have h7 : (0 : ℝ) ≤ (1 / 2) ^ R := by positivity
      have h8 := mul_le_mul_of_nonneg_right h4 h7
      rw [h6] at h8
      rw [pow_add, pow_add]
      nlinarith
  calc dens {u ∈ L | ¬ Good c H A l R M S L σ b e z u} h (b :: σ)
      ≤ dens ({u | 4 * l + 29 ≤ visits {s ∈ T | stop T (!e) s = none} u} ∪ Bad) h (b :: σ) :=
        dens_mono fun u hu hσu _ => by
          by_contra hne
          refine hu.2 (good u hu.1 hσu ?_ ?_)
          · by_contra h1
            exact hne (Or.inl (show 4 * l + 29 ≤ _ by omega))
          · by_contra h1
            exact hne (Or.inr ⟨hu.1, hσu, not_le.1 h1⟩)
    _ ≤ (1 / 2) ^ (l + 6) + (1 / 2) ^ (l + 6) :=
        (dens_union_le _ _ _ _).trans (add_le_add badA badB)
    _ = 2 * (1 / 2) ^ (l + 6) := by ring

end Good

/-- The bounds for the lengths of the chains may be increased. -/
theorem HasPosition.mono {A A' : Bool → ℕ} {l n : ℕ} (h : HasPosition c H A l n)
    (hA : ∀ e, A e ≤ A' e) : HasPosition c H A' l n := by
  obtain ⟨h, w, S, L, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h, w, S, L, h1, h2, h3, h4, h5, fun e => (h6 e).mono subset_rfl subset_rfl (hA e)⟩

/-- **Splitting.** Suppose that all mixed ladders have length at most `K`, and consider a
position with bounds `A e ≤ K` for the length of the chains, where `A true + A false > K`. Then
either `n ≤ 2 l`, or there are two positions, in which `A true` is replaced by `P true < A true`
and `A false` by `P false < A false`, such that `P true + P false = K - 1`. Apart from an error that
does not depend on `n`, the sum of the two new values of `n` is at least the old one. -/
theorem HasPosition.split (hcomp : IsColouring c H) (hK : MixedLadderBound c H K) {A : Bool → ℕ}
    {l n R M t : ℕ} (hA : ∀ e, A e ≤ K) (hAK : K < A true + A false) (ht : (H + 2) ^ K < 2 ^ t)
    (hM : t * K ≤ M) (hR : (H + 2) ^ M * (K * (H + 1)) * 2 ^ 6 ≤ 2 ^ R)
    (h : HasPosition c H A l n) :
    n ≤ 2 * l ∨ ∃ P n' : Bool → ℕ, (∀ e, P e < A e) ∧ P true + P false + 1 = K ∧
      (∀ e, HasPosition c H (Function.update A e (P e)) (l + R) (n' e)) ∧
      n ≤ n' true + n' false + (10 * l + 57) := by
  obtain ⟨h, w, S, L, hC⟩ := h
  have hL : ∀ u ∈ L, u.length = H := fun u hu => (hC.leaf u hu).2
  have hw : visits S w = 0 := visits_eq_zero_of_suffix hC.row
  rcases exists_split (S := S) (L := L) (τ := (1 / 2) ^ l) (by positivity) h w
    (by rw [hw, pow_zero, one_mul]; exact hC.dens) with
    ⟨u, hu, -, -, h1⟩ | ⟨σ, hσ, h', -, -, hd, h1⟩
  · exact Or.inl ((hC.count u hu).trans (le_two_mul_of_pow_le h1))
  right
  have hpos : (0 : ℝ) < (1 / 2) ^ l := by positivity
  have h6 : (1 / 2 : ℝ) ^ (l + 6) = (1 / 2) ^ l / 64 := by rw [pow_add]; ring
  -- the choice of one leaf above each child of `σ`
  obtain ⟨u, hu⟩ := exists_pair (L := fun b => {u ∈ L | b :: σ <:+ u})
    (B := fun b z => {u ∈ L | ¬ Good c H A l R M S L σ b true z u} ∪
      {u ∈ L | ¬ Good c H A l R M S L σ b false z u}) (h := h') (w := fun b => b :: σ)
    (ε := 4 * (1 / 2) ^ (l + 6)) (by positivity)
    (fun b z hz => by
      have h2 := fun e =>
        dens_not_good_le (e := e) (l := l) hcomp hL hC.chain (hA e) hσ hz.1 hz.2 h' hR
      have h3 := h2 true
      have h4 := h2 false
      refine (dens_union_le _ _ _ _).trans ?_
      linarith)
    (fun b => by
      have h2 : dens L h' (b :: σ) ≤ dens {u ∈ L | b :: σ <:+ u} h' (b :: σ) :=
        dens_mono fun u hu hσu _ => ⟨hu, hσu⟩
      have h3 := hd b
      linarith)
  have hgood : ∀ b e, Good c H A l R M S L σ b e (u (!b)) (u b) := fun b e => by
    by_contra hne
    refine (hu b).2 ?_
    cases e
    · exact Or.inr ⟨(hu b).1.1, hne⟩
    · exact Or.inl ⟨(hu b).1.1, hne⟩
  choose p n' hp hrob hcfg hvis using hgood
  -- the chains on the two sides fit together
  have key : ∀ β : Bool → Bool, (∀ e, β (!e) = !β e) → ∀ x ≤ 1, (x = 1 → ∀ e, β e = !e) →
      p (β true) true + p (β false) false + x ≤ K := by
    intro β hβ x hx hx'
    obtain ⟨s, v, hsv⟩ := exists_cross (c := c) (H := H) (K := K) (M := M) (t := t)
      (S := fun e => {s ∈ S | β e :: σ <:+ s ∧ c s (u (!β e)) = e})
      (L := fun e => {v ∈ L | β e :: σ <:+ v}) (u := fun e => u (β e)) (p := fun e => p (β e) e)
      (fun e => by simpa only [hβ] using hrob (β e) e)
      (fun e r hr => by simpa only [hβ] using hr.2.2)
      (fun e => (hp (β e) e).le.trans (hA e)) (fun e => hL _ (hu (β e)).1.1) ht hM
    exact hK.add_le hcomp (p := fun e => p (β e) e) (fun e j hj => hL _ ((hsv e).1 j hj).1)
      (fun e => (hsv e).2.1) (fun e => (hsv e).2.2) hx (σ := σ)
      (fun h e j hj => hx' h e ▸ ((hsv e).1 j hj).2)
  have key0 := key id (fun _ => rfl) 0 zero_le_one (fun h => absurd h zero_ne_one)
  have key1 := key not (fun _ => rfl) 1 le_rfl (fun _ _ => rfl)
  simp only [id, Bool.not_true, Bool.not_false] at key0 key1
  obtain ⟨b, hb⟩ : ∃ b, p b true + p b false + 1 ≤ K := by
    by_contra hne
    push Not at hne
    have := hne true
    have := hne false
    omega
  have hp1 := hp b true
  have hp0 := hp b false
  obtain ⟨P1, P0, h2, h3, h4, h5, h7⟩ : ∃ P1 P0, p b true ≤ P1 ∧ P1 < A true ∧ p b false ≤ P0 ∧
      P0 < A false ∧ P1 + P0 + 1 = K :=
    ⟨max (p b true) (K - A false), K - 1 - max (p b true) (K - A false), by omega, by omega,
      by omega, by omega, by omega⟩
  refine ⟨fun e => bif e then P1 else P0, n' b, ?_, h7, fun e => (hcfg b e).mono fun e' => ?_, ?_⟩
  · rintro (_ | _)
    exacts [h5, h3]
  · by_cases he : e' = e
    · subst he
      rw [Function.update_self, Function.update_self]
      cases e'
      exacts [h4, h2]
    · rw [Function.update_of_ne he, Function.update_of_ne he]
  · have h8 := hC.count _ (hu b).1.1
    have h9 := le_two_mul_of_pow_le h1
    rw [visits_eq_add hσ (hu b).1.2,
      visits_split {r ∈ S | b :: σ <:+ r} fun s => c s (u (!b))] at h8
    have h10 : ∀ e, {s ∈ {r ∈ S | b :: σ <:+ r} | c s (u (!b)) = e} ⊆
        {s ∈ S | b :: σ <:+ s ∧ c s (u (!b)) = e} := fun e s hs => ⟨hs.1.1, hs.1.2, hs.2⟩
    have h11 := (visits_mono (h10 true) (u b)).trans (hvis b true)
    have h12 := (visits_mono (h10 false) (u b)).trans (hvis b false)
    omega

end P0144
