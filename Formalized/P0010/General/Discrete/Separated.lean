module

public import Formalized.P0010.General.Discrete.Sequence
import Mathlib.Data.Fintype.Lattice

/-!
# Separated tuples of members of a sequence of consecutive elements

Let `e 0, e 1, …` be a sequence of consecutive elements of an o-minimal structure `U`
(`P0010.IsConsecutive`). We show that a definable relation between `m` elements of `U` has a
constant truth value for all tuples `(e (x 1), …, e (x m))` such that the numbers `x 1 < … < x m`
and the differences between them are sufficiently large (`P0010.Separated`,
`P0010.IsConsecutive.exists_separated`). So these tuples play the role of the realizations of a
complete type; but all tuples are in the given structure `U`, and no saturated extension of `U` is
needed.

The proof has two steps. First, if a definable relation contains tuples with arbitrarily large
indices, then for suitable numbers `d 1, …, d m` it contains `(e (n + d 1), …, e (n + d m))` for
almost all `n` (`P0010.IsConsecutive.exists_shift`). It follows that the truth value of a definable
relation does not change if all indices are large and are increased by one
(`P0010.IsConsecutive.exists_forall_succ_iff`). By this invariance the first index can be made
constant, and the statement follows by induction on `m`.
-/

@[expose] public section

open Set Filter FirstOrder FirstOrder.Language

universe u v w w'

namespace P0010

variable {L : Language.{u, v}} {U : Type w} [L.Structure U]

/-- A definable relation such that for every `x` there is at most one `y` is contained in the graph
of a definable function. -/
theorem exists_definableOver_eq {X : Type*} [PlotSpace L U X] {Y : Type w'} [PlotSpace L U Y]
    [IsSort L U Y] [Nonempty Y] {P : X → Y → Prop}
    (hP : L.DefinableOver (univ : Set U) fun p : X × Y => P p.1 p.2)
    (hu : ∀ x y y', P x y → P x y' → y = y') :
    ∃ c : X → Y, L.DefinableOver (univ : Set U) c ∧ ∀ x y, P x y → c x = y := by
  classical
  let c : X → Y := fun x => if h : ∃ y, P x y then h.choose else Classical.arbitrary Y
  have hc (x : X) (y : Y) (h : P x y) : c x = y := by
    have h₁ : ∃ y, P x y := ⟨y, h⟩
    have h₂ : c x = h₁.choose := dite_eq_left h₁
    exact h₂.trans (hu x _ _ h₁.choose_spec h)
  refine ⟨c, ?_, hc⟩
  have h : L.DefinableOver (univ : Set U) fun p : X × Y =>
      P p.1 p.2 ∨ (¬ ∃ y, P p.1 y) ∧ Classical.arbitrary Y = p.2 :=
    .or hP (.and (.not (.exists_sort (P := fun (p : X × Y) y => P p.1 y)
      (hP.comp (.prodMk (.comp .fst .fst) .snd)))) (.eq_sort (.const_sort _) .snd))
  refine .of_graph_sort ((congrArg _ (funext fun p => propext ?_)).mp h)
  by_cases hp : ∃ y, P p.1 y
  · obtain ⟨y, hy⟩ := hp
    rw [hc _ _ hy]
    constructor
    · rintro (h | ⟨h, -⟩)
      · exact hu _ _ _ hy h
      · exact (h ⟨y, hy⟩).elim
    · rintro rfl
      exact .inl hy
  · have h₁ : c p.1 = Classical.arbitrary Y := dite_eq_right hp
    rw [h₁]
    constructor
    · rintro (h | ⟨-, h⟩)
      · exact (hp ⟨_, h⟩).elim
      · exact h
    · exact fun h => .inr ⟨hp, h⟩

/-- The iterates of a definable function are definable. -/
theorem definableOver_iterate {f : U → U} (hf : L.DefinableOver (univ : Set U) f) (k : ℕ) :
    L.DefinableOver (univ : Set U) f^[k] := by
  induction k with
  | zero => exact .id
  | succ k ih =>
    rw [Function.iterate_succ']
    exact hf.comp ih

variable [LinearOrder U] [L.IsOrdered] [L.OrderedStructure U] {R : U → U → Prop} {e : ℕ → U}

omit [L.Structure U] in
/-- Two directions are equal or opposite. -/
theorem IsDirection.eq_or_eq_swap {Q : U → U → Prop} (hQ : IsDirection Q) (hR : IsDirection R) :
    Q = R ∨ Q = fun a b => R b a := by
  rcases hQ with rfl | rfl <;> rcases hR with rfl | rfl
  · exact .inl rfl
  · exact .inr rfl
  · exact .inr rfl
  · exact .inl rfl

variable [L.IsOMinimal U]

/-- Suppose that the definable relation `W` contains tuples of members of the sequence with
arbitrarily large indices. Then there are numbers `d i` such that `W` contains the tuple
`(e (n + d i))_i` for almost all `n`. -/
theorem IsConsecutive.exists_shift (he : IsConsecutive R e) {m : ℕ} {W : Set (Fin m → U)}
    (hW : L.IsDefinableSetOver (univ : Set U) W)
    (h : ∀ N : ℕ, ∃ x : Fin m → ℕ, (∀ i, N ≤ x i) ∧ (fun i => e (x i)) ∈ W) :
    ∃ d : Fin m → ℕ, ∀ᶠ n in atTop, (fun i => e (n + d i)) ∈ W := by
  have hR := he.isDirection
  rcases m.eq_zero_or_pos with rfl | hm
  · obtain ⟨x, -, hx⟩ := h 0
    refine ⟨x, .of_forall fun n => ?_⟩
    rwa [show (fun i => e (n + x i)) = fun i => e (x i) from funext fun i => i.elim0]
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  -- a position such that the least index is often at this position
  obtain ⟨j, hj⟩ : ∃ j : Fin m, ∀ N, ∃ x : Fin m → ℕ, N ≤ x j ∧ (∀ i, x j ≤ x i) ∧
      (fun i => e (x i)) ∈ W := by
    by_contra! hcon
    choose N hN using hcon
    obtain ⟨x, hx, hxW⟩ := h (Finset.univ.sup N)
    obtain ⟨j, hj⟩ := Finite.exists_min x
    exact hN j x ((Finset.le_sup (Finset.mem_univ j)).trans (hx j)) hj hxW
  -- the upper bounds of the tuples in `W` whose first entry is `u`, and the least upper bound
  let V : U → U → Prop := fun u v => ∃ y : Fin m → U, y ∈ W ∧ y j = u ∧
    ∀ i, ¬ R (y i) u ∧ ¬ R v (y i)
  have hV : L.DefinableOver (univ : Set U) fun p : U × U => V p.1 p.2 := by
    refine .exists_tuple (P := fun (p : U × U) y => y ∈ W ∧ y j = p.1 ∧
      ∀ i, ¬ R (y i) p.1 ∧ ¬ R p.2 (y i)) (.and (DefinableOver.comp hW .snd)
        (.and (.eq ((DefinableOver.apply j).comp .snd) (.comp .fst .fst))
          (.forall_finite fun i => ?_)))
    exact .and (.not (hR.definable ((DefinableOver.apply i).comp .snd) (.comp .fst .fst)))
      (.not (hR.definable (.comp .snd .fst) ((DefinableOver.apply i).comp .snd)))
  let Z : U → U → Prop := fun u v => V u v ∧ ∀ v', V u v' → ¬ R v' v
  have hZ : L.DefinableOver (univ : Set U) fun p : U × U => Z p.1 p.2 :=
    .and hV (.forall_elem (P := fun (p : U × U) v' => V p.1 v' → ¬ R v' p.2)
      (.imp (hV.comp (.prodMk (.comp .fst .fst) .snd))
        (.not (hR.definable .snd (.comp .snd .fst)))))
  have hZu (u v v' : U) (hv : Z u v) (hv' : Z u v') : v = v' := by
    rcases hR.trichotomy v v' with h | h | h
    · exact (hv'.2 v hv.1 h).elim
    · exact h
    · exact (hv.2 v' hv'.1 h).elim
  have : Nonempty U := ⟨e 0⟩
  obtain ⟨ζ, hζ, hζ'⟩ := exists_definableOver_eq hZ hZu
  have hVle (n k : ℕ) (hV : V (e n) (e k)) : n ≤ k := by
    obtain ⟨y, -, hy, hy'⟩ := hV
    have h₁ := (hy' j).2
    rw [hy, he.rel_iff] at h₁
    exact not_lt.1 h₁
  -- an upper bound in the sequence gives a least upper bound in the sequence
  have hleast (n k : ℕ) (hk : V (e n) (e k)) : ∃ k', Z (e n) (e k') ∧ n ≤ k' := by
    classical
    have h₁ : ∃ k, V (e n) (e k) := ⟨k, hk⟩
    refine ⟨Nat.find h₁, ⟨Nat.find_spec h₁, fun v' hv' hR' => ?_⟩, hVle _ _ (Nat.find_spec h₁)⟩
    have h₂ : ¬ R v' (e n) := by
      obtain ⟨y, -, hy, hy'⟩ := hv'
      have h₃ := (hy' j).2
      rwa [hy] at h₃
    obtain ⟨l, -, -, rfl⟩ := he.exists_eq h₂ fun h₃ => hR.irrefl _ (hR.trans hR' h₃)
    exact Nat.find_min h₁ (he.rel_iff.1 hR') hv'
  have hoften (N : ℕ) : ∃ n k, N ≤ n ∧ n ≤ k ∧ Z (e n) (e k) := by
    obtain ⟨x, hx, hx', hxW⟩ := hj N
    have h₁ : V (e (x j)) (e (Finset.univ.sup x)) := by
      refine ⟨_, hxW, rfl, fun i => ⟨fun h => ?_, fun h => ?_⟩⟩
      · exact absurd (he.rel_iff.1 h) (not_lt.2 (hx' i))
      · exact absurd (he.rel_iff.1 h) (not_lt.2 (Finset.le_sup (Finset.mem_univ i)))
    obtain ⟨k, hk, hk'⟩ := hleast _ _ h₁
    exact ⟨x j, k, hx, hk', hk⟩
  have hex : ∀ᶠ n in atTop, ∃ v, Z (e n) v := by
    have h₁ : L.IsDefinableSetOver (univ : Set U) {u | ∃ v, Z u v} := .exists_elem hZ
    refine (he.eventually_mem_or h₁).resolve_right fun h₂ => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1 h₂
    obtain ⟨n, k, hn, -, hk⟩ := hoften N
    exact hN n hn ⟨_, hk⟩
  -- the least upper bound increases by at most one step
  have hstep : ∀ᶠ n in atTop, ∀ k, 1 ≤ k → ζ (e n) = e k → ∃ k', ζ (e (n + 1)) = e k' ∧
      k' ≤ k + 1 := by
    rcases he.eventually_eq_or_covers hζ with h₁ | ⟨Q, hQ, h₁⟩
    · exact h₁.mono fun n hn k _ hk => ⟨k, hn.trans hk, by omega⟩
    · refine h₁.mono fun n hn k hk₁ hk => ?_
      rw [hk] at hn
      rcases hQ.eq_or_eq_swap hR with rfl | rfl
      · exact ⟨k + 1, hR.unique_right hn ⟨he.rel k, he.not_between k⟩, le_rfl⟩
      · obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
        exact ⟨k, hR.unique_left ⟨hn.1, fun c hc hc' => hn.2 c hc' hc⟩
          ⟨he.rel k, he.not_between k⟩, by omega⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hex.and hstep)
  obtain ⟨n₁, k₁, hn₁, hnk₁, hZ₁⟩ := hoften (N + 1)
  have hbound (t : ℕ) : ∃ k, ζ (e (n₁ + t)) = e k ∧ n₁ + t ≤ k ∧ k ≤ k₁ + t := by
    induction t with
    | zero => exact ⟨k₁, hζ' _ _ hZ₁, hnk₁, le_rfl⟩
    | succ t ih =>
      obtain ⟨k, hk, hk', hk''⟩ := ih
      obtain ⟨k', h₁, h₂⟩ := (hN (n₁ + t) (by omega)).2 k (by omega) hk
      refine ⟨k', h₁, ?_, by omega⟩
      obtain ⟨v, hv⟩ := (hN (n₁ + (t + 1)) (by omega)).1
      have h₃ : v = e k' := (hζ' _ _ hv).symm.trans h₁
      exact hVle _ _ (h₃ ▸ hv.1)
  obtain ⟨δ, rfl⟩ : ∃ δ, k₁ = n₁ + δ := ⟨k₁ - n₁, by omega⟩
  have hfin (n : ℕ) (hn : n₁ ≤ n) : ∃ d : Fin m → Fin (δ + 1), (fun i => e (n + d i)) ∈ W := by
    obtain ⟨t, rfl⟩ : ∃ t, n = n₁ + t := ⟨n - n₁, by omega⟩
    obtain ⟨k, hk, -, hk'⟩ := hbound t
    obtain ⟨v, hv⟩ := (hN (n₁ + t) (by omega)).1
    have h₃ : v = e k := (hζ' _ _ hv).symm.trans hk
    obtain ⟨y, hyW, -, hy⟩ := (h₃ ▸ hv.1 : V (e (n₁ + t)) (e k))
    choose l hl hl' hl'' using fun i => he.exists_eq (hy i).1 (hy i).2
    refine ⟨fun i => ⟨l i - (n₁ + t), by have := hl i; have := hl' i; omega⟩, ?_⟩
    have h₄ : (fun i => e (n₁ + t + (l i - (n₁ + t)))) = y := funext fun i => by
      rw [hl'' i, Nat.add_sub_cancel' (hl i)]
    exact h₄ ▸ hyW
  by_contra hcon
  have hnot (d : Fin m → ℕ) : ∀ᶠ n in atTop, (fun i => e (n + d i)) ∉ W := by
    have h₁ : L.IsDefinableSetOver (univ : Set U) {u | (fun i => (next R)^[d i] u) ∈ W} :=
      DefinableOver.comp hW (g := fun u i => (next R)^[d i] u)
        (.pi fun i => definableOver_iterate hR.definableOver_next (d i))
    have h₂ (n : ℕ) : e n ∈ {u | (fun i => (next R)^[d i] u) ∈ W} ↔
        (fun i => e (n + d i)) ∈ W := by
      simp only [mem_ofPred_eq, he.next_iterate]
    simpa only [h₂] using (he.eventually_mem_or h₁).resolve_left fun h₃ =>
      hcon ⟨d, h₃.mono fun n hn => (h₂ n).1 hn⟩
  have hall : ∀ᶠ n in atTop, ∀ d : Fin m → Fin (δ + 1), (fun i => e (n + d i)) ∉ W :=
    eventually_all.2 fun d => hnot fun i => d i
  obtain ⟨N', hN'⟩ := eventually_atTop.1 hall
  obtain ⟨d, hd⟩ := hfin (max n₁ N') (le_max_left _ _)
  exact hN' _ (le_max_right _ _) d hd

/-- The truth value of a definable relation for a tuple of members of the sequence does not change
if the indices are large and all indices are increased by one. -/
theorem IsConsecutive.exists_forall_succ_iff (he : IsConsecutive R e) {m : ℕ}
    {S : Set (Fin m → U)} (hS : L.IsDefinableSetOver (univ : Set U) S) :
    ∃ N : ℕ, ∀ x : Fin m → ℕ, (∀ i, N ≤ x i) →
      ((fun i => e (x i)) ∈ S ↔ (fun i => e (x i + 1)) ∈ S) := by
  have hnext := he.isDirection.definableOver_next (L := L)
  by_contra! hcon
  have hW : L.IsDefinableSetOver (univ : Set U) {y | ¬ (y ∈ S ↔ (fun i => next R (y i)) ∈ S)} :=
    .not (.iff hS (DefinableOver.comp hS (.pi fun i => hnext.comp (.apply i))))
  have hmem (x : Fin m → ℕ) : (fun i => e (x i)) ∈ {y | ¬ (y ∈ S ↔ (fun i => next R (y i)) ∈ S)} ↔
      ¬ ((fun i => e (x i)) ∈ S ↔ (fun i => e (x i + 1)) ∈ S) := by
    simp only [mem_ofPred_eq, he.next_apply]
  obtain ⟨d, hd⟩ := he.exists_shift hW fun N => by
    obtain ⟨x, hx, hx'⟩ := hcon N
    refine ⟨x, hx, (hmem x).2 fun h => ?_⟩
    rcases hx' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact h₂ (h.1 h₁)
    · exact h₁ (h.2 h₂)
  have h₁ : L.IsDefinableSetOver (univ : Set U) {u | (fun i => (next R)^[d i] u) ∈ S} :=
    DefinableOver.comp hS (g := fun u i => (next R)^[d i] u)
      (.pi fun i => definableOver_iterate hnext (d i))
  have h₂ (n : ℕ) : e n ∈ {u | (fun i => (next R)^[d i] u) ∈ S} ↔
      (fun i => e (n + d i)) ∈ S := by
    simp only [mem_ofPred_eq, he.next_iterate]
  have hd' : ∀ᶠ n in atTop, ¬ ((fun i => e (n + d i)) ∈ S ↔ (fun i => e (n + 1 + d i)) ∈ S) := by
    refine hd.mono fun n hn => ?_
    have h₃ := (hmem fun i => n + d i).1 hn
    rwa [show (fun i => e (n + d i + 1)) = fun i => e (n + 1 + d i) from
      funext fun i => congrArg e (by omega)] at h₃
  rcases he.eventually_mem_or h₁ with h₃ | h₃
  · obtain ⟨N, hN⟩ := eventually_atTop.1 (h₃.and hd')
    exact (hN N le_rfl).2 ⟨fun _ => (h₂ _).1 (hN (N + 1) (by omega)).1,
      fun _ => (h₂ _).1 (hN N le_rfl).1⟩
  · obtain ⟨N, hN⟩ := eventually_atTop.1 (h₃.and hd')
    exact (hN N le_rfl).2 ⟨fun h => ((hN N le_rfl).1 ((h₂ _).2 h)).elim,
      fun h => ((hN (N + 1) (by omega)).1 ((h₂ _).2 h)).elim⟩

/-- The numbers `x 0, x 1, …` are at least `D`, and every number is larger by at least `D` than all
numbers before it. -/
def Separated (D : ℕ) {m : ℕ} (x : Fin m → ℕ) : Prop :=
  (∀ i, D ≤ x i) ∧ ∀ i j, i < j → x i + D ≤ x j

theorem Separated.mono {D D' : ℕ} (h : D ≤ D') {m : ℕ} {x : Fin m → ℕ} (hx : Separated D' x) :
    Separated D x :=
  ⟨fun i => h.trans (hx.1 i), fun i j hij => by have := hx.2 i j hij; omega⟩

/-- **Definable relations between members of the sequence.** The truth value of a definable relation
is the same for all tuples of members of the sequence whose indices are sufficiently separated. -/
theorem IsConsecutive.exists_separated (he : IsConsecutive R e) {m : ℕ} {S : Set (Fin m → U)}
    (hS : L.IsDefinableSetOver (univ : Set U) S) :
    ∃ D : ℕ, (∀ x, Separated D x → (fun i => e (x i)) ∈ S) ∨
      ∀ x, Separated D x → (fun i => e (x i)) ∉ S := by
  induction m with
  | zero =>
    refine ⟨0, ?_⟩
    by_cases h : ∃ y, y ∈ S
    · obtain ⟨y, hy⟩ := h
      exact .inl fun x _ => by rwa [Subsingleton.elim (fun i => e (x i)) y]
    · exact .inr fun x _ hx => h ⟨_, hx⟩
  | succ m ih =>
    obtain ⟨N, hN⟩ := he.exists_forall_succ_iff hS
    have hN' (t : ℕ) (x : Fin (m + 1) → ℕ) (hx : ∀ i, N ≤ x i) :
        (fun i => e (x i)) ∈ S ↔ (fun i => e (x i + t)) ∈ S := by
      induction t with
      | zero => rfl
      | succ t ih' => exact ih'.trans (hN _ fun i => by have := hx i; omega)
    -- the first index can be made equal to `N`
    have hS' : L.IsDefinableSetOver (univ : Set U) {y : Fin m → U | Matrix.vecCons (e N) y ∈ S} :=
      DefinableOver.comp hS (g := fun y : Fin m → U => Matrix.vecCons (e N) y)
        (.vecCons (.const_sort _) .id)
    obtain ⟨D', hD'⟩ := ih hS'
    have hred (x : Fin (m + 1) → ℕ) (hx : Separated (max D' N) x) :
        ∃ x' : Fin m → ℕ, Separated D' x' ∧ ((fun i => e (x i)) ∈ S ↔
          (fun i => e (x' i)) ∈ {y : Fin m → U | Matrix.vecCons (e N) y ∈ S}) := by
      have h₀ : N ≤ x 0 := (le_max_right _ _).trans (hx.1 0)
      have h₁ (i : Fin m) : x 0 + max D' N ≤ x i.succ := hx.2 0 i.succ (Fin.succ_pos i)
      refine ⟨fun i => x i.succ - (x 0 - N), ⟨fun i => ?_, fun i j hij => ?_⟩, ?_⟩
      · have := h₁ i
        have := le_max_left D' N
        change D' ≤ x i.succ - (x 0 - N)
        omega
      · change x i.succ - (x 0 - N) + D' ≤ x j.succ - (x 0 - N)
        have := h₁ i
        have := hx.2 i.succ j.succ (Fin.succ_lt_succ_iff.2 hij)
        have := le_max_left D' N
        omega
      · have h₂ : ∀ i, N ≤ x i - (x 0 - N) := by
          refine Fin.cases (by omega) fun i => ?_
          have := h₁ i
          omega
        have h₃ : (fun i => e (x i - (x 0 - N) + (x 0 - N))) = fun i => e (x i) := by
          refine funext (Fin.cases ?_ fun i => ?_)
          · exact congrArg e (by omega)
          · exact congrArg e (by have := h₁ i; omega)
        have h₄ : Matrix.vecCons (e N) (fun i => e (x i.succ - (x 0 - N))) =
            fun i => e (x i - (x 0 - N)) := by
          refine funext (Fin.cases ?_ fun i => ?_)
          · exact congrArg e (by omega)
          · rfl
        change _ ↔ Matrix.vecCons (e N) (fun i => e (x i.succ - (x 0 - N))) ∈ S
        rw [h₄, hN' (x 0 - N) _ h₂, h₃]
    refine ⟨max D' N, hD'.imp (fun h x hx => ?_) fun h x hx => ?_⟩
    · obtain ⟨x', hx', h'⟩ := hred x hx
      exact h'.2 (h x' hx')
    · obtain ⟨x', hx', h'⟩ := hred x hx
      exact fun h'' => h x' hx' (h'.1 h'')

/-- Two tuples of numbers `x` and `x'` with `x 0 ≪ x' 0 ≪ x 1 ≪ x' 1 ≪ …`. -/
def Interleaved (D : ℕ) {m : ℕ} (x x' : Fin m → ℕ) : Prop :=
  (∀ i, D ≤ x i ∧ x i + D ≤ x' i) ∧ ∀ i j, i < j → x' i + D ≤ x j

/-- The truth value of a definable relation between two tuples is the same for all pairs of tuples
`(x, x')` with `x 0 ≪ x' 0 ≪ x 1 ≪ x' 1 ≪ …`. -/
theorem IsConsecutive.exists_interleaved (he : IsConsecutive R e) {m : ℕ}
    {S : Set ((Fin m → U) × (Fin m → U))} (hS : L.IsDefinableSetOver (univ : Set U) S) :
    ∃ D : ℕ, (∀ x x', Interleaved D x x' → (fun i => e (x i), fun i => e (x' i)) ∈ S) ∨
      ∀ x x', Interleaved D x x' → (fun i => e (x i), fun i => e (x' i)) ∉ S := by
  let φ : Fin m × Fin 2 ≃ Fin (m * 2) := finProdFinEquiv
  have hS' : L.IsDefinableSetOver (univ : Set U)
      {w : Fin (m * 2) → U | (fun i => w (φ (i, 0)), fun i => w (φ (i, 1))) ∈ S} :=
    DefinableOver.comp hS (g := fun w : Fin (m * 2) → U =>
      (fun i => w (φ (i, 0)), fun i => w (φ (i, 1)))) (by fun_prop)
  obtain ⟨D, hD⟩ := he.exists_separated hS'
  have hred (x x' : Fin m → ℕ) (hx : Interleaved D x x') : ∃ w : Fin (m * 2) → ℕ,
      Separated D w ∧ (∀ i, w (φ (i, 0)) = x i) ∧ ∀ i, w (φ (i, 1)) = x' i := by
    let w' : Fin m × Fin 2 → ℕ := fun q => if q.2 = 0 then x q.1 else x' q.1
    refine ⟨fun l => w' (φ.symm l), ⟨fun l => ?_, fun l l' hl => ?_⟩, fun i => ?_, fun i => ?_⟩
    · obtain ⟨⟨i, a⟩, rfl⟩ := φ.surjective l
      change D ≤ w' (φ.symm (φ (i, a)))
      rw [φ.symm_apply_apply]
      have h₁ := hx.1 i
      by_cases ha : a = 0
      · simp only [w', ha, ite_true]
        omega
      · simp only [w', ha, ite_false]
        omega
    · obtain ⟨⟨i, a⟩, rfl⟩ := φ.surjective l
      obtain ⟨⟨i', a'⟩, rfl⟩ := φ.surjective l'
      have hl' : (a : ℕ) + 2 * i < a' + 2 * i' := by
        have h₁ := Fin.lt_def.1 hl
        rwa [finProdFinEquiv_apply_val, finProdFinEquiv_apply_val] at h₁
      change w' (φ.symm (φ (i, a))) + D ≤ w' (φ.symm (φ (i', a')))
      rw [φ.symm_apply_apply, φ.symm_apply_apply]
      have h₁ := hx.1 i
      have h₂ := hx.1 i'
      rcases lt_trichotomy i i' with h | rfl | h
      · have h₃ := hx.2 i i' h
        simp only [w']
        split_ifs <;> omega
      · have ha : a = 0 := by
          apply Fin.ext
          have := a'.isLt
          change (a : ℕ) = 0
          omega
        have ha' : a' ≠ 0 := by
          rintro rfl
          rw [ha] at hl'
          exact absurd hl' (lt_irrefl _)
        simp only [w', ha, ha', ite_true, ite_false]
        omega
      · have := Fin.lt_def.1 h
        have := a'.isLt
        omega
    · simp [w']
    · simp [w']
  refine ⟨D, hD.imp (fun h x x' hx => ?_) fun h x x' hx => ?_⟩
  · obtain ⟨w, hw, h₁, h₂⟩ := hred x x' hx
    simpa only [mem_ofPred_eq, h₁, h₂] using h w hw
  · obtain ⟨w, hw, h₁, h₂⟩ := hred x x' hx
    simpa only [mem_ofPred_eq, h₁, h₂] using h w hw

end P0010
