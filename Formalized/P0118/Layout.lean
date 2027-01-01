module

public import Formalized.P0118.Stage
public import Mathlib.Order.WellFounded

/-!
# P0118: the sets of the stages and the order

Let `c` be a colouring of the structure `a` with the colours `0, …, s - 1`. For every colour `p` we
have two sets `Q p false` and `Q p true` of points, which will carry the two copies of the buffer
for `p`; they are unions of pieces for `p`. We also have a set `F` of points that have to be placed
before everything else.

* `P0118.exists_stages`: there are sets `C p` which contain `F`, are unions of pieces for `p` and of
  points far from `p`, contain everything that belongs to the colours smaller than `p`, and do not
  meet `Q p false` and `Q p true`.
* `P0118.exists_rank`: the order of the blocks. The points of `C 0` come first, then `Q 0 false`,
  then the new points of `C 1`, then `Q 1 false`, and so on. In the middle there are all points that
  belong to none of the sets. After them come `Q (s - 1) true`, …, `Q 1 true`, `Q 0 true`. So for
  every `p` the points outside `C p` form an interval that begins with `Q p false` and ends with
  `Q p true`.
* `P0118.exists_key`: a linear order with given blocks, and with a given order on some of them.
* `P0118.stage_of_rank`: such an order gives a stage (`P0118.Stage`) for every colour.
-/

@[expose] public section

namespace P0118

universe u v w

variable {σ : ℕ → Type w} {A : Type u} {s : ℕ}

/-- The number of the block of every point. The points that are placed new in `C p` get the number
`2 p`, the points of `Q p false` get `2 p + 1`, those of `Q p true` get `4 s - 2 p`, and those in
the middle get `2 s`. What is needed later is stated for every `p`: the points of `C p` have smaller
or larger numbers than all others, and among the others the points of `Q p false` have the smallest
numbers and those of `Q p true` the largest. -/
theorem exists_rank {C : Fin s → Set A} {Q : Fin s → Bool → Set A}
    (hCQ : ∀ p q, p < q → C p ⊆ C q ∧ ∀ e, Q p e ⊆ C q)
    (hQC : ∀ p e, ∀ z ∈ Q p e, z ∉ C p) (hQ : ∀ p, ∀ z ∈ Q p false, z ∉ Q p true) :
    ∃ rk : A → ℕ, ∀ z,
      (∀ p : Fin s, z ∈ C p → rk z ≤ 2 * p ∨ 4 * s + 2 ≤ rk z + 2 * p) ∧
      (∀ p : Fin s, z ∈ Q p false → rk z = 2 * p + 1) ∧
      (∀ p : Fin s, z ∈ Q p true → rk z + 2 * p = 4 * s) ∧
      (∀ p : Fin s, z ∉ C p → z ∉ Q p false → z ∉ Q p true →
        2 * p + 2 ≤ rk z ∧ rk z + 2 * p + 2 ≤ 4 * s) ∧
      ((∀ p, z ∉ C p ∧ ∀ e, z ∉ Q p e) → rk z = 2 * s) := by
  suffices h : ∀ z, ∃ m : ℕ,
      (∀ p : Fin s, z ∈ C p → m ≤ 2 * p ∨ 4 * s + 2 ≤ m + 2 * p) ∧
      (∀ p : Fin s, z ∈ Q p false → m = 2 * p + 1) ∧
      (∀ p : Fin s, z ∈ Q p true → m + 2 * p = 4 * s) ∧
      (∀ p : Fin s, z ∉ C p → z ∉ Q p false → z ∉ Q p true →
        2 * p + 2 ≤ m ∧ m + 2 * p + 2 ≤ 4 * s) ∧
      ((∀ p, z ∉ C p ∧ ∀ e, z ∉ Q p e) → m = 2 * s) by
    choose rk hrk using h
    exact ⟨rk, hrk⟩
  intro z
  by_cases hz : ∃ p, z ∈ C p ∨ ∃ e, z ∈ Q p e
  · -- the first stage at which `z` is placed
    obtain ⟨p₀, hp₀, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Fin s))
      {p | z ∈ C p ∨ ∃ e, z ∈ Q p e} hz
    have hbelow : ∀ p, p < p₀ → z ∉ C p ∧ ∀ e, z ∉ Q p e := fun p hp =>
      ⟨fun h => hmin p (Or.inl h) hp, fun e h => hmin p (Or.inr ⟨e, h⟩) hp⟩
    have habove : ∀ p, p₀ < p → z ∈ C p := fun p hp =>
      hp₀.elim (fun h => (hCQ p₀ p hp).1 h) fun ⟨e, h⟩ => (hCQ p₀ p hp).2 e h
    have hs := p₀.isLt
    -- it is enough to find a number that is right for `p₀` and lies in the right interval
    suffices h : ∃ m : ℕ, 2 * (p₀ : ℕ) ≤ m ∧ m + 2 * p₀ ≤ 4 * s ∧ (m = 2 * p₀ ∨
        m = 2 * p₀ + 1 ∨ m + 2 * p₀ = 4 * s) ∧ (z ∈ C p₀ → m = 2 * p₀) ∧
        (z ∈ Q p₀ false → m = 2 * p₀ + 1) ∧ (z ∈ Q p₀ true → m + 2 * p₀ = 4 * s) by
      obtain ⟨m, h1, h2, h3, h4, h5, h6⟩ := h
      refine ⟨m, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp hp' hp'' => ?_,
        fun h => ?_⟩
      · rcases lt_trichotomy p p₀ with h | rfl | h
        · exact absurd hp (hbelow p h).1
        · exact Or.inl (h4 hp).le
        · have : (p₀ : ℕ) < p := h
          omega
      · rcases lt_trichotomy p p₀ with h | rfl | h
        · exact absurd hp ((hbelow p h).2 _)
        · exact h5 hp
        · exact absurd (habove p h) (hQC p _ z hp)
      · rcases lt_trichotomy p p₀ with h | rfl | h
        · exact absurd hp ((hbelow p h).2 _)
        · exact h6 hp
        · exact absurd (habove p h) (hQC p _ z hp)
      · rcases lt_trichotomy p p₀ with h | rfl | h
        · have : (p : ℕ) < p₀ := h
          omega
        · rcases hp₀ with h | ⟨_ | _, h⟩
          exacts [absurd h hp, absurd h hp', absurd h hp'']
        · exact absurd (habove p h) hp
      · rcases hp₀ with h' | ⟨e, h'⟩
        · exact absurd h' (h p₀).1
        · exact absurd h' ((h p₀).2 e)
    rcases hp₀ with h | ⟨_ | _, h⟩
    · exact ⟨2 * p₀, by omega, by omega, by omega, fun _ => rfl,
        fun h' => absurd h (hQC _ _ z h'), fun h' => absurd h (hQC _ _ z h')⟩
    · exact ⟨2 * p₀ + 1, by omega, by omega, by omega, fun h' => absurd h' (hQC _ _ z h),
        fun _ => rfl, fun h' => absurd h' (hQ _ z h)⟩
    · exact ⟨4 * s - 2 * p₀, by omega, by omega, by omega, fun h' => absurd h' (hQC _ _ z h),
        fun h' => absurd h (hQ _ z h'), fun _ => by omega⟩
  · push Not at hz
    exact ⟨2 * s, fun p hp => absurd hp (hz p).1, fun p hp => absurd hp ((hz p).2 _),
      fun p hp => absurd hp ((hz p).2 _), fun p _ _ _ => by have := p.isLt; omega, fun _ => rfl⟩

/-- A linear order with given blocks, and with a given order on those blocks that belong to the
set `Y`. -/
theorem exists_key [Finite A] (rk : A → ℕ) (Y : Set A) (t : A → ℕ)
    (hY : ∀ z ∈ Y, ∀ z' ∉ Y, rk z ≠ rk z')
    (ht : ∀ z ∈ Y, ∀ z' ∈ Y, rk z = rk z' → t z = t z' → z = z') :
    ∃ key : A → ℕ, Function.Injective key ∧ (∀ z z', rk z < rk z' → key z < key z') ∧
      ∀ z ∈ Y, ∀ z' ∈ Y, rk z = rk z' → (key z < key z' ↔ t z < t z') := by
  classical
  obtain ⟨e, he⟩ := Countable.exists_injective_nat A
  let tie : A → ℕ := fun z => if z ∈ Y then t z else e z
  have htie : ∀ z ∈ Y, tie z = t z := fun z hz => ite_eq_left hz
  have htie' : ∀ z ∉ Y, tie z = e z := fun z hz => ite_eq_right hz
  obtain ⟨N, hN⟩ : ∃ N, ∀ z, tie z < N := by
    obtain ⟨N, hN⟩ := (Set.finite_range tie).bddAbove
    exact ⟨N + 1, fun z => Nat.lt_succ_of_le (hN ⟨z, rfl⟩)⟩
  have hlt : ∀ z z', rk z < rk z' → rk z * N + tie z < rk z' * N + tie z' := fun z z' h => by
    have h1 : (rk z + 1) * N ≤ rk z' * N := Nat.mul_le_mul_right N h
    have h2 := hN z
    rw [Nat.succ_mul] at h1
    omega
  refine ⟨fun z => rk z * N + tie z, fun z z' h => ?_, hlt, fun z hz z' hz' h => ?_⟩
  · have h1 : rk z = rk z' := by
      rcases lt_trichotomy (rk z) (rk z') with h' | h' | h'
      · exact absurd h (hlt z z' h').ne
      · exact h'
      · exact absurd h (hlt z' z h').ne'
    have h2 : tie z = tie z' := by
      simp only [h1] at h
      omega
    by_cases hz : z ∈ Y <;> by_cases hz' : z' ∈ Y
    · rw [htie z hz, htie z' hz'] at h2
      exact ht z hz z' hz' h1 h2
    · exact absurd h1 (hY z hz z' hz')
    · exact absurd h1.symm (hY z' hz' z hz)
    · rw [htie' z hz, htie' z' hz'] at h2
      exact he h2
  · simp only [h, htie z hz, htie z' hz']
    omega

/-! ### The stages -/

section Stages

variable {a : Str σ A} {R D : ℕ} {c : A → Fin s}

/-- The balls of radius `R` around the points of `X`. -/
def discs (a : Str σ A) (R : ℕ) (X : Set A) : Set A :=
  {z | ∃ x ∈ X, Near (gaif a) R x z}

/-- The set `Y` together with all pieces for `p` that meet it. -/
def close (a : Str σ A) (R : ℕ) (c : A → Fin s) (p : Fin s) (Y : Set A) : Set A :=
  Y ∪ {z | ∃ x, c x = p ∧ Near (gaif a) R x z ∧ ∃ z' ∈ Y, Near (gaif a) R x z'}

/-- The points that are placed before the stage `n`. -/
def placed (a : Str σ A) (R : ℕ) (c : A → Fin s) (F : Set A) (X : Fin s → Bool → Set A) :
    ℕ → Set A
  | 0 => F
  | n + 1 => if h : n < s then
      close a R c ⟨n, h⟩ (placed a R c F X n) ∪ ⋃ e, discs a R (X ⟨n, h⟩ e)
    else placed a R c F X n

theorem sat_discs (hc : Proper (gaif a) D c Set.univ) (hD : 2 * R + 1 ≤ D) {p : Fin s} {X : Set A}
    (hX : ∀ x ∈ X, c x = p) : Sat a R c p (discs a R X) := by
  rintro x hx z ⟨x', hx', hz'⟩ hz z' hxz'
  obtain rfl := centre_unique hc hD hx (hX x' hx') hz hz' (Near.refl _ _ _)
  exact ⟨x, hx', hxz'⟩

theorem sat_close (hc : Proper (gaif a) D c Set.univ) (hD : 2 * R + 1 ≤ D) (p : Fin s)
    (Y : Set A) : Sat a R c p (close a R c p Y) := by
  rintro x hx z (hz | ⟨x', hx', hz', hY⟩) hxz z' hxz'
  · exact Or.inr ⟨x, hx, hxz', z, hz, hxz⟩
  · obtain rfl := centre_unique hc hD hx hx' hxz hz' (Near.refl _ _ _)
    exact Or.inr ⟨x, hx, hxz', hY⟩

/-- The sets of the stages. Here `X p e` is a set of points of colour `p`, and the points of these
sets are far from each other and from `F`. -/
theorem exists_stages (hc : Proper (gaif a) D c Set.univ) (hD : 2 * R + 1 ≤ D) (F : Set A)
    (X : Fin s → Bool → Set A) {r : ℕ} (hr : 2 * R * s + R ≤ r)
    (hF : ∀ p e, ∀ x ∈ X p e, ∀ y ∈ F, ¬ Near (gaif a) r y x)
    (hX : ∀ p e, ∀ x ∈ X p e, ∀ p' e', ∀ x' ∈ X p' e', p ≠ p' → ¬ Near (gaif a) r x' x) :
    ∃ C : Fin s → Set A, (∀ p, F ⊆ C p) ∧ (∀ p, Sat a R c p (C p)) ∧
      (∀ p q, p < q → C p ⊆ C q ∧ ∀ e, discs a R (X p e) ⊆ C q) ∧
      (∀ p e, ∀ z ∈ discs a R (X p e), z ∉ C p) ∧
      ∀ p, ∀ z ∈ C p, ∃ y, (y ∈ F ∨ ∃ q e, y ∈ X q e) ∧ Near (gaif a) (2 * R * s) y z := by
  let G := placed a R c F X
  have hsucc : ∀ p : Fin s, G (p + 1) = close a R c p (G p) ∪ ⋃ e, discs a R (X p e) :=
    fun p => dite_eq_left p.isLt
  have hmono : Monotone G := monotone_nat_of_le_succ fun n => by
    by_cases h : n < s
    · rw [hsucc ⟨n, h⟩]
      exact fun z hz => Or.inl (Or.inl hz)
    · exact (show G (n + 1) = G n from dite_eq_right h).ge
  -- the distance from the points with which we began
  have hnear : ∀ n ≤ s, ∀ z ∈ G n, ∃ y, (y ∈ F ∨ ∃ q : Fin s, (q : ℕ) < n ∧ ∃ e, y ∈ X q e) ∧
      Near (gaif a) (2 * R * n) y z := by
    intro n
    induction n with
    | zero => exact fun _ z hz => ⟨z, Or.inl hz, Near.refl _ _ _⟩
    | succ n ih =>
      intro hn z hz
      have hmul : 2 * R * (n + 1) = 2 * R * n + 2 * R := Nat.mul_succ _ _
      rw [hsucc ⟨n, hn⟩] at hz
      rcases hz with (hz | ⟨x, -, hxz, z', hz', hxz'⟩) | hz
      · obtain ⟨y, hy, hyz⟩ := ih (by omega) z hz
        exact ⟨y, hy.imp id fun ⟨q, hq, h⟩ => ⟨q, by omega, h⟩, hyz.mono (by omega)⟩
      · obtain ⟨y, hy, hyz⟩ := ih (by omega) z' hz'
        exact ⟨y, hy.imp id fun ⟨q, hq, h⟩ => ⟨q, by omega, h⟩,
          (hyz.trans le_rfl hxz'.symm).trans (by omega) hxz⟩
      · obtain ⟨e, x, hx, hxz⟩ := Set.mem_iUnion.1 hz
        exact ⟨x, Or.inr ⟨⟨n, hn⟩, Nat.lt_succ_self n, e, hx⟩, hxz.mono (by omega)⟩
  have hnear' : ∀ p : Fin s, ∀ z ∈ close a R c p (G p),
      ∃ y, (y ∈ F ∨ ∃ q : Fin s, q < p ∧ ∃ e, y ∈ X q e) ∧ Near (gaif a) (2 * R * s) y z := by
    intro p z hz
    have hmul : 2 * R * p + 2 * R ≤ 2 * R * s := by
      have h := Nat.mul_le_mul_left (2 * R) p.isLt
      rwa [Nat.mul_succ] at h
    rcases hz with hz | ⟨x, -, hxz, z', hz', hxz'⟩
    · obtain ⟨y, hy, hyz⟩ := hnear p p.isLt.le z hz
      exact ⟨y, hy, hyz.mono (by omega)⟩
    · obtain ⟨y, hy, hyz⟩ := hnear p p.isLt.le z' hz'
      exact ⟨y, hy, (hyz.trans le_rfl hxz'.symm).trans (by omega) hxz⟩
  refine ⟨fun p => close a R c p (G p), fun p z hz => Or.inl (hmono (Nat.zero_le p) hz),
    fun p => sat_close hc hD p _, fun p q hpq => ?_, ?_, fun p z hz => ?_⟩
  · have h : close a R c p (G p) ∪ ⋃ e, discs a R (X p e) ⊆ close a R c q (G q) := by
      rw [← hsucc p]
      exact (hmono hpq).trans fun z hz => Or.inl hz
    exact ⟨fun z hz => h (Or.inl hz), fun e z hz => h (Or.inr (Set.mem_iUnion.2 ⟨e, hz⟩))⟩
  · rintro p e z ⟨x, hx, hxz⟩ hz
    obtain ⟨y, hy | ⟨q, hq, e', hy⟩, hyz⟩ := hnear' p z hz
    · exact hF p e x hx y hy (hyz.trans hr hxz.symm)
    · exact hX p e x hx q e' y hy hq.ne' (hyz.trans hr hxz.symm)
  · obtain ⟨y, hy, hyz⟩ := hnear' p z hz
    exact ⟨y, hy.imp id fun ⟨q, _, h⟩ => ⟨q, h⟩, hyz⟩

/-- An order with the right blocks gives a stage. -/
theorem stage_of_rank {Ty : ∀ {A : Type u}, Str σ A → A → Prop} {p : Fin s}
    {J : OStr.{u} σ (Fin s → Fin (R + 2))} {key rk : A → ℕ} {C : Set A} {f : Bool → J.V → A}
    (hkey : ∀ z z', rk z < rk z' → key z < key z') (hC : Sat a R c p C)
    (hf : ∀ e, Emb J (colStr a R c key) (f e)) (hsat : ∀ e, Sat a R c p (Set.range (f e)))
    (hreg : ∀ e v, f e v ∈ Reg a R c p) (hfC : ∀ e v, f e v ∉ C)
    (h₀ : ∀ v, rk (f false v) = 2 * p + 1) (h₁ : ∀ v, rk (f true v) + 2 * p = 4 * s)
    (hrest : ∀ z, z ∉ C → z ∉ Set.range (f false) → z ∉ Set.range (f true) →
      2 * p + 2 ≤ rk z ∧ rk z + 2 * p + 2 ≤ 4 * s)
    (hty : ∀ x, c x = p → x ∉ C → Ty a x) : Stage R Ty p J a c key C f where
  sat := hC
  emb := hf
  sat_range := hsat
  reg := hreg
  notMem := hfC
  ne v v' h := by
    have h1 := h₀ v
    have h2 := h₁ v'
    rw [← h] at h2
    omega
  low v z hz hz' := by
    refine hkey _ _ ?_
    have h1 := h₀ v
    have hp := p.isLt
    by_cases h : z ∈ Set.range (f true)
    · obtain ⟨v', rfl⟩ := h
      have h2 := h₁ v'
      omega
    · have h2 := hrest z hz hz' h
      omega
  high v z hz hz' := by
    refine hkey _ _ ?_
    have h1 := h₁ v
    have hp := p.isLt
    by_cases h : z ∈ Set.range (f false)
    · obtain ⟨v', rfl⟩ := h
      have h2 := h₀ v'
      omega
    · have h2 := hrest z hz h hz'
      omega
  ty := hty

end Stages

end P0118
