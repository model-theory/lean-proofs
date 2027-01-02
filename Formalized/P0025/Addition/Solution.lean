module

public import Formalized.P0025.Addition.Represent

/-!
# P0025: solutions with small coefficients

Let `J` be a nonstandard model of `PA⁻` that satisfies induction, let `b₁, …, bₘ` be elements of
`J`, and let `Q` be a computable set of clauses in `m + 1` variables. We say that `x` satisfies a
clause if the clause has a member that is false for `(b, x)`. Suppose that every finite part of `Q`
is satisfied by some element of `J`. Then some `x` in `J` satisfies all of `Q`, and moreover `x` is
a solution of an equation `ρ x + L(b) = L'(b)` in which `ρ ≥ 1` and the coefficients of the linear
expressions `L` and `L'` are at most `h`. Here `h` is a nonstandard element of `J` that is given in
advance (`P0025.exists_solution`).

For the proof consider the least `x` that satisfies all clauses with numbers up to a standard number
`N`. We show that `x` is a solution of an equation with standard coefficients. If `x < N!`, then
this is clear. Otherwise `x - N!` does not satisfy one of the clauses. All congruences in this
clause have the same truth values for `x` and `x - N!`. So one of the inequalities in it is true for
`x - N!` and false for `x`. This gives the equation. Now we use overspill.
-/

@[expose] public section

open FirstOrder

universe u

namespace P0025

open Question

variable {J : Type u} [PAMinus J] {m : ℕ}

/-- The linear expression in the first `m` variables. -/
def Lin.init (l : Lin (m + 1)) : Lin m := (l.1, fun i => l.2 (Fin.castAdd 1 i))

/-- The coefficient of the last variable. -/
def Lin.last (l : Lin (m + 1)) : ℕ := l.2 (Fin.natAdd m 0)

theorem Lin.val_append (l : Lin (m + 1)) (b : Fin m → J) (x : J) :
    l.val (Fin.append b ![x]) = l.init.val b + l.last * x := by
  simp only [Lin.val, Fin.sum_univ_add, Fin.append_left, Fin.append_right, Lin.init, Lin.last,
    Finset.univ_unique, Finset.sum_singleton, add_assoc]
  rfl

theorem Lit.holds_of_exists {k : ℕ} {a : Lit k} {z : Fin k → J} (ha : a.1 ≠ 0) {w w' : J}
    (h : a.2.1.val z + a.1 * w = a.2.2.val z + a.1 * w') : a.Holds z := by
  refine .inr ⟨ha, ?_⟩
  rcases le_total w w' with hle | hle
  · obtain ⟨d, rfl⟩ := exists_add_of_le hle
    refine ⟨d, .inr (add_right_cancel (b := (a.1 : J) * w) ?_)⟩
    rw [h]; ring
  · obtain ⟨d, rfl⟩ := exists_add_of_le hle
    refine ⟨d, .inl (add_right_cancel (b := (a.1 : J) * w') ?_)⟩
    rw [← h]; ring

/-- The truth value of a congruence does not change if the last variable is increased by a multiple
of the modulus. -/
theorem Lit.holds_add {a : Lit (m + 1)} (ha : a.1 ≠ 0) {d : ℕ} (hd : a.1 ∣ d) {b : Fin m → J}
    {y : J} (h : a.Holds (Fin.append b ![y])) : a.Holds (Fin.append b ![y + d]) := by
  obtain ⟨d, rfl⟩ := hd
  obtain ⟨h₀, -⟩ | ⟨-, w, h⟩ := h
  · exact absurd h₀ ha
  simp only [Lin.val_append] at h
  rcases h with h | h
  · refine Lit.holds_of_exists ha (w := w + a.2.2.last * d) (w' := a.2.1.last * d) ?_
    simp only [Lin.val_append]
    calc a.2.1.init.val b + a.2.1.last * (y + ((a.1 * d : ℕ) : J)) + a.1 * (w + a.2.2.last * d)
        = (a.2.1.init.val b + a.2.1.last * y + a.1 * w) +
            (a.1 * (a.2.1.last * d) + a.1 * (a.2.2.last * d)) := by push_cast; ring
      _ = _ := by rw [h]; push_cast; ring
  · refine Lit.holds_of_exists ha (w := a.2.2.last * d) (w' := w + a.2.1.last * d) ?_
    simp only [Lin.val_append]
    calc a.2.1.init.val b + a.2.1.last * (y + ((a.1 * d : ℕ) : J)) + a.1 * (a.2.2.last * d)
        = (a.2.1.init.val b + a.2.1.last * y) +
            (a.1 * (a.2.1.last * d) + a.1 * (a.2.2.last * d)) := by push_cast; ring
      _ = _ := by rw [← h]; push_cast; ring

/-- If an inequality is true for `y` and false for `y + d`, where `d` is standard, then `y + d` is a
solution of an equation with standard coefficients. -/
theorem Lit.exists_equation {a : Lit (m + 1)} (ha : a.1 = 0) {d : ℕ} {b : Fin m → J} {y : J}
    (h : a.Holds (Fin.append b ![y])) (h' : ¬ a.Holds (Fin.append b ![y + d])) :
    ∃ c : Lit m, 1 ≤ c.1 ∧ (c.1 : J) * (y + d) + c.2.1.val b = c.2.2.val b := by
  have h₁ : a.2.1.val (Fin.append b ![y]) ≤ a.2.2.val (Fin.append b ![y]) := by
    rcases h with h | h
    exacts [h.2, absurd ha h.1]
  have h₂ : a.2.2.val (Fin.append b ![y + d]) < a.2.1.val (Fin.append b ![y + d]) :=
    not_le.1 fun h => h' (.inl ⟨ha, h⟩)
  simp only [Lin.val_append] at h₁ h₂
  generalize hA : a.2.1.init.val b = A at h₁ h₂
  generalize hA' : a.2.2.init.val b = A' at h₁ h₂
  obtain ⟨r, hr, hr₁⟩ : ∃ r, 1 ≤ r ∧ a.2.1.last = a.2.2.last + r := by
    have hlt : a.2.2.last < a.2.1.last := by
      by_contra! hle
      refine h₂.not_ge ?_
      calc A + a.2.1.last * (y + d) = (A + a.2.1.last * y) + a.2.1.last * d := by ring
        _ ≤ (A' + a.2.2.last * y) + a.2.2.last * d := by gcongr
        _ = A' + a.2.2.last * (y + d) := by ring
    exact ⟨a.2.1.last - a.2.2.last, by omega, by omega⟩
  rw [hr₁] at h₁ h₂
  -- the difference of the two sides is standard
  have h₃ : A' < (r : J) * (y + d) + A := by
    refine lt_of_add_lt_add_right (a := (a.2.2.last : J) * (y + d)) (h₂.trans_eq ?_)
    push_cast; ring
  have h₄ : (r : J) * (y + d) + A ≤ A' + ((r * d : ℕ) : J) := by
    refine le_of_add_le_add_right (a := (a.2.2.last : J) * (y + d)) ?_
    calc (r : J) * (y + d) + A + a.2.2.last * (y + d)
        = (A + ((a.2.2.last + r : ℕ) : J) * y) + ((a.2.2.last + r : ℕ) : J) * d := by
          push_cast; ring
      _ ≤ (A' + a.2.2.last * y) + ((a.2.2.last + r : ℕ) : J) * d := by gcongr
      _ = _ := by push_cast; ring
  obtain ⟨j, hj⟩ := exists_add_of_le h₃.le
  rw [hj] at h₄
  obtain ⟨j, -, rfl⟩ := exists_natCast_of_le (le_of_add_le_add_left h₄)
  refine ⟨(r, a.2.1.init, (a.2.2.1 + j, a.2.2.init.2)), hr, ?_⟩
  have h₅ : Lin.val ((a.2.2.1 + j, a.2.2.init.2) : Lin m) b = A' + j := by
    rw [← hA']
    simp only [Lin.val, Lin.init]
    push_cast; ring
  rw [h₅, hA, hj]

variable (hind : ∀ (n : ℕ) (φ : lang.BoundedFormula Empty (n + 1)),
  @SatisfiesInduction J (lstr J) n φ)

include hind

/-- **Solutions with small coefficients.** -/
theorem exists_solution {Q : ℕ × List (Lit (m + 1)) → Prop} (C : ClauseFml.{u} Q) {K h : J}
    (hK : ∀ k : ℕ, (k : J) < K) (hh : ∀ k : ℕ, (k : J) < h) (b : Fin m → J)
    (hfin : ∀ N : ℕ, ∃ x : J, C.Good K (N : J) (Fin.append b ![x])) :
    ∃ (κ : Fin (3 + (m + m)) → J) (x : J), (∀ i, κ i ≤ h) ∧ 1 ≤ head κ ∧
      head κ * x + lhs κ b = rhs κ b ∧ ∀ N : ℕ, C.Good K (N : J) (Fin.append b ![x]) := by
  have hz {α : Type} (B : Fin m → α) (X : α) (i : Fin (m + 1)) :
      IsTrm fun w : α → J => Fin.append (fun i => w (B i)) ![w X] i := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left]
      exact IsTrm.var _
    · simp only [Fin.append_right]
      fin_cases i
      exact IsTrm.var _
  -- the least solution for a standard number
  have hstd (N : ℕ) : ∃ (c : Lit m) (x : J), 1 ≤ c.1 ∧ (c.1 : J) * x + c.2.1.val b = c.2.2.val b ∧
      C.Good K (N : J) (Fin.append b ![x]) := by
    have hR : IsExpr fun w : Option (Unit ⊕ Fin m) → J => C.Good (w (some (.inl ()))) (N : J)
        fun i => Fin.append (fun i => w (some (.inr i))) ![w none] i :=
      ClauseFml.isExpr_good _ (IsTrm.natCast N) (hz (fun i => some (Sum.inr i)) none)
    obtain ⟨x, hx, hmin⟩ := hR.exists_least hind (Sum.elim (fun _ => K) b) (hfin N)
    replace hx : C.Good K (N : J) (Fin.append b ![x]) := hx
    replace hmin : ∀ y < x, ¬ C.Good K (N : J) (Fin.append b ![y]) := hmin
    rcases le_or_gt ((N.factorial : ℕ) : J) x with hle | hlt
    · obtain ⟨y, rfl⟩ := exists_add_of_le hle
      rw [add_comm ((N.factorial : ℕ) : J) y] at hx hmin
      have hy : y < y + (N.factorial : ℕ) :=
        lt_add_of_pos_right _ (Nat.cast_pos.2 N.factorial_pos)
      have h₁ := hmin y hy
      rw [ClauseFml.good_natCast hK] at h₁
      push Not at h₁
      obtain ⟨e, heN, he, h₂⟩ := h₁
      obtain ⟨v, hv, h₃⟩ := (ClauseFml.good_natCast hK N _).1 hx e heN he
      by_cases hq : (litOf v).1 = 0
      · obtain ⟨c, hc, hc'⟩ := Lit.exists_equation hq (h₂ v hv) h₃
        exact ⟨c, _, hc, hc', hx⟩
      · refine absurd (Lit.holds_add hq ?_ (h₂ v hv)) h₃
        exact Nat.dvd_factorial (Nat.pos_of_ne_zero hq) ((he.2 v hv _).trans heN)
    · obtain ⟨n, _, rfl⟩ := exists_natCast_of_le hlt.le
      exact ⟨(1, 0, (n, 0)), n, le_rfl, by simp [Lin.val], hx⟩
  -- overspill
  have hR : IsExpr fun w : Option (Fin 2 ⊕ Fin m) → J => ∃ κ : Fin (3 + (m + m)) → J,
      (∀ i, κ i ≤ w (some (.inl 1))) ∧ ∃ x ≤ rhs κ fun i => w (some (.inr i)),
        1 ≤ head κ ∧ head κ * x + lhs κ (fun i => w (some (.inr i))) =
          rhs κ (fun i => w (some (.inr i))) ∧ C.Good (w (some (.inl 0))) (w none)
            fun i => Fin.append (fun i => w (some (.inr i))) ![x] i := by
    refine IsExpr.bexFin (IsTrm.var _) (IsExpr.bex (isTrm_rhs (fun _ => IsTrm.var _)
      fun _ => IsTrm.var _) (IsExpr.and ?_ (IsExpr.and ?_ ?_)))
    · exact IsExpr.le IsTrm.one (IsTrm.var _)
    · exact IsExpr.eq (((IsTrm.var _).mul (IsTrm.var _)).add
        (isTrm_lhs (fun _ => IsTrm.var _) fun _ => IsTrm.var _))
          (isTrm_rhs (fun _ => IsTrm.var _) fun _ => IsTrm.var _)
    · let κ₀ : Option (Option (Fin 2 ⊕ Fin m) ⊕ Fin (3 + (m + m))) :=
        some (Sum.inl (some (Sum.inl 0)))
      exact ClauseFml.isExpr_good κ₀ (IsTrm.var (some (Sum.inl none)))
        (hz (fun i => some (Sum.inl (some (Sum.inr i)))) none)
  obtain ⟨N, hN, κ, hκ, x, _, h₁, h₂, h₃⟩ := hR.overspill hind hK (Sum.elim ![K, h] b) fun N => by
    obtain ⟨c, x, hc, hc', hx⟩ := hstd N
    have e₁ : head (fun i => (vecOf c i : J)) = c.1 :=
      (show _ = ((litOf (vecOf c)).1 : J) from rfl).trans (by rw [litOf_vecOf])
    have e₂ : lhs (fun i => (vecOf c i : J)) b = c.2.1.val b :=
      (show _ = (litOf (vecOf c)).2.1.val b from rfl).trans (by rw [litOf_vecOf])
    have e₃ : rhs (fun i => (vecOf c i : J)) b = c.2.2.val b :=
      (show _ = (litOf (vecOf c)).2.2.val b from rfl).trans (by rw [litOf_vecOf])
    refine ⟨fun i => (vecOf c i : J), fun i => (hh _).le, x, ?_, ?_, ?_, hx⟩
    · change x ≤ rhs (fun i => (vecOf c i : J)) b
      rw [e₃, ← hc']
      exact (le_mul_of_one_le_left' (Nat.one_le_cast.2 hc)).trans le_self_add
    · rw [e₁]
      exact Nat.one_le_cast.2 hc
    · change head (fun i => (vecOf c i : J)) * x + lhs (fun i => (vecOf c i : J)) b =
        rhs (fun i => (vecOf c i : J)) b
      rw [e₁, e₂, e₃, hc']
  replace h₃ : C.Good K N (Fin.append b ![x]) := h₃
  exact ⟨κ, x, hκ, h₁, h₂, fun k => h₃.mono (hN k).le⟩

end P0025
