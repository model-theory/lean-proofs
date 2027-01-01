module

public import Formalized.P0027.Expect

/-!
# P0027: random colourings

Let `S` be a state for the positions `x < N`, and let `C` be a number. A number `g < C ^ N` is a
*colouring*: the position `x` has the colour `dig C g x < C`. For every position `x` and every
colour `γ` let `T x γ` be a state. So every colouring `g` gives a new state `x ↦ T x (dig C g x)`,
which we write as `st T C g`. We assume that `T x γ = S x` if `S x` prescribes a value, and
otherwise that the values `0` and `1` are prescribed for equally many colours, and that their
proportion is at most `θ` (`P0027.Moves`).

We choose `g` at random and compare the averages for the new state with the averages for `S`. This
replaces Section 5 of the paper. All proofs are inductions on the number of positions. For a
function `F` let `h g` be the average of `F` for the new state that is given by `g`.

* `P0027.Moves.second_moment_dec`: the change of the average, `h g` minus the average of `F` for
  `S`, has a mean square of order `θ`. It is a linear function of the changes of the single states,
  up to an error whose mean square has the order `θ ^ 2`.
* `P0027.Moves.lin_moments`: the second and the fourth moment of this linear function.
* `P0027.Moves.avg_mul_pow_four_le_dec`: if the values of `F` lie between `0` and `1` and the
  average `μ` of `F` for `S` is small, then the mean square of `h` is even smaller. It is at most
  `μ ^ (3 / 2)`.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0027

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] {K : Submodel V} {k : ℕ}

/-! ### Definitions -/

/-- The new state that is given by the colouring `g`. -/
noncomputable def st (T : V → V → V) (C g x : V) : V := T x (dig C g x)

open Classical in
/-- The value that is prescribed by the state `s`, with a sign. -/
noncomputable def zeta (s : V) : RatIn V := if s = 2 then 1 else if s = 1 then -1 else 0

open Classical in
/-- The change of the state at the position `x`, if its colour is `γ`. -/
noncomputable def move (S : V → V) (T : V → V → V) (x γ : V) : RatIn V :=
  if S x = 0 then zeta (T x γ) else 0

@[definable_rule]
protected theorem RatOver.zeta {f : (Fin k → V) → V} (hf : FunOver K f) :
    RatOver K fun v ↦ zeta (f v) := by show_over [zeta]

/-- The relation between the state `S` and the new states. -/
structure Moves (S : V → V) (T : V → V → V) (C N : V) (θ : RatIn V) : Prop where
  defS : FunOver ⊤ fun v : Fin 1 → V ↦ S (v 0)
  defT : FunOver ⊤ fun v : Fin 2 → V ↦ T (v 0) (v 1)
  pos : 0 < C
  le_two : ∀ x < N, S x ≤ 2
  le_two' : ∀ x < N, ∀ γ < C, T x γ ≤ 2
  eq_of_ne : ∀ x < N, S x ≠ 0 → ∀ γ < C, T x γ = S x
  sum_eq : ∀ x < N, S x = 0 → isum (fun γ ↦ zeta (T x γ)) C = 0
  sum_sq_le : ∀ x < N, S x = 0 → isum (fun γ ↦ zeta (T x γ) ^ 2) C ≤ θ * C
  nonneg : 0 ≤ θ
  le_one : 3 * θ ≤ 1

theorem zeta_pow_three (s : V) : zeta s ^ 3 = zeta s := by
  rw [zeta]; split_ifs <;> norm_num

/-! ### Two averages -/

section

variable {A B z : V → RatIn V} {M C : V}

theorem avg_linear_sq (hC : 0 < C) (hz0 : avg C z = 0)
    (hA : RatOver ⊤ fun v : Fin 1 → V ↦ A (v 0)) (hB : RatOver ⊤ fun v : Fin 1 → V ↦ B (v 0))
    (hz : RatOver ⊤ fun v : Fin 1 → V ↦ z (v 0)) :
    avg C (fun γ ↦ avg M fun g ↦ (A g + z γ * B g) ^ 2) =
      avg M (fun g ↦ A g ^ 2) + avg C (fun γ ↦ z γ ^ 2) * avg M fun g ↦ B g ^ 2 := by
  have h₁ (γ : V) : avg M (fun g ↦ (A g + z γ * B g) ^ 2) = avg M (fun g ↦ A g ^ 2) +
      2 * avg M (fun g ↦ A g * B g) * z γ + avg M (fun g ↦ B g ^ 2) * z γ ^ 2 := by
    rw [mul_assoc, mul_comm _ (z γ), ← avg_mul_left, ← avg_mul_left, mul_comm _ (z γ ^ 2),
      ← avg_mul_left, ← avg_add, ← avg_add]
    exact avg_congr fun g _ ↦ by ring
  rw [avg_congr fun γ _ ↦ h₁ γ, avg_add, avg_add, avg_mul_left, avg_mul_left, avg_const hC, hz0]
  ring

theorem avg_linear_pow_four (hC : 0 < C) (hz0 : avg C z = 0) (hz3 : ∀ γ < C, z γ ^ 3 = z γ)
    (b : RatIn V) (hA : RatOver ⊤ fun v : Fin 1 → V ↦ A (v 0))
    (hz : RatOver ⊤ fun v : Fin 1 → V ↦ z (v 0)) (hM : 0 < M) :
    avg C (fun γ ↦ avg M fun g ↦ (A g + z γ * b) ^ 4) = avg M (fun g ↦ A g ^ 4) +
      avg C (fun γ ↦ z γ ^ 2) * (6 * b ^ 2 * avg M (fun g ↦ A g ^ 2) + b ^ 4) := by
  have h₁ (γ : V) (hγ : γ < C) : avg M (fun g ↦ (A g + z γ * b) ^ 4) =
      avg M (fun g ↦ A g ^ 4) + (4 * b * avg M (fun g ↦ A g ^ 3) + 4 * b ^ 3 * avg M A) * z γ +
        (6 * b ^ 2 * avg M (fun g ↦ A g ^ 2) + b ^ 4) * z γ ^ 2 := by
    have h₂ : avg M (fun g ↦ (A g + z γ * b) ^ 4) = avg M (fun g ↦ A g ^ 4 +
        (4 * b * z γ) * A g ^ 3 + (6 * b ^ 2 * z γ ^ 2) * A g ^ 2 + (4 * b ^ 3 * z γ) * A g +
          b ^ 4 * z γ ^ 2) := by
      refine avg_congr fun g _ ↦ ?_
      have h₃ := hz3 γ hγ
      have h₄ : z γ ^ 4 = z γ ^ 2 := by rw [pow_succ, h₃, sq]
      linear_combination (4 * A g * b ^ 3) * h₃ + b ^ 4 * h₄
    rw [h₂, avg_add, avg_add, avg_add, avg_add, avg_mul_left, avg_mul_left, avg_mul_left,
      avg_const hM]
    ring
  rw [avg_congr h₁, avg_add, avg_add, avg_mul_left, avg_mul_left, avg_const hC, hz0]
  ring

end

/-! ### Codes of functions -/

/-- The function with the code `s`. -/
noncomputable def dec (s u : V) : RatIn V := RatIn.val (znth s u)

@[definable_rule]
protected theorem RatOver.dec {f g : (Fin k → V) → V} (hf : FunOver K f) (hg : FunOver K g) :
    RatOver K fun v ↦ dec (f v) (g v) := by show_over [dec]

/-- Every definable function has a code on every bounded interval. -/
theorem exists_dec {F : V → RatIn V} (hF : RatOver ⊤ fun v : Fin 1 → V ↦ F (v 0)) (n : V) :
    ∃ s, ∀ u < n, dec s u = F u := by
  obtain ⟨f, ⟨p, -, g, hg, hfg⟩, hf⟩ := hF
  obtain ⟨s, -, -, h⟩ := (hg.comp (F := fun w : Fin 2 → V ↦ w 1 :> w 0 :> ![]) fun j ↦ by
    cases j using Fin.cases with
    | zero => exact .proj 1
    | succ j =>
      cases j using Fin.cases with
      | zero => exact .proj 0
      | succ j => exact j.elim0).exists_code (p := ![p]) n
  refine ⟨s, fun u hu ↦ ?_⟩
  rw [dec, h u hu, show F u = RatIn.val (f ![u]) from hf ![u], hfg]
  rfl

/-! ### The step of the inductions -/

namespace Moves

variable {S : V → V} {T : V → V → V} {C N : V} {θ : RatIn V} (h : Moves S T C N θ)

include h

theorem defMove : RatOver ⊤ fun v : Fin 2 → V ↦ move S T (v 0) (v 1) := by
  have := h.defS
  have := h.defT
  show_over [move]

theorem defSt : FunOver ⊤ fun v : Fin 2 → V ↦ st T C (v 0) (v 1) := by
  have := h.defT
  show_over [st]

theorem avg_move {x : V} (hx : x < N) : avg C (move S T x) = 0 := by
  by_cases h₁ : S x = 0
  · rw [avg, isum_congr (G := fun γ ↦ zeta (T x γ)) fun γ _ ↦ by simp [move, h₁],
      h.sum_eq x hx h₁, _root_.zero_div]
  · rw [avg, isum_eq_zero fun γ _ ↦ by simp [move, h₁], _root_.zero_div]

theorem avg_move_sq_nonneg (x : V) : 0 ≤ avg C fun γ ↦ move S T x γ ^ 2 := by
  have := h.defS
  have := h.defT
  exact avg_nonneg (fun γ _ ↦ sq_nonneg _) (by show_over [move])

theorem avg_move_sq_le {x : V} (hx : x < N) : avg C (fun γ ↦ move S T x γ ^ 2) ≤ θ := by
  have hC : (0 : RatIn V) < C := by exact_mod_cast h.pos
  by_cases h₁ : S x = 0
  · rw [avg, div_le_iff₀ hC, isum_congr (G := fun γ ↦ zeta (T x γ) ^ 2)
      fun γ _ ↦ by simp [move, h₁]]
    exact h.sum_sq_le x hx h₁
  · rw [avg, isum_eq_zero fun γ _ ↦ by simp [move, h₁], _root_.zero_div]
    exact h.nonneg

omit h in
theorem move_pow_three (x γ : V) : move S T x γ ^ 3 = move S T x γ := by
  rw [move]
  split_ifs
  exacts [zeta_pow_three _, by norm_num]

theorem st_add {x n g : V} (hx : x < n) (γ : V) :
    st T C (g + pw C n * γ) x = st T C g x := by
  rw [st, st, dig_add_mul_of_lt h.pos hx]

theorem st_add_self {n g γ : V} (hg : g < pw C n) (hγ : γ < C) :
    st T C (g + pw C n * γ) n = T n γ := by
  rw [st, dig_add_mul_self h.pos hg hγ]

theorem st_le {n g x : V} (hn : n ≤ N) (hx : x < n) : st T C g x ≤ 2 :=
  h.le_two' x (hx.trans_le hn) _ (dig_lt h.pos _ _)

/-- The average for the new state, if we split off the last position. -/
theorem cav_st_succ {F : V → RatIn V} (hF : RatOver ⊤ fun v : Fin 1 → V ↦ F (v 0)) {n g γ : V}
    (hn : n < N) (hg : g < pw C n) (hγ : γ < C) :
    cav (st T C (g + pw C n * γ)) (n + 1) F =
      cav (st T C g) n (part₀ (S n) n F) + move S T n γ * cav (st T C g) n (part₁ (S n) n F) := by
  have hT := h.defT
  have h₁ : ∀ x < n + 1, st T C (g + pw C n * γ) x ≤ 2 :=
    fun x hx ↦ h.st_le (lt_iff_succ_le.mp hn) hx
  rw [cav_succ (by show_over [st]) hF h₁, h.st_add_self hg hγ,
    cav_congr (S' := st T C g) (G := fun u ↦ part₀ (S n) n F u + move S T n γ * part₁ (S n) n F u)
      (fun x hx ↦ h.st_add hx γ) ?_, cav_add, cav_mul_left]
  · show_over [st]
  · show_over
  · show_over [st]
  · show_over
  · show_over
  · intro u _
    by_cases hS : S n = 0
    · rw [move, ite_eq_left hS, hS]
      have h₀ : (1 : V) ≠ 0 := by simp
      have h₀' : (2 : V) ≠ 0 := by simp
      have h₀'' : (2 : V) ≠ 1 := by simp
      rcases le_two_iff_eq_zero_or_one_or_two.mp (h.le_two' n hn γ hγ) with h₂ | h₂ | h₂ <;>
        simp only [part₀, part₁, zeta, h₂, h₀, h₀', h₀'', h₀.symm, h₀'.symm, h₀''.symm, ite_true,
          ite_false] <;> ring
    · rw [h.eq_of_ne n hn hS γ hγ, move, ite_eq_right hS, zero_mul, add_zero]

/-! ### The second moment -/

omit h in
/-- The linear part of the change: every position `x` contributes the change of its state, times the
average of `F` with the sign of the value at `x`. -/
noncomputable def _root_.P0027.lin (S : V → V) (T : V → V → V) (C n : V) (a : V → RatIn V) (g : V) :
    RatIn V := isum (fun x ↦ move S T x (dig C g x) * a x) n

theorem lin_succ {a : V → RatIn V} (ha : RatOver ⊤ fun v : Fin 1 → V ↦ a (v 0)) {n g γ : V}
    (hg : g < pw C n) (hγ : γ < C) :
    lin S T C (n + 1) a (g + pw C n * γ) = lin S T C n a g + move S T n γ * a n := by
  have := h.defS
  have := h.defT
  rw [lin, isum_succ (by show_over [move]), dig_add_mul_self h.pos hg hγ, lin]
  exact congrArg (· + _) (isum_congr fun x hx ↦ by rw [dig_add_mul_of_lt h.pos hx])

theorem sq_cav_le {F : V → RatIn V} (hF : RatOver ⊤ fun v : Fin 1 → V ↦ F (v 0)) {n : V}
    (hn : n ≤ N) : cav S n F ^ 2 ≤ cav S n fun u ↦ F u ^ 2 := by
  have hS := h.defS
  have hpos : 0 < mass S n fun _ ↦ 1 := mass_one_pos hS fun x hx ↦ h.le_two x (hx.trans_le hn)
  have h₁ : mass S n F ^ 2 ≤ (mass S n fun _ ↦ 1) * mass S n fun u ↦ F u ^ 2 := by
    classical
    refine le_trans (le_of_eq ?_) ((sq_isum_mul_le (n := pw 2 n)
      (F := fun u ↦ if Agree S n u then 1 else 0) (G := fun u ↦ if Agree S n u then F u else 0)
        (by show_over) (by show_over)).trans (le_of_eq ?_))
    · refine congrArg (· ^ 2) (isum_congr fun u _ ↦ ?_)
      split_ifs <;> simp
    · refine congrArg₂ (· * ·) (isum_congr fun u _ ↦ ?_) (isum_congr fun u _ ↦ ?_)
      all_goals split_ifs <;> simp
  rw [cav, cav, div_pow, div_le_div_iff₀ (by positivity) hpos]
  calc _ ≤ ((mass S n fun _ ↦ 1) * mass S n fun u ↦ F u ^ 2) * mass S n fun _ ↦ 1 := by gcongr
    _ = _ := by ring

omit h in
theorem _root_.P0027.cav_zero {S : V → V} (F : V → RatIn V) : cav S 0 F = F 0 := by
  have : ∀ u, Agree S 0 u := fun u x hx ↦ by simp at hx
  have h₁ (G : V → RatIn V) : mass S 0 G = G 0 := by
    rw [mass, pw_zero, isum_eq (T := fun i ↦ if i = 0 then 0 else G 0)]
    · simp
    · show_over
    · simp
    · intro i hi
      obtain rfl : i = 0 := by simpa using hi
      simp [this]
  rw [cav, h₁, h₁, _root_.div_one]

/-- The two halves of a function, with codes. -/
theorem exists_halves {n : V} (hn : n < N) (s : V) : ∃ s₀ s₁,
    (∀ g < pw C n, ∀ γ < C, cav (st T C (g + pw C n * γ)) (n + 1) (dec s) =
      cav (st T C g) n (dec s₀) + move S T n γ * cav (st T C g) n (dec s₁)) ∧
    cav S (n + 1) (dec s) = cav S n (dec s₀) ∧
    cav S (n + 1) (fun u ↦ dec s u ^ 2) =
      cav S n (fun u ↦ dec s₀ u ^ 2) + cav S n (fun u ↦ dec s₁ u ^ 2) ∧
    (∀ x < n, cav S (n + 1) (fun u ↦ dec s u * sgn u x) =
      cav S n fun u ↦ dec s₀ u * sgn u x) ∧
    (S n = 0 → cav S (n + 1) (fun u ↦ dec s u * sgn u n) = cav S n (dec s₁)) ∧
    ((∀ u < pw 2 (n + 1), 0 ≤ dec s u ∧ dec s u ≤ 1) → ∀ u < pw 2 n,
      (0 ≤ dec s₀ u + dec s₁ u ∧ dec s₀ u + dec s₁ u ≤ 1) ∧
        0 ≤ dec s₀ u - dec s₁ u ∧ dec s₀ u - dec s₁ u ≤ 1) := by
  have hS := h.defS
  have hle : ∀ x < n + 1, S x ≤ 2 := fun x hx ↦ h.le_two x (hx.trans_le (lt_iff_succ_le.mp hn))
  obtain ⟨s₀, h₀⟩ := exists_dec (F := part₀ (S n) n (dec s)) (by show_over) (pw 2 n)
  obtain ⟨s₁, h₁⟩ := exists_dec (F := part₁ (S n) n (dec s)) (by show_over) (pw 2 n)
  refine ⟨s₀, s₁, fun g hg γ hγ ↦ ?_, ?_, ?_, fun x hx ↦ ?_, fun h₂ ↦ ?_, fun h₂ u hu ↦ ?_⟩
  · rw [h.cav_st_succ (by show_over) hn hg hγ, cav_congr (fun _ _ ↦ rfl) h₀,
      cav_congr (fun _ _ ↦ rfl) h₁]
  · rw [cav_succ hS (by show_over) hle, cav_congr (fun _ _ ↦ rfl) h₀]
  · rw [cav_sq_succ hS (by show_over) hle]
    exact congrArg₂ (· + ·) (cav_congr (fun _ _ ↦ rfl) fun u hu ↦ by rw [h₀ u hu])
      (cav_congr (fun _ _ ↦ rfl) fun u hu ↦ by rw [h₁ u hu])
  · rw [cav_sgn_of_lt hS (by show_over) hle hx]
    exact cav_congr (fun _ _ ↦ rfl) fun u hu ↦ by rw [h₀ u hu]
  · rw [cav_sgn_self hS (by show_over) hle h₂, cav_congr (fun _ _ ↦ rfl) h₁]
  · have h₃ := h₂ u (hu.trans_le (pw_mono (by simp) (by simp)))
    have h₄ := h₂ (u + pw 2 n) (by
      rw [pw_succ, mul_two]; simpa using hu)
    rw [h₀ u hu, h₁ u hu]
    simp only [part₀, part₁]
    split_ifs <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

open Classical in
/-- The estimates for the second moments, for a function that is given by its code. The third one is
the main point: the change of the average is linear, up to an error that is of second order. -/
theorem second_moment_dec (n : V) (hn : n ≤ N) (s : V) :
    avg (pw C n) (fun g ↦ cav (st T C g) n (dec s) ^ 2) ≤ cav S n (fun u ↦ dec s u ^ 2) ∧
    avg (pw C n) (fun g ↦ (cav (st T C g) n (dec s) - cav S n (dec s)) ^ 2) ≤
      θ * cav S n (fun u ↦ dec s u ^ 2) ∧
    avg (pw C n) (fun g ↦ (cav (st T C g) n (dec s) - cav S n (dec s) -
      lin S T C n (fun x ↦ cav S n fun u ↦ dec s u * sgn u x) g) ^ 2) ≤
        θ ^ 2 * cav S n (fun u ↦ dec s u ^ 2) ∧
    isum (fun x ↦ if S x = 0 then cav S n (fun u ↦ dec s u * sgn u x) ^ 2 else 0) n ≤
      cav S n (fun u ↦ dec s u ^ 2) := by
  have hS := h.defS
  have hT := h.defT
  refine PredOver.ind (P := fun n ↦ n ≤ N → ∀ s,
    avg (pw C n) (fun g ↦ cav (st T C g) n (dec s) ^ 2) ≤ cav S n (fun u ↦ dec s u ^ 2) ∧
    avg (pw C n) (fun g ↦ (cav (st T C g) n (dec s) - cav S n (dec s)) ^ 2) ≤
      θ * cav S n (fun u ↦ dec s u ^ 2) ∧
    avg (pw C n) (fun g ↦ (cav (st T C g) n (dec s) - cav S n (dec s) -
      lin S T C n (fun x ↦ cav S n fun u ↦ dec s u * sgn u x) g) ^ 2) ≤
        θ ^ 2 * cav S n (fun u ↦ dec s u ^ 2) ∧
    isum (fun x ↦ if S x = 0 then cav S n (fun u ↦ dec s u * sgn u x) ^ 2 else 0) n ≤
      cav S n (fun u ↦ dec s u ^ 2)) (by show_over [st, lin, move]) ?_ ?_ n hn s
  · intro _ s
    have h₁ (F : V → RatIn V) (hF : RatOver ⊤ fun v : Fin 1 → V ↦ F (v 0)) : avg 1 F = F 0 := by
      rw [avg, isum_one hF, RatIn.of_one, _root_.div_one]
    simp only [pw_zero, cav_zero, lin, isum_zero, _root_.sub_self]
    rw [avg_const (by simp), avg_const (by simp)]
    have h₂ := sq_nonneg (dec s (0 : V))
    exact ⟨le_rfl, by simpa using mul_nonneg h.nonneg h₂,
      by simpa using mul_nonneg (sq_nonneg θ) h₂, h₂⟩
  · intro n ih hn s
    have hn' : n < N := succ_le_iff_lt.mp hn
    obtain ⟨s₀, s₁, h₁, h₂, h₃, h₄, h₅, -⟩ := h.exists_halves hn' s
    obtain ⟨a₁, a₂, a₃, a₄⟩ := ih hn'.le s₀
    obtain ⟨b₁, b₂, -, -⟩ := ih hn'.le s₁
    have hz0 := h.avg_move hn'
    have hθ := h.avg_move_sq_le hn'
    have hθ0 := h.avg_move_sq_nonneg n
    have hθ1 : θ ≤ 1 := by linarith [h.le_one, h.nonneg]
    set Θ := avg C fun γ ↦ move S T n γ ^ 2
    have hz : RatOver ⊤ fun v : Fin 1 → V ↦ move S T n (v 0) := by show_over [move]
    have hn0 : ∀ x < n, S x ≤ 2 := fun x hx ↦ h.le_two x (hx.trans hn')
    have hb0 : 0 ≤ avg (pw C n) fun g ↦ cav (st T C g) n (dec s₁) ^ 2 :=
      avg_nonneg (fun _ _ ↦ sq_nonneg _) (by show_over [st])
    have hb0' : 0 ≤ avg (pw C n) fun g ↦ (cav (st T C g) n (dec s₁) - cav S n (dec s₁)) ^ 2 :=
      avg_nonneg (fun _ _ ↦ sq_nonneg _) (by show_over [st])
    have hc0 : 0 ≤ cav S n fun u ↦ dec s₁ u ^ 2 :=
      cav_nonneg hS (by show_over) fun _ _ _ ↦ sq_nonneg _
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [avg_pw_succ (by show_over [st]), h₃,
        avg_congr (G := fun γ ↦ avg (pw C n) fun g ↦ (cav (st T C g) n (dec s₀) +
          move S T n γ * cav (st T C g) n (dec s₁)) ^ 2)
            fun γ hγ ↦ avg_congr fun g hg ↦ by rw [h₁ g hg γ hγ],
        avg_linear_sq h.pos hz0 (by show_over [st]) (by show_over [st]) hz]
      nlinarith
    · rw [avg_pw_succ (by show_over [st]), h₃, h₂,
        avg_congr (G := fun γ ↦ avg (pw C n) fun g ↦
          ((cav (st T C g) n (dec s₀) - cav S n (dec s₀)) +
            move S T n γ * cav (st T C g) n (dec s₁)) ^ 2)
              fun γ hγ ↦ avg_congr fun g hg ↦ by rw [h₁ g hg γ hγ]; ring,
        avg_linear_sq h.pos hz0 (by show_over [st]) (by show_over [st]) hz]
      nlinarith [mul_le_mul hθ b₁ hb0 h.nonneg]
    · have hl (g : V) (hg : g < pw C n) (γ : V) (hγ : γ < C) :
          lin S T C (n + 1) (fun x ↦ cav S (n + 1) fun u ↦ dec s u * sgn u x) (g + pw C n * γ) =
            lin S T C n (fun x ↦ cav S n fun u ↦ dec s₀ u * sgn u x) g +
              move S T n γ * cav S n (dec s₁) := by
        rw [h.lin_succ (by show_over) hg hγ]
        congr 1
        · exact isum_congr fun x hx ↦ by simp only [h₄ x hx]
        · by_cases hSn : S n = 0
          · simp only [h₅ hSn]
          · simp [move, hSn]
      rw [avg_pw_succ (by show_over [st, lin, move]), h₃, h₂,
        avg_congr (G := fun γ ↦ avg (pw C n) fun g ↦
          ((cav (st T C g) n (dec s₀) - cav S n (dec s₀) -
            lin S T C n (fun x ↦ cav S n fun u ↦ dec s₀ u * sgn u x) g) +
              move S T n γ * (cav (st T C g) n (dec s₁) - cav S n (dec s₁))) ^ 2)
                fun γ hγ ↦ avg_congr fun g hg ↦ by rw [h₁ g hg γ hγ, hl g hg γ hγ]; ring,
        avg_linear_sq h.pos hz0 (by show_over [st, lin, move]) (by show_over [st]) hz]
      nlinarith [mul_le_mul hθ b₂ hb0' h.nonneg]
    · have h₆ : isum (fun x ↦ if S x = 0 then
          cav S (n + 1) (fun u ↦ dec s u * sgn u x) ^ 2 else 0) n =
            isum (fun x ↦ if S x = 0 then cav S n (fun u ↦ dec s₀ u * sgn u x) ^ 2 else 0) n :=
        isum_congr fun x hx ↦ by simp only [h₄ x hx]
      have h₇ := h.sq_cav_le (F := dec s₁) (by show_over) hn'.le
      rw [isum_succ, h₆, h₃]
      refine add_le_add a₄ ?_
      split_ifs with hSn
      · rwa [h₅ hSn]
      · exact hc0

/-! ### The fourth moment of the linear part -/

/-- The second and the fourth moment of the linear part. -/
theorem lin_moments {a : V → RatIn V} (ha : RatOver ⊤ fun v : Fin 1 → V ↦ a (v 0)) {n : V}
    (hn : n ≤ N) :
    avg (pw C n) (fun g ↦ lin S T C n a g ^ 2) =
      isum (fun x ↦ avg C (fun γ ↦ move S T x γ ^ 2) * a x ^ 2) n ∧
    avg (pw C n) (fun g ↦ lin S T C n a g ^ 4) ≤
      3 * isum (fun x ↦ avg C (fun γ ↦ move S T x γ ^ 2) * a x ^ 2) n ^ 2 +
        isum (fun x ↦ avg C (fun γ ↦ move S T x γ ^ 2) * a x ^ 4) n := by
  have hS := h.defS
  have hT := h.defT
  refine PredOver.ind (P := fun n ↦ n ≤ N →
    avg (pw C n) (fun g ↦ lin S T C n a g ^ 2) =
      isum (fun x ↦ avg C (fun γ ↦ move S T x γ ^ 2) * a x ^ 2) n ∧
    avg (pw C n) (fun g ↦ lin S T C n a g ^ 4) ≤
      3 * isum (fun x ↦ avg C (fun γ ↦ move S T x γ ^ 2) * a x ^ 2) n ^ 2 +
        isum (fun x ↦ avg C (fun γ ↦ move S T x γ ^ 2) * a x ^ 4) n)
    (by show_over [lin, move]) ?_ ?_ n hn
  · intro _
    simp only [lin, isum_zero]
    rw [avg_const (pw_pos h.pos _), avg_const (pw_pos h.pos _)]
    simp
  · intro n ih hn
    have hn' : n < N := succ_le_iff_lt.mp hn
    obtain ⟨h₁, h₂⟩ := ih hn'.le
    have hz0 := h.avg_move hn'
    have hθ0 := h.avg_move_sq_nonneg n
    have hz : RatOver ⊤ fun v : Fin 1 → V ↦ move S T n (v 0) := by show_over [move]
    rw [avg_pw_succ (by show_over [lin, move]), avg_pw_succ (by show_over [lin, move]),
      isum_succ (by show_over [move]), isum_succ (by show_over [move]),
      avg_congr (G := fun γ ↦ avg (pw C n) fun g ↦ (lin S T C n a g + move S T n γ * a n) ^ 2)
        fun γ hγ ↦ avg_congr fun g hg ↦ by rw [h.lin_succ ha hg hγ],
      avg_congr (F := fun γ ↦ avg (pw C n) fun g ↦ lin S T C (n + 1) a (g + pw C n * γ) ^ 4)
        (G := fun γ ↦ avg (pw C n) fun g ↦ (lin S T C n a g + move S T n γ * a n) ^ 4)
          fun γ hγ ↦ avg_congr fun g hg ↦ by rw [h.lin_succ ha hg hγ],
      avg_linear_sq h.pos hz0 (by show_over [lin, move]) (.const _) hz,
      avg_linear_pow_four h.pos hz0 (fun γ _ ↦ move_pow_three n γ) _ (by show_over [lin, move]) hz
        (pw_pos h.pos n), avg_const (pw_pos h.pos n), h₁]
    refine ⟨rfl, ?_⟩
    have h₃ := sq_nonneg (avg C (fun γ ↦ move S T n γ ^ 2) * a n ^ 2)
    nlinarith

/-! ### Small events -/

omit h in
theorem pow_four_add_le {t₁ t₂ x₁ x₂ w₁ w₂ : RatIn V} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (h₁ : t₁ ^ 4 ≤ x₁ ^ 3 * w₁) (h₂ : t₂ ^ 4 ≤ x₂ ^ 3 * w₂) :
    (t₁ + t₂) ^ 4 ≤ (x₁ + x₂) ^ 3 * (w₁ + w₂) := by
  have key {t x w : RatIn V} (hx : 0 ≤ x) (h : t ^ 4 ≤ x ^ 3 * w) (hw : 0 ≤ w) :
      ∃ a, t = x * a ∧ x * a ^ 4 ≤ w := by
    rcases hx.eq_or_lt with rfl | hx
    · refine ⟨0, ?_, by simpa⟩
      have : t ^ 4 = 0 := le_antisymm (by simpa using h) (by positivity)
      simpa using this
    · refine ⟨t / x, by field_simp, ?_⟩
      rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      calc x * t ^ 4 ≤ x * (x ^ 3 * w) := by gcongr
        _ = w * x ^ 4 := by ring
  obtain ⟨a, rfl, ha⟩ := key hx₁ h₁ hw₁
  obtain ⟨b, rfl, hb⟩ := key hx₂ h₂ hw₂
  have h₃ : (x₁ * a + x₂ * b) ^ 2 ≤ (x₁ + x₂) * (x₁ * a ^ 2 + x₂ * b ^ 2) := by
    nlinarith [mul_nonneg (mul_nonneg hx₁ hx₂) (sq_nonneg (a - b))]
  have h₄ : (x₁ * a ^ 2 + x₂ * b ^ 2) ^ 2 ≤ (x₁ + x₂) * (x₁ * a ^ 4 + x₂ * b ^ 4) := by
    nlinarith [mul_nonneg (mul_nonneg hx₁ hx₂) (sq_nonneg (a ^ 2 - b ^ 2))]
  have hx : 0 ≤ x₁ + x₂ := add_nonneg hx₁ hx₂
  calc (x₁ * a + x₂ * b) ^ 4 = ((x₁ * a + x₂ * b) ^ 2) ^ 2 := by ring
    _ ≤ ((x₁ + x₂) * (x₁ * a ^ 2 + x₂ * b ^ 2)) ^ 2 := by gcongr
    _ = (x₁ + x₂) ^ 2 * (x₁ * a ^ 2 + x₂ * b ^ 2) ^ 2 := by ring
    _ ≤ (x₁ + x₂) ^ 2 * ((x₁ + x₂) * (x₁ * a ^ 4 + x₂ * b ^ 4)) := by gcongr
    _ = (x₁ + x₂) ^ 3 * (x₁ * a ^ 4 + x₂ * b ^ 4) := by ring
    _ ≤ _ := by gcongr

omit h in
theorem avg_sub_sq {H z : V → RatIn V} (hH : RatOver ⊤ fun v : Fin 1 → V ↦ H (v 0))
    (hz : RatOver ⊤ fun v : Fin 1 → V ↦ z (v 0)) (hC : 0 < C) (m p : RatIn V) :
    avg C (fun γ ↦ (H γ - m - p * z γ) ^ 2) = avg C (fun γ ↦ H γ ^ 2) - 2 * m * avg C H -
      2 * p * avg C (fun γ ↦ z γ * H γ) + p ^ 2 * avg C (fun γ ↦ z γ ^ 2) +
        2 * m * p * avg C z + m ^ 2 := by
  have h₁ : avg C (fun γ ↦ (H γ - m - p * z γ) ^ 2) = avg C (fun γ ↦ H γ ^ 2 +
      (-(2 * m)) * H γ + (-(2 * p)) * (z γ * H γ) + p ^ 2 * z γ ^ 2 + (2 * m * p) * z γ +
        m ^ 2) := avg_congr fun γ _ ↦ by ring
  rw [h₁, avg_add, avg_add, avg_add, avg_add, avg_add, avg_mul_left, avg_mul_left, avg_mul_left,
    avg_mul_left, avg_const hC]
  ring

/-- An inequality for one position. -/
theorem sq_avg_add_le {H : V → RatIn V} (hH : RatOver ⊤ fun v : Fin 1 → V ↦ H (v 0)) {x : V}
    (hx : x < N) : avg C H ^ 2 + 3 * avg C (fun γ ↦ move S T x γ * H γ) ^ 2 ≤
      avg C fun γ ↦ H γ ^ 2 := by
  have hS := h.defS
  have hT := h.defT
  have hz : RatOver ⊤ fun v : Fin 1 → V ↦ move S T x (v 0) := by show_over [move]
  set m := avg C H
  set q := avg C fun γ ↦ move S T x γ * H γ
  have h₁ : 0 ≤ avg C fun γ ↦ (H γ - m - 3 * q * move S T x γ) ^ 2 :=
    avg_nonneg (fun _ _ ↦ sq_nonneg _) (by show_over [move])
  rw [avg_sub_sq hH hz h.pos, h.avg_move hx] at h₁
  have h₃ := h.avg_move_sq_le hx
  have h₄ := h.le_one
  nlinarith [mul_le_mul_of_nonneg_left h₃ (sq_nonneg q),
    mul_le_mul_of_nonneg_left h₄ (sq_nonneg q)]

/-- An estimate for small events: the average of the product of `h` and any function `t` of the
colouring. Here `h g` is the average of `F` for the new state that is given by `g`, and the
functions `F` and `t` are given by their codes. For `t = h` we get an estimate for the mean square
of `h`. -/
theorem avg_mul_pow_four_le_dec (n : V) (hn : n ≤ N) (s t : V)
    (hs : ∀ u < pw 2 n, 0 ≤ dec s u ∧ dec s u ≤ 1) :
    avg (pw C n) (fun g ↦ cav (st T C g) n (dec s) * dec t g) ^ 4 ≤
      cav S n (dec s) ^ 3 * avg (pw C n) (fun g ↦ dec t g ^ 2) ^ 2 := by
  have hS := h.defS
  have hT := h.defT
  refine PredOver.ind (P := fun n ↦ n ≤ N → ∀ s t, (∀ u < pw 2 n, 0 ≤ dec s u ∧ dec s u ≤ 1) →
    avg (pw C n) (fun g ↦ cav (st T C g) n (dec s) * dec t g) ^ 4 ≤
      cav S n (dec s) ^ 3 * avg (pw C n) (fun g ↦ dec t g ^ 2) ^ 2) (by show_over [st])
        ?_ ?_ n hn s t hs
  · intro _ s t hs
    have h₁ (F : V → RatIn V) (hF : RatOver ⊤ fun v : Fin 1 → V ↦ F (v 0)) : avg 1 F = F 0 := by
      rw [avg, isum_one hF, RatIn.of_one, _root_.div_one]
    simp only [pw_zero, cav_zero]
    rw [h₁ _ (by show_over), h₁ _ (by show_over)]
    obtain ⟨h₂, h₃⟩ := hs 0 (by simp)
    have h₄ : 0 ≤ dec t (0 : V) ^ 4 := by positivity
    calc (dec s 0 * dec t 0) ^ 4 = dec s 0 ^ 3 * (dec s 0 * dec t 0 ^ 4) := by ring
      _ ≤ dec s 0 ^ 3 * (1 * dec t 0 ^ 4) := by gcongr
      _ = _ := by ring
  · intro n ih hn s t hs
    have hn' : n < N := succ_le_iff_lt.mp hn
    have hn0 : ∀ x < n, S x ≤ 2 := fun x hx ↦ h.le_two x (hx.trans hn')
    obtain ⟨s₀, s₁, h₁, h₂, -, -, -, h₃⟩ := h.exists_halves hn' s
    have h₃ := h₃ hs
    have hz : RatOver ⊤ fun v : Fin 1 → V ↦ move S T n (v 0) := by show_over [move]
    -- the two averages over the colour of the last position
    let H₀ (g : V) : RatIn V := avg C fun γ ↦ dec t (g + pw C n * γ)
    let H₁ (g : V) : RatIn V := avg C fun γ ↦ move S T n γ * dec t (g + pw C n * γ)
    have hH₀ : RatOver ⊤ fun v : Fin 1 → V ↦ H₀ (v 0) := by show_over
    have hH₁ : RatOver ⊤ fun v : Fin 1 → V ↦ H₁ (v 0) := by show_over [move]
    obtain ⟨p, hp⟩ := exists_dec (F := fun u ↦ dec s₀ u + dec s₁ u) (by show_over) (pw 2 n)
    obtain ⟨q, hq⟩ := exists_dec (F := fun u ↦ dec s₀ u - dec s₁ u) (by show_over) (pw 2 n)
    obtain ⟨p', hp'⟩ := exists_dec (F := fun g ↦ H₀ g + H₁ g) (by show_over) (pw C n)
    obtain ⟨q', hq'⟩ := exists_dec (F := fun g ↦ H₀ g - H₁ g) (by show_over) (pw C n)
    have h₄ := ih hn'.le p p' fun u hu ↦ by rw [hp u hu]; exact (h₃ u hu).1
    have h₅ := ih hn'.le q q' fun u hu ↦ by rw [hq u hu]; exact (h₃ u hu).2
    set A : V → RatIn V := fun g ↦ cav (st T C g) n (dec s₀) with hA
    set B : V → RatIn V := fun g ↦ cav (st T C g) n (dec s₁) with hB
    have hA' : RatOver ⊤ fun v : Fin 1 → V ↦ A (v 0) := by show_over [st]
    have hB' : RatOver ⊤ fun v : Fin 1 → V ↦ B (v 0) := by show_over [st]
    have hcp (S' : V → V) (hS' : FunOver ⊤ fun v : Fin 1 → V ↦ S' (v 0)) :
        cav S' n (dec p) = cav S' n (dec s₀) + cav S' n (dec s₁) := by
      rw [cav_congr (fun _ _ ↦ rfl) hp, cav_add hS' (by show_over) (by show_over)]
    have hcq (S' : V → V) (hS' : FunOver ⊤ fun v : Fin 1 → V ↦ S' (v 0)) :
        cav S' n (dec q) = cav S' n (dec s₀) - cav S' n (dec s₁) := by
      rw [cav_congr (G := fun u ↦ dec s₀ u + (-1) * dec s₁ u) (fun _ _ ↦ rfl)
        fun u hu ↦ by rw [hq u hu]; ring, cav_add hS' (by show_over) (by show_over),
          cav_mul_left hS' (by show_over)]
      ring
    -- the left-hand side
    have e₁ : avg (pw C (n + 1)) (fun g ↦ cav (st T C g) (n + 1) (dec s) * dec t g) =
        (avg (pw C n) (fun g ↦ cav (st T C g) n (dec p) * dec p' g) +
          avg (pw C n) (fun g ↦ cav (st T C g) n (dec q) * dec q' g)) / 2 := by
      have e₂ : avg (pw C (n + 1)) (fun g ↦ cav (st T C g) (n + 1) (dec s) * dec t g) =
          avg C fun γ ↦ avg (pw C n) fun g ↦
            (A g + move S T n γ * B g) * dec t (g + pw C n * γ) := by
        rw [avg_pw_succ (by show_over [st])]
        exact avg_congr fun γ hγ ↦ avg_congr fun g hg ↦ by rw [h₁ g hg γ hγ]
      have e₃ (g : V) : avg C (fun γ ↦ (A g + move S T n γ * B g) * dec t (g + pw C n * γ)) =
          A g * H₀ g + B g * H₁ g := by
        rw [← avg_mul_left, ← avg_mul_left (hF := by show_over [move]), ← avg_add
          (hG := by show_over [move])]
        exact avg_congr fun γ _ ↦ by ring
      rw [e₂, avg_comm (by show_over [move]), avg_congr fun g _ ↦ e₃ g, ← avg_add
        (hF := by show_over [st]) (hG := by show_over [st]), div_eq_inv_mul, ← avg_mul_left
          (hF := by show_over [st])]
      refine avg_congr fun g hg ↦ ?_
      rw [hcp _ (by show_over [st]), hcq _ (by show_over [st]), hp' g hg, hq' g hg]
      ring
    -- the averages of the squares
    set P := avg (pw C n) fun g ↦ H₀ g ^ 2
    set Q := avg (pw C n) fun g ↦ H₁ g ^ 2
    set R := avg (pw C n) fun g ↦ H₀ g * H₁ g
    have hP : 0 ≤ P := avg_nonneg fun _ _ ↦ sq_nonneg _
    have hQ : 0 ≤ Q := avg_nonneg fun _ _ ↦ sq_nonneg _
    have hR : R ^ 2 ≤ P * Q := sq_avg_mul_le
    have e₄ : avg (pw C n) (fun g ↦ dec p' g ^ 2) = P + Q + 2 * R := by
      rw [← avg_mul_left, ← avg_add, ← avg_add]
      exact avg_congr fun g hg ↦ by rw [hp' g hg]; ring
    have e₅ : avg (pw C n) (fun g ↦ dec q' g ^ 2) = P + Q + (-2) * R := by
      rw [← avg_mul_left, ← avg_add, ← avg_add]
      exact avg_congr fun g hg ↦ by rw [hq' g hg]; ring
    have e₆ : P + 3 * Q ≤ avg (pw C (n + 1)) fun g ↦ dec t g ^ 2 := by
      rw [avg_pw_succ, avg_comm, ← avg_mul_left, ← avg_add]
      exact avg_le_avg fun g _ ↦ h.sq_avg_add_le (by show_over) hn'
    have hx₁ : 0 ≤ cav S n (dec p) := cav_nonneg hS (by show_over) fun u hu _ ↦ by
      rw [hp u hu]; exact (h₃ u hu).1.1
    have hx₂ : 0 ≤ cav S n (dec q) := cav_nonneg hS (by show_over) fun u hu _ ↦ by
      rw [hq u hu]; exact (h₃ u hu).2.1
    have key := pow_four_add_le hx₁ hx₂ (sq_nonneg _) (sq_nonneg _) h₄ h₅
    have e₇ : cav S n (dec p) + cav S n (dec q) = 2 * cav S n (dec s₀) := by
      rw [hcp S hS, hcq S hS]; ring
    have hx₀ : 0 ≤ cav S n (dec s₀) := by linarith
    rw [e₇, e₄, e₅] at key
    rw [e₁, h₂, div_pow, div_le_iff₀ (by positivity)]
    refine key.trans ?_
    have h₆ : (P + Q + 2 * R) ^ 2 + (P + Q + (-2) * R) ^ 2 ≤
        2 * avg (pw C (n + 1)) (fun g ↦ dec t g ^ 2) ^ 2 := by
      have : (P + 3 * Q) ^ 2 ≤ avg (pw C (n + 1)) (fun g ↦ dec t g ^ 2) ^ 2 := by gcongr
      nlinarith [mul_nonneg hP hQ, sq_nonneg Q]
    calc (2 * cav S n (dec s₀)) ^ 3 * ((P + Q + 2 * R) ^ 2 + (P + Q + (-2) * R) ^ 2) ≤
        (2 * cav S n (dec s₀)) ^ 3 * (2 * avg (pw C (n + 1)) (fun g ↦ dec t g ^ 2) ^ 2) := by
          gcongr
      _ = _ := by ring

end Moves

end P0027
