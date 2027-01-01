module

public import Formalized.P0027.Cube

/-!
# P0027: averages with prescribed values

The numbers `u < 2 ^ n` stand for the functions from `{0, …, n - 1}` to `{0, 1}`. We call the
numbers `x < n` *positions*. A *state* `S x ∈ {0, 1, 2}` of the position `x` says what is prescribed
for the value of `u` at `x`: nothing if `S x = 0`, the value `0` if `S x = 1`, and the value `1` if
`S x = 2`. Then `P0027.cav S n F` is the average of `F u` over all `u < 2 ^ n` that have the
prescribed values. These are the product measures of Section 5 of the paper that we need.

All proofs about these averages are inductions on the number of positions. For the step we split off
the last position.

* `P0027.part₀ S n F` and `P0027.part₁ S n F`: half of the sum and half of the difference of the two
  functions that we get from `F` if we fix the value at the position `n`.
* `P0027.cav_succ`, `P0027.cav_sq_succ`: the average of `F` and of its square, in terms of these
  two functions.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0027

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] {K : Submodel V} {k l : ℕ}

/-! ### Functions with a tuple of parameters -/

theorem PredOver.curry {P : V → (Fin k → V) → Prop}
    (hP : PredOver K fun w : Fin (k + 1) → V ↦ P (w 0) (w ∘ Fin.succ)) {a : (Fin l → V) → V}
    {G : (Fin l → V) → Fin k → V} (ha : FunOver K a) (hG : ∀ j, FunOver K fun w ↦ G w j) :
    PredOver K fun w ↦ P (a w) (G w) :=
  hP.comp (F := fun w ↦ a w :> G w) (.vecCons ha hG)

theorem FunOver.curry {S : V → (Fin k → V) → V}
    (hS : FunOver K fun w : Fin (k + 1) → V ↦ S (w 0) (w ∘ Fin.succ)) {a : (Fin l → V) → V}
    {G : (Fin l → V) → Fin k → V} (ha : FunOver K a) (hG : ∀ j, FunOver K fun w ↦ G w j) :
    FunOver K fun w ↦ S (a w) (G w) :=
  hS.comp (F := fun w ↦ a w :> G w) (.vecCons ha hG)

theorem RatOver.curry {F : V → (Fin k → V) → RatIn V}
    (hF : RatOver K fun w : Fin (k + 1) → V ↦ F (w 0) (w ∘ Fin.succ)) {a : (Fin l → V) → V}
    {G : (Fin l → V) → Fin k → V} (ha : FunOver K a) (hG : ∀ j, FunOver K fun w ↦ G w j) :
    RatOver K fun w ↦ F (a w) (G w) :=
  hF.comp (G := fun w ↦ a w :> G w) (FunOver.vecCons ha hG)

/-! ### Definitions -/

/-- The number `u` has the values that are prescribed by the states `S x` for `x < n`. -/
def Agree (S : V → V) (n u : V) : Prop := ∀ x < n, S x = 0 ∨ S x = dig 2 u x + 1

open Classical in
/-- The sum of `F u` over all `u < 2 ^ n` with the prescribed values. -/
noncomputable def mass (S : V → V) (n : V) (F : V → RatIn V) : RatIn V :=
  isum (fun u ↦ if Agree S n u then F u else 0) (pw 2 n)

/-- The average of `F u` over all `u < 2 ^ n` with the prescribed values. -/
noncomputable def cav (S : V → V) (n : V) (F : V → RatIn V) : RatIn V :=
  mass S n F / mass S n fun _ ↦ 1

/-- The value at the position `x` with a sign: `1` for the value `1`, and `-1` for the
value `0`. -/
noncomputable def sgn (u x : V) : RatIn V := 2 * ((dig 2 u x : V) : RatIn V) - 1

@[definable_rule]
protected theorem RatOver.sgn {f g : (Fin k → V) → V} (hf : FunOver K f) (hg : FunOver K g) :
    RatOver K fun v ↦ sgn (f v) (g v) := by show_over [sgn]

@[definable_rule]
protected theorem PredOver.agree {S : V → (Fin k → V) → V} {N U : (Fin k → V) → V}
    (hS : FunOver K fun w : Fin (k + 1) → V ↦ S (w 0) (w ∘ Fin.succ)) (hN : FunOver K N)
    (hU : FunOver K U) : PredOver K fun v ↦ Agree (fun x ↦ S x v) (N v) (U v) := by
  have hN' : FunOver K fun w : Fin (k + 1) → V ↦ N (w ∘ Fin.succ) :=
    hN.comp (F := fun w : Fin (k + 1) → V ↦ w ∘ Fin.succ) fun j ↦ .proj j.succ
  have hU' : FunOver K fun w : Fin (k + 1) → V ↦ U (w ∘ Fin.succ) :=
    hU.comp (F := fun w : Fin (k + 1) → V ↦ w ∘ Fin.succ) fun j ↦ .proj j.succ
  show_over [Agree]

@[definable_rule]
protected theorem RatOver.mass {S : V → (Fin k → V) → V} {N : (Fin k → V) → V}
    {F : V → (Fin k → V) → RatIn V}
    (hS : FunOver K fun w : Fin (k + 1) → V ↦ S (w 0) (w ∘ Fin.succ)) (hN : FunOver K N)
    (hF : RatOver K fun w : Fin (k + 1) → V ↦ F (w 0) (w ∘ Fin.succ)) :
    RatOver K fun v ↦ mass (fun x ↦ S x v) (N v) (fun u ↦ F u v) := by
  have hN' : FunOver K fun w : Fin (k + 1) → V ↦ N (w ∘ Fin.succ) :=
    hN.comp (F := fun w : Fin (k + 1) → V ↦ w ∘ Fin.succ) fun j ↦ .proj j.succ
  show_over [mass, hS.curry]

@[definable_rule]
protected theorem RatOver.cav {S : V → (Fin k → V) → V} {N : (Fin k → V) → V}
    {F : V → (Fin k → V) → RatIn V}
    (hS : FunOver K fun w : Fin (k + 1) → V ↦ S (w 0) (w ∘ Fin.succ)) (hN : FunOver K N)
    (hF : RatOver K fun w : Fin (k + 1) → V ↦ F (w 0) (w ∘ Fin.succ)) :
    RatOver K fun v ↦ cav (fun x ↦ S x v) (N v) (fun u ↦ F u v) := by
  show_over [cav]

open Classical in
/-- Half of the sum of the two functions that we get from `F` if we fix the value at the position
`n`. If the state `s` of the position prescribes a value, then this is the function for this
value. -/
noncomputable def part₀ (s n : V) (F : V → RatIn V) (u : V) : RatIn V :=
  if s = 0 then (F u + F (u + pw 2 n)) / 2 else if s = 1 then F u else F (u + pw 2 n)

open Classical in
/-- Half of the difference of the two functions that we get from `F` if we fix the value at the
position `n`. If the state `s` of the position prescribes a value, then this is `0`. -/
noncomputable def part₁ (s n : V) (F : V → RatIn V) (u : V) : RatIn V :=
  if s = 0 then (F (u + pw 2 n) - F u) / 2 else 0

section

variable {s N U : (Fin k → V) → V} {F : V → (Fin k → V) → RatIn V}

@[definable_rule]
protected theorem RatOver.part₀ (hs : FunOver K s) (hN : FunOver K N)
    (hF : RatOver K fun w : Fin (k + 1) → V ↦ F (w 0) (w ∘ Fin.succ)) (hU : FunOver K U) :
    RatOver K fun v ↦ part₀ (s v) (N v) (fun u ↦ F u v) (U v) := by
  show_over [part₀, hF.curry]

@[definable_rule]
protected theorem RatOver.part₁ (hs : FunOver K s) (hN : FunOver K N)
    (hF : RatOver K fun w : Fin (k + 1) → V ↦ F (w 0) (w ∘ Fin.succ)) (hU : FunOver K U) :
    RatOver K fun v ↦ part₁ (s v) (N v) (fun u ↦ F u v) (U v) := by
  show_over [part₁, hF.curry]

end

/-! ### Rules -/

section

variable {S S' : V → V} {F G : V → RatIn V} {n u x : V}

theorem agree_congr (h : ∀ x < n, S x = S' x) : Agree S n u ↔ Agree S' n u :=
  forall₂_congr fun x hx ↦ by rw [h x hx]

theorem agree_add (hu : u < pw 2 n) {y : V} (hy : y < 2) :
    Agree S (n + 1) (u + pw 2 n * y) ↔ Agree S n u ∧ (S n = 0 ∨ S n = y + 1) := by
  have h₂ : (0 : V) < 2 := by simp
  constructor
  · intro h
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · have := h x (hx.trans (by simp))
      rwa [dig_add_mul_of_lt h₂ hx] at this
    · have := h n (by simp)
      rwa [dig_add_mul_self h₂ hu hy] at this
  · rintro ⟨h, h'⟩ x hx
    rcases (lt_succ_iff_le.mp hx).lt_or_eq with hx | rfl
    · rw [dig_add_mul_of_lt h₂ hx]
      exact h x hx
    · rwa [dig_add_mul_self h₂ hu hy]

theorem mass_congr (hS : ∀ x < n, S x = S' x) (hF : ∀ u < pw 2 n, F u = G u) :
    mass S n F = mass S' n G :=
  isum_congr fun u hu ↦ by
    have := agree_congr (u := u) hS
    by_cases h : Agree S' n u
    · simp only [h, this.mpr h, hF u hu]
    · simp only [h, mt this.mp h, ite_false]

theorem cav_congr (hS : ∀ x < n, S x = S' x) (hF : ∀ u < pw 2 n, F u = G u) :
    cav S n F = cav S' n G := by
  rw [cav, cav, mass_congr hS hF, mass_congr hS fun _ _ ↦ rfl]

variable (hS : FunOver ⊤ fun v : Fin 1 → V ↦ S (v 0)) (hF : RatOver ⊤ fun v : Fin 1 → V ↦ F (v 0))
  (hG : RatOver ⊤ fun v : Fin 1 → V ↦ G (v 0))

include hS

include hF in
theorem mass_mul_left (c : RatIn V) : mass S n (fun u ↦ c * F u) = c * mass S n F := by
  rw [mass, mass, ← isum_mul_left c]
  exact isum_congr fun u _ ↦ by split_ifs <;> simp

include hF hG in
theorem mass_add : mass S n (fun u ↦ F u + G u) = mass S n F + mass S n G := by
  rw [mass, mass, mass, ← isum_add]
  exact isum_congr fun u _ ↦ by split_ifs <;> simp

include hF in
open Classical in
theorem mass_succ : mass S (n + 1) F = (if S n = 0 ∨ S n = 1 then mass S n F else 0) +
    if S n = 0 ∨ S n = 2 then mass S n (fun u ↦ F (u + pw 2 n)) else 0 := by
  have key (y : V) (hy : y < 2) :
      isum (fun u ↦ if Agree S (n + 1) (u + pw 2 n * y) then F (u + pw 2 n * y) else 0) (pw 2 n) =
        if S n = 0 ∨ S n = y + 1 then mass S n (fun u ↦ F (u + pw 2 n * y)) else 0 := by
    split_ifs with h
    · exact isum_congr fun u hu ↦ by simp only [agree_add hu hy, h, and_true]
    · exact isum_eq_zero fun u hu ↦ by simp only [agree_add hu hy, h, and_false, ite_false]
  rw [mass, isum_pw_succ, isum_two, key 0 (by simp), key 1 (by simp)]
  simp only [mul_zero, add_zero, _root_.mul_one, zero_add, one_add_one_eq_two]

/-- The number of all `u < 2 ^ n` with the prescribed values is positive. -/
theorem mass_one_pos (h : ∀ x < n, S x ≤ 2) : 0 < mass S n fun _ ↦ 1 := by
  refine PredOver.ind (P := fun m ↦ m ≤ n → 0 < mass S m fun _ ↦ 1) (by show_over) (fun _ ↦ ?_)
    (fun m ih hm ↦ ?_) n le_rfl
  · have : Agree S 0 0 := fun x hx ↦ by simp at hx
    rw [mass, pw_zero, isum_one]
    simp [this]
  · have hm' : m < n := succ_le_iff_lt.mp hm
    have h₁ := ih hm'.le
    rw [mass_succ hS (.const 1)]
    rcases le_two_iff_eq_zero_or_one_or_two.mp (h m hm') with h₂ | h₂ | h₂ <;> simp [h₂, h₁]

include hF in
theorem cav_mul_left (c : RatIn V) : cav S n (fun u ↦ c * F u) = c * cav S n F := by
  rw [cav, mass_mul_left hS hF, mul_div_assoc]; rfl

include hF hG in
theorem cav_add : cav S n (fun u ↦ F u + G u) = cav S n F + cav S n G := by
  rw [cav, mass_add hS hF hG, add_div]; rfl

theorem cav_const (h : ∀ x < n, S x ≤ 2) (c : RatIn V) : cav S n (fun _ ↦ c) = c := by
  have h₁ := (mass_one_pos hS h).ne'
  have h₂ := cav_mul_left (n := n) hS (F := fun _ ↦ 1) (.const 1) c
  simp only [_root_.mul_one] at h₂
  rw [h₂, cav, div_self h₁, _root_.mul_one]

include hF hG in
theorem cav_mono (h : ∀ u < pw 2 n, Agree S n u → F u ≤ G u) : cav S n F ≤ cav S n G := by
  refine div_le_div_of_nonneg_right ?_ ?_
  · refine isum_le_isum fun u hu ↦ ?_
    split_ifs with h'
    exacts [h u hu h', le_rfl]
  · refine isum_nonneg fun u hu ↦ ?_
    split_ifs <;> simp

include hF in
theorem cav_nonneg (h : ∀ u < pw 2 n, Agree S n u → 0 ≤ F u) : 0 ≤ cav S n F := by
  have := cav_mono hS (.const 0) hF h
  rwa [show cav S n (fun _ ↦ (0 : RatIn V)) = 0 from by
    have := cav_mul_left (n := n) hS (F := fun _ ↦ 1) (.const 1) 0
    simpa using this] at this

include hF in
/-- We split off the last position. -/
theorem cav_succ (h : ∀ x < n + 1, S x ≤ 2) : cav S (n + 1) F = cav S n (part₀ (S n) n F) := by
  have h₁ : 0 < mass S n fun _ ↦ 1 := mass_one_pos hS fun x hx ↦ h x (hx.trans (by simp))
  have h₀ : (1 : V) ≠ 0 := by simp
  have h₀' : (2 : V) ≠ 0 := by simp
  have h₀'' : (2 : V) ≠ 1 := by simp
  rw [cav, cav, mass_succ hS hF, mass_succ hS (.const 1)]
  rcases le_two_iff_eq_zero_or_one_or_two.mp (h n (by simp)) with h₂ | h₂ | h₂
  · have h₃ : mass S n (part₀ (S n) n F) =
        (mass S n F + mass S n fun u ↦ F (u + pw 2 n)) / 2 := by
      rw [← mass_add hS hF (by show_over), div_eq_inv_mul, ← mass_mul_left hS (by show_over)]
      exact mass_congr (fun _ _ ↦ rfl) fun u _ ↦ by simp [part₀, h₂]; ring
    rw [h₃]
    simp only [h₂, true_or, ite_true]
    field_simp
    ring
  · simp only [h₂, h₀, h₀''.symm, false_or, ite_true, ite_false, add_zero]
    refine congrArg (· / _) (mass_congr (fun _ _ ↦ rfl) fun u _ ↦ ?_)
    simp [part₀]
  · simp only [h₂, h₀', h₀'', false_or, ite_true, ite_false, zero_add]
    refine congrArg (· / _) (mass_congr (fun _ _ ↦ rfl) fun u _ ↦ ?_)
    simp [part₀]

include hF in
theorem cav_sq_succ (h : ∀ x < n + 1, S x ≤ 2) : cav S (n + 1) (fun u ↦ F u ^ 2) =
    cav S n (fun u ↦ part₀ (S n) n F u ^ 2) + cav S n fun u ↦ part₁ (S n) n F u ^ 2 := by
  rw [cav_succ hS (by show_over) h, ← cav_add hS (by show_over) (by show_over)]
  refine cav_congr (fun _ _ ↦ rfl) fun u _ ↦ ?_
  simp only [part₀, part₁]
  split_ifs <;> ring

include hF in
theorem cav_sgn_of_lt (h : ∀ y < n + 1, S y ≤ 2) (hx : x < n) :
    cav S (n + 1) (fun u ↦ F u * sgn u x) = cav S n fun u ↦ part₀ (S n) n F u * sgn u x := by
  rw [cav_succ hS (by show_over) h]
  refine cav_congr (fun _ _ ↦ rfl) fun u _ ↦ ?_
  have : sgn (u + pw 2 n) x = sgn u x := by
    have := dig_add_mul_of_lt (B := 2) (by simp) hx u 1
    rw [_root_.mul_one] at this
    rw [sgn, sgn, this]
  simp only [part₀, this]
  split_ifs <;> ring

omit hS in
theorem sgn_self (hu : u < pw 2 n) : sgn u n = -1 := by
  have := dig_add_mul_self (B := 2) (by simp) hu (y := 0) (by simp)
  rw [mul_zero, add_zero] at this
  rw [sgn, this]
  simp

omit hS in
theorem sgn_add_self (hu : u < pw 2 n) : sgn (u + pw 2 n) n = 1 := by
  have := dig_add_mul_self (B := 2) (by simp) hu (y := 1) (by simp)
  rw [_root_.mul_one] at this
  rw [sgn, this]
  norm_num

include hF in
theorem cav_sgn_self (h : ∀ y < n + 1, S y ≤ 2) (hn : S n = 0) :
    cav S (n + 1) (fun u ↦ F u * sgn u n) = cav S n (part₁ (S n) n F) := by
  rw [cav_succ hS (by show_over) h]
  refine cav_congr (fun _ _ ↦ rfl) fun u hu ↦ ?_
  simp only [part₀, part₁, hn, ite_true, sgn_self hu, sgn_add_self hu]
  ring

end

end P0027
