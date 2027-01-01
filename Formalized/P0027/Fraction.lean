module

public import Formalized.P0027.OverTactic
public import Mathlib.Algebra.Field.IsField
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Ring.MinimalAxioms
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# P0027: the rational numbers of a model

Let `V` be a model of Peano arithmetic. We need fractions of elements of `V` with signs, for
example for probabilities in the sense of `V`.

* `P0027.RatIn V`: the ordered field of the fractions `(a - b) / (c + 1)` with `a b c : V`.
* `P0027.RatIn.of`: the embedding of `V`. It is a coercion.
* `P0027.RatIn.val z`: the fraction with the code `z : V`. Every fraction has a code.
* `P0027.RatOver K F`: the function `F` with values in `RatIn V` is definable over the
  submodel `K`. The tactic `show_over` proves such statements.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0027

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

namespace RatIn

/-- The fraction `(a - b) / (c + 1)` is not larger than `(a' - b') / (c' + 1)`. -/
def Le (x y : V × V × V) : Prop :=
  x.1 * (y.2.2 + 1) + y.2.1 * (x.2.2 + 1) ≤ y.1 * (x.2.2 + 1) + x.2.1 * (y.2.2 + 1)

theorem Le.trans {x y z : V × V × V} (h : Le x y) (h' : Le y z) : Le x z := by
  obtain ⟨a, b, c⟩ := x
  obtain ⟨a', b', c'⟩ := y
  obtain ⟨a'', b'', c''⟩ := z
  simp only [Le] at h h' ⊢
  have h₁ := add_le_add (mul_le_mul_of_nonneg_right h (zero_le (a := c'' + 1)))
    (mul_le_mul_of_nonneg_right h' (zero_le (a := c + 1)))
  have h₂ : (a * (c'' + 1) + b'' * (c + 1)) * (c' + 1) +
      (a' + b') * (c + 1) * (c'' + 1) ≤ (a'' * (c + 1) + b * (c'' + 1)) * (c' + 1) +
      (a' + b') * (c + 1) * (c'' + 1) := by
    calc _ = (a * (c' + 1) + b' * (c + 1)) * (c'' + 1) +
          (a' * (c'' + 1) + b'' * (c' + 1)) * (c + 1) := by ring
      _ ≤ _ := h₁
      _ = _ := by ring
  exact le_of_mul_le_mul_right (le_of_add_le_add_right h₂) (by simp)

theorem Le.refl (x : V × V × V) : Le x x := le_of_eq (add_comm _ _ |>.trans (by ring))

variable (V) in
/-- Two triples stand for the same fraction. -/
instance setoid : Setoid (V × V × V) where
  r x y := Le x y ∧ Le y x
  iseqv := ⟨fun x ↦ ⟨.refl x, .refl x⟩, fun h ↦ ⟨h.2, h.1⟩,
    fun h h' ↦ ⟨h.1.trans h'.1, h'.2.trans h.2⟩⟩

theorem equiv_iff {x y : V × V × V} : x ≈ y ↔
    x.1 * (y.2.2 + 1) + y.2.1 * (x.2.2 + 1) = y.1 * (x.2.2 + 1) + x.2.1 * (y.2.2 + 1) := by
  change Le x y ∧ Le y x ↔ _
  simp only [Le]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact le_antisymm h₁ (by simpa only [add_comm] using h₂)
  · intro h
    exact ⟨h.le, by simpa only [add_comm] using h.ge⟩

end RatIn

variable (V) in
/-- The ordered field of the *rational numbers of the model* `V`: all fractions
`(a - b) / (c + 1)`. -/
def RatIn : Type _ := Quotient (RatIn.setoid V)

namespace RatIn

/-- The fraction `(a - b) / (c + 1)`. -/
def mk (a b c : V) : RatIn V := Quotient.mk (setoid V) (a, b, c)

theorem mk_eq_mk {a b c a' b' c' : V} : mk a b c = mk a' b' c' ↔
    a * (c' + 1) + b' * (c + 1) = a' * (c + 1) + b * (c' + 1) :=
  Quotient.eq.trans equiv_iff

@[elab_as_elim]
theorem ind {P : RatIn V → Prop} (h : ∀ a b c, P (mk a b c)) (x : RatIn V) : P x :=
  Quotient.ind (fun ⟨a, b, c⟩ ↦ h a b c) x

theorem add_den (c c' : V) : c * c' + c + c' + 1 = (c + 1) * (c' + 1) := by ring

/-- Addition of fractions. -/
instance : Add (RatIn V) where
  add := Quotient.map₂ (fun x y ↦ (x.1 * (y.2.2 + 1) + y.1 * (x.2.2 + 1),
      x.2.1 * (y.2.2 + 1) + y.2.1 * (x.2.2 + 1), x.2.2 * y.2.2 + x.2.2 + y.2.2)) <| by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h ⟨p, q, r⟩ ⟨p', q', r'⟩ h'
    rw [equiv_iff] at h h' ⊢
    simp only [add_den] at h h' ⊢
    calc _ = (r + 1) * (r' + 1) * (a * (c' + 1) + b' * (c + 1)) +
          (c + 1) * (c' + 1) * (p * (r' + 1) + q' * (r + 1)) := by ring
      _ = _ := by rw [h, h']; ring

theorem mk_add_mk (a b c a' b' c' : V) : mk a b c + mk a' b' c' =
    mk (a * (c' + 1) + a' * (c + 1)) (b * (c' + 1) + b' * (c + 1)) (c * c' + c + c') := rfl

/-- Multiplication of fractions. -/
instance : Mul (RatIn V) where
  mul := Quotient.map₂ (fun x y ↦ (x.1 * y.1 + x.2.1 * y.2.1, x.1 * y.2.1 + x.2.1 * y.1,
      x.2.2 * y.2.2 + x.2.2 + y.2.2)) <| by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h ⟨p, q, r⟩ ⟨p', q', r'⟩ h'
    refine Setoid.trans (b := (a' * p + b' * q, a' * q + b' * p, c' * r + c' + r)) ?_ ?_
    · rw [equiv_iff] at h ⊢
      simp only [add_den] at h ⊢
      calc _ = (r + 1) * (p * (a * (c' + 1) + b' * (c + 1)) +
            q * (a' * (c + 1) + b * (c' + 1))) * 1 := by ring
        _ = (r + 1) * (p * (a' * (c + 1) + b * (c' + 1)) +
            q * (a * (c' + 1) + b' * (c + 1))) := by rw [h]; ring
        _ = _ := by ring
    · rw [equiv_iff] at h' ⊢
      simp only [add_den] at h' ⊢
      calc _ = (c' + 1) * (a' * (p * (r' + 1) + q' * (r + 1)) +
            b' * (p' * (r + 1) + q * (r' + 1))) * 1 := by ring
        _ = (c' + 1) * (a' * (p' * (r + 1) + q * (r' + 1)) +
            b' * (p * (r' + 1) + q' * (r + 1))) := by rw [h']; ring
        _ = _ := by ring

theorem mk_mul_mk (a b c a' b' c' : V) : mk a b c * mk a' b' c' =
    mk (a * a' + b * b') (a * b' + b * a') (c * c' + c + c') := rfl

instance : Neg (RatIn V) where
  neg := Quotient.map (fun x ↦ (x.2.1, x.1, x.2.2)) <| by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
    rw [equiv_iff] at h ⊢
    simpa only [add_comm] using h.symm

theorem neg_mk (a b c : V) : -mk a b c = mk b a c := rfl

instance : Zero (RatIn V) := ⟨mk 0 0 0⟩

instance : One (RatIn V) := ⟨mk 1 0 0⟩

theorem zero_def : (0 : RatIn V) = mk 0 0 0 := rfl

theorem one_def : (1 : RatIn V) = mk 1 0 0 := rfl

noncomputable instance : CommRing (RatIn V) := CommRing.ofMinimalAxioms
  (by
    refine fun x y z ↦ ind (fun a b c ↦ ind (fun a' b' c' ↦ ind (fun p q r ↦ ?_) z) y) x
    simp only [mk_add_mk, mk_eq_mk, add_den]
    ring)
  (by
    refine fun x ↦ ind (fun a b c ↦ ?_) x
    simp only [zero_def, mk_add_mk, mk_eq_mk]
    ring)
  (by
    refine fun x ↦ ind (fun a b c ↦ ?_) x
    simp only [neg_mk, zero_def, mk_add_mk, mk_eq_mk, add_den]
    ring)
  (by
    refine fun x y z ↦ ind (fun a b c ↦ ind (fun a' b' c' ↦ ind (fun p q r ↦ ?_) z) y) x
    simp only [mk_mul_mk, mk_eq_mk, add_den]
    ring)
  (by
    refine fun x y ↦ ind (fun a b c ↦ ind (fun a' b' c' ↦ ?_) y) x
    simp only [mk_mul_mk, mk_eq_mk, add_den]
    ring)
  (by
    refine fun x ↦ ind (fun a b c ↦ ?_) x
    simp only [one_def, mk_mul_mk, mk_eq_mk]
    ring)
  (by
    refine fun x y z ↦ ind (fun a b c ↦ ind (fun a' b' c' ↦ ind (fun p q r ↦ ?_) z) y) x
    simp only [mk_mul_mk, mk_add_mk, mk_eq_mk, add_den]
    ring)

/-! ### The order -/

instance : LE (RatIn V) where
  le := Quotient.lift₂ Le fun _ _ _ _ h h' ↦ propext
    ⟨fun hle ↦ (h.2.trans hle).trans h'.1, fun hle ↦ (h.1.trans hle).trans h'.2⟩

theorem mk_le_mk {a b c a' b' c' : V} : mk a b c ≤ mk a' b' c' ↔
    a * (c' + 1) + b' * (c + 1) ≤ a' * (c + 1) + b * (c' + 1) := Iff.rfl

noncomputable instance : LinearOrder (RatIn V) where
  le_refl := ind fun a b c ↦ Le.refl _
  le_trans x y z := by
    induction x using ind with | h a b c =>
    induction y using ind with | h a' b' c' =>
    induction z using ind with | h p q r =>
    exact Le.trans
  le_antisymm x y := by
    induction x using ind with | h a b c =>
    induction y using ind with | h a' b' c' =>
    exact fun h h' ↦ Quotient.sound ⟨h, h'⟩
  le_total x y := by
    induction x using ind with | h a b c =>
    induction y using ind with | h a' b' c' =>
    rw [mk_le_mk, mk_le_mk, add_comm (a' * _), add_comm (a * (c' + 1))]
    exact le_total _ _
  toDecidableLE := Classical.decRel _

theorem mk_lt_mk {a b c a' b' c' : V} : mk a b c < mk a' b' c' ↔
    a * (c' + 1) + b' * (c + 1) < a' * (c + 1) + b * (c' + 1) := by
  rw [← not_le, mk_le_mk, not_le]

theorem mk_nonneg {a b c : V} : 0 ≤ mk a b c ↔ b ≤ a := by
  rw [zero_def, mk_le_mk]; simp

theorem mk_pos {a b c : V} : 0 < mk a b c ↔ b < a := by
  rw [zero_def, mk_lt_mk]; simp

protected theorem add_le_add_left (x y : RatIn V) (h : x ≤ y) (z : RatIn V) : x + z ≤ y + z := by
  induction x using ind with | h a b c =>
  induction y using ind with | h a' b' c' =>
  induction z using ind with | h p q r =>
  rw [mk_le_mk] at h
  rw [mk_add_mk, mk_add_mk, mk_le_mk]
  simp only [add_den]
  calc _ = (r + 1) * (r + 1) * (a * (c' + 1) + b' * (c + 1)) +
        (p + q) * (c + 1) * (c' + 1) * (r + 1) := by ring
    _ ≤ (r + 1) * (r + 1) * (a' * (c + 1) + b * (c' + 1)) +
        (p + q) * (c + 1) * (c' + 1) * (r + 1) := by gcongr
    _ = _ := by ring

protected theorem mul_pos (x y : RatIn V) (h : 0 < x) (h' : 0 < y) : 0 < x * y := by
  induction x using ind with | h a b c =>
  induction y using ind with | h a' b' c' =>
  rw [mk_pos] at h h'
  rw [mk_mul_mk, mk_pos]
  obtain ⟨d, rfl⟩ := exists_add_of_le h.le
  obtain ⟨d', rfl⟩ := exists_add_of_le h'.le
  have hd : 0 < d * d' := mul_pos (by simpa using h) (by simpa using h')
  calc _ < (b + d) * b' + b * (b' + d') + d * d' := by simpa using hd
    _ = _ := by ring

instance : IsOrderedAddMonoid (RatIn V) where
  add_le_add_left := RatIn.add_le_add_left

instance : Nontrivial (RatIn V) := ⟨0, 1, (mk_pos.mpr (by simp : (0 : V) < 1)).ne⟩

instance : ZeroLEOneClass (RatIn V) := ⟨by rw [one_def, mk_nonneg]; simp⟩

instance : IsStrictOrderedRing (RatIn V) := .of_mul_pos RatIn.mul_pos

-- Lean should not see that an inequality between fractions is an inequality in the model.
attribute [irreducible] Le

/-! ### Inverses, and the embedding of the model -/

theorem isField : IsField (RatIn V) where
  exists_pair_ne := ⟨0, 1, zero_ne_one⟩
  mul_comm := mul_comm
  mul_inv_cancel := by
    refine fun {x} ↦ ind (fun a b c ↦ ?_) x
    intro h
    rcases lt_trichotomy a b with h' | rfl | h'
    · obtain ⟨d, rfl⟩ := exists_add_of_le (lt_iff_succ_le.mp h')
      refine ⟨mk 0 (c + 1) d, ?_⟩
      rw [mk_mul_mk, one_def, mk_eq_mk]
      ring
    · exact absurd (by rw [zero_def, mk_eq_mk]; ring) h
    · obtain ⟨d, rfl⟩ := exists_add_of_le (lt_iff_succ_le.mp h')
      refine ⟨mk (c + 1) 0 d, ?_⟩
      rw [mk_mul_mk, one_def, mk_eq_mk]
      ring

noncomputable instance : Field (RatIn V) := isField.toField

/-- An element of the model, as a rational number of the model. -/
@[coe] def of (x : V) : RatIn V := mk x 0 0

instance : Coe V (RatIn V) := ⟨of⟩

theorem mk_eq (a b c : V) : mk a b c = ((a : RatIn V) - b) / (c + 1) := by
  have hc : (c : RatIn V) + 1 ≠ 0 := by
    refine (mk_pos.mpr (?_ : (0 : V) * (0 + 1) + 0 * (0 + 1) < _)).ne'
    simp
  rw [eq_div_iff hc, sub_eq_add_neg, of, of, of, one_def, neg_mk, mk_add_mk, mk_add_mk, mk_mul_mk,
    mk_eq_mk]
  ring

@[simp, norm_cast] theorem of_zero : ((0 : V) : RatIn V) = 0 := rfl

@[simp, norm_cast] theorem of_one : ((1 : V) : RatIn V) = 1 := rfl

@[simp, norm_cast] theorem of_add (x y : V) : ((x + y : V) : RatIn V) = x + y := by
  rw [of, of, of, mk_add_mk, mk_eq_mk]; ring

@[simp, norm_cast] theorem of_mul (x y : V) : ((x * y : V) : RatIn V) = x * y := by
  rw [of, of, of, mk_mul_mk, mk_eq_mk]; ring

@[simp, norm_cast] theorem of_natCast (n : ℕ) : ((n : V) : RatIn V) = n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, of_add, ih, of_one, Nat.cast_succ]

@[simp, norm_cast] theorem of_ofNat (n : ℕ) [n.AtLeastTwo] :
    ((ofNat(n) : V) : RatIn V) = ofNat(n) := of_natCast n

@[simp, norm_cast] theorem of_le {x y : V} : (x : RatIn V) ≤ y ↔ x ≤ y := by
  rw [of, of, mk_le_mk]; simp

@[simp, norm_cast] theorem of_lt {x y : V} : (x : RatIn V) < y ↔ x < y := by
  rw [of, of, mk_lt_mk]; simp

@[simp, norm_cast] theorem of_inj {x y : V} : (x : RatIn V) = y ↔ x = y := by
  rw [le_antisymm_iff, of_le, of_le, le_antisymm_iff]

@[simp] theorem of_nonneg (x : V) : 0 ≤ (x : RatIn V) := by exact_mod_cast (zero_le : 0 ≤ x)

@[simp, norm_cast] theorem of_pow (x : V) (n : ℕ) :
    ((x ^ n : V) : RatIn V) = (x : RatIn V) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, of_mul, ih, pow_succ]

theorem of_sub {x y : V} (h : y ≤ x) : ((x - y : V) : RatIn V) = x - y := by
  rw [eq_sub_iff_add_eq, ← of_add, sub_add_self_of_le h]

/-- The rational number with the code `z`. -/
noncomputable def val (z : V) : RatIn V := mk (π₁ z) (π₁ (π₂ z)) (π₂ (π₂ z))

theorem val_pair (a b c : V) : val ⟪a, ⟪b, c⟫⟫ = mk a b c := by simp [val]

theorem exists_val (x : RatIn V) : ∃ z, val z = x := by
  induction x using ind with | h a b c => exact ⟨_, val_pair a b c⟩

end RatIn

/-! ### Functions with values in the rational numbers -/

/-- The function `F` with values in the rational numbers of the model is *definable over the
submodel `K`*. -/
def RatOver (K : Submodel V) {k : ℕ} (F : (Fin k → V) → RatIn V) : Prop :=
  ∃ f : (Fin k → V) → V, FunOver K f ∧ ∀ v, F v = RatIn.val (f v)

variable {K L : Submodel V} {k l : ℕ}

theorem RatOver.congr {F G : (Fin k → V) → RatIn V} (h : RatOver K F) (h' : ∀ v, F v = G v) :
    RatOver K G := funext h' ▸ h

theorem RatOver.mono (hKL : K ≤ L) {F : (Fin k → V) → RatIn V} (h : RatOver K F) : RatOver L F := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨f, hf.mono hKL, h⟩

theorem RatOver.const (c : RatIn V) : RatOver ⊤ fun _ : Fin k → V ↦ c := by
  obtain ⟨z, rfl⟩ := RatIn.exists_val c
  exact ⟨fun _ ↦ z, .const (Submodel.mem_top z), fun _ ↦ rfl⟩

@[definable_rule]
protected theorem RatOver.val {f : (Fin k → V) → V} (hf : FunOver K f) :
    RatOver K fun v ↦ RatIn.val (f v) := ⟨f, hf, fun _ ↦ rfl⟩

theorem RatOver.mk' {f g h : (Fin k → V) → V} (hf : FunOver K f) (hg : FunOver K g)
    (hh : FunOver K h) : RatOver K fun v ↦ RatIn.mk (f v) (g v) (h v) :=
  ⟨fun v ↦ ⟪f v, ⟪g v, h v⟫⟫, .pair hf (.pair hg hh), fun _ ↦ (RatIn.val_pair _ _ _).symm⟩

@[definable_rule]
protected theorem RatOver.of {f : (Fin k → V) → V} (hf : FunOver K f) :
    RatOver K fun v ↦ (f v : RatIn V) := .mk' hf .zero .zero

theorem RatOver.comp {F : (Fin l → V) → RatIn V} (hF : RatOver K F)
    {G : (Fin k → V) → Fin l → V} (hG : ∀ j, FunOver K fun v ↦ G v j) :
    RatOver K fun v ↦ F (G v) := by
  obtain ⟨f, hf, h⟩ := hF
  exact ⟨_, hf.comp hG, fun v ↦ h _⟩

@[definable_rule]
protected theorem RatOver.zero : RatOver K fun _ : Fin k → V ↦ (0 : RatIn V) :=
  .mk' .zero .zero .zero

@[definable_rule]
protected theorem RatOver.one : RatOver K fun _ : Fin k → V ↦ (1 : RatIn V) :=
  .mk' .one .zero .zero

@[definable_rule]
protected theorem RatOver.natCast (n : ℕ) : RatOver K fun _ : Fin k → V ↦ (n : RatIn V) :=
  (RatOver.of (.natCast n)).congr fun _ ↦ RatIn.of_natCast n

@[definable_rule]
protected theorem RatOver.ofNat (n : ℕ) [n.AtLeastTwo] :
    RatOver K fun _ : Fin k → V ↦ (ofNat(n) : RatIn V) := RatOver.natCast n

variable {F G : (Fin k → V) → RatIn V}

@[definable_rule]
protected theorem RatOver.add (hF : RatOver K F) (hG : RatOver K G) :
    RatOver K fun v ↦ F v + G v := by
  obtain ⟨f, hf, hF⟩ := hF
  obtain ⟨g, hg, hG⟩ := hG
  refine (RatOver.mk' (f := fun v ↦ π₁ (f v) * (π₂ (π₂ (g v)) + 1) + π₁ (g v) *
    (π₂ (π₂ (f v)) + 1)) (g := fun v ↦ π₁ (π₂ (f v)) * (π₂ (π₂ (g v)) + 1) + π₁ (π₂ (g v)) *
    (π₂ (π₂ (f v)) + 1)) (h := fun v ↦ π₂ (π₂ (f v)) * π₂ (π₂ (g v)) + π₂ (π₂ (f v)) +
    π₂ (π₂ (g v))) (by show_over) (by show_over) (by show_over)).congr fun v ↦ ?_
  rw [hF, hG]
  rfl

@[definable_rule]
protected theorem RatOver.mul (hF : RatOver K F) (hG : RatOver K G) :
    RatOver K fun v ↦ F v * G v := by
  obtain ⟨f, hf, hF⟩ := hF
  obtain ⟨g, hg, hG⟩ := hG
  refine (RatOver.mk' (f := fun v ↦ π₁ (f v) * π₁ (g v) + π₁ (π₂ (f v)) * π₁ (π₂ (g v)))
    (g := fun v ↦ π₁ (f v) * π₁ (π₂ (g v)) + π₁ (π₂ (f v)) * π₁ (g v))
    (h := fun v ↦ π₂ (π₂ (f v)) * π₂ (π₂ (g v)) + π₂ (π₂ (f v)) + π₂ (π₂ (g v)))
    (by show_over) (by show_over) (by show_over)).congr fun v ↦ ?_
  rw [hF, hG]
  rfl

@[definable_rule]
protected theorem RatOver.neg (hF : RatOver K F) : RatOver K fun v ↦ -F v := by
  obtain ⟨f, hf, hF⟩ := hF
  refine (RatOver.mk' (f := fun v ↦ π₁ (π₂ (f v))) (g := fun v ↦ π₁ (f v))
    (h := fun v ↦ π₂ (π₂ (f v))) (by show_over) (by show_over) (by show_over)).congr fun v ↦ ?_
  rw [hF]
  rfl

@[definable_rule]
protected theorem RatOver.sub (hF : RatOver K F) (hG : RatOver K G) :
    RatOver K fun v ↦ F v - G v := (hF.add hG.neg).congr fun _ ↦ (sub_eq_add_neg _ _).symm

@[definable_rule]
protected theorem RatOver.pow (hF : RatOver K F) (n : ℕ) : RatOver K fun v ↦ F v ^ n := by
  induction n with
  | zero => simpa using RatOver.one
  | succ n ih => exact (ih.mul hF).congr fun _ ↦ (pow_succ _ _).symm

@[definable_rule]
protected theorem PredOver.ratLe (hF : RatOver K F) (hG : RatOver K G) :
    PredOver K fun v ↦ F v ≤ G v := by
  obtain ⟨f, hf, hF⟩ := hF
  obtain ⟨g, hg, hG⟩ := hG
  refine PredOver.congr (P := fun v ↦ π₁ (f v) * (π₂ (π₂ (g v)) + 1) + π₁ (π₂ (g v)) *
    (π₂ (π₂ (f v)) + 1) ≤ π₁ (g v) * (π₂ (π₂ (f v)) + 1) + π₁ (π₂ (f v)) * (π₂ (π₂ (g v)) + 1))
    (by show_over) fun v ↦ ?_
  rw [hF, hG]
  exact RatIn.mk_le_mk.symm

@[definable_rule]
protected theorem PredOver.ratLt (hF : RatOver K F) (hG : RatOver K G) :
    PredOver K fun v ↦ F v < G v := (PredOver.ratLe hG hF).not.congr fun _ ↦ not_le

@[definable_rule]
protected theorem PredOver.ratEq (hF : RatOver K F) (hG : RatOver K G) :
    PredOver K fun v ↦ F v = G v :=
  ((PredOver.ratLe hF hG).and (PredOver.ratLe hG hF)).congr fun _ ↦ le_antisymm_iff.symm

@[definable_rule]
protected theorem PredOver.ratNe (hF : RatOver K F) (hG : RatOver K G) :
    PredOver K fun v ↦ F v ≠ G v := (PredOver.ratEq hF hG).not

@[definable_rule]
protected theorem RatOver.ite {P : (Fin k → V) → Prop} [∀ v, Decidable (P v)] (hP : PredOver K P)
    (hF : RatOver K F) (hG : RatOver K G) : RatOver K fun v ↦ if P v then F v else G v := by
  obtain ⟨f, hf, hF⟩ := hF
  obtain ⟨g, hg, hG⟩ := hG
  refine ⟨fun v ↦ if P v then f v else g v, .ite hf hg hP, fun v ↦ ?_⟩
  by_cases h : P v <;> simp [h, hF, hG]

@[definable_rule]
protected theorem RatOver.inv (hF : RatOver K F) : RatOver K fun v ↦ (F v)⁻¹ := by
  classical
  obtain ⟨f, hf, hF⟩ := hF
  let a (v) := π₁ (f v)
  let b (v) := π₁ (π₂ (f v))
  let c (v) := π₂ (π₂ (f v))
  have h : RatOver K fun v ↦ if a v < b v then RatIn.mk 0 (c v + 1) (b v - (a v + 1)) else
      if b v < a v then RatIn.mk (c v + 1) 0 (a v - (b v + 1)) else 0 := by
    show_over [RatOver.mk']
  refine h.congr fun v ↦ ?_
  have hv : F v = RatIn.mk (a v) (b v) (c v) := hF v
  rw [hv]
  have hc : (c v : RatIn V) + 1 ≠ 0 := by
    have := RatIn.of_nonneg (c v)
    positivity
  split_ifs with h₁ h₂
  · refine eq_inv_of_mul_eq_one_left ?_
    obtain ⟨d, hd⟩ := exists_add_of_le (lt_iff_succ_le.mp h₁)
    rw [hd, add_sub_self', RatIn.mk_mul_mk, RatIn.one_def, RatIn.mk_eq_mk]
    ring
  · refine eq_inv_of_mul_eq_one_left ?_
    obtain ⟨d, hd⟩ := exists_add_of_le (lt_iff_succ_le.mp h₂)
    rw [hd, add_sub_self', RatIn.mk_mul_mk, RatIn.one_def, RatIn.mk_eq_mk]
    ring
  · rw [le_antisymm (not_lt.mp h₁) (not_lt.mp h₂), RatIn.mk_eq]
    simp

@[definable_rule]
protected theorem RatOver.div (hF : RatOver K F) (hG : RatOver K G) :
    RatOver K fun v ↦ F v / G v := (hF.mul hG.inv).congr fun _ ↦ (div_eq_mul_inv _ _).symm

/-! Functions with one, two or three arguments, after substitution. The tactic uses these lemmas for
local hypotheses. -/

theorem RatOver.app₁' {F : V → RatIn V} (h : RatOver K fun v : Fin 1 → V ↦ F (v 0))
    {f : (Fin k → V) → V} (hf : FunOver K f) : RatOver K fun v ↦ F (f v) :=
  h.comp (G := fun v ↦ ![f v]) (.vecCons hf .vecEmpty)

theorem RatOver.app₂' {F : V → V → RatIn V} (h : RatOver K fun v : Fin 2 → V ↦ F (v 0) (v 1))
    {f g : (Fin k → V) → V} (hf : FunOver K f) (hg : FunOver K g) :
    RatOver K fun v ↦ F (f v) (g v) :=
  h.comp (G := fun v ↦ ![f v, g v]) (.vecCons hf (.vecCons hg .vecEmpty))

theorem RatOver.app₃' {F : V → V → V → RatIn V}
    (h : RatOver K fun v : Fin 3 → V ↦ F (v 0) (v 1) (v 2)) {f g f₃ : (Fin k → V) → V}
    (hf : FunOver K f) (hg : FunOver K g) (hf₃ : FunOver K f₃) :
    RatOver K fun v ↦ F (f v) (g v) (f₃ v) :=
  h.comp (G := fun v ↦ ![f v, g v, f₃ v]) (.vecCons hf (.vecCons hg (.vecCons hf₃ .vecEmpty)))

end P0027
