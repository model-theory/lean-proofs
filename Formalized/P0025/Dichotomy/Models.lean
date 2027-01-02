module

public import Formalized.P0025.Dichotomy.Defs
public import Mathlib.Algebra.Order.Ring.Canonical
public import Mathlib.Algebra.Order.Ring.InjSurj
public import Mathlib.Algebra.Ring.Subsemiring.Order

/-!
# P0025: models of `PA⁻` as ordered semirings

The proofs use the models of `PA⁻` in the form of ordered commutative semirings in which `1` is the
least positive element.

* `P0025.PAMinus M`: the class of these ordered semirings, and `P0025.lstr M`, the structure of `M`
  for the language `{0, S, +, ·, <}`.
* `P0025.exists_paMinus`: every model of `PA⁻` arises in this way. `P0025.isModelPAMinus_lstr` is
  the converse.
* `P0025.exists_natCast_of_le`: the standard elements form an initial segment.
* `P0025.isNonstandard_iff`: a model is nonstandard if and only if it has an element that is larger
  than all natural numbers.
* `P0025.IsInitial f`: the ring homomorphism `f` embeds a model as an initial segment. There are two
  examples: the embedding of `ℕ` (`P0025.isInitial_natCast`), and an initial segment that is closed
  under the operations (`P0025.isInitial_subtype`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

universe u v

namespace P0025

open Question

/-- An ordered commutative semiring is a **model of `PA⁻`** if `x ≤ y` holds if and only if
`x + z = y` for some `z`, and if `1` is the least positive element. -/
class PAMinus (M : Type u) extends CommSemiring M, LinearOrder M, IsStrictOrderedRing M,
    CanonicallyOrderedAdd M where
  /-- `1` is the least positive element. -/
  one_le_of_pos' : ∀ x : M, 0 < x → 1 ≤ x

instance : PAMinus ℕ where
  one_le_of_pos' _ h := h

/-- The structure of a model of `PA⁻` for the language `{0, S, +, ·, <}`. -/
@[instance_reducible]
def lstr (M : Type u) [PAMinus M] : lang.Structure M where
  funMap
    | .zero, _ => 0
    | .succ, v => v 0 + 1
    | .add, v => v 0 + v 1
    | .mul, v => v 0 * v 1
  RelMap
    | .lt, v => v 0 < v 1

theorem lstr_nat : lstr ℕ = instStructureNat := by
  refine Language.Structure.ext ?_ ?_ <;> funext n f v <;> cases f <;> rfl

/-! ### Elementary facts -/

section Basic

variable {M : Type u} [PAMinus M] {x y : M}

theorem add_one_le_iff : x + 1 ≤ y ↔ x < y := by
  refine ⟨fun h => lt_of_lt_of_le (lt_add_one x) h, fun h => ?_⟩
  obtain ⟨z, rfl⟩ := exists_add_of_le h.le
  exact add_le_add_right (PAMinus.one_le_of_pos' z (pos_of_lt_add_right h)) x

theorem lt_add_one_iff : x < y + 1 ↔ x ≤ y :=
  ⟨fun h => not_lt.1 fun h' => not_lt.2 (add_one_le_iff.2 h') h, fun h => lt_of_le_of_lt h
    (lt_add_one y)⟩

theorem eq_zero_or_eq_add_one (x : M) : x = 0 ∨ ∃ y, x = y + 1 := by
  rcases eq_or_ne x 0 with h | h
  · exact .inl h
  · obtain ⟨z, hz⟩ := exists_add_of_le (PAMinus.one_le_of_pos' x (pos_iff_ne_zero.2 h))
    exact .inr ⟨z, by rw [hz, add_comm]⟩

/-- An element below a natural number is a natural number. -/
theorem exists_natCast_of_le {n : ℕ} : ∀ {x : M}, x ≤ n → ∃ m : ℕ, m ≤ n ∧ (m : M) = x := by
  induction n with
  | zero => exact fun {x} h => ⟨0, le_rfl, by simpa [eq_comm] using h⟩
  | succ n ih =>
    intro x h
    rcases h.lt_or_eq with h | h
    · obtain ⟨m, hm, rfl⟩ := ih (lt_add_one_iff.1 (by simpa using h))
      exact ⟨m, hm.trans n.le_succ, rfl⟩
    · exact ⟨n + 1, le_rfl, h.symm⟩

theorem natCast_lt_of_forall_ne (h : ∀ n : ℕ, (n : M) ≠ x) (n : ℕ) : (n : M) < x :=
  not_le.1 fun h' => let ⟨m, _, hm⟩ := exists_natCast_of_le h'; h m hm

end Basic

/-! ### The two notions of a model -/

section Structure

variable {M : Type u}

theorem isModelPAMinus_lstr (M : Type u) [PAMinus M] : @IsModelPAMinus M (lstr M) :=
  let _ := lstr M
  { add_assoc := fun x y z => add_assoc x y z
    add_comm := fun x y => add_comm x y
    mul_assoc := fun x y z => mul_assoc x y z
    mul_comm := fun x y => mul_comm x y
    mul_add := fun x y z => mul_add x y z
    add_zero := fun x => add_zero x
    mul_zero := fun x => mul_zero x
    mul_one := fun x => (congrArg (x * ·) (zero_add (1 : M))).trans (mul_one x)
    succ_eq := fun x => (congrArg (x + ·) (zero_add (1 : M))).symm
    lt_irrefl := fun x => lt_irrefl x
    lt_trans := fun _ _ _ => lt_trans
    lt_trichotomy := fun x y => lt_trichotomy x y
    add_lt_add := fun _ _ z h => add_lt_add_left h z
    mul_lt_mul := fun _ _ _ h h' => mul_lt_mul_of_pos_right h' h
    exists_add_eq := fun _ _ h => (exists_add_of_le h.le).imp fun _ => Eq.symm
    zero_le := fun x => (zero_le (a := x)).lt_or_eq
    zero_lt_one := (zero_lt_one (α := M)).trans_eq (zero_add 1).symm
    one_le := fun x h => ((zero_add (1 : M)).trans_le (PAMinus.one_le_of_pos' x h)).lt_or_eq }

theorem eta₁ {α : Type*} (v : Fin 1 → α) : v = ![v 0] := by
  ext i; fin_cases i; rfl

theorem eta₂ {α : Type*} (v : Fin 2 → α) : v = ![v 0, v 1] := by
  ext i; fin_cases i <;> rfl

/-- Every model of `PA⁻` is an ordered commutative semiring with the properties in
`P0025.PAMinus`. -/
theorem exists_paMinus [s : lang.Structure M] (h : IsModelPAMinus M) :
    ∃ i : PAMinus M, s = @lstr M i := by
  classical
  let _ : Zero M := ⟨opZero M⟩
  let _ : One M := ⟨opSucc (opZero M)⟩
  let _ : Add M := ⟨opAdd⟩
  let _ : Mul M := ⟨opMul⟩
  let i₁ : CommSemiring M :=
    { add_assoc := h.add_assoc
      zero_add := fun x => (h.add_comm _ _).trans (h.add_zero x)
      add_zero := h.add_zero
      add_comm := h.add_comm
      nsmul := nsmulRec
      mul_assoc := h.mul_assoc
      mul_comm := h.mul_comm
      one_mul := fun x => (h.mul_comm _ _).trans (h.mul_one x)
      mul_one := h.mul_one
      zero_mul := fun x => (h.mul_comm _ _).trans (h.mul_zero x)
      mul_zero := h.mul_zero
      left_distrib := h.mul_add
      right_distrib := fun x y z => (h.mul_comm _ _).trans ((h.mul_add _ _ _).trans
        (congrArg₂ opAdd (h.mul_comm _ _) (h.mul_comm _ _))) }
  have hle : ∀ x y : M, x <ₘ y → ¬ (y <ₘ x ∨ y = x) := fun x y hxy h' => h'.elim
    (fun h' => h.lt_irrefl x (h.lt_trans _ _ _ hxy h')) fun h' => h.lt_irrefl x (h' ▸ hxy)
  let i₂ : LinearOrder M :=
    { lt := opLt
      le := fun x y => x <ₘ y ∨ x = y
      le_refl := fun x => .inr rfl
      le_trans := by
        rintro x y z (hxy | rfl) (hyz | rfl)
        exacts [.inl (h.lt_trans _ _ _ hxy hyz), .inl hxy, .inl hyz, .inr rfl]
      lt_iff_le_not_ge := fun x y => ⟨fun hxy => ⟨.inl hxy, hle x y hxy⟩, fun hxy =>
        hxy.1.resolve_right fun h' => hxy.2 (.inr h'.symm)⟩
      le_antisymm := fun x y hxy hyx => hxy.elim (fun h' => (hle x y h' hyx).elim) id
      le_total := fun x y => (h.lt_trichotomy x y).elim (fun h' => .inl (.inl h')) fun h' =>
        h'.elim (fun h' => .inl (.inr h')) fun h' => .inr (.inl h')
      toDecidableLE := Classical.decRel _ }
  have h01 : (0 : M) < 1 := h.zero_lt_one
  have hadd : ∀ x y z : M, x ≤ y → x + z ≤ y + z := by
    rintro x y z (hxy | rfl)
    exacts [.inl (h.add_lt_add x y z hxy), .inr rfl]
  have hmul : ∀ x y z : M, 0 < z → x < y → x * z < y * z := h.mul_lt_mul
  let i₃ : IsStrictOrderedRing M :=
    { add_le_add_left := fun x y hxy z => hadd x y z hxy
      le_of_add_le_add_left := fun x y z hxy => not_lt.1 fun h' => not_lt.2 hxy (by
        rw [add_comm x, add_comm x]
        exact h.add_lt_add z y x h')
      zero_le_one := h01.le
      exists_pair_ne := ⟨0, 1, h01.ne⟩
      mul_lt_mul_of_pos_left := fun x hx y z hyz => by
        change x * y < x * z
        rw [mul_comm x, mul_comm x]
        exact hmul y z x hx hyz
      mul_lt_mul_of_pos_right := fun x hx y z hyz => hmul y z x hx hyz }
  have h0 : ∀ x : M, 0 ≤ x := h.zero_le
  let i₄ : CanonicallyOrderedAdd M :=
    { exists_add_of_le := by
        rintro x y (hxy | rfl)
        exacts [(h.exists_add_eq x y hxy).imp fun _ => Eq.symm, ⟨0, (add_zero x).symm⟩]
      le_self_add := fun x y => (add_zero x).symm.trans_le (add_le_add_right (h0 y) x)
      le_add_self := fun x y => (zero_add x).symm.trans_le (add_le_add_left (h0 y) x) }
  let i : PAMinus M := { one_le_of_pos' := fun x hx => h.one_le x hx }
  refine ⟨i, ?_⟩
  refine Language.Structure.ext ?_ ?_
  · funext n f v
    cases f with
    | zero => exact congrArg (funMap zeroSymb) (Subsingleton.elim _ _)
    | succ => exact (congrArg (funMap succSymb) (eta₁ v)).trans (h.succ_eq (v 0))
    | add => exact congrArg (funMap addSymb) (eta₂ v)
    | mul => exact congrArg (funMap mulSymb) (eta₂ v)
  · funext n r v
    cases r with
    | lt => exact congrArg (RelMap ltSymb) (eta₂ v)

variable (M) [PAMinus M]

theorem num_lstr (n : ℕ) : @num M (lstr M) n = n := by
  let _ := lstr M
  induction n with
  | zero => exact Nat.cast_zero.symm
  | succ n ih => exact (congrArg (· + 1) ih).trans (Nat.cast_succ n).symm

variable {M}

theorem isStandard_iff {x : M} : @IsStandard M (lstr M) x ↔ ∃ n : ℕ, (n : M) = x :=
  exists_congr fun n => by rw [num_lstr]

theorem not_isStandard_iff {x : M} : ¬ @IsStandard M (lstr M) x ↔ ∀ n : ℕ, (n : M) < x := by
  rw [isStandard_iff, not_exists]
  exact ⟨natCast_lt_of_forall_ne, fun h n => (h n).ne⟩

variable (M)

theorem isNonstandard_iff : @IsNonstandard M (lstr M) ↔ ∃ x : M, ∀ n : ℕ, (n : M) < x :=
  exists_congr fun _ => not_isStandard_iff

end Structure

/-! ### Initial segments -/

section Initial

variable {M : Type u} {N : Type v} [PAMinus M] [PAMinus N]

/-- The ring homomorphism `f` embeds the ordered semiring `N` as an initial segment of `M`. -/
structure IsInitial (f : N →+* M) : Prop where
  strictMono : StrictMono f
  exists_eq {x : N} {y : M} : y ≤ f x → ∃ z, f z = y

theorem IsInitial.exists_le_eq {f : N →+* M} (hf : IsInitial f) {x : N} {y : M} (h : y ≤ f x) :
    ∃ z ≤ x, f z = y :=
  let ⟨z, hz⟩ := hf.exists_eq h
  ⟨z, hf.strictMono.le_iff_le.1 (hz.trans_le h), hz⟩

variable (M) in
theorem isInitial_natCast : IsInitial (Nat.castRingHom M) where
  strictMono := Nat.strictMono_cast
  exists_eq h := let ⟨m, _, hm⟩ := exists_natCast_of_le h; ⟨m, hm⟩

/-- An initial segment that is closed under the operations is a model of `PA⁻`. -/
@[instance_reducible]
def paMinusSubsemiring (J : Subsemiring M) (hJ : IsLowerSet (J : Set M)) : PAMinus J where
  exists_add_of_le {x y} h := by
    obtain ⟨z, hz⟩ := exists_add_of_le (Subtype.coe_le_coe.2 h)
    exact ⟨⟨z, hJ (hz ▸ le_add_self) y.2⟩, Subtype.ext hz⟩
  le_self_add x y := Subtype.coe_le_coe.1 le_self_add
  le_add_self x y := Subtype.coe_le_coe.1 le_add_self
  one_le_of_pos' x h := Subtype.coe_le_coe.1 (PAMinus.one_le_of_pos' x.1 (Subtype.coe_lt_coe.2 h))

theorem isInitial_subtype (J : Subsemiring M) (hJ : IsLowerSet (J : Set M)) :
    let _ := paMinusSubsemiring J hJ
    IsInitial J.subtype :=
  let _ := paMinusSubsemiring J hJ
  ⟨fun _ _ h => h, fun {x y} h => ⟨⟨y, hJ h x.2⟩, rfl⟩⟩

end Initial

end P0025
