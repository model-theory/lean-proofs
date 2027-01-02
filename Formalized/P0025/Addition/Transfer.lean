module

public import Formalized.P0025.Addition.Ring
public import Formalized.P0025.Addition.Solution
import Mathlib.Tactic.LinearCombination

/-!
# P0025: inequalities and congruences in the ring of differences

An inequality or a congruence with standard coefficients is true for a tuple in a model `M` of `PA⁻`
if and only if the difference of its two sides, as an element of the ring of differences, is
nonnegative or divisible by the modulus (`P0025.Lit.holds_iff_diff`). Its truth is absolute for
initial segments (`P0025.Lit.holds_comp`). We also show that in a nonstandard model with induction
there are a nonstandard `h` and a `D > 0` that is divisible by all numbers up to `h²`
(`P0025.exists_divisible`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

universe u

namespace P0025

open Question

section

variable {M : Type u} [PAMinus M] {k : ℕ}

/-- The truth of inequalities and congruences is absolute for initial segments. -/
theorem Lit.holds_comp {J : Type u} [PAMinus J] {g : J →+* M} (hg : IsInitial g) (a : Lit k)
    (z : Fin k → J) : a.Holds (fun i => g (z i)) ↔ a.Holds z := by
  have h (l : Lin k) : l.val (fun i => g (z i)) = g (l.val z) := by
    simp only [Lin.val, map_add, map_sum, map_mul, map_natCast]
  have key {x y : J} (ha : a.1 ≠ 0) : (∃ w, g x + a.1 * w = g y) ↔ ∃ w, x + a.1 * w = y := by
    refine ⟨fun ⟨w, hw⟩ => ?_, fun ⟨w, hw⟩ => ⟨g w, by
      rw [← hw, map_add, map_mul, map_natCast]⟩⟩
    have h₁ : w ≤ g y := by
      refine (le_mul_of_one_le_left' (Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 ha))).trans ?_
      exact (hw ▸ le_add_self : (a.1 : M) * w ≤ g y)
    obtain ⟨w, rfl⟩ := hg.exists_eq h₁
    refine ⟨w, hg.strictMono.injective ?_⟩
    rw [map_add, map_mul, map_natCast, hw]
  simp only [Lit.Holds, h, hg.strictMono.le_iff_le, exists_or]
  refine or_congr Iff.rfl (and_congr_right fun ha => or_congr (key ha) (key ha))

variable {R : Type u} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {f : M →+* R}

/-- The difference of the two sides of an inequality or a congruence. -/
def Lit.diff (a : Lit k) (ζ : Fin k → R) : R :=
  ((a.2.2.1 : R) - a.2.1.1) + ∑ i, ((a.2.2.2 i : R) - a.2.1.2 i) * ζ i

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem Lit.diff_eq (a : Lit k) (z : Fin k → M) :
    a.diff (fun i => f (z i)) = f (a.2.2.val z) - f (a.2.1.val z) := by
  simp only [Lit.diff, Lin.val, map_add, map_sum, map_mul, map_natCast, sub_mul,
    Finset.sum_sub_distrib]
  ring

/-- An inequality says that a difference is nonnegative, and a congruence says that a difference is
divisible by the modulus. -/
theorem Lit.holds_iff_diff (hf : IsRingOf f) (a : Lit k) (z : Fin k → M) :
    a.Holds z ↔ (a.1 = 0 ∧ 0 ≤ a.diff fun i => f (z i)) ∨
      (a.1 ≠ 0 ∧ (a.1 : R) ∣ a.diff fun i => f (z i)) := by
  rw [Lit.Holds, Lit.diff_eq, sub_nonneg, hf.le_iff]
  refine or_congr Iff.rfl (and_congr_right fun _ => ?_)
  constructor
  · rintro ⟨w, h | h⟩
    · exact ⟨f w, by rw [← h, map_add, map_mul, map_natCast]; ring⟩
    · exact ⟨-f w, by rw [← h, map_add, map_mul, map_natCast]; ring⟩
  · rintro ⟨r, hr⟩
    rcases le_total 0 r with h | h
    · obtain ⟨w, rfl⟩ := hf.exists_eq h
      refine ⟨w, .inl (hf.inj.1 ?_)⟩
      rw [map_add, map_mul, map_natCast]
      linear_combination -hr
    · obtain ⟨w, hw⟩ := hf.exists_eq (neg_nonneg.2 h)
      refine ⟨w, .inr (hf.inj.1 ?_)⟩
      rw [map_add, map_mul, map_natCast, hw]
      linear_combination hr

/-- Two tuples satisfy the same inequality or congruence if the two differences have the same sign
and are congruent. -/
theorem Lit.holds_congr (hf : IsRingOf f) {a : Lit k} {z z' : Fin k → M}
    (h : (0 ≤ a.diff fun i => f (z i)) ↔ 0 ≤ a.diff fun i => f (z' i))
    (h' : a.1 ≠ 0 → (a.1 : R) ∣ a.diff (fun i => f (z i)) - a.diff fun i => f (z' i)) :
    a.Holds z ↔ a.Holds z' := by
  rw [Lit.holds_iff_diff hf, Lit.holds_iff_diff hf, h]
  exact or_congr Iff.rfl (and_congr_right fun ha => dvd_iff_dvd_of_dvd_sub (h' ha))

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem Lit.diff_append {m : ℕ} (a : Lit (m + 1)) (β : Fin m → R) (ξ : R) :
    a.diff (Fin.append β ![ξ]) = ((a.2.2.1 : R) - a.2.1.1) +
      ∑ i, ((a.2.2.init.2 i : R) - a.2.1.init.2 i) * β i +
        ((a.2.2.last : R) - a.2.1.last) * ξ := by
  simp only [Lit.diff, Fin.sum_univ_add, Fin.append_left, Fin.append_right, Lin.init, Lin.last,
    Finset.univ_unique, Finset.sum_singleton, add_assoc]
  rfl

end

variable {M : Type u} [PAMinus M]

theorem comp_append {M N : Type u} {m : ℕ} (f : M → N) (b : Fin m → M) (x : M) :
    (fun i => f (Fin.append b ![x] i)) = Fin.append (fun i => f (b i)) ![f x] := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [Fin.append_left]
  · simp only [Fin.append_right]
    fin_cases i
    rfl

/-- The multiples of a number `D` that is divisible by all numbers up to `h²`. -/
theorem exists_divisible {J : Type u} [PAMinus J]
    (hind : ∀ (n : ℕ) (φ : lang.BoundedFormula Empty (n + 1)), @SatisfiesInduction J (lstr J) n φ)
    {K H : J} (hK : ∀ k : ℕ, (k : J) < K) (hH : ∀ k : ℕ, (k : J) < H) :
    ∃ h : J, (∀ k : ℕ, (k : J) < h) ∧ ∃ D : J, 0 < D ∧ h * h ≤ H ∧
      ∀ i ≤ h * h, 1 ≤ i → ∃ c, D = i * c := by
  have hR : IsExpr fun w : Option (Fin 2) → J => ∃ D ≤ w (some 0), 1 ≤ D ∧
      w none * w none ≤ w (some 1) ∧ ∀ i ≤ w none * w none, 1 ≤ i → ∃ c ≤ D, D = i * c := by
    express
  obtain ⟨h, hh, D, _, h₁, h₂, h₃⟩ := hR.overspill hind hK ![K, H] fun k => by
    refine ⟨((k * k).factorial : ℕ), (hK _).le, mod_cast (k * k).factorial_pos, ?_, ?_⟩
    · exact (show ((k * k : ℕ) : J) = (k : J) * k by push_cast; ring) ▸ (hH _).le
    · intro i hi hi'
      replace hi : i ≤ (k : J) * k := hi
      rw [← Nat.cast_mul] at hi
      obtain ⟨i, hi₂, rfl⟩ := exists_natCast_of_le hi
      obtain ⟨c, hc⟩ := Nat.dvd_factorial (Nat.one_le_cast.1 hi') hi₂
      refine ⟨c, Nat.cast_le.2 ?_, by rw [hc]; push_cast; ring⟩
      rw [hc]
      exact Nat.le_mul_of_pos_left _ (Nat.one_le_cast.1 hi')
  exact ⟨h, hh, D, one_pos.trans_le h₁, h₂, fun i hi hi' =>
    (h₃ i hi hi').imp fun c hc => hc.2⟩

theorem divStd_of_isInitial {J : Type u} [PAMinus J] {g : J →+* M} (hg : IsInitial g)
    (h : DivStd M) : DivStd J := by
  intro x d hd
  obtain ⟨q, r, hr, hx⟩ := h (g x) d hd
  have hq : q ≤ g x := by
    rw [hx]
    exact (le_mul_of_one_le_left' (Nat.one_le_cast.2 hd)).trans le_self_add
  obtain ⟨q, rfl⟩ := hg.exists_eq hq
  exact ⟨q, r, hr, hg.strictMono.injective (by
    rw [hx, map_add, map_mul, map_natCast, map_natCast])⟩

end P0025
