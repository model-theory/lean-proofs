module

public import Formalized.Common.RealFieldWith
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Definable homomorphisms in polynomially bounded structures

Let `M` be an o-minimal expansion of the field of real numbers.

* A definable subgroup of the additive group of real numbers is trivial or the whole group
  (`P0066.Poly.addSubgroup_eq_bot_or_eq_top`), and the same is true for the multiplicative group of
  positive real numbers (`P0066.Poly.eq_singleton_or_eq_Ioi`).
* If `M` is polynomially bounded, then there is no definable homomorphism other than zero from the
  multiplicative group of positive real numbers to the additive group of real numbers
  (`P0066.Poly.eq_zero_of_map_mul`). Otherwise the homomorphism would be bijective, and its inverse
  would grow like an exponential function.
-/

@[expose] public section

open Filter FirstOrder FirstOrder.Language Set Topology

universe u v

namespace P0066.Poly

/-- A subgroup of the real numbers that contains an interval is the whole group. -/
theorem eq_top_of_Ioo_subset (G : AddSubgroup ℝ) {a b : ℝ} (hab : a < b)
    (hsub : Ioo a b ⊆ (G : Set ℝ)) : G = ⊤ := by
  have hopen : IsOpen (G : Set ℝ) := by
    refine AddSubgroup.isOpen_of_mem_nhds G (g := (a + b) / 2) ?_
    exact mem_of_superset (Ioo_mem_nhds (by linarith) (by linarith)) hsub
  have hclopen : IsClopen (G : Set ℝ) := ⟨AddSubgroup.isClosed_of_isOpen G hopen, hopen⟩
  exact SetLike.coe_injective (by simpa using hclopen.eq_univ ⟨0, G.zero_mem⟩)

variable {L : Language.{u, v}} [L.Structure ℝ]

/-- An infinite definable set of real numbers contains an interval. -/
theorem exists_Ioo_subset [L.IsOMinimal ℝ] {S : Set ℝ} (hS : L.IsDefinableSetOver (univ : Set ℝ) S)
    (hinf : S.Infinite) : ∃ a b, a < b ∧ Ioo a b ⊆ S :=
  ((isDefinableSetOver_iff_definable₁.1 hS).isFiniteUnionOfPointsAndIntervals
    ).infinite_iff_exists_Ioo_subset.1 hinf

theorem addSubgroup_eq_bot_or_eq_top [L.IsOMinimal ℝ] (G : AddSubgroup ℝ)
    (hG : L.IsDefinableSetOver (univ : Set ℝ) (G : Set ℝ)) : G = ⊥ ∨ G = ⊤ := by
  refine or_iff_not_imp_left.2 fun hne => ?_
  obtain ⟨⟨x, hxG⟩, hx⟩ := AddSubgroup.ne_bot_iff_exists_ne_zero.1 hne
  have hx : x ≠ 0 := fun h => hx (Subtype.ext h)
  obtain ⟨a, b, hab, hsub⟩ := exists_Ioo_subset hG
    (infinite_of_injective_forall_mem (f := fun k : ℕ => k • x)
      (fun k l h => by simpa [hx] using h) fun k => G.nsmul_mem hxG k)
  exact eq_top_of_Ioo_subset G hab hsub

/-- A definable subgroup of the multiplicative group of positive real numbers is trivial or the
whole group. -/
theorem eq_singleton_or_eq_Ioi [L.IsOMinimal ℝ] {P : Set ℝ}
    (hP : L.IsDefinableSetOver (univ : Set ℝ) P) (hpos : ∀ x ∈ P, 0 < x) (h1 : (1 : ℝ) ∈ P)
    (hmul : ∀ x ∈ P, ∀ y ∈ P, x * y ∈ P) (hinv : ∀ x ∈ P, x⁻¹ ∈ P) : P = {1} ∨ P = Ioi 0 := by
  by_cases h : ∃ x ∈ P, x ≠ 1
  swap
  · push Not at h
    exact .inl (eq_singleton_iff_unique_mem.2 ⟨h1, h⟩)
  right
  obtain ⟨x, hx, hx1⟩ := h
  obtain ⟨a, b, hab, hsub⟩ := exists_Ioo_subset hP
    (infinite_of_injective_forall_mem (f := fun k : ℕ => x ^ k)
      (pow_right_injective₀ (hpos x hx) hx1) fun k => by
        induction k with
        | zero => simpa using h1
        | succ k ih =>
          rw [pow_succ]
          exact hmul _ ih _ hx)
  -- the logarithms of the elements
  let G : AddSubgroup ℝ :=
    { carrier := {u | Real.exp u ∈ P}
      add_mem' := fun {u v} hu hv => by
        change Real.exp (u + v) ∈ P
        rw [Real.exp_add]
        exact hmul _ hu _ hv
      zero_mem' := by simpa using h1
      neg_mem' := fun {u} hu => by
        change Real.exp (-u) ∈ P
        rw [Real.exp_neg]
        exact hinv _ hu }
  obtain ⟨c, hac, hcb⟩ := exists_between hab
  have hc : 0 < c := hpos c (hsub ⟨hac, hcb⟩)
  have hG : G = ⊤ := by
    refine eq_top_of_Ioo_subset G (Real.log_lt_log hc hcb) fun u hu => hsub ⟨?_, ?_⟩
    · exact hac.trans ((Real.log_lt_iff_lt_exp hc).1 hu.1)
    · exact (Real.lt_log_iff_exp_lt (hc.trans hcb)).1 hu.2
  refine Subset.antisymm hpos fun y hy => ?_
  have h2 : Real.log y ∈ G := hG ▸ AddSubgroup.mem_top _
  simpa only [Real.exp_log hy] using show Real.exp (Real.log y) ∈ P from h2

/-- If a definable function in a polynomially bounded structure has the values `a ^ n` at the
natural numbers `n`, then `a ≤ 1`. -/
theorem le_one_of_forall_pow (hL : L.IsPolynomiallyBounded) {E : ℝ → ℝ}
    (hE : L.DefinableOver (univ : Set ℝ) E) {a : ℝ} (ha : ∀ n : ℕ, E n = a ^ n) : a ≤ 1 := by
  by_contra! h
  obtain ⟨m, hm⟩ := hL E (definableOver_iff_definable.1
    (by fun_prop : L.DefinableOver (univ : Set ℝ) fun v : Fin 2 → ℝ => v 1 = E (v 0)))
  have h1 : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ m / a ^ n < 1 :=
    (tendsto_pow_const_div_const_pow_of_one_lt m h).eventually_lt_const one_pos
  obtain ⟨n, h2, h3⟩ := (h1.and (tendsto_natCast_atTop_atTop.eventually hm)).exists
  rw [div_lt_one (by positivity)] at h2
  rw [ha, abs_of_pos (by positivity)] at h3
  exact h2.not_ge h3

/-- In a polynomially bounded o-minimal structure there is no definable homomorphism other than zero
from the multiplicative group of positive real numbers to the additive group of real numbers. -/
theorem eq_zero_of_map_mul [L.IsOrdered] [L.OrderedStructure ℝ] [L.DefinableField ℝ]
    [L.IsOMinimal ℝ] (hL : L.IsPolynomiallyBounded) {h : ℝ → ℝ}
    (hh : L.DefinableOver (univ : Set ℝ) h)
    (hmul : ∀ x y, 0 < x → 0 < y → h (x * y) = h x + h y) {x : ℝ} (hx : 0 < x) : h x = 0 := by
  have h1 : h 1 = 0 := by simpa using hmul 1 1 one_pos one_pos
  have hinv {x : ℝ} (hx : 0 < x) : h x⁻¹ = -h x := by
    have h2 := hmul x x⁻¹ hx (inv_pos.2 hx)
    rw [mul_inv_cancel₀ hx.ne', h1] at h2
    linarith
  rcases eq_singleton_or_eq_Ioi (L := L) (P := {x | 0 < x ∧ h x = 0})
    (by unfold IsDefinableSetOver; simp only [mem_ofPred_eq]; fun_prop) (fun x hx => hx.1)
    ⟨one_pos, h1⟩ (fun x hx y hy => ⟨mul_pos hx.1 hy.1, by rw [hmul x y hx.1 hy.1, hx.2, hy.2,
      add_zero]⟩) (fun x hx => ⟨inv_pos.2 hx.1, by rw [hinv hx.1, hx.2, neg_zero]⟩) with h2 | h2
  swap
  · exact (h2 ▸ hx : x ∈ {x | 0 < x ∧ h x = 0}).2
  exfalso
  -- the homomorphism is injective
  have hinj {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : h x = h y) : x = y := by
    have h3 : x * y⁻¹ ∈ {x | 0 < x ∧ h x = 0} := ⟨by positivity, by
      rw [hmul x y⁻¹ hx (inv_pos.2 hy), hinv hy, hxy, add_neg_cancel]⟩
    rw [h2, mem_singleton_iff, mul_inv_eq_one₀ hy.ne'] at h3
    exact h3
  -- and surjective
  let G : AddSubgroup ℝ :=
    { carrier := {u | ∃ x, 0 < x ∧ h x = u}
      add_mem' := by
        rintro u v ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x * y, mul_pos hx hy, hmul x y hx hy⟩
      zero_mem' := ⟨1, one_pos, h1⟩
      neg_mem' := by
        rintro u ⟨x, hx, rfl⟩
        exact ⟨x⁻¹, inv_pos.2 hx, hinv hx⟩ }
  have hG : G = ⊤ := by
    refine (addSubgroup_eq_bot_or_eq_top (L := L) G ?_).resolve_left fun hG => ?_
    · change L.DefinableOver (univ : Set ℝ) fun u : ℝ => ∃ x, 0 < x ∧ h x = u
      fun_prop
    · have h3 : h 2 ∈ G := ⟨2, two_pos, rfl⟩
      rw [hG, AddSubgroup.mem_bot] at h3
      have h4 : (2 : ℝ) ∈ ({1} : Set ℝ) := h2 ▸ ⟨two_pos, h3⟩
      norm_num at h4
  have hsurj (u : ℝ) : ∃ x, 0 < x ∧ h x = u := (hG ▸ AddSubgroup.mem_top u : u ∈ G)
  choose E hE0 hE using hsurj
  have hEd : L.DefinableOver (univ : Set ℝ) E := by
    refine .of_graph ?_
    have h3 : (fun p : ℝ × ℝ => E p.1 = p.2) = fun p => 0 < p.2 ∧ h p.2 = p.1 := by
      funext p
      refine propext ⟨fun h4 => h4 ▸ ⟨hE0 _, hE _⟩, fun h4 => hinj (hE0 _) h4.1 ?_⟩
      rw [hE, h4.2]
    rw [h3]
    fun_prop
  have hEadd (u v : ℝ) : E (u + v) = E u * E v := hinj (hE0 _) (mul_pos (hE0 _) (hE0 _)) (by
    rw [hE, hmul _ _ (hE0 _) (hE0 _), hE, hE])
  have hE00 : E 0 = 1 := hinj (hE0 _) one_pos (by rw [hE, h1])
  have h3 : E 1 ≤ 1 := le_one_of_forall_pow hL hEd fun n => by
    induction n with
    | zero => simpa using hE00
    | succ n ih => rw [Nat.cast_succ, hEadd, ih, pow_succ]
  have h4 : E (-1) ≤ 1 := le_one_of_forall_pow hL (E := fun u => E (-u)) (by fun_prop) fun n => by
    induction n with
    | zero => simpa using hE00
    | succ n ih => rw [Nat.cast_succ, neg_add, hEadd, ih, pow_succ]
  have h5 : E 1 * E (-1) = 1 := by rw [← hEadd, add_neg_cancel, hE00]
  have h6 : E 1 = 1 := by nlinarith [hE0 1, hE0 (-1)]
  have h7 := hE 1
  rw [h6, h1] at h7
  exact zero_ne_one h7

end P0066.Poly
