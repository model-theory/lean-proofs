module

public import Formalized.P0017.Defs
public import Formalized.P0017.Groups
public import Formalized.P0017.Hol
public import Formalized.P0017.Weight

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded changes of the sequence

Let `f` and `g` be sequences of natural numbers with a bounded difference. We show that there is a
bi-Lipschitz bijection between the groups `G_f` and `G_g` of `Formalized.P0017.Groups`. So they are
quasi-isometric.

Let `p'`, `q'` and `w` be as in `Formalized.P0017.Weight`, for the sequence `d = g - f`. In a word
we replace each letter `a` by `a t ^ m`, where `m` is the value of `w` at the position of the
letter. The position is a point of the set on which `p'` and `q'` act. The letters `p` and `q`
change it, the other letters do not. At every position the word `k_n a ^ L k_n⁻¹` becomes
`k_n a ^ L k_n⁻¹ t ^ (L m)` in `G_g`, where `m` is the value of `w` at the image of the position
under `(p' ^ n q' p' ^ (-n))⁻¹`. So the word `e_j` for `f` becomes `e_j` for `g`, and every relator
of `G_f` becomes a relator of `G_g`. Hence we have a map from `G_f` to `G_g`. It is a Lipschitz map,
and the same construction with `-w` gives its inverse.

## Main definitions

* `P0017.Relators.shear`: the homomorphism from the free group that describes this substitution.

## Main results

* `P0017.Relators.shear_e`: the image of `e_j`.
* `P0017.Relators.biLipschitzEquivalent_of_bounded`: if the difference of `f` and `g` is bounded,
  then there is a bi-Lipschitz bijection between the two groups.
* `P0017.Relators.quasiIsometric_of_bounded`: in particular they are quasi-isometric.
-/

@[expose] public section

open scoped commutatorElement

namespace P0017.Relators

section Shear

variable {S H : Type*} [Group H] (p' q' : Equiv.Perm S) (w : S → ℤ) (c : F →* H)

/-- The homomorphism that replaces each letter `a` by `a t ^ m`, where `m` is the value of `w` at
the position of the letter. The letters `p` and `q` change the position. -/
def shear : F →* Hol S H :=
  FreeGroup.lift ![⟨fun z => c a * c t ^ w z, 1⟩, .const (c b, 1), .const (c p, p'),
    .const (c q, q'), .const (c t, 1)]

theorem shear_a : shear p' q' w c a = ⟨fun z => c a * c t ^ w z, 1⟩ := by simp [shear, a]
theorem shear_b : shear p' q' w c b = .const (c b, 1) := by simp [shear, b]
theorem shear_p : shear p' q' w c p = .const (c p, p') := by simp [shear, p]
theorem shear_q : shear p' q' w c q = .const (c q, q') := by simp [shear, q]
theorem shear_t : shear p' q' w c t = .const (c t, 1) := by simp [shear, t]

theorem shear_k (n : ℕ) :
    shear p' q' w c (k n) = .const (c (k n), p' ^ n * q' * (p' ^ n)⁻¹) := by
  simp only [k, map_mul, map_inv, map_pow, shear_p, shear_q]
  rw [← map_pow, ← map_mul, ← map_inv, ← map_mul]
  rfl

variable {c}

theorem shear_a_pow (hta : Commute (c t) (c a)) (L : ℕ) :
    shear p' q' w c (a ^ L) = ⟨fun z => c a ^ L * c t ^ (L * w z), 1⟩ := by
  induction L with
  | zero => exact Hol.ext' (fun z => by simp) rfl
  | succ L ih =>
    rw [pow_succ, map_mul, ih, shear_a]
    refine Hol.ext' (fun z => ?_) rfl
    rw [Hol.mul_left_apply]
    change c a ^ L * c t ^ (L * w z) * (c a * c t ^ w z) = _
    rw [mul_assoc, ← mul_assoc (c t ^ _) (c a), (hta.zpow_left _).eq, mul_assoc, ← zpow_add,
      ← mul_assoc, ← pow_succ]
    congr 2
    push_cast; ring

theorem commute_t_k (htp : Commute (c t) (c p)) (htq : Commute (c t) (c q)) (n : ℕ) :
    Commute (c t) (c (k n)) := by
  simp only [k, map_mul, map_inv, map_pow]
  exact ((htp.pow_right n).mul_right htq).mul_right (htp.pow_right n).inv_right

theorem commute_t_arm (hta : Commute (c t) (c a)) (htp : Commute (c t) (c p))
    (htq : Commute (c t) (c q)) (L n : ℕ) : Commute (c t) (c (arm L n)) := by
  simp only [arm, map_mul, map_inv, map_pow]
  have := commute_t_k htp htq n
  exact (this.mul_right (hta.pow_right L)).mul_right this.inv_right

theorem shear_arm (hta : Commute (c t) (c a)) (htp : Commute (c t) (c p))
    (htq : Commute (c t) (c q)) (L n : ℕ) :
    shear p' q' w c (arm L n) =
      ⟨fun z => c (arm L n) * c t ^ (L * w ((p' ^ n * q' * (p' ^ n)⁻¹)⁻¹ z)), 1⟩ := by
  have hk := commute_t_k htp htq n
  rw [arm, map_mul, map_mul, map_inv, shear_k, shear_a_pow p' q' w hta, ← map_inv]
  refine Hol.ext' (fun z => ?_) (by simp [SemidirectProduct.mul_right])
  change c (k n) * (c a ^ L * c t ^ (L * w ((p' ^ n * q' * (p' ^ n)⁻¹)⁻¹ z))) * (c (k n))⁻¹ = _
  simp only [map_mul, map_inv, map_pow, mul_assoc]
  rw [(hk.inv_right.zpow_left _).eq]

theorem mul_zpow_aux {H : Type*} [Group H] {T X Y Z : H} (hY : Commute T Y) (hZ : Commute T Z)
    (i j l m : ℤ) :
    X * T ^ i * (Y * T ^ j) * (Z * T ^ l) * T ^ m = X * Y * Z * T ^ (i + j + l + m) := by
  have h₁ := (hY.zpow_left i).eq
  have h₂ := (hZ.zpow_left (i + j)).eq
  calc X * T ^ i * (Y * T ^ j) * (Z * T ^ l) * T ^ m
      = X * (T ^ i * Y) * T ^ j * Z * T ^ l * T ^ m := by simp only [mul_assoc]
    _ = X * Y * (T ^ (i + j) * Z) * T ^ l * T ^ m := by rw [h₁, zpow_add]; simp only [mul_assoc]
    _ = X * Y * Z * T ^ (i + j + l + m) := by
      rw [h₂, zpow_add _ (i + j + l), zpow_add _ (i + j)]; simp only [mul_assoc]

theorem shear_e {f g : ℕ → ℕ} (hta : Commute (c t) (c a)) (htp : Commute (c t) (c p))
    (htq : Commute (c t) (c q))
    (h : ∀ j x, w ((p' ^ (3 * j) * q' * (p' ^ (3 * j))⁻¹)⁻¹ x) +
        w ((p' ^ (3 * j + 1) * q' * (p' ^ (3 * j + 1))⁻¹)⁻¹ x) +
        w ((p' ^ (3 * j + 2) * q' * (p' ^ (3 * j + 2))⁻¹)⁻¹ x) = (g j : ℤ) - f j) (j : ℕ) :
    shear p' q' w c (e f j) = .const (c (e g j), 1) := by
  have harm := commute_t_arm hta htp htq
  rw [e, u, map_mul, map_mul, map_mul, shear_arm p' q' w hta htp htq,
    shear_arm p' q' w hta htp htq, shear_arm p' q' w hta htp htq, map_pow, shear_t, ← map_pow]
  refine Hol.ext' (fun z => ?_) (by simp [SemidirectProduct.mul_right])
  simp only [Hol.mul_left_apply, SemidirectProduct.mul_right, mul_one, inv_one,
    Equiv.Perm.one_apply, Hol.const_left, Prod.pow_fst]
  rw [← zpow_natCast (c t), mul_zpow_aux (harm _ _) (harm _ _), ← mul_add, ← mul_add, h, e, u,
    map_mul, map_mul, map_mul, map_pow, ← zpow_natCast (c t)]
  congr 2
  push_cast; ring

end Shear

section Shear

variable {S : Type*} (p' q' : Equiv.Perm S) (w : S → ℤ)

theorem wordLength_shear_le {D : ℕ} (hw : ∀ x, |w x| ≤ D) (M : Subgroup F) [M.Normal] (W : F)
    (z : S) :
    wordLength M ((shear p' q' w (QuotientGroup.mk' M) W).left z) ≤ (1 + D) * W.norm := by
  have hmk (x : F) : wordLength M (QuotientGroup.mk' M x) ≤ x.norm := wordLength_mk_le M x
  -- one letter
  have h₁ (i : Fin 5) (z : S) :
      wordLength M ((shear p' q' w (QuotientGroup.mk' M) (.of i)).left z) ≤ 1 + D := by
    have h₀ (i : Fin 5) : wordLength M (QuotientGroup.mk' M (.of i)) ≤ 1 + D :=
      (hmk _).trans (by rw [FreeGroup.norm_of]; omega)
    fin_cases i
    · change wordLength M ((shear p' q' w (QuotientGroup.mk' M) a).left z) ≤ 1 + D
      rw [shear_a]
      change wordLength M (QuotientGroup.mk' M a * QuotientGroup.mk' M t ^ w z) ≤ 1 + D
      rw [← map_zpow]
      refine (wordLength_mul_le M _ _).trans (add_le_add ((hmk _).trans ?_) ((hmk _).trans ?_))
      · rw [a, FreeGroup.norm_of]
      · rw [t, FreeGroup.norm_of_zpow]
        have : ((w z).natAbs : ℤ) ≤ D := by rw [Int.natCast_natAbs]; exact hw z
        omega
    · change wordLength M ((shear p' q' w (QuotientGroup.mk' M) b).left z) ≤ 1 + D
      rw [shear_b]; exact h₀ 1
    · change wordLength M ((shear p' q' w (QuotientGroup.mk' M) p).left z) ≤ 1 + D
      rw [shear_p]; exact h₀ 2
    · change wordLength M ((shear p' q' w (QuotientGroup.mk' M) q).left z) ≤ 1 + D
      rw [shear_q]; exact h₀ 3
    · change wordLength M ((shear p' q' w (QuotientGroup.mk' M) t).left z) ≤ 1 + D
      rw [shear_t]; exact h₀ 4
  have key (L : List (Fin 5 × Bool)) (z : S) :
      wordLength M ((shear p' q' w (QuotientGroup.mk' M) (FreeGroup.mk L)).left z) ≤
        (1 + D) * L.length := by
    induction L generalizing z with
    | nil => simp [← FreeGroup.one_eq_mk]
    | cons x L ih =>
      obtain ⟨i, ε⟩ := x
      rw [mk_cons, map_mul, Hol.mul_left_apply, List.length_cons, mul_add, mul_one, add_comm]
      refine (wordLength_mul_le M _ _).trans (add_le_add ?_ (ih _))
      cases ε
      · simp only [Bool.false_eq_true, ite_false]
        rw [map_inv, Hol.inv_left_apply, wordLength_inv]
        exact h₁ i _
      · simp only [ite_true]
        exact h₁ i z
  have := key W.toWord z
  rwa [FreeGroup.mk_toWord] at this

/-- The relation between `f`, `g` and the weight `w`. -/
def IsWeight (f g : ℕ → ℕ) : Prop :=
  ∀ j x, w ((p' ^ (3 * j) * q' * (p' ^ (3 * j))⁻¹)⁻¹ x) +
    w ((p' ^ (3 * j + 1) * q' * (p' ^ (3 * j + 1))⁻¹)⁻¹ x) +
    w ((p' ^ (3 * j + 2) * q' * (p' ^ (3 * j + 2))⁻¹)⁻¹ x) = (g j : ℤ) - f j

variable {p' q' w}

theorem IsWeight.neg {f g : ℕ → ℕ} (h : IsWeight p' q' w f g) : IsWeight p' q' (-w) g f :=
  fun j x => by have := h j x; simp only [Pi.neg_apply]; omega

theorem IsWeight.le_ker {f g : ℕ → ℕ} (h : IsWeight p' q' w f g) :
    N f ≤ (shear p' q' w (QuotientGroup.mk' (N g))).ker := by
  have hta := commute_mk (comm_ta g Set.univ)
  have htp := commute_mk (comm_tp g Set.univ)
  have htq := commute_mk (comm_tq g Set.univ)
  refine relN_le_ker _ ?_ ?_ ?_ fun j _ => ?_
  · rw [shear_t, shear_a]
    refine Hol.ext' (fun z => ?_) (by simp [SemidirectProduct.mul_right])
    exact (hta.mul_right ((Commute.refl _).zpow_right (w z))).eq
  · rw [shear_t, shear_p]
    exact Commute.map (Prod.ext htp.eq (by simp) :
      (QuotientGroup.mk' (N g) t, (1 : Equiv.Perm S)) * (QuotientGroup.mk' _ p, p') =
        (QuotientGroup.mk' _ p, p') * (QuotientGroup.mk' _ t, 1)) Hol.const
  · rw [shear_t, shear_q]
    exact Commute.map (Prod.ext htq.eq (by simp) :
      (QuotientGroup.mk' (N g) t, (1 : Equiv.Perm S)) * (QuotientGroup.mk' _ q, q') =
        (QuotientGroup.mk' _ q, q') * (QuotientGroup.mk' _ t, 1)) Hol.const
  · rw [shear_b, shear_e p' q' w hta htp htq h, ← map_inv, ← map_mul, ← map_mul]
    have := commute_mk (rel_mem (f := g) (Set.mem_univ j))
    rw [map_mul, map_mul, map_inv] at this
    exact Commute.map (Prod.ext this.eq (by simp) :
      (QuotientGroup.mk' (N g) b, (1 : Equiv.Perm S)) *
          ((QuotientGroup.mk' _ (e g j), 1) * (QuotientGroup.mk' _ b, 1) *
            (QuotientGroup.mk' _ (e g j), 1)⁻¹) =
        (QuotientGroup.mk' _ (e g j), 1) * (QuotientGroup.mk' _ b, 1) *
          (QuotientGroup.mk' _ (e g j), 1)⁻¹ * (QuotientGroup.mk' _ b, 1)) Hol.const

/-- The homomorphism `shear`, on the group that is given by `f`. -/
def IsWeight.hom {f g : ℕ → ℕ} (h : IsWeight p' q' w f g) :
    F ⧸ N f →* Hol S (F ⧸ N g) :=
  QuotientGroup.lift _ _ h.le_ker

theorem IsWeight.hom_mk {f g : ℕ → ℕ} (h : IsWeight p' q' w f g) (W : F) :
    h.hom (QuotientGroup.mk' _ W) = shear p' q' w (QuotientGroup.mk' (N g)) W := rfl

/-- The homomorphism for `-w` takes the change back. -/
theorem IsWeight.hom_neg_hom {f g : ℕ → ℕ} (h : IsWeight p' q' w f g) (x : F ⧸ N f) :
    ∀ z, (h.neg.hom ((h.hom x).left z)).left z = x ∧
      (h.neg.hom ((h.hom x).left z)).right = (h.hom x).right := by
  have hmul (x y : F ⧸ N f)
      (hx : ∀ z, (h.neg.hom ((h.hom x).left z)).left z = x ∧
        (h.neg.hom ((h.hom x).left z)).right = (h.hom x).right)
      (hy : ∀ z, (h.neg.hom ((h.hom y).left z)).left z = y ∧
        (h.neg.hom ((h.hom y).left z)).right = (h.hom y).right) (z : S) :
      (h.neg.hom ((h.hom (x * y)).left z)).left z = x * y ∧
        (h.neg.hom ((h.hom (x * y)).left z)).right = (h.hom (x * y)).right := by
    rw [map_mul, Hol.mul_left_apply, map_mul, SemidirectProduct.mul_right,
      SemidirectProduct.mul_right, (hx z).2, (hy _).2, Hol.mul_left_apply, (hx z).1, (hx z).2,
      (hy _).1]
    exact ⟨rfl, rfl⟩
  have hinv (x : F ⧸ N f)
      (hx : ∀ z, (h.neg.hom ((h.hom x).left z)).left z = x ∧
        (h.neg.hom ((h.hom x).left z)).right = (h.hom x).right) (z : S) :
      (h.neg.hom ((h.hom x⁻¹).left z)).left z = x⁻¹ ∧
        (h.neg.hom ((h.hom x⁻¹).left z)).right = (h.hom x⁻¹).right := by
    rw [map_inv, Hol.inv_left_apply, map_inv, Hol.inv_left_apply, SemidirectProduct.inv_right,
      SemidirectProduct.inv_right, (hx _).2, (hx _).1]
    exact ⟨rfl, rfl⟩
  have hconst (i : Fin 5) (π : Equiv.Perm S)
      (h₁ : h.hom (QuotientGroup.mk' _ (.of i)) = .const (QuotientGroup.mk' _ (.of i), π))
      (h₂ : h.neg.hom (QuotientGroup.mk' _ (.of i)) = .const (QuotientGroup.mk' _ (.of i), π))
      (z : S) : (h.neg.hom ((h.hom (QuotientGroup.mk' _ (.of i))).left z)).left z =
          QuotientGroup.mk' _ (.of i) ∧
        (h.neg.hom ((h.hom (QuotientGroup.mk' _ (.of i))).left z)).right =
          (h.hom (QuotientGroup.mk' _ (.of i))).right := by
    rw [h₁, Hol.const_left, h₂, Hol.const_left, Hol.const_right, Hol.const_right]
    exact ⟨rfl, rfl⟩
  have hof (i : Fin 5) (z : S) : (h.neg.hom ((h.hom (QuotientGroup.mk' _ (.of i))).left z)).left z =
          QuotientGroup.mk' _ (.of i) ∧
        (h.neg.hom ((h.hom (QuotientGroup.mk' _ (.of i))).left z)).right =
          (h.hom (QuotientGroup.mk' _ (.of i))).right := by
    fin_cases i
    · change (h.neg.hom ((h.hom (QuotientGroup.mk' _ a)).left z)).left z = QuotientGroup.mk' _ a ∧
        (h.neg.hom ((h.hom (QuotientGroup.mk' _ a)).left z)).right =
          (h.hom (QuotientGroup.mk' _ a)).right
      rw [h.hom_mk, shear_a]
      change (h.neg.hom (QuotientGroup.mk' _ a * QuotientGroup.mk' _ t ^ w z)).left z = _ ∧
        (h.neg.hom (QuotientGroup.mk' _ a * QuotientGroup.mk' _ t ^ w z)).right = 1
      rw [map_mul, map_zpow, h.neg.hom_mk, h.neg.hom_mk, shear_a, shear_t, ← map_zpow]
      refine ⟨?_, by simp [SemidirectProduct.mul_right]⟩
      rw [Hol.mul_left_apply, Hol.const_left]
      change QuotientGroup.mk' (N f) a * QuotientGroup.mk' (N f) t ^ (-w z) *
        QuotientGroup.mk' (N f) t ^ w z = _
      rw [mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
    · exact hconst 1 1 (shear_b ..) (shear_b ..) z
    · exact hconst 2 p' (shear_p ..) (shear_p ..) z
    · exact hconst 3 q' (shear_q ..) (shear_q ..) z
    · exact hconst 4 1 (shear_t ..) (shear_t ..) z
  obtain ⟨W, rfl⟩ := QuotientGroup.mk'_surjective _ x
  induction W using FreeGroup.induction_on with
  | one =>
    intro z
    rw [map_one, map_one]
    change (h.neg.hom 1).left z = 1 ∧ (h.neg.hom 1).right = 1
    rw [map_one]; exact ⟨rfl, rfl⟩
  | of i => exact hof i
  | inv_of i hi => rw [map_inv]; exact hinv _ hi
  | mul x y hx hy => rw [map_mul]; exact hmul _ _ hx hy

end Shear

/-- **Bounded changes.** If the difference of `f` and `g` is bounded, then there is a bi-Lipschitz
bijection between the groups of `f` and `g`. -/
theorem biLipschitzEquivalent_of_bounded {f g : ℕ → ℕ} {D : ℕ}
    (h : ∀ j, f j ≤ g j + D ∧ g j ≤ f j + D) :
    BiLipschitzEquivalent (N f) (N g) := by
  obtain ⟨S, p', q', w, ⟨z⟩, hw, hS⟩ := exists_weight (D := D) (fun j => (g j : ℤ) - f j)
    fun j => by have := h j; rw [abs_le]; omega
  have hS : IsWeight p' q' w f g := hS
  have hw' (x : S) : |(-w) x| ≤ D := by rw [Pi.neg_apply, abs_neg]; exact hw x
  -- the two maps are inverse to each other
  have h₁ (x) : (hS.neg.hom ((hS.hom x).left z)).left z = x := (hS.hom_neg_hom x z).1
  have h₂ (y) : (hS.hom ((hS.neg.hom y).left z)).left z = y := by
    have := (hS.neg.hom_neg_hom y z).1
    simp only [neg_neg] at this
    exact this
  -- both maps are Lipschitz
  have hL {f g : ℕ → ℕ} {w : S → ℤ} (hw : ∀ x, |w x| ≤ D) (hS : IsWeight p' q' w f g)
      (x y : F ⧸ N f) : wordDist (N g) ((hS.hom x).left z) ((hS.hom y).left z) ≤
        (1 + D) * wordDist (N f) x y := by
    obtain ⟨W, hW, hn⟩ := exists_word (N f) (x⁻¹ * y)
    have hy : y = x * QuotientGroup.mk' _ W := by
      rw [QuotientGroup.mk'_apply, hW, mul_inv_cancel_left]
    rw [wordDist, wordDist, ← hn]
    conv_lhs => rw [hy]
    rw [map_mul, Hol.mul_left_apply, inv_mul_cancel_left]
    exact wordLength_shear_le p' q' w hw _ W _
  refine .of_le (K := 1 + D) ⟨fun x => (hS.hom x).left z, fun y => (hS.neg.hom y).left z, h₁, h₂⟩
    (fun x y => hL hw hS x y) fun x y => ?_
  have := hL hw' hS.neg ((hS.hom x).left z) ((hS.hom y).left z)
  rw [h₁, h₁] at this
  exact this

/-- If the difference of `f` and `g` is bounded, then the groups of `f` and `g` are
quasi-isometric. -/
theorem quasiIsometric_of_bounded {f g : ℕ → ℕ} {D : ℕ}
    (h : ∀ j, f j ≤ g j + D ∧ g j ≤ f j + D) :
    QuasiIsometric (N f) (N g) :=
  (biLipschitzEquivalent_of_bounded h).quasiIsometric

end P0017.Relators
