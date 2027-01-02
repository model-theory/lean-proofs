module

public import Formalized.P0149.Obstructions

/-!
# A positive proportion of good pairs

We choose the additive gap first. The bound on the number of matches is then fixed
while the output dimension grows. This makes the obstructions rare, even after
summing over all allowed tuple lengths.
-/

@[expose] public section

open Module Function LinearMap

namespace P0149

noncomputable section

variable {p : ℕ} [Fact p.Prime] {X E Y : Type*} [AddCommGroup X] [Module (ZMod p) X]
  [AddCommGroup E] [Module (ZMod p) E] [AddCommGroup Y] [Module (ZMod p) Y]
  [Finite X] [Finite E] [Finite Y] {T : X →ₗ[ZMod p] E →ₗ[ZMod p] Y}
  (ℓ : E →ₗ[ZMod p] ZMod p) (a : E → Y)

theorem obstruction_exponents {m e f c K s : ℕ} (he : e ≤ m + c) (hf : 2 * f ≤ e)
    (hm : 2 * ((c + 6) * (K + 1) + c + 10) ≤ m) (hs : s ≤ K) :
    e * s + s + (2 + 2 * s) + (K + 5) ≤ m + (m - 1) * s ∧
    e * s + s + f + 2 * (s + 1) + (K + 5) ≤ (m - 1) * (s + 1) := by
  cases m with
  | zero => omega
  | succ m =>
    rw [Nat.succ_sub_one]
    constructor <;> nlinarith [Nat.mul_le_mul_right s he, Nat.mul_le_mul_left c hs]

theorem small_probability (p : ℕ) [Fact p.Prime] (K : ℕ) :
    ((K : ℝ) + 1) * ((p : ℝ) ^ (K + 5))⁻¹ ≤ 1 / 8 := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have h : K + 1 ≤ p ^ K := Nat.lt_pow_self (n := K) (Fact.out : p.Prime).one_lt
  have h8 : 8 ≤ p ^ 5 := le_trans (by decide : 8 ≤ 2 ^ 5)
    (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le _)
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num), one_mul, pow_add]
  exact_mod_cast Nat.mul_le_mul h h8

theorem freq_lengths (p : ℕ) [Fact p.Prime] {α : Type*} [Finite α] {K : ℕ}
    (P : α → ℕ → Prop)
    (h : ∀ s ≤ K, freq (fun x => P x s) ≤ ((p : ℝ) ^ (K + 5))⁻¹) :
    freq (fun x => ∃ s ≤ K, P x s) ≤ 1 / 8 := by
  have hb := freq_exists_le (fun x (s : Fin (K + 1)) => P x s)
    fun s => h s (Nat.le_of_lt_succ s.isLt)
  rw [Nat.card_fin, Nat.cast_add, Nat.cast_one] at hb
  refine (freq_mono ?_).trans (hb.trans (small_probability p K))
  rintro x ⟨s, hs, hp⟩
  exact ⟨⟨s, Nat.lt_succ_of_le hs⟩, hp⟩

theorem product_bound {α β : Type*} [Finite α] [Finite β] [Nonempty α] {u : ℝ}
    {P : α × β → Prop} (h : ∀ x, freq (fun z => P (x, z)) ≤ u) :
    freq P ≤ u := by
  rw [freq_prod]
  exact (avg_mono h).trans_eq (avg_const u)

theorem plane_bound {m : ℕ} (p : ℕ) [Fact p.Prime] (hm : 7 ≤ m) :
    (p : ℝ) ^ 2 * ((p : ℝ) ^ m)⁻¹ ≤ 1 / 8 := by
  have hb := powers_product_le_inv (a := 0) (b := 2) (c := m) (k := 5) p (by omega)
  simpa using hb.trans (by simpa using small_probability p 0 :
    ((p : ℝ) ^ 5)⁻¹ ≤ 1 / 8)

theorem freq_four {X : Type*} [Finite X] {P Q R S : X → Prop} (hP : freq P ≤ 1 / 8)
    (hQ : freq Q ≤ 1 / 8) (hR : freq R ≤ 1 / 8) (hS : freq S ≤ 1 / 8) :
    freq (fun x => P x ∨ Q x ∨ R x ∨ S x) ≤ 1 / 2 := by
  have h := freq_union R S
  have h' := freq_union Q (fun x => R x ∨ S x)
  apply (freq_union P (fun x => Q x ∨ R x ∨ S x)).trans
  linarith


theorem Rich.freq_good (h : Rich T) {c K : ℕ}
    (he : finrank (ZMod p) E ≤ finrank (ZMod p) Y + c)
    (hm : 2 * ((c + 6) * (K + 1) + c + 10) ≤ finrank (ZMod p) Y)
    (hK : 8 * p ^ (c + 3) ≤ K) :
    1 / 2 ≤ freq (fun x : (Plane p →ₗ[ZMod p] Y) × X => h.Good ℓ a K x.1 x.2) := by
  let P := (Plane p →ₗ[ZMod p] Y) × X
  have h1 : freq (fun x : P => ¬Injective x.1) ≤ 1 / 8 := by
    rw [freq_prod]
    simp only [freq, avg_const]
    exact (freq_plane_singular p Y).trans (plane_bound p (by omega))
  have h2 : freq (fun x : P => K ≤ Nat.card (hits T ℓ a x.1 x.2)) ≤ 1 / 8 :=
    product_bound fun u => h.freq_many_hits ℓ a u he hK
  have h3 : freq (fun x : P => ∃ s ≤ K, BadA T ℓ a x.1 x.2 s) ≤ 1 / 8 :=
    freq_lengths p (fun x : P => BadA T ℓ a x.1 x.2) fun s hs =>
      h.freq_A ℓ a (obstruction_exponents he (f := 0) (by omega) hm hs).1
  have h4 : freq (fun x : P => ∃ s ≤ K, h.BadB ℓ a x.1 x.2 s) ≤ 1 / 8 :=
    product_bound fun u => freq_lengths p (fun z => h.BadB ℓ a u z) fun s hs =>
      h.freq_B ℓ a u (obstruction_exponents he (h.readout_bound u) hm hs).2
  have hb : freq (fun x : P => ¬h.Good ℓ a K x.1 x.2) ≤ 1 / 2 := by
    refine (freq_mono ?_).trans (freq_four h1 h2 h3 h4)
    intro x hx
    by_contra! hn
    exact hx hn
  rw [freq_not] at hb
  linarith

end

end P0149
