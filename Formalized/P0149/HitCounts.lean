module

public import Formalized.P0149.Matches

/-!
# Counting matches with a random plane

The two basic estimates are a bound on the chance of capturing a fixed nonzero
vector in the plane, and one for hitting a fixed independent tuple in the quotient.
-/

@[expose] public section

open Module Function LinearMap Finset

namespace P0149

noncomputable section

variable {p : ℕ} [Fact p.Prime] {X E Y : Type*} [AddCommGroup X] [Module (ZMod p) X]
  [AddCommGroup E] [Module (ZMod p) E] [AddCommGroup Y] [Module (ZMod p) Y]
  [Finite X] [Finite E] [Finite Y]

theorem freq_plane_dir (y : Y) (w : Plane p) :
    freq (fun u : Plane p →ₗ[ZMod p] Y => w ≠ 0 ∧ u w = y) ≤
      ((p : ℝ) ^ finrank (ZMod p) Y)⁻¹ := by
  by_cases hw : w = 0
  · rw [freq_zero (fun _ hu => hu.1 hw)]
    positivity
  let v : Fin 1 → Plane p := fun _ => w
  have hv : LinearIndependent (ZMod p) v := LinearIndependent.of_subsingleton 0 hw
  have hb := freq_surj (p := p) (observe v) (observe_surj hv) (fun _ => y)
  rw [cardVec_real p, dim_tuple, Nat.mul_one] at hb
  refine (freq_mono ?_).trans hb.le
  exact fun _ hu => funext fun _ => hu.2

theorem freq_plane_fixed {y : Y} (hy : y ≠ 0) :
    freq (fun u : Plane p →ₗ[ZMod p] Y => y ∈ u.range) ≤
      (p : ℝ) ^ 2 * ((p : ℝ) ^ finrank (ZMod p) Y)⁻¹ := by
  have hb := freq_exists_le (fun (u : Plane p →ₗ[ZMod p] Y) w => w ≠ 0 ∧ u w = y)
    (freq_plane_dir y)
  rw [cardVec_real p, dim_plane] at hb
  refine (freq_mono ?_).trans hb
  rintro u ⟨w, rfl⟩
  exact ⟨w, fun h => hy (by rw [h, map_zero]), rfl⟩

theorem freq_plane_singular (p : ℕ) [Fact p.Prime] (Y : Type*) [AddCommGroup Y]
    [Module (ZMod p) Y] [Finite Y] :
    freq (fun u : Plane p →ₗ[ZMod p] Y => ¬ Injective u) ≤
      (p : ℝ) ^ 2 * ((p : ℝ) ^ finrank (ZMod p) Y)⁻¹ := by
  have hb := freq_exists_le (fun (u : Plane p →ₗ[ZMod p] Y) w => w ≠ 0 ∧ u w = 0)
    (freq_plane_dir (0 : Y))
  rw [cardVec_real p, dim_plane] at hb
  refine (freq_mono ?_).trans hb
  intro u hu
  by_contra! he
  apply hu
  rw [← ker_eq_bot, eq_bot_iff]
  intro w hw
  exact show w = 0 from by_contra fun hn => he w hn hw

variable {T : X →ₗ[ZMod p] E →ₗ[ZMod p] Y}
  (ℓ : E →ₗ[ZMod p] ZMod p) (a : E → Y)

omit [Finite E] in
theorem Rich.freq_tuple (h : Rich T) (u : Plane p →ₗ[ZMod p] Y)
    {s : ℕ} {v : Fin s → E} (hv : LinearIndependent (ZMod p) v) :
    freq (fun z => ∀ i, v i ∈ hits T ℓ a u z) ≤
      (p : ℝ) ^ (2 * s) * ((p : ℝ) ^ ((finrank (ZMod p) Y - 1) * s))⁻¹ := by
  let L := (observe v).comp T
  let b (w : Fin s → Plane p) (i : Fin s) := u (w i) + a (v i)
  have hb := freq_exists_le (fun z w => L z = b w) fun w =>
    freq_linear_le L (b w) (h s v hv)
  rw [cardVec_real p, dim_tuple, dim_plane] at hb
  refine (freq_mono ?_).trans hb
  intro z hz
  choose w hw using fun i => (hz i).2
  refine ⟨w, funext fun i => ?_⟩
  exact (eq_sub_iff_add_eq.mp (hw i)).symm

omit [Finite E] in
theorem Rich.freq_hit (h : Rich T) (u : Plane p →ₗ[ZMod p] Y) (y : E) :
    freq (fun z => y ∈ hits T ℓ a u z) ≤
      (p : ℝ) ^ 2 * ((p : ℝ) ^ (finrank (ZMod p) Y - 1))⁻¹ := by
  by_cases hy : y = 0
  · subst y
    rw [freq_zero (fun z hz => zero_ne_one ((map_zero ℓ).symm.trans hz.1))]
    positivity
  have hv : LinearIndependent (ZMod p) (fun _ : Fin 1 => y) :=
    LinearIndependent.of_subsingleton 0 hy
  have hb := h.freq_tuple ℓ a u hv
  rw [Nat.mul_one, Nat.mul_one] at hb
  exact (freq_mono fun _ hz _ => hz).trans hb

theorem avg_card_le {α β : Type*} [Finite α] [Finite β] (S : α → Set β) {c : ℝ}
    (h : ∀ y, freq (fun x => y ∈ S x) ≤ c) :
    avg (fun x => (Nat.card (S x) : ℝ)) ≤ Nat.card β * c := by
  classical
  let _ := Fintype.ofFinite β
  have hsum (x : α) : (Nat.card (S x) : ℝ) = ∑ y, flag (y ∈ S x) := by
    simp only [flag, sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp_rw [hsum]
  rw [avg_sum]
  refine (Finset.sum_le_sum fun y _ => h y).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]

theorem Rich.avg_hits (h : Rich T) (u : Plane p →ₗ[ZMod p] Y) {c : ℕ}
    (he : finrank (ZMod p) E ≤ finrank (ZMod p) Y + c) :
    avg (fun z => (Nat.card (hits T ℓ a u z) : ℝ)) ≤ (p : ℝ) ^ (c + 3) := by
  have hp : 1 ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hp' : 0 < (p : ℝ) := by linarith
  refine (avg_card_le _ (h.freq_hit ℓ a u)).trans ?_
  rw [cardVec_real p, ← mul_assoc, ← pow_add, ← div_eq_mul_inv, div_le_iff₀
    (by positivity), ← pow_add]
  exact pow_le_pow_right₀ hp (by omega)

theorem Rich.freq_many_hits (h : Rich T) (u : Plane p →ₗ[ZMod p] Y) {c K : ℕ}
    (he : finrank (ZMod p) E ≤ finrank (ZMod p) Y + c) (hK : 8 * p ^ (c + 3) ≤ K) :
    freq (fun z => K ≤ Nat.card (hits T ℓ a u z)) ≤ 1 / 8 := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpK : 8 * (p : ℝ) ^ (c + 3) ≤ K := by exact_mod_cast hK
  have hpos : 0 < (K : ℝ) := lt_of_lt_of_le (by positivity) hpK
  have hm := mul_freq_le_avg (f := fun z => (Nat.card (hits T ℓ a u z) : ℝ))
    (fun _ => by positivity) K
  simp only [Nat.cast_le] at hm
  apply le_of_mul_le_mul_left _ hpos
  exact (hm.trans (h.avg_hits ℓ a u he)).trans (by linarith)

end

end P0149
