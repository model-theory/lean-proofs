module

public import Formalized.P0096.Additivity.ArcBase

/-! # Recovering pluricanonical forms from the valuation bounds in the arc criterion -/

@[expose] public section

namespace P0096.ArcCover

variable {Ω : Type} [Field Ω]

/-- The two powers of the pivot cancel after raising the two bounds to
their complementary exponents. -/
theorem slope_cancel {p j : Ω} (hp : p ≠ 0) (hj : j ≠ 0) (b c z : Ω) (a m n : ℕ) :
    ((p⁻¹ ^ n * b) ^ m * z * ((p / j ^ a) ^ m * c) ^ n) * j ^ (a*m*n) =
      b ^ m * c ^ n * z := by
  have h : (p ^ n) ^ m = (p ^ m) ^ n := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  rw [mul_pow, inv_pow, inv_pow, h, mul_pow, div_pow, div_pow, pow_mul, pow_mul j a m]
  field_simp

/-- Large degree provides one common nonzero regular coefficient and its
multiples by all generators. Their ratios generate the entire field. -/
theorem generalType_of_slope [CharZero Ω] {F : Subfield Ω} {d a m : ℕ}
    {t : Fin d → Ω} {δ : Fin d → Ω → Ω} {S : Finset Ω}
    (hgen : (⊤ : Subfield Ω) = F ⊔ Subfield.closure S) (hC : Coord F ⊤ t δ)
    (H : Height F S) (ha : 0 < a) (hm : 0 < m) {c : Ω} (hc : c ≠ 0)
    (h : ∀ v : Places F, IsPrimeDiv F ⊤ d v.val.toSubring → ∃ y : Fin d → Ω,
      (∀ i, y i ∈ v.val) ∧ jac δ y ≠ 0 ∧ (H.pivot v / jac δ y ^ a) ^ m * c ∈ v.val) :
    IsGeneralType F ⊤ := by
  obtain ⟨n, b, hn, hb, hbig⟩ := H.big S.finite_toSet
  let g := b ^ m * c ^ n
  have hg : g ≠ 0 := mul_ne_zero (pow_ne_zero _ hb) (pow_ne_zero _ hc)
  have hreg (z : Ω) (hz : z = 1 ∨ z ∈ S) : RegForm F ⊤ δ (a*m*n) (g*z) := by
    refine ⟨trivial, fun V hV ↦ ?_⟩
    let v : Places F := ⟨{ toSubring := V,
                            mem_or_inv_mem' := fun x ↦ hV.val.total x trivial }, hV.const⟩
    obtain ⟨y, hy, hj, hbound⟩ := h v hV
    let r := (H.pivot v)⁻¹ ^ n * b
    have hr : r ∈ V := (hbig v).1
    have hrz : r * z ∈ V := by
      rcases hz with rfl | hz
      · rwa [mul_one]
      · exact (hbig v).2 z hz
    have hmz : r ^ m * z ∈ V := by
      rw [show m = (m - 1) + 1 by omega, pow_succ, mul_assoc]
      exact V.mul_mem (V.pow_mem hr _) hrz
    exact ⟨_, V.mul_mem hmz (V.pow_mem hbound n), y, hy,
      (slope_cancel (H.ne v) hj b c z a m n).symm⟩
  have hreg₀ : RegForm F ⊤ δ (a*m*n) g := by simpa using hreg 1 (Or.inl rfl)
  have htop : (⊤ : Subfield Ω) ≤ formField F ⊤ δ (a*m*n) := by
    refine hgen.le.trans (sup_le le_sup_left (Subfield.closure_le.mpr ?_))
    intro z hz
    exact mem_sup_closure ⟨_, _, hreg z (Or.inr hz), hreg₀, hg, by field_simp⟩
  exact ⟨⟨S, hgen⟩, d, t, δ, hC, a*m*n, Nat.mul_pos (Nat.mul_pos ha hm) hn,
    fun x hx ↦ isAlgebraic_algebraMap (⟨x, htop hx⟩ : formField F ⊤ δ (a*m*n))⟩

end P0096.ArcCover
