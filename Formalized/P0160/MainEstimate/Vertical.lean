module

public import Formalized.P0160.MainEstimate.MinorCompare
public import Formalized.P0160.MainEstimate.PolyMatrix

/-!
# The volume of the functions of bounded degree

Let `F` be a subfield of `L`, and let `(t, z)` be a point of a plane curve `G = 0` over `F`. We
consider an absolute value `v` of `L` for which the absolute value of every reduced polynomial in
`t` and `z` with coefficients in `F` is the largest absolute value of the coefficients
(`P0160.GaussPlace`). Let `Y` be a matrix of polynomials with coefficients in `F`, with `r`
columns, whose norm is at least the maximum norm. Then `Y` also gives a norm on the space over `F`
of the vectors of reduced polynomials of degree less than `D` in `X`. We prove that the volume of
this norm, divided by the number of the monomials, is asymptotically for `D → ∞` at most the largest
minor of `Y` (`P0160.GaussPlace.exists_maxMinor_le`).

For the proof let `μ` be a basis over the field `F(t, z)` that is adapted to `Y`. After the
multiplication by a common denominator its coordinates are polynomials, and their products with the
monomials of degree less than `D - c` are vectors in the space in question. We complete them to a
basis by vectors of the standard basis. Since `μ` is an isometry, the determinant of this basis is
large.
-/

@[expose] public section

open Polynomial Matrix

namespace P0160

variable {L : Type*} [Field L]

/-! ### Linearity of the reduced coefficients -/

section Linear

variable (G : Polynomial (Polynomial L))

theorem redCoeff_add (P Q : Polynomial (Polynomial L)) (ν : ℕ × ℕ) :
    redCoeff G (P + Q) ν = redCoeff G P ν + redCoeff G Q ν := by
  rw [redCoeff, Polynomial.add_modByMonic, Polynomial.coeff_add, Polynomial.coeff_add]
  rfl

theorem redCoeff_C_mul (c : L) (P : Polynomial (Polynomial L)) (ν : ℕ × ℕ) :
    redCoeff G (Polynomial.C (Polynomial.C c) * P) ν = c * redCoeff G P ν := by
  rw [redCoeff, ← Polynomial.smul_eq_C_mul, Polynomial.smul_modByMonic,
    Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
  rfl

theorem redCoeff_zero (ν : ℕ × ℕ) : redCoeff G 0 ν = 0 := by
  rw [redCoeff, Polynomial.zero_modByMonic, Polynomial.coeff_zero, Polynomial.coeff_zero]

theorem redCoeff_sum {α : Type*} (s : Finset α) (P : α → Polynomial (Polynomial L)) (ν : ℕ × ℕ) :
    redCoeff G (∑ a ∈ s, P a) ν = ∑ a ∈ s, redCoeff G (P a) ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [redCoeff_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, redCoeff_add, ih]

variable {G}

/-- The reduced coefficients of a product depend only on the remainder of the factors. -/
theorem redCoeff_mul_modByMonic (hG : G.Monic) (Q P : Polynomial (Polynomial L)) (ν : ℕ × ℕ) :
    redCoeff G (Q * (P %ₘ G)) ν = redCoeff G (Q * P) ν := by
  rw [redCoeff, redCoeff, Polynomial.modByMonic_eq_of_dvd_sub hG
    (p₁ := Q * (P %ₘ G)) (p₂ := Q * P)]
  refine ⟨-(Q * (P /ₘ G)), ?_⟩
  have h1 := Polynomial.modByMonic_add_div P G
  linear_combination Q * h1

/-- A polynomial is congruent to the combination of the monomials with its reduced coefficients. -/
theorem sum_redCoeff_mono (hG : G.Monic) (P : Polynomial (Polynomial L)) {D : ℕ}
    (hD : ∀ j, ((P %ₘ G).coeff j).natDegree < D) : ∑ ν : Fin D × Fin G.natDegree,
      Polynomial.C (Polynomial.C (redCoeff G P (ν.1, ν.2))) * mono (↑ν.1, ↑ν.2) = P %ₘ G := by
  have h1 := aevalAeval_eq_sum_coeff (L := L)
    (Polynomial.C Polynomial.X : Polynomial (Polynomial L)) Polynomial.X (P %ₘ G)
    ((Polynomial.degree_modByMonic_lt P hG).trans_eq
      (Polynomial.degree_eq_natDegree hG.ne_zero)) hD
  have h2 : aevalAeval (Polynomial.C Polynomial.X : Polynomial (Polynomial L)) Polynomial.X
      (P %ₘ G) = P %ₘ G := by
    rw [aevalAeval_eq_eval₂_of_commRing]
    have h3 : (aeval (Polynomial.C Polynomial.X : Polynomial (Polynomial L)) :
        Polynomial L →ₐ[L] _).toRingHom = Polynomial.C :=
      Polynomial.ringHom_ext (fun c => by simp) (by simp)
    rw [h3, Polynomial.eval₂_C_X]
  rw [h2] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [mono, Polynomial.C_pow]
  rfl

end Linear

/-! ### Places with the Gauss property -/

/-- The absolute value of every reduced polynomial in `t` and `z` with coefficients in `F` is the
largest absolute value of its coefficients. -/
structure GaussPlace (v : AbsoluteValue L ℝ) (F : Subfield L) (t z : L)
    (G : Polynomial (Polynomial L)) : Prop where
  nonarch : IsNonarchimedean v
  t_le : v t ≤ 1
  z_le : v z ≤ 1
  coeff_le : ∀ i j, v ((G.coeff j).coeff i) ≤ 1
  gauss : ∀ (D : ℕ) (c : Fin D × Fin G.natDegree → L), (∀ ν, c ν ∈ F) →
    v (∑ ν, c ν * (t ^ (ν.1 : ℕ) * z ^ (ν.2 : ℕ))) = ⨆ ν, v (c ν)

namespace GaussPlace

variable {v : AbsoluteValue L ℝ} {F : Subfield L} {t z : L} {G : Polynomial (Polynomial L)}

theorem abv_mono_le (h : GaussPlace v F t z G) (i j : ℕ) : v (t ^ i * z ^ j) ≤ 1 := by
  refine map_mul_le_one ?_ ?_
  · rw [map_pow]
    exact pow_le_one₀ (v.nonneg _) h.t_le
  · rw [map_pow]
    exact pow_le_one₀ (v.nonneg _) h.z_le

/-- The reduced coefficients are at most the value at the point. -/
theorem abv_redCoeff_le_abv (h : GaussPlace v F t z G) (hG : G.Monic)
    (hGF : G ∈ polyRing F.toSubring) (hGz : aevalAeval t z G = 0) {P : Polynomial (Polynomial L)}
    (hP : P ∈ polyRing F.toSubring) (i : ℕ) (j : Fin G.natDegree) :
    v (redCoeff G P (i, j)) ≤ v (aevalAeval t z P) := by
  obtain ⟨D, hD⟩ := exists_degree_bound G fun _ : Unit => P
  have hD' (l) : ((P %ₘ G).coeff l).natDegree < max D (i + 1) :=
    (hD () l).trans_le (le_max_left _ _)
  rw [aevalAeval_eq_sum_redCoeff hG hGz P hD']
  have h1 := h.gauss (max D (i + 1)) (fun ν => redCoeff G P (ν.1, ν.2))
    fun ν => redCoeff_mem hG hGF hP _
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  rw [h1]
  exact le_iSup_of_finite (fun ν : Fin (max D (i + 1)) × Fin G.natDegree =>
    v (redCoeff G P (ν.1, ν.2))) (⟨i, lt_of_lt_of_le i.lt_succ_self (le_max_right _ _)⟩, j)

/-- The value at the point is at most the largest reduced coefficient. -/
theorem abv_le_of_redCoeff_le (h : GaussPlace v F t z G) (hG : G.Monic)
    (hGz : aevalAeval t z G = 0) {P : Polynomial (Polynomial L)} {D : ℕ}
    (hD : ∀ j, ((P %ₘ G).coeff j).natDegree < D) {c : ℝ} (hc : 0 ≤ c)
    (hP : ∀ ν : Fin D × Fin G.natDegree, v (redCoeff G P (ν.1, ν.2)) ≤ c) :
    v (aevalAeval t z P) ≤ c := by
  rw [aevalAeval_eq_sum_redCoeff hG hGz P hD]
  refine sum_le_of_isNonarchimedean h.nonarch _ hc fun ν _ => ?_
  rw [map_mul]
  exact (mul_le_mul (hP ν) (h.abv_mono_le _ _) (v.nonneg _) hc).trans_eq (mul_one c)

end GaussPlace

/-! ### Common denominators -/

/-- Finitely many elements of the field that is generated by `F`, `t` and `z` are quotients of
values of polynomials with coefficients in `F`, with a common denominator. -/
theorem exists_poly_denominator {F : Subfield L} {t z : L} {α : Type*} [Finite α] {g : α → L}
    (hg : ∀ a, g a ∈ Subfield.closure ((F : Set L) ∪ {t, z})) :
    ∃ q ∈ polyRing F.toSubring, aevalAeval t z q ≠ 0 ∧ ∃ P : α → Polynomial (Polynomial L),
      ∀ a, P a ∈ polyRing F.toSubring ∧ aevalAeval t z (P a) = aevalAeval t z q * g a := by
  classical
  have := Fintype.ofFinite α
  -- the values of the polynomials
  let E : Subring L := (polyRing F.toSubring).map (aevalAeval (R := L) t z).toRingHom
  have hE : Subring.closure ((F : Set L) ∪ {t, z}) ≤ E := by
    refine Subring.closure_le.2 ?_
    rintro x (hx | hx)
    · exact ⟨_, C_mem_polyRing hx, by simp⟩
    · rcases hx with rfl | rfl
      · exact ⟨_, C_X_mem_polyRing _, by simp⟩
      · exact ⟨_, X_mem_polyRing _, by simp⟩
  have h1 (a) : ∃ p ∈ polyRing F.toSubring, ∃ q ∈ polyRing F.toSubring, aevalAeval t z q ≠ 0 ∧
      aevalAeval t z p = aevalAeval t z q * g a := by
    obtain ⟨x, hx, y, hy, hxy⟩ := Subfield.mem_closure_iff.1 (hg a)
    obtain ⟨p, hp, hpx⟩ := hE hx
    obtain ⟨q, hq, hqy⟩ := hE hy
    replace hpx : aevalAeval t z p = x := hpx
    replace hqy : aevalAeval t z q = y := hqy
    by_cases hy0 : y = 0
    · refine ⟨0, zero_mem _, 1, one_mem _, by simp, ?_⟩
      rw [← hxy, hy0, div_zero, mul_zero, map_zero]
    · exact ⟨p, hp, q, hq, hqy ▸ hy0, by rw [hpx, hqy, ← hxy, mul_div_cancel₀ _ hy0]⟩
  choose p hp q hq hq0 hpq using h1
  refine ⟨∏ a, q a, prod_mem fun a _ => hq a, ?_, fun a => (∏ b ∈ Finset.univ.erase a, q b) * p a,
    fun a => ⟨mul_mem (prod_mem fun b _ => hq b) (hp a), ?_⟩⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun a _ => hq0 a
  · rw [map_mul, hpq, ← mul_assoc, ← map_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ a)]

/-! ### The volume -/

/-- The degrees of the remainders of the products with monomials. -/
theorem exists_degree_mono_bound {α : Type*} [Finite α] (G : Polynomial (Polynomial L))
    (P : α → Polynomial (Polynomial L)) :
    ∃ c : ℕ, ∀ a (i : ℕ) (j : Fin G.natDegree) l,
      ((P a * mono (i, j) %ₘ G).coeff l).natDegree < i + c := by
  obtain ⟨c, hc⟩ := exists_degree_bound G fun p : α × Fin G.natDegree =>
    P p.1 * Polynomial.X ^ (p.2 : ℕ)
  refine ⟨c, fun a i j l => ?_⟩
  have h1 : P a * mono (i, j) =
      (Polynomial.X ^ i : Polynomial L) • (P a * Polynomial.X ^ (j : ℕ)) := by
    rw [mono, Polynomial.smul_eq_C_mul]
    ring
  rw [h1, Polynomial.smul_modByMonic, Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul]
  refine (Polynomial.natDegree_mul_le).trans_lt ?_
  rw [Polynomial.natDegree_X_pow]
  exact Nat.add_lt_add_left (hc (a, j) l) i

namespace GaussPlace

variable {v : AbsoluteValue L ℝ} {F : Subfield L} {t z : L} {G : Polynomial (Polynomial L)}

/-- **The volume of the functions of bounded degree.** See the explanation at the head of the
file. -/
theorem exists_maxMinor_le (h : GaussPlace v F t z G) (hG : G.Monic)
    (hGF : G ∈ polyRing F.toSubring) (hGz : aevalAeval t z G = 0) {S : Type} [Finite S] {r : ℕ}
    {Y : Matrix S (Fin r) (Polynomial (Polynomial L))}
    (hY : ∀ s i, Y s i ∈ polyRing F.toSubring) {Y₀ : Matrix S (Fin r) L}
    (hY₀ : ∀ s i, Y₀ s i = aevalAeval t z (Y s i))
    (hdet : ∃ f : Fin r → S, (Y₀.submatrix f id).det ≠ 0)
    (hN : ∀ (y : Fin r → L) i, v (y i) ≤ ⨆ s, v ((Y₀ *ᵥ y) s)) {b : ℝ} (hb1 : 1 ≤ b)
    (hb : ∀ s i k l, v (((Y s i).coeff l).coeff k) ≤ b) :
    ∃ c : ℕ, ∀ D D' : ℕ, c ≤ D →
      maxMinor v (fromRows (vertMatrix G Y D D')
        (1 : Matrix ((Fin D × Fin G.natDegree) × Fin r) _ L)) ≤
          maxMinor v Y₀ ^ ((D - c) * G.natDegree) * b ^ (c * G.natDegree * r) := by
  classical
  have hv := h.nonarch
  -- the field generated by `F` and the point, and an adapted basis
  let E : Subfield L := Subfield.closure ((F : Set L) ∪ {t, z})
  let vE : AbsoluteValue E ℝ := v.comp E.subtype.injective
  have hvE : IsNonarchimedean vE := fun x y => hv x y
  have hevE (P : Polynomial (Polynomial L)) (hP : P ∈ polyRing F.toSubring) :
      aevalAeval t z P ∈ E := by
    rw [aevalAeval_eq_eval₂_of_commRing, Polynomial.eval₂_eq_sum_range]
    refine sum_mem fun j _ => mul_mem ?_ (pow_mem (Subfield.subset_closure (by simp)) _)
    change aeval t (P.coeff j) ∈ E
    rw [Polynomial.aeval_eq_sum_range]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact mul_mem (Subfield.subset_closure (.inl (hP i j)))
      (pow_mem (Subfield.subset_closure (by simp)) _)
  let YE : Matrix S (Fin r) E := Matrix.of fun s i => ⟨Y₀ s i, hY₀ s i ▸ hevE _ (hY s i)⟩
  have hminor (f : Fin r → S) : vE (YE.submatrix f id).det = v (Y₀.submatrix f id).det := by
    change v (E.subtype (YE.submatrix f id).det) = _
    rw [RingHom.map_det]
    rfl
  obtain ⟨μ, μ', d, hμ1, hμ2, hμ3, -, hd0, hd1, -, hd2⟩ :=
    (hasLocalBases_of_isNonarchimedean hvE).exists_adapted (Z := YE) (by
      obtain ⟨f, hf⟩ := hdet
      refine ⟨f, fun h0 => hf ?_⟩
      have h1 := hminor f
      rw [h0, map_zero] at h1
      exact v.eq_zero.1 h1.symm)
  rw [archFactor_of_isNonarchimedean hvE, one_mul] at hd2
  have hd3 : ∏ j, d j ≤ maxMinor v Y₀ := hd2.trans_eq (iSup_congr hminor)
  have hYμ (s j) : v (∑ i, Y₀ s i * (μ i j : L)) ≤ d j := by
    have h1 := hd1 s j
    have h2 : ((YE * μ) s j : L) = ∑ i, Y₀ s i * (μ i j : L) := by
      rw [Matrix.mul_apply]
      push_cast
      rfl
    rw [← h2]
    exact h1
  have hμd (i j) : v (μ i j : L) ≤ d j := (hN (fun i => (μ i j : L)) i).trans
    (Real.iSup_le (fun s => hYμ s j) (hd0 j).le)
  -- the polynomials
  obtain ⟨q, hq, hq0, M, hM⟩ := exists_poly_denominator (F := F) (t := t) (z := z)
    (g := fun p : Fin r × Fin r => (μ p.1 p.2 : L)) fun p => (μ p.1 p.2).2
  obtain ⟨c, hc⟩ := exists_degree_mono_bound G M
  refine ⟨c, fun D D' hD => ?_⟩
  let κ := (Fin D × Fin G.natDegree) × Fin r
  let κ' := (Fin (D - c) × Fin G.natDegree) × Fin r
  let Φ : Matrix κ κ' L := Matrix.of fun p p' =>
    redCoeff G (M (p.2, p'.2) * mono (↑p'.1.1, ↑p'.1.2)) (↑p.1.1, ↑p.1.2)
  have hdeg (p' : κ') (i : Fin r) (l) :
      ((M (i, p'.2) * mono (↑p'.1.1, ↑p'.1.2) %ₘ G).coeff l).natDegree < D := by
    have h1 := hc (i, p'.2) p'.1.1 p'.1.2 l
    have h2 := p'.1.1.2
    omega
  have hMmem (i : Fin r) (p' : κ') : M (i, p'.2) * mono (↑p'.1.1, ↑p'.1.2) ∈ polyRing F.toSubring :=
    mul_mem (hM _).1 (mono_mem_polyRing _ _)
  have hMev (i : Fin r) (p' : κ') : aevalAeval t z (M (i, p'.2) * mono (↑p'.1.1, ↑p'.1.2)) =
      aevalAeval t z q * (μ i p'.2 * (t ^ (p'.1.1 : ℕ) * z ^ (p'.1.2 : ℕ))) := by
    rw [map_mul, (hM _).2, aevalAeval_mono]
    ring
  -- the columns of the product with `Φ`
  have hvert (s : S × (Fin D' × Fin G.natDegree)) (p' : κ') : (vertMatrix G Y D D' * Φ) s p' =
      redCoeff G (∑ i, Y s.1 i * (M (i, p'.2) * mono (↑p'.1.1, ↑p'.1.2))) (↑s.2.1, ↑s.2.2) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type_right, redCoeff_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← redCoeff_mul_modByMonic hG, ← sum_redCoeff_mono hG _ (hdeg p' i), Finset.mul_sum,
      redCoeff_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_left_comm, redCoeff_C_mul, mul_comm]
    rfl
  have hcol1 (s : S × (Fin D' × Fin G.natDegree)) (p' : κ') :
      v ((vertMatrix G Y D D' * Φ) s p') ≤ v (aevalAeval t z q) * d p'.2 := by
    rw [hvert]
    refine (h.abv_redCoeff_le_abv hG hGF hGz (sum_mem fun i _ =>
      mul_mem (hY _ _) (hMmem i p')) _ s.2.2).trans ?_
    have h1 : aevalAeval t z (∑ i, Y s.1 i * (M (i, p'.2) * mono (↑p'.1.1, ↑p'.1.2))) =
        aevalAeval t z q * ((∑ i, Y₀ s.1 i * (μ i p'.2 : L)) *
          (t ^ (p'.1.1 : ℕ) * z ^ (p'.1.2 : ℕ))) := by
      rw [map_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, hMev, ← hY₀]
      ring
    rw [h1, map_mul, map_mul]
    refine mul_le_mul_of_nonneg_left ?_ (v.nonneg _)
    exact (mul_le_mul (hYμ _ _) (h.abv_mono_le _ _) (v.nonneg _) (hd0 _).le).trans_eq (mul_one _)
  have hcol2 (p : κ) (p' : κ') : v (Φ p p') ≤ v (aevalAeval t z q) * d p'.2 := by
    refine (h.abv_redCoeff_le_abv hG hGF hGz (hMmem p.2 p') _ p.1.2).trans ?_
    rw [hMev, map_mul, map_mul]
    refine mul_le_mul_of_nonneg_left ?_ (v.nonneg _)
    exact (mul_le_mul (hμd _ _) (h.abv_mono_le _ _) (v.nonneg _) (hd0 _).le).trans_eq (mul_one _)
  have hq' : 0 < v (aevalAeval t z q) := v.pos hq0
  -- the entries
  have hentry (s : S × (Fin D' × Fin G.natDegree)) (p : κ) : v (vertMatrix G Y D D' s p) ≤ b := by
    refine abv_redCoeff_le hv hG h.coeff_le (fun i j => ?_) _
    have h1 := abv_coeff_mul_le hv (zero_le_one.trans hb1) zero_le_one
      (fun k l => hb s.1 p.2 k l) (abv_coeff_mono_le hv (↑p.1.1, ↑p.1.2)) i j
    rwa [mul_one] at h1
  have key := wminor_mul_maxMinor_le (v := v)
    (Z := fromRows (vertMatrix G Y D D') (1 : Matrix κ κ L)) (ω := fun _ _ => 0) (Φ := Φ)
    (B := fun p' => v (aevalAeval t z q) * d p'.2) (b := b)
    (fun p' => (mul_pos hq' (hd0 _)).le) (zero_le_one.trans hb1) (fun s p' => by
      rw [Real.exp_zero, mul_one, fromRows_mul]
      rcases s with s | p
      · exact hcol1 s p'
      · rw [fromRows_apply_inr, Matrix.one_mul]
        exact hcol2 p p') fun s p => by
      rw [Real.exp_zero, mul_one]
      rcases s with s | p₁
      · exact hentry s p
      · rw [fromRows_apply_inr, Matrix.one_apply]
        split_ifs
        · rwa [map_one]
        · rw [map_zero]
          exact zero_le_one.trans hb1
  -- the matrix `Φ` is a multiple of an isometry
  have hΦ : v (aevalAeval t z q) ^ Fintype.card κ' ≤ maxMinor v Φ := by
    let vF : AbsoluteValue F ℝ := v.comp F.subtype.injective
    have hvF : IsNonarchimedean vF := fun x y => hv x y
    let ΦF : Matrix κ κ' F := Matrix.of fun p p' =>
      ⟨Φ p p', redCoeff_mem hG hGF (hMmem p.2 p') _⟩
    have h1 : maxMinor vF ΦF = maxMinor v Φ := by
      refine iSup_congr fun f => ?_
      change v (F.subtype (ΦF.submatrix f id).det) = _
      rw [RingHom.map_det]
      rfl
    rw [← h1]
    refine pow_le_maxMinor hvF (v.nonneg _) fun x hx1 hx2 => ?_
    by_contra! hlt
    obtain ⟨⟨k₀, j₀⟩, hx0⟩ := hx2
    -- the values of the polynomials with the coefficients `x`
    let P (j : Fin r) : Polynomial (Polynomial L) := ∑ k : Fin (D - c) × Fin G.natDegree,
      Polynomial.C (Polynomial.C (x (k, j) : L)) * mono (↑k.1, ↑k.2)
    have hPev (j) : aevalAeval t z (P j) = ∑ k : Fin (D - c) × Fin G.natDegree,
        (x (k, j) : L) * (t ^ (k.1 : ℕ) * z ^ (k.2 : ℕ)) := by
      simp only [P, map_sum, map_mul, aevalAeval_mono, aevalAeval_C, Polynomial.aeval_C]
      rfl
    have hP1 : 1 ≤ v (aevalAeval t z (P j₀)) := by
      rw [hPev, h.gauss (D - c) (fun k => (x (k, j₀) : L)) fun k => (x (k, j₀)).2]
      refine le_trans (le_of_eq hx0.symm) ?_
      exact le_iSup_of_finite (fun k : Fin (D - c) × Fin G.natDegree => v (x (k, j₀) : L)) k₀
    -- the image of `x`
    have hred (i : Fin r) (a : ℕ) (l : Fin G.natDegree) :
        redCoeff G (∑ j, M (i, j) * P j) (a, l) = if ha : a < D then
          ((ΦF *ᵥ x) ((⟨a, ha⟩, l), i) : L) else 0 := by
      have h2 : redCoeff G (∑ j, M (i, j) * P j) (a, l) = ∑ p' : κ', (x p' : L) *
          redCoeff G (M (i, p'.2) * mono (↑p'.1.1, ↑p'.1.2)) (a, l) := by
        rw [redCoeff_sum, Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [P, Finset.mul_sum]
        rw [redCoeff_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_left_comm, redCoeff_C_mul]
      rw [h2]
      split_ifs with ha
      · rw [Matrix.mulVec, dotProduct]
        push_cast
        exact Finset.sum_congr rfl fun p' _ => mul_comm _ _
      · refine Finset.sum_eq_zero fun p' _ => ?_
        rw [redCoeff, Polynomial.coeff_eq_zero_of_natDegree_lt ((hdeg p' i l).trans_le
          (not_lt.1 ha)), mul_zero]
    have hsup : ⨆ p, vF ((ΦF *ᵥ x) p) < v (aevalAeval t z q) := by
      rcases isEmpty_or_nonempty κ with hκ | hκ
      · rwa [Real.iSup_of_isEmpty]
      · obtain ⟨p, hp⟩ := exists_eq_ciSup_of_finite (f := fun p => vF ((ΦF *ᵥ x) p))
        rw [← hp]
        exact hlt p
    have hQ (i : Fin r) : v (∑ j, (μ i j : L) * aevalAeval t z (P j)) < 1 := by
      obtain ⟨D₂, hD₂⟩ := exists_degree_bound G fun _ : Unit => ∑ j, M (i, j) * P j
      have h2 := h.abv_le_of_redCoeff_le hG hGz (hD₂ ())
        (Real.iSup_nonneg fun p => vF.nonneg ((ΦF *ᵥ x) p)) fun ν => by
          rw [hred]
          split_ifs
          · exact le_iSup_of_finite (fun p => vF ((ΦF *ᵥ x) p)) _
          · rw [map_zero]
            exact Real.iSup_nonneg fun p => vF.nonneg _
      have h3 : aevalAeval t z (∑ j, M (i, j) * P j) =
          aevalAeval t z q * ∑ j, (μ i j : L) * aevalAeval t z (P j) := by
        rw [map_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [map_mul, (hM _).2, mul_assoc]
      rw [h3, map_mul] at h2
      exact (mul_lt_iff_lt_one_right hq').1 (h2.trans_lt hsup)
    have h4 : aevalAeval t z (P j₀) =
        ∑ i, (μ' j₀ i : L) * ∑ j, (μ i j : L) * aevalAeval t z (P j) := by
      have h5 (j) : ∑ i, (μ' j₀ i : L) * (μ i j : L) = if j₀ = j then 1 else 0 := by
        have hμ4 : μ' * μ = 1 := mul_eq_one_comm.1 hμ1
        have h6 := congrArg Subtype.val (congrFun (congrFun hμ4 j₀) j)
        rw [Matrix.mul_apply, Matrix.one_apply] at h6
        push_cast at h6
        rw [h6]
        split_ifs <;> rfl
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [← mul_assoc, ← Finset.sum_mul, h5, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hne : Nonempty (Fin r) := ⟨j₀⟩
    obtain ⟨i₁, hi₁⟩ := Finite.exists_max fun i => v (∑ j, (μ i j : L) * aevalAeval t z (P j))
    have h7 : v (aevalAeval t z (P j₀)) ≤
        v (∑ j, (μ i₁ j : L) * aevalAeval t z (P j)) := by
      rw [h4]
      refine sum_le_of_isNonarchimedean hv _ (v.nonneg _) fun i _ => ?_
      rw [map_mul]
      exact (mul_le_mul (hμ3 j₀ i) (hi₁ i) (v.nonneg _) zero_le_one).trans_eq (one_mul _)
    exact absurd (hP1.trans h7) (not_le.2 (hQ i₁))
  -- the end of the proof
  have hzero : wminor v (fromRows (vertMatrix G Y D D') (1 : Matrix κ κ L)) (fun _ _ => 0) =
      maxMinor v (fromRows (vertMatrix G Y D D') (1 : Matrix κ κ L)) := by
    simp [wminor, maxMinor]
  rw [hzero, archFactor_of_isNonarchimedean hv, one_mul] at key
  have hcard : Fintype.card κ - Fintype.card κ' = c * G.natDegree * r := by
    simp only [κ, κ', Fintype.card_prod, Fintype.card_fin]
    rw [← Nat.sub_mul, ← Nat.sub_mul, Nat.sub_sub_self hD]
  have hprod : ∏ p' : κ', v (aevalAeval t z q) * d p'.2 =
      v (aevalAeval t z q) ^ Fintype.card κ' * (∏ j, d j) ^ ((D - c) * G.natDegree) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.prod_prod_type_right]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    rw [Finset.prod_pow]
  rw [hcard, hprod, mul_assoc] at key
  have h1 := (mul_le_mul_of_nonneg_left hΦ (Real.iSup_nonneg fun _ => v.nonneg _)).trans key
  rw [mul_comm] at h1
  have h2 := le_of_mul_le_mul_left h1 (pow_pos hq' _)
  refine h2.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (zero_le_one.trans hb1) _))
  exact pow_le_pow_left₀ (Finset.prod_nonneg fun j _ => (hd0 j).le) hd3 _

end GaussPlace

end P0160
