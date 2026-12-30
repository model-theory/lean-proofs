module

public import Formalized.P0102.V4.Defect
public import Formalized.P0102.V4.MatrixLemmaAux

/-!
# The auxiliary matrix

Let `K` be a globally valued field, `a` a tuple of nonzero elements of `K` and `c` a nonzero tuple.
For integers `k, N ≥ 1` and `n = k N` the monomial vector `b` of `a` consists of `a₀ ^ n` and of
the monomials `a₀ ^ (N (k - j)) aᵢ ^ (N j)` for `i ≥ 1` and `1 ≤ j ≤ k`. This file contains
Section 3.1 and Section 3.2 of the paper on P0102.

* If a matrix `M` maps `b` to a nonzero multiple of the tuple of the `n`-th powers of the entries
  of `c`, then `h(c) - h(a) ≤ (h(M) + ρ log r) / n`, where `r` is the length of `b` (Lemma 3.2).
  This holds in every globally valued field, so it remains true when `a` and `M` are specialized.
* If all defects of `K` are finite, then there are such matrices for which this inequality is
  almost an equality when `h(c) ≥ h(a)`, and for finitely many pairs at the same time
  (Lemma 3.1 and Corollary 3.3).
* An algebraically closed globally valued field with finite defects satisfies condition (F): a
  scalar balances a tuple against another one (Proposition 3.5).

The proof of Lemma 3.1 compares the space `V` of the matrices with `M b = 0` and the space `W` of
the matrices with `M b ∈ K c^[n]`. Their Plücker heights are `s h(b)` and `(s - 1) h(b) + h(c^[n])`
by `P0102.GVFHeight.plucker_eq_height_minors_of_mul_eq_zero`, the space `V` has a basis of vectors
of height at most `N h(a)`, and a basis of `W` of small height contains an element outside `V`.
-/

@[expose] public section

open FirstOrder GaugedLogic

universe w

namespace P0102

/-- The monomial vector of the tuple `a` for `k` and `N`: the entry at `none` is `a₀ ^ (k N)`, and
the entry at `some (i, j)` is `a₀ ^ (N (k - 1 - j)) a_{i+1} ^ (N (j + 1))`. -/
def monomialVec {K : Type*} [CommRing K] {m : ℕ} (a : Fin (m + 1) → K) (k N : ℕ) :
    Option (Fin m × Fin k) → K
  | none => a 0 ^ (k * N)
  | some (i, j) => a 0 ^ (N * (k - 1 - j)) * a i.succ ^ (N * (j + 1))

/-- The index of the monomial before `some (i, j)` in the chain of the monomials that belong to
`i`: it is `none` for `j = 0` and `some (i, j - 1)` otherwise. -/
def monomialPrev {m k : ℕ} (i : Fin m) (j : Fin k) : Option (Fin m × Fin k) :=
  if (j : ℕ) = 0 then none else some (i, ⟨j - 1, by have := j.isLt; omega⟩)

/-- The monomial before `some (i', j')` is `some (i, j)` if and only if `i' = i` and
`j' = j + 1`. -/
theorem monomialPrev_eq_some_iff {m k : ℕ} {i i' : Fin m} {j j' : Fin k} :
    monomialPrev i' j' = some (i, j) ↔ i' = i ∧ (j' : ℕ) = j + 1 := by
  unfold monomialPrev
  split_ifs with h
  · simp only [false_iff, not_and]
    omega
  · simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff]
    omega

/-- Neighbouring monomials satisfy a relation with the coefficients `a_{i+1} ^ N` and
`a₀ ^ N`. -/
theorem monomialVec_prev {K : Type*} [CommRing K] {m : ℕ} (a : Fin (m + 1) → K) {k : ℕ} (N : ℕ)
    (i : Fin m) (j : Fin k) :
    a i.succ ^ N * monomialVec a k N (monomialPrev i j) =
      a 0 ^ N * monomialVec a k N (some (i, j)) := by
  have hj := j.isLt
  unfold monomialPrev
  split_ifs with h
  · have h1 : k * N = N * (k - 1 - j) + N := by
      rw [h, Nat.sub_zero, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega),
        mul_comm]
    simp only [monomialVec, h1, h, zero_add, mul_one]
    ring
  · have h1 : N * (k - 1 - (j - 1 : ℕ)) = N * (k - 1 - j) + N := by
      rw [← Nat.mul_succ]
      congr 1
      omega
    have h2 : N * ((j - 1 : ℕ) + 1) + N = N * (j + 1) := by
      rw [← Nat.mul_succ]
      congr 1
      omega
    simp only [monomialVec, h1, ← h2]
    ring

/-- The matrix of the relation between two neighbouring monomials: its row `l.1` contains
`a_{i+1} ^ N` at the monomial before `some (i, j)` and `-a₀ ^ N` at `some (i, j)`, where
`l.2 = (i, j)`, and all other entries are zero. It is written as a vector. -/
def relVec {K : Type*} [CommRing K] {m : ℕ} (a : Fin (m + 1) → K) (k N s : ℕ)
    (l : Fin s × Fin m × Fin k) : Fin s × Option (Fin m × Fin k) → K :=
  fun q => if q.1 = l.1 then
    (if q.2 = monomialPrev l.2.1 l.2.2 then a l.2.1.succ ^ N else 0) -
      (if q.2 = some l.2 then a 0 ^ N else 0)
  else 0

/-- The matrices `relVec` map the monomial vector to zero. -/
theorem relVec_mulVec {K : Type*} [CommRing K] {m : ℕ} (a : Fin (m + 1) → K) (k N s : ℕ)
    (l : Fin s × Fin m × Fin k) :
    (Matrix.of fun i q => relVec a k N s l (i, q)).mulVec (monomialVec a k N) = 0 := by
  ext i
  by_cases h : i = l.1
  · simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, relVec, h, ↓reduceIte, sub_mul,
      ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      Pi.zero_apply]
    exact sub_eq_zero.2 (monomialVec_prev a N l.2.1 l.2.2)
  · simp [Matrix.mulVec, dotProduct, relVec, h]

/-- The matrices `relVec` are linearly independent. -/
theorem linearIndependent_relVec {K : Type*} [Field K] {m : ℕ} {a : Fin (m + 1) → K}
    (ha : a 0 ≠ 0) (k N s : ℕ) : LinearIndependent K (relVec a k N s) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have key : ∀ (n : ℕ) (p : Fin s) (i : Fin m) (j : Fin k), k ≤ j + n → g (p, i, j) = 0 := by
    intro n
    induction n with
    | zero =>
      intro p i j h
      have := j.isLt
      omega
    | succ n ih =>
      intro p i j h
      have h1 := congrFun hg (p, some (i, j))
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
      rw [Finset.sum_eq_single (p, i, j)] at h1
      · have h2 : monomialPrev i j ≠ some (i, j) := by
          rw [Ne, monomialPrev_eq_some_iff]
          omega
        simp only [relVec, ↓reduceIte, h2.symm, zero_sub, mul_neg, neg_eq_zero] at h1
        exact (mul_eq_zero.1 h1).resolve_right (pow_ne_zero _ ha)
      · rintro ⟨p', i', j'⟩ - hne
        by_cases hp : p = p'
        · subst hp
          by_cases h3 : some (i, j) = monomialPrev i' j'
          · obtain ⟨rfl, h4⟩ := monomialPrev_eq_some_iff.1 h3.symm
            rw [ih p i' j' (by omega), zero_mul]
          · have h4 : some (i, j) ≠ some (i', j') := by
              rintro h5
              simp only [Option.some.injEq, Prod.mk.injEq] at h5
              exact hne (by rw [h5.1, h5.2])
            simp [relVec, h3, h4]
        · simp [relVec, hp]
      · intro h2
        exact absurd (Finset.mem_univ _) h2
  intro ⟨p, i, j⟩
  exact key k p i j (by omega)

namespace GVFHeight

variable {e : ℝ} {K : Type w} [Field K] (H : GVFHeight e K)

/-- The height of the monomial vector is `k N` times the height of the tuple. -/
theorem height_monomialVec {m : ℕ} {a : Fin (m + 1) → K} (ha : ∀ i, a i ≠ 0) {k N : ℕ}
    (hk : 0 < k) (_hN : 0 < N) : H.height (monomialVec a k N) = k * N * H.height a := by
  have ha0 : a ≠ 0 := Function.ne_iff.2 ⟨0, ha 0⟩
  refine le_antisymm ?_ ?_
  · rw [← Nat.cast_mul, ← H.height_prod_pi ha0]
    refine H.height_le_of_forall fun q => Or.inr ?_
    have key (i j : Fin (m + 1)) (p q : ℕ) (hpq : p + q = k * N) :
        ∃ f : Fin (k * N) → Fin (m + 1), a i ^ p * a j ^ q = ∏ l, a (f l) := by
      rw [← hpq]
      refine ⟨Fin.append (fun _ => i) fun _ => j, ?_⟩
      simp [Fin.prod_univ_add]
    rcases q with _ | ⟨i, j⟩
    · obtain ⟨f, hf⟩ := key 0 0 (k * N) 0 (by omega)
      exact ⟨f, Or.inl (by rw [← hf, pow_zero, mul_one]; rfl)⟩
    · have hj := j.isLt
      obtain ⟨f, hf⟩ := key 0 i.succ (N * (k - 1 - j)) (N * (j + 1)) (by
        rw [← Nat.mul_add, mul_comm]
        congr 1
        omega)
      exact ⟨f, Or.inl (by rw [← hf]; rfl)⟩
  · rw [← Nat.cast_mul, ← H.height_pow ha0]
    have h : (fun i => a i ^ (k * N)) = monomialVec a k N ∘
        Fin.cases none fun i => some (i, ⟨k - 1, by omega⟩) := by
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · rfl
      · have h1 : N * (k - 1 + 1) = k * N := by
          rw [Nat.sub_add_cancel hk, mul_comm]
        simp [monomialVec, h1]
    rw [h]
    exact H.height_comp_le _ _

/-- The matrices `relVec` have a height of at most `N h(a)`. -/
theorem height_relVec_le {m : ℕ} {a : Fin (m + 1) → K} (ha : ∀ i, a i ≠ 0) (k N s : ℕ)
    (l : Fin s × Fin m × Fin k) : H.height (relVec a k N s l) ≤ N * H.height a := by
  rw [← H.height_pow (Function.ne_iff.2 ⟨0, ha 0⟩)]
  obtain ⟨p, i, j⟩ := l
  refine H.height_le_of_forall fun ⟨q₁, q₂⟩ => ?_
  have h2 : monomialPrev i j ≠ some (i, j) := by
    simp [monomialPrev_eq_some_iff]
  simp only [relVec]
  by_cases h5 : q₁ = p
  · by_cases h3 : q₂ = monomialPrev i j
    · exact Or.inr ⟨i.succ, Or.inl (by simp [h3, h5, h2])⟩
    · by_cases h4 : q₂ = some (i, j)
      · exact Or.inr ⟨0, Or.inr (by simp [h5, h4, h2.symm])⟩
      · exact Or.inl (by simp [h3, h4])
  · exact Or.inl (by simp [h5])

/-- The inequality that survives specialization: if `M b = λ c^[n]` with `λ ≠ 0`, where `b` is the
monomial vector of `a`, then `h(c) - h(a) ≤ (h(M) + ρ log r) / n`. This is Lemma 3.2 of the
paper. -/
theorem height_sub_height_le {m s : ℕ} {a : Fin (m + 1) → K} (ha : ∀ i, a i ≠ 0) {c : Fin s → K}
    (hc : c ≠ 0) {k N : ℕ} (hk : 0 < k) (hN : 0 < N)
    {M : Matrix (Fin s) (Option (Fin m × Fin k)) K} {lam : K} (hlam : lam ≠ 0)
    (hM : M.mulVec (monomialVec a k N) = fun i => lam * c i ^ (k * N)) :
    H.height c - H.height a ≤
      (H.height (fun p : Fin s × Option (Fin m × Fin k) => M p.1 p.2) +
        H.rho * Real.log (1 + m * k)) / (k * N) := by
  have hb : monomialVec a k N ≠ 0 := Function.ne_iff.2 ⟨none, pow_ne_zero _ (ha 0)⟩
  have hg : (fun i => lam * c i ^ (k * N)) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
    exact Function.ne_iff.2 ⟨i, mul_ne_zero hlam (pow_ne_zero _ hi)⟩
  have hM0 : M ≠ 0 := by
    rintro rfl
    exact hg (by rw [← hM, Matrix.zero_mulVec])
  have h1 := H.height_mulVec_le hM0 hb
  rw [hM, H.height_mul_left hlam, H.height_pow hc, H.height_monomialVec ha hk hN] at h1
  have h2 : ((Fintype.card (Option (Fin m × Fin k)) : ℕ) : ℝ) = 1 + m * k := by
    simp [add_comm]
  rw [h2] at h1
  have hkN : (0 : ℝ) < k * N := by positivity
  rw [le_div_iff₀ hkN]
  push_cast at h1
  linarith

/-- The matrix lemma: if the defect of `K` in the rank `s m k + 1` is at most `Δ`, then there is a
matrix `M` with `M b = λ c^[n]`, `λ ≠ 0` and
`h(M) ≤ max (N h(a)) (n (h(c) - h(a)) + 1 + Δ + ρ log ((s m k)!))`. This is Lemma 3.1 of the
paper. -/
theorem exists_matrix {m s : ℕ} {a : Fin (m + 1) → K} (ha : ∀ i, a i ≠ 0) {c : Fin s → K}
    (hc : c ≠ 0) {k N : ℕ} (hk : 0 < k) (hN : 0 < N) {Δ : ℝ}
    (hΔ : H.DefectLE (s * (m * k) + 1) Δ) :
    ∃ (M : Matrix (Fin s) (Option (Fin m × Fin k)) K) (lam : K), lam ≠ 0 ∧
      M.mulVec (monomialVec a k N) = (fun i => lam * c i ^ (k * N)) ∧
      H.height (fun p : Fin s × Option (Fin m × Fin k) => M p.1 p.2) ≤
        max (N * H.height a) (k * N * (H.height c - H.height a) + 1 + Δ +
          H.rho * Real.log (s * (m * k)).factorial) := by
  classical
  have hb : monomialVec a k N ≠ 0 := Function.ne_iff.2 ⟨none, pow_ne_zero _ (ha 0)⟩
  have hg : (fun i => c i ^ (k * N)) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
    exact Function.ne_iff.2 ⟨i, pow_ne_zero _ hi⟩
  have hs : 0 < s := by
    by_contra hs
    obtain rfl : s = 0 := by omega
    exact hc (Subsingleton.elim _ _)
  generalize hbdef : monomialVec a k N = b at hb
  generalize hgdef : (fun i => c i ^ (k * N)) = g at hg
  -- a matrix `G` whose kernel is the line of `g`
  let Yg : Matrix (Fin s) (Fin 1) K := Matrix.of fun i _ => g i
  have hYg : LinearIndependent K Yg.col := by
    have h1 : Yg.col = fun _ => g := rfl
    rw [h1]
    exact LinearIndependent.of_subsingleton 0 hg
  obtain ⟨G, hG, hGY⟩ := exists_row_of_col (p := s - 1) hYg (by simp; omega)
  have hGg : G.mulVec g = 0 := by
    ext l
    exact congrFun (congrFun hGY l) 0
  have h1 := linearIndependent_row_one (K := K) s
  have hEV := linearIndependent_row_tensorRows h1 hb
  have hEW := linearIndependent_row_tensorRows hG hb
  have hcard : Fintype.card (Fin s) * Fintype.card (Option (Fin m × Fin k)) =
      s + s * (m * k) := by
    simp only [Fintype.card_fin, Fintype.card_option, Fintype.card_prod]
    ring
  have hcardV : s + s * (m * k) = Fintype.card (Fin s × Option (Fin m × Fin k)) := by
    rw [Fintype.card_prod, hcard]
  have hcardW : s - 1 + (s * (m * k) + 1) =
      Fintype.card (Fin s × Option (Fin m × Fin k)) := by
    rw [← hcardV]
    omega
  -- a basis of small height of the space of the matrices `M` with `M b ∈ K g`
  obtain ⟨YW, hYW, hYW0⟩ := exists_col_of_row hEW hcardW
  obtain ⟨C, hC, hsum⟩ := DefectLE.exists_colSum_le hΔ hYW one_pos
  have hplW : H.plucker YW = H.height g + (s - 1 : ℕ) * H.height b := by
    rw [H.plucker_eq_of_tensorRows_mul_eq_zero hG hb hYW hYW0 (by rw [hcard]; omega),
      H.height_minors_of_mulVec_eq_zero hG hg hGg (by omega)]
  generalize hY' : YW * C = Y at hsum
  have hY : LinearIndependent K Y.col := hY' ▸ linearIndependent_col_mul hYW hC
  have hY0 : tensorRows G b * Y = 0 := by
    rw [← hY', ← Matrix.mul_assoc, hYW0, Matrix.zero_mul]
  -- a column that is not in the smaller space gives a matrix as in the statement
  have hcol (j : Fin (s * (m * k) + 1))
      (hj : (tensorRows (1 : Matrix (Fin s) (Fin s) K) b).mulVec (Y.col j) ≠ 0) :
      ∃ lam : K, lam ≠ 0 ∧
        (Matrix.of fun i q => Y (i, q) j).mulVec b = fun i => lam * c i ^ (k * N) := by
    have h2 : (tensorRows G b).mulVec (Y.col j) = 0 := by
      ext l
      exact congrFun (congrFun hY0 l) j
    rw [tensorRows_mulVec] at h2 hj
    rw [Matrix.one_mulVec] at hj
    obtain ⟨t, ht⟩ := exists_mulVec_eq_of_mulVec_eq_zero hG hYg hGY (by simp; omega) h2
    have h3 : Yg.mulVec t = fun i => t 0 * g i := by
      ext i
      simp [Matrix.mulVec, dotProduct, Yg, mul_comm]
    refine ⟨t 0, ?_, ?_⟩
    · rintro h4
      refine hj ?_
      rw [show (Matrix.of fun i q => Y.col j (i, q)).mulVec b = Yg.mulVec t from ht, h3]
      ext i
      simp [h4]
    · rw [← hgdef] at h3
      rw [← h3]
      exact ht
  obtain ⟨j₀, hj₀⟩ := exists_mulVec_col_ne_zero hEV hcardV hY
  by_cases hsmall : ∃ j, (tensorRows (1 : Matrix (Fin s) (Fin s) K) b).mulVec (Y.col j) ≠ 0 ∧
      H.height (Y.col j) ≤ N * H.height a
  · obtain ⟨j, hj, hle⟩ := hsmall
    obtain ⟨lam, hlam, h⟩ := hcol j hj
    exact ⟨_, lam, hlam, h, hle.trans (le_max_left _ _)⟩
  push Not at hsmall
  obtain ⟨lam, hlam, h⟩ := hcol j₀ hj₀
  refine ⟨_, lam, hlam, h, le_max_of_le_right ?_⟩
  change H.height (Y.col j₀) ≤ _
  -- the columns in the smaller space, and vectors of the small basis, form a basis of it
  let EV := tensorRows (1 : Matrix (Fin s) (Fin s) K) b
  let V := LinearMap.ker EV.mulVecLin
  let φ : (Fin s × Option (Fin m × Fin k) → K) → ℝ := fun v => H.height v
  let F : Finset (Fin (s * (m * k) + 1)) := Finset.univ.erase j₀
  let F₁ := F.filter fun j => EV.mulVec (Y.col j) = 0
  let F₂ := F.filter fun j => ¬ EV.mulVec (Y.col j) = 0
  have hF : F.card = s * (m * k) := by
    simp [F]
  have hF12 : F₁.card + F₂.card = s * (m * k) := by
    exact (Finset.card_filter_add_card_filter_not _).trans hF
  have hsumF : ∑ j ∈ F₁, φ (Y.col j) + ∑ j ∈ F₂, φ (Y.col j) + φ (Y.col j₀) = H.colSum Y := by
    rw [Finset.sum_filter_add_sum_filter_not, Finset.sum_erase_add _ _ (Finset.mem_univ j₀)]
    rfl
  have hF₂ : F₂.card * (N * H.height a) ≤ ∑ j ∈ F₂, φ (Y.col j) := by
    rw [← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun j hj => ?_
    exact (hsmall j (Finset.mem_filter.1 hj).2).le
  let ε : Fin F₁.card ≃ F₁ :=
    (finCongr (Fintype.card_coe F₁).symm).trans (Fintype.equivFin F₁).symm
  let u : Fin F₁.card → Fin s × Option (Fin m × Fin k) → K := fun i => Y.col (ε i)
  have hu : LinearIndependent K u :=
    hY.comp _ (Subtype.val_injective.comp ε.injective)
  have huV : ∀ i, u i ∈ V := fun i => (Finset.mem_filter.1 (ε i).2).2
  have husum : ∑ i, φ (u i) = ∑ j ∈ F₁, φ (Y.col j) := by
    rw [← Finset.sum_coe_sort F₁]
    exact Equiv.sum_comp ε fun j : F₁ => φ (Y.col j)
  have hωV : ∀ l, relVec a k N s l ∈ V := by
    intro l
    change EV.mulVec _ = 0
    rw [tensorRows_mulVec, ← hbdef, relVec_mulVec, Matrix.mulVec_zero]
  obtain ⟨w, hw, hwV, hwsum⟩ := exists_linearIndependent_sum_le V φ
    (Ω := Fin s × Fin m × Fin k) (by simp) (linearIndependent_relVec (ha 0) k N s) hωV
    (H.height_relVec_le ha k N s) F₂.card F₁.card hF12 u hu huV
  let Yw : Matrix (Fin s × Option (Fin m × Fin k)) (Fin (s * (m * k))) K :=
    Matrix.of fun q j => w j q
  have hYw : LinearIndependent K Yw.col := hw
  have hYw0 : EV * Yw = 0 := by
    ext l j
    exact congrFun (hwV j) l
  have hplV := H.plucker_eq_of_tensorRows_mul_eq_zero h1 hb hYw hYw0 (by rw [hcard])
  rw [H.height_minors_one, zero_add] at hplV
  have hle := H.plucker_le_colSum hYw
  have hcs : H.colSum Yw = ∑ i, φ (w i) := rfl
  have hhb : H.height b = k * N * H.height a := by
    rw [← hbdef, H.height_monomialVec ha hk hN]
  have hhg : H.height g = k * N * H.height c := by
    rw [← hgdef, H.height_pow hc]
    push_cast
    ring
  rw [Nat.cast_sub hs] at hplW
  push_cast at hplW
  change φ (Y.col j₀) ≤ _
  nlinarith

/-- Matrices for finitely many pairs: if all defects of `K` are finite, then for nonzero tuples
`a_j` without zero entries, nonzero tuples `c_j` and `δ > 0` there are `k`, `N` and matrices `M_j`
with `M_j b_j = λ_j c_j^[n]`, `λ_j ≠ 0` and
`(h(M_j) + ρ log r_j) / n < max (h(c_j) - h(a_j)) 0 + δ`. This is Corollary 3.3 of the paper. -/
theorem exists_matrices (hfin : ∀ r : ℕ, 1 ≤ r → ∃ c, H.DefectLE r c) {p : ℕ} {m s : Fin p → ℕ}
    (a : ∀ j, Fin (m j + 1) → K) (ha : ∀ j i, a j i ≠ 0) (c : ∀ j, Fin (s j) → K)
    (hc : ∀ j, c j ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k N : ℕ, 0 < k ∧ 0 < N ∧ ∀ j, ∃ (M : Matrix (Fin (s j)) (Option (Fin (m j) × Fin k)) K)
      (lam : K), lam ≠ 0 ∧ M.mulVec (monomialVec (a j) k N) = (fun i => lam * c j i ^ (k * N)) ∧
        (H.height (fun q : Fin (s j) × Option (Fin (m j) × Fin k) => M q.1 q.2) +
          H.rho * Real.log (1 + m j * k)) / (k * N) <
            max (H.height (c j) - H.height (a j)) 0 + δ := by
  -- the choice of `k`
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * (∑ j, |H.height (a j)|) / δ)
  have hA0 : 0 ≤ ∑ j, |H.height (a j)| := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hk0' : (0 : ℝ) < k := lt_of_le_of_lt (by positivity) hk
  have hk0 : 0 < k := Nat.cast_pos.1 hk0'
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk0
  rw [div_lt_iff₀ hδ] at hk
  have hak (j : Fin p) : H.height (a j) < k * δ / 2 := by
    have h1 := Finset.single_le_sum (f := fun j => |H.height (a j)|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ j)
    have h2 := le_abs_self (H.height (a j))
    linarith
  -- the choice of `N`
  choose Δ hΔ using fun j => hfin (s j * (m j * k) + 1) (by omega)
  have hr (j : Fin p) : 0 ≤ H.rho * Real.log (1 + m j * k) :=
    mul_nonneg H.rho_nonneg (Real.log_nonneg (by
      have : (0 : ℝ) ≤ m j * k := by positivity
      linarith))
  let C : Fin p → ℝ := fun j => 1 + Δ j + H.rho * Real.log (s j * (m j * k)).factorial
  let D : Fin p → ℝ := fun j => |C j| + H.rho * Real.log (1 + m j * k)
  have hD (j : Fin p) : 0 ≤ D j := add_nonneg (abs_nonneg _) (hr j)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (∑ j, D j) / δ)
  have hB0 : 0 ≤ ∑ j, D j := Finset.sum_nonneg fun j _ => hD j
  have hN0' : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have hN0 : 0 < N := Nat.cast_pos.1 hN0'
  rw [div_lt_iff₀ hδ] at hN
  refine ⟨k, N, hk0, hN0, fun j => ?_⟩
  obtain ⟨M, lam, hlam, hM, hh⟩ := H.exists_matrix (ha j) (hc j) hk0 hN0 (hΔ j)
  refine ⟨M, lam, hlam, hM, ?_⟩
  have hDj : |C j| + H.rho * Real.log (1 + m j * k) < N * δ / 2 := by
    have h1 := Finset.single_le_sum (f := D) (fun j _ => hD j) (Finset.mem_univ j)
    have h2 : D j = |C j| + H.rho * Real.log (1 + m j * k) := rfl
    linarith
  have hCj := le_abs_self (C j)
  have hCj0 := abs_nonneg (C j)
  have hx0 : 0 ≤ max (H.height (c j) - H.height (a j)) 0 := le_max_right _ _
  have hx1 : H.height (c j) - H.height (a j) ≤ max (H.height (c j) - H.height (a j)) 0 :=
    le_max_left _ _
  have hkN : (0 : ℝ) < k * N := by positivity
  have p1 : 0 ≤ k * N * max (H.height (c j) - H.height (a j)) 0 := by positivity
  have p2 : k * N * (H.height (c j) - H.height (a j)) ≤
      k * N * max (H.height (c j) - H.height (a j)) 0 :=
    mul_le_mul_of_nonneg_left hx1 hkN.le
  have p3 : N * δ ≤ k * N * δ := by
    have : 0 ≤ (k - 1 : ℝ) * (N * δ) := by
      have := sub_nonneg.2 hk1
      positivity
    linarith
  have p4 : N * H.height (a j) ≤ N * (k * δ / 2) :=
    mul_le_mul_of_nonneg_left (hak j).le hN0'.le
  rw [div_lt_iff₀ hkN, add_mul]
  have hr := hr j
  rcases le_max_iff.1 hh with h1 | h1
  · linarith
  · simp only [C] at hCj
    linarith

/-- Condition (F) for a tuple `a` without zero entries. -/
theorem exists_height_elim_lt_of_forall_ne_zero [IsAlgClosed K]
    (hfin : ∀ r : ℕ, 1 ≤ r → ∃ c, H.DefectLE r c) {m s : ℕ} {a : Fin (m + 1) → K}
    (ha : ∀ i, a i ≠ 0) {c : Fin s → K} (hc : c ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ μ : K, μ ≠ 0 ∧
      H.height (Sum.elim a fun i => μ * c i) < max (H.height a) (H.height c) + δ := by
  classical
  obtain ⟨k, N, hk, hN, hM⟩ := H.exists_matrices hfin (p := 1) (m := fun _ => m)
    (s := fun _ => s) (fun _ => a) (fun _ => ha) (fun _ => c) (fun _ => hc) hδ
  obtain ⟨M, lam, hlam, hMb, hlt⟩ := hM 0
  have hb : monomialVec a k N ≠ 0 := Function.ne_iff.2 ⟨none, pow_ne_zero _ (ha 0)⟩
  have hkN : 0 < k * N := Nat.mul_pos hk hN
  have hM0 : M ≠ 0 := by
    rintro rfl
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
    have h1 := congrFun hMb i
    rw [Matrix.zero_mulVec] at h1
    exact mul_ne_zero hlam (pow_ne_zero _ hi) h1.symm
  obtain ⟨i₀, q₀, ht⟩ : ∃ i q, M i q ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hM0 (Matrix.ext hcon)
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (lam / M i₀ q₀) hkN
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    rw [zero_pow hkN.ne'] at hμ
    exact div_ne_zero hlam ht hμ.symm
  refine ⟨μ, hμ0, ?_⟩
  -- the matrix that maps the monomial vector to a multiple of the powers of `(a, μ c)`
  let sel : Fin (m + 1) → Option (Fin m × Fin k) :=
    Fin.cases none fun i => some (i, ⟨k - 1, by omega⟩)
  have hsel (i : Fin (m + 1)) : monomialVec a k N (sel i) = a i ^ (k * N) := by
    refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    · have h1 : N * (k - 1 + 1) = k * N := by
        rw [Nat.sub_add_cancel hk, mul_comm]
      simp [sel, monomialVec, h1]
  let M' : Matrix (Fin (m + 1) ⊕ Fin s) (Option (Fin m × Fin k)) K :=
    Matrix.of fun x q => Sum.elim (fun i => if q = sel i then M i₀ q₀ else 0) (fun i => M i q) x
  have h1 : M'.mulVec (monomialVec a k N) =
      fun x => M i₀ q₀ * (Sum.elim a (fun i => μ * c i) x) ^ (k * N) := by
    ext x
    rcases x with i | i
    · simp only [Matrix.mulVec, dotProduct, M', Matrix.of_apply, Sum.elim_inl, ite_mul,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hsel]
    · have h2 : M'.mulVec (monomialVec a k N) (Sum.inr i) = M.mulVec (monomialVec a k N) i :=
        rfl
      rw [h2, hMb]
      simp only [Sum.elim_inr, mul_pow, hμ]
      field_simp
  have hM'le : H.height (fun p : (Fin (m + 1) ⊕ Fin s) × Option (Fin m × Fin k) => M' p.1 p.2) ≤
      H.height (fun p : Fin s × Option (Fin m × Fin k) => M p.1 p.2) := by
    refine H.height_le_of_forall fun ⟨x, q⟩ => ?_
    rcases x with i | i
    · by_cases h : q = sel i
      · exact Or.inr ⟨(i₀, q₀), Or.inl (by simp [M', h])⟩
      · exact Or.inl (by simp [M', h])
    · exact Or.inr ⟨(i, q), Or.inl rfl⟩
  have hM'0 : M' ≠ 0 := by
    rintro h
    have h2 := congrFun (congrFun h (Sum.inr i₀)) q₀
    exact ht h2
  have hz : (Sum.elim a fun i => μ * c i) ≠ 0 :=
    Function.ne_iff.2 ⟨Sum.inl 0, ha 0⟩
  have h2 := H.height_mulVec_le hM'0 hb
  rw [h1, H.height_mul_left ht, H.height_pow hz, H.height_monomialVec ha hk hN] at h2
  have h3 : ((Fintype.card (Option (Fin m × Fin k)) : ℕ) : ℝ) = 1 + m * k := by
    simp [add_comm]
  rw [h3] at h2
  have hkN' : (0 : ℝ) < k * N := by positivity
  have hx : max (H.height c - H.height a) 0 = max (H.height a) (H.height c) - H.height a := by
    rw [← max_sub_sub_right, sub_self, max_comm]
  rw [div_lt_iff₀ hkN', hx] at hlt
  push_cast at h2
  refine lt_of_mul_lt_mul_left ?_ hkN'.le
  linarith

/-- Condition (F): in an algebraically closed globally valued field with finite defects, for
nonzero tuples `a` and `c` and `δ > 0` there is a scalar `μ ≠ 0` such that the height of the
concatenation of `a` and `μ c` is smaller than `max (h(a)) (h(c)) + δ`. This is Proposition 3.5
of the paper. -/
theorem exists_height_elim_lt [IsAlgClosed K] (hfin : ∀ r : ℕ, 1 ≤ r → ∃ c, H.DefectLE r c)
    {m s : ℕ} {a : Fin m → K} (ha : a ≠ 0) {c : Fin s → K} (hc : c ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ μ : K, μ ≠ 0 ∧
      H.height (Sum.elim a fun i => μ * c i) < max (H.height a) (H.height c) + δ := by
  classical
  -- we leave out the zero entries of `a`
  have hne : Nonempty {i // a i ≠ 0} := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
    exact ⟨⟨i, hi⟩⟩
  obtain ⟨m', hm'⟩ : ∃ m', Fintype.card {i // a i ≠ 0} = m' + 1 :=
    ⟨Fintype.card {i // a i ≠ 0} - 1, by
      have := Fintype.card_pos (α := {i // a i ≠ 0})
      omega⟩
  let ε : Fin (m' + 1) ≃ {i // a i ≠ 0} :=
    (finCongr hm'.symm).trans (Fintype.equivFin {i // a i ≠ 0}).symm
  let f : Fin (m' + 1) → Fin m := fun i => (ε i).1
  have hf (i : Fin m) : a i = 0 ∨ i ∈ Set.range f := by
    by_cases h : a i = 0
    · exact Or.inl h
    · exact Or.inr ⟨ε.symm ⟨i, h⟩, by simp [f]⟩
  obtain ⟨μ, hμ, hlt⟩ := H.exists_height_elim_lt_of_forall_ne_zero hfin (a := a ∘ f)
    (fun i => (ε i).2) hc hδ
  refine ⟨μ, hμ, ?_⟩
  have h3 : Sum.elim (a ∘ f) (fun i => μ * c i) =
      Sum.elim a (fun i => μ * c i) ∘ Sum.map f id := by
    ext x
    cases x <;> rfl
  rw [H.height_comp_of_forall_eq_zero_or_mem_range f a hf, h3,
    H.height_comp_of_forall_eq_zero_or_mem_range] at hlt
  · exact hlt
  · rintro (i | i)
    · exact (hf i).imp id fun ⟨i', hi'⟩ => ⟨Sum.inl i', by simp [hi']⟩
    · exact Or.inr ⟨Sum.inr i, rfl⟩

end GVFHeight

end P0102
