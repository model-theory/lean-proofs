module

public import Formalized.Common.GenericJets.Closed
public import Formalized.Common.GenericJets.Hermite
public import Formalized.Common.GenericJets.Magnitude

/-!
# The rank of points and the rank of their limits

Let `S` be a subfield of `ℝ*` that is closed under the functions `f j` and their derivatives, and
let `Y` be a finite set of points. Suppose that every point of `Y` is infinitely close to a point
with coordinates in `S`, its limit. Several points of `Y` can have the same limit, so there can be
fewer limits than points. But then more coordinates of the limits count: the coordinates of `Y` with
numbers at most `h` have at least the rank of the coordinates of the limits `Q` with numbers at most
`T Q * h`, where `T Q` is the number of points of `Y` with the limit `Q`. If moreover `s` numbers
with independent orders of magnitude over `S` are algebraic over the coordinates of `Y`, then the
rank of `Y` is larger than this by at least `s` (`rk_limit_add_le`).

The reason for the last part is the following. Let the numbers `u` be infinitely close to
algebraically independent elements of `S`. Then the value at `u` of a nonzero polynomial with
rational coefficients has the size of an element of `S`. So in a nonzero polynomial with
coefficients in `ℚ[u]`, evaluated at numbers `b` with independent orders of magnitude over `S`, one
monomial is larger than the sum of all others. Hence the numbers `u` and `b` together are
algebraically independent (`rk_add_le_of_near`).

A consequence is that generic functions are generic also for hyperreal points
(`JetData.IsGeneric.isGenericGeometry`).
-/

@[expose] public section

open Set

namespace GenericJets

/-! ### Polynomials at infinitely close places -/

/-- Sums of infinitely close numbers are infinitely close. -/
private theorem near_add {S : Subfield ℝ*} {x y x' y' : ℝ*} (h : Near S x y) (h' : Near S x' y') :
    Near S (x + x') (y + y') := by
  simpa using h.sub ((Near.refl S 0).sub h')

/-- Products of numbers that are infinitely close to elements of `S` are infinitely close. -/
private theorem near_mul {S : Subfield ℝ*} {x y x' y' : ℝ*} (hy : y ∈ S) (hy' : y' ∈ S)
    (h : Near S x y) (h' : Near S x' y') : Near S (x * x') (y * y') := by
  intro δ hδ hδ0
  have hM : |y| + |y'| + 1 ∈ S := S.add_mem (S.add_mem (abs_mem_iff.2 hy) (abs_mem_iff.2 hy'))
    S.one_mem
  have hM0 : 0 < |y| + |y'| + 1 := by positivity
  have h1 := h _ (S.div_mem hδ hM) (div_pos hδ0 hM0)
  have h2 := h' _ (S.div_mem hδ hM) (div_pos hδ0 hM0)
  have h3 := h' 1 S.one_mem one_pos
  have h4 : |x'| ≤ |y'| + 1 := by linarith [abs_sub_abs_le_abs_sub x' y']
  calc |x * x' - y * y'| = |(x - y) * x' + y * (x' - y')| := by ring_nf
    _ ≤ |x - y| * |x'| + |y| * |x' - y'| := by
      rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ < δ / (|y| + |y'| + 1) * (|y'| + 1) + |y| * (δ / (|y| + |y'| + 1)) := by
      refine add_lt_add_of_lt_of_le (lt_of_le_of_lt (mul_le_mul_of_nonneg_left h4 (abs_nonneg _))
        (mul_lt_mul_of_pos_right h1 (by positivity))) (mul_le_mul_of_nonneg_left h2.le
        (abs_nonneg _))
    _ = δ := by field_simp; ring

/-- The values of a polynomial with rational coefficients at two infinitely close places, the second
one with coordinates in `S`, are infinitely close. -/
private theorem near_aeval {S : Subfield ℝ*} {ι : Type*} {u t : ι → ℝ*} (ht : ∀ i, t i ∈ S)
    (hut : ∀ i, Near S (u i) (t i)) (G : MvPolynomial ι ℚ) :
    Near S (MvPolynomial.aeval u G) (MvPolynomial.aeval t G) ∧ MvPolynomial.aeval t G ∈ S := by
  induction G using MvPolynomial.induction_on with
  | C r => simpa using Near.refl S _
  | add p q hp hq => simpa using ⟨near_add hp.1 hq.1, S.add_mem hp.2 hq.2⟩
  | mul_X p i hp => simpa using ⟨near_mul hp.2 (ht i) hp.1 (hut i), S.mul_mem hp.2 (ht i)⟩

/-- A number that is infinitely close to an element `c ≠ 0` of `S` has the order of magnitude of an
element of `S`. -/
private theorem exists_between_of_near {S : Subfield ℝ*} {a c : ℝ*} (hc : c ∈ S) (hc0 : c ≠ 0)
    (h : Near S a c) : ∃ H ∈ S, 0 < H ∧ H⁻¹ ≤ |a| ∧ |a| ≤ H := by
  have hc' : 0 < |c| := abs_pos.2 hc0
  have h2 : (2 : ℝ*) ∈ S := ofNat_mem S 2
  have hcS : |c| ∈ S := abs_mem_iff.2 hc
  have h1 := h _ (S.div_mem hcS h2) (half_pos hc')
  have h3 := abs_sub_abs_le_abs_sub a c
  have h4 := abs_sub_abs_le_abs_sub c a
  rw [abs_sub_comm] at h4
  refine ⟨2 * |c| + 2 / |c|, S.add_mem (S.mul_mem h2 hcS) (S.div_mem h2 hcS), by positivity, ?_, ?_⟩
  · refine (inv_anti₀ (by positivity) (le_add_of_nonneg_left (by positivity) :
      2 / |c| ≤ 2 * |c| + 2 / |c|)).trans ?_
    rw [inv_div]; linarith
  · have : 0 < 2 / |c| := by positivity
    linarith

/-! ### Independent orders of magnitude and algebraic independence -/

/-- Let `b` have independent orders of magnitude over `S`. A nonzero polynomial whose nonzero
coefficients have the order of magnitude of elements of `S` does not vanish at `b`: the value of one
of its monomials is larger than the sum of all others. -/
private theorem eval_ne_zero_of_magIndep {S : Subfield ℝ*} {s : ℕ} {b : Fin s → ℝ*}
    (hind : MagIndep S b) {G : MvPolynomial (Fin s) ℝ*} (hG : G ≠ 0)
    (h : ∀ κ ∈ G.support, ∃ H ∈ S, 0 < H ∧ H⁻¹ ≤ |G.coeff κ| ∧ |G.coeff κ| ≤ H) :
    MvPolynomial.eval b G ≠ 0 := by
  classical
  choose! H hHS hH0 hH1 hH2 using h
  let m : (Fin s →₀ ℕ) → ℝ* := fun κ => ∏ i, b i ^ κ i
  have hm : ∀ κ, 0 < m κ := fun κ => Finset.prod_pos fun i _ => pow_pos (hind.pos i) _
  obtain ⟨κ₀, hκ₀, hmax⟩ := Finset.exists_max_image G.support m (MvPolynomial.support_nonempty.2 hG)
  -- A bound `B` for all coefficients, and a number `N` that is much larger.
  let B : ℝ* := ∑ κ ∈ G.support, H κ
  have hBS : B ∈ S := S.sum_mem fun κ hκ => hHS κ hκ
  have hHB : ∀ κ ∈ G.support, H κ ≤ B := fun κ hκ =>
    Finset.single_le_sum (fun κ hκ => (hH0 κ hκ).le) hκ
  have hB0 : 0 < B := (hH0 κ₀ hκ₀).trans_le (hHB κ₀ hκ₀)
  let N : ℝ* := G.support.card * B ^ 2 + 1
  have hNS : N ∈ S := S.add_mem (S.mul_mem (natCast_mem S _) (S.pow_mem hBS 2)) S.one_mem
  have hN1 : 1 ≤ N := le_add_of_nonneg_left (by positivity)
  have hN0 : 0 < N := one_pos.trans_le hN1
  -- All other monomials are smaller than the largest one divided by `N`.
  have hsmall : ∀ κ ∈ G.support, κ ≠ κ₀ → m κ ≤ m κ₀ / N := by
    intro κ hκ hne
    have hk : (fun i => (κ i : ℤ) - κ₀ i) ≠ 0 := fun h0 => hne (Finsupp.ext fun i => by
      have := congrFun h0 i
      simp only [Pi.zero_apply] at this
      omega)
    have hprod : ∏ i, b i ^ ((κ i : ℤ) - κ₀ i) = m κ / m κ₀ := by
      simp only [m, ← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun i _ => by
        rw [zpow_sub₀ (hind.pos i).ne', zpow_natCast, zpow_natCast]
    have h1 := hind.not_between _ hk N hNS hN0
    rw [hprod, not_and'] at h1
    have h2 := h1 (((div_le_one (hm κ₀)).2 (hmax κ hκ)).trans hN1)
    rw [not_le, div_lt_iff₀ (hm κ₀)] at h2
    rw [div_eq_inv_mul]
    exact h2.le
  intro h0
  rw [MvPolynomial.eval_eq', ← Finset.add_sum_erase _ _ hκ₀] at h0
  have h1 : |G.coeff κ₀| * m κ₀ ≤ G.support.card * (B * (m κ₀ / N)) := by
    calc |G.coeff κ₀| * m κ₀ = |∑ κ ∈ G.support.erase κ₀, G.coeff κ * m κ| := by
          rw [← abs_of_pos (hm κ₀), ← abs_mul, ← abs_neg]
          exact congrArg _ (neg_eq_of_add_eq_zero_right h0)
      _ ≤ ∑ κ ∈ G.support.erase κ₀, |G.coeff κ * m κ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ κ ∈ G.support.erase κ₀, B * (m κ₀ / N) := by
          refine Finset.sum_le_sum fun κ hκ => ?_
          obtain ⟨hne, hκ⟩ := Finset.mem_erase.1 hκ
          rw [abs_mul, abs_of_pos (hm κ)]
          exact mul_le_mul ((hH2 κ hκ).trans (hHB κ hκ)) (hsmall κ hκ hne) (hm κ).le hB0.le
      _ ≤ G.support.card * (B * (m κ₀ / N)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have := div_pos (hm κ₀) hN0
          gcongr
          exact Finset.erase_subset _ _
  have h2 : B⁻¹ * m κ₀ ≤ |G.coeff κ₀| * m κ₀ := mul_le_mul_of_nonneg_right
    ((inv_anti₀ (hH0 κ₀ hκ₀) (hHB κ₀ hκ₀)).trans (hH1 κ₀ hκ₀)) (hm κ₀).le
  have h3 : G.support.card * (B * (m κ₀ / N)) < B⁻¹ * m κ₀ := by
    have h4 : G.support.card * (B * (m κ₀ / N)) = G.support.card * B ^ 2 * (B⁻¹ * m κ₀) / N := by
      field_simp
    rw [h4, div_lt_iff₀ hN0, mul_comm]
    exact mul_lt_mul_of_pos_left (lt_add_one _) (mul_pos (inv_pos.2 hB0) (hm κ₀))
  exact absurd (h2.trans h1) (not_le.2 h3)

/-- Let the numbers `t i ∈ S` be algebraically independent, let `u i` be infinitely close to `t i`,
and let the `b i` have independent orders of magnitude over `S`. Then the numbers `u i` and `b i`
together are algebraically independent. -/
private theorem algebraicIndependent_sumElim_of_near {S : Subfield ℝ*} {ι : Type*} {t u : ι → ℝ*}
    (htS : ∀ i, t i ∈ S) (ht : AlgebraicIndependent ℚ t) (hut : ∀ i, Near S (u i) (t i)) {s : ℕ}
    {b : Fin s → ℝ*} (hind : MagIndep S b) : AlgebraicIndependent ℚ (Sum.elim b u) := by
  have key : ∀ G : MvPolynomial ι ℚ, G ≠ 0 →
      ∃ H ∈ S, 0 < H ∧ H⁻¹ ≤ |MvPolynomial.aeval u G| ∧ |MvPolynomial.aeval u G| ≤ H := by
    intro G hG
    obtain ⟨h1, h2⟩ := near_aeval htS hut G
    exact exists_between_of_near h2 (fun h0 => hG (algebraicIndependent_iff.1 ht G h0)) h1
  refine AlgebraicIndependent.sumElim (algebraicIndependent_iff.2 fun G hG => ?_)
    (algebraicIndependent_iff.2 fun p hp => ?_)
  · by_contra h
    obtain ⟨H, _, hH, h1, _⟩ := key G h
    rw [hG, abs_zero] at h1
    exact absurd h1 (not_le.2 (inv_pos.2 hH))
  · by_contra h
    let φ := algebraMap (Algebra.adjoin ℚ (range u)) ℝ*
    have hφ : Function.Injective φ := Subtype.val_injective
    have h' : MvPolynomial.map φ p ≠ 0 := fun h0 =>
      h (MvPolynomial.map_injective φ hφ (h0.trans (map_zero _).symm))
    refine eval_ne_zero_of_magIndep hind h' (fun κ hκ => ?_) ?_
    · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map] at hκ
      rw [MvPolynomial.coeff_map]
      obtain ⟨G, hG⟩ : ∃ G : MvPolynomial ι ℚ, MvPolynomial.aeval u G = φ (p.coeff κ) :=
        (Algebra.adjoin_range_eq_range_aeval ℚ u).le (p.coeff κ).2
      rw [← hG] at hκ ⊢
      exact key G fun h0 => hκ (by rw [h0, map_zero])
    · rw [MvPolynomial.eval_map]
      exact hp

/-- If every element of the finite set `T ⊆ S` is infinitely close to an element of `acl W`, and if
`acl W` contains `s` numbers with independent orders of magnitude over `S`, then
`rk T + s ≤ rk W`. -/
theorem rk_add_le_of_near {S : Subfield ℝ*} {T W : Set ℝ*} (hT : T.Finite) (hW : W.Finite)
    (hTS : T ⊆ S) (hnear : ∀ t ∈ T, ∃ u ∈ acl ℝ* W, Near S u t) {s : ℕ} {b : Fin s → ℝ*}
    (hb : ∀ i, b i ∈ acl ℝ* W) (hind : MagIndep S b) :
    (acl ℝ*).rk ∅ T + s ≤ (acl ℝ*).rk ∅ W := by
  obtain ⟨t, htT, ht⟩ := exists_algebraicIndependent hT
  choose u huW hut using fun i => hnear (t i) (htT i)
  have hbu := card_le_rk (algebraicIndependent_sumElim_of_near (fun i => hTS (htT i)) ht hut hind)
    hW (by rintro (i | i); exacts [hb i, huW i])
  simpa [add_comm] using hbu

variable {J : Type} (D : JetData J)

/-- The rank of finitely many points is at least the rank of their limits, where a limit of `t`
points is counted with `t` times as many derivatives.

Here `Y` is a finite set of points, `lim P` is the limit of the point `P`, with a number in `S`, and
`W` is a finite set such that the coordinates of `Y` with numbers at most `h` are in `acl W`. The
limits may be taken together with a finite set `T ⊆ S` whose elements are infinitely close to
elements of `acl W`. If `acl W` contains `s` numbers with independent orders of magnitude over `S`,
then the rank of `W` is larger by at least `s`. -/
theorem rk_limit_add_le {S : Subfield ℝ*} (hS : ∀ j i, ∀ z ∈ S, D.F j i z ∈ S) {Y : Finset D.Pt}
    (lim : D.Pt → D.Pt) (hidx : ∀ P ∈ Y, (lim P).idx = P.idx) (hlim : ∀ P ∈ Y, (lim P).val ∈ S)
    (hnear : ∀ P ∈ Y, Near S P.val (lim P).val) {h : ℕ} {T W : Set ℝ*} (hT : T.Finite)
    (hW : W.Finite) (hTS : T ⊆ S) (hTW : ∀ t ∈ T, ∃ u ∈ acl ℝ* W, Near S u t)
    (hYW : D.E h Y ⊆ acl ℝ* W) {s : ℕ} {b : Fin s → ℝ*} (hb : ∀ i, b i ∈ acl ℝ* W)
    (hind : MagIndep S b) :
    (acl ℝ*).rk ∅ (T ∪ jets JetData.Pt.crd (fun Q => {P ∈ Y | lim P = Q}.card * h)
      (Y.image lim)) + s ≤ (acl ℝ*).rk ∅ W := by
  refine rk_add_le_of_near (hT.union (jets_finite _ _ _)) hW (union_subset hTS ?_) ?_ hb hind
  · rintro _ ⟨Q, hQ, i, _, rfl⟩
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hQ
    cases i with
    | zero => exact hlim P hP
    | succ i => exact hS _ _ _ (hlim P hP)
  · rintro a (ha | ⟨Q, hQ, i, hi, rfl⟩)
    · exact hTW a ha
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hQ
    -- the points of `Y` with the same limit as `P`
    let Y' : Finset D.Pt := {P' ∈ Y | lim P' = lim P}
    have hY' : ∀ P' ∈ Y', P' ∈ Y ∧ lim P' = lim P := fun P' hP' => Finset.mem_filter.1 hP'
    obtain ⟨u, hu, hu'⟩ := exists_near_crd D (S := S) (Y := Y') (P₀ := lim P)
      ⟨P, Finset.mem_filter.2 ⟨hP, rfl⟩⟩ (hlim P hP)
      (fun P' hP' => by rw [← (hY' P' hP').2, hidx P' (hY' P' hP').1])
      (fun P' hP' => by rw [← (hY' P' hP').2]; exact hnear P' (hY' P' hP').1) hi
    exact ⟨u, ClosureOperator.mem_closure_trans
      ((jets_mono (Finset.filter_subset _ _) fun _ _ => le_rfl).trans hYW) hu, hu'⟩

/-! ### The real numbers as subfield -/

/-- A hyperreal number between two real numbers `a` and `b` is infinitely close to a real number
between `a` and `b`. -/
private theorem exists_near_real {x : ℝ*} {a b : ℝ} (ha : (a : ℝ*) ≤ x) (hb : x ≤ b) :
    ∃ r ∈ Icc a b, Near realSubfield x r := by
  have hx := ArchimedeanClass.mk_nonneg_of_le_of_le_of_archimedean Hyperreal.coeRingHom ha hb
  refine ⟨ArchimedeanClass.stdPart x, ⟨ArchimedeanClass.le_stdPart_of_le Hyperreal.coeRingHom hx ha,
    ArchimedeanClass.stdPart_le_of_le Hyperreal.coeRingHom hx hb⟩, fun δ hδ hδ0 => ?_⟩
  obtain ⟨d, rfl⟩ := mem_realSubfield.1 hδ
  have hd : 0 < d := Hyperreal.coe_pos.1 hδ0
  have h1 : x < ((ArchimedeanClass.stdPart x + d : ℝ) : ℝ*) :=
    ArchimedeanClass.lt_of_stdPart_lt Hyperreal.coeRingHom hx (lt_add_of_pos_right _ hd)
  have h2 : ((ArchimedeanClass.stdPart x - d : ℝ) : ℝ*) < x :=
    ArchimedeanClass.lt_of_lt_stdPart Hyperreal.coeRingHom hx (sub_lt_self _ hd)
  rw [Hyperreal.coe_add] at h1
  rw [Hyperreal.coe_sub] at h2
  exact abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩

/-- A real number is in an interval of `ℝ*` if and only if it is in the real interval. -/
private theorem coe_mem_I {j : J} {r : ℝ} : (r : ℝ*) ∈ D.I j ↔ r ∈ Icc (D.a j : ℝ) (D.b j) :=
  D.ofSeq_mem_I.trans Filter.eventually_const

/-- The coordinates of a real point are real. -/
private theorem crd_coe (j : J) (z : ℝ) (i : ℕ) : crd D.F j (z : ℝ*) i = (crd D.f j z i : ℝ) := by
  cases i <;> rfl

/-- The condition `JetData.IsGeneric`, with the real points as points in `ℝ*`. -/
private theorem card_mul_le_of_real (hD : D.IsGeneric) {Z : Finset D.Pt}
    (hZ : ∀ P ∈ Z, P.val ∈ realSubfield) (h : ℕ) : Z.card * h ≤ (acl ℝ*).rk ∅ (D.E h Z) := by
  classical
  choose! r hr using fun P hP => mem_realSubfield.1 (hZ P hP)
  -- the same points as pairs with a real number
  let g : D.Pt → J × ℝ := fun P => (P.idx, r P)
  have hcard : (Z.image g).card = Z.card := Finset.card_image_of_injOn fun P hP Q hQ hPQ => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hPQ
    exact JetData.Pt.ext h1 (by rw [← hr P hP, ← hr Q hQ]; exact congrArg _ h2)
  have hcrd : ∀ P ∈ Z, ∀ i, P.crd i = Hyperreal.coeRingHom (crd D.f (g P).1 (g P).2 i) := by
    intro P hP i
    rw [JetData.Pt.crd, ← hr P hP]
    exact crd_coe D _ _ i
  have hjets : D.E h Z = Hyperreal.coeRingHom.toRingHom ''
      jets (fun P : J × ℝ => crd D.f P.1 P.2) (fun _ => h) (Z.image g) := by
    ext a
    constructor
    · rintro ⟨P, hP, i, hi, rfl⟩
      exact ⟨_, ⟨g P, Finset.mem_image_of_mem g hP, i, hi, rfl⟩, (hcrd P hP i).symm⟩
    · rintro ⟨_, ⟨Q, hQ, i, hi, rfl⟩, rfl⟩
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hQ
      exact ⟨P, hP, i, hi, (hcrd P hP i).symm⟩
  have hG := hD (Z.image g) (fun Q hQ => by
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hQ
    exact (coe_mem_I D).1 ((hr P hP).symm ▸ P.mem)) h
  rw [hcard, ← rk_image Hyperreal.coeRingHom.toRingHom, image_empty, ← hjets] at hG
  exact hG

/-- Let the functions be generic, and let `Y` be a finite set of hyperreal points. If `W` is a
finite set such that `acl W` contains the coordinates of `Y` with numbers at most `h`, and moreover
`s` numbers with independent orders of magnitude over the real numbers, then
`#Y * h + s ≤ rk W`. -/
theorem JetData.IsGeneric.card_mul_add_le (hD : D.IsGeneric) {Y : Finset D.Pt} {h : ℕ} {W : Set ℝ*}
    (hW : W.Finite) (hYW : D.E h Y ⊆ acl ℝ* W) {s : ℕ} {b : Fin s → ℝ*}
    (hb : ∀ i, b i ∈ acl ℝ* W) (hind : MagIndep realSubfield b) :
    Y.card * h + s ≤ (acl ℝ*).rk ∅ W := by
  classical
  -- every point has a real limit
  have hex : ∀ P : D.Pt, ∃ Q : D.Pt, Q.idx = P.idx ∧ Q.val ∈ realSubfield ∧
      Near realSubfield P.val Q.val := by
    intro P
    obtain ⟨r, hr, hPr⟩ := exists_near_real ((ratCast_eq_ofSeq _).symm.trans_le P.mem.1)
      (P.mem.2.trans_eq (ratCast_eq_ofSeq _))
    exact ⟨⟨P.idx, r, (coe_mem_I D).2 hr⟩, rfl, mem_realSubfield.2 ⟨r, rfl⟩, hPr⟩
  choose lim hidx hlim hnear using hex
  have hS : ∀ j i, ∀ z ∈ realSubfield, D.F j i z ∈ realSubfield := by
    intro j i z hz
    obtain ⟨r, rfl⟩ := mem_realSubfield.1 hz
    exact mem_realSubfield.2 ⟨D.f j i r, rfl⟩
  -- a limit of `t` points counts with the order `t * h`, so the sum of the orders is `#Y * h`
  let o : D.Pt → ℕ := fun Q => {P ∈ Y | lim P = Q}.card * h
  have h1 : (acl ℝ*).rk ∅ (∅ ∪ jets JetData.Pt.crd o (Y.image lim)) + s ≤ (acl ℝ*).rk ∅ W :=
    rk_limit_add_le D hS lim (fun P _ => hidx P) (fun P _ => hlim P) (fun P _ => hnear P)
      finite_empty hW (empty_subset _) (fun t ht => ht.elim) hYW hb hind
  have ho : ∑ Q ∈ Y.image lim, o Q = Y.card * h := by
    rw [Finset.card_eq_sum_card_image lim Y, Finset.sum_mul]
  have h2 := rk_union_jets_le (acl_isPregeometry ℝ*) (x := JetData.Pt.crd (D := D)) (K := ∅)
    (S := ∅) finite_empty (Y := Y.image lim) (o := o) (o' := fun _ => Y.card * h) (fun Q _ =>
      Nat.mul_le_mul_right h (Finset.card_le_card (Finset.filter_subset _ _)))
  have h3 : (Y.image lim).card * (Y.card * h) ≤
      (acl ℝ*).rk ∅ (∅ ∪ jets JetData.Pt.crd (fun _ => Y.card * h) (Y.image lim)) := by
    rw [empty_union]
    refine card_mul_le_of_real D hD (fun Q hQ => ?_) (Y.card * h)
    obtain ⟨P, _, rfl⟩ := Finset.mem_image.1 hQ
    exact hlim P
  rw [ho, Finset.sum_const, smul_eq_mul] at h2
  omega

/-- Generic functions are generic for hyperreal points: for every finite set `Y` of hyperreal points
and every `h` the coordinates of `Y` with numbers at most `h` have at least the rank `#Y * h`. -/
theorem JetData.IsGeneric.isGenericGeometry (hD : D.IsGeneric) :
    IsGenericGeometry (acl ℝ*) (JetData.Pt.crd (D := D)) := by
  intro Y h
  have := hD.card_mul_add_le D (Y := Y) (h := h) (jets_finite _ _ _) ((acl ℝ*).le_closure _)
    (s := 0) (b := Fin.elim0) (fun i => i.elim0) ⟨fun i => i.elim0, fun k hk => by
      exact absurd (funext fun i => i.elim0) hk⟩
  simpa using this

end GenericJets
