module

public import Formalized.P0102.PropertyU.Reembed.Weights
public import Formalized.P0102.PropertyU.Reembed.Diagonal
public import Formalized.P0102.PropertyU.Reembed.Greedy
public import Formalized.P0102.PropertyU.Reembed.Flag

/-!
# The arithmetic Hilbert function of the new tuple

Let `a` be an embedding tuple, `d` the transcendence degree, `g_1, …, g_j` linearly independent
elements of `F`, and `γ_i`, `lam_i` nonzero scalars such that the heights of the `γ_i` do not
increase with `i`. Let `p` be the tuple of the products of a monomial of degree `d + 1` in `a`
and of an entry of `P0102.Reembed.pairTuple g γ lam` (the tuple `G = Q + (d + 1) A` of the paper;
the paper has `d` in the place of `d + 1`).

* `P0102.Reembed.frequently_sum_ht_le_secHeight`: for infinitely many `l`,
  `l ^ (d + 1) ∑ ht γ_i ≤ h_p(l)`.

Proof (Steps 5 and 6 of the proof of Lemma 5.7). Let `l` be prime to the number `q` of
`P0102.Reembed.exists_le_finrank_pow_mul`. A word is a family of `l` pairs of an index `i_s` and a
monomial `m_s` of degree `d + 1`; its value is the product of the `g_{i_s}` and of the monomials,
its level the largest index (`P0102.Reembed.wordLevel`).

* For every `t` in `{0, 1} ^ l` the monomial of degree `l` in `p` with the entries
  `lam_{i_s} γ_{i_s} ^ {t_s} g_{i_s} m_s` is the value of the word times
  `∏ lam_{i_s} γ_{i_s} ^ {t_s}` (`P0102.Reembed.tpow_tmul_pairTuple`).
* The family of these scalars, for all `t`, has the height `∑_s ht γ_{i_s}`
  (`P0102.Reembed.height_prod_mul_pow`), which is at least `l ht γ_i` for a word of level `i`.
* The values of the words of level at most `i` span `V_i ^ l * W_{(d + 1) l}`, `V_i` the span of
  the first `i + 1` of the `g`, and this space has dimension at least `(i + 1) l ^ d`
  (`P0102.Reembed.le_finrank_span_word`).

So `P0102.Reembed.exists_linearIndependent_sum_ge` gives independent values of words whose heights
add up to at least `l ^ d * l ∑ ht γ_i`, and `P0102.Reembed.sum_height_le_secHeight` applies
(`P0102.Reembed.mul_sum_ht_le_secHeight`).
-/

@[expose] public noncomputable section

open Filter

universe w

namespace P0102.Reembed

/-! ### Words -/

section Words

variable {e : ℝ} {K : Type w} [Field K] (H : GVFHeight e K)

/-- The family of the scalars of a word has the sum of the heights as its height. -/
theorem height_prod_mul_pow {j l : ℕ} {γ lam : Fin j → K} (hγ : ∀ i, γ i ≠ 0)
    (hlam : ∀ i, lam i ≠ 0) (i : Fin l → Fin j) :
    H.height (fun t : Fin l → Fin 2 => ∏ u, lam (i u) * γ (i u) ^ (t u : ℕ)) =
      ∑ u, H.ht (γ (i u)) := by
  have h1 : ∀ u, (fun t : Fin 2 => lam (i u) * γ (i u) ^ (t : ℕ)) ≠ 0 := fun u h =>
    mul_ne_zero (hlam (i u)) (pow_ne_zero _ (hγ (i u))) (congrFun h 0)
  rw [H.height_pi_prod h1]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [H.height_mul_left (hlam (i u)), H.height_powers (γ (i u)) 1, Nat.cast_one, one_mul]

variable {F : Type*} [Field F] [Algebra K F] {κ : Type*}

/-- The monomials in the new tuple that belong to one word are multiples of its value. -/
theorem tpow_tmul_pairTuple {j l : ℕ} (A : κ → F) (g : Fin j → F) (γ lam : Fin j → K)
    (x : Fin l → Fin j × κ) (t : Fin l → Fin 2) :
    tpow (tmul A (pairTuple g γ lam)) l (fun u => ((x u).2, ((x u).1, t u))) =
      (∏ u, lam (x u).1 * γ (x u).1 ^ (t u : ℕ)) • tpow (tmul g A) l x := by
  simp only [tpow, tmul, pairTuple]
  rw [← Finset.prod_smul]
  exact Finset.prod_congr rfl fun u _ => by rw [mul_smul_comm, mul_comm (A _)]

/-- The level of a word: the largest index that occurs in it. -/
def wordLevel {j l : ℕ} (x : Fin l → Fin j × κ) : ℕ := Finset.univ.sup fun u => ((x u).1 : ℕ)

/-- The values of the words of level at most `i` span a space of dimension at least
`(i + 1) c`, if `dim (V ^ l * W_l) ≥ c dim V` for all `V`. -/
theorem le_finrank_span_word [Finite κ] {j l i c : ℕ} (A : κ → F) {g : Fin j → F}
    (hg : LinearIndependent K g) (hi : i < j)
    (hc : ∀ (V : Submodule K F) [FiniteDimensional K V],
      Module.finrank K V * c ≤ Module.finrank K ↥(V ^ l * W K A l)) :
    (i + 1) * c ≤ Module.finrank K
      (Submodule.span K (tpow (tmul g A) l '' {x : Fin l → Fin j × κ | wordLevel x ≤ i})) := by
  let b : Fin (i + 1) → F := g ∘ Fin.castLE hi
  have hb : LinearIndependent K b := hg.comp _ (Fin.castLE_injective hi)
  have hV : FiniteDimensional K (Submodule.span K (Set.range b)) :=
    FiniteDimensional.span_of_finite K (Set.finite_range b)
  have h1 := hc (Submodule.span K (Set.range b))
  rw [finrank_span_eq_card hb, Fintype.card_fin, ← W_eq_span_range_pow, ← W_tmul_eq_mul] at h1
  refine h1.trans ?_
  have hfin : FiniteDimensional K (Submodule.span K
      (tpow (tmul g A) l '' {x : Fin l → Fin j × κ | wordLevel x ≤ i})) :=
    FiniteDimensional.span_of_finite K (Set.toFinite _)
  refine Submodule.finrank_mono (Submodule.span_mono ?_)
  rintro _ ⟨f, rfl⟩
  refine ⟨fun u => (Fin.castLE hi (f u).1, (f u).2), ?_, rfl⟩
  exact Finset.sup_le fun u _ => Nat.lt_succ_iff.1 (f u).1.2

/-- The bound in one degree `l`: if `dim (V ^ l * W_l) ≥ c dim V` for all `V`, then the arithmetic
Hilbert function of the new tuple in the degree `l` is at least `c l ∑ ht γ_i`. -/
theorem mul_sum_ht_le_secHeight [Finite κ] {j l c : ℕ} (A : κ → F) {g : Fin j → F}
    (hg : LinearIndependent K g) {γ lam : Fin j → K} (hγ : ∀ i, γ i ≠ 0) (hlam : ∀ i, lam i ≠ 0)
    (hanti : Antitone fun i => H.ht (γ i))
    (hc : ∀ (V : Submodule K F) [FiniteDimensional K V],
      Module.finrank K V * c ≤ Module.finrank K ↥(V ^ l * W K A l)) :
    (c : ℝ) * (l * ∑ i, H.ht (γ i)) ≤ secHeight H (tmul A (pairTuple g γ lam)) l := by
  classical
  have : Fintype κ := Fintype.ofFinite κ
  let ω : ℕ → ℝ := fun i => if h : i < j then l * H.ht (γ ⟨i, h⟩) else 0
  have hω0 : ∀ i, 0 ≤ ω i := fun i => by
    by_cases h : i < j
    · simp only [ω, h, dite_true]
      exact mul_nonneg (Nat.cast_nonneg _) (H.ht_nonneg _)
    · simp only [ω, h, dite_false, le_refl]
  have hω : Antitone ω := fun i i' hii' => by
    by_cases h : i' < j
    · have h' : i < j := hii'.trans_lt h
      simp only [ω, h, h', dite_true]
      exact mul_le_mul_of_nonneg_left (hanti (Fin.mk_le_mk.2 hii')) (Nat.cast_nonneg _)
    · exact (by simp only [ω, h, dite_false] : ω i' = 0).le.trans (hω0 i)
  obtain ⟨S, hS, hsum⟩ := exists_linearIndependent_sum_ge (tpow (tmul g A) l) wordLevel hω hω0
    fun i hi => le_finrank_span_word A hg hi hc
  have h1 : ∑ i ∈ Finset.range j, ω i = l * ∑ i, H.ht (γ i) := by
    rw [Finset.sum_range, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [ω, i.2, dite_true, Fin.eta]
  have h2 := sum_height_le_secHeight H (tmul A (pairTuple g γ lam)) l
    (fun (x : S) (t : Fin l → Fin 2) u => ((x.1 u).2, ((x.1 u).1, t u))) hS
    (v := fun x t => ∏ u, lam (x.1 u).1 * γ (x.1 u).1 ^ (t u : ℕ))
    (fun x h => Finset.prod_ne_zero_iff.2
      (fun u _ => mul_ne_zero (hlam (x.1 u).1) (pow_ne_zero _ (hγ _))) (congrFun h 0))
    fun x t => tpow_tmul_pairTuple A g γ lam x.1 t
  rw [← h1]
  refine hsum.trans (le_trans ?_ h2)
  rw [← Finset.sum_coe_sort S]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [height_prod_mul_pow H hγ hlam]
  by_cases h : wordLevel x.1 < j
  · simp only [ω, h, dite_true]
    calc (l : ℝ) * H.ht (γ ⟨wordLevel x.1, h⟩) = ∑ _u : Fin l, H.ht (γ ⟨wordLevel x.1, h⟩) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ u, H.ht (γ (x.1 u).1) := Finset.sum_le_sum fun u _ =>
          hanti (Fin.le_def.2 (Finset.le_sup (f := fun u => ((x.1 u).1 : ℕ)) (Finset.mem_univ u)))
  · simp only [ω, h, dite_false]
    exact Finset.sum_nonneg fun u _ => H.ht_nonneg _

end Words

/-! ### Infinitely many degrees -/

variable {e : ℝ} {K : Type w} [Field K] [IsAlgClosed K] (H : GVFHeight e K) (R : Type w)
  [CommRing R] [IsDomain R] [Algebra K R] [Algebra.FiniteType K R] {ι : Type*} [Finite ι]

/-- The arithmetic Hilbert function of the new tuple is at least `l ^ N` times the sum of the
weights, for infinitely many `l`. -/
theorem frequently_sum_ht_le_secHeight {a : ι → FractionRing R} (ha : IsEmb K a) {j : ℕ}
    {g : Fin j → FractionRing R} (hg : LinearIndependent K g) {γ lam : Fin j → K}
    (hγ : ∀ i, γ i ≠ 0) (hlam : ∀ i, lam i ≠ 0) (hanti : Antitone fun i => H.ht (γ i)) :
    ∃ᶠ l : ℕ in atTop, ∑ i, H.ht (γ i) ≤
      secHeight H (tmul (tpow a (dimF K (FractionRing R) + 1)) (pairTuple g γ lam)) l /
        (l : ℝ) ^ (dimF K (FractionRing R) + 1) := by
  obtain ⟨q, hq, hdim⟩ := exists_le_finrank_pow_mul R ha
  refine Filter.frequently_atTop.2 fun m => ⟨m * q + 1, ?_, ?_⟩
  · exact (Nat.le_mul_of_pos_right m hq).trans (Nat.le_succ _)
  · have h0 : 0 < m * q + 1 := Nat.succ_pos _
    have h1 : (m * q + 1).Coprime q :=
      (Nat.coprime_mul_right_add_left 1 q m).2 (Nat.coprime_one_left q)
    have h2 := mul_sum_ht_le_secHeight H (l := m * q + 1)
      (tpow a (dimF K (FractionRing R) + 1)) hg hγ hlam hanti fun V _ => by
        rw [W_tpow]
        exact hdim _ h0 h1 V
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) h2
    push_cast
    ring

end P0102.Reembed
