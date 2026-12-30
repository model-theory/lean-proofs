module

public import Formalized.P0102.PropertyU.Tuples
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Valuation rings with residue field `K`, and the dimension of products

Let `F` be an extension of a field `K`. The dimension count of the re-embedding lemma (Claim 5.10
in the proof of Lemma 5.7 of the paper) uses leading exponents at a smooth point. Here the same
count is made with a valuation ring of `F`.

* `P0102.Reembed.IsFlag K O z q`: the valuation ring `O` of `F` contains `K`, its residue field is
  `K`, the values of `z_1, …, z_d` are independent, and the group that they generate contains the
  `q`-th power of every value.
* `P0102.Reembed.linearIndependent_of_valuation_injective`: elements with different values are
  linearly independent over `K`.
* `P0102.Reembed.exists_basis_valuation_injective`: a subspace of finite dimension has a basis whose
  elements have different values. Proof: as long as the elements `g_1, …, g_n` found so far do not
  span the subspace, take `x` outside of their span. Some element of the class of `x` modulo the
  span has a value different from the values of the `g_i`
  (`P0102.Reembed.exists_valuation_ne`): otherwise take the element of the class with the smallest
  value, and lower its value by a multiple of the `g_i` with the same value.
* `P0102.Reembed.le_finrank_pow_mul`: for a finite tuple `a` with `z_i a_{i₀}` in the span of `a`,
  for `l` prime to `q` and for a subspace `V` of dimension `j`, the space `V ^ l * W_{(d + 1) l}`
  has dimension at least `j l ^ d`. Proof: for a basis `g_1, …, g_j` of `V` with different values
  the elements `g_i ^ l z ^ β a_{i₀} ^ ((d + 1) l)`, with `0 ≤ β_1, …, β_d < l`, have different
  values: if `v(g) ^ l v(z) ^ β = v(g') ^ l v(z) ^ β'`, then `q (β' - β)` is divisible by `l`.
-/

@[expose] public noncomputable section

universe w

namespace P0102.Reembed

variable (K : Type w) {F : Type*} [Field K] [Field F] [Algebra K F]

/-- The valuation ring `O` contains `K` and has the residue field `K`, the values of the `z_i` are
independent, and the group that they generate contains the `q`-th power of every value. -/
def IsFlag (O : ValuationSubring F) {d : ℕ} (z : Fin d → F) (q : ℕ) : Prop :=
  (∀ c : K, algebraMap K F c ∈ O) ∧
  (∀ u ∈ O, ∃ c : K, O.valuation (u - algebraMap K F c) < 1) ∧
  0 < q ∧ (∀ i, z i ≠ 0) ∧
  (∀ x : F, x ≠ 0 → ∃ β : Fin d → ℤ, O.valuation x ^ q = ∏ i, O.valuation (z i) ^ β i) ∧
  ∀ β : Fin d → ℤ, ∏ i, O.valuation (z i) ^ β i = 1 → β = 0

variable {K} {O : ValuationSubring F} {d : ℕ} {z : Fin d → F} {q : ℕ}

/-- The nonzero elements of `K` have the value `1`. -/
theorem IsFlag.isTrivialOn (hO : IsFlag K O z q) : O.valuation.IsTrivialOn K :=
  .of_le_one _ fun c => (O.valuation_le_one_iff _).2 (hO.1 c)

/-- Nonzero elements with different values are linearly independent over `K`: in a linear relation
two terms would have the same value. -/
theorem linearIndependent_of_valuation_injective (hO : IsFlag K O z q) {X : Type*} {g : X → F}
    (hg : ∀ x, g x ≠ 0) (hinj : Function.Injective fun x => O.valuation (g x)) :
    LinearIndependent K g := by
  have := hO.isTrivialOn
  have h1 : ∀ (c : K) (x : X), c ≠ 0 → O.valuation (c • g x) = O.valuation (g x) := fun c x hc => by
    rw [Algebra.smul_def, map_mul, Valuation.IsTrivialOn.eq_one c hc, one_mul]
  rw [linearIndependent_iff']
  intro s c hc k hk
  by_contra hck
  obtain ⟨i, -, j, -, hij, hi, hj, h⟩ :=
    O.valuation.exists_map_eq_of_map_sum_eq_zero (f := fun i => c i • g i) hk
      (by rw [h1 _ _ hck]; simpa using hg k) (by rw [hc, map_zero])
  have hci : c i ≠ 0 := by rintro h0; simp [h0] at hi
  have hcj : c j ≠ 0 := by rintro h0; simp [h0] at hj
  exact hij (hinj ((h1 _ _ hci).symm.trans (h.trans (h1 _ _ hcj))))

/-- For finitely many nonzero elements `g_i` and every `x`, the class of `x` modulo the span of the
`g_i` contains an element whose value is not the value of any `g_i`. Otherwise take an element `y`
of the class with the smallest value; it has the value of some `g_i`, and `y - c g_i` has a smaller
value for the constant `c` with the same residue as `y / g_i`. -/
theorem exists_valuation_ne (hO : IsFlag K O z q) {X : Type*} [Finite X] {g : X → F}
    (hg : ∀ i, g i ≠ 0) (x : F) :
    ∃ y, y - x ∈ Submodule.span K (Set.range g) ∧ ∀ i, O.valuation y ≠ O.valuation (g i) := by
  by_contra! h
  let S : Set X :=
    {i | ∃ y, y - x ∈ Submodule.span K (Set.range g) ∧ O.valuation y = O.valuation (g i)}
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := h x (by simp)
    exact ⟨i, x, by simp, hi⟩
  obtain ⟨i, ⟨y, hy, hyi⟩, hmin⟩ :=
    Set.exists_min_image S (fun i => O.valuation (g i)) S.toFinite hS
  have hi : O.valuation (g i) ≠ 0 := by simpa using hg i
  obtain ⟨c, hc⟩ := hO.2.1 (y / g i) (by
    rw [← O.valuation_le_one_iff, map_div₀, hyi, div_self hi])
  have hlt : O.valuation (y - c • g i) < O.valuation (g i) := by
    have h1 : y - c • g i = (y / g i - algebraMap K F c) * g i := by
      rw [Algebra.smul_def, sub_mul, div_mul_cancel₀ _ (hg i)]
    rw [h1, map_mul]
    exact mul_lt_of_lt_one_left (pos_iff_ne_zero.2 hi) hc
  have hy' : y - c • g i - x ∈ Submodule.span K (Set.range g) := by
    rw [sub_right_comm]
    exact sub_mem hy (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  obtain ⟨i', hi'⟩ := h _ hy'
  exact (hmin i' ⟨_, hy', hi'⟩).not_gt (hi' ▸ hlt)

/-- A subspace `V` of finite dimension contains `n` nonzero elements with different values, for
every `n ≤ dim V`. Induction on `n`: the elements found so far span a smaller space, and
`P0102.Reembed.exists_valuation_ne` applies to an element of `V` outside of it. -/
theorem exists_valuation_injective (hO : IsFlag K O z q) (V : Submodule K F)
    [FiniteDimensional K V] {n : ℕ} (hn : n ≤ Module.finrank K V) :
    ∃ g : Fin n → F, (∀ i, g i ∈ V) ∧ (∀ i, g i ≠ 0) ∧
      Function.Injective fun i => O.valuation (g i) := by
  induction n with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨g, hV, h0, hinj⟩ := ih (Nat.le_of_succ_le hn)
    have hlt : Submodule.span K (Set.range g) < V :=
      Submodule.lt_of_le_of_finrank_lt_finrank
        (Submodule.span_le.2 (Set.range_subset_iff.2 hV))
        ((finrank_range_le_card g).trans_lt (by simpa using hn))
    obtain ⟨x, hxV, hx⟩ := exists_mem_notMem_of_lt hlt
    obtain ⟨y, hy, hv⟩ := exists_valuation_ne hO h0 x
    have hyV : y ∈ V := by simpa using V.add_mem (hlt.le hy) hxV
    have hy0 : y ≠ 0 := by
      rintro rfl
      exact hx (by simpa using hy)
    refine ⟨Fin.cons y g, fun i => ?_, fun i => ?_, ?_⟩
    · exact Fin.cases hyV hV i
    · exact Fin.cases hy0 h0 i
    · have h1 : (fun i => O.valuation ((Fin.cons y g : Fin (n + 1) → F) i)) =
          Fin.cons (O.valuation y) fun i => O.valuation (g i) :=
        funext (Fin.cases rfl fun _ => rfl)
      rw [h1, Fin.cons_injective_iff]
      exact ⟨by rintro ⟨i, hi⟩; exact hv i hi.symm, hinj⟩

/-- A subspace of finite dimension has a basis whose elements have different values. (The elements
are independent by `P0102.Reembed.linearIndependent_of_valuation_injective`.) -/
theorem exists_basis_valuation_injective (hO : IsFlag K O z q) (V : Submodule K F)
    [FiniteDimensional K V] :
    ∃ g : Fin (Module.finrank K V) → F, (∀ i, g i ∈ V) ∧ (∀ i, g i ≠ 0) ∧
      Function.Injective fun i => O.valuation (g i) :=
  exists_valuation_injective hO V le_rfl

/-- Let `l` be prime to `q`. The value of `x ^ l z ^ β` with `0 ≤ β_1, …, β_d < l` determines `β`
and the value of `x`. Proof: let `v(x / y) ^ q = v(z) ^ γ`. If `x ^ l z ^ β` and `y ^ l z ^ β'` have
the same value, then `l γ = q (β' - β)`, so `l` divides `β' - β`, and `β = β'`. -/
theorem valuation_eq_and_eq_of_pow_mul_prod_eq (hO : IsFlag K O z q) {l : ℕ} (hl0 : 0 < l)
    (hl : l.Coprime q) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) {β β' : Fin d → Fin l}
    (h : O.valuation (x ^ l * ∏ k, z k ^ (β k : ℕ)) =
      O.valuation (y ^ l * ∏ k, z k ^ (β' k : ℕ))) :
    O.valuation x = O.valuation y ∧ β = β' := by
  have hz : ∀ k, O.valuation (z k) ≠ 0 := fun k => by simpa using hO.2.2.2.1 k
  have hvx : O.valuation x ≠ 0 := by simpa using hx
  have hvy : O.valuation y ≠ 0 := by simpa using hy
  obtain ⟨γ, hγ⟩ := hO.2.2.2.2.1 (x / y) (div_ne_zero hx hy)
  have h1 : O.valuation (x / y) ^ l = ∏ k, O.valuation (z k) ^ ((β' k : ℤ) - β k) := by
    simp only [map_mul, map_pow, map_prod] at h
    simp only [zpow_sub₀ (hz _), zpow_natCast, Finset.prod_div_distrib]
    rw [map_div₀, div_pow, div_eq_div_iff (pow_ne_zero _ hvy)
      (Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (hz k)), h, mul_comm]
  have h2 : ∀ δ : Fin d → ℤ, O.valuation (x / y) ^ l = ∏ k, O.valuation (z k) ^ δ k →
      ∀ k, (l : ℤ) * γ k = q * δ k := fun δ h1 k => by
    have h5 : (∏ k, O.valuation (z k) ^ γ k) ^ l = (∏ k, O.valuation (z k) ^ δ k) ^ q := by
      rw [← hγ, ← h1, ← pow_mul, ← pow_mul, mul_comm]
    refine sub_eq_zero.1 (congrFun (hO.2.2.2.2.2 (fun k => l * γ k - q * δ k) ?_) k)
    simp only [zpow_sub₀ (hz _), zpow_mul', zpow_natCast, Finset.prod_div_distrib,
      Finset.prod_pow]
    rw [h5, div_self]
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun k _ => zpow_ne_zero _ (hz k))
  have h3 : ∀ k, (β k : ℕ) = β' k := fun k => by
    have h5 : (l : ℤ) ∣ (β' k : ℤ) - β k :=
      (Nat.isCoprime_iff_coprime.2 hl).dvd_of_dvd_mul_left ⟨γ k, (h2 _ h1 k).symm⟩
    have h6 := Int.eq_zero_of_abs_lt_dvd h5 (by rw [abs_lt]; omega)
    omega
  have h4 : β = β' := funext fun k => Fin.ext (h3 k)
  subst h4
  refine ⟨?_, rfl⟩
  simp only [sub_self, zpow_zero, Finset.prod_const_one] at h1
  rwa [pow_eq_one_iff_of_nonneg zero_le hl0.ne', map_div₀, div_eq_one_iff_eq hvy] at h1

/-- If `z_i a_{i₀}` is in the span of the entries of `a`, and `β_1, …, β_d ≤ l`, then
`z ^ β a_{i₀} ^ ((d + 1) l)` is in the space of the monomials of degree `(d + 1) l`: it is the
product of the `d` elements `(z_i a_{i₀}) ^ β_i a_{i₀} ^ (l - β_i)` and of `a_{i₀} ^ l`. -/
theorem prod_pow_mul_pow_mem_W {ι : Type*} {a : ι → F} {i₀ : ι}
    (hz : ∀ i, z i * a i₀ ∈ W K a 1) {l : ℕ} {β : Fin d → ℕ} (hβ : ∀ i, β i ≤ l) :
    (∏ i, z i ^ β i) * a i₀ ^ ((d + 1) * l) ∈ W K a ((d + 1) * l) := by
  simp only [W_eq_span_range_pow, pow_one] at hz ⊢
  have ha : a i₀ ∈ Submodule.span K (Set.range a) := Submodule.subset_span ⟨i₀, rfl⟩
  have h1 : ∀ i, z i ^ β i * a i₀ ^ l ∈ Submodule.span K (Set.range a) ^ l := fun i => by
    have h := Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (hz i) (β i))
      (Submodule.pow_mem_pow _ ha (l - β i))
    rwa [← pow_add, Nat.add_sub_cancel' (hβ i), mul_pow, mul_assoc, ← pow_add,
      Nat.add_sub_cancel' (hβ i)] at h
  have h2 := SetLike.prod_mem_graded (F := Finset.univ)
    (fun n : ℕ => Submodule.span K (Set.range a) ^ n) (fun _ : Fin d => l) _ fun i _ => h1 i
  have h3 := Submodule.mul_mem_mul h2 (Submodule.pow_mem_pow _ ha l)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Finset.prod_mul_distrib, Finset.prod_const] at h3
  rwa [← pow_add, mul_assoc, ← pow_mul, ← pow_add, mul_comm l d, ← Nat.succ_mul] at h3

/-- The independent elements of the dimension count: for a basis `g_1, …, g_j` of `V` with
different values, the elements `g_i ^ l z ^ β a_{i₀} ^ ((d + 1) l)`, `0 ≤ β_1, …, β_d < l`. The
tuple `a` may be infinite here. -/
theorem exists_linearIndependent_pow_mul (hO : IsFlag K O z q) {ι : Type*} {a : ι → F} {i₀ : ι}
    (h0 : a i₀ ≠ 0) (hz : ∀ i, z i * a i₀ ∈ W K a 1) {l : ℕ} (hl0 : 0 < l) (hl : l.Coprime q)
    (V : Submodule K F) [FiniteDimensional K V] :
    ∃ x : Fin (Module.finrank K V) × (Fin d → Fin l) → ↥(V ^ l * W K a ((d + 1) * l)),
      LinearIndependent K x := by
  obtain ⟨g, hgV, hg0, hinj⟩ := exists_basis_valuation_injective hO V
  have hz0 : ∀ β : Fin d → Fin l, ∏ i, z i ^ (β i : ℕ) ≠ 0 := fun β =>
    Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hO.2.2.2.1 i)
  let x : Fin (Module.finrank K V) × (Fin d → Fin l) → F := fun p =>
    g p.1 ^ l * ((∏ i, z i ^ (p.2 i : ℕ)) * a i₀ ^ ((d + 1) * l))
  have hx : ∀ p, x p ∈ V ^ l * W K a ((d + 1) * l) := fun p =>
    Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (hgV p.1) l)
      (prod_pow_mul_pow_mem_W hz fun i => (p.2 i).2.le)
  have h1 : LinearIndependent K x := by
    refine linearIndependent_of_valuation_injective hO
      (fun p => mul_ne_zero (pow_ne_zero _ (hg0 _)) (mul_ne_zero (hz0 _) (pow_ne_zero _ h0))) ?_
    intro p p' h
    simp only [x, ← mul_assoc] at h
    rw [map_mul, map_mul _ _ (a i₀ ^ _)] at h
    obtain ⟨h2, h3⟩ := valuation_eq_and_eq_of_pow_mul_prod_eq hO hl0 hl (hg0 p.1) (hg0 p'.1)
      (mul_right_cancel₀ (by simpa using pow_ne_zero _ h0) h)
    exact Prod.ext (hinj h2) h3
  exact ⟨fun p => ⟨x p, hx p⟩, .of_comp (V ^ l * W K a ((d + 1) * l)).subtype h1⟩

/-- The dimension count: `dim (V ^ l * W_{(d + 1) l}) ≥ l ^ d dim V`. The tuple `a` is finite, so
that the space on the right has a finite dimension: `Module.finrank` is `0` for a space of infinite
dimension, and the inequality fails for `a_n = t ^ n`, `n ∈ ℕ`, in the field `K(t)`. -/
theorem le_finrank_pow_mul (hO : IsFlag K O z q) {ι : Type*} [Finite ι] {a : ι → F} {i₀ : ι}
    (h0 : a i₀ ≠ 0) (hz : ∀ i, z i * a i₀ ∈ W K a 1) {l : ℕ} (hl0 : 0 < l) (hl : l.Coprime q)
    (V : Submodule K F) [FiniteDimensional K V] :
    Module.finrank K V * l ^ d ≤ Module.finrank K ↥(V ^ l * W K a ((d + 1) * l)) := by
  have h1 : (V ^ l * W K a ((d + 1) * l)).FG :=
    ((Module.Finite.iff_fg.1 inferInstance).pow l).mul
      (Submodule.fg_span (Set.finite_range _))
  have : Module.Finite K ↥(V ^ l * W K a ((d + 1) * l)) := Module.Finite.iff_fg.2 h1
  obtain ⟨x, hx⟩ := exists_linearIndependent_pow_mul hO h0 hz hl0 hl V
  simpa using hx.fintype_card_le_finrank

end P0102.Reembed
