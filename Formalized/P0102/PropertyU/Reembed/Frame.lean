module

public import Formalized.P0102.PropertyU.Tuples
public import Formalized.P0102.V4.Easy

/-!
# The monomials of a tuple in a basis of sections

Let `a` be a tuple of elements of an extension `F` of `K`, and `W_n` the span of the monomials
of degree `n` in `a`. The arithmetic Hilbert function `P0102.secHeight H a n` is the Plücker
height of the space of the families `(φ(m))_m`, where `m` runs through the monomials of degree
`n` and `φ` through the linear forms on `W_n`.

* `P0102.Reembed.exists_frame`: there are a matrix `E` with independent columns, whose Plücker
  height is `secHeight H a n`, and a basis `f` of `W_n`, such that the family of the monomials is
  `E f`. Proof: take any basis `f_1, …, f_r` of `W_n`, and let `E` be the matrix of the coordinates
  of the monomials. A linear form `φ` has the values `φ(m) = ∑ j, φ(f_j) E_{mj}`, so the space of
  the families `(φ(m))_m` is contained in the span of the columns of `E`. This space has the same
  dimension `r` as `W_n`, and `E` has `r` columns. So the columns are a basis of it
  (`P0102.Reembed.exists_matrix_of_finrank_span_eq`).
* `P0102.Reembed.height_monVal`: the family of the monomials of degree `n` has the height `n ℓ(a)`.
  Proof: the height of a tuple depends only on the set of its entries, and the products of `n`
  entries of `a` have the height `n ℓ(a)`.
* `P0102.Reembed.secRank_pos`: `W_n ≠ 0` if `a ≠ 0`.
* `P0102.Reembed.mul_mem_W`: `W_m W_n ⊆ W_{m + n}`.
* `P0102.Reembed.below_tpow_of_mem_W`: a tuple of elements of `W_k` is below `a ^ ⊗k`.
* `P0102.Reembed.isEmb_comp_equiv`, `P0102.Reembed.below_comp_equiv`,
  `P0102.Reembed.secHeight_comp_equiv`: the notions do not depend on the names of the indices.
-/

@[expose] public noncomputable section

universe w

namespace P0102.Reembed

/-! ### A finite family in a basis of its span -/

section Span

variable {K F σ : Type*} [Field K] [Field F] [Algebra K F]

/-- A finite family `x` whose span has dimension `r`, written in a basis `f` of its span:
`x = E f`. The columns of `E` are a basis of the space of the families `(φ (x m))_m`, where `φ`
runs through the linear forms. -/
theorem exists_matrix_of_finrank_span_eq [Finite σ] (x : σ → F) {r : ℕ}
    (hr : Module.finrank K (Submodule.span K (Set.range x)) = r) :
    ∃ (E : Matrix σ (Fin r) K) (f : Fin r → F), LinearIndependent K E.col ∧
      Submodule.span K (Set.range E.col) = formValues K x ∧ LinearIndependent K f ∧
      (∀ j, f j ∈ Submodule.span K (Set.range x)) ∧ ∀ m, x m = ∑ j, E m j • f j := by
  have hfin : Module.Finite K (Submodule.span K (Set.range x)) :=
    FiniteDimensional.span_of_finite K (Set.finite_range x)
  let b := Module.finBasisOfFinrankEq K (Submodule.span K (Set.range x)) hr
  let E : Matrix σ (Fin r) K := fun m j => b.repr ⟨x m, Submodule.subset_span ⟨m, rfl⟩⟩ j
  have hx : ∀ m, x m = ∑ j, E m j • (b j : F) := fun m => by
    have h := congrArg (Submodule.subtype _)
      (b.sum_repr ⟨x m, Submodule.subset_span ⟨m, rfl⟩⟩)
    rw [map_sum] at h
    exact h.symm
  -- the values of a linear form are a combination of the columns
  have hle : formValues K x ≤ Submodule.span K (Set.range E.col) := fun c hc => by
    obtain ⟨φ, hφ⟩ := mem_formValues.1 hc
    have h : c = ∑ j, φ (b j) • E.col j := funext fun m => by
      rw [hφ m, hx m, map_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ => by
        rw [map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]; rfl
    rw [h]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  -- both spaces have the dimension `r`
  have hrank : Module.finrank K (formValues K x) = r := (finrank_formValues x).trans hr
  have hcard : Module.finrank K (Submodule.span K (Set.range E.col)) ≤ r :=
    (finrank_range_le_card (R := K) E.col).trans_eq (Fintype.card_fin r)
  have hfin' : Module.Finite K (Submodule.span K (Set.range E.col)) :=
    FiniteDimensional.span_of_finite K (Set.finite_range _)
  have heq := Submodule.eq_of_le_of_finrank_le hle (hcard.trans hrank.ge)
  refine ⟨E, fun j => b j, ?_, heq.symm, ?_, fun j => (b j).2, hx⟩
  · rw [linearIndependent_iff_card_le_finrank_span, Fintype.card_fin, Set.finrank, ← heq, hrank]
  · exact b.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _)

end Span

/-! ### The monomials of degree `n` -/

variable {e : ℝ} {K : Type w} {F : Type*} [Field K] [Field F] [Algebra K F] (H : GVFHeight e K)
  {ι κ : Type*} [Finite ι] [Finite κ]

omit [Finite ι] in
open scoped Pointwise in
/-- The monomials of degree `n`, listed by their exponents, are the products of `n` entries. -/
private theorem range_monVal_zero (a : ι → F) (n : ℕ) :
    (Set.range fun m : Bigraded.Mon ι Empty n 0 => monVal a (Empty.elim : Empty → F) m.1) =
      Set.range (tpow a n) := by
  rw [range_monVal, pow_zero, mul_one, range_tpow_eq_pow]

/-- The monomials of degree `n` in `a`, written in a basis of the space that they span. -/
theorem exists_frame (a : ι → F) (n : ℕ) :
    ∃ (E : Matrix (Bigraded.Mon ι Empty n 0) (Fin (secRank K a n)) K)
      (f : Fin (secRank K a n) → F), LinearIndependent K E.col ∧
      H.plucker E = secHeight H a n ∧ LinearIndependent K f ∧ (∀ j, f j ∈ W K a n) ∧
      ∀ m : Bigraded.Mon ι Empty n 0,
        monVal a (Empty.elim : Empty → F) m.1 = ∑ j, E m j • f j := by
  have hW : Submodule.span K (Set.range fun m : Bigraded.Mon ι Empty n 0 =>
      monVal a (Empty.elim : Empty → F) m.1) = W K a n := by rw [range_monVal_zero, W]
  obtain ⟨E, f, hE, hspan, hf, hfW, hx⟩ := exists_matrix_of_finrank_span_eq (K := K)
    (fun m : Bigraded.Mon ι Empty n 0 => monVal a (Empty.elim : Empty → F) m.1)
    (r := secRank K a n) (by rw [hW, secRank])
  refine ⟨E, f, hE, ?_, hf, fun j => hW ▸ hfW j, hx⟩
  rw [secHeight, GVFHeight.pl, dual_tupleIdeal, ← hspan, H.subHeight_eq_plucker E hE]

/-- The height of a tuple depends only on the set of its entries. -/
private theorem height_eq_of_range_eq {x : ι → K} {y : κ → K} (h : Set.range x = Set.range y) :
    H.height x = H.height y := by
  obtain ⟨g, hg⟩ := Set.range_subset_range_iff_exists_comp.1 h.le
  obtain ⟨g', hg'⟩ := Set.range_subset_range_iff_exists_comp.1 h.ge
  exact le_antisymm (hg ▸ H.height_comp_le g y) (hg' ▸ H.height_comp_le g' x)

/-- The family of the monomials of degree `n` has the height `n ℓ(a)`. -/
theorem height_monVal (ℓ : GVFHeight e F) {a : ι → F} (ha : a ≠ 0) (n : ℕ) :
    ℓ.height (fun m : Bigraded.Mon ι Empty n 0 => monVal a (Empty.elim : Empty → F) m.1) =
      n * ℓ.height a := by
  rw [height_eq_of_range_eq ℓ (range_monVal_zero a n)]
  exact ℓ.height_prod_pi ha n

/-- The span of the monomials of degree `n` is not `0` if an entry of `a` is not `0`. The tuple is
finite: for an infinite family the span can have infinite dimension, and then `secRank` is `0`. -/
theorem secRank_pos {a : ι → F} {i : ι} (hi : a i ≠ 0) (n : ℕ) : 0 < secRank K a n := by
  have hfin : Module.Finite K (W K a n) :=
    FiniteDimensional.span_of_finite K (Set.finite_range _)
  have h : ∏ _j : Fin n, a i ≠ 0 := Finset.prod_ne_zero_iff.2 fun _ _ => hi
  exact Module.finrank_pos_iff_exists_ne_zero.2
    ⟨⟨tpow a n fun _ => i, Submodule.subset_span ⟨_, rfl⟩⟩, fun h' => h (congrArg Subtype.val h')⟩

omit [Finite ι] [Finite κ] in
/-- The product of a section of degree `m` and a section of degree `n` has the degree `m + n`. -/
theorem mul_mem_W {a : ι → F} {m n : ℕ} {x y : F} (hx : x ∈ W K a m) (hy : y ∈ W K a n) :
    x * y ∈ W K a (m + n) := by
  rw [W_eq_span_range_pow] at hx hy ⊢
  rw [pow_add]
  exact Submodule.mul_mem_mul hx hy

omit [Finite ι] [Finite κ] in
/-- A tuple of elements of the span of the monomials of degree `k` is below `a ^ ⊗k`. (This holds
for `k = 0` too.) -/
theorem below_tpow_of_mem_W {a : ι → F} {p : κ → F} {k : ℕ} (_hk : 0 < k)
    (hp : ∀ j, p j ∈ W K a k) : Below K p (tpow a k) := by
  refine ⟨1, one_pos, 1, one_ne_zero, fun j s hs => ?_⟩
  rw [one_pow, one_mul]
  rw [W_eq_span_range_pow] at hs ⊢
  exact pow_le_pow_left (Submodule.span_le.2 (Set.range_subset_iff.2 hp)) _ hs

/-! ### Other names of the indices -/

omit [Finite ι] [Finite κ] in
/-- The property of being an embedding tuple does not depend on the names of the indices. -/
theorem isEmb_comp_equiv {a : ι → F} (ha : IsEmb K a) (σ : κ ≃ ι) : IsEmb K (a ∘ σ) := by
  obtain ⟨⟨i⟩, h0, hadj⟩ := ha
  refine ⟨⟨σ.symm i⟩, fun j => h0 (σ j), ?_⟩
  rw [← hadj]
  congr 1
  ext x
  constructor
  · rintro ⟨i, j, rfl⟩
    exact ⟨σ i, σ j, rfl⟩
  · rintro ⟨i, j, rfl⟩
    exact ⟨σ.symm i, σ.symm j, by simp⟩

omit [Finite ι] [Finite κ] in
/-- The comparison of two metrics does not depend on the names of the indices. -/
theorem below_comp_equiv {μ : Type*} {a : ι → F} {h : μ → F} (hah : Below K a h) (σ : κ ≃ ι) :
    Below K (a ∘ σ) h := by
  obtain ⟨m, hm, f, hf, h'⟩ := hah
  refine ⟨m, hm, f, hf, fun k s hs => h' k s ?_⟩
  rwa [W_eq_span_range_pow, σ.surjective.range_comp, ← W_eq_span_range_pow] at hs

/-- The arithmetic Hilbert function does not depend on the names of the indices. -/
theorem secHeight_comp_equiv (a : ι → F) (σ : κ ≃ ι) (n : ℕ) :
    secHeight H (a ∘ σ) n = secHeight H a n :=
  secHeight_eq_of_range_eq H (σ.surjective.range_comp a) n

end P0102.Reembed
