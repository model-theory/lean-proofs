module

public import Formalized.P0128.LimitsGeneric
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.Data.Finsupp.Encodable
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# P0128: the construction of generic alternating maps, and maps with one long relation

Let `V` be the vector space over the finite field `K` with the basis `e₀, e₁, …`, and let `U_n` be
the span of the first `n` elements of the basis (`P0128.initialSpace`). Let `δ₀, δ₁, …` be arbitrary
alternating maps `V^r → W`. Then there is an alternating map `C : V^(r+1) → W` with
`C(e_n, v₁, …, v_r) = δ_n(v₁, …, v_r)` for all `n` and all `vᵢ` in `U_n`
(`P0128.assemble`, `P0128.assemble_single`). For the proof let `π_n` be the projection of `V` onto
`U_n`, and let `F(x) = ∑ₙ xₙ (δ_n ∘ π_n)`, where `xₙ` are the coordinates of `x`. Then
`C(v₀, …, v_r) = ∑ᵢ (-1)ⁱ F(vᵢ)(v₀, …, v_r without vᵢ)` is such a map.

So one can choose the maps `C(e_n, ·)` one after the other. In the paper the space is the union of a
chain of finite spaces. Here the space is given from the beginning, and all requirements on `C` are
listed in advance: if `W` is countable, then there are only countably many alternating maps
`A^r → W` on finite subspaces `A` of `V`.

* `P0128.exists_isGenericMap`: for every `r` and every countable `W` there is a generic alternating
  map `V^(r+1) → W`.
* `P0128.exists_genericUpTo_not_isGenericMap`: if `r ≥ 2`, and if `W ≠ 0` is countable, then for
  every `d` there is an alternating map `V^(r+1) → W` with `(G_d)` that is not generic
  (Proposition 7.3). It has the relation `C(x, ξ) = 0` for all `x`, where `ξ` is a sum of more than
  `d / r` products `e_{j1} ∧ … ∧ e_{jr}` of different elements of the basis.
-/

@[expose] public noncomputable section

namespace P0128

open Module

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W] {r : ℕ}

/-! ### Alternating maps with given values at the elements of a basis -/

variable (K) in
/-- The span `U_n` of the first `n` elements of the basis: the vectors whose coordinates with the
numbers `n, n + 1, …` are zero. -/
def initialSpace (n : ℕ) : Submodule K (ℕ →₀ K) := Finsupp.supported K K (Set.Iio n)

theorem mem_initialSpace {n : ℕ} {v : ℕ →₀ K} : v ∈ initialSpace K n ↔ ∀ m, n ≤ m → v m = 0 := by
  simp [initialSpace, Finsupp.mem_supported']

theorem initialSpace_mono {m n : ℕ} (h : m ≤ n) : initialSpace K m ≤ initialSpace K n :=
  Finsupp.supported_mono (Set.Iio_subset_Iio h)

theorem single_mem_initialSpace {m n : ℕ} (h : m < n) (c : K) :
    Finsupp.single m c ∈ initialSpace K n :=
  Finsupp.single_mem_supported K c h

variable (K) in
/-- The first `n` coordinates of a vector. -/
def coords (n : ℕ) : (ℕ →₀ K) →ₗ[K] Fin n → K :=
  LinearMap.pi fun i => FunLike.evalLinearMap K (ℕ →₀ K) (i : ℕ)

/-- A vector in `U_n` is determined by its first `n` coordinates. -/
theorem eq_zero_of_coords_eq_zero {n : ℕ} {v : ℕ →₀ K} (hv : v ∈ initialSpace K n)
    (h : coords K n v = 0) : v = 0 := by
  ext m
  by_cases hm : m < n
  · exact congrFun h ⟨m, hm⟩
  · exact mem_initialSpace.1 hv m (not_lt.1 hm)

instance finite_initialSpace [Finite K] (n : ℕ) : Finite (initialSpace K n) :=
  Finite.of_injective (coords K n ∘ₗ (initialSpace K n).subtype)
    ((injective_iff_map_eq_zero _).2 fun v hv => Subtype.ext (eq_zero_of_coords_eq_zero v.2 hv))

/-- Every finite subspace is contained in one of the spaces `U_n`. -/
theorem exists_le_initialSpace (A : Submodule K (ℕ →₀ K)) [Finite A] :
    ∃ n, A ≤ initialSpace K n := by
  choose f hf using fun a : A => (a : ℕ →₀ K).support.bddAbove
  obtain ⟨n, hn⟩ := (Set.finite_range f).bddAbove
  refine ⟨n + 1, fun a ha => mem_initialSpace.2 fun m hm => ?_⟩
  by_contra h
  have h₁ := hf ⟨a, ha⟩ (Finsupp.mem_support_iff.2 h)
  have h₂ := hn ⟨⟨a, ha⟩, rfl⟩
  omega

variable (K) in
/-- The projection `π_n` of the whole space onto `U_n`. -/
def trunc (n : ℕ) : (ℕ →₀ K) →ₗ[K] (ℕ →₀ K) :=
  (initialSpace K n).subtype ∘ₗ Finsupp.restrictDom K K (Set.Iio n)

theorem trunc_apply (n : ℕ) (v : ℕ →₀ K) (m : ℕ) : trunc K n v m = if m < n then v m else 0 := by
  simp [trunc, initialSpace, Finsupp.filter_apply]

theorem trunc_of_mem {n : ℕ} {v : ℕ →₀ K} (hv : v ∈ initialSpace K n) : trunc K n v = v := by
  ext m
  rw [trunc_apply]
  split_ifs with h
  · rfl
  · exact (mem_initialSpace.1 hv m (not_lt.1 h)).symm

theorem trunc_single {m n : ℕ} (h : n ≤ m) (c : K) : trunc K n (Finsupp.single m c) = 0 := by
  ext l
  rw [trunc_apply, zero_apply]
  split_ifs with hl
  · exact Finsupp.single_eq_of_ne (by omega)
  · rfl

/-- The alternating map that is put together from the alternating maps `δ₀, δ₁, …`. With
`F(x) = ∑ₙ xₙ (δ_n ∘ π_n)` it is `(v₀, …, v_r) ↦ ∑ᵢ (-1)ⁱ F(vᵢ)(v₀, …, v_r without vᵢ)`. -/
def assemble (δ : ℕ → (ℕ →₀ K) [⋀^Fin r]→ₗ[K] W) : (ℕ →₀ K) [⋀^Fin (r + 1)]→ₗ[K] W :=
  AlternatingMap.alternatizeUncurryFin
    (Finsupp.linearCombination K fun n => (δ n).compLinearMap (trunc K n))

private theorem linearCombination_eq_zero {δ : ℕ → (ℕ →₀ K) [⋀^Fin r]→ₗ[K] W} {n : ℕ} {y : ℕ →₀ K}
    (hy : y ∈ initialSpace K n) {u : Fin r → ℕ →₀ K}
    (h : ∀ m < n, δ m (fun i => trunc K m (u i)) = 0) :
    Finsupp.linearCombination K (fun n => (δ n).compLinearMap (trunc K n)) y u = 0 := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum, sum_apply]
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [smul_apply, AlternatingMap.compLinearMap_apply, h m (hy hm), smul_zero]

/-- **The values are the given ones**: `C(e_n, v₁, …, v_r) = δ_n(v₁, …, v_r)` for all `vᵢ` in the
span of `e₀, …, e_{n-1}`. -/
theorem assemble_single (δ : ℕ → (ℕ →₀ K) [⋀^Fin r]→ₗ[K] W) {n : ℕ} {v : Fin r → ℕ →₀ K}
    (hv : ∀ i, v i ∈ initialSpace K n) :
    assemble δ (Fin.cons (Finsupp.single n 1) v) = δ n v := by
  rw [assemble, AlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_succ,
    Finset.sum_eq_zero, add_zero]
  · simp [trunc_of_mem (hv _)]
  · intro i _
    -- the vector `e_n` is an argument of a map that depends only on coordinates below `n`
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by have := i.pos; omega⟩
    rw [Fin.cons_succ, linearCombination_eq_zero (hv i), smul_zero]
    intro m hm
    exact AlternatingMap.map_coord_zero _ 0 (trunc_single hm.le 1)

/-- If `δ_m = 0` for `m < n`, then the map is zero on `U_n`. -/
theorem assemble_eq_zero {δ : ℕ → (ℕ →₀ K) [⋀^Fin r]→ₗ[K] W} {n : ℕ} (hδ : ∀ m < n, δ m = 0)
    {v : Fin (r + 1) → ℕ →₀ K} (hv : ∀ i, v i ∈ initialSpace K n) : assemble δ v = 0 := by
  rw [assemble, AlternatingMap.alternatizeUncurryFin_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [linearCombination_eq_zero (hv i), smul_zero]
  intro m hm
  rw [hδ m hm, zero_apply]

/-! ### Maps that depend on finitely many coordinates -/

variable (K W r) in
/-- The alternating maps `V^r → W` that depend only on finitely many coordinates of the
arguments. -/
def finitaryMaps : Set ((ℕ →₀ K) [⋀^Fin r]→ₗ[K] W) :=
  ⋃ n : ℕ, Set.range fun η : (Fin n → K) [⋀^Fin r]→ₗ[K] W =>
    η.compLinearMap (coords K n)

theorem zero_mem_finitaryMaps : (0 : (ℕ →₀ K) [⋀^Fin r]→ₗ[K] W) ∈ finitaryMaps K W r :=
  Set.mem_iUnion.2 ⟨0, 0, rfl⟩

/-- There are only countably many of them. -/
theorem countable_finitaryMaps [Finite K] [Countable W] : (finitaryMaps K W r).Countable :=
  Set.countable_iUnion fun n => by
    have : Countable ((Fin n → K) [⋀^Fin r]→ₗ[K] W) := DFunLike.coe_injective.countable
    exact Set.countable_range _

/-- Every alternating map `A^r → W` on a finite subspace `A` is the restriction of one of them. -/
theorem exists_mem_finitaryMaps (A : Submodule K (ℕ →₀ K)) [Finite A] (δ : A [⋀^Fin r]→ₗ[K] W) :
    ∃ δ' ∈ finitaryMaps K W r, ∀ a : Fin r → A, δ' (fun i => (a i : ℕ →₀ K)) = δ a := by
  obtain ⟨n, hn⟩ := exists_le_initialSpace A
  obtain ⟨g, hg⟩ := (coords K n ∘ₗ A.subtype).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun a ha => Subtype.ext (eq_zero_of_coords_eq_zero (hn a.2) ha))
  refine ⟨(δ.compLinearMap g).compLinearMap (coords K n), Set.mem_iUnion.2 ⟨n, _, rfl⟩,
    fun a => ?_⟩
  exact congrArg δ (funext fun i => LinearMap.congr_fun hg (a i))

/-- **The construction.** Let `Δ` be a countable set of alternating maps `V^r → W` that contains
`0`, and let `N` be a number. There is an alternating map `C : V^(r+1) → W` such that for every `δ`
in `Δ` and every `n` some `C(x, ·)` agrees with `δ` on `U_n`, and such that all `C(x, ·)` agree on
`U_N` with linear combinations of maps in `Δ`. -/
theorem exists_dense {Δ : Set ((ℕ →₀ K) [⋀^Fin r]→ₗ[K] W)} (hΔ : Δ.Countable) (h0 : 0 ∈ Δ)
    (N : ℕ) : ∃ C : (ℕ →₀ K) [⋀^Fin (r + 1)]→ₗ[K] W,
      (∀ δ ∈ Δ, ∀ n, ∃ x, ∀ v : Fin r → ℕ →₀ K, (∀ i, v i ∈ initialSpace K n) →
        C (Fin.cons x v) = δ v) ∧
      ∀ x, ∃ η ∈ Submodule.span K Δ, ∀ v : Fin r → ℕ →₀ K, (∀ i, v i ∈ initialSpace K N) →
        C (Fin.cons x v) = η v := by
  -- a list in which every member of `Δ` occurs infinitely often
  obtain ⟨f, rfl⟩ := hΔ.exists_eq_range ⟨0, h0⟩
  let δ : ℕ → (ℕ →₀ K) [⋀^Fin r]→ₗ[K] W := fun n => if n < N then 0 else f n.unpair.1
  have hδ : ∀ n, δ n ∈ Set.range f := fun n => by
    by_cases hn : n < N
    · simpa [δ, hn] using h0
    · simp [δ, hn]
  refine ⟨assemble δ, ?_, fun x => ⟨Finsupp.linearCombination K δ x, ?_, fun v hv => ?_⟩⟩
  · rintro _ ⟨j, rfl⟩ n
    have hm : max n N ≤ Nat.pair j (max n N) := Nat.right_le_pair _ _
    refine ⟨Finsupp.single (Nat.pair j (max n N)) 1, fun v hv => ?_⟩
    rw [assemble_single δ fun i => initialSpace_mono ((le_max_left _ _).trans hm) (hv i)]
    have : ¬ Nat.pair j (max n N) < N := not_lt.2 ((le_max_right _ _).trans hm)
    simp [δ, this]
  · rw [Finsupp.linearCombination_apply]
    exact Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _ (Submodule.subset_span (hδ n))
  · induction x using Finsupp.induction_linear with
    | zero => exact (AlternatingMap.map_coord_zero _ 0 rfl).trans (by simp)
    | add x y hx hy =>
      refine ((assemble δ).toMultilinearMap.cons_add v x y).trans ?_
      rw [map_add, add_apply]
      exact congrArg₂ _ hx hy
    | single n c =>
      have h₁ : (Finsupp.single n c : ℕ →₀ K) = c • Finsupp.single n 1 := by simp
      rw [h₁]
      refine ((assemble δ).toMultilinearMap.cons_smul v c _).trans ?_
      rw [map_smul, smul_apply, Finsupp.linearCombination_single, one_smul]
      refine congrArg _ ?_
      by_cases hn : n < N
      · have : δ n = 0 := by simp [δ, hn]
        rw [this, zero_apply]
        exact assemble_eq_zero (n := N) (fun m hm => by simp [δ, hm])
          (Fin.cases (single_mem_initialSpace hn 1) hv)
      · exact assemble_single δ fun i => initialSpace_mono (not_lt.1 hn) (hv i)

/-- **Generic maps exist**, for every number of variables and for every countable target. -/
theorem exists_isGenericMap [Finite K] [Countable W] (r : ℕ) :
    ∃ C : (ℕ →₀ K) [⋀^Fin (r + 1)]→ₗ[K] W, IsGenericMap C := by
  obtain ⟨C, hC, -⟩ := exists_dense (countable_finitaryMaps (K := K) (W := W) (r := r))
    zero_mem_finitaryMaps 0
  refine ⟨C, inferInstance, fun A hA δ => ?_⟩
  obtain ⟨δ', hδ', h⟩ := exists_mem_finitaryMaps A δ
  obtain ⟨n, hn⟩ := exists_le_initialSpace A
  obtain ⟨x, hx⟩ := hC δ' hδ' n
  exact ⟨x, fun a => (hx _ fun i => hn (a i).2).trans (h a)⟩

/-! ### One long relation -/

section Relation

variable {q : ℕ}

/-- The first `q r` numbers, in `q` blocks of `r` numbers: this is the number with the index `t` in
the block with the index `j`. -/
def blockIndex (j : Fin q) (t : Fin r) : ℕ := (finProdFinEquiv (j, t) : Fin (q * r))

theorem blockIndex_injective : Function.Injective fun p : Fin q × Fin r => blockIndex p.1 p.2 :=
  Fin.val_injective.comp finProdFinEquiv.injective

theorem blockIndex_eq_iff {j j' : Fin q} {t t' : Fin r} :
    blockIndex j t = blockIndex j' t' ↔ j = j' ∧ t = t' :=
  (blockIndex_injective.eq_iff (a := (j, t)) (b := (j', t'))).trans Prod.ext_iff

variable (K r) in
/-- The elements `e_{j1}, …, e_{jr}` of the basis in the block with the index `j`. -/
def block (j : Fin q) (t : Fin r) : ℕ →₀ K := Finsupp.single (blockIndex j t) 1

theorem block_mem (j : Fin q) (t : Fin r) : block K r j t ∈ initialSpace K (q * r) :=
  single_mem_initialSpace (finProdFinEquiv (j, t)).2 1

theorem block_apply (j j' : Fin q) (t t' : Fin r) :
    block K r j t (blockIndex j' t') = if j' = j ∧ t' = t then 1 else 0 := by
  simp only [block, Finsupp.single_apply, blockIndex_eq_iff, eq_comm]

theorem linearIndependent_block :
    LinearIndependent K fun p : Fin q × Fin r => block K r p.1 p.2 :=
  (Finsupp.basisSingleOne (R := K) (ι := ℕ)).linearIndependent.comp _ blockIndex_injective

/-- **A small subspace does not see the relation.** Let `ξ = ∑ⱼ e_{j1} ∧ … ∧ e_{jr}` be the sum over
the `q` blocks. If `r ≥ 2` and if the dimension of `A` is less than `q r`, then there is an
alternating map `δ : V^r → K` that is zero on `A`, and that has the value `1` at `ξ`.

There is a vector `e_{jt}` that does not belong to `A`. The map `δ` is the determinant of the
coordinate functionals for the vectors `e_{js}` with `s ≠ t`, and of a functional that is zero on
`A` and has the value `1` at `e_{jt}`. At the other blocks the coordinate functionals are zero, and
because of `r ≥ 2` there is at least one of them. -/
theorem exists_vanishing (hr : 2 ≤ r) (A : Submodule K (ℕ →₀ K)) [FiniteDimensional K A]
    (hA : finrank K A < q * r) :
    ∃ δ : (ℕ →₀ K) [⋀^Fin r]→ₗ[K] K, (∀ a : Fin r → ℕ →₀ K, (∀ i, a i ∈ A) → δ a = 0) ∧
      ∑ j : Fin q, δ (block K r j) = 1 := by
  classical
  obtain ⟨j₀, t₀, h₀⟩ : ∃ (j : Fin q) (t : Fin r), block K r j t ∉ A := by
    by_contra! h
    have h₁ : LinearIndependent K fun p : Fin q × Fin r => (⟨block K r p.1 p.2, h p.1 p.2⟩ : A) :=
      .of_comp A.subtype linearIndependent_block
    have h₂ := h₁.fintype_card_le_finrank
    simp at h₂
    omega
  obtain ⟨f, hf, hfA⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h₀ inferInstance
  let g : (ℕ →₀ K) →ₗ[K] K := (f (block K r j₀ t₀))⁻¹ • f
  have hg : g (block K r j₀ t₀) = 1 := by simp [g, hf]
  have hgA : ∀ a ∈ A, g a = 0 := fun a ha => by
    have : f a ∈ A.map f := ⟨a, ha, rfl⟩
    rw [hfA, Submodule.mem_bot] at this
    simp [g, this]
  let G : (ℕ →₀ K) →ₗ[K] Fin r → K := LinearMap.pi fun s =>
    if s = t₀ then g else FunLike.evalLinearMap K (ℕ →₀ K) (blockIndex j₀ s)
  have hG (v : ℕ →₀ K) (s : Fin r) :
      G v s = if s = t₀ then g v else v (blockIndex j₀ s) := by
    simp only [G, LinearMap.pi_apply]
    split_ifs <;> rfl
  have hdet (v : Fin r → ℕ →₀ K) : (Matrix.detRowAlternating : (Fin r → K) [⋀^Fin r]→ₗ[K] K)
      (fun i => G (v i)) = Matrix.det (Matrix.of fun i s => G (v i) s) := rfl
  refine ⟨(Matrix.detRowAlternating : (Fin r → K) [⋀^Fin r]→ₗ[K] K).compLinearMap G,
    fun a ha => ?_, ?_⟩
  · rw [AlternatingMap.compLinearMap_apply, hdet]
    exact Matrix.det_eq_zero_of_column_eq_zero t₀ fun i => by simp [hG, hgA _ (ha i)]
  · rw [Finset.sum_eq_single j₀]
    · rw [AlternatingMap.compLinearMap_apply, hdet]
      have : (Matrix.of fun i s => G (block K r j₀ i) s) =
          (1 : Matrix (Fin r) (Fin r) K).updateCol t₀ fun i => g (block K r j₀ i) := by
        ext i s
        rw [Matrix.of_apply, hG, Matrix.updateCol_apply]
        simp [block_apply, Matrix.one_apply, eq_comm]
      rw [this, ← Matrix.cramer_apply, Matrix.cramer_one]
      exact hg
    · intro j _ hj
      rw [AlternatingMap.compLinearMap_apply, hdet]
      have : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.2 hr
      obtain ⟨s, hs⟩ := exists_ne t₀
      exact Matrix.det_eq_zero_of_column_eq_zero s fun i => by
        simp [hG, hs, block_apply, hj.symm]
    · simp

/-- The sum of the values of an alternating map at the `q` blocks. -/
def blockSum (q : ℕ) : ((ℕ →₀ K) [⋀^Fin r]→ₗ[K] W) →ₗ[K] W where
  toFun δ := ∑ j : Fin q, δ (block K r j)
  map_add' δ δ' := by simp [Finset.sum_add_distrib]
  map_smul' c δ := by simp [Finset.smul_sum]

theorem blockSum_apply (δ : (ℕ →₀ K) [⋀^Fin r]→ₗ[K] W) :
    blockSum q δ = ∑ j : Fin q, δ (block K r j) :=
  rfl

theorem blockSum_smul (θ : (ℕ →₀ K) [⋀^Fin r]→ₗ[K] K) (w : W) :
    blockSum q ((LinearMap.toSpanSingleton K W w).compAlternatingMap θ) =
      (∑ j : Fin q, θ (block K r j)) • w := by
  simp [blockSum_apply, Finset.sum_smul]

/-- **Maps with one long relation** (Proposition 7.3). If `r ≥ 2`, and if `W ≠ 0` is countable, then
for every `d` there is an alternating map `C : V^(r+1) → W` on an infinite space `V` that satisfies
`(G_d)`, but is not generic. -/
theorem exists_genericUpTo_not_isGenericMap [Finite K] [Countable W] [Nontrivial W] (hr : 2 ≤ r)
    (d : ℕ) : ∃ C : (ℕ →₀ K) [⋀^Fin (r + 1)]→ₗ[K] W, GenericUpTo C d ∧ ¬ IsGenericMap C := by
  have hq : d < (d + 1) * r := by nlinarith
  let L : ((ℕ →₀ K) [⋀^Fin r]→ₗ[K] W) →ₗ[K] W := blockSum (d + 1)
  let N := (d + 1) * r
  -- if two maps agree on `U_N`, then they have the same value of `L`
  have hL {δ δ' : (ℕ →₀ K) [⋀^Fin r]→ₗ[K] W} (h : ∀ v : Fin r → ℕ →₀ K,
      (∀ i, v i ∈ initialSpace K N) → δ v = δ' v) : L δ = L δ' := by
    simp only [L, blockSum_apply]
    exact Finset.sum_congr rfl fun j _ => h _ (block_mem j)
  obtain ⟨C, hC, hC'⟩ := exists_dense (Δ := {δ ∈ finitaryMaps K W r | L δ = 0})
    (countable_finitaryMaps.mono (Set.sep_subset _ _)) ⟨zero_mem_finitaryMaps, map_zero L⟩ N
  refine ⟨C, fun A hA hd δ => ?_, fun h => ?_⟩
  · -- extend `δ` to the whole space, and correct the value of `L`
    have : FiniteDimensional K A := Module.Finite.of_finite
    obtain ⟨δ₁, -, h₁⟩ := exists_mem_finitaryMaps A δ
    obtain ⟨θ, hθ, hθ'⟩ := exists_vanishing (q := d + 1) hr A (hd.trans_lt hq)
    let δ₂ := δ₁ - (LinearMap.toSpanSingleton K W (L δ₁)).compAlternatingMap θ
    have h₂ : L δ₂ = 0 := by
      rw [map_sub, blockSum_smul, hθ', one_smul, sub_self]
    obtain ⟨n, hn⟩ := exists_le_initialSpace A
    obtain ⟨δ₃, h₃, h₃'⟩ := exists_mem_finitaryMaps (initialSpace K (max n N))
      (δ₂.compLinearMap (Submodule.subtype _))
    have h₄ (v : Fin r → ℕ →₀ K) (hv : ∀ i, v i ∈ initialSpace K (max n N)) : δ₃ v = δ₂ v :=
      h₃' fun i => ⟨v i, hv i⟩
    obtain ⟨x, hx⟩ := hC δ₃ ⟨h₃, (hL fun v hv => h₄ v fun i =>
      initialSpace_mono (le_max_right _ _) (hv i)).trans h₂⟩ n
    refine ⟨x, fun a => ?_⟩
    rw [hx _ fun i => hn (a i).2, h₄ _ fun i => initialSpace_mono (le_max_left _ _) (hn (a i).2)]
    simp [δ₂, hθ _ fun i => (a i).2, h₁]
  · -- a map with `L δ ≠ 0` does not have the form `C(x, ·)`
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    obtain ⟨θ, -, hθ⟩ := exists_vanishing (K := K) (q := d + 1) hr ⊥ (by simp; omega)
    obtain ⟨x, hx⟩ := h.exists_eq (initialSpace K N) inferInstance
      (((LinearMap.toSpanSingleton K W w).compAlternatingMap θ).compLinearMap
        (Submodule.subtype _))
    obtain ⟨η, hη, hη'⟩ := hC' x
    have h₁ : L η = 0 := by
      have : Submodule.span K {δ ∈ finitaryMaps K W r | L δ = 0} ≤ LinearMap.ker L :=
        Submodule.span_le.2 fun δ hδ => hδ.2
      exact this hη
    refine hw ?_
    rw [← h₁, ← hL (δ := (LinearMap.toSpanSingleton K W w).compAlternatingMap θ) fun v hv =>
      (hx fun i => ⟨v i, hv i⟩).symm.trans (hη' v hv)]
    rw [blockSum_smul, hθ, one_smul]

end Relation

end P0128
