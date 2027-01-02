module

public import Formalized.P0160.MainEstimate.NodeShifts

/-!
# The data for a given number of copies

Let `U` be the choices that do not depend on the number of copies (`P0160.System.Setup`). For a
number `n` of copies we choose a bound for the degree, the copies, a basis `f` of a space of vectors
that satisfy the conditions for unbalanced words (`P0160.System.exists_kernel_conditions`), finitely
many nodes (`P0160.System.exists_nodes`), and a tuple of elements of the field `T` with a large
number `CT`. These data form the structure `P0160.System.Stage`.

They give the matrices `Z` and `A` and the weights for a block of copies. The rows of `Z` are the
rows of the identity matrix, the values of the tensor product of the copies at the nodes, and the
matrix of the multiplication by this tensor product. In this file we prove the elementary properties
that are needed for the structure `P0160.System.Block`.
-/

@[expose] public section

open P0102 MeasureTheory Matrix Polynomial

universe w

namespace P0160.System

variable {e : ℝ} {S : System.{w} e} {a b : ℚ} {T : Subfield S.L} {Γ : CurvePoint S a b T}
  {R : S.H.Repr} {P : Finset ℚ} {m r : ℕ}

/-- **The data for a given number of copies**, see the explanation at the head of the file. -/
structure Stage {M : GoodMatrix Γ R P m r} (U : Setup M) (ζ : PowerSeries S.L) where
  /-- The bound for the degree. -/
  D : ℕ
  D_pos : 0 < D
  /-- The number of the coefficients of the expansions that are used. -/
  s₀ : ℕ
  full : ∀ y : Fin D × Fin Γ.G.natDegree → S.L, (∀ m ≤ s₀,
    ∑ k, expCoeff (PowerSeries.C Γ.t + PowerSeries.X) ζ m k * y k = 0) → y = 0
  /-- The number of the copies. -/
  n : ℕ
  n_pos : 0 < n
  /-- The shifts. -/
  σ : Fin n → ℚ ↪o ℚ
  copies : IsCopies b P σ
  /-- The dimension of the space of the vectors that satisfy the conditions. -/
  k : ℕ
  k_pos : 0 < k
  /-- A basis of this space. -/
  f : Matrix (Fin n → Fin r) (Fin k) S.L
  f_mem : ∀ i c, f i c ∈ S.sector a b (copiesOf P σ)
  f_det : ∃ g : Fin k → Fin n → Fin r, (f.submatrix g id).det ≠ 0
  f_cond : ∀ t l, ¬ IsBalanced (1 / U.N₀ : ℝ) l →
    ∀ i, (tpow (S.copyMatrix (U.μ' t) σ) * f) l i = 0
  le_card : (r : ℝ) ^ n ≤ 2 * k
  /-- The number of the nodes. -/
  kn : ℕ
  /-- The shifts for the nodes. -/
  ρ : Fin kn → ℚ ↪o ℚ
  ρ_φ : ∀ l j k s i, S.shift (ρ l) (S.shift (σ j) (U.φ k s i)) = S.shift (σ j) (U.φ k s i)
  ρ_θ : ∀ l i, S.shift (ρ l) (U.θ i) = U.θ i
  ρ_x : ∀ l i, S.shift (ρ l) (U.x i) ∈ S.sector a b (copiesOf P σ)
  ρ_D₀ : ∀ l j, S.shift (ρ l) (S.shift (σ j) U.D₀) ∈ S.sector a b (copiesOf P σ)
  ρ_val : ∀ l j s i, S.shift (ρ l) (S.shift (σ j) (M.val s i)) ∈ S.sector a b (copiesOf P σ)
  /-- The bound for the degrees of the products. -/
  D'' : ℕ
  degree_lt : ∀ s i (k : Fin D × Fin Γ.G.natDegree) j, ((prodMatrix (copyPoly M.Y σ) s i *
    mono (↑k.1, ↑k.2) %ₘ Γ.G).coeff j).natDegree < D''
  /-- The length of the tuple `θT`. -/
  cT : ℕ
  /-- The tuple of elements of `T`. -/
  θT : Fin cT → S.L
  θT_mem : ∀ i, θT i ∈ T
  /-- The multiple of the height function of `θT`. -/
  CT : ℕ

namespace Stage

variable {M : GoodMatrix Γ R P m r} {U : Setup M} {ζ : PowerSeries S.L} (B : Stage U ζ)

/-- The monomials of bounded degree. -/
abbrev KD : Type := Fin B.D × Fin Γ.G.natDegree

/-- The set of the rows of the matrix `Z`. -/
abbrev Row : Type := (B.KD × (Fin B.n → Fin r)) ⊕
  ((Fin B.kn × B.KD × (Fin B.n → Fin m)) ⊕
    ((Fin B.n → Fin m) × (Fin B.D'' × Fin Γ.G.natDegree)))

/-- The copies of the matrix. -/
noncomputable abbrev val : Fin B.n → Matrix (Fin m) (Fin r) S.L := S.copyMatrix M.val B.σ

/-- The denominator of each copy. -/
noncomputable def den (j : Fin B.n) : S.L := S.shift (B.σ j) U.D₀

theorem den_ne (j) : B.den j ≠ 0 := (_root_.map_ne_zero _).2 U.D₀_ne

/-- The tuple used in the deviation of each copy. -/
noncomputable def xDiv (j : Fin B.n) (k : Fin U.K₀) : S.L := U.x k / B.den j

theorem xDiv_eq (ha : a < 0) (j) : B.xDiv j = fun k => S.shift (B.σ j) (U.x k / U.D₀) := by
  funext k
  rw [map_div₀, shift_eq_self_of_mem_zero ha (B.copies.fix j) (U.x_mem k)]
  rfl

/-- The weight of a node. -/
noncomputable def W : (S.L → ℝ) → ℝ := wFn B.val B.xDiv U.θ U.C U.N₀

/-- The weight for interpolation after clearing the denominators. -/
noncomputable def W₀ : (S.L → ℝ) → ℝ := denomWeight B.W B.den

/-- The matrix of the multiplication by the tensor product of the copies. -/
noncomputable def vert : Matrix ((Fin B.n → Fin m) × (Fin B.D'' × Fin Γ.G.natDegree))
    (B.KD × (Fin B.n → Fin r)) S.L :=
  vertMatrix Γ.G (prodMatrix (copyPoly M.Y B.σ)) B.D B.D''

/-- The matrix `Z`, see the explanation at the head of the file. -/
noncomputable def Z : Matrix B.Row (B.KD × (Fin B.n → Fin r)) S.L :=
  Matrix.of fun s => match s with
    | .inl q => Pi.single q 1
    | .inr (.inl t) => fun p => if p.1 = t.2.1 then S.shift (B.ρ t.1) (tpow B.val t.2.2 p.2) else 0
    | .inr (.inr t) => B.vert t

/-- The function that separates the places that are not trivial on `T`. -/
noncomputable def lT (v : S.L → ℝ) : ℝ := B.CT * posLog B.θT v

/-- The weights of the rows of `Z`. -/
noncomputable def ω : B.Row → (S.L → ℝ) → ℝ
  | .inl _ => B.lT
  | .inr (.inl t) => fun v => B.lT v - B.W fun c => v (S.shift (B.ρ t.1) c)
  | .inr (.inr _) => fun _ => 0

/-- The basis `f` for every monomial. -/
noncomputable def A : Matrix (B.KD × (Fin B.n → Fin r)) (B.KD × Fin B.k) S.L :=
  Matrix.of fun p c => if p.1 = c.1 then B.f p.2 c.2 else 0

/-- The coefficients of the copies of the matrix. -/
noncomputable def ψ (j : Fin B.n) (p : Fin U.K₀ × Fin m × Fin r) : S.L :=
  S.shift (B.σ j) (U.φ p.1 p.2.1 p.2.2)

/-- The gain for one more node. -/
noncomputable def gain : (S.L → ℝ) → ℝ :=
  nodeGain (monomials U.x B.n) (gammaFn B.ψ (r ^ B.n * (U.K₀ + 1) ^ B.n)) B.W₀
    fun l => S.shift (B.ρ l)

/-- The size of the coefficients of the expansions of the monomials. -/
noncomputable def psi (v : S.L → ℝ) : ℝ :=
  posLog (fun p : Fin (B.s₀ + 1) × B.KD =>
    expCoeff (PowerSeries.C Γ.t + PowerSeries.X) ζ p.1 p.2) v +
      archLog (B.D * Γ.G.natDegree) v

open Classical in
/-- The comparison of the norm of the tensor product with the norm at the nodes and the maximum
norm, at the places that are not trivial on the elements with the position `0`. -/
noncomputable def c₀ (v : S.L → ℝ) : ℝ :=
  if v ∈ {v | 0 < U.g v} then
    B.W v + B.gain v + archLog (Fintype.card (Exponents U.K₀ B.n)) v
  else if v ∈ {v | TrivOn v (S.sector a b ∅)} ∩ U.good then
    (B.n / r : ℝ) * lgMinor M.val v + (B.n / U.N₀ : ℝ) * (lgMinor M.val v + r * M.low v)
  else ∑ j, lgEntry M.val fun c => v (S.shift (B.σ j) c)

open Classical in
/-- The comparison of the norms for the block. -/
noncomputable def c (v : S.L → ℝ) : ℝ :=
  if v ∈ {v | TrivOn v (S.sector a b {0})} then
    if v ∈ {v | TrivOn v (T ⊔ S.sector a b (copiesOf P B.σ))} then
      ∑ j, Real.log (v (S.shift (B.σ j) M.d))
    else 0
  else B.psi v + B.c₀ v - B.lT v

/-! ### The elementary properties -/

theorem isHeightFn_W : IsHeightFn R B.W := isHeightFn_wFn

theorem isHeightFn_W₀ : IsHeightFn R B.W₀ :=
  B.isHeightFn_W.add (IsHeightFn.sum _ fun j _ => IsHeightFn.log (B.den j))

theorem isHeightFn_lT : IsHeightFn R B.lT := (isHeightFn_posLog _).const_mul _

theorem isHeightFn_ω (s) : IsHeightFn R (B.ω s) := by
  rcases s with _ | _ | _
  · exact B.isHeightFn_lT
  · exact B.isHeightFn_lT.sub (B.isHeightFn_W.comp (preserves_shift _))
  · exact IsHeightFn.zero

theorem isHeightFn_gamma : IsHeightFn R (gammaFn B.ψ (r ^ B.n * (U.K₀ + 1) ^ B.n)) :=
  (isHeightFn_archLog _).add (IsHeightFn.sum _ fun _ _ => isHeightFn_posLog _)

theorem isHeightFn_gain : IsHeightFn R B.gain := by
  refine (isHeightFn_log_nodeMinor B.isHeightFn_gamma B.isHeightFn_W₀ fun l => ?_).sub
    (isHeightFn_log_nodeMinor B.isHeightFn_gamma B.isHeightFn_W₀ fun l => preserves_shift _)
  refine Fin.lastCases ?_ (fun l => ?_) l
  · simp only [Fin.snoc_last]
    exact preserves_id
  · simp only [Fin.snoc_castSucc]
    exact preserves_shift _

theorem isHeightFn_psi : IsHeightFn R B.psi := (isHeightFn_posLog _).add (isHeightFn_archLog _)

section Countable

variable [Countable S.L]

theorem isHeightFn_c₀ : IsHeightFn R B.c₀ := by
  classical
  refine IsHeightFn.ite (IsHeightSet.pos U.isHeightFn_g) ((B.isHeightFn_W.add
    B.isHeightFn_gain).add (isHeightFn_archLog _)) (IsHeightFn.ite
      ((Setup.isHeightSet_trivOn _).inter U.isHeightSet_good) ?_ ?_)
  · exact ((isHeightFn_lgMinor _).const_mul _).add (((isHeightFn_lgMinor _).add
      (M.isHeightFn_low.const_mul _)).const_mul _)
  · exact IsHeightFn.sum _ fun j _ => (isHeightFn_lgEntry _).comp (preserves_shift _)

theorem isHeightFn_c : IsHeightFn R B.c := by
  classical
  refine IsHeightFn.ite (Setup.isHeightSet_trivOn _) (IsHeightFn.ite (Setup.isHeightSet_trivOn _)
    (IsHeightFn.sum _ fun j _ => (IsHeightFn.log M.d).comp (preserves_shift _)) IsHeightFn.zero) ?_
  exact (B.isHeightFn_psi.add B.isHeightFn_c₀).sub B.isHeightFn_lT

end Countable

theorem c_triv (v : S.L → ℝ) (h : TrivOn v (S.sector a b {0}))
    (h' : TrivOn v (T ⊔ S.sector a b (copiesOf P B.σ))) :
    B.c v = ∑ j, Real.log (v (S.shift (B.σ j) M.d)) := by
  rw [c, ite_eq_left (show v ∈ {v | TrivOn v (S.sector a b {0})} from h),
    ite_eq_left (show v ∈ {v | TrivOn v (T ⊔ S.sector a b (copiesOf P B.σ))} from h')]

theorem c_zero (v : S.L → ℝ) (h : TrivOn v (S.sector a b {0}))
    (h' : ¬ TrivOn v (T ⊔ S.sector a b (copiesOf P B.σ))) : B.c v = 0 := by
  rw [c, ite_eq_left (show v ∈ {v | TrivOn v (S.sector a b {0})} from h),
    ite_eq_right (show v ∉ {v | TrivOn v (T ⊔ S.sector a b (copiesOf P B.σ))} from h')]

theorem mem_copiesOf (j : Fin B.n) {p : ℚ} (hp : p ∈ P) : B.σ j p ∈ copiesOf P B.σ :=
  Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, Finset.mem_map_of_mem _ hp⟩

theorem tpow_mem (l) (s i) :
    S.shift (B.ρ l) (tpow B.val s i) ∈ S.sector a b (copiesOf P B.σ) := by
  rw [tpow_apply, map_prod]
  exact prod_mem fun j _ => B.ρ_val l j _ _

theorem A_mem (p c) : B.A p c ∈ S.sector a b (copiesOf P B.σ) := by
  change (if p.1 = c.1 then B.f p.2 c.2 else 0) ∈ S.sector a b (copiesOf P B.σ)
  split_ifs
  exacts [B.f_mem _ _, zero_mem _]

/-- The coefficients of the copies of the polynomials. -/
theorem copyPoly_mem (ha : a < 0) (hT : T ≤ S.sector a b {0}) (j s i) :
    copyPoly M.Y B.σ j s i ∈ polyRing (T ⊔ S.sector a b (copiesOf P B.σ)).toSubring := fun k l => by
  change ((polyMap (S.shift (B.σ j)) (M.Y s i)).coeff l).coeff k ∈ _
  rw [coeff_polyMap]
  exact shift_mem_sup ha hT (B.copies.fix j) (fun p hp => B.mem_copiesOf j hp) (M.mem' s i k l)

theorem vert_mem (ha : a < 0) (hT : T ≤ S.sector a b {0}) (t p) :
    B.vert t p ∈ T ⊔ S.sector a b (copiesOf P B.σ) := by
  refine redCoeff_mem (R := (T ⊔ S.sector a b (copiesOf P B.σ)).toSubring) Γ.monic (fun i j =>
    (le_sup_left : T ≤ T ⊔ S.sector a b (copiesOf P B.σ)) (Γ.coeff_mem i j)) ?_ _
  refine mul_mem ?_ (mono_mem_polyRing _ _)
  rw [prodMatrix, Matrix.of_apply]
  exact prod_mem fun j _ => B.copyPoly_mem ha hT j _ _

theorem Z_mem (ha : a < 0) (hT : T ≤ S.sector a b {0}) (s p) :
    B.Z s p ∈ T ⊔ S.sector a b (copiesOf P B.σ) := by
  rcases s with q | t | t
  · change (Pi.single q 1 : B.KD × (Fin B.n → Fin r) → S.L) p ∈ _
    rw [Pi.single_apply]
    split_ifs
    exacts [one_mem _, zero_mem _]
  · change (if p.1 = t.2.1 then S.shift (B.ρ t.1) (tpow B.val t.2.2 p.2) else 0) ∈ _
    split_ifs
    exacts [(le_sup_right : S.sector a b (copiesOf P B.σ) ≤ _) (B.tpow_mem _ _ _), zero_mem _]
  · exact B.vert_mem ha hT t p

theorem ω_tuple (hS : S.IsClosed) (hr : 0 < r) (s) :
    IsTupleFn (T ⊔ S.sector a b (copiesOf P B.σ)) (B.ω s) := by
  have hlT : IsTupleFn (T ⊔ S.sector a b (copiesOf P B.σ)) B.lT :=
    ((isTupleFn_posLog B.θT_mem).nsmul B.CT).mono le_sup_left
  rcases s with _ | t | _
  · exact hlT
  · refine hlT.sub (IsTupleFn.mono (le_sup_right : S.sector a b (copiesOf P B.σ) ≤ _) ?_)
    have := isAlgClosed_sector (a := a) (b := b) hS (copiesOf P B.σ)
    have h1 : (fun v : S.L → ℝ => B.W fun c => v (S.shift (B.ρ t.1) c)) =
        wFn (fun j => (B.val j).map (S.shift (B.ρ t.1)))
          (fun j i => S.shift (B.ρ t.1) (B.xDiv j i)) (fun i => S.shift (B.ρ t.1) (U.θ i))
          U.C U.N₀ := funext fun v => wFn_comp _ v
    rw [h1]
    refine isTupleFn_wFn hr U.N₀_pos (fun j s i => B.ρ_val t.1 j s i) (fun j => ?_)
      (fun j i => ?_) fun i => ?_
    · exact (exists_minor_copyMatrix (M.val_det) B.σ j).imp fun f hf => by
        have h2 : ((B.val j).map (S.shift (B.ρ t.1))).submatrix f id =
          (S.shift (B.ρ t.1)).mapMatrix ((B.val j).submatrix f id) := rfl
        rw [h2, ← RingHom.map_det]
        exact (_root_.map_ne_zero _).2 hf
    · rw [xDiv, map_div₀]
      exact div_mem (B.ρ_x t.1 i) (B.ρ_D₀ t.1 j)
    · rw [B.ρ_θ]
      exact sector_mono (Finset.empty_subset _) (U.θ_mem i)
  · exact IsTupleFn.zero

/-- The product of `Z` and `A` has independent columns, because `Z` contains the identity matrix. -/
theorem det_ne_zero : ∃ g : B.KD × Fin B.k → B.Row, ((B.Z * B.A).submatrix g id).det ≠ 0 := by
  obtain ⟨g, hg⟩ := B.f_det
  refine ⟨fun c => .inl (c.1, g c.2), fun h => ?_⟩
  obtain ⟨y, hy, hy0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  refine hy (funext fun c => ?_)
  have h1 (q : B.KD × (Fin B.n → Fin r)) (c) : (B.Z * B.A) (.inl q) c = B.A q c := by
    rw [Matrix.mul_apply, Finset.sum_eq_single q (fun p _ hp => ?_) (by simp)]
    · change (Pi.single q 1 : B.KD × (Fin B.n → Fin r) → S.L) q * _ = _
      rw [Pi.single_eq_same, one_mul]
    · change (Pi.single q 1 : B.KD × (Fin B.n → Fin r) → S.L) p * _ = _
      rw [Pi.single_eq_of_ne hp, zero_mul]
  have h2 := Matrix.eq_zero_of_mulVec_eq_zero hg (v := fun i => y (c.1, i)) (funext fun i => ?_)
  · exact congrFun h2 c.2
  · have h3 := congrFun hy0 (c.1, i)
    change ∑ c', (B.Z * B.A) (.inl (c.1, g i)) c' * y c' = 0 at h3
    simp only [h1] at h3
    rw [Fintype.sum_prod_type, Finset.sum_eq_single c.1 (fun k _ hk => ?_) (by simp)] at h3
    · refine Eq.trans ?_ h3
      change ∑ i', B.f (g i) i' * y (c.1, i') = _
      refine Finset.sum_congr rfl fun i' _ => ?_
      change _ = (if c.1 = c.1 then B.f (g i) i' else 0) * _
      rw [ite_eq_left rfl]
    · refine Finset.sum_eq_zero fun i' _ => ?_
      change (if c.1 = k then B.f (g i) i' else 0) * _ = 0
      rw [ite_eq_right (Ne.symm hk), zero_mul]

end Stage

end P0160.System
