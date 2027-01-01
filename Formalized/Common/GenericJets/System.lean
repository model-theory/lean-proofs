module

public import Formalized.Common.GenericJets.Closed
public import Formalized.Common.GenericJets.Flow
public import Formalized.Common.GenericJets.Internal
public import Formalized.Common.GenericJets.Near
public import Formalized.Common.GenericJets.Rank

/-!
# Solutions of systems

Let `S` be a system for `n` points with coefficients in a field `k`, and let `φ` be an embedding of
`k` in `ℝ*` (`GenericJets.System`). The minor of `S` is different from zero at a solution `(X, q)`.
So a derivation of `ℝ*` that vanishes on the image of `k` and on `X`, and that is compatible with
the functions, vanishes on all points `q l` (`derivation_crd_eq_zero`). This bounds the rank of the
coordinates of a solution (`rk_le_of_eq_zero`): there are at most `h` independent coordinates for
every point.

Suppose that the image `A` of `k` is closed. Then the points of a solution over an element of `A`
are in `A` (`JetData.Sol.mem_range`), and the points of a solution over `X ∉ A` are in the least
closed set that contains `A` and `X` (`JetData.Sol.mem_hull`).

The set of all `X` that have a solution is internal (`isInternal_exists_sol`) and open
(`JetData.Sol.exists_nhds`).
-/

@[expose] public section

open Set

namespace GenericJets

variable {J : Type} (D : JetData J) {k : Type*} [Field k] (φ : k →+* ℝ*)

/-! ### Values of polynomials -/

@[simp] theorem jeval_C {n : ℕ} (idx : Fin n → J) (X : ℝ*) (q : Fin n → ℝ*) (a : k) :
    jeval φ D.F idx X q (MvPolynomial.C a) = φ a := by
  simp [jeval]

@[simp] theorem jeval_X {n : ℕ} (idx : Fin n → J) (X : ℝ*) (q : Fin n → ℝ*) (v : JVar n) :
    jeval φ D.F idx X q (MvPolynomial.X v) = jval D.F idx X q v := by
  simp [jeval]

/-- The value of a polynomial is algebraic over its coefficients and the values of its variables. -/
theorem jeval_mem_acl {n : ℕ} (idx : Fin n → J) (X : ℝ*) (q : Fin n → ℝ*) {W : Set ℝ*}
    (G : MvPolynomial (JVar n) k) (hG : ∀ m, φ (G.coeff m) ∈ acl ℝ* W)
    (hW : ∀ v ∈ G.vars, jval D.F idx X q v ∈ acl ℝ* W) : jeval φ D.F idx X q G ∈ acl ℝ* W := by
  simp only [← mem_aclField] at hG hW ⊢
  rw [jeval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
  exact sum_mem fun m hm => mul_mem (hG m) <| prod_mem fun v hv =>
    pow_mem (hW v ((MvPolynomial.mem_vars_iff_mem_support v).2 ⟨m, hm, hv⟩)) _

/-- Every polynomial uses only finitely many coordinates of every point. -/
theorem exists_order {n : ℕ} (G : MvPolynomial (JVar n) k) :
    ∃ h, G ∈ MvPolynomial.supported k (jvars n h) := by
  refine ⟨G.vars.sup fun v => v.elim 0 Prod.snd, MvPolynomial.mem_supported.2 ?_⟩
  rintro _ hv l i rfl
  exact Finset.le_sup (f := fun v : JVar n => v.elim 0 Prod.snd) hv

theorem supported_jvars_mono {n h h' : ℕ} (hh : h ≤ h') :
    MvPolynomial.supported k (jvars n h) ≤ MvPolynomial.supported k (jvars n h') :=
  MvPolynomial.supported_mono fun _ hv l i hl => (hv l i hl).trans hh

/-- Finitely many polynomials use only finitely many coordinates of every point. -/
theorem exists_order_finset {n : ℕ} (T : Finset (MvPolynomial (JVar n) k)) :
    ∃ h, ∀ G ∈ T, G ∈ MvPolynomial.supported k (jvars n h) := by
  choose h hh using fun G : MvPolynomial (JVar n) k => exists_order G
  exact ⟨T.sup h, fun G hG => supported_jvars_mono (Finset.le_sup hG) (hh G)⟩

/-- The total derivative of a variable. -/
private theorem dtot_X {n : ℕ} (l : Fin n) (v : JVar n) :
    dtot k l (MvPolynomial.X v) = match v with
      | none => 0
      | some (m, i) =>
        if m = l then (if i = 0 then 1 else MvPolynomial.X (some (m, i + 1))) else 0 :=
  MvPolynomial.mkDerivation_X _ _ _

/-- The total derivative of a polynomial in the coordinates with numbers at most `h` contains only
coordinates with numbers at most `h + 1`. -/
theorem dtot_mem_supported {n h : ℕ} (l : Fin n) {G : MvPolynomial (JVar n) k}
    (hG : G ∈ MvPolynomial.supported k (jvars n h)) :
    dtot k l G ∈ MvPolynomial.supported k (jvars n (h + 1)) := by
  induction hG using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    rw [dtot_X]
    rcases v with _ | ⟨m, i⟩
    · exact zero_mem _
    · dsimp only
      split_ifs
      · exact one_mem _
      · refine MvPolynomial.X_mem_supported.2 fun l' i' h' => ?_
        cases h'
        exact Nat.succ_le_succ (hv m i rfl)
      · exact zero_mem _
  | algebraMap a => rw [Derivation.map_algebraMap]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem (supported_jvars_mono h.le_succ hx') hy)
      (mul_mem (supported_jvars_mono h.le_succ hy') hx)

/-! ### The rank of a solution -/

/-- A polynomial is in every subring that contains its coefficients and its variables. -/
private theorem mem_subring_of_vars {σ : Type*} (R : Subring (MvPolynomial σ k))
    {G : MvPolynomial σ k} (hC : ∀ m, MvPolynomial.C (G.coeff m) ∈ R)
    (hX : ∀ v ∈ G.vars, MvPolynomial.X v ∈ R) : G ∈ R := by
  rw [G.as_sum]
  refine sum_mem fun m hm => ?_
  rw [MvPolynomial.monomial_eq]
  exact mul_mem (hC m) <| prod_mem fun v hv =>
    pow_mem (hX v ((MvPolynomial.mem_vars_iff_mem_support v).2 ⟨m, hm, hv⟩)) _

/-- Let `δ` be a derivation of `ℝ*` that vanishes on the coefficients of `G`, that is compatible
with the coordinates of the points `(idx l, q l)` for `l ∈ L`, and that vanishes on the coordinates
of the other points. Then `δ G = δ X * ∂G/∂X + ∑ l ∈ L, δ (q l) * dtot l G`. -/
theorem derivation_jeval {n h : ℕ} (idx : Fin n → J) (X : ℝ*) (q : Fin n → ℝ*)
    (δ : Derivation ℚ ℝ* ℝ*) {G : MvPolynomial (JVar n) k}
    (hG : G ∈ MvPolynomial.supported k (jvars n h)) (hφ : ∀ m, δ (φ (G.coeff m)) = 0)
    (L : Finset (Fin n)) (hL : ∀ l ∉ L, ∀ i ≤ h, δ (crd D.F (idx l) (q l) i) = 0)
    (hδ : ∀ l ∈ L, ∀ i < h,
      δ (crd D.F (idx l) (q l) (i + 1)) = crd D.F (idx l) (q l) (i + 2) * δ (q l)) :
    δ (jeval φ D.F idx X q G) = δ X * jeval φ D.F idx X q (MvPolynomial.pderiv none G) +
      ∑ l ∈ L, δ (q l) * jeval φ D.F idx X q (dtot k l G) := by
  -- The polynomials with this property are a subring.
  let R : Subring (MvPolynomial (JVar n) k) :=
    { carrier := {G | δ (jeval φ D.F idx X q G) =
        δ X * jeval φ D.F idx X q (MvPolynomial.pderiv none G) +
          ∑ l ∈ L, δ (q l) * jeval φ D.F idx X q (dtot k l G)}
      mul_mem' := fun {G H} hG hH => by
        simp only [mem_ofPred_eq, map_mul, Derivation.leibniz, smul_eq_mul, map_add, mul_add,
          Finset.sum_add_distrib] at hG hH ⊢
        rw [hG, hH, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
        simp only [mul_left_comm (jeval φ D.F idx X q _)]
        abel
      one_mem' := by simp
      add_mem' := fun {G H} hG hH => by
        simp only [mem_ofPred_eq, map_add, mul_add, Finset.sum_add_distrib] at hG hH ⊢
        rw [hG, hH]
        abel
      zero_mem' := by simp
      neg_mem' := fun {G} hG => by
        simp only [mem_ofPred_eq, map_neg, mul_neg, Finset.sum_neg_distrib] at hG ⊢
        rw [hG, neg_add] }
  refine mem_subring_of_vars R (fun m => ?_) fun v hv => ?_
  · change δ _ = _
    simp [hφ, dtot]
  · have hv' := MvPolynomial.mem_supported.1 hG hv
    change δ _ = _
    rcases v with _ | ⟨m, i⟩
    · simp [jval, dtot_X]
    · have hi : i ≤ h := hv' m i rfl
      have hL' : ∀ l ∈ L, l ≠ m → δ (q l) * jeval φ D.F idx X q
          (dtot k l (MvPolynomial.X (some (m, i)))) = 0 := fun l _ hlm => by
        simp [dtot_X, hlm.symm]
      rw [jeval_X, MvPolynomial.pderiv_X_of_ne (by simp), map_zero, mul_zero, zero_add]
      by_cases hm : m ∈ L
      · rw [Finset.sum_eq_single_of_mem m hm hL', dtot_X]
        rcases i with _ | i
        · simp [jval]
        · simpa [jval, mul_comm] using hδ m hm i hi
      · rw [Finset.sum_eq_zero fun l hl => hL' l hl fun h => hm (h ▸ hl)]
        exact hL m hm i hi

/-- Let `(X, q)` be a zero of polynomials `F a` whose total derivatives have a nonzero minor. A
derivation of `ℝ*` that vanishes on the coefficients, on `X` and on the coordinates of the points
outside of `L`, and that is compatible with the coordinates of the points in `L`, vanishes on the
coordinates of all points. -/
theorem derivation_crd_eq_zero {n h r : ℕ} (idx : Fin n → J) {F : Fin r → MvPolynomial (JVar n) k}
    (hF : ∀ a, F a ∈ MvPolynomial.supported k (jvars n h)) {sel : Fin n → Fin r} {X : ℝ*}
    {q : Fin n → ℝ*} (hzero : ∀ a, jeval φ D.F idx X q (F a) = 0)
    (hminor : jeval φ D.F idx X q (Matrix.of fun l m => dtot k l (F (sel m))).det ≠ 0)
    {δ : Derivation ℚ ℝ* ℝ*} (hφ : ∀ a m, δ (φ ((F a).coeff m)) = 0) (hX : δ X = 0)
    {L : Finset (Fin n)} (hL : ∀ l ∉ L, ∀ i ≤ h, δ (crd D.F (idx l) (q l) i) = 0)
    (hδ : ∀ l ∈ L, ∀ i < h,
      δ (crd D.F (idx l) (q l) (i + 1)) = crd D.F (idx l) (q l) (i + 2) * δ (q l))
    (l : Fin n) {i : ℕ} (hi : i ≤ h) : δ (crd D.F (idx l) (q l) i) = 0 := by
  rw [RingHom.map_det] at hminor
  have h0 : (fun l => δ (q l)) = 0 := by
    refine Matrix.eq_zero_of_vecMul_eq_zero hminor (funext fun m => ?_)
    have h1 := derivation_jeval D φ idx X q δ (hF (sel m)) (hφ (sel m)) L hL hδ
    rw [hzero, map_zero, hX, zero_mul, zero_add] at h1
    rw [Matrix.vecMul_eq_sum, Finset.sum_apply]
    refine Eq.trans (Finset.sum_subset L.subset_univ fun l _ hl => ?_).symm h1.symm
    simp [show δ (q l) = 0 from hL l hl 0 h.zero_le]
  have h2 : δ (q l) = 0 := congrFun h0 l
  by_cases hl : l ∈ L
  · rcases i with _ | i
    · exact h2
    · rw [hδ l hl i hi, h2, mul_zero]
  · exact hL l hl i hi

/-- Let `lam i` be finitely many linear forms on the derivations of a field `K`. Suppose that a
derivation vanishes on the finite set `S` if it vanishes on `acl A` and if all `lam i` are zero at
this derivation. Then the rank of `S` over `A` is at most the number of these linear forms. -/
theorem rk_le_card_of_derivation {K : Type*} [Field K] [CharZero K] {A S : Set K} (hS : S.Finite)
    {ι : Type*} [Fintype ι] (lam : ι → Derivation ℚ K K →ₗ[K] K)
    (h : ∀ δ : Derivation ℚ K K, (∀ a ∈ acl K A, δ a = 0) → (∀ i, lam i δ = 0) →
      ∀ s ∈ S, δ s = 0) : (acl K).rk A S ≤ Fintype.card ι := by
  obtain ⟨t, δ, ht, hδA, hδt⟩ := exists_derivations A hS
  have hsum : ∀ (α : Fin ((acl K).rk A S) → K) (x : K),
      Fintype.linearCombination K δ α x = ∑ i, α i * δ i x := fun α x => by
    rw [Fintype.linearCombination_apply, FunLike.coe_sum, Finset.sum_apply]
    rfl
  have hinj : Function.Injective (LinearMap.pi lam ∘ₗ Fintype.linearCombination K δ) := by
    refine (injective_iff_map_eq_zero _).2 fun α hα => funext fun m => ?_
    have h1 := h (Fintype.linearCombination K δ α) (fun a ha => by simp [hsum, hδA _ a ha])
      (fun i => congrFun hα i) (t m) (ht m)
    simpa [hsum, hδt] using h1
  simpa using LinearMap.finrank_le_finrank_of_injective hinj

/-- The count for a zero `(X, q)` of polynomials `F a` whose total derivatives have a nonzero minor.
If the coefficients of the `F a` and the coordinates of the points outside of `L` are algebraic over
the set `A`, then the coordinates of the points in `L` and `X` have over `A` at most the rank
`#L * h`, plus one if `X ∉ acl A`. -/
theorem rk_le_of_eq_zero {A : Set ℝ*} {n h r : ℕ} (idx : Fin n → J)
    (F : Fin r → MvPolynomial (JVar n) k) (hF : ∀ a, F a ∈ MvPolynomial.supported k (jvars n h))
    (hφ : ∀ a m, φ ((F a).coeff m) ∈ acl ℝ* A) (sel : Fin n → Fin r) {X : ℝ*} {q : Fin n → ℝ*}
    (hzero : ∀ a, jeval φ D.F idx X q (F a) = 0)
    (hminor : jeval φ D.F idx X q (Matrix.of fun l m => dtot k l (F (sel m))).det ≠ 0)
    (L : Finset (Fin n)) (hL : ∀ l ∉ L, ∀ i ≤ h, crd D.F (idx l) (q l) i ∈ acl ℝ* A) :
    (acl ℝ*).rk A ({X} ∪ {a | ∃ l ∈ L, ∃ i ≤ h, a = crd D.F (idx l) (q l) i}) ≤
      L.card * h + (acl ℝ*).rk A {X} := by
  have hfin : {a | ∃ l ∈ L, ∃ i ≤ h, a = crd D.F (idx l) (q l) i}.Finite := by
    refine (L.finite_toSet.biUnion fun l _ =>
      (finite_Iic h).image (crd D.F (idx l) (q l))).subset ?_
    rintro _ ⟨l, hl, i, hi, rfl⟩
    exact mem_biUnion hl ⟨i, hi, rfl⟩
  let ev (x : ℝ*) : Derivation ℚ ℝ* ℝ* →ₗ[ℝ*] ℝ* :=
    { toFun := fun δ => δ x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let lam : (L × Fin h) ⊕ Fin ((acl ℝ*).rk A {X}) → Derivation ℚ ℝ* ℝ* →ₗ[ℝ*] ℝ* :=
    Sum.elim (fun p => ev (crd D.F (idx p.1) (q p.1) (p.2 + 1)) -
      crd D.F (idx p.1) (q p.1) (p.2 + 2) • ev (q p.1)) fun _ => ev X
  refine (rk_le_card_of_derivation ((finite_singleton X).union hfin) lam ?_).trans (by simp)
  intro δ hδA hδ
  have hX : δ X = 0 := by
    rcases Nat.eq_zero_or_pos ((acl ℝ*).rk A {X}) with h0 | h0
    · exact hδA X (((acl_isPregeometry ℝ*).rk_eq_zero_iff (finite_singleton X)).1 h0 rfl)
    · exact hδ (Sum.inr ⟨0, h0⟩)
  have h1 := derivation_crd_eq_zero D φ idx hF hzero hminor (fun a m => hδA _ (hφ a m)) hX
    (fun l hl i hi => hδA _ (hL l hl i hi))
    fun l hl i hi => sub_eq_zero.1 (hδ (Sum.inl (⟨l, hl⟩, ⟨i, hi⟩)))
  rintro _ (rfl | ⟨l, -, i, hi, rfl⟩)
  · exact hX
  · exact h1 l hi

/-! ### Solutions over a closed field -/

variable {D φ} {n : ℕ} {idx : Fin n → J} {S : System k n} {X : ℝ*} {q : Fin n → ℝ*}

/-- The points of a solution. -/
def JetData.Sol.pt (hq : D.Sol φ idx S X q) (l : Fin n) : D.Pt :=
  ⟨idx l, q l, Ioo_subset_Icc_self (hq.mem l)⟩

/-- The points of a solution are different. -/
theorem JetData.Sol.pt_injective (hq : D.Sol φ idx S X q) : Function.Injective hq.pt := by
  intro l m hlm
  by_contra hne
  exact hq.ne l m hne (congrArg JetData.Pt.idx hlm) (congrArg JetData.Pt.val hlm)

/-- There are a number `h` and a finite set `Y` of points outside of the closed field `range φ` that
contains all points of the solution outside of this field, such that `X` and the coordinates with
numbers at most `h` of the points of `Y` have over this field at most the rank `#Y * h`, plus one if
`X ∉ range φ`. -/
theorem JetData.Sol.exists_rk_le (hq : D.Sol φ idx S X q) (hA : D.Closed (range φ)) :
    ∃ (h : ℕ) (Y : Finset D.Pt), (∀ P ∈ Y, P.val ∉ range φ) ∧
      (∀ l, q l ∉ range φ → hq.pt l ∈ Y) ∧
      (acl ℝ*).rk (range φ) ({X} ∪ D.E h Y) ≤ Y.card * h + (acl ℝ*).rk (range φ) {X} := by
  classical
  obtain ⟨h, hh⟩ := exists_order_finset (Finset.univ.image S.eqn)
  let L : Finset (Fin n) := {l | q l ∉ range φ}
  have hL : ∀ l, l ∈ L ↔ q l ∉ range φ := by simp [L]
  refine ⟨h, L.image hq.pt, ?_, fun l hl => Finset.mem_image_of_mem _ ((hL l).2 hl), ?_⟩
  · simp only [Finset.forall_mem_image]
    exact fun l hl => (hL l).1 hl
  · have hsub : range φ ⊆ acl ℝ* (range φ) := (acl ℝ*).le_closure _
    have hE : D.E h (L.image hq.pt) = {a | ∃ l ∈ L, ∃ i ≤ h, a = crd D.F (idx l) (q l) i} := by
      ext a
      simp only [JetData.E, jets, mem_ofPred_eq, Finset.exists_mem_image]
      rfl
    rw [hE, Finset.card_image_of_injective _ hq.pt_injective]
    exact rk_le_of_eq_zero D φ idx S.eqn
      (fun a => hh _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
      (fun a m => hsub ⟨_, rfl⟩) S.sel hq.eq_zero hq.minor_ne L
      fun l hl i _ => hsub (hA.jet_mem (hq.pt l) (not_not.1 (mt (hL l).2 hl)) i)

/-- The points of a solution over an element of a closed field are in this field. -/
theorem JetData.Sol.mem_range (hq : D.Sol φ idx S X q) (hA : D.Closed (range φ))
    (hX : X ∈ range φ) (l : Fin n) : q l ∈ range φ := by
  by_contra hl
  obtain ⟨h, Y, hYA, hY, hrk⟩ := hq.exists_rk_le hA
  have h1 : Y.card * h < (acl ℝ*).rk (range φ) (D.E h Y) := hA.lt_rk Y h ⟨_, hY l hl⟩ hYA
  have h2 : (acl ℝ*).rk (range φ) (D.E h Y) ≤ (acl ℝ*).rk (range φ) ({X} ∪ D.E h Y) :=
    (acl_isPregeometry ℝ*).rk_mono ((finite_singleton X).union (jets_finite _ _ Y))
      ((subset_union_right.trans subset_union_right).trans ((acl ℝ*).le_closure _))
  have h3 : (acl ℝ*).rk (range φ) {X} = 0 :=
    ((acl_isPregeometry ℝ*).rk_eq_zero_iff (finite_singleton X)).2
      (singleton_subset_iff.2 ((acl ℝ*).le_closure _ hX))
  omega

/-- The points of a solution over an element `X` outside of a closed field are in the hull of the
field and `X`. -/
theorem JetData.Sol.mem_hull (hq : D.Sol φ idx S X q) (hA : D.Closed (range φ))
    (hX : X ∉ range φ) (l : Fin n) : q l ∈ D.hull (range φ ∪ {X}) := by
  by_cases hl : q l ∈ range φ
  · exact subset_hull _ (Or.inl hl)
  obtain ⟨h, Y, hYA, hY, hrk⟩ := hq.exists_rk_le hA
  have h1 : (acl ℝ*).rk (range φ) {X} ≤ 1 :=
    (ClosureOperator.rk_le_ncard (finite_singleton X)).trans (ncard_singleton X).le
  exact IsGood.mem_hull (acl_isPregeometry ℝ*) hA hX ⟨hYA, hrk.trans (by omega)⟩ _ (hY l hl)

variable (D φ idx S)

/-- The set of all solutions is internal. -/
theorem isInternal_sol : IsInternal {v : Option (Fin n) → ℝ* |
    D.Sol φ idx S (v none) fun l => v (some l)} := by
  have hev (G : MvPolynomial (JVar n) k) : IsInternalFun fun v : Option (Fin n) → ℝ* =>
      jeval φ D.F idx (v none) (fun l => v (some l)) G := by
    refine IsInternalFun.eval₂ φ
      (g := fun w v => jval D.F idx (v none) (fun l => v (some l)) w) (fun w => ?_) G
    rcases w with _ | ⟨l, _ | i⟩
    · exact isInternalFun_apply none
    · exact isInternalFun_apply (some l)
    · exact (isInternalFun_apply (some l)).star (D.f (idx l) i)
  have h1 : IsInternal (⋂ l : Fin n, {v : Option (Fin n) → ℝ* | (D.a (idx l) : ℝ*) < v (some l)} ∩
      {v | v (some l) < (D.b (idx l) : ℝ*)}) := isInternal_iInter fun l =>
    ((isInternalFun_const _).setOf_lt (isInternalFun_apply _)).inter
      ((isInternalFun_apply _).setOf_lt (isInternalFun_const _))
  have h2 : IsInternal (⋂ l : Fin n, ⋂ m : Fin n, {v : Option (Fin n) → ℝ* |
      (l ≠ m ∧ idx l = idx m) → v ∈ {v | v (some l) = v (some m)}ᶜ}) :=
    isInternal_iInter fun l => isInternal_iInter fun m =>
      ((isInternalFun_apply _).setOf_eq (isInternalFun_apply _)).compl.imp _
  have h3 : IsInternal (⋂ a, {v : Option (Fin n) → ℝ* |
      jeval φ D.F idx (v none) (fun l => v (some l)) (S.eqn a) = 0}) :=
    isInternal_iInter fun a => (hev _).setOf_eq (isInternalFun_const 0)
  have h4 := ((hev S.minor).setOf_eq (isInternalFun_const 0)).compl
  have h5 : IsInternal (⋂ G : S.pos, {v : Option (Fin n) → ℝ* |
      0 < jeval φ D.F idx (v none) (fun l => v (some l)) G}) :=
    isInternal_iInter fun G => (isInternalFun_const 0).setOf_lt (hev _)
  convert h1.inter (h2.inter (h3.inter (h4.inter h5))) using 1
  ext v
  simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq, mem_compl_iff]
  exact ⟨fun h => ⟨h.mem, fun l m hlm => h.ne l m hlm.1 hlm.2, h.eq_zero, h.minor_ne,
    fun G => h.pos G G.2⟩, fun h => ⟨h.1, fun l m hl hm => h.2.1 l m ⟨hl, hm⟩, h.2.2.1,
    h.2.2.2.1, fun G hG => h.2.2.2.2 ⟨G, hG⟩⟩⟩

/-- The set of all parameters `X` with a solution is internal. -/
theorem isInternal_exists_sol :
    IsInternal {v : Unit → ℝ* | v () ∈ {X | ∃ q, D.Sol φ idx S X q}} :=
  ((isInternal_sol D φ idx S).preimage (β := Unit ⊕ Fin n)
    (g := fun d v => v (d.elim (Sum.inl ()) Sum.inr)) fun _ => isInternalFun_apply _).exists

variable {D φ idx S}

/-- The set of all parameters `X` with a solution is open. -/
theorem JetData.Sol.exists_nhds (hq : D.Sol φ idx S X q) :
    ∃ η > 0, ∀ X', |X' - X| < η → ∃ q', D.Sol φ idx S X' q' := by
  -- The filter of all neighbourhoods of `(X, q)`.
  let U (δ : ℝ*) : Set (ℝ* × (Fin n → ℝ*)) := {p | |p.1 - X| < δ ∧ ∀ l, |p.2 l - q l| < δ}
  obtain ⟨N, hN⟩ : ∃ N : Filter (ℝ* × (Fin n → ℝ*)), N.HasBasis (fun δ => 0 < δ) U :=
    ⟨_, Filter.hasBasis_biInf_principal' (s := U) (fun δ hδ ε hε => ⟨min δ ε, lt_min hδ hε,
      fun p hp => ⟨hp.1.trans_le (min_le_left _ _), fun l => (hp.2 l).trans_le (min_le_left _ _)⟩,
      fun p hp => ⟨hp.1.trans_le (min_le_right _ _),
        fun l => (hp.2 l).trans_le (min_le_right _ _)⟩⟩) ⟨1, one_pos⟩⟩
  have h1 : ∀ᶠ p in N, ∀ l, p.2 l ∈ Ioo (D.a (idx l) : ℝ*) (D.b (idx l)) := by
    refine Filter.eventually_all.2 fun l => ?_
    filter_upwards [hN.mem_of_mem (sub_pos.2 (hq.mem l).1),
      hN.mem_of_mem (sub_pos.2 (hq.mem l).2)] with p hp hp'
    have h1 := (abs_lt.1 (hp.2 l)).1
    have h2 := (abs_lt.1 (hp'.2 l)).2
    exact ⟨by linarith, by linarith⟩
  have h2 : ∀ᶠ p in N, ∀ l m, l ≠ m → idx l = idx m → p.2 l ≠ p.2 m := by
    refine Filter.eventually_all.2 fun l => Filter.eventually_all.2 fun m => ?_
    by_cases hlm : l ≠ m ∧ idx l = idx m
    · filter_upwards [hN.mem_of_mem (half_pos (abs_pos.2 (sub_ne_zero.2
        (hq.ne l m hlm.1 hlm.2))))] with p hp _ _ heq
      have h1 := abs_lt.1 (hp.2 l)
      have h2 := abs_lt.1 (hp.2 m)
      rw [heq] at h1
      rcases abs_cases (q l - q m) with h | h <;> linarith
    · exact Filter.Eventually.of_forall fun p hl hm => (hlm ⟨hl, hm⟩).elim
  have h3 (G : MvPolynomial (JVar n) k) {δ : ℝ*} (hδ : 0 < δ) :
      ∀ᶠ p in N, |jeval φ D.F idx p.1 p.2 G - jeval φ D.F idx X q G| < δ := by
    obtain ⟨η, hη, h⟩ := continuous_jeval D φ idx (fun l => Ioo_subset_Ioc_self (hq.mem l)) G hδ
    filter_upwards [h1, hN.mem_of_mem hη] with p hp hp'
    exact h p.1 p.2 hp'.1 hp'.2 fun l => Ioo_subset_Icc_self (hp l)
  have h4 : ∀ᶠ p in N, jeval φ D.F idx p.1 p.2 S.minor ≠ 0 := by
    filter_upwards [h3 S.minor (abs_pos.2 hq.minor_ne)] with p hp h0
    rw [h0, zero_sub, abs_neg] at hp
    exact hp.false
  have h5 : ∀ᶠ p in N, ∀ G ∈ S.pos, 0 < jeval φ D.F idx p.1 p.2 G := by
    refine (Filter.eventually_all_finset _).2 fun G hG => ?_
    filter_upwards [h3 G (hq.pos G hG)] with p hp
    linarith [(abs_lt.1 hp).1]
  obtain ⟨δ, hδ, h⟩ := hN.eventually_iff.1 (h1.and (h2.and (h4.and h5)))
  obtain ⟨η, hη, h'⟩ := exists_zero_of_flow D φ idx S.eqn S.minor S.lam S.mul S.flow hq.mem
    hq.eq_zero hq.minor_ne hδ
  refine ⟨min δ η, lt_min hδ hη, fun X' hX' => ?_⟩
  obtain ⟨q', hq', h0⟩ := h' X' (hX'.trans_le (min_le_right _ _))
  obtain ⟨h1, h2, h4, h5⟩ := h (x := (X', q')) ⟨hX'.trans_le (min_le_left _ _), hq'⟩
  exact ⟨q', h1, h2, h0, h4, h5⟩

end GenericJets
