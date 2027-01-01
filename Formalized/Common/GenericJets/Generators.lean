module

public import Formalized.Common.GenericJets.ClosedField
public import Formalized.Common.GenericJets.Countable
public import Formalized.Common.GenericJets.System
public import Mathlib.RingTheory.Ideal.Span
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Polynomial.Basic

/-!
# The equations of a good set of points

Let `A` be the image of a countable field `k` in `ℝ*`, suppose that `A` is closed, and let `X ∉ A`.
Let `p 0, …, p (n - 1)` be the points of a good set for `(A, X)`. So for all large `h` the rank over
`A` of `X` and the coordinates of the points with numbers at most `h` is `n * h + 1`. We show that
these points are a solution over `X` of a system with coefficients in `k` whose equations generate
all relations between the coordinates with numbers at most `h` (`exists_system`).

We say that a polynomial, or a relation that is given by it, has *order* at most `h` if it contains
only the variable for `X` and variables for coordinates with numbers at most `h`.

1. Let `F a` be finitely many generators of the ideal of all polynomials in the coordinates with
   numbers at most `h` that vanish at the points (`exists_generators`). If `h` is replaced by
   `h + 1`, then the same polynomials generate the ideal, because the `n` new coordinates are
   algebraically independent over the old ones (`le_rk_succ`, `mem_span_of_succ`).
2. The matrix of the total derivatives of the `F a` has rank `n` (`exists_minor_ne_zero`). Otherwise
   there is a vector field that is not zero and that does not move `X` (`exists_vectorField`), and
   one gets other zeros of the `F a` over `X` arbitrarily close to the given one. The hull of
   `A ∪ {X}` is countable, so by saturation there is a zero whose points are not all in this hull
   (`exists_zero_notMem`). But the points of this zero are a good set, too (`isGood_of_relations`),
   and therefore they are in the hull.
3. There is a derivation of `ℝ*` that vanishes on `A`, maps `X` to `1` and is compatible with the
   coordinates of the points (`exists_derivation_of_minor`). Cramer's rule gives the vector field of
   the system (`exists_flow_of_minor`).
-/

@[expose] public section

open Set

namespace GenericJets

/-! ### Three lemmas on polynomials and matrices -/

/-- There are only finitely many variables of order at most `h`. -/
private theorem finite_variables (n h : ℕ) : (jvars n h).Finite := by
  refine ((finite_univ (α := Option (Fin n × Fin (h + 1)))).image
    (Option.map fun w => (w.1, (w.2 : ℕ)))).subset fun v hv => ?_
  match v with
  | none => exact ⟨none, mem_univ _, rfl⟩
  | some (l, i) => exact ⟨some (l, ⟨i, Nat.lt_succ_of_le (hv l i rfl)⟩), mem_univ _, rfl⟩

/-- The partial derivatives of a polynomial contain no new variables. -/
private theorem pderiv_mem_supported {σ R : Type*} [CommRing R] {s : Set σ} (v : σ)
    {G : MvPolynomial σ R} (hG : G ∈ MvPolynomial.supported R s) :
    MvPolynomial.pderiv v G ∈ MvPolynomial.supported R s := by
  classical
  refine Algebra.adjoin_induction (p := fun G _ => MvPolynomial.pderiv v G ∈
    MvPolynomial.supported R s) ?_ ?_ ?_ ?_ hG
  · rintro _ ⟨w, -, rfl⟩
    rw [MvPolynomial.pderiv_X, Pi.single_apply]
    split_ifs
    exacts [Subalgebra.one_mem _, Subalgebra.zero_mem _]
  · intro c
    rw [Derivation.map_algebraMap]
    exact Subalgebra.zero_mem _
  · intro a b _ _ ha hb
    rw [map_add]
    exact Subalgebra.add_mem _ ha hb
  · intro a b ha' hb' ha hb
    rw [Derivation.leibniz]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ ha' hb) (Subalgebra.mul_mem _ hb' ha)

/-- If all minors of size `n` of a matrix with `n` rows over an integral domain are zero, then there
is a nontrivial linear relation between the rows. -/
theorem exists_sum_mul_eq_zero_of_det {R : Type*} [CommRing R] [IsDomain R] {n r : ℕ}
    (M : Matrix (Fin n) (Fin r) R) (h : ∀ sel : Fin n → Fin r, (M.submatrix id sel).det = 0) :
    ∃ g : Fin n → R, (∃ l, g l ≠ 0) ∧ ∀ a, ∑ l, g l * M l a = 0 := by
  by_contra hcon
  let K := FractionRing R
  let A : Matrix (Fin n) (Fin r) K := M.map (algebraMap R K)
  have h1 : LinearIndependent R A.row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg l
    by_contra hl
    refine hcon ⟨g, ⟨l, hl⟩, fun a => IsFractionRing.injective R K ?_⟩
    simpa [A, Algebra.smul_def] using congrFun hg a
  have h2 : LinearIndependent K A.row := (LinearIndependent.iff_fractionRing R K).1 h1
  -- `n` of the columns are a basis
  obtain ⟨f, hf, -, hfi⟩ := Submodule.exists_fun_fin_finrank_span_eq K (range A.col)
  have h3 : Module.finrank K (Submodule.span K (range A.col)) = n := by
    rw [Matrix.finrank_span_range_col, h2.rank_matrix, Fintype.card_fin]
  choose sel hsel using hf
  let e : Fin n ≃ Fin (Module.finrank K (Submodule.span K (range A.col))) := finCongr h3.symm
  have h4 : LinearIndependent K (A.submatrix id (sel ∘ e)).col := by
    have h5 : (A.submatrix id (sel ∘ e)).col = f ∘ e := funext fun l => hsel (e l)
    exact h5 ▸ hfi.comp e e.injective
  refine ((Matrix.isUnit_iff_isUnit_det _).1
    (Matrix.linearIndependent_col_iff_isUnit.1 h4)).ne_zero ?_
  rw [← (algebraMap R K).map_det_submatrix, h, map_zero]

/-! ### The generators -/

variable {J : Type} {D : JetData J} {k : Type} [Field k] {φ : k →+* ℝ*} {n : ℕ} {idx : Fin n → J}
  {X : ℝ*} {q : Fin n → ℝ*}

/-- The ideal that is generated by all polynomials of order at most `h` that vanish at `(X, q)` is
generated by finitely many of them. -/
theorem exists_generators (φ : k →+* ℝ*) (idx : Fin n → J) (X : ℝ*) (q : Fin n → ℝ*) (h : ℕ) :
    ∃ (r : ℕ) (F : Fin r → MvPolynomial (JVar n) k),
      (∀ a, F a ∈ MvPolynomial.supported k (jvars n h)) ∧
      (∀ a, jeval φ D.F idx X q (F a) = 0) ∧
      ∀ G ∈ MvPolynomial.supported k (jvars n h), jeval φ D.F idx X q G = 0 →
        G ∈ Ideal.span (range F) := by
  have : Finite (jvars n h) := (finite_variables n h).to_subtype
  let S := MvPolynomial.supported k (jvars n h)
  have : IsNoetherianRing S := isNoetherianRing_of_ringEquiv _
    (MvPolynomial.supportedEquivMvPolynomial (R := k) (jvars n h)).symm.toRingEquiv
  let ev : S →+* ℝ* := (jeval φ D.F idx X q).comp S.val.toRingHom
  obtain ⟨T, hT⟩ := (isNoetherianRing_iff_ideal_fg S).1 ‹_› (RingHom.ker ev)
  refine ⟨T.card, fun a => (T.equivFin.symm a : S), fun a => (T.equivFin.symm a).1.2, fun a => ?_,
    fun G hG hG0 => ?_⟩
  · have h1 : (T.equivFin.symm a : S) ∈ RingHom.ker ev :=
      hT ▸ Ideal.subset_span (T.equivFin.symm a).2
    exact h1
  · have h1 : (⟨G, hG⟩ : S) ∈ Ideal.span (T : Set S) := by
      rw [hT]; exact hG0
    have h2 := Ideal.mem_map_of_mem S.val.toRingHom h1
    rw [Ideal.map_span] at h2
    refine Ideal.span_mono ?_ h2
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨T.equivFin ⟨x, hx⟩, by simp⟩

/-- A polynomial of order at most `h + 1` is a polynomial in the variables with number `h + 1` whose
coefficients are polynomials of order at most `h`. -/
theorem exists_eval₂_eq_of_mem_supported {h : ℕ} {G : MvPolynomial (JVar n) k}
    (hG : G ∈ MvPolynomial.supported k (jvars n (h + 1))) :
    ∃ p : MvPolynomial (Fin n) (MvPolynomial.supported k (jvars n h)),
      p.eval₂ (MvPolynomial.supported k (jvars n h)).val.toRingHom
        (fun l => MvPolynomial.X (some (l, h + 1))) = G := by
  let S := MvPolynomial.supported k (jvars n h)
  let Ξ : MvPolynomial (Fin n) S →ₐ[k] MvPolynomial (JVar n) k :=
    (MvPolynomial.aeval fun l => MvPolynomial.X (some (l, h + 1))).restrictScalars k
  have h1 : MvPolynomial.supported k (jvars n (h + 1)) ≤ Ξ.range := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨v, hv, rfl⟩
    by_cases hv' : v ∈ jvars n h
    · exact ⟨MvPolynomial.C ⟨MvPolynomial.X v, MvPolynomial.X_mem_supported.2 hv'⟩, by simp [Ξ]⟩
    · obtain ⟨l, i, rfl, hi⟩ : ∃ l i, v = some (l, i) ∧ ¬ i ≤ h := by
        simpa [jvars] using hv'
      obtain rfl : i = h + 1 := le_antisymm (hv l i rfl) (not_le.1 hi)
      exact ⟨MvPolynomial.X l, by simp [Ξ]⟩
  exact h1 hG

/-- If the `n` coordinates with number `h + 1` are independent over `X` and the coordinates with
numbers at most `h`, then every relation of order at most `h + 1` follows from the relations of
order at most `h`. -/
theorem mem_span_of_succ {h r : ℕ} {F : Fin r → MvPolynomial (JVar n) k}
    (hF : ∀ G ∈ MvPolynomial.supported k (jvars n h), jeval φ D.F idx X q G = 0 →
      G ∈ Ideal.span (range F))
    (hrk : n ≤ (acl ℝ*).rk
      (range φ ∪ ({X} ∪ {a | ∃ l, ∃ i ≤ h, a = crd D.F (idx l) (q l) i}))
      (range fun l => crd D.F (idx l) (q l) (h + 1)))
    {G : MvPolynomial (JVar n) k} (hG : G ∈ MvPolynomial.supported k (jvars n (h + 1)))
    (hG0 : jeval φ D.F idx X q G = 0) : G ∈ Ideal.span (range F) := by
  obtain ⟨p, rfl⟩ := exists_eval₂_eq_of_mem_supported hG
  let S := MvPolynomial.supported k (jvars n h)
  set W : Set ℝ* := range φ ∪ ({X} ∪ {a | ∃ l, ∃ i ≤ h, a = crd D.F (idx l) (q l) i})
  have hind := algebraicIndependent_of_card_le_rk ((Fintype.card_fin n).trans_le hrk)
  -- the values of the coefficients of `p` are in the field over which we have independence
  have hW (x : S) : jeval φ D.F idx X q x ∈ aclField W := by
    refine jeval_mem_acl D φ idx X q x (fun m => (acl ℝ*).le_closure _ (.inl ⟨_, rfl⟩))
      fun v hv => (acl ℝ*).le_closure _ (.inr ?_)
    have h1 : v ∈ jvars n h := MvPolynomial.mem_supported.1 x.2 hv
    match v with
    | none => exact .inl rfl
    | some (l, i) => exact .inr ⟨l, i, h1 l i rfl, rfl⟩
  let ev : S →+* aclField W :=
    ((jeval φ D.F idx X q).comp S.val.toRingHom).codRestrict (aclField W) hW
  have h1 : MvPolynomial.map ev p = 0 := by
    refine (injective_iff_map_eq_zero _).1 hind _ ?_
    rw [MvPolynomial.hom_eval₂] at hG0
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, ← hG0]
    exact congrArg (fun t => p.eval₂ _ t) (funext fun l => by simp [jval])
  -- so all coefficients are relations of order at most `h`
  have h2 (m) : (p.coeff m : MvPolynomial (JVar n) k) ∈ Ideal.span (range F) := by
    refine hF _ (p.coeff m).2 ?_
    have h3 := congrArg (fun P => P.coeff m) h1
    beta_reduce at h3
    rw [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero] at h3
    exact congrArg Subtype.val h3
  rw [MvPolynomial.eval₂_eq]
  exact Ideal.sum_mem _ fun m _ => Ideal.mul_mem_right _ _ (h2 m)

/-- The coordinates with numbers at most `h` of the points `P l`. -/
private theorem E_image_eq_setOf (P : Fin n → D.Pt) (h : ℕ) :
    D.E h (Finset.univ.image P) = {a | ∃ l, ∃ i ≤ h, a = crd D.F (P l).idx (P l).val i} := by
  ext a
  constructor
  · rintro ⟨Q, hQ, i, hi, rfl⟩
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hQ
    exact ⟨l, i, hi, rfl⟩
  · rintro ⟨l, i, hi, rfl⟩
    exact ⟨P l, Finset.mem_image_of_mem _ (Finset.mem_univ l), i, hi, rfl⟩

/-- The coordinates with number `h + 1` of a good set are independent over the coordinates with
numbers at most `h`. -/
theorem le_rk_succ (hA : D.Closed (range φ)) (hX : X ∉ range φ) {P : Fin n → D.Pt}
    (hP : Function.Injective P) {h : ℕ}
    (hgood : IsGood (acl ℝ*) JetData.Pt.crd (range φ) X h (Finset.univ.image P)) :
    n ≤ (acl ℝ*).rk
      (range φ ∪ ({X} ∪ {a | ∃ l, ∃ i ≤ h, a = crd D.F (P l).idx (P l).val i}))
      (range fun l => crd D.F (P l).idx (P l).val (h + 1)) := by
  have hc := acl_isPregeometry ℝ*
  have h1 := hgood.rk_eq hc hA hX le_rfl
  have h2 := hgood.rk_eq hc hA hX (Nat.le_add_right h 1)
  rw [Finset.card_image_of_injective _ hP, Finset.card_fin] at h1 h2
  have h3 : ({X} ∪ D.E (h + 1) (Finset.univ.image P) : Set ℝ*) =
      {X} ∪ D.E h (Finset.univ.image P) ∪ range fun l => crd D.F (P l).idx (P l).val (h + 1) := by
    rw [E_image_eq_setOf, E_image_eq_setOf, union_assoc]
    congr 1
    ext a
    constructor
    · rintro ⟨l, i, hi, rfl⟩
      rcases Nat.le_succ_iff.1 hi with hi | rfl
      · exact .inl ⟨l, i, hi, rfl⟩
      · exact .inr ⟨l, rfl⟩
    · rintro (⟨l, i, hi, rfl⟩ | ⟨l, rfl⟩)
      · exact ⟨l, i, hi.trans h.le_succ, rfl⟩
      · exact ⟨l, h + 1, le_rfl, rfl⟩
  have h4 := hc.rk_union (A := range φ) (S := {X} ∪ D.E h (Finset.univ.image P))
    ((finite_singleton X).union (jets_finite _ _ _))
    (finite_range fun l => crd D.F (P l).idx (P l).val (h + 1))
  rw [← h3, h1, h2, Nat.mul_succ] at h4
  rw [← E_image_eq_setOf]
  omega

/-! ### The minor -/

/-- If all minors of size `n` of the matrix of the total derivatives are zero at the point `(X, q)`,
then there is a vector field that is not zero at this point, that does not move the parameter, and
along which the values of the `F a` satisfy a homogeneous linear differential equation. -/
theorem exists_vectorField {h r : ℕ} {F : Fin r → MvPolynomial (JVar n) k}
    (hF : ∀ G ∈ MvPolynomial.supported k (jvars n (h + 1)), jeval φ D.F idx X q G = 0 →
      G ∈ Ideal.span (range F))
    (hFh : ∀ a, F a ∈ MvPolynomial.supported k (jvars n h))
    (hdet : ∀ sel : Fin n → Fin r,
      jeval φ D.F idx X q (Matrix.of fun l m => dtot k l (F (sel m))).det = 0) :
    ∃ (lam : Fin n → MvPolynomial (JVar n) k) (mul : Fin r → Fin r → MvPolynomial (JVar n) k),
      (∀ a, ∑ l, lam l * dtot k l (F a) = ∑ b, mul a b * F b) ∧
        ∃ l, jeval φ D.F idx X q (lam l) ≠ 0 := by
  let S := MvPolynomial.supported k (jvars n (h + 1))
  let ev : S →+* ℝ* := (jeval φ D.F idx X q).comp S.val.toRingHom
  let M : Matrix (Fin n) (Fin r) S := fun l a => ⟨dtot k l (F a), dtot_mem_supported l (hFh a)⟩
  -- a linear relation between the rows over the ring of all values of polynomials
  obtain ⟨g, ⟨l, hl⟩, hg⟩ := exists_sum_mul_eq_zero_of_det (M.map ev.rangeRestrict) fun sel => by
    refine Subtype.val_injective ?_
    rw [← ev.rangeRestrict.map_det_submatrix]
    refine Eq.trans ?_ (hdet sel)
    change jeval φ D.F idx X q (S.val.toRingHom _) = _
    rw [S.val.toRingHom.map_det_submatrix]
    rfl
  choose lam hlam using fun l => ev.rangeRestrict_surjective (g l)
  have hsum (a) : ∑ l, (lam l : MvPolynomial (JVar n) k) * dtot k l (F a) ∈
      Ideal.span (range F) := by
    refine hF _ (S.sum_mem fun l _ => S.mul_mem (lam l).2 (M l a).2) ?_
    have h1 := congrArg ev.range.subtype (hg a)
    rw [map_sum, map_zero] at h1
    rw [map_sum, ← h1]
    exact Finset.sum_congr rfl fun l _ => by rw [← hlam l, map_mul, map_mul]; rfl
  choose mul hmul using fun a => Ideal.mem_span_range_iff_exists_fun.1 (hsum a)
  refine ⟨fun l => lam l, mul, fun a => (hmul a).symm, l, fun h1 => hl ?_⟩
  rw [← hlam l]
  exact Subtype.ext h1

/-- Let `T` be an internal set with points `v ≠ q` arbitrarily close to `q`, and let `U i` be
countably many internal sets that contain all points `v ≠ q` close to `q`. Then `T` and all `U i`
have a common point. -/
theorem exists_mem_of_forall_near {β ι : Type*} [Countable ι] {T : Set (β → ℝ*)}
    (hT : IsInternal T) {q : β → ℝ*} (hTq : ∀ δ > 0, ∃ v ∈ T, v ≠ q ∧ ∀ l, |v l - q l| < δ)
    {U : ι → Set (β → ℝ*)} (hU : ∀ i, IsInternal (U i))
    (hUq : ∀ i, ∃ δ > 0, ∀ v, v ≠ q → (∀ l, |v l - q l| < δ) → v ∈ U i) :
    ∃ v ∈ T, ∀ i, v ∈ U i := by
  classical
  choose δ hδ hUδ using hUq
  obtain ⟨v, hv⟩ := IsInternal.exists_mem_of_countable (S := fun i : Option ι => i.elim T U)
    (fun i => by cases i; exacts [hT, hU _]) fun s => by
    obtain ⟨ε, hε, hs⟩ : ∃ ε : ℝ*, 0 < ε ∧ ∀ i, some i ∈ s → ε ≤ δ i := by
      induction s using Finset.induction_on with
      | empty => exact ⟨1, one_pos, by simp⟩
      | insert i s _ ih =>
        obtain ⟨ε, hε, hs⟩ := ih
        refine ⟨min ε (i.elim 1 δ), lt_min hε (by cases i; exacts [one_pos, hδ _]), fun m hm => ?_⟩
        rcases Finset.mem_insert.1 hm with rfl | hm
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (hs m hm)
    obtain ⟨v, hvT, hvq, hv⟩ := hTq ε hε
    refine ⟨v, fun i hi => ?_⟩
    cases i with
    | none => exact hvT
    | some i => exact hUδ i v hvq fun l => (hv l).trans_le (hs i hi)
  exact ⟨v, hv none, fun i => hv (some i)⟩

/-- Suppose that the polynomials `F a` have over `X` zeros `q' ≠ q` arbitrarily close to `q`. Then
they have a zero over `X` with points that are in the interior of the intervals, pairwise different
and outside of the image of `k`, and that are not all in the countable set `N`. -/
theorem exists_zero_notMem [Countable k] {N : Set ℝ*} (hN : N.Countable) {r : ℕ}
    {F : Fin r → MvPolynomial (JVar n) k}
    (hq : ∀ l, q l ∈ Ioo (D.a (idx l) : ℝ*) (D.b (idx l)))
    (hne : ∀ l m, l ≠ m → idx l = idx m → q l ≠ q m) (hqA : ∀ l, q l ∉ range φ)
    (hzero : ∀ δ > 0, ∃ q' : Fin n → ℝ*, q' ≠ q ∧ (∀ l, |q' l - q l| < δ) ∧
      ∀ a, jeval φ D.F idx X q' (F a) = 0) :
    ∃ v : Fin n → ℝ*, (∀ l, v l ∈ Ioo (D.a (idx l) : ℝ*) (D.b (idx l))) ∧
      (∀ l m, l ≠ m → idx l = idx m → v l ≠ v m) ∧ (∀ l, v l ∉ range φ) ∧
      (∀ a, jeval φ D.F idx X v (F a) = 0) ∧ ∃ l, v l ∉ N := by
  classical
  have := hN.to_subtype
  have hval (w : JVar n) : IsInternalFun fun v : Fin n → ℝ* => jval D.F idx X v w := by
    match w with
    | none => exact isInternalFun_const X
    | some (l, 0) => exact isInternalFun_apply l
    | some (l, i + 1) => exact (isInternalFun_apply l).star (D.f (idx l) i)
  let T : Set (Fin n → ℝ*) := ⋂ a, {v | jeval φ D.F idx X v (F a) = 0}
  have hT : IsInternal T := isInternal_iInter fun a =>
    (IsInternalFun.eval₂ φ hval (F a)).setOf_eq (isInternalFun_const 0)
  -- the countably many other conditions; all of them hold close to `q`, except at `q` itself
  let U : (Fin n ⊕ Fin n × Fin n) ⊕ (Fin n × k ⊕ (Fin n → N)) → Set (Fin n → ℝ*) := Sum.elim
    (Sum.elim (fun l => {v | (D.a (idx l) : ℝ*) < v l} ∩ {v | v l < D.b (idx l)})
      fun p => {v | p.1 ≠ p.2 ∧ idx p.1 = idx p.2 → v ∈ {v | v p.1 = v p.2}ᶜ})
    (Sum.elim (fun p => {v | v p.1 = φ p.2}ᶜ) fun ν => (⋂ l, {v | v l = ν l})ᶜ)
  have hU (i) : IsInternal (U i) := by
    rcases i with (l | p) | (p | ν)
    · exact ((isInternalFun_const _).setOf_lt (isInternalFun_apply l)).inter
        ((isInternalFun_apply l).setOf_lt (isInternalFun_const _))
    · exact ((isInternalFun_apply p.1).setOf_eq (isInternalFun_apply p.2)).compl.imp _
    · exact ((isInternalFun_apply p.1).setOf_eq (isInternalFun_const _)).compl
    · exact (isInternal_iInter fun l =>
        (isInternalFun_apply l).setOf_eq (isInternalFun_const _)).compl
  obtain ⟨v, hvT, hv⟩ := exists_mem_of_forall_near hT (q := q) (fun δ hδ => by
    obtain ⟨q', h1, h2, h3⟩ := hzero δ hδ
    exact ⟨q', mem_iInter.2 h3, h1, h2⟩) hU fun i => by
      rcases i with (l | ⟨l, m⟩) | (⟨l, c⟩ | ν)
      · refine ⟨min (q l - D.a (idx l)) (D.b (idx l) - q l), lt_min (sub_pos.2 (hq l).1)
          (sub_pos.2 (hq l).2), fun v _ hv => ?_⟩
        have h1 := abs_lt.1 ((hv l).trans_le (min_le_left _ _))
        have h2 := abs_lt.1 ((hv l).trans_le (min_le_right _ _))
        exact ⟨show (D.a (idx l) : ℝ*) < v l by linarith, show v l < D.b (idx l) by linarith⟩
      · by_cases h : l ≠ m ∧ idx l = idx m
        · refine ⟨|q l - q m| / 2, half_pos (abs_pos.2 (sub_ne_zero.2 (hne l m h.1 h.2))),
            fun v _ hv _ hvv => ?_⟩
          have h1 := abs_sub_le (q l) (v l) (q m)
          have h2 := hv l
          have h3 := hv m
          rw [abs_sub_comm (q l) (v l)] at h1
          rw [← show v l = v m from hvv] at h3
          linarith
        · exact ⟨1, one_pos, fun v _ _ h' => absurd h' h⟩
      · refine ⟨|φ c - q l|, abs_pos.2 (sub_ne_zero.2 fun h => hqA l ⟨c, h⟩), fun v _ hv hvc => ?_⟩
        have h1 := hv l
        rw [show v l = φ c from hvc] at h1
        exact lt_irrefl _ h1
      · by_cases h : (fun l => (ν l : ℝ*)) = q
        · exact ⟨1, one_pos, fun v hvq _ hvν => hvq (h ▸ funext fun l => mem_iInter.1 hvν l)⟩
        · obtain ⟨l, hl⟩ := Function.ne_iff.1 h
          refine ⟨|ν l - q l|, abs_pos.2 (sub_ne_zero.2 hl), fun v _ hv hvν => ?_⟩
          have h1 := hv l
          rw [show v l = ν l from mem_iInter.1 hvν l] at h1
          exact lt_irrefl _ h1
  refine ⟨v, fun l => hv (.inl (.inl l)), fun l m h1 h2 => hv (.inl (.inr (l, m))) ⟨h1, h2⟩,
    fun l ⟨c, hc⟩ => hv (.inr (.inl (l, c))) hc.symm, mem_iInter.1 hvT, ?_⟩
  by_contra! h
  exact hv (.inr (.inr fun l => ⟨v l, h l⟩)) (mem_iInter.2 fun l => rfl)

/-- The values of the variables of order at most `h` are `X` and the coordinates with numbers at
most `h`. -/
private theorem jval_image_jvars (P : Fin n → D.Pt) (X : ℝ*) (h : ℕ) :
    jval D.F (fun l => (P l).idx) X (fun l => (P l).val) '' jvars n h =
      {X} ∪ D.E h (Finset.univ.image P) := by
  rw [E_image_eq_setOf]
  ext a
  constructor
  · rintro ⟨v, hv, rfl⟩
    match v with
    | none => exact .inl rfl
    | some (l, i) => exact .inr ⟨l, i, hv l i rfl, rfl⟩
  · rintro (rfl | ⟨l, i, hi, rfl⟩)
    · exact ⟨none, fun l i h => (Option.some_ne_none _ h.symm).elim, rfl⟩
    · exact ⟨some (l, i), fun m j h => by cases h; exact hi, rfl⟩

/-- Let the points `P l` be a good set. Let the points `Q l` be pairwise different and outside of
the image of `k`, and suppose that they satisfy all relations of order at most `h` between `X` and
the coordinates of the points `P l`. Then the points `Q l` are a good set. -/
theorem isGood_of_relations {P Q : Fin n → D.Pt} (hQ : Function.Injective Q)
    (hQA : ∀ l, (Q l).val ∉ range φ) {h : ℕ}
    (hgood : IsGood (acl ℝ*) JetData.Pt.crd (range φ) X h (Finset.univ.image P))
    (hrel : ∀ G ∈ MvPolynomial.supported k (jvars n h),
      jeval φ D.F (fun l => (P l).idx) X (fun l => (P l).val) G = 0 →
        jeval φ D.F (fun l => (Q l).idx) X (fun l => (Q l).val) G = 0) :
    IsGood (acl ℝ*) JetData.Pt.crd (range φ) X h (Finset.univ.image Q) := by
  refine ⟨fun R hR => ?_, ?_⟩
  · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hR
    exact hQA l
  · have h1 := rk_image_le_of_relations φ (finite_variables n h) hrel
    rw [jval_image_jvars, jval_image_jvars] at h1
    refine h1.trans (hgood.rk_le.trans ?_)
    rw [Finset.card_image_of_injective _ hQ]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right h Finset.card_image_le) 1

/-- The matrix of the total derivatives of the generators has a minor of size `n` that is not
zero at the points. -/
theorem exists_minor_ne_zero [Countable J] [Countable k] (hD : D.IsGeneric)
    (hA : D.Closed (range φ)) (hX : X ∉ range φ) {P : Fin n → D.Pt} (hP : Function.Injective P)
    {h : ℕ} (hgood : IsGood (acl ℝ*) JetData.Pt.crd (range φ) X h (Finset.univ.image P)) {r : ℕ}
    {F : Fin r → MvPolynomial (JVar n) k}
    (hF0 : ∀ a, jeval φ D.F (fun l => (P l).idx) X (fun l => (P l).val) (F a) = 0)
    (hF : ∀ G ∈ MvPolynomial.supported k (jvars n (h + 1)),
      jeval φ D.F (fun l => (P l).idx) X (fun l => (P l).val) G = 0 → G ∈ Ideal.span (range F))
    (hFh : ∀ a, F a ∈ MvPolynomial.supported k (jvars n h)) :
    ∃ sel : Fin n → Fin r, jeval φ D.F (fun l => (P l).idx) X (fun l => (P l).val)
      (Matrix.of fun l m => dtot k l (F (sel m))).det ≠ 0 := by
  by_contra! hdet
  obtain ⟨lam, mul, hflow, hlam⟩ := exists_vectorField hF hFh hdet
  have hPA (l) : (P l).val ∉ range φ :=
    hgood.notMem _ (Finset.mem_image_of_mem _ (Finset.mem_univ l))
  have hPI (l) := mem_Ioo_of_notMem hA (P l) (hPA l)
  -- a zero of the `F a` that is not in the countable hull
  obtain ⟨v, hvI, hvne, hvA, hv0, l, hl⟩ := exists_zero_notMem (F := F) (X := X)
    (hD.countable_hull D ((countable_range φ).union (countable_singleton X))) hPI
    (fun l m hlm h1 h2 => hlm (hP (JetData.Pt.ext h1 h2))) hPA fun δ hδ =>
      exists_ne_zero_of_flow D φ _ F lam mul hflow hPI hF0 hlam hδ
  -- its points are a good set
  let Q (l : Fin n) : D.Pt := ⟨(P l).idx, v l, Ioo_subset_Icc_self (hvI l)⟩
  have hQ : Function.Injective Q := fun l m hlm => by
    have h1 : (Q l).idx = (Q m).idx := congrArg _ hlm
    have h2 : (Q l).val = (Q m).val := congrArg _ hlm
    by_contra h3
    exact hvne l m h3 h1 h2
  have hQgood := isGood_of_relations hQ hvA hgood fun G hG hG0 => by
    rw [← RingHom.mem_ker]
    refine Ideal.span_le.2 ?_ (hF G (supported_jvars_mono h.le_succ hG) hG0)
    rintro _ ⟨a, rfl⟩
    exact hv0 a
  exact hl (hQgood.mem_hull (acl_isPregeometry ℝ*) hA hX (Q l)
    (Finset.mem_image_of_mem _ (Finset.mem_univ l)))

/-! ### The vector field -/

/-- Let the minor of the total derivatives be different from zero at the zero `(X, q)` of the `F a`.
Then a derivation that vanishes on the coefficients and on `X`, and that is compatible with the
coordinates of the points, vanishes on the points. -/
theorem derivation_eq_zero_of_minor {h r : ℕ} {F : Fin r → MvPolynomial (JVar n) k}
    (hF0 : ∀ a, jeval φ D.F idx X q (F a) = 0)
    (hFh : ∀ a, F a ∈ MvPolynomial.supported k (jvars n h)) {sel : Fin n → Fin r}
    (hsel : jeval φ D.F idx X q (Matrix.of fun l m => dtot k l (F (sel m))).det ≠ 0)
    (δ : Derivation ℚ ℝ* ℝ*) (hφ : ∀ c, δ (φ c) = 0) (hX : δ X = 0)
    (hδ : ∀ l, ∀ i < h,
      δ (crd D.F (idx l) (q l) (i + 1)) = crd D.F (idx l) (q l) (i + 2) * δ (q l)) (l : Fin n) :
    δ (q l) = 0 := by
  have h1 (a) : ∑ l, δ (q l) * jeval φ D.F idx X q (dtot k l (F a)) = 0 := by
    have h2 := derivation_jeval D φ idx X q δ (hFh a) (fun m => hφ _) Finset.univ
      (fun l hl => absurd (Finset.mem_univ l) hl) fun l _ => hδ l
    rw [hF0, map_zero, hX, zero_mul, zero_add] at h2
    exact h2.symm
  rw [RingHom.map_det] at hsel
  exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero hsel (v := fun l => δ (q l))
    (funext fun m => h1 (sel m))) l

/-- There is a derivation of `ℝ*` that vanishes on the image of `k`, maps `X` to `1` and is
compatible with the coordinates of the points of the good set. For the proof consider the
derivations that vanish on the image of `k`. Their restrictions to `X` and the coordinates form a
space of dimension `n * h + 1`. This is also the number of the conditions, and by
`derivation_eq_zero_of_minor` only `0` satisfies the homogeneous conditions. -/
theorem exists_derivation_of_minor (hA : D.Closed (range φ)) (hX : X ∉ range φ) {P : Fin n → D.Pt}
    (hP : Function.Injective P) {h : ℕ}
    (hgood : IsGood (acl ℝ*) JetData.Pt.crd (range φ) X h (Finset.univ.image P)) {r : ℕ}
    {F : Fin r → MvPolynomial (JVar n) k}
    (hF0 : ∀ a, jeval φ D.F (fun l => (P l).idx) X (fun l => (P l).val) (F a) = 0)
    (hFh : ∀ a, F a ∈ MvPolynomial.supported k (jvars n h)) {sel : Fin n → Fin r}
    (hsel : jeval φ D.F (fun l => (P l).idx) X (fun l => (P l).val)
      (Matrix.of fun l m => dtot k l (F (sel m))).det ≠ 0) :
    ∃ δ : Derivation ℚ ℝ* ℝ*, (∀ c, δ (φ c) = 0) ∧ δ X = 1 ∧
      ∀ l, ∀ i < h, δ (crd D.F (P l).idx (P l).val (i + 1)) =
        crd D.F (P l).idx (P l).val (i + 2) * δ (P l).val := by
  have hc := acl_isPregeometry ℝ*
  have hrk := hgood.rk_eq hc hA hX le_rfl
  rw [Finset.card_image_of_injective _ hP, Finset.card_fin] at hrk
  obtain ⟨t, d, ht, hd, hdt⟩ := exists_derivations (range φ)
    ((finite_singleton X).union (jets_finite JetData.Pt.crd (fun _ => h) (Finset.univ.image P)))
  -- the derivations `δ α` that vanish on the image of `k`
  let δ := Fintype.linearCombination ℝ* d
  have hδ (α x) : δ α x = ∑ i, α i * d i x := by
    change (∑ i, α i • d i) x = _
    rw [sum_apply]
    rfl
  have hφ (α c) : δ α (φ c) = 0 := by
    rw [hδ]
    exact Finset.sum_eq_zero fun i _ => by rw [hd i _ ((acl ℝ*).le_closure _ ⟨c, rfl⟩), mul_zero]
  -- the conditions
  let ev (x : ℝ*) : Derivation ℚ ℝ* ℝ* →ₗ[ℝ*] ℝ* :=
    { toFun := fun δ => δ x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let cond : Derivation ℚ ℝ* ℝ* →ₗ[ℝ*] (Option (Fin n × Fin h) → ℝ*) := LinearMap.pi fun v =>
    v.elim (ev X) fun w => ev (crd D.F (P w.1).idx (P w.1).val (w.2 + 1)) -
      crd D.F (P w.1).idx (P w.1).val (w.2 + 2) • ev (P w.1).val
  have hinj : Function.Injective (cond ∘ₗ δ) := by
    refine (injective_iff_map_eq_zero _).2 fun α hα => funext fun m => ?_
    have h1 (v) : cond (δ α) v = 0 := congrFun hα v
    have hX0 : δ α X = 0 := h1 none
    have hcrd : ∀ l, ∀ i < h, δ α (crd D.F (P l).idx (P l).val (i + 1)) =
        crd D.F (P l).idx (P l).val (i + 2) * δ α (P l).val :=
      fun l i hi => sub_eq_zero.1 (h1 (some (l, ⟨i, hi⟩)))
    have hP0 (l) : δ α (P l).val = 0 :=
      derivation_eq_zero_of_minor hF0 hFh hsel (δ α) (hφ α) hX0 hcrd l
    have h2 : δ α (t m) = 0 := by
      rcases ht m with h3 | ⟨Q, hQ, i, hi, h3⟩
      · rw [h3]; exact hX0
      · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hQ
        rw [h3]
        cases i with
        | zero => exact hP0 l
        | succ i => exact (hcrd l i hi).trans (by rw [hP0 l, mul_zero])
    rwa [hδ, Finset.sum_eq_single m (fun i _ hi => by rw [hdt, ite_eq_right hi, mul_zero])
      (fun h3 => absurd (Finset.mem_univ m) h3), hdt, ite_eq_left rfl, mul_one] at h2
  obtain ⟨α, hα⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Module.finrank_fin_fun, hrk]; simp)).1 hinj fun v => v.elim 1 fun _ => 0
  exact ⟨δ α, hφ α, congrFun hα none, fun l i hi => sub_eq_zero.1 (congrFun hα (some (l, ⟨i, hi⟩)))⟩

/-- The vector field of the system. If the minor `Δ` of the total derivatives is not zero at the
points, then there are polynomials `lam l` such that the values of the `F a` satisfy a homogeneous
linear differential equation along the vector field `(X, q)' = (Δ, lam)`. -/
theorem exists_flow_of_minor (hA : D.Closed (range φ)) (hX : X ∉ range φ) {P : Fin n → D.Pt}
    (hP : Function.Injective P) {h : ℕ}
    (hgood : IsGood (acl ℝ*) JetData.Pt.crd (range φ) X h (Finset.univ.image P)) {r : ℕ}
    {F : Fin r → MvPolynomial (JVar n) k}
    (hF0 : ∀ a, jeval φ D.F (fun l => (P l).idx) X (fun l => (P l).val) (F a) = 0)
    (hF : ∀ G ∈ MvPolynomial.supported k (jvars n (h + 1)),
      jeval φ D.F (fun l => (P l).idx) X (fun l => (P l).val) G = 0 → G ∈ Ideal.span (range F))
    (hFh : ∀ a, F a ∈ MvPolynomial.supported k (jvars n h)) {sel : Fin n → Fin r}
    (hsel : jeval φ D.F (fun l => (P l).idx) X (fun l => (P l).val)
      (Matrix.of fun l m => dtot k l (F (sel m))).det ≠ 0) :
    ∃ (lam : Fin n → MvPolynomial (JVar n) k) (mul : Fin r → Fin r → MvPolynomial (JVar n) k),
      ∀ a, (Matrix.of fun l m => dtot k l (F (sel m))).det * MvPolynomial.pderiv none (F a) +
        ∑ l, lam l * dtot k l (F a) = ∑ b, mul a b * F b := by
  obtain ⟨δ, hφ, hδX, hδ⟩ := exists_derivation_of_minor hA hX hP hgood hF0 hFh hsel
  -- everything happens in the ring of all polynomials of order at most `h + 1`
  let S := MvPolynomial.supported k (jvars n (h + 1))
  let ev : S →+* ℝ* := (jeval φ D.F (fun l => (P l).idx) X fun l => (P l).val).comp S.val.toRingHom
  let p (a : Fin r) : S := ⟨MvPolynomial.pderiv none (F a),
    pderiv_mem_supported none (supported_jvars_mono h.le_succ (hFh a))⟩
  let d (l : Fin n) (a : Fin r) : S := ⟨dtot k l (F a), dtot_mem_supported l (hFh a)⟩
  let N : Matrix (Fin n) (Fin n) S := .of fun l m => d l (sel m)
  have hdet : (N.det : MvPolynomial (JVar n) k) =
      (Matrix.of fun l m => dtot k l (F (sel m))).det := S.val.toRingHom.map_det N
  -- the derivatives of the relations
  have h1 (a) : ev (p a) + ∑ l, δ (P l).val * ev (d l a) = 0 := by
    have h2 := derivation_jeval D φ (fun l => (P l).idx) X (fun l => (P l).val) δ (hFh a)
      (fun m => hφ _) Finset.univ (fun l hl => absurd (Finset.mem_univ l) hl) fun l _ => hδ l
    rw [hF0, map_zero, hδX, one_mul] at h2
    exact h2.symm
  -- Cramer's rule
  let lam : Fin n → S := Matrix.vecMul (fun m => -p (sel m)) N.adjugate
  have hlam (l) : ev (lam l) = ev N.det * δ (P l).val := by
    have h2 : (ev ∘ fun m => -p (sel m)) = Matrix.vecMul (fun l => δ (P l).val) (N.map ev) :=
      funext fun m => by
        rw [Function.comp_apply, map_neg]
        exact neg_eq_of_add_eq_zero_right (h1 (sel m))
    rw [RingHom.map_vecMul, h2, Matrix.vecMul_vecMul, ← Matrix.map_mul, Matrix.mul_adjugate]
    simp [Matrix.vecMul, dotProduct, Matrix.one_apply, apply_ite ev, mul_comm]
  have hsum (a) : (N.det : MvPolynomial (JVar n) k) * MvPolynomial.pderiv none (F a) +
      ∑ l, (lam l : MvPolynomial (JVar n) k) * dtot k l (F a) ∈ Ideal.span (range F) := by
    have h2 : ev (N.det * p a + ∑ l, lam l * d l a) = 0 := by
      rw [map_add, map_mul, map_sum]
      simp only [map_mul, hlam, mul_assoc]
      rw [← Finset.mul_sum, ← mul_add, h1, mul_zero]
    have h3 := hF _ (N.det * p a + ∑ l, lam l * d l a).2 h2
    rwa [S.coe_add, S.coe_mul, AddSubmonoidClass.coe_finsetSum] at h3
  choose mul hmul using fun a => Ideal.mem_span_range_iff_exists_fun.1 (hsum a)
  exact ⟨fun l => lam l, mul, fun a => by rw [← hdet]; exact (hmul a).symm⟩

/-! ### The system -/

/-- A good set of points is a solution of a system whose equations generate all relations between
the coordinates with numbers at most `h`. Finitely many inequalities that hold at the points can be
added to the system. -/
theorem exists_system [Countable J] [Countable k] (hD : D.IsGeneric) (hA : D.Closed (range φ))
    (hX : X ∉ range φ) {P : Fin n → D.Pt} (hP : Function.Injective P) {h : ℕ}
    (hgood : IsGood (acl ℝ*) JetData.Pt.crd (range φ) X h (Finset.univ.image P))
    (pos : Finset (MvPolynomial (JVar n) k))
    (hpos : ∀ G ∈ pos, 0 < jeval φ D.F (fun l => (P l).idx) X (fun l => (P l).val) G) :
    ∃ S : System k n, S.pos = pos ∧
      D.Sol φ (fun l => (P l).idx) S X (fun l => (P l).val) ∧
      ∀ G ∈ MvPolynomial.supported k (jvars n h),
        jeval φ D.F (fun l => (P l).idx) X (fun l => (P l).val) G = 0 →
          G ∈ Ideal.span (range S.eqn) := by
  obtain ⟨r, F, hFh, hF0, hF⟩ := exists_generators (D := D) φ (fun l => (P l).idx) X
    (fun l => (P l).val) h
  have hF' : ∀ G ∈ MvPolynomial.supported k (jvars n (h + 1)),
      jeval φ D.F (fun l => (P l).idx) X (fun l => (P l).val) G = 0 → G ∈ Ideal.span (range F) :=
    fun G hG hG0 => mem_span_of_succ hF (le_rk_succ hA hX hP hgood) hG hG0
  obtain ⟨sel, hsel⟩ := exists_minor_ne_zero hD hA hX hP hgood hF0 hF' hFh
  obtain ⟨lam, mul, hflow⟩ := exists_flow_of_minor hA hX hP hgood hF0 hF' hFh hsel
  refine ⟨⟨r, F, sel, lam, mul, hflow, pos⟩, rfl, ⟨fun l => ?_, fun l m hlm h1 h2 => ?_, hF0, hsel,
    hpos⟩, hF⟩
  · exact mem_Ioo_of_notMem hA (P l)
      (hgood.notMem _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)))
  · exact hlm (hP (JetData.Pt.ext h1 h2))

end GenericJets
