module

public import Formalized.P0095.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Formalized.P0095.Dimension
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Data.List.FinRange
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.RingTheory.AdjoinRoot

/-!
# P0095: symmetric minimal fields are algebraically closed

Let `K` be a minimal field in which the quantifier "for all but finitely many" commutes with itself
(`P0095.Symm`). Then `K` is algebraically closed (`P0095.isAlgClosed_of_symm`). This is a theorem of
K. Krupiński, P. Tanović and F. O. Wagner (*Around Podewski's conjecture*, Fund. Math. 222 (2013),
175–193, Theorem 1). There is no assumption on the characteristic. The proof is similar to the one
in the paper. Suppose that `K` is not algebraically closed.

1. There is a proper finite extension `L` of `K` such that all elements of `L` outside of `K` have
   the same degree over `K`, namely `n = [L : K]` (`P0095.exists_extension`).
2. Let `Y` be the set of all pairs `(z, a)` such that `z` is an element of `L` outside of `K`, and
   `a` is the list of the coefficients of its minimal polynomial. The elements of `L` are described
   by `n`-tuples from `K`, and so `Y` is a definable set of pairs of `n`-tuples.
3. A generic `z` occurs in a pair of `Y` (`P0095.gen_param_notMem`), and every `a` occurs in only
   finitely many pairs. By the results on the dimension, a generic `a` occurs in a pair of `Y`
   (`P0095.gen_image`). So the generic monic polynomial of degree `n` over `K` is irreducible
   (`P0095.exists_gen_irreducible`).
4. But the generic monic polynomial of degree `n` over `K` has a root in `K`
   (`P0095.gen_exists_root`), because a polynomial that is not constant takes all but finitely many
   values. This is a contradiction.

There are two differences from the paper.

* The paper does not use a dimension. It omits the constant coefficient and considers the pairs
  `(z, e)`, where `e` is an `(n - 1)`-tuple, such that for some `c` in `K` the monic polynomial with
  the coefficients `e` and the constant coefficient `c` has the root `z` and has no root in `K`. For
  given `e` there are only finitely many such `c`, by the argument in step 4, and so there are only
  finitely many such `z`. But every element `z` of `L` outside of `K` occurs in a pair. This
  contradicts the lemma of the paper that is quoted in `Formalized.P0095.Dimension`.
* The paper describes the elements of `L` by their coordinates with respect to a basis. Here an
  element `α` of `L` outside of `K` is fixed, and the tuple `(a₁, …, aₙ)` describes the element
  `(α ^ n + a₁ * α ^ (n - 1) + ⋯ + aₙ) * α`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Ring Filter Polynomial

universe u

namespace P0095

/-! ### Monic polynomials are given by lists of coefficients -/

section MonicPoly

variable {K : Type*} [Field K]

/-- The monic polynomial `X ^ n + a₁ * X ^ (n - 1) + ⋯ + aₙ`, where `a = [a₁, …, aₙ]`. -/
noncomputable def monicPoly (a : List K) : K[X] := a.foldl (fun f c => f * X + C c) 1

theorem monicPoly_nil : monicPoly ([] : List K) = 1 := rfl

theorem monicPoly_append (a : List K) (c : K) :
    monicPoly (a ++ [c]) = monicPoly a * X + C c := by
  simp [monicPoly]

theorem monic_monicPoly (a : List K) : (monicPoly a).Monic := by
  induction a using List.reverseRecOn with
  | nil => exact monic_one
  | append_singleton a c ih =>
    rw [monicPoly_append, Monic, leadingCoeff, natDegree_add_C, natDegree_mul_X ih.ne_zero,
      coeff_add, coeff_mul_X, coeff_C_succ, add_zero]
    exact ih

theorem natDegree_monicPoly (a : List K) : (monicPoly a).natDegree = a.length := by
  induction a using List.reverseRecOn with
  | nil => simp [monicPoly_nil]
  | append_singleton a c ih =>
    rw [monicPoly_append, natDegree_add_C, natDegree_mul_X (monic_monicPoly a).ne_zero, ih]
    simp

theorem exists_monicPoly_eq {f : K[X]} (hf : f.Monic) : ∃ a : List K, monicPoly a = f := by
  induction hn : f.natDegree generalizing f with
  | zero => exact ⟨[], (hf.natDegree_eq_zero.1 hn).symm⟩
  | succ n ih =>
    have hdeg : f.divX.natDegree = n := by rw [natDegree_divX_eq_natDegree_tsub_one, hn]; rfl
    have hmon : f.divX.Monic := by
      rw [Monic, leadingCoeff, hdeg, coeff_divX, ← hn]
      exact hf
    obtain ⟨a, ha⟩ := ih hmon hdeg
    exact ⟨a ++ [f.coeff 0], by rw [monicPoly_append, ha, divX_mul_X_add]⟩

theorem monicPoly_injective : Function.Injective (monicPoly : List K → K[X]) := by
  intro a a' h
  have hlen := congrArg natDegree h
  rw [natDegree_monicPoly, natDegree_monicPoly] at hlen
  induction a using List.reverseRecOn generalizing a' with
  | nil => exact (List.length_eq_zero_iff.1 hlen.symm).symm
  | append_singleton a c ih =>
    rcases List.eq_nil_or_concat' a' with rfl | ⟨a', c', rfl⟩
    · simp at hlen
    · rw [monicPoly_append, monicPoly_append] at h
      obtain rfl : c = c' := by simpa using congrArg (fun f : K[X] => f.coeff 0) h
      rw [ih (mul_right_cancel₀ X_ne_zero (add_right_cancel h)) (by simpa using hlen)]

end MonicPoly

/-! ### Definable functions with values in an extension of the field -/

section DefVec

variable {K : Type u} [Field K] [CompatibleRing K] {α β V : Type*} [AddCommGroup V] [Module K V]

/-- A function with values in a vector space over `K` is definable if its composition with every
linear form is definable. If the space has finite dimension, this means that the coordinates of the
function with respect to a basis are definable. -/
def DefVec (F : (α → K) → V) : Prop := ∀ φ : V →ₗ[K] K, DefFun fun v => φ (F v)

theorem defVec_const (w : V) : DefVec fun _ : α → K => w := fun φ => defFun_const (φ w)

theorem DefVec.add {F G : (α → K) → V} (hF : DefVec F) (hG : DefVec G) :
    DefVec fun v => F v + G v := fun φ => by
  simpa only [map_add] using defFun_add (hF φ) (hG φ)

/-- Renaming the variables of a definable function. -/
theorem DefVec.relabel {F : (α → K) → V} (hF : DefVec F) (g : α → β) :
    DefVec fun v : β → K => F (v ∘ g) := fun φ => defFun_relabel (hF φ) g

theorem DefVec.def_eq [FiniteDimensional K V] {F G : (α → K) → V} (hF : DefVec F)
    (hG : DefVec G) : Def {v | F v = G v} := by
  have h (v : α → K) : F v = G v ↔ ∀ i, (Module.finBasis K V).coord i (F v) =
      (Module.finBasis K V).coord i (G v) := (Module.finBasis K V).ext_elem_iff
  simp only [h, Set.ofPred_forall]
  exact Set.definable_iInter_of_finite fun i => P0095.def_eq (hF _) (hG _)

variable {L : Type*} [Field L] [Algebra K L]

theorem defVec_algebraMap {f : (α → K) → K} (hf : DefFun f) :
    DefVec fun v => algebraMap K L (f v) := fun φ => by
  simpa only [Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul] using
    defFun_mul hf (defFun_const (φ 1))

theorem DefVec.mul [FiniteDimensional K L] {F G : (α → K) → L} (hF : DefVec F) (hG : DefVec G) :
    DefVec fun v => F v * G v := fun φ => by
  let b := Module.finBasis K L
  have h (v : α → K) : φ (F v * G v) =
      ∑ i, b.coord i (F v) * (φ ∘ₗ LinearMap.mulLeft K (b i)) (G v) := by
    conv_lhs => rw [← b.sum_repr (F v), Finset.sum_mul, map_sum]
    simp
  simp only [h]
  exact defFun_sum _ fun i _ => defFun_mul (hF _) (hG _)

/-- The value of the monic polynomial with variable coefficients at a definable function is a
definable function. -/
theorem DefVec.aeval_monicPoly [FiniteDimensional K L] {F : (α → K) → L} (hF : DefVec F)
    (s : List α) : DefVec fun v => aeval (F v) (monicPoly (s.map v)) := by
  induction s using List.reverseRecOn with
  | nil => simpa [monicPoly_nil] using defVec_const (α := α) (1 : L)
  | append_singleton s i ih =>
    simp only [List.map_append, List.map_cons, List.map_nil, monicPoly_append, map_add, map_mul,
      aeval_X, aeval_C]
    exact (ih.mul hF).add (defVec_algebraMap (defFun_var i))

end DefVec

/-! ### An extension of minimal degree -/

/-- A field `K` that is not algebraically closed has a proper finite extension `L` such that all
elements of `L` outside of `K` have degree `[L : K]` over `K`. -/
theorem exists_extension {K : Type u} [Field K] (hK : ¬IsAlgClosed K) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L), FiniteDimensional K L ∧
      (∃ α : L, α ∉ (algebraMap K L).range) ∧
      ∀ z : L, z ∉ (algebraMap K L).range → (minpoly K z).natDegree = Module.finrank K L := by
  have hex : ∃ q : K[X], Irreducible q ∧ 2 ≤ q.natDegree := by
    by_contra! hc
    refine hK (IsAlgClosed.of_exists_root K fun p _ hp => exists_root_of_natDegree_eq_one ?_)
    have h₁ := hp.natDegree_pos
    have h₂ := hc p hp
    omega
  -- We adjoin a root of an irreducible polynomial `q` of smallest possible degree `≥ 2`.
  obtain ⟨q, ⟨hq, hq2⟩, hmin⟩ := exists_minimalFor_of_wellFoundedLT _ natDegree hex
  have : Fact (Irreducible q) := ⟨hq⟩
  have hL : Module.finrank K (AdjoinRoot q) = q.natDegree :=
    (AdjoinRoot.powerBasis hq.ne_zero).finrank
  have hfin : FiniteDimensional K (AdjoinRoot q) := (AdjoinRoot.powerBasis hq.ne_zero).finite
  refine ⟨AdjoinRoot q, inferInstance, inferInstance, hfin, ⟨AdjoinRoot.root q, ?_⟩,
    fun z hz => ?_⟩
  · rw [← minpoly.two_le_natDegree_iff (AdjoinRoot.isIntegral_root hq.ne_zero),
      AdjoinRoot.minpoly_root hq.ne_zero, natDegree_mul_leadingCoeff_inv _ hq.ne_zero]
    exact hq2
  · have hint : IsIntegral K z := Algebra.IsIntegral.isIntegral z
    have h₁ : (minpoly K z).natDegree ≤ q.natDegree := hL ▸ minpoly.natDegree_le z
    rw [hL]
    exact h₁.antisymm
      (hmin ⟨minpoly.irreducible hint, (minpoly.two_le_natDegree_iff hint).2 hz⟩ h₁)

section Param

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- For a fixed element `α` of an extension `L` of `K`, the list `[a₁, …, aₙ]` describes the element
`(α ^ n + a₁ * α ^ (n - 1) + ⋯ + aₙ) * α` of `L`. -/
noncomputable def param (α : L) (l : List K) : L := aeval α (monicPoly l) * α

/-- If `α` has degree `n` over `K`, then different lists of length `n` describe different
elements. -/
theorem param_injOn {α : L} (hα : α ≠ 0) :
    Set.InjOn (param α) {l : List K | l.length = (minpoly K α).natDegree} := by
  intro l hl l' hl' heq
  have hdeg (a : List K) (ha : a.length = (minpoly K α).natDegree) :
      (monicPoly a).degree = (minpoly K α).natDegree := by
    rw [degree_eq_natDegree (monic_monicPoly a).ne_zero, natDegree_monicPoly, ha]
  -- Otherwise the difference of the two polynomials is not zero. It has degree less than `n` and
  -- the root `α`.
  refine monicPoly_injective (sub_eq_zero.1 (by_contra fun hne => ?_))
  have h₁ := minpoly.degree_le_of_ne_zero K α hne
    (by rw [map_sub, mul_right_cancel₀ hα heq, sub_self])
  have h₂ := degree_sub_lt_left ((hdeg l hl).trans (hdeg l' hl').symm)
    (monic_monicPoly l).ne_zero ((monic_monicPoly l).trans (monic_monicPoly l').symm)
  rw [hdeg l hl] at h₂
  exact ((natDegree_lt_iff_degree_lt hne).2 h₂).not_ge (natDegree_le_natDegree h₁)

/-- A generic list describes an element that does not lie in `K`. -/
theorem gen_param_notMem {α : L} (hα : α ∉ (algebraMap K L).range) {n : ℕ} (hn : 0 < n) :
    Gen n fun l : List K => param α l ∉ (algebraMap K L).range := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hn
  rw [zero_add]
  -- If all entries but the last one are given, then at most one value of the last entry gives an
  -- element of `K`. The difference of two such elements would be a multiple of `α`.
  refine Gen.of_forall_append fun c _ =>
    eventually_cofinite.2 (Set.Subsingleton.finite fun y hy y' hy' => ?_)
  simp only [Set.mem_ofPred_eq, not_not, param, monicPoly_append, map_add, map_mul, aeval_X,
    aeval_C] at hy hy'
  by_contra hne
  obtain ⟨x, hx⟩ := hy
  obtain ⟨x', hx'⟩ := hy'
  refine hα ⟨(x - x') / (y - y'), ?_⟩
  have h : algebraMap K L (y - y') ≠ 0 := by simpa [sub_eq_zero] using hne
  rw [map_div₀, div_eq_iff h, map_sub, map_sub, hx, hx']
  ring

end Param

/-! ### The generic monic polynomial -/

section Main

variable {K : Type u} [Field K] [CompatibleRing K]

/-- In a minimal field, the generic monic polynomial of degree `n > 0` has a root. -/
theorem gen_exists_root (h : Language.ring.IsMinimal K) {n : ℕ} (hn : 0 < n) :
    Gen n fun a : List K => ∃ x, (monicPoly a).eval x = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hn
  rw [zero_add]
  -- If the other coefficients are given, then the constant term has to be a value of a polynomial
  -- that is not constant.
  refine Gen.of_forall_append fun c _ => ?_
  have hdeg : 0 < (-(monicPoly c * X)).natDegree := by
    rw [natDegree_neg, natDegree_mul_X (monic_monicPoly c).ne_zero]
    exact Nat.succ_pos _
  refine (eventually_exists_eval_eq h _ hdeg).mono fun y ⟨x, hx⟩ => ⟨x, ?_⟩
  rw [monicPoly_append, eval_add, eval_C, ← hx, eval_neg, add_neg_cancel]

/-- Let `K` be a minimal field in which the quantifier "for all but finitely many" commutes with
itself. If `K` is not algebraically closed, then the generic monic polynomial of some degree `n ≥ 2`
is irreducible. -/
theorem exists_gen_irreducible (h : Language.ring.IsMinimal K) (hs : Symm K)
    (hK : ¬IsAlgClosed K) : ∃ n, 2 ≤ n ∧ Gen n fun a : List K => Irreducible (monicPoly a) := by
  obtain ⟨L, _, _, _, ⟨α, hα⟩, hL⟩ := exists_extension hK
  have hint (z : L) : IsIntegral K z := Algebra.IsIntegral.isIntegral z
  have hn : 2 ≤ Module.finrank K L := hL α hα ▸ (minpoly.two_le_natDegree_iff (hint α)).2 hα
  generalize Module.finrank K L = n at hL hn
  -- `Y (z ++ a)` says that `z` describes an element of `L` outside of `K`, and that this element is
  -- a root of the monic polynomial with the coefficients `a`.
  let Y (l : List K) : Prop := (∀ x, algebraMap K L x ≠ param α (l.take n)) ∧
    aeval (param α (l.take n)) (monicPoly (l.drop n)) = 0
  have hYa (z a : List K) (hz : z.length = n) : Y (z ++ a) ↔
      param α z ∉ (algebraMap K L).range ∧ aeval (param α z) (monicPoly a) = 0 := by
    simp [Y, List.take_left' hz, List.drop_left' hz]
  have hdef : DefL (n + n) Y := by
    have hz : DefVec fun v : Fin (n + n) → K =>
        param α (((List.finRange (n + n)).take n).map v) :=
      ((defVec_const α).aeval_monicPoly _).mul (defVec_const α)
    simp only [DefL, Y, List.ofFn_eq_map, ← List.map_take, ← List.map_drop]
    exact def_and (def_forall (def_not ((defVec_algebraMap (defFun_var _)).def_eq (hz.relabel _))))
      ((hz.aeval_monicPoly _).def_eq (defVec_const 0))
  have hgen : Gen n fun a => ∃ z, z.length = n ∧ Y (z ++ a) := by
    refine gen_image h hs hdef ?_ fun a _ => ?_
    · -- A generic `z` describes an element outside of `K`. We take its minimal polynomial.
      refine (gen_param_notMem hα (by omega)).mono fun z hz hzα => ?_
      obtain ⟨a, ha⟩ := exists_monicPoly_eq (minpoly.monic (hint (param α z)))
      refine ⟨a, ?_, (hYa z a hz).2 ⟨hzα, ?_⟩⟩
      · rw [← natDegree_monicPoly a, ha, hL _ hzα]
      · rw [ha, minpoly.aeval]
    · -- A polynomial has only finitely many roots.
      refine Set.Finite.of_injOn (f := param α) (t := (monicPoly a).rootSet L)
        (fun z ⟨hz, hzY⟩ => mem_rootSet.2 ⟨(monic_monicPoly a).ne_zero, ((hYa z a hz).1 hzY).2⟩)
        ((param_injOn ?_).mono fun z hz => ?_) (rootSet_finite _ _)
      · rintro rfl
        exact hα (zero_mem _)
      · simp only [Set.mem_ofPred_eq, hL α hα, hz.1]
  refine ⟨n, hn, hgen.mono fun a ha ⟨z, hz, hzY⟩ => ?_⟩
  obtain ⟨hzα, hroot⟩ := (hYa z a hz).1 hzY
  have hmin : monicPoly a = minpoly K (param α z) :=
    eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (hint _)) (monic_monicPoly a)
      (minpoly.dvd K _ hroot) (by rw [natDegree_monicPoly, ha, hL _ hzα])
  rw [hmin]
  exact minpoly.irreducible (hint _)

/-- A minimal field in which the quantifier "for all but finitely many" commutes with itself is
algebraically closed. -/
theorem isAlgClosed_of_symm (h : Language.ring.IsMinimal K) (hs : Symm K) : IsAlgClosed K := by
  have := h.infinite
  by_contra hK
  obtain ⟨n, hn, hgen⟩ := exists_gen_irreducible h hs hK
  obtain ⟨a, ha, hirr, x, hx⟩ := hgen.exists_and (gen_exists_root h (n := n) (by omega))
  exact hirr.not_isRoot_of_natDegree_ne_one (by rw [natDegree_monicPoly]; omega) hx

end Main

end P0095
