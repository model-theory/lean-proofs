module

public import Formalized.Common.DefinableSort
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import TauCeti.Algebra.Lie.Hom

/-!
# A calculus for definable fields and vector spaces over them

Let `M` be a structure and let `F` be an ordered field that is definable in `M`, or more generally a
sort of `M` in the sense of `Formalized.Common.DefinableSort` such that addition, multiplication and
order are definable (`FirstOrder.Language.IsFieldSort`). *Definable* means definable with
parameters. This file extends the calculus of definable maps, that is, the rules for the tactic
`fun_prop`, to the elements of `F`, to the vectors of finite-dimensional vector spaces `V` over `F`,
to linear maps between them, and to the automorphisms of finite-dimensional Lie algebras over `F`.

* `vectorPlotSpace`: a map to a vector space `V` is definable if its composition with every linear
  functional is definable. So no basis has to be chosen. `IsVectorSort` is the corresponding
  property. If `V` has finite dimension, then `V` is a sort (`IsVectorSort.isSort`).
* The rules: field operations, finite sums and products, order; addition and scalar multiplication
  of vectors; application and composition of linear maps; the condition that a vector lies in a
  fixed subspace; the Lie bracket; application, products and inverses of automorphisms.
-/

@[expose] public section

open Set

namespace FirstOrder.Language

open PlotSpace

variable {L : Language} {M : Type*} [L.Structure M]

/-- A map that agrees with a definable map is definable. -/
theorem DefinableOver.congr' {X Y : Type*} [PlotSpace L M X] [PlotSpace L M Y] {A : Set M}
    {f g : X → Y} (hf : L.DefinableOver A f) (h : ∀ x, f x = g x) : L.DefinableOver A g :=
  funext h ▸ hf

/-! ### Fields -/

variable (L M) in
/-- The ordered field `F` is a sort of `M`, and its operations and its order are definable with
parameters. -/
class IsFieldSort (F : Type*) [Field F] [LinearOrder F] [PlotSpace L M F] : Prop
    extends IsSort L M F where
  definable_add : L.DefinableOver (univ : Set M) fun p : F × F => p.1 + p.2
  definable_mul : L.DefinableOver (univ : Set M) fun p : F × F => p.1 * p.2
  definable_le : L.DefinableOver (univ : Set M) fun p : F × F => p.1 ≤ p.2

namespace DefinableOver

variable {F : Type*} [Field F] [LinearOrder F] [PlotSpace L M F] [IsFieldSort L M F]
  {X : Type*} [PlotSpace L M X] {f g : X → F}

@[fun_prop]
theorem add_sort (hf : L.DefinableOver (univ : Set M) f) (hg : L.DefinableOver (univ : Set M) g) :
    L.DefinableOver (univ : Set M) fun x => f x + g x :=
  IsFieldSort.definable_add.comp (hf.prodMk hg)

@[fun_prop]
theorem mul_sort (hf : L.DefinableOver (univ : Set M) f) (hg : L.DefinableOver (univ : Set M) g) :
    L.DefinableOver (univ : Set M) fun x => f x * g x :=
  IsFieldSort.definable_mul.comp (hf.prodMk hg)

@[fun_prop]
theorem le_sort (hf : L.DefinableOver (univ : Set M) f) (hg : L.DefinableOver (univ : Set M) g) :
    L.DefinableOver (univ : Set M) fun x => f x ≤ g x :=
  IsFieldSort.definable_le.comp (hf.prodMk hg)

@[fun_prop]
theorem lt_sort (hf : L.DefinableOver (univ : Set M) f) (hg : L.DefinableOver (univ : Set M) g) :
    L.DefinableOver (univ : Set M) fun x => f x < g x := by
  simpa only [not_le] using (hg.le_sort hf).not

@[fun_prop]
theorem neg_sort (hf : L.DefinableOver (univ : Set M) f) :
    L.DefinableOver (univ : Set M) fun x => -f x := by
  simpa using (const_sort (-1 : F)).mul_sort hf

@[fun_prop]
theorem sub_sort (hf : L.DefinableOver (univ : Set M) f) (hg : L.DefinableOver (univ : Set M) g) :
    L.DefinableOver (univ : Set M) fun x => f x - g x := by
  simpa only [sub_eq_add_neg] using hf.add_sort hg.neg_sort

@[fun_prop]
theorem inv_sort (hf : L.DefinableOver (univ : Set M) f) :
    L.DefinableOver (univ : Set M) fun x => (f x)⁻¹ := by
  refine of_graph_sort ((congrArg _ (funext fun p => propext ?_)).mp
    (?_ : L.DefinableOver (univ : Set M) fun p : X × F =>
      (f p.1 = 0 ∧ p.2 = 0) ∨ f p.1 * p.2 = 1))
  · constructor
    · rintro (⟨h, h'⟩ | h)
      · rw [h, h', inv_zero]
      · exact inv_eq_of_mul_eq_one_right h
    · rintro h
      by_cases h₀ : f p.1 = 0
      · exact .inl ⟨h₀, by rw [← h, h₀, inv_zero]⟩
      · exact .inr (by rw [← h, mul_inv_cancel₀ h₀])
  · have h₁ : L.DefinableOver (univ : Set M) fun p : X × F => f p.1 := hf.comp .fst
    fun_prop

@[fun_prop]
theorem div_sort (hf : L.DefinableOver (univ : Set M) f) (hg : L.DefinableOver (univ : Set M) g) :
    L.DefinableOver (univ : Set M) fun x => f x / g x := by
  simpa only [div_eq_mul_inv] using hf.mul_sort hg.inv_sort

@[fun_prop]
theorem pow_sort (hf : L.DefinableOver (univ : Set M) f) (n : ℕ) :
    L.DefinableOver (univ : Set M) fun x => f x ^ n := by
  induction n with
  | zero => simpa using const_sort (1 : F)
  | succ n ih => simpa only [pow_succ] using ih.mul_sort hf

@[fun_prop]
theorem sum_sort {I : Type*} {s : Finset I} {f : I → X → F}
    (hf : ∀ i, L.DefinableOver (univ : Set M) (f i)) :
    L.DefinableOver (univ : Set M) fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const_sort (0 : F)
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (hf i).add_sort ih

@[fun_prop]
theorem prod_sort {I : Type*} {s : Finset I} {f : I → X → F}
    (hf : ∀ i, L.DefinableOver (univ : Set M) (f i)) :
    L.DefinableOver (univ : Set M) fun x => ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const_sort (1 : F)
  | insert i s hi ih => simpa only [Finset.prod_insert hi] using (hf i).mul_sort ih

end DefinableOver

/-! ### Vector spaces -/

/-- The property of being a sort depends only on the plots over the set of all parameters. -/
theorem IsSort.congr {Y : Type*} (P P' : PlotSpace L M Y)
    (h : ∀ {ι : Type} [Finite ι] (p : (ι → M) → Y),
      P.IsPlot (univ : Set M) p ↔ P'.IsPlot (univ : Set M) p)
    (hP : letI := P; IsSort L M Y) : letI := P'; IsSort L M Y := by
  let := P'
  obtain ⟨n, π, hπ, h₁, h₂⟩ := hP.exists_proj
  exact ⟨n, π, hπ, h₁, fun p => (h p).symm.trans (h₂ p)⟩

variable (L M) in
/-- The plots of a vector space `V` over a definable field `F`: a map to `V` is a plot if its
composition with every linear functional is a plot. -/
@[reducible] def vectorPlotSpace (F : Type*) [Field F] [PlotSpace L M F] (V : Type*)
    [AddCommGroup V] [Module F V] : PlotSpace L M V where
  IsPlot A _ _ p := ∀ l : Module.Dual F V, IsPlot (L := L) A fun v => l (p v)
  mono_dcl h hp l := mono_dcl h (hp l)
  isPlot_comp hp hg l := isPlot_comp (hp l) hg

variable (L M) in
/-- A map to the vector space `V` over the definable field `F` is definable if and only if its
composition with every linear functional is definable. -/
class IsVectorSort (F : Type*) [Field F] [PlotSpace L M F] (V : Type*) [AddCommGroup V] [Module F V]
    [PlotSpace L M V] : Prop where
  isPlot_iff : ∀ {ι : Type} [Finite ι] (p : (ι → M) → V),
    IsPlot (L := L) (univ : Set M) p ↔
      ∀ l : Module.Dual F V, IsPlot (L := L) (univ : Set M) fun v => l (p v)

variable (L M) in
/-- The additive group `V` is a sort of `M`, and its addition is definable with parameters. -/
class IsAddSort (V : Type*) [AddCommGroup V] [PlotSpace L M V] : Prop extends IsSort L M V where
  definable_sub : L.DefinableOver (univ : Set M) fun p : V × V => p.1 - p.2

namespace DefinableOver

variable {V X : Type*} [AddCommGroup V] [PlotSpace L M V] [IsAddSort L M V] [PlotSpace L M X]
  {f g : X → V}

@[fun_prop]
theorem sub_vector (hf : L.DefinableOver (univ : Set M) f) (hg : L.DefinableOver (univ : Set M) g) :
    L.DefinableOver (univ : Set M) fun x => f x - g x :=
  IsAddSort.definable_sub.comp (hf.prodMk hg)

@[fun_prop]
theorem neg_vector (hf : L.DefinableOver (univ : Set M) f) :
    L.DefinableOver (univ : Set M) fun x => -f x := by
  simpa using (const_sort (0 : V)).sub_vector hf

@[fun_prop]
theorem add_vector (hf : L.DefinableOver (univ : Set M) f) (hg : L.DefinableOver (univ : Set M) g) :
    L.DefinableOver (univ : Set M) fun x => f x + g x := by
  simpa using hf.sub_vector hg.neg_vector

@[fun_prop]
theorem sum_vector {I : Type*} {s : Finset I} {f : I → X → V}
    (hf : ∀ i, L.DefinableOver (univ : Set M) (f i)) :
    L.DefinableOver (univ : Set M) fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const_sort (0 : V)
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (hf i).add_vector ih

end DefinableOver

section Vector

variable {F : Type*} [Field F] [PlotSpace L M F]
  {V W U : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
  [AddCommGroup U] [Module F U]

theorem isVectorSort_vectorPlotSpace :
    letI := vectorPlotSpace L M F V; IsVectorSort L M F V :=
  letI := vectorPlotSpace L M F V
  ⟨fun _ => Iff.rfl⟩

instance : PlotSpace L M (V →ₗ[F] W) := vectorPlotSpace L M F _

instance : IsVectorSort L M F (V →ₗ[F] W) := ⟨fun _ => Iff.rfl⟩

instance {I : Type*} [Finite I] [PlotSpace L M V] [IsVectorSort L M F V] [LinearOrder F]
    [IsFieldSort L M F] : IsVectorSort L M F (I → V) := by
  classical
  have := Fintype.ofFinite I
  refine ⟨fun p => ⟨fun h l => ?_, fun h i => (IsVectorSort.isPlot_iff (F := F) _).2 fun l =>
    h (l ∘ₗ LinearMap.proj i)⟩⟩
  have h₁ : ∀ i, L.DefinableOver (univ : Set M) fun v => l (Pi.single i (p v i)) := fun i =>
    IsSort.definableOver_iff_isPlot.2
      ((IsVectorSort.isPlot_iff (F := F) _).1 (h i) (l ∘ₗ LinearMap.single F (fun _ => V) i))
  have h₂ : L.DefinableOver (univ : Set M) fun v => ∑ i, l (Pi.single i (p v i)) :=
    .sum_sort h₁
  refine IsSort.definableOver_iff_isPlot.1 (h₂.congr' fun v => ?_)
  rw [← map_sum, Finset.univ_sum_single]

instance [LinearOrder F] [IsFieldSort L M F] : IsVectorSort L M F F := by
  refine ⟨fun p => ⟨fun h l => ?_, fun h => h LinearMap.id⟩⟩
  have h₁ : L.DefinableOver (univ : Set M) p := IsSort.definableOver_iff_isPlot.2 h
  have h₂ : L.DefinableOver (univ : Set M) fun v => p v * l 1 := by fun_prop
  refine IsSort.definableOver_iff_isPlot.1 (h₂.congr' fun v => ?_)
  rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

variable (F) in
theorem definableOver_vector_iff [PlotSpace L M V] [IsVectorSort L M F V] {X : Type*}
    [PlotSpace L M X] {f : X → V} : L.DefinableOver (univ : Set M) f ↔
      ∀ l : Module.Dual F V, L.DefinableOver (univ : Set M) fun x => l (f x) := by
  simp only [definableOver_univ_iff]
  constructor
  · intro h l ι _ p hp
    exact (IsVectorSort.isPlot_iff (F := F) _).1 (h ι p hp) l
  · intro h ι _ p hp
    exact (IsVectorSort.isPlot_iff (F := F) _).2 fun l => h l ι p hp

variable [LinearOrder F] [IsFieldSort L M F]

variable (F) in
/-- A finite-dimensional vector space over a definable field is a sort, and its addition is
definable. -/
theorem IsVectorSort.isAddSort [PlotSpace L M V] [IsVectorSort L M F V] [Module.Finite F V] :
    IsAddSort L M V := by
  let b := Module.finBasis F V
  have : IsSort L M V := by
    refine IsSort.congr (PlotSpace.comap (L := L) (M := M) b.equivFun) _ (fun p => ?_)
      (IsSort.isSort_comap b.equivFun.injective ?_)
    · refine Iff.trans ?_ (IsVectorSort.isPlot_iff (F := F) p).symm
      constructor
      · intro h l
        have h₁ : ∀ i, L.DefinableOver (univ : Set M) fun v => b.equivFun (p v) i := fun i =>
          IsSort.definableOver_iff_isPlot.2 (h i)
        have h₂ : L.DefinableOver (univ : Set M) fun v =>
            ∑ i, b.equivFun (p v) i * l (b i) := by fun_prop
        refine IsSort.definableOver_iff_isPlot.1 ((congrArg _ (funext fun v => ?_)).mp h₂)
        conv_rhs => rw [← b.sum_equivFun (p v), map_sum]
        simp
      · intro h i
        exact h (b.coord i)
    · rw [b.equivFun.surjective.range_eq]
      exact .const_prop True
  refine ⟨(definableOver_vector_iff F).2 fun l => ?_⟩
  simp only [map_sub]
  exact .sub_sort ((definableOver_vector_iff F).1 .fst l) ((definableOver_vector_iff F).1 .snd l)

instance [Module.Finite F V] [Module.Finite F W] : IsAddSort L M (V →ₗ[F] W) :=
  IsVectorSort.isAddSort F

namespace DefinableOver

variable {X : Type*} [PlotSpace L M X] [PlotSpace L M V] [IsVectorSort L M F V]
  [PlotSpace L M W] [IsVectorSort L M F W] [PlotSpace L M U] [IsVectorSort L M F U]

omit [LinearOrder F] [IsFieldSort L M F] in
/-- Linear functionals are definable. -/
theorem functional {f : X → V} (hf : L.DefinableOver (univ : Set M) f) (l : Module.Dual F V) :
    L.DefinableOver (univ : Set M) fun x => l (f x) :=
  (definableOver_vector_iff F).1 hf l

@[fun_prop]
theorem smul_vector {c : X → F} {f : X → V} (hc : L.DefinableOver (univ : Set M) c)
    (hf : L.DefinableOver (univ : Set M) f) :
    L.DefinableOver (univ : Set M) fun x => c x • f x := by
  refine (definableOver_vector_iff F).2 fun l => ?_
  simp only [map_smul, smul_eq_mul]
  exact hc.mul_sort (hf.functional l)

/-- The value of a linear map that depends definably on `x` at a vector that depends definably on
`x`. -/
@[fun_prop]
theorem linearMap_apply [Module.Finite F V] {T : X → V →ₗ[F] W} {f : X → V}
    (hT : L.DefinableOver (univ : Set M) T) (hf : L.DefinableOver (univ : Set M) f) :
    L.DefinableOver (univ : Set M) fun x => T x (f x) := by
  let b := Module.finBasis F V
  refine (definableOver_vector_iff F).2 fun l => ?_
  have h₁ : ∀ i, L.DefinableOver (univ : Set M) fun x => b.coord i (f x) := fun i =>
    hf.functional _
  have h₂ : ∀ i, L.DefinableOver (univ : Set M) fun x => l (T x (b i)) := fun i =>
    hT.functional (l ∘ₗ LinearMap.applyₗ (b i))
  refine (congrArg _ (funext fun x => ?_)).mp (.sum_sort (s := Finset.univ) fun i =>
    (h₁ i).mul_sort (h₂ i))
  conv_rhs => rw [← b.sum_equivFun (f x), map_sum, map_sum]
  simp

/-- A linear map depends definably on `x` if all its values do. -/
theorem linearMap_iff [Module.Finite F V] [Module.Finite F W] {T : X → V →ₗ[F] W} :
    L.DefinableOver (univ : Set M) T ↔ ∀ v, L.DefinableOver (univ : Set M) fun x => T x v := by
  have : IsAddSort L M V := IsVectorSort.isAddSort F
  refine ⟨fun h v => h.linearMap_apply (.const_sort v), fun h => ?_⟩
  let b := Module.finBasis F V
  let c := Module.finBasis F W
  refine (definableOver_vector_iff F).2 fun l => ?_
  -- `l` is a combination of the matrix entries
  have h₁ : ∀ i j, L.DefinableOver (univ : Set M) fun x => c.coord j (T x (b i)) := fun i j =>
    (h (b i)).functional _
  have h₂ : L.DefinableOver (univ : Set M) fun x => ∑ i, ∑ j, c.coord j (T x (b i)) *
      l ((b.coord i).smulRight (c j)) := by fun_prop
  refine (congrArg _ (funext fun x => ?_)).mp h₂
  have h₃ : T x = ∑ i, ∑ j, c.coord j (T x (b i)) • (b.coord i).smulRight (c j) := by
    refine b.ext fun k => ?_
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
      Module.Basis.coord_apply, Module.Basis.repr_self]
    rw [Finset.sum_eq_single k]
    · simp [c.sum_repr]
    · intro i _ hi
      simp [hi.symm]
    · simp
  conv_rhs => rw [h₃]
  simp only [map_sum, map_smul, smul_eq_mul]

@[fun_prop]
theorem linearMap_comp [Module.Finite F V] [Module.Finite F W] [Module.Finite F U]
    {T : X → W →ₗ[F] U} {S : X → V →ₗ[F] W} (hT : L.DefinableOver (univ : Set M) T)
    (hS : L.DefinableOver (univ : Set M) S) :
    L.DefinableOver (univ : Set M) fun x => T x ∘ₗ S x :=
  linearMap_iff.2 fun v => hT.linearMap_apply (linearMap_iff.1 hS v)

@[fun_prop]
theorem linearMap_mul [Module.Finite F V] {T S : X → Module.End F V}
    (hT : L.DefinableOver (univ : Set M) T) (hS : L.DefinableOver (univ : Set M) S) :
    L.DefinableOver (univ : Set M) fun x => T x * S x :=
  hT.linearMap_comp hS

/-- The condition that a vector lies in a fixed subspace. -/
@[fun_prop]
theorem mem_submodule [Module.Finite F V] {f : X → V} (hf : L.DefinableOver (univ : Set M) f)
    (p : Submodule F V) : L.DefinableOver (univ : Set M) fun x => f x ∈ p := by
  let b := Module.finBasis F (V ⧸ p)
  refine (congrArg _ (funext fun x => propext ?_)).mp (.forall_finite fun i =>
    ((hf.functional (b.coord i ∘ₗ p.mkQ)).eq_sort (.const_sort (0 : F))))
  rw [← Submodule.Quotient.mk_eq_zero p, ← b.forall_coord_eq_zero_iff]
  rfl

/-- The determinant of a matrix whose entries depend definably on `x`. -/
@[fun_prop]
theorem det_sort {n : Type*} [Fintype n] [DecidableEq n] {A : X → Matrix n n F}
    (hA : ∀ i j, L.DefinableOver (univ : Set M) fun x => A x i j) :
    L.DefinableOver (univ : Set M) fun x => (A x).det := by
  simp only [Matrix.det_apply']
  fun_prop

/-- The value of a fixed polynomial. -/
@[fun_prop]
theorem mvPolynomial_eval {σ : Type*} {f : X → σ → F} (hf : L.DefinableOver (univ : Set M) f)
    (a : MvPolynomial σ F) : L.DefinableOver (univ : Set M) fun x => MvPolynomial.eval (f x) a := by
  have h₁ : ∀ i, L.DefinableOver (univ : Set M) fun x => f x i := fun i =>
    (DefinableOver.apply i).comp hf
  induction a using MvPolynomial.induction_on with
  | C c => simpa using const_sort c
  | add p q hp hq => simpa using hp.add_sort hq
  | mul_X p i hp => simpa using hp.mul_sort (h₁ i)

theorem isDefinableSetOver_submodule [Module.Finite F V] (p : Submodule F V) :
    L.IsDefinableSetOver (univ : Set M) (p : Set V) :=
  mem_submodule .id p

end DefinableOver

end Vector

/-! ### Lie algebras and their automorphisms -/

section Lie

variable {F : Type*} [Field F] [PlotSpace L M F] {𝔰 : Type*} [LieRing 𝔰]

variable (L M) in
/-- The Lie ring `𝔰` is a sort of `M`, and its addition and its bracket are definable with
parameters. -/
class IsLieSort (𝔰 : Type*) [LieRing 𝔰] [PlotSpace L M 𝔰] : Prop extends IsAddSort L M 𝔰 where
  definable_lie : L.DefinableOver (univ : Set M) fun p : 𝔰 × 𝔰 => ⁅p.1, p.2⁆

@[fun_prop]
theorem DefinableOver.lie [PlotSpace L M 𝔰] [IsLieSort L M 𝔰] {X : Type*} [PlotSpace L M X]
    {f g : X → 𝔰} (hf : L.DefinableOver (univ : Set M) f) (hg : L.DefinableOver (univ : Set M) g) :
    L.DefinableOver (univ : Set M) fun x => ⁅f x, g x⁆ :=
  IsLieSort.definable_lie.comp (hf.prodMk hg)

variable [LinearOrder F] [IsFieldSort L M F] [LieAlgebra F 𝔰] [Module.Finite F 𝔰]

variable (F) in
theorem IsVectorSort.isLieSort [PlotSpace L M 𝔰] [IsVectorSort L M F 𝔰] : IsLieSort L M 𝔰 := by
  have := IsVectorSort.isAddSort (L := L) (M := M) F (V := 𝔰)
  let B : 𝔰 →ₗ[F] 𝔰 →ₗ[F] 𝔰 := LinearMap.mk₂ F (fun x y => ⁅x, y⁆) add_lie smul_lie lie_add
    fun c x y => lie_smul c x y
  refine ⟨?_⟩
  have h : L.DefinableOver (univ : Set M) fun p : 𝔰 × 𝔰 => B p.1 p.2 := by fun_prop
  exact h

/-- The automorphism as a linear map. -/
def autToEnd (g : 𝔰 ≃ₗ⁅F⁆ 𝔰) : Module.End F 𝔰 := g.toLinearEquiv.toLinearMap

omit [PlotSpace L M F] [LinearOrder F] [IsFieldSort L M F] [Module.Finite F 𝔰] in
@[simp] theorem autToEnd_apply (g : 𝔰 ≃ₗ⁅F⁆ 𝔰) (v : 𝔰) : autToEnd g v = g v := rfl

omit [PlotSpace L M F] [LinearOrder F] [IsFieldSort L M F] [Module.Finite F 𝔰] in
theorem autToEnd_injective : Function.Injective (autToEnd : (𝔰 ≃ₗ⁅F⁆ 𝔰) → Module.End F 𝔰) :=
  fun _ _ hgh => LieEquiv.ext fun v => LinearMap.congr_fun hgh v

/-- A map to the automorphism group of a Lie algebra over a definable field is a plot if it is a
plot as a map to the space of linear maps. -/
instance : PlotSpace L M (𝔰 ≃ₗ⁅F⁆ 𝔰) := PlotSpace.comap autToEnd

theorem definableOver_aut_iff {X : Type*} [PlotSpace L M X] {g : X → (𝔰 ≃ₗ⁅F⁆ 𝔰)} :
    L.DefinableOver (univ : Set M) g ↔
      ∀ (v : 𝔰) (l : Module.Dual F 𝔰), L.DefinableOver (univ : Set M) fun x => l (g x v) := by
  let := vectorPlotSpace L M F 𝔰
  have : IsVectorSort L M F 𝔰 := isVectorSort_vectorPlotSpace
  have h : L.DefinableOver (univ : Set M) g ↔
      L.DefinableOver (univ : Set M) fun x => autToEnd (g x) := by
    simp only [definableOver_univ_iff]
    exact Iff.rfl
  rw [h, DefinableOver.linearMap_iff]
  exact forall_congr' fun v => definableOver_vector_iff F

/-- The automorphism group of a finite-dimensional Lie algebra over a definable field is a sort. -/
instance : IsSort L M (𝔰 ≃ₗ⁅F⁆ 𝔰) := by
  let := vectorPlotSpace L M F 𝔰
  have : IsVectorSort L M F 𝔰 := isVectorSort_vectorPlotSpace
  have := IsVectorSort.isLieSort (L := L) (M := M) F (𝔰 := 𝔰)
  refine IsSort.isSort_comap autToEnd_injective ?_
  refine (congrArg _ (funext fun T => propext ?_)).mp (?_ : L.DefinableOver (univ : Set M)
    fun T : Module.End F 𝔰 => (∃ S : Module.End F 𝔰, S * T = 1 ∧ T * S = 1) ∧
      ∀ v w, T ⁅v, w⁆ = ⁅T v, T w⁆)
  · constructor
    · rintro ⟨⟨S, h₁, h₂⟩, h⟩
      let e : 𝔰 →ₗ⁅F⁆ 𝔰 := { T with map_lie' := fun {v w} => h v w }
      have he : Function.Bijective e :=
        Function.bijective_iff_has_inverse.2 ⟨S, LinearMap.congr_fun h₁, LinearMap.congr_fun h₂⟩
      exact ⟨LieEquiv.ofBijective e he, rfl⟩
    · rintro ⟨g, rfl⟩
      refine ⟨⟨autToEnd g.symm, ?_, ?_⟩, fun v w => g.map_lie v w⟩
      · ext v
        exact g.symm_apply_apply v
      · ext v
        exact g.apply_symm_apply v
  · fun_prop

namespace DefinableOver

variable {X : Type*} [PlotSpace L M X]

omit [LinearOrder F] [IsFieldSort L M F] [Module.Finite F 𝔰] in
@[fun_prop]
theorem aut_toEnd {g : X → (𝔰 ≃ₗ⁅F⁆ 𝔰)} (hg : L.DefinableOver (univ : Set M) g) :
    L.DefinableOver (univ : Set M) fun x => autToEnd (g x) :=
  (IsSort.definableOver_comap _).comp hg

@[fun_prop]
theorem aut_apply [PlotSpace L M 𝔰] [IsVectorSort L M F 𝔰] {g : X → (𝔰 ≃ₗ⁅F⁆ 𝔰)} {f : X → 𝔰}
    (hg : L.DefinableOver (univ : Set M) g) (hf : L.DefinableOver (univ : Set M) f) :
    L.DefinableOver (univ : Set M) fun x => g x (f x) :=
  hg.aut_toEnd.linearMap_apply hf

@[fun_prop]
theorem aut_mul {g h : X → (𝔰 ≃ₗ⁅F⁆ 𝔰)} (hg : L.DefinableOver (univ : Set M) g)
    (hh : L.DefinableOver (univ : Set M) h) :
    L.DefinableOver (univ : Set M) fun x => g x * h x := by
  let := vectorPlotSpace L M F 𝔰
  have : IsVectorSort L M F 𝔰 := isVectorSort_vectorPlotSpace
  have := IsVectorSort.isLieSort (L := L) (M := M) F (𝔰 := 𝔰)
  refine definableOver_aut_iff.2 fun v l => ?_
  have h₁ : L.DefinableOver (univ : Set M) fun x => g x (h x v) := by fun_prop
  exact h₁.functional l

@[fun_prop]
theorem aut_inv {g : X → (𝔰 ≃ₗ⁅F⁆ 𝔰)} (hg : L.DefinableOver (univ : Set M) g) :
    L.DefinableOver (univ : Set M) fun x => (g x)⁻¹ := by
  refine of_graph_sort ((congrArg _ (funext fun p => propext ?_)).mp
    (?_ : L.DefinableOver (univ : Set M) fun p : X × (𝔰 ≃ₗ⁅F⁆ 𝔰) => g p.1 * p.2 = 1))
  · rw [mul_eq_one_iff_inv_eq]
  · have h₁ : L.DefinableOver (univ : Set M) fun p : X × (𝔰 ≃ₗ⁅F⁆ 𝔰) => g p.1 := hg.comp .fst
    fun_prop

@[fun_prop]
theorem aut_pow {g : X → (𝔰 ≃ₗ⁅F⁆ 𝔰)} (hg : L.DefinableOver (univ : Set M) g) (n : ℕ) :
    L.DefinableOver (univ : Set M) fun x => g x ^ n := by
  induction n with
  | zero => simpa using const_sort (1 : 𝔰 ≃ₗ⁅F⁆ 𝔰)
  | succ n ih => simpa only [pow_succ] using ih.aut_mul hg

end DefinableOver

end Lie

end FirstOrder.Language
