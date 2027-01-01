module

public import Formalized.Common.FieldSort
public import Formalized.P0109.General.OMinimal.Components
public import TauCeti.FieldTheory.RealClosure.AlgebraicClosed
import Formalized.Common.OMinimalFiniteFibers
import Mathlib.Tactic.LinearCombination

/-!
# The circle over a real closed field

Let `F` be a real closed field. The *circle* is the group of all elements `a + b i` of the field
`F[i]` with `a² + b² = 1`.

* `exists_circle_pow_eq`: the circle is a divisible group, because `F[i]` is algebraically closed.
* `infinite_setOf_isOfFinOrder_circle`: it has infinitely many elements of finite order.
* `circle_dichotomy`: suppose that the universe of `F` is a one-dimensional definable set in an
  o-minimal structure `M`, with definable operations. Then every subgroup of the circle that is
  definable in `M` is finite or equal to the circle. The reason is that an infinite definable
  subgroup has the dimension `1` of the circle. So it has finite index, and a divisible group has no
  proper subgroups of finite index.
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language
open scoped TauCeti.RealClosure

universe u v w

namespace P0109.General

section Field

variable (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]

/-- The group of all elements `a + b i` of `F[i]` with `a² + b² = 1`. -/
abbrev Circle : Type _ := unitary (QuadraticAlgebra F (-1) 0)

variable {F}

omit [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F] in
theorem mem_circle_iff {z : QuadraticAlgebra F (-1) 0} :
    z ∈ unitary (QuadraticAlgebra F (-1) 0) ↔ z.re ^ 2 + z.im ^ 2 = 1 := by
  rw [← QuadraticAlgebra.norm_eq_one_iff_mem_unitary, QuadraticAlgebra.norm_def]
  constructor
  · intro h
    linear_combination h
  · intro h
    linear_combination h

/-- The circle is divisible. -/
theorem exists_circle_pow_eq (u : Circle F) (N : ℕ) (hN : 0 < N) : ∃ w : Circle F, w ^ N = u := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (u : QuadraticAlgebra F (-1) 0) hN
  have hn : ∀ z : QuadraticAlgebra F (-1) 0, 0 ≤ QuadraticAlgebra.norm z := fun z => by
    rw [QuadraticAlgebra.norm_def]
    have h : z.re * z.re + 0 * z.re * z.im - -1 * z.im * z.im = z.re ^ 2 + z.im ^ 2 := by ring
    rw [h]
    positivity
  have h₁ : QuadraticAlgebra.norm w ^ N = 1 := by
    rw [← map_pow, hw, QuadraticAlgebra.norm_eq_one_iff_mem_unitary]
    exact u.2
  have h₂ : w ∈ unitary (QuadraticAlgebra F (-1) 0) := by
    rw [← QuadraticAlgebra.norm_eq_one_iff_mem_unitary]
    exact (pow_eq_one_iff_of_nonneg (hn w) hN.ne').1 h₁
  exact ⟨⟨w, h₂⟩, Subtype.ext hw⟩

/-- The circle has infinitely many elements of finite order. -/
theorem infinite_setOf_isOfFinOrder_circle : {u : Circle F | IsOfFinOrder u}.Infinite := by
  have hne : (-1 : Circle F) ≠ 1 := fun h => by
    have h₁ := congrArg (fun u : Circle F => (u : QuadraticAlgebra F (-1) 0).re) h
    have h₂ : (-1 : F) = 1 := h₁
    linarith
  choose w hw using fun k : ℕ => exists_circle_pow_eq (-1 : Circle F) (2 ^ k) (by positivity)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hord : ∀ k, orderOf (w k) = 2 ^ (k + 1) := fun k =>
    orderOf_eq_prime_pow (by rw [hw]; exact hne) (by rw [pow_succ, pow_mul, hw]; exact neg_one_sq)
  refine Set.infinite_of_injective_forall_mem (f := w) (fun k l hkl => ?_) fun k => ?_
  · have h := (hord k).symm.trans ((congrArg orderOf hkl).trans (hord l))
    exact Nat.succ_injective (Nat.pow_right_injective le_rfl h)
  · exact orderOf_pos_iff.1 (by rw [hord]; positivity)

end Field

/-! ### Definable subgroups of the circle -/

section Definable

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {F : Type w} [Field F]

/-- The coordinates of an element of the circle. -/
def circleCoord (u : Circle F) : F × F :=
  ((u : QuadraticAlgebra F (-1) 0).re, (u : QuadraticAlgebra F (-1) 0).im)

theorem circleCoord_injective : Function.Injective (circleCoord : Circle F → F × F) :=
  fun _ _ h => Subtype.ext (QuadraticAlgebra.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

/-- The circle, with the plots of the two coordinates. -/
instance [PlotSpace L M F] : PlotSpace L M (Circle F) := PlotSpace.comap circleCoord

section

variable [PlotSpace L M F] {X : Type*} [PlotSpace L M X]

theorem definableOver_circle_iff {f : X → Circle F} : L.DefinableOver (univ : Set M) f ↔
    L.DefinableOver (univ : Set M) (fun x => (f x : QuadraticAlgebra F (-1) 0).re) ∧
      L.DefinableOver (univ : Set M) fun x => (f x : QuadraticAlgebra F (-1) 0).im :=
  definableOver_comap_iff.trans ⟨fun h => ⟨DefinableOver.fst.comp h, DefinableOver.snd.comp h⟩,
    fun h => h.1.prodMk h.2⟩

@[fun_prop]
theorem definableOver_circle_re {f : X → Circle F} (hf : L.DefinableOver (univ : Set M) f) :
    L.DefinableOver (univ : Set M) fun x => (f x : QuadraticAlgebra F (-1) 0).re :=
  (definableOver_circle_iff.1 hf).1

@[fun_prop]
theorem definableOver_circle_im {f : X → Circle F} (hf : L.DefinableOver (univ : Set M) f) :
    L.DefinableOver (univ : Set M) fun x => (f x : QuadraticAlgebra F (-1) 0).im :=
  (definableOver_circle_iff.1 hf).2

end

variable [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F] [PlotSpace L M F]
  [IsFieldSort L M F]

omit [IsStrictOrderedRing F] [IsRealClosed F] in
instance : IsSort L M (Circle F) := by
  refine IsSort.isSort_comap circleCoord_injective ?_
  refine (congrArg _ (funext fun p => propext ?_)).mp (?_ : L.DefinableOver (univ : Set M)
    fun p : F × F => p.1 ^ 2 + p.2 ^ 2 = 1)
  · constructor
    · intro h
      exact ⟨⟨⟨p.1, p.2⟩, mem_circle_iff.2 h⟩, rfl⟩
    · rintro ⟨u, rfl⟩
      exact mem_circle_iff.1 u.2
  · fun_prop

omit [IsStrictOrderedRing F] [IsRealClosed F] in
instance : DefinableMul L M (Circle F) := by
  refine ⟨definableOver_circle_iff.2 ⟨?_, ?_⟩⟩
  · simp only [Submonoid.coe_mul, QuadraticAlgebra.re_mul]
    fun_prop
  · simp only [Submonoid.coe_mul, QuadraticAlgebra.im_mul]
    fun_prop

variable [LinearOrder M] [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [L.IsOrdered]
  [L.OrderedStructure M] [L.IsOMinimal M] {code : F → M} (hcode : Function.Injective code)
  (hcode' : L.DefinableOver (univ : Set M) code)

include hcode hcode' in
/-- **Definable subgroups of the circle.** Let `F` be a real closed field whose universe is a
definable subset of the line `M`, with definable operations. In an o-minimal structure `M` every
definable subgroup of the circle over `F` is finite or equal to the circle. -/
theorem circle_dichotomy {H : Subgroup (Circle F)}
    (hH : L.IsDefinableSetOver (univ : Set M) (H : Set (Circle F))) : Finite H ∨ H = ⊤ := by
  have : Nonempty M := ⟨code 0⟩
  have : HasCoordinates L M F := HasCoordinates.of_finite (ι := Unit) (c := fun x _ => code x)
    (fun x y h => hcode (congrFun h ())) (.pi fun _ => hcode')
  have : HasCoordinates L M (Circle F) := HasCoordinates.comap circleCoord_injective
  rw [or_iff_not_imp_left]
  intro hinf
  -- The real part has finite fibres.
  let g : Circle F → M := fun u => code (u : QuadraticAlgebra F (-1) 0).re
  have hg : L.DefinableOver (univ : Set M) g := hcode'.comp (definableOver_circle_re .id)
  have hfib : ∀ z, {u | g u = z}.Finite := fun z => by
    obtain h | ⟨u₀, hu₀⟩ := {u | g u = z}.eq_empty_or_nonempty
    · rw [h]
      exact finite_empty
    refine ((finite_singleton (u₀⁻¹)).insert u₀).subset fun u hu => ?_
    have h₁ : (u : QuadraticAlgebra F (-1) 0).re = (u₀ : QuadraticAlgebra F (-1) 0).re :=
      hcode (hu.trans hu₀.symm)
    have h₂ := mem_circle_iff.1 u.2
    have h₃ := mem_circle_iff.1 u₀.2
    rw [h₁] at h₂
    have h₄ : ((u : QuadraticAlgebra F (-1) 0).im - (u₀ : QuadraticAlgebra F (-1) 0).im) *
        ((u : QuadraticAlgebra F (-1) 0).im + (u₀ : QuadraticAlgebra F (-1) 0).im) = 0 := by
      linear_combination h₂ - h₃
    obtain h₅ | h₅ := mul_eq_zero.1 h₄
    · exact Or.inl (Subtype.ext (QuadraticAlgebra.ext h₁ (sub_eq_zero.1 h₅)))
    · refine Or.inr (Subtype.ext (QuadraticAlgebra.ext (h₁.trans ?_) ?_))
      · change _ = (star (u₀ : QuadraticAlgebra F (-1) 0)).re
        rw [QuadraticAlgebra.re_star, zero_mul, add_zero]
      · exact eq_neg_of_add_eq_zero_left h₅
  have huniv : L.IsDefinableSetOver (univ : Set M) (univ : Set (Circle F)) :=
    isDefinableSetOver_univ
  have himage : ∀ {S : Set (Circle F)}, L.IsDefinableSetOver (univ : Set M) S →
      L.IsDefinableSetOver (univ : Set M) (g '' S) := fun {S} hS => by
    change L.DefinableOver (univ : Set M) fun z => ∃ u, u ∈ S ∧ g u = z
    exact .exists_sort (.and (hS.comp .snd) (.eq_sort (hg.comp .snd) .fst))
  -- So the circle has dimension at most `1`, and `H` has dimension at least `1`.
  have h₁ : L.dimension M (univ : Set (Circle F)) ≤ 1 := by
    have h₂ := dimension_le_dimension_image_add hg huniv (e := 0) fun z =>
      dimension_le_zero_of_finite ((hfib z).subset fun u hu => hu.2)
    refine h₂.trans ?_
    rw [Nat.cast_zero, add_zero]
    exact dimension_line_le (himage huniv)
  have h₂ : ¬ L.dimension M (H : Set (Circle F)) ≤ 0 := fun h => by
    have h₄ := finite_of_dimension_line_le_zero (himage hH) ((dimension_image_le hg hH).trans h)
    have h₅ := h₄.of_finite_fibers g fun z _ => (hfib z).subset fun u hu => hu.2
    exact hinf h₅.to_subtype
  have h₃ : L.dimension M (H : Set (Circle F)) = L.dimension M (univ : Set (Circle F)) := by
    refine le_antisymm (dimension_mono (subset_univ _)) (h₁.trans ?_)
    obtain ⟨n, hn⟩ := exists_dimension_eq L M (Circle F)
    obtain ⟨k, -, hk⟩ := hn (H : Set (Circle F)) ⟨1, H.one_mem⟩
    rw [hk] at h₂ ⊢
    have h₄ : 0 < k := Nat.pos_of_ne_zero fun h₄ => h₂ (by rw [h₄]; rfl)
    exact_mod_cast h₄
  -- So `H` has finite index, and the circle is divisible.
  obtain ⟨_, hk⟩ := exists_index_le L M (Circle F)
  have h₄ := (hk H hH h₃).1
  refine (Subgroup.eq_top_iff' H).2 fun u => ?_
  obtain ⟨w, rfl⟩ := exists_circle_pow_eq u H.index (Nat.pos_of_ne_zero h₄)
  exact H.pow_index_mem w

end Definable

end P0109.General
