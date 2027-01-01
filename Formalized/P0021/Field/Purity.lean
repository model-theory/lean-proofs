module

public import Formalized.P0021.Field.Families
public import Formalized.P0021.Field.PlaneCurves
import Formalized.P0021.ResidueField
import Formalized.P0021.Vanishing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Combinatorics.Pigeonhole

/-!
# The structure induces only the structure of a field

Let the field `K` be a strongly minimal sort of a structure `M`, such that the operations of `K` are
definable in `M`. We assume that the algebraic closure in `M` of elements of `K` is contained in the
algebraic closure in the field, in the uniform form `P0021.AlgebraicFibres`: a definable family of
subsets of `K ^ 2` with finite fibres over the first coordinate lies on curves of bounded degree.
Then every subset of a power of `K` that is definable in `M` is definable in the field
(`P0021.definable_ring_of_isDefinableSetOver`). The proof has three steps.

* Families of subsets of `K ^ 2` with finite fibres (`fieldUniform_plane`). The members lie on
  curves, and every irreducible curve meets them in a finite or a cofinite subset
  (`P0021.finite_or_finite_of_irreducible`).
* Families of subsets of `K × K ^ s` with finite fibres (`fieldUniform_curve`). They are determined
  by finitely many projections to `K ^ 2`.
* All families of subsets of `K ^ m`, by induction on `m` (`fieldUniform_of_definableOver`). The
  fibres over the first coordinate are defined by one formula. Finite choice gives finitely many
  parameters for every fibre, and these parameters form a set of the second kind.
-/

@[expose] public section

open Set Filter MvPolynomial FirstOrder FirstOrder.Language FirstOrder.Ring

namespace P0021

variable {L : Language} {M : Type*} [L.Structure M] {K : Type*} [Field K] [PlotSpace L M K]

variable (L M K) in
/-- The algebraic closure in `M` of elements of the field `K` is contained in the algebraic closure
in the field, in a uniform way: for every definable family of subsets `W c` of `K ^ 2` with finite
fibres over the first coordinate there are polynomials of bounded degree, different from zero, that
vanish on these sets. -/
def AlgebraicFibres : Prop :=
  ∀ {n : ℕ} {W : (Fin n → M) → Set (Fin 2 → K)}, L.DefinableOver (univ : Set M) W →
    (∀ c a, {z | z ∈ W c ∧ z 0 = a}.Finite) →
    ∃ D : ℕ, ∀ c, ∃ P : MvPolynomial (Fin 2) K, P ≠ 0 ∧ P.totalDegree ≤ D ∧ ∀ z ∈ W c, eval z P = 0

/-- The operations of a field are definable in the language of rings. -/
theorem definableFieldSort_ring [CompatibleRing K] : DefinableFieldSort Language.ring K K := by
  have := definableField_ring (F := K)
  exact { definable_add := .add .fst .snd, definable_mul := .mul .fst .snd }

variable [DefinableFieldSort L M K] [IsMinimalSort L M K]

/-! ### Families of plane curves -/

/-- Let `W` be a definable subset of `K ^ 2`, and let `Q` be a polynomial. The set of the zeros of
`Q` in `W` is the set of the zeros of a divisor of `Q`, up to finitely many points. -/
theorem exists_divisor {W : Set (Fin 2 → K)} (hW : L.IsDefinableSetOver (univ : Set M) W)
    (Q : MvPolynomial (Fin 2) K) (hQ : Q ≠ 0) : ∃ Q', Q' ∣ Q ∧
      {z | (z ∈ W ∧ eval z Q = 0) ∧ eval z Q' ≠ 0}.Finite ∧
      {z | eval z Q' = 0 ∧ z ∉ W}.Finite := by
  induction Q using WfDvdMonoid.induction_on_irreducible with
  | zero => exact absurd rfl hQ
  | unit u hu =>
    have h (z : Fin 2 → K) : eval z u ≠ 0 := (hu.map (eval z)).ne_zero
    exact ⟨u, dvd_rfl, by simp [h], by simp [h]⟩
  | mul Q P hQ₀ hP ih =>
    obtain ⟨Q', hQ', h₁, h₂⟩ := ih hQ₀
    rcases finite_or_finite_of_irreducible hP hW with h | h
    · refine ⟨Q', hQ'.mul_left P, (h.union h₁).subset ?_, h₂⟩
      rintro z ⟨⟨hz, hz₁⟩, hz₂⟩
      rw [map_mul, mul_eq_zero] at hz₁
      exact hz₁.imp (fun h => ⟨h, hz⟩) fun h => ⟨⟨hz, h⟩, hz₂⟩
    · refine ⟨P * Q', mul_dvd_mul_left P hQ', h₁.subset ?_, (h.union h₂).subset ?_⟩
      · rintro z ⟨⟨hz, hz₁⟩, hz₂⟩
        rw [map_mul, mul_ne_zero_iff] at hz₂
        rw [map_mul, mul_eq_zero] at hz₁
        exact ⟨⟨hz, hz₁.resolve_left hz₂.1⟩, hz₂.2⟩
      · rintro z ⟨hz, hz₁⟩
        rw [map_mul, mul_eq_zero] at hz
        exact hz.imp (fun h => ⟨h, hz₁⟩) fun h => ⟨h, hz₁⟩

variable [CompatibleRing K] {X : Type*} [PlotSpace L M X] [IsSort L M X]

/-- A definable family of subsets of `K ^ 2` with finite fibres over the first coordinate is
uniformly definable in the field. -/
theorem fieldUniform_plane (halg : AlgebraicFibres L M K) {W : X → Set (Fin 2 → K)}
    (hW : L.DefinableOver (univ : Set M) W) (hfib : ∀ x a, {z | z ∈ W x ∧ z 0 = a}.Finite) :
    FieldUniform W := by
  obtain ⟨n, π, hπ, hπ'⟩ := IsSort.exists_param L M X
  obtain ⟨D, hD⟩ := halg (hW.comp hπ') fun c a => hfib _ a
  -- every member is a curve, up to finitely many points
  have h₁ (x : X) : ∃ q : (Fin 2 → Fin (D + 1)) → K,
      {z | ¬ (z ∈ W x ↔ pol q z = 0)}.Finite := by
    obtain ⟨c, rfl⟩ := hπ x
    obtain ⟨P, hP, hPD, hPW⟩ := hD c
    obtain ⟨Q, hQP, h₂, h₃⟩ := exists_divisor (L := L) (M := M)
      (hW.isDefinableSetOver (.const_sort (π c))) P hP
    have hQD : Q.totalDegree ≤ D := by
      obtain ⟨R, rfl⟩ := hQP
      rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hP) (right_ne_zero_of_mul hP)] at hPD
      omega
    obtain ⟨q, hq⟩ := exists_pol_eq_eval_of_le Q (d := D) fun m hm i =>
      (degreeOf_le_iff.1 (degreeOf_le_totalDegree Q i) m hm).trans hQD
    refine ⟨q, (h₂.union h₃).subset fun z hz => ?_⟩
    simp only [hq, mem_ofPred_eq] at hz
    by_cases hzW : z ∈ W (π c)
    · exact .inl ⟨⟨hzW, hPW z hzW⟩, fun h => hz (iff_of_true hzW h)⟩
    · exact .inr ⟨by_contra fun h => hz (iff_of_false hzW h), hzW⟩
  -- the number of these points is bounded
  obtain ⟨N, hN⟩ := IsMinimalSort.exists_infinite_or_encard_le_pi (L := L) (M := M)
    (S := fun p : X × ((Fin 2 → Fin (D + 1)) → K) => {z | ¬ (z ∈ W p.1 ↔ pol p.2 z = 0)}) (by
      unfold pol
      exact .ofPred (.not (.iff (.mem (hW.comp (by fun_prop)) .snd) (by fun_prop))))
  choose q hq using h₁
  have hT : FieldUniform fun x => {z | ¬ (z ∈ W x ↔ pol (q x) z = 0)} :=
    .of_encard_le (N := N) fun x => (hN (x, q x)).resolve_left (not_infinite.2 (hq x))
  have := definableFieldSort_ring (K := K)
  have hE : FieldUniform fun x => {z | pol (q x) z = 0} :=
    .of_finite (Φ := fun q : (Fin 2 → Fin (D + 1)) → K => {z | pol q z = 0}) (by
      unfold pol
      exact .ofPred (by fun_prop)) fun x => ⟨q x, rfl⟩
  refine (congrArg FieldUniform (funext fun x => Set.ext fun z => ?_)).mp
    ((hE.inter hT.compl).union (hE.compl.inter hT))
  simp only [mem_union, mem_inter_iff, mem_ofPred_eq, mem_compl_iff]
  tauto

/-! ### Families of curves in spaces of higher dimension -/

omit [PlotSpace L M K] [DefinableFieldSort L M K] [IsMinimalSort L M K] [CompatibleRing K] in
/-- A tuple is determined by the values of the polynomial with these coefficients at sufficiently
many points. -/
theorem eq_of_sum_pow_eq {s : ℕ} {u w : Fin s → K} {B : Finset K} (hB : s < B.card)
    (h : ∀ b ∈ B, ∑ i : Fin s, b ^ (i : ℕ) * u i = ∑ i : Fin s, b ^ (i : ℕ) * w i) : u = w := by
  let p : Polynomial K := ∑ i : Fin s, Polynomial.C (u i - w i) * Polynomial.X ^ (i : ℕ)
  have hp : p = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' p B (fun b hb => ?_)
      (lt_of_le_of_lt ?_ hB)
    · rw [Polynomial.eval_finsetSum, ← sub_eq_zero.2 (h b hb), ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp; ring
    · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
        (Polynomial.natDegree_C_mul_X_pow_le _ _).trans i.2.le
  funext i
  have h₁ : p.coeff (i : ℕ) = 0 := by rw [hp]; simp
  simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Fin.val_inj,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h₁
  exact sub_eq_zero.1 h₁

/-- The projection of `K × K ^ s` to `K × K` that is given by the element `b` of `K`. -/
def momentMap {s : ℕ} (b : K) (z : Fin (s + 1) → K) : Fin 2 → K :=
  ![z 0, ∑ i : Fin s, b ^ (i : ℕ) * z i.succ]

/-- A definable family of subsets of `K × K ^ s` with finite fibres over `K` is uniformly definable
in the field. For a member `z` of such a set is determined by its images under finitely many of the
projections `momentMap b`. -/
theorem fieldUniform_curve (halg : AlgebraicFibres L M K) {s : ℕ} {W : X → Set (Fin (s + 1) → K)}
    (hW : L.DefinableOver (univ : Set M) W) (hfib : ∀ x a, {z | z ∈ W x ∧ z 0 = a}.Finite) :
    FieldUniform W := by
  have _ : Infinite K := IsMinimalSort.infinite L M
  have := definableFieldSort_ring (K := K)
  obtain ⟨N, hN⟩ := IsMinimalSort.exists_infinite_or_encard_le_pi (L := L) (M := M)
    (S := fun p : X × K => {z | z ∈ W p.1 ∧ z 0 = p.2}) (.ofPred (by fun_prop))
  obtain ⟨B, hB⟩ := Infinite.exists_subset_card_eq K (N * s + 1)
  have h₁ (b : K) : FieldUniform fun x =>
      momentMap (s := s) b ⁻¹' {u | ∃ z, z ∈ W x ∧ momentMap b z = u} := by
    refine (fieldUniform_plane halg (W := fun x => {u | ∃ z, z ∈ W x ∧ momentMap b z = u})
      (.ofPred ?_) fun x a => ((hfib x a).image (momentMap b)).subset ?_).preimage ?_
    · unfold momentMap
      fun_prop
    · rintro _ ⟨⟨z, hz, rfl⟩, h⟩
      exact ⟨z, ⟨hz, h⟩, rfl⟩
    · unfold momentMap
      fun_prop
  refine (congrArg FieldUniform (funext fun x => Set.ext fun z => ?_)).mp
    (FieldUniform.iInter B fun b _ => h₁ b)
  simp only [mem_iInter, mem_preimage, mem_ofPred_eq]
  refine ⟨fun h => ?_, fun h b _ => ⟨z, h, rfl⟩⟩
  -- one element of the fibre has the same image as `z` for many `b`
  classical
  choose! w hw hw' using h
  have hw₀ (b : K) (hb : b ∈ B) : w b 0 = z 0 := congrFun (hw' b hb) 0
  have hF := (hN (x, z 0)).resolve_left (not_infinite.2 (hfib x (z 0)))
  have hF' : (hfib x (z 0)).toFinset.card ≤ N := by
    rw [(hfib x (z 0)).encard_eq_coe_toFinset_card] at hF
    exact_mod_cast hF
  obtain ⟨z', hz', hcard⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to (s := B)
    (t := (hfib x (z 0)).toFinset) (f := w) (n := s)
    (fun b hb => (Finite.mem_toFinset _).2 ⟨hw b hb, hw₀ b hb⟩) (by
      rw [hB]
      exact Nat.lt_succ_of_le (Nat.mul_le_mul_right s hF'))
  have h₂ : (fun i : Fin s => z' i.succ) = fun i => z i.succ := by
    refine eq_of_sum_pow_eq hcard fun b hb => ?_
    obtain ⟨hb, hb'⟩ := Finset.mem_filter.1 hb
    have h := congrFun (hw' b hb) 1
    rw [hb'] at h
    exact h
  obtain ⟨h₃, h₄⟩ := (Finite.mem_toFinset _).1 hz'
  have h₅ : z' = z := funext (Fin.cases h₄ fun i => congrFun h₂ i)
  exact h₅ ▸ h₃

/-! ### All families -/

/-- **All definable families are uniformly definable in the field.** Let the field `K` be a strongly
minimal sort of the structure `M` with definable operations, such that the algebraic closure in `M`
of elements of `K` is the algebraic closure in the field (`P0021.AlgebraicFibres`). Then every
family of subsets of `K ^ m` that is definable in `M` is uniformly definable in the field `K`. -/
theorem fieldUniform_of_definableOver (halg : AlgebraicFibres L M K) (m : ℕ) :
    ∀ {a : ℕ} {S : (Fin a → K) → Set (Fin m → K)}, L.DefinableOver (univ : Set M) S →
      FieldUniform S := by
  have := definableFieldSort_ring (K := K)
  induction m with
  | zero =>
    intro a S _
    refine .of_eq_or_eq (.const (S := ∅) (.const_prop False)) (.const (S := univ)
      (.const_prop True)) fun x => ?_
    exact (S x).eq_empty_or_nonempty.imp id fun h => Subsingleton.eq_univ_of_nonempty h
  | succ m ih =>
    intro a S hS
    -- the fibres over the first coordinate are defined by one formula
    have htail {n : ℕ} : L.DefinableOver (univ : Set M) fun y : Fin (n + 1) → K => Fin.tail y :=
      .pi fun i => by unfold Fin.tail; fun_prop
    have hS' : L.DefinableOver (univ : Set M) fun y : Fin (a + 1) → K =>
        {v : Fin m → K | Fin.cons (y 0) v ∈ S (Fin.tail y)} :=
      .ofPred (.mem (hS.comp (htail.comp .fst)) (by fun_prop))
    obtain ⟨s, Φ, hΦ, h⟩ := ih hS'
    have hΦ' := definableOver_of_ring (L := L) (M := M) hΦ
    -- choose finitely many parameters for every fibre
    obtain ⟨A, N, hA, hA'⟩ := exists_finite_choice_sort (L := L) (M := M)
      (S := fun y : Fin (a + 1) → K => {c : Fin s → K | ∀ v : Fin m → K,
        Fin.cons (y 0) v ∈ S (Fin.tail y) ↔ v ∈ Φ c}) (.ofPred (.forall_sort (.iff
          (.mem (hS.comp (htail.comp (.comp .fst .fst))) (by fun_prop))
            (.mem (hΦ'.comp (by fun_prop)) .snd))))
    -- the first coordinates with these parameters
    have hW : L.DefinableOver (univ : Set M) fun x : Fin a → K =>
        {w : Fin (s + 1) → K | Fin.tail w ∈ A (Fin.cons (w 0) x)} :=
      .ofPred (.mem (hA.comp (by fun_prop)) (htail.comp .snd))
    obtain ⟨r, Ψ, hΨ, h'⟩ := fieldUniform_curve halg hW fun x t => by
      refine ((finite_of_encard_le_coe (hA' (Fin.cons t x)).2.1).image (Fin.cons t)).subset ?_
      rintro w ⟨hw, rfl⟩
      exact ⟨_, hw, Fin.cons_self_tail w⟩
    have htail' : Language.ring.DefinableOver (univ : Set K)
        fun y : Fin (m + 1) → K => Fin.tail y := .pi fun i => by unfold Fin.tail; fun_prop
    refine ⟨r, fun d => {z | ∃ c : Fin s → K, Fin.cons (z 0) c ∈ Ψ d ∧ Fin.tail z ∈ Φ c},
      .ofPred (.exists_sort (.and (.mem (hΨ.comp (by fun_prop)) (by fun_prop))
        (.mem (hΦ.comp .snd) (htail'.comp (by fun_prop))))), fun x => ?_⟩
    obtain ⟨d, hd⟩ := h' x
    refine ⟨d, Set.ext fun z => ?_⟩
    simp only [← hd, mem_ofPred_eq, Fin.tail_cons, Fin.cons_zero]
    have h₁ {c : Fin s → K} (hc : c ∈ A (Fin.cons (z 0) x)) : z ∈ S x ↔ Fin.tail z ∈ Φ c := by
      have h₂ := (hA' _).1 hc (Fin.tail z)
      simpa using h₂
    constructor
    · intro hz
      obtain ⟨c, hc⟩ := h (Fin.cons (z 0) x)
      obtain ⟨c, hc⟩ := (hA' (Fin.cons (z 0) x)).2.2 ⟨c, fun v => Set.ext_iff.1 hc v⟩
      exact ⟨c, hc, (h₁ hc).1 hz⟩
    · rintro ⟨c, hc, hz⟩
      exact (h₁ hc).2 hz

/-- **Purity.** Under the same hypotheses, every subset of a power of `K` that is definable in `M`
is definable in the field `K`. -/
theorem definable_ring_of_isDefinableSetOver (halg : AlgebraicFibres L M K) {m : ℕ}
    {S : Set (Fin m → K)} (hS : L.IsDefinableSetOver (univ : Set M) S) :
    (univ : Set K).Definable Language.ring S :=
  isDefinableSetOver_iff_definable.1 ((fieldUniform_of_definableOver halg m (a := 0)
    (S := fun _ => S) (.const_set hS)).isDefinableSetOver default)

end P0021
