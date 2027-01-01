module

public import Formalized.P0021.Burden
public import Formalized.P0021.Subsets.MPoints
import Formalized.Common.SaturatedDefinable
import Formalized.P0021.Planes
import Mathlib.Algebra.MvPolynomial.Cardinal
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Definable sets of dimension one have no patterns with two rows

Let `K` be a saturated algebraically closed valued field, and let `E` be a small subfield. Let `S`
be a definable subset of `K ^ n` such that every point of `S` has transcendence degree at most one
over `E`. Then `S` has no pattern with two rows (`P0021.not_hasPattern_of_rk_le_one`). For the
structures of `P0021.BigPair` this means that `M` has no pattern with two rows if its dimension is
one (`P0021.BigPair.not_hasPattern_of_dim_le`).

Proof. For every two coordinates `i` and `j` there is one polynomial `P ≠ 0` in two variables over
`E` with `P (x i, x j) = 0` for all points `x` of `S`, because `K` is saturated
(`P0021.exists_aeval_pair_eq_zero`). For almost all `a` in `K` the polynomial `P (a, Y)` has a
bounded number of zeros (`P0021.exists_finite_forall_encard_le`). So `S` is the union of a finite
set and of finitely many definable sets on which one coordinate determines the point up to a bounded
number of possibilities, and `K` has no pattern with two rows.
-/

@[expose] public section

open Set Cardinal FirstOrder FirstOrder.Language FieldClosure TauCeti

universe u u' v' w'

namespace P0021

variable {K : Type u} [Field K] [ValuedField K] [IsAlgClosed K] {κ : Cardinal.{u}} {E : Subfield K}
  {n : ℕ} {S : Set (Fin n → K)}

omit [IsAlgClosed K] in
/-- Let `S` be a definable set in a saturated valued field such that any two coordinates of the
points of `S` are algebraically dependent over a small subfield `E`. Then there is one algebraic
relation over `E` that holds for all points of `S`. -/
theorem exists_aeval_pair_eq_zero (hK : valLang.IsSaturated κ K) (hκ : ℵ₀ < κ) (hE : #E < κ)
    (hS : DefSet[K] S) (h : ∀ x ∈ S, (fcl K).rk E (range x) ≤ 1) (i j : Fin n) :
    ∃ P : MvPolynomial (Fin 2) E, P ≠ 0 ∧ ∀ x ∈ S, MvPolynomial.aeval ![x i, x j] P = 0 := by
  classical
  by_contra! hP
  let γ := Option {P : MvPolynomial (Fin 2) E // P ≠ 0}
  have hγ : #γ < κ := by
    rw [mk_option]
    refine add_lt_of_lt hκ.le ((mk_subtype_le _).trans_lt ?_) (one_lt_aleph0.trans hκ)
    refine MvPolynomial.cardinalMk_le_max_lift.trans_lt (max_lt (max_lt ?_ ?_) hκ)
    · rwa [lift_id'.{0, u}]
    · exact (lift_lt_aleph0.2 (mk_lt_aleph0 (α := Fin 2))).trans hκ
  obtain ⟨x, hx⟩ := hK.exists_forall_mem hκ.le (γ := γ) hγ (S := fun o => o.elim S fun P =>
    {x | MvPolynomial.aeval ![x i, x j] P.1 ≠ 0}) (fun o => by
      cases o with
      | none => exact isDefinableSetOver_iff_definable.1 hS
      | some P =>
        refine isDefinableSetOver_iff_definable.1 (DefinableOver.not (.eq ?_ .zero))
        exact ((definableOver_aeval E P.1).mono (subset_univ _)).comp
          (g := fun x : Fin n → K => ![x i, x j]) (by fun_prop)) fun s => by
      obtain ⟨x, hxS, hx⟩ := hP (∏ P ∈ Finset.eraseNone s, P.1)
        (Finset.prod_ne_zero_iff.2 fun P _ => P.2)
      refine ⟨x, fun o ho => ?_⟩
      cases o with
      | none => exact hxS
      | some P =>
        rw [map_prod, Finset.prod_ne_zero_iff] at hx
        exact hx P (Finset.mem_eraseNone.2 ho)
  -- the point satisfies an algebraic relation
  have h₁ : (fcl K).rk E (range ![x i, x j]) ≤ 1 := by
    refine ((isPregeometry_fcl K).rk_mono (finite_range x) ?_).trans (h x (hx none))
    refine Subset.trans ?_ ((fcl K).le_closure _)
    rintro _ ⟨k, rfl⟩
    refine .inr ?_
    fin_cases k
    exacts [mem_range_self i, mem_range_self j]
  have h₂ := height_ideal_add_rk E ![x i, x j]
  have h₃ : ideal E ![x i, x j] ≠ ⊥ := by
    intro h₃
    rw [h₃, Ideal.height_bot, zero_add, Nat.card_fin] at h₂
    norm_cast at h₂
    lia
  obtain ⟨P, hP, hP₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h₃
  exact hx (some ⟨P, hP₀⟩) (mem_ideal.1 hP)

/-- Let `P` be a polynomial in two variables that is not zero. Then for almost all `a` the
polynomial `P (a, Y)` has a bounded number of zeros. -/
theorem exists_finite_forall_encard_le {P : MvPolynomial (Fin 2) E} (hP : P ≠ 0) :
    ∃ N : ℕ, {a : K | ¬ {b : K | MvPolynomial.aeval ![a, b] P = 0}.encard ≤ N}.Finite := by
  have hd : Def[K] fun a : K => {b : K | MvPolynomial.aeval ![a, b] P = 0} := by
    refine .ofPred (.eq ?_ .zero)
    exact ((definableOver_aeval E P).mono (subset_univ _)).comp
      (g := fun x : K × K => ![x.1, x.2]) (by fun_prop)
  obtain ⟨N, hN⟩ := exists_ball_K hd
  refine ⟨N, by_contra fun hinf => hP ?_⟩
  -- otherwise `P` vanishes on the product of two infinite sets
  have h₁ : ∀ a ∈ {a : K | ¬ {b : K | MvPolynomial.aeval ![a, b] P = 0}.encard ≤ N},
      ∀ b, MvPolynomial.aeval ![a, b] P = 0 := by
    intro a ha b
    obtain ⟨c, -, ρ, hρ, hball⟩ := (hN a).resolve_left ha
    let q : Polynomial K := MvPolynomial.aeval ![Polynomial.C a, Polynomial.X] P
    have hq (b : K) : q.eval b = MvPolynomial.aeval ![a, b] P := by
      have h := MvPolynomial.comp_aeval_apply (R := E) (f := ![Polynomial.C a, Polynomial.X])
        ((Polynomial.aeval b : Polynomial K →ₐ[K] K).restrictScalars E) P
      have h' : (fun k => ((Polynomial.aeval b : Polynomial K →ₐ[K] K).restrictScalars E)
          (![Polynomial.C a, Polynomial.X] k)) = ![a, b] := by
        ext k
        fin_cases k <;> simp
      rw [h'] at h
      rw [← h, AlgHom.restrictScalars_apply, Polynomial.coe_aeval_eq_eval]
    have hq₀ : q = 0 := Polynomial.eq_zero_of_infinite_isRoot q
      ((infinite_ball c hρ).mono fun b hb => (hq b).trans (hball b hb))
    rw [← hq b, hq₀, Polynomial.eval_zero]
  have h₂ : MvPolynomial.map (algebraMap E K) P = 0 := by
    refine MvPolynomial.funext_set
      ![{a : K | ¬ {b : K | MvPolynomial.aeval ![a, b] P = 0}.encard ≤ N}, univ] (fun k => ?_)
        fun x hx => ?_
    · fin_cases k
      exacts [hinf, infinite_univ]
    · have hx₀ := hx 0 (mem_univ _)
      have h₃ := h₁ _ hx₀ (x 1)
      have h₄ : ![x 0, x 1] = x := by
        ext k
        fin_cases k <;> rfl
      rw [h₄, MvPolynomial.aeval_def, ← MvPolynomial.eval_map] at h₃
      rw [h₃, map_zero]
  exact (MvPolynomial.map_injective _ (algebraMap E K).injective) (h₂.trans (map_zero _).symm)

/-- **Sets of dimension one.** Let `S` be a definable set in a saturated algebraically closed valued
field such that all points of `S` have transcendence degree at most one over a small subfield. Then
`S` has no pattern with two rows. -/
theorem not_hasPattern_of_rk_le_one (hK : valLang.IsSaturated κ K) (hκ : ℵ₀ < κ) (hE : #E < κ)
    (hS : DefSet[K] S) (h : ∀ x ∈ S, (fcl K).rk E (range x) ≤ 1) : ¬ HasPattern K S 2 := by
  intro hpat
  choose P hP₀ hP using exists_aeval_pair_eq_zero hK hκ hE hS h
  choose N hN using fun i j => exists_finite_forall_encard_le (hP₀ i j)
  -- the points that are determined by the coordinate `i`
  let T (i : Fin n) : Set (Fin n → K) :=
    {x | x ∈ S ∧ ∀ j, {b : K | MvPolynomial.aeval ![x i, b] (P i j) = 0}.encard ≤ N i j}
  have hT (i : Fin n) : DefSet[K] (T i) := by
    refine .and hS (.forall_finite fun j => .encard_le (.ofPred (.eq ?_ .zero)))
    exact ((definableOver_aeval E (P i j)).mono (subset_univ _)).comp
      (g := fun x : (Fin n → K) × K => ![x.1 i, x.2]) (by fun_prop)
  have hcov : S ⊆ (⋃ i, T i) ∪ Set.pi univ fun i => ⋃ j,
      {a : K | ¬ {b : K | MvPolynomial.aeval ![a, b] (P i j) = 0}.encard ≤ N i j} := by
    intro x hx
    by_cases hx' : ∃ i, ∀ j, {b : K | MvPolynomial.aeval ![x i, b] (P i j) = 0}.encard ≤ N i j
    · obtain ⟨i, hi⟩ := hx'
      exact .inl (mem_iUnion.2 ⟨i, hx, hi⟩)
    · push Not at hx'
      refine .inr fun i _ => mem_iUnion.2 ?_
      obtain ⟨j, hj⟩ := hx' i
      exact ⟨j, not_le.2 hj⟩
  rcases hasPattern_union (hpat.mono_set hcov) with h₁ | h₁
  · obtain ⟨i, hi⟩ := exists_hasPattern_of_iUnion h₁
    refine not_hasPattern_pi (K := K) 1 (hi.of_relation
      (G := {p : (Fin n → K) × (Fin 1 → K) | p.1 ∈ T i ∧ p.1 i = p.2 0}) (N₀ := ∏ j, N i j) ?_
        (fun u => ?_) fun x hx => ⟨fun _ => x i, mem_univ _, hx, rfl⟩)
    · exact .and (DefinableOver.comp (hT i) .fst) (by fun_prop)
    · by_cases hu : ∃ x ∈ T i, x i = u 0
      · obtain ⟨x₀, hx₀, hx₀u⟩ := hu
        refine (encard_le_encard (t := Set.pi univ fun j =>
          {b : K | MvPolynomial.aeval ![u 0, b] (P i j) = 0}) ?_).trans ?_
        · rintro x ⟨hx, hxu⟩ j -
          have h₂ := hP i j x hx.1
          have hxu : x i = u 0 := hxu
          rwa [hxu] at h₂
        · rw [encard_pi_eq_prod_encard, Nat.cast_prod]
          refine Finset.prod_le_prod fun j _ => ?_
          rw [← hx₀u]
          exact hx₀.2 j
      · refine (encard_eq_zero.2 (eq_empty_iff_forall_notMem.2 ?_)).trans_le zero_le
        exact fun x hx => hu ⟨x, hx.1, hx.2⟩
  · exact not_hasPattern_of_finite (Set.Finite.pi' fun i => finite_iUnion fun j => hN i j) 1
      (h₁.mono_set fun x hx i => hx i (mem_univ i))

namespace BigPair

variable {L' : Language.{u', v'}} {M : Type u} [L'.Structure M] (BP : BigPair K κ L' M n)

/-- If the structure `M` has dimension one, then it has no pattern with two rows. -/
theorem not_hasPattern_of_dim_le (h : BP.dim ≤ 1) :
    letI := BP.plotSpace; ¬ HasPattern K (univ : Set M) 2 := by
  let _ := BP.plotSpace
  have _ := BP.isSort
  have hemb := BP.def_emb
  intro hpat
  refine not_hasPattern_of_rk_le_one (S := range BP.emb) BP.isMonster.isSaturated BP.aleph0_lt
    BP.mk_E_lt ?_ ?_ (hpat.of_relation (G := {p : M × (Fin n → K) | BP.emb p.1 = p.2}) (N₀ := 1) ?_
      (fun x => ?_) fun m _ => ⟨_, mem_range_self m, rfl⟩)
  · exact .exists_sort (.eq_sort (hemb.comp .snd) .fst)
  · rintro _ ⟨m, rfl⟩
    exact (rk_emb_le le_rfl m).trans h
  · exact .eq_sort (hemb.comp .fst) .snd
  · refine encard_le_one_iff.2 fun a b ha hb => BP.injective ?_
    have ha : BP.emb a = x := ha
    have hb : BP.emb b = x := hb
    rw [ha, hb]

end BigPair

end P0021
