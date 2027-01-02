module

public import Formalized.P0025.Addition.Clauses
public import Formalized.P0025.Dichotomy.Defs
public import Formalized.P0025.Dichotomy.Models
public import Formalized.P0025.Sentences.Main
import Formalized.P0025.Addition.Copy
import Formalized.P0025.Addition.Transfer
import Mathlib.Tactic.LinearCombination

/-!
# P0025: the addition is recursively saturated

Let `M` be a model of `PA⁻` with division with remainder that has a nonstandard initial segment `J`
that satisfies Peano arithmetic. We show that the structure `(M, +)` is recursively saturated
(`P0025.isRecursivelySaturated_of_hasPASegment`).

Let `b` be a tuple in `M`, and let `p` be a computable set of formulas such that every finite part
of `p` is satisfied by some element. We replace `b` by a copy `b'` in `J`. In `J` there is an
element `x'` that satisfies all formulas in `p` for `b'`, and `ρ x' + L(b') = L'(b')` with
coefficients that are small in comparison with the bound for the copy. We take the element `x` of
`M` with `ρ x + L(b) = L'(b)`. Then `(b, x)` and `(b', x')` satisfy the same linear inequalities and
congruences with standard coefficients, and hence the same formulas.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

universe u

namespace P0025

open Question

variable {M J : Type u} [PAMinus M] [PAMinus J] {g : J →+* M}

/-- If two tuples in `M` and in `J` satisfy the same inequalities and congruences, then the finite
sets of formulas `φ(b, x)` that are satisfied by some element `x` are the same. -/
theorem exists_forall_realize (hM : DivStd M) (hJ : DivStd J) {m : ℕ} {b : Fin m → M}
    {β : Fin m → J} (h : ∀ a : Lit m, a.Holds b ↔ a.Holds β)
    (s : Finset (addLang.BoundedFormula (Fin m) 1))
    (hs : ∃ x, ∀ φ ∈ s, @BoundedFormula.Realize addLang M (@addStructure M (lstr M)) _ _ φ b ![x]) :
    ∃ x, ∀ φ ∈ s, @BoundedFormula.Realize addLang J (@addStructure J (lstr J)) _ _ φ β ![x] := by
  have key {N : Type u} [PAMinus N] (c : Fin m → N) :
      ((s.toList.map trF).foldr (· ⊓ ·) ⊤ :
        Language.presburger.BoundedFormula Empty (m + 1)).ex.Realize default c ↔
      ∃ x, ∀ φ ∈ s, @BoundedFormula.Realize addLang N (@addStructure N (lstr N)) _ _ φ c ![x] := by
    refine BoundedFormula.realize_ex.trans (exists_congr fun x => ?_)
    rw [BoundedFormula.realize_foldr_inf]
    have h₁ : (Fin.snoc c x : Fin (m + 1) → N) = Fin.append c ![x] :=
      (Fin.append_right_eq_snoc c ![x]).symm
    simp only [List.mem_map, Finset.mem_toList, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, h₁, realize_trF]
  rw [← key] at hs ⊢
  exact (realize_iff_of_lits hM hJ h _).1 hs

/-- **The addition is recursively saturated**, if there are a nonstandard initial segment with
induction and division with remainder. -/
theorem isRecursivelySaturated_of_isInitial (hg : IsInitial g)
    (hdiv : ∀ y z : M, 0 < z → ∃ q j, y = z * q + j ∧ j < z)
    (hind : ∀ (n : ℕ) (φ : lang.BoundedFormula Empty (n + 1)), @SatisfiesInduction J (lstr J) n φ)
    {K : J} (hK : ∀ k : ℕ, (k : J) < K) :
    @IsRecursivelySaturated M (@addStructure M (lstr M)) := by
  classical
  intro m b p hp hfin
  have hM := divStd_of_div hdiv
  have hJ := divStd_of_isInitial hg hM
  obtain ⟨R, _, _, _, f, hf⟩ := exists_ring M
  obtain ⟨H, hH, hcopy⟩ := exists_copy hind hf hg hdiv hK m
  obtain ⟨h, hh, D, hD₀, hhH, hD⟩ := exists_divisible hind hK hH
  have hmono {x y : J} (hxy : x ≤ y) : f (g x) ≤ f (g y) :=
    hf.le_iff.2 (hg.strictMono.monotone hxy)
  have hnat (n : ℕ) : f (g (n : J)) = n := by rw [map_natCast, map_natCast]
  have hhh : f (g h) * f (g h) ≤ f (g H) := by
    rw [← map_mul, ← map_mul]
    exact hmono hhH
  have hh₀ : 0 ≤ f (g h) := hf.map_nonneg _
  have hhn (n : ℕ) : (n : R) ≤ f (g h) := hnat n ▸ hmono (hh n).le
  have hhH' : f (g h) ≤ f (g H) :=
    (le_mul_of_one_le_left hh₀ (by simpa using hhn 1)).trans hhh
  have hH₀ : 0 ≤ f (g H) := hf.map_nonneg _
  -- the copy
  obtain ⟨b', hb'm, hb'd, hb's⟩ := hcopy (fun i => f (b i)) D hD₀
  have hb'₀ (i : Fin m) : 0 ≤ b' i := by
    have h₁ := hb's 0 (Pi.single i 1) (by rwa [abs_zero]) fun j => by
      rcases eq_or_ne j i with rfl | hj
      · rw [Pi.single_eq_same, abs_one]
        exact (by simpa using hhn 1 : (1 : R) ≤ f (g h)).trans hhH'
      · rwa [Pi.single_eq_of_ne hj, abs_zero]
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, zero_add] at h₁
    exact h₁.1 (hf.map_nonneg _)
  choose β hβ using fun i => exists_of_mem_hull hg (hb'm i) (hb'₀ i)
  have hdvd (c₀ : R) (c : Fin m → R) :
      f (g D) ∣ (c₀ + ∑ i, c i * f (b i)) - (c₀ + ∑ i, c i * b' i) := by
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun i _ => ?_
    rw [← mul_sub]
    exact (hb'd i).mul_left _
  have hdiv' {i : J} (hi : i ≤ h * h) (hi' : 1 ≤ i) : f (g i) ∣ f (g D) := by
    obtain ⟨c, rfl⟩ := hD i hi hi'
    exact ⟨f (g c), by rw [map_mul, map_mul]⟩
  have h1h : 1 ≤ h := by simpa using (hh 1).le
  have hsize {n n' s : ℕ} (h₁ : n ≤ s) (h₂ : n' ≤ s) : |(n : R) - n'| ≤ s :=
    abs_sub_le_of_nonneg_of_le (Nat.cast_nonneg _) (Nat.cast_le.2 h₁) (Nat.cast_nonneg _)
      (Nat.cast_le.2 h₂)
  -- the copy satisfies the same inequalities and congruences
  have hlit (a : Lit m) : a.Holds b ↔ a.Holds β := by
    rw [← Lit.holds_comp hg]
    let s : ℕ := a.2.1.1 + a.2.2.1 + (∑ i, a.2.1.2 i + ∑ i, a.2.2.2 i)
    have hs : (s : R) ≤ f (g H) := (hhn s).trans hhH'
    refine Lit.holds_congr hf ?_ fun ha => ?_
    · simp only [hβ]
      refine hb's _ _ ((hsize (s := s) (by omega) (by omega)).trans hs) fun i =>
        (hsize (s := s) ?_ ?_).trans hs
      · have := Finset.single_le_sum (f := a.2.2.2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      · have := Finset.single_le_sum (f := a.2.1.2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
    · simp only [hβ]
      refine dvd_trans ?_ (hdvd _ _)
      rw [← hnat]
      exact hdiv' ((hh _).le.trans (le_mul_of_one_le_left' h1h))
        (Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 ha))
  -- a solution in the initial segment
  obtain ⟨Q, hQ, hQ₁, hQ₂⟩ := exists_computable_clauses hp
  obtain ⟨C⟩ := nonempty_clauseFml hQ
  have hfinJ (N : ℕ) : ∃ x : J, C.Good K (N : J) (Fin.append β ![x]) := by
    choose φ hφ hφ' using hQ₁
    let s : Finset (addLang.BoundedFormula (Fin m) 1) := (Finset.range (N + 1)).biUnion fun e =>
      if he : InSet Q e then {φ _ he.1} else ∅
    have hsp : ↑s ⊆ p := by
      intro ψ hψ
      obtain ⟨e, _, he⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hψ)
      split at he
      · rw [Finset.mem_singleton.1 he]
        exact hφ _ _
      · exact absurd he (Finset.notMem_empty _)
    obtain ⟨x, hx⟩ := exists_forall_realize hM hJ hlit s (hfin s hsp)
    refine ⟨x, (ClauseFml.good_natCast hK N _).2 fun e he hQe => ?_⟩
    have h₁ := hx (φ _ hQe.1) (Finset.mem_biUnion.2 ⟨e,
      Finset.mem_range.2 (Nat.lt_succ_of_le he), by
        rw [dite_eq_left hQe]
        exact Finset.mem_singleton_self _⟩)
    obtain ⟨a, ha, ha'⟩ := hφ' _ hQe.1 J hJ β x h₁
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ha
    exact ⟨v, hv, ha'⟩
  obtain ⟨κ, X, hκ, hρ, heq, hgood⟩ := exists_solution hind C hK hh β hfinJ
  -- the coefficients of the equation
  let P : R := f (g (head κ))
  let E₀ : R := f (g (κ (Fin.castAdd _ 2))) - f (g (κ (Fin.castAdd _ 1)))
  let E : Fin m → R := fun i => f (g (κ (Fin.natAdd 3 (Fin.natAdd m i)))) -
    f (g (κ (Fin.natAdd 3 (Fin.castAdd m i))))
  have hP : 1 ≤ P := by simpa using hmono hρ
  have hP₀ : 0 < P := one_pos.trans_le hP
  have hPh : P ≤ f (g h) := hmono (hκ _)
  have hcoef (i j : Fin (3 + (m + m))) : |f (g (κ i)) - f (g (κ j))| ≤ f (g h) :=
    abs_sub_le_of_nonneg_of_le (hf.map_nonneg _) (hmono (hκ i)) (hf.map_nonneg _) (hmono (hκ j))
  have hX : P * f (g X) = E₀ + ∑ i, E i * b' i := by
    have h₁ := congrArg (fun z => f (g z)) heq
    simp only [lhs, rhs, map_add, map_sum, map_mul, hβ] at h₁
    simp only [E₀, E, sub_mul, Finset.sum_sub_distrib, P]
    linear_combination h₁
  -- the solution in `M`
  have hhh₁ : h ≤ h * h := le_mul_of_one_le_left' h1h
  have hPD : P ∣ E₀ + ∑ i, E i * f (b i) := by
    refine (dvd_iff_dvd_of_dvd_sub ((hdiv' ((hκ _).trans hhh₁) hρ).trans (hdvd E₀ E))).2 ?_
    rw [← hX]
    exact dvd_mul_right _ _
  have hpos : 0 ≤ E₀ + ∑ i, E i * f (b i) := by
    refine (hb's E₀ E ((hcoef _ _).trans hhH') fun i => (hcoef _ _).trans hhH').2 ?_
    rw [← hX]
    exact mul_nonneg hP₀.le (hf.map_nonneg _)
  obtain ⟨t, ht⟩ := hPD
  obtain ⟨x, rfl⟩ := hf.exists_eq ((mul_nonneg_iff_of_pos_left hP₀).1 (ht ▸ hpos))
  -- the two tuples satisfy the same inequalities and congruences
  have hagree (a : Lit (m + 1)) :
      a.Holds (Fin.append b ![x]) ↔ a.Holds (Fin.append β ![X]) := by
    rw [← Lit.holds_comp hg]
    let c₀ : R := (a.2.2.1 : R) - a.2.1.1
    let c : Fin m → R := fun i => (a.2.2.init.2 i : R) - a.2.1.init.2 i
    let α : R := (a.2.2.last : R) - a.2.1.last
    have hgen {y : Fin m → R} {ξ : R} (hξ : P * ξ = E₀ + ∑ i, E i * y i) :
        P * (c₀ + ∑ i, c i * y i + α * ξ) =
          (P * c₀ + α * E₀) + ∑ i, (P * c i + α * E i) * y i := by
      have h₁ : ∑ i, (P * c i + α * E i) * y i = P * ∑ i, c i * y i + α * ∑ i, E i * y i := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [h₁]
      linear_combination α * hξ
    have e₁ : a.diff (fun i => f (Fin.append b ![x] i)) = c₀ + ∑ i, c i * f (b i) + α * f x := by
      rw [comp_append, Lit.diff_append]
    have e₂ : a.diff (fun i => f (g (Fin.append β ![X] i))) =
        c₀ + ∑ i, c i * b' i + α * f (g X) := by
      rw [comp_append (fun z => f (g z)), Lit.diff_append]
      simp only [hβ, c₀, c, α]
    have h₁ := hgen (y := fun i => f (b i)) (ξ := f x) ht.symm
    have h₂ := hgen (y := b') (ξ := f (g X)) hX
    -- the coefficients are small
    let s : ℕ := a.2.1.1 + a.2.2.1 + (∑ i, a.2.1.2 i + ∑ i, a.2.2.2 i)
    have hbound {u v : R} (hu : |u| ≤ s) (hv : |v| ≤ f (g h)) (hα : |α| ≤ s) :
        |P * u + α * v| ≤ f (g H) := by
      have hs₀ : (0 : R) ≤ s := Nat.cast_nonneg s
      calc |P * u + α * v| ≤ |P * u| + |α * v| := abs_add_le _ _
        _ = P * |u| + |α| * |v| := by rw [abs_mul, abs_mul, abs_of_pos hP₀]
        _ ≤ f (g h) * s + s * f (g h) := by gcongr
        _ = ((2 * s : ℕ) : R) * f (g h) := by push_cast; ring
        _ ≤ f (g h) * f (g h) := mul_le_mul_of_nonneg_right (hhn _) hh₀
        _ ≤ f (g H) := hhh
    have hs₁ (i : Fin (m + 1)) : a.2.1.2 i ≤ s := by
      have := Finset.single_le_sum (f := a.2.1.2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    have hs₂ (i : Fin (m + 1)) : a.2.2.2 i ≤ s := by
      have := Finset.single_le_sum (f := a.2.2.2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    have hα : |α| ≤ s := hsize (hs₂ _) (hs₁ _)
    refine Lit.holds_congr hf ?_ fun ha => ?_
    · rw [e₁, e₂, ← mul_nonneg_iff_of_pos_left hP₀, h₁, ← mul_nonneg_iff_of_pos_left
        (b := c₀ + ∑ i, c i * b' i + α * f (g X)) hP₀, h₂]
      exact hb's _ _ (hbound (hsize (by omega) (by omega)) (hcoef _ _) hα) fun i =>
        hbound (hsize (hs₂ _) (hs₁ _)) (hcoef _ _) hα
    · rw [e₁, e₂]
      refine (mul_dvd_mul_iff_left hP₀.ne').1 ?_
      rw [mul_sub, h₁, h₂]
      refine dvd_trans ?_ (hdvd _ _)
      rw [← hnat, ← map_mul, ← map_mul]
      have ha' : (1 : J) ≤ a.1 := Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 ha)
      exact hdiv' (mul_le_mul' (hκ _) (hh _).le) (one_le_mul hρ ha')
  exact ⟨x, fun φ hφ => hQ₂ φ hφ M hM b x fun c hc => by
    obtain ⟨a, ha, ha'⟩ := ClauseFml.exists_of_good hK hgood hc
    exact ⟨a, ha, fun h => ha' ((hagree a).1 h)⟩⟩

/-- Division with remainder in the usual form. -/
theorem exists_div_of_factRem (h : factRem.Holds M) (y z : M) (hz : 0 < z) :
    ∃ q j, y = z * q + j ∧ j < z := by
  obtain ⟨c, rfl⟩ := (eq_zero_or_eq_add_one z).resolve_left hz.ne'
  obtain ⟨r, _, hr, q, _, hq⟩ := (holds_remFml _).1 (h ![y, c, 0])
  have hr : r ≤ (0 + 1) * c := hr
  have hq : y = q * ((0 + 1) * c + 1) + r := hq
  rw [zero_add, one_mul] at hr hq
  exact ⟨q, r, by rw [hq, mul_comm], lt_add_one_iff.2 hr⟩

/-- **The addition is recursively saturated.** Let `M` be a model of `PA⁻` that has a nonstandard
initial segment that satisfies Peano arithmetic, and suppose that division with remainder is
possible in `M`. Then the structure `(M, +)` is recursively saturated. -/
theorem isRecursivelySaturated_of_hasPASegment (h : @HasPASegment M (lstr M))
    (hrem : factRem.Holds M) : @IsRecursivelySaturated M (@addStructure M (lstr M)) := by
  obtain ⟨S, hS, ⟨x, hx, hx'⟩, hind⟩ := hasPASegment_iff.1 h
  let _ := paMinusSubsemiring S hS
  exact isRecursivelySaturated_of_isInitial (isInitial_subtype S hS) (exists_div_of_factRem hrem)
    hind (K := ⟨x, hx⟩) fun k => hx' k

end P0025
