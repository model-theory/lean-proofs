module

public import Formalized.P0021.Germs

/-!
# Definable subsets of powers of the residue field

Let `K` be an algebraically closed field with a nontrivial valuation, and let `k` be the residue
field. Every subset of a power of `k` that is definable in the valued field `K` is definable in the
field `k` (`P0021.definable_ring_of_defSet`). The paper quotes this in Fact 2.1 (e).

For the proof let `S` be such a subset. By quantifier elimination the set of all tuples `x` with
residues in `S` is described by comparisons `v (P x) ≤ v (Q x)` for finitely many polynomials. We
choose for every point `α` a suitable tuple `x` with the residues `α`, namely `x = a + c • u`, where
`a` is one such tuple, `v c` is smaller than `1` but close to `1`, and `u` is generic. The value of
a polynomial `P` with integral coefficients and a nonzero reduction `P'` at `x` is `v c ^ m`, where
`m` is the order of vanishing of `P'` at `α` (`P0021.exists_forall_v_pol_eq`). So the comparisons at
`x` are comparisons of orders of vanishing, and these are conditions on `α` that can be expressed by
polynomials.
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language FirstOrder.Ring TauCeti

universe u

namespace P0021

/-! ### Polynomial conditions in a field -/

section Ring

variable {F : Type*} [Field F] [CompatibleRing F]

/-- The operations of a field are definable in the language of rings. -/
theorem definableField_ring : DefinableField Language.ring F := by
  constructor
  · refine empty_definable_iff.2
      ⟨((Term.var (some 0) + Term.var (some 1) : Language.ring.Term (Option (Fin 2)))).equal
        (Term.var none), ?_⟩
    ext w
    simp [Function.tupleGraph]
  · refine empty_definable_iff.2
      ⟨((Term.var (some 0) * Term.var (some 1) : Language.ring.Term (Option (Fin 2)))).equal
        (Term.var none), ?_⟩
    ext w
    simp [Function.tupleGraph]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

/-- The coefficients of `P (α + Y)` are definable functions of `α`. -/
theorem definableOver_shift (c : (ι → Fin (d + 1)) → F) (μ : ι → Fin (d + 1)) :
    Language.ring.DefinableOver (univ : Set F) fun α : ι → F => shift α c μ := by
  have := definableField_ring (F := F)
  have hc (a : F) : a ∈ Language.ring.dcl F (univ : Set F) :=
    (Language.ring.dcl F).le_closure _ (mem_univ a)
  have hpow (i : ι) (n : ℕ) : Language.ring.DefinableOver (univ : Set F)
      fun α : ι → F => α i ^ n := by
    induction n with
    | zero => simpa using DefinableOver.one
    | succ n ih => simpa only [pow_succ] using ih.mul (.apply i)
  have hprod (s : Finset ι) (ν : ι → Fin (d + 1)) : Language.ring.DefinableOver (univ : Set F)
      fun α : ι → F => ∏ i ∈ s, (((ν i : ℕ).choose (μ i) : ℕ) : F) * α i ^ ((ν i : ℕ) - μ i) := by
    induction s using Finset.induction_on with
    | empty => simpa using DefinableOver.one
    | insert i s hi ih =>
      simpa [Finset.prod_insert hi] using ((DefinableOver.const (hc _)).mul (hpow i _)).mul ih
  exact .sum fun ν => (DefinableOver.const (hc _)).mul (hprod Finset.univ ν)

end Ring

/-! ### The order of vanishing -/

section Order

variable {ι : Type} [Fintype ι] {d : ℕ}

/-- The degree of a monomial. -/
def deg (ν : ι → Fin (d + 1)) : ℕ := ∑ i, (ν i : ℕ)

/-- The number `m` is the least degree of a monomial with a nonzero coefficient. -/
def IsOrder {F : Type*} [Zero F] (c : (ι → Fin (d + 1)) → F) (m : ℕ) : Prop :=
  (∃ ν, c ν ≠ 0 ∧ deg ν = m) ∧ ∀ ν, c ν ≠ 0 → m ≤ deg ν

theorem exists_isOrder {F : Type*} [Zero F] {c : (ι → Fin (d + 1)) → F} (hc : c ≠ 0) :
    ∃ m, IsOrder c m := by
  classical
  have h : ∃ m, ∃ ν, c ν ≠ 0 ∧ deg ν = m := by
    obtain ⟨ν, hν⟩ := Function.ne_iff.1 hc
    exact ⟨_, ν, hν, rfl⟩
  exact ⟨Nat.find h, Nat.find_spec h, fun ν hν => Nat.find_min' h ⟨ν, hν, rfl⟩⟩

theorem IsOrder.le_iff {F : Type*} [Zero F] {c c' : (ι → Fin (d + 1)) → F} {m m' : ℕ}
    (h : IsOrder c m) (h' : IsOrder c' m') :
    m' ≤ m ↔ ∀ ν, c ν ≠ 0 → ∃ μ, c' μ ≠ 0 ∧ deg μ ≤ deg ν := by
  constructor
  · intro hm ν hν
    obtain ⟨μ, hμ, hμ'⟩ := h'.1
    exact ⟨μ, hμ, hμ'.le.trans (hm.trans (h.2 ν hν))⟩
  · intro hc
    obtain ⟨ν, hν, hν'⟩ := h.1
    obtain ⟨μ, hμ, hμ'⟩ := hc ν hν
    exact (h'.2 μ hμ).trans (hμ'.trans hν'.le)

end Order

/-! ### Values at suitable points -/

section Points

variable {K : Type u} [Field K] [ValuedField K] {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

/-- The coefficients of `P (a + Y)` are integral if `a` and the coefficients of `P` are integral,
and their residues are the coefficients of the shift of the reduction of `P`. -/
theorem rs_shift {a : ι → K} (ha : ∀ i, v (a i) ≤ 1) {c : (ι → Fin (d + 1)) → K}
    (hc : ∀ ν, v (c ν) ≤ 1) (μ : ι → Fin (d + 1)) : v (shift a c μ) ≤ 1 ∧
      rs (shift a c μ) = shift (fun i => rs (a i)) (fun ν => rs (c ν)) μ := by
  obtain ⟨a, rfl⟩ : ∃ a' : ι → O K, (fun i => (a' i : K)) = a :=
    ⟨fun i => ⟨a i, ((O K).valuation_le_one_iff _).1 (ha i)⟩, rfl⟩
  obtain ⟨c, rfl⟩ : ∃ c' : (ι → Fin (d + 1)) → O K, (fun ν => (c' ν : K)) = c :=
    ⟨fun ν => ⟨c ν, ((O K).valuation_le_one_iff _).1 (hc ν)⟩, rfl⟩
  have h₁ (x : O K) : rs (x : K) = IsLocalRing.residue (O K) x :=
    rs_of_le (((O K).valuation_le_one_iff _).2 x.2)
  have h₂ : shift (fun i => (a i : K)) (fun ν => (c ν : K)) μ = ((∑ ν, c ν *
      ∏ i, (((ν i : ℕ).choose (μ i) : ℕ) : O K) * a i ^ ((ν i : ℕ) - μ i) : O K) : K) := by
    simp [shift]
  rw [h₂]
  refine ⟨((O K).valuation_le_one_iff _).2 (Subtype.property _), ?_⟩
  rw [h₁]
  simp only [h₁, shift, map_sum, map_mul, map_prod, map_natCast, map_pow]

/-- Every family of coefficients is a multiple of a family with integral coefficients and a nonzero
reduction. -/
theorem exists_eq_smul (p : (ι → Fin (d + 1)) → K) : ∃ (b : K) (q : (ι → Fin (d + 1)) → K),
    p = b • q ∧ (∀ ν, v (q ν) ≤ 1) ∧ (fun ν => rs (q ν)) ≠ 0 := by
  by_cases hp : p = 0
  · refine ⟨0, fun _ => 1, by simp [hp], fun ν => by simp, fun h => ?_⟩
    simpa using congrFun h default
  · obtain ⟨e, he⟩ := exists_v_eq_nrm p
    have hpe : p e ≠ 0 := fun h => hp (nrm_eq_zero_iff.1 (by rw [← he, h, map_zero]))
    refine ⟨p e, fun ν => p ν / p e, ?_, fun ν => ?_, fun h => ?_⟩
    · ext ν
      simp [mul_div_cancel₀, hpe]
    · rw [map_div₀, he]
      exact div_le_one_of_le₀ (v_le_nrm _ _) zero_le
    · have := congrFun h e
      simp [hpe] at this

variable [IsAlgClosed K]

/-- Let `q j` be finitely many polynomials with integral coefficients and nonzero reductions, and
let `a` be a tuple of integral elements with the residues `α`. There are a tuple `x` with the same
residues and an element `ρ < 1` of the value group such that the value of `q j` at `x` is `ρ ^ m j`,
where `m j` is the order of vanishing of the reduction of `q j` at `α`. Moreover, we can find `ρ`
arbitrarily close to `1`. -/
theorem exists_forall_v_pol_eq {κ : Type*} [Finite κ] {q : κ → (ι → Fin (d + 1)) → K}
    (hq : ∀ j ν, v (q j ν) ≤ 1) (hq' : ∀ j, (fun ν => rs (q j ν)) ≠ 0) {a : ι → K}
    (ha : ∀ i, v (a i) ≤ 1) {s : Set (Γ K)} (hs : s.Finite) (hs' : ∀ γ ∈ s, γ < 1) :
    ∃ (x : ι → K) (ρ : Γ K) (m : κ → ℕ), 0 < ρ ∧ ρ < 1 ∧ (∀ i, rs (x i) = rs (a i)) ∧ ∀ j,
      v (pol (q j) x) = ρ ^ m j ∧ (∀ γ ∈ s, γ < ρ ^ m j) ∧
        IsOrder (shift (fun i => rs (a i)) fun ν => rs (q j ν)) (m j) := by
  classical
  -- the orders of vanishing
  have hne (j) : shift (fun i => rs (a i)) (fun ν => rs (q j ν)) ≠ 0 := fun h => by
    obtain ⟨y, -, hy⟩ := exists_forall_pol_ne_zero (F := k K) (fun _ : Unit => fun ν => rs (q j ν))
      fun _ => hq' j
    refine hy () ?_
    have h₁ : y = (fun i => rs (a i)) + (y - fun i => rs (a i)) := by abel
    rw [h₁, ← pol_shift, h, pol_zero]
  choose m hm using fun j => exists_isOrder (hne j)
  have hmD (j) : m j ≤ Fintype.card ι * d := by
    obtain ⟨ν, -, hν⟩ := (hm j).1
    rw [← hν, deg, ← smul_eq_mul, ← Finset.card_univ]
    exact Finset.sum_le_card_nsmul _ _ _ fun i _ => Nat.le_of_lt_succ (ν i).2
  -- an element `ρ` close to `1`
  let s' : Set (Γ K) := s ∪ {γ | γ < 1 ∧ ∃ j ν, v (shift a (q j) ν) = γ}
  have hs'fin : s'.Finite := by
    have := Fintype.ofFinite κ
    refine hs.union ((finite_range fun p : κ × (ι → Fin (d + 1)) => v (shift a (q p.1) p.2)).subset
      ?_)
    rintro γ ⟨-, j, ν, h⟩
    exact ⟨(j, ν), h⟩
  obtain ⟨σ, hσ, hσ'⟩ := exists_mul_sq_lt_one hs'fin (by
    rintro γ (h | h)
    exacts [hs' γ h, h.1])
  obtain ⟨τ, hτ, hτ'⟩ := exists_pow_le hσ (Fintype.card ι * d)
  have hτ₀ : 0 < τ := zero_lt_one.trans hτ
  have hσ₀ : 0 < σ := zero_lt_one.trans hσ
  have hρ₁ : τ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hτ
  have hsmall {γ : Γ K} (hγ : γ ∈ s') (j) : γ < τ⁻¹ ^ m j := by
    have h₁ : γ * σ < 1 := lt_of_le_of_lt (le_mul_of_one_le_right zero_le hσ.le) (hσ' γ hγ)
    have h₂ : τ ^ m j ≤ σ := (pow_le_pow_right₀ hτ.le (hmD j)).trans hτ'
    rw [inv_pow, ← one_div, lt_div_iff₀ (pow_pos hτ₀ _)]
    exact lt_of_le_of_lt (by gcongr) h₁
  obtain ⟨c, hc⟩ := v_surjective τ⁻¹
  obtain ⟨u, hu, hu'⟩ := exists_unit_v_pol_eq fun j => scale (fun _ => c) (shift a (q j))
  refine ⟨a + (fun _ => c) * u, τ⁻¹, m, inv_pos.2 hτ₀, hρ₁, fun i => ?_, fun j =>
    ⟨?_, fun γ hγ => hsmall (.inl hγ) j, hm j⟩⟩
  · have h₁ : v (c * u i) < 1 := by rwa [map_mul, hu, mul_one, hc]
    have h₂ : (a + (fun _ => c) * u : ι → K) i = a i + c * u i := rfl
    rw [h₂, rs_add (ha i) h₁.le, (rs_eq_zero_iff h₁.le).2 h₁, add_zero]
  · rw [← pol_shift, ← pol_scale, hu']
    -- the values of the coefficients
    have h₁ (ν : ι → Fin (d + 1)) : v (scale (fun _ => c) (shift a (q j)) ν) =
        v (shift a (q j) ν) * τ⁻¹ ^ deg ν := by
      simp only [scale, deg, map_mul, map_pow, hc, Finset.prod_pow_eq_pow_sum]
    refine le_antisymm (nrm_le_iff.2 fun ν => ?_) ?_
    · obtain ⟨h₂, h₃⟩ := rs_shift ha (hq j) ν
      rw [h₁]
      by_cases h₄ : rs (shift a (q j) ν) = 0
      · have h₅ := hsmall (.inr ⟨(rs_eq_zero_iff h₂).1 h₄, j, ν, rfl⟩) j
        exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hρ₁.le)).trans h₅.le
      · rw [h₃] at h₄
        exact (mul_le_of_le_one_left zero_le h₂).trans
          (pow_le_pow_of_le_one zero_le hρ₁.le ((hm j).2 ν h₄))
    · obtain ⟨ν, hν, hν'⟩ := (hm j).1
      obtain ⟨h₂, h₃⟩ := rs_shift ha (hq j) ν
      have h₄ : v (shift a (q j) ν) = 1 := by
        refine h₂.antisymm (not_lt.1 fun h₄ => hν ?_)
        rw [← h₃]
        exact (rs_eq_zero_iff h₂).2 h₄
      have h₅ := v_le_nrm (scale (fun _ => c) (shift a (q j))) ν
      rwa [h₁, h₄, one_mul, hν'] at h₅

end Points

/-! ### The theorem -/

variable {K : Type u} [Field K] [ValuedField K] [IsAlgClosed K]

/-- **Definable subsets of powers of the residue field.** A subset of a power of the residue field
`k` that is definable in the valued field `K` is definable in the field `k`. -/
theorem definable_ring_of_defSet {ι : Type} [Finite ι] {S : Set (ι → k K)} (hS : DefSet[K] S) :
    letI := compatibleRingOfRing (k K)
    (univ : Set (k K)).Definable Language.ring S := by
  classical
  have := Fintype.ofFinite ι
  let := compatibleRingOfRing (k K)
  -- the description of the set of representatives
  obtain ⟨q, d, P, Q, θ, -, -, hθ⟩ := exists_description (β := Fin 0)
    (S := fun _ => {x : ι → K | (fun i => rs (x i)) ∈ S}) (.const_set (by def_set))
  choose b p hb hp hp' using fun i => exists_eq_smul (P i default)
  choose e r he hr hr' using fun i => exists_eq_smul (Q i default)
  -- the condition for the comparison with the number `i`
  let cond (i : Fin q) (α : ι → k K) : Prop := v (b i) < v (e i) ∨ v (b i) = v (e i) ∧
    (v (b i) = 0 ∨ ∀ ν, shift α (fun ν => rs (p i ν)) ν ≠ 0 →
      ∃ μ, shift α (fun ν => rs (r i ν)) μ ≠ 0 ∧ deg μ ≤ deg ν)
  have key (α : ι → k K) : α ∈ S ↔ θ {i | cond i α} := by
    choose a ha ha' using fun i => exists_rs_eq (α i)
    obtain rfl : (fun i => rs (a i)) = α := funext ha'
    obtain ⟨x, ρ, m, hρ₀, hρ, hx, hm⟩ := exists_forall_v_pol_eq (q := Sum.elim p r)
      (by rintro (i | i); exacts [hp i, hr i]) (by rintro (i | i); exacts [hp' i, hr' i]) ha
      (s := {γ | γ < 1 ∧ ∃ i, v (b i) / v (e i) = γ ∨ v (e i) / v (b i) = γ}) (by
        refine ((finite_range fun i => v (b i) / v (e i)).union
          (finite_range fun i => v (e i) / v (b i))).subset ?_
        rintro γ ⟨-, i, h | h⟩
        exacts [.inl ⟨i, h⟩, .inr ⟨i, h⟩]) fun γ hγ => hγ.1
    have h₁ : (fun i => rs (a i)) ∈ S ↔ x ∈ {x : ι → K | (fun i => rs (x i)) ∈ S} := by
      rw [← funext hx]
      exact Iff.rfl
    rw [h₁, hθ default]
    refine iff_of_eq (congrArg θ (Set.ext fun i => ?_))
    obtain ⟨h₂, h₃, h₄⟩ := hm (.inl i)
    obtain ⟨h₅, h₆, h₇⟩ := hm (.inr i)
    simp only [Sum.elim_inl, Sum.elim_inr] at h₂ h₄ h₅ h₇
    rw [mem_ofPred_eq, mem_ofPred_eq, hb, he, pol_smul, pol_smul, map_mul, map_mul, h₂, h₅]
    have h₈ : (∀ ν, shift (fun i => rs (a i)) (fun ν => rs (p i ν)) ν ≠ 0 →
        ∃ μ, shift (fun i => rs (a i)) (fun ν => rs (r i ν)) μ ≠ 0 ∧ deg μ ≤ deg ν) ↔
          m (.inr i) ≤ m (.inl i) := (h₄.le_iff h₇).symm
    simp only [cond, h₈]
    rcases lt_trichotomy (v (b i)) (v (e i)) with h | h | h
    · have h₉ := h₆ _ ⟨(div_lt_one₀ (zero_le.trans_lt h)).2 h, i, .inl rfl⟩
      rw [div_lt_iff₀ (zero_le.trans_lt h), mul_comm] at h₉
      exact iff_of_true ((mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hρ.le)).trans h₉.le)
        (.inl h)
    · rw [h]
      by_cases h₉ : v (e i) = 0
      · simp [h₉]
      · simp only [lt_irrefl, h₉, false_or, true_and]
        rw [mul_le_mul_iff_right₀ (pos_iff_ne_zero.2 h₉), pow_le_pow_iff_right_of_lt_one₀ hρ₀ hρ]
    · have h₉ := h₃ _ ⟨(div_lt_one₀ (zero_le.trans_lt h)).2 h, i, .inr rfl⟩
      rw [div_lt_iff₀ (zero_le.trans_lt h), mul_comm] at h₉
      refine iff_of_false (not_le.2 (lt_of_le_of_lt ?_ h₉)) (not_or.2 ⟨h.not_gt, fun h' => ?_⟩)
      · exact mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hρ.le)
      · exact h.ne' h'.1
  -- the conditions are definable in the field
  have := definableField_ring (F := k K)
  have hcond (i) : Language.ring.DefinableOver (univ : Set (k K)) (cond i) :=
    .or (.const_prop _) (.and (.const_prop _) (.or (.const_prop _) (.forall_finite fun ν =>
      .imp (.not (.eq (definableOver_shift _ ν) .zero)) (.exists_finite fun μ =>
        .and (.not (.eq (definableOver_shift _ μ) .zero)) (.const_prop _)))))
  refine definableOver_iff_definable.1 ((congrArg (Language.ring.DefinableOver _)
    (funext fun α => propext ?_)).mp (?_ : Language.ring.DefinableOver (univ : Set (k K))
      fun α => ∃ J : Set (Fin q), θ J ∧ ∀ i, i ∈ J ↔ cond i α))
  · refine Iff.trans ⟨?_, fun h => ?_⟩ (key α).symm
    · rintro ⟨J, hJ, hJ'⟩
      obtain rfl : J = {i | cond i α} := Set.ext hJ'
      exact hJ
    · exact ⟨_, h, fun i => Iff.rfl⟩
  · exact .exists_finite fun J => .and (.const_prop _) (.forall_finite fun i =>
      .iff (.const_prop _) (hcond i))

end P0021
