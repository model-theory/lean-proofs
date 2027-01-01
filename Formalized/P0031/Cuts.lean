module

public import Formalized.P0031.Counting

/-!
# P0031: initial segments and their stabilizers

This file corresponds to Section 3 of the paper. Let `M` be a countable recursively saturated model
of Peano arithmetic. A cut that is closed under exponentiation is an `IsExpCut`, and `stab J` is the
pointwise stabilizer of `J`. The relation `p ≡ₑ q` of the paper is `SameOver (Set.Iic e) p q`.

* `IsExpCut.exists_stab` (in `Formalized.Common.PeanoSegments`) and
  `P0031.exists_sameOver_of_mem_stab`: the two directions of Lemma 3.2 of the paper. If `J ≠ M`,
  then some element of `stab J` maps `p` to `q` if and only if `p ≡ₑ q` for some `e ∉ J`.
* `P0031.exists_mem_stab_apply_ne`: Lemma 3.3 of the paper. For all `b` and all `e ∉ J` some element
  of `stab J` fixes `b` and moves some `x ≤ e`.
* `P0031.tower`: the tower function `T` of the paper, with `T(0) = 1` and `T(y + 1) = 2 ^ T(y)`.
* `P0031.apply_eq_of_le_add`: Lemma 2.4 of the paper. An automorphism does not move an element by a
  standard distance.
* `P0031.eq_one_of_forall_commute`: Lemma 3.5 of the paper. Only the identity commutes with all
  automorphisms that fix all elements up to `a`.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0031

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {J : Set M}

/-- **Lemma 3.2 of the paper**, the direction "only if". If `h` fixes every element of the cut
`J ≠ M`, then `p` and `h p` satisfy the same formulas with parameters up to some `e ∉ J`. -/
theorem exists_sameOver_of_mem_stab (hM : RecursivelySaturated ℒₒᵣ M) (hJ : IsExpCut J) {c : M}
    (hc : c ∉ J) {h : Equiv.Perm M} (hh : h ∈ stab J) (p : M) :
    ∃ e ∉ J, SameOver (Set.Iic e) p (h p) := by
  by_contra! hcon
  -- `A n x`: the first formulas agree for all parameters up to `x`
  let A (n : ℕ) (v : Fin 3 → M) : Prop := ∀ n' ≤ n, ∀ i ≤ v 0,
    (M ⊧/![v 1, i] (nthFormula 2 n') ↔ M ⊧/![v 2, i] (nthFormula 2 n'))
  have hA : RecPred A := RecPred.ball (P := fun n' (v : Fin 3 → M) ↦ ∀ i ≤ v 0,
    (M ⊧/![v 1, i] (nthFormula 2 n') ↔ M ⊧/![v 2, i] (nthFormula 2 n'))) (by show_definable)
  have hAle {n m : ℕ} {x y : M} (hnm : m ≤ n) (hxy : y ≤ x) (hx : A n ![x, p, h p]) :
      A m ![y, p, h p] := fun n' hn' i hi ↦ hx n' (hn'.trans hnm) i (le_trans hi hxy)
  -- the elements for which all formulas agree are the elements of `J`
  have hgap (x : M) (hx : ∀ n, A n ![x, p, h p]) : x ∈ J := by
    by_contra hxJ
    refine hcon x hxJ fun φ i hi ↦ ?_
    have := hx (Encodable.encode φ) _ le_rfl i hi
    rwa [nthFormula_encode] at this
  have hfix {i : M} (hi : h i = i) (n : ℕ) :
      M ⊧/![p, i] (nthFormula 2 n) ↔ M ⊧/![h p, i] (nthFormula 2 n) := by
    have := eval_aut₂ hh.1 (nthFormula 2 n) p i
    rw [hi] at this
    exact this.symm
  have hAJ (n : ℕ) {x : M} (hx : x ∈ J) : A n ![x, p, h p] := fun n' _ i hi ↦
    hfix (apply_of_mem_stab hh (hJ.le_mem hx hi)) n'
  -- the greatest `j ≤ c` with `A n j`, for each `n`
  have hex (n : ℕ) : ∃ j, A n ![j, p, h p] ∧ j ≤ c ∧ (j = c ∨ ¬A n ![j + 1, p, h p]) := by
    by_cases hAc : A n ![c, p, h p]
    · exact ⟨c, hAc, le_rfl, .inl rfl⟩
    obtain ⟨x, hx, hmin⟩ := (hA.defPred n).not.exists_min ![p, h p] ⟨c, hAc⟩
    rcases zero_or_succ x with rfl | ⟨j, rfl⟩
    · exact absurd (hAJ n hJ.zero_mem) hx
    · refine ⟨j, not_not.mp (hmin j (lt_add_one j)), not_lt.mp fun hcj ↦ ?_, .inr hx⟩
      exact hmin c (hcj.trans (lt_add_one j)) hAc
  obtain ⟨s, hs⟩ := exists_forall_of_recPred hM (P := fun n (v : Fin 4 → M) ↦
      A n ![znth (v 0) n, v 1, v 2] ∧ znth (v 0) n ≤ v 3 ∧
        (znth (v 0) n = v 3 ∨ ¬A n ![znth (v 0) n + 1, v 1, v 2]))
    (by show_definable [hA.comp]) ![p, h p, c] fun m ↦ by
      choose j hj using hex
      obtain ⟨s, -, -, hs⟩ := exists_code_nat (M := M) (m + 1) j
      refine ⟨s, fun n hn ↦ ?_⟩
      have := hj n
      rw [← hs n (Nat.lt_succ_of_le hn)] at this
      exact this
  replace hs (n : ℕ) : A n ![znth s n, p, h p] ∧ znth s n ≤ c ∧
    (znth s n = c ∨ ¬A n ![znth s n + 1, p, h p]) := hs n
  have hsJ (n : ℕ) : znth s n ∉ J := fun hn ↦ by
    rcases (hs n).2.2 with h₁ | h₁
    exacts [hc (h₁ ▸ hn), h₁ (hAJ n (hJ.succ_mem hn))]
  have hanti {m n : ℕ} (hmn : m ≤ n) : znth s n ≤ znth s m := by
    by_contra! hlt
    rcases (hs m).2.2 with h₁ | h₁
    · exact (h₁ ▸ hlt).not_ge (hs n).2.1
    · exact h₁ (hAle hmn (succ_le_iff_lt.mpr hlt) (hs n).1)
  -- these properties hold up to a nonstandard number
  obtain ⟨ν, -, hν, hsν⟩ := DefPred.exists_nonstandard (P := fun v : Fin 2 → M ↦ ∀ n ≤ v 0,
      n ≤ znth (v 1) n ∧ ∀ m ≤ n, znth (v 1) n ≤ znth (v 1) m) (by show_definable) ![s]
    (hJ.isNonstandardElement hc) fun k n hn ↦ by
      obtain ⟨n, rfl⟩ := eq_nat_of_le_nat hn
      refine ⟨(hJ.isNonstandardElement (hsJ n) n).le, fun m hm ↦ ?_⟩
      obtain ⟨m, rfl⟩ := eq_nat_of_le_nat hm
      exact hanti (by exact_mod_cast hm)
  replace hsν (n : M) (hn : n ≤ ν) : n ≤ znth s n ∧ ∀ m ≤ n, znth s n ≤ znth s m := hsν n hn
  have hns (n : M) (hn : n ≤ ν) (hn' : IsNonstandardElement n) : znth (h s) n = znth s n := by
    have h₁ : znth s n ∈ J := hgap _ fun m ↦ hAle le_rfl ((hsν n hn).2 m (hn' m).le) (hs m).1
    have h₂ : n ∈ J := hJ.le_mem h₁ (hsν n hn).1
    have h₃ := aut_znth hh.1 s n
    rw [apply_of_mem_stab hh h₁, apply_of_mem_stab hh h₂] at h₃
    exact h₃.symm
  -- so they hold for all large natural numbers
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℕ, ∀ n ≤ ν, (m₀ : M) ≤ n → znth (h s) n = znth s n := by
    by_contra! hno
    obtain ⟨m, -, hm, n, hn, hmn, hne⟩ := DefPred.exists_nonstandard (P := fun v : Fin 4 → M ↦
        ∃ n ≤ v 1, v 0 ≤ n ∧ znth (v 2) n ≠ znth (v 3) n) (by show_definable) ![ν, h s, s] hν
      fun k ↦ hno k
    exact hne (hns n hn fun k ↦ (hm k).trans_le hmn)
  obtain ⟨n₁, hn₁⟩ := not_forall.mp (mt (hgap c) hc)
  set n := max m₀ n₁ with hn
  have hjn : h (znth s n) = znth s n := by
    rw [aut_znth hh.1, aut_natCast hh.1]
    exact hm₀ n (hν n).le (by exact_mod_cast le_max_left m₀ n₁)
  rcases (hs n).2.2 with h₁ | h₁
  · exact hn₁ (hAle (le_max_right m₀ n₁) le_rfl (h₁ ▸ (hs n).1))
  · refine h₁ fun n' hn' i hi ↦ ?_
    replace hi : i ≤ znth s n + 1 := hi
    rcases hi.lt_or_eq with hi | rfl
    · exact (hs n).1 n' hn' i (lt_succ_iff_le.mp hi)
    · refine hfix ?_ n'
      rw [hh.1.1, hjn, aut_one hh.1]

/-- **Lemma 3.3 of the paper**, the first statement. Let `J` be a cut that is closed under
exponentiation, and let `e ∉ J`. Then some automorphism fixes `b` and all elements of `J`, and it
moves some `x ≤ e`. The second statement follows, see `P0031.locLE_stabAut_iff` in
`Formalized.P0031.Order`. -/
theorem exists_mem_stab_apply_ne [Countable M] (hM : RecursivelySaturated ℒₒᵣ M)
    (hJ : IsExpCut J) {e : M} (he : e ∉ J) (b : M) :
    ∃ g ∈ stab J, g b = b ∧ ∃ x ≤ e, g x ≠ x := by
  obtain ⟨e', he', hee'⟩ := hJ.exists_notMem_le he
  have hen := hJ.isNonstandardElement he'
  -- by the pigeonhole principle two elements have the same truth table
  obtain ⟨z, hz⟩ := exists_forall_of_recPred hM (P := fun m (v : Fin 4 → M) ↦
      π₁ (v 0) ≤ v 1 ∧ π₂ (v 0) < π₁ (v 0) ∧ ∀ i ≤ v 2,
        (M ⊧/![⟪π₁ (v 0), v 3⟫, i] (nthFormula 2 m) ↔ M ⊧/![⟪π₂ (v 0), v 3⟫, i] (nthFormula 2 m)))
    (by show_definable) ![e, e', b] fun m ↦ by
      obtain ⟨f, hf, hf'⟩ := exists_least (P := fun v : Fin 4 → M ↦ ∀ k : Fin (m + 1), ∀ i ≤ v 2,
        (⟪((k : ℕ) : M), i⟫ ∈ v 0 ↔ M ⊧/![⟪v 1, v 3⟫, i] (nthFormula 2 k))) (by show_definable)
      have key (x : M) : (∀ k : Fin (m + 1), ∀ i ≤ e', (⟪((k : ℕ) : M), i⟫ ∈ f ![x, e', b] ↔
          M ⊧/![⟪x, b⟫, i] (nthFormula 2 k))) ∧ f ![x, e', b] < e := by
        obtain ⟨t, ht⟩ := DefPred.exists_code (P := fun v : Fin 2 → M ↦ ∃ k : Fin (m + 1),
          π₁ (v 0) = ((k : ℕ) : M) ∧ M ⊧/![v 1, π₂ (v 0)] (nthFormula 2 k)) (by show_definable)
            ![⟪x, b⟫] ⟪((m + 1 : ℕ) : M), e' + 1⟫
        have ht' : ∀ k : Fin (m + 1), ∀ i ≤ e', (⟪((k : ℕ) : M), i⟫ ∈ t ↔
            M ⊧/![⟪x, b⟫, i] (nthFormula 2 k)) := fun k i hi ↦ by
          rw [ht]
          constructor
          · rintro ⟨-, k', h₁, h₂⟩
            have h₃ : k = k' := Fin.ext (by simpa using h₁)
            subst h₃
            simpa using h₂
          · exact fun h₁ ↦ ⟨pair_lt_pair (by exact_mod_cast k.2) (lt_succ_iff_le.mpr hi), k,
              by simp, by simpa using h₁⟩
        have h₁ := hf' ![x, e', b] ⟨t, ht'⟩
        refine ⟨h₁.1, lt_of_le_of_lt (not_lt.mp fun h₂ ↦ h₁.2 t h₂ ht') ?_⟩
        calc t < Exp.exp ⟪((m + 1 : ℕ) : M), e' + 1⟫ := lt_exp_iff.mpr fun z hz ↦ ((ht z).mp hz).1
          _ ≤ Exp.exp ⟪e' + 1, e' + 1⟫ := exp_monotone_le.mpr
            (pair_le_pair ((hen (m + 1)).le.trans (lt_add_one e').le) le_rfl)
          _ ≤ ⟪Exp.exp ⟪e' + 1, e' + 1⟫, e' + 1⟫ := le_pair_left _ _
          _ ≤ e := hee'
      obtain ⟨x, hx, y, hy, hxy⟩ := exists_apply_eq_apply hf ![e', b] fun x _ ↦ (key x).2
      refine ⟨⟪x, y⟫, fun k hk ↦ ⟨by simpa using hx, by simpa using hy, fun i hi ↦ ?_⟩⟩
      have h₁ := (key x).1 ⟨k, Nat.lt_succ_of_le hk⟩ i hi
      have h₂ := (key y).1 ⟨k, Nat.lt_succ_of_le hk⟩ i hi
      replace hxy : f ![y, e', b] = f ![x, e', b] := hxy
      rw [hxy] at h₂
      simpa using h₁.symm.trans h₂
  obtain ⟨g, hg, hgz⟩ := hJ.exists_stab hM he' (u := ⟪π₁ z, b⟫) (u' := ⟪π₂ z, b⟫) fun φ i hi ↦ by
    have := (hz (Encodable.encode φ)).2.2 i hi
    rwa [nthFormula_encode] at this
  rw [aut_pair hg.1] at hgz
  obtain ⟨h₁, h₂⟩ := pair_ext_iff.mp hgz
  exact ⟨g, hg, h₂, π₁ z, (hz 0).1, by rw [h₁]; exact (hz 0).2.1.ne⟩

/-- The set `expSegment d` is the smallest cut that is closed under exponentiation and contains
`d`. -/
theorem expSegment_subset (hJ : IsExpCut J) {d : M} (hd : d ∈ J) : expSegment d ⊆ J := by
  rintro x ⟨n, hn⟩
  refine hJ.le_mem ?_ hn
  clear hn
  induction n with
  | zero => exact hd
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact hJ.exp_mem ih

/-! ### The tower function -/

theorem exists_tower : ∃ T : M → M, (DefFun fun v : Fin 1 → M ↦ T (v 0)) ∧ T 0 = 1 ∧
    ∀ y, T (y + 1) = Exp.exp (T y) := by
  obtain ⟨G, hG, hG₀, hGs⟩ := exists_rec (F := fun v : Fin 2 → M ↦ Exp.exp (v 0))
    (by show_definable) (z := fun _ : Fin 0 → M ↦ 1) .one
  exact ⟨fun y ↦ G ![y], by show_definable [hG.comp], hG₀ ![], fun y ↦ hGs y ![]⟩

/-- The **tower function** `T` with `T(0) = 1` and `T(y + 1) = 2 ^ T(y)`. -/
noncomputable def tower (y : M) : M := exists_tower.choose y

theorem defFun_tower : DefFun fun v : Fin 1 → M ↦ tower (v 0) := exists_tower.choose_spec.1

theorem tower_zero : tower (0 : M) = 1 := exists_tower.choose_spec.2.1

theorem tower_succ (y : M) : tower (y + 1) = Exp.exp (tower y) := exists_tower.choose_spec.2.2 y

theorem le_tower (y : M) : y ≤ tower y := by
  refine DefPred.ind (P := fun v : Fin 1 → M ↦ v 0 ≤ tower (v 0))
    (by show_definable [(defFun_tower (M := M)).app₁]) ![] (by simp) (fun y ih ↦ ?_) y
  change y + 1 ≤ tower (y + 1)
  rw [tower_succ]
  exact succ_le_iff_lt.mpr (lt_of_le_of_lt ih (lt_exp _))

theorem tower_lt_tower {y y' : M} (h : y < y') : tower y < tower y' := by
  obtain ⟨t, rfl⟩ := exists_add_of_le (succ_le_iff_lt.mpr h)
  refine DefPred.ind (P := fun v : Fin 2 → M ↦ tower (v 1) < tower (v 1 + 1 + v 0))
    (by show_definable [(defFun_tower (M := M)).app₁]) ![y] ?_ (fun t ih ↦ ?_) t
  · change tower y < tower (y + 1 + 0)
    rw [add_zero, tower_succ]
    exact lt_exp _
  · change tower y < tower (y + 1 + (t + 1))
    rw [← add_assoc, tower_succ]
    exact lt_trans ih (lt_exp _)

theorem tower_le_tower_iff {y y' : M} : tower y ≤ tower y' ↔ y ≤ y' := by
  constructor
  · exact fun h ↦ not_lt.mp fun h' ↦ (tower_lt_tower h').not_ge h
  · intro h
    rcases h.lt_or_eq with h | rfl
    exacts [(tower_lt_tower h).le, le_rfl]

theorem iterate_exp_tower (n : ℕ) (y : M) : Exp.exp^[n] (tower y) = tower (y + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, ← tower_succ, add_assoc]
    push_cast
    rfl

/-- The segments of `T(y)` and `T(y')` are comparable in the same way as `y` and `y'`, up to a
standard distance. -/
theorem tower_mem_expSegment_iff {y y' : M} :
    tower y ∈ expSegment (tower y') ↔ ∃ n : ℕ, y ≤ y' + n :=
  exists_congr fun n ↦ by rw [iterate_exp_tower, tower_le_tower_iff]

/-- Every segment `expSegment e` is the segment of some `T(y)`. -/
theorem exists_expSegment_tower_eq (e : M) : ∃ y, expSegment (tower y) = expSegment e := by
  obtain ⟨y, hy, hmin⟩ := DefPred.exists_min (P := fun v : Fin 2 → M ↦ v 1 ≤ tower (v 0))
    (by show_definable [(defFun_tower (M := M)).app₁]) ![e] ⟨e, le_tower e⟩
  replace hy : e ≤ tower y := hy
  refine ⟨y, (expSegment_subset (isExpCut_expSegment e) ⟨1, ?_⟩).antisymm
    (expSegment_subset (isExpCut_expSegment _) (le_mem_expSegment hy))⟩
  change tower y ≤ Exp.exp e
  rcases zero_or_succ y with rfl | ⟨y, rfl⟩
  · rw [tower_zero]
    simp
  · rw [tower_succ]
    exact exp_monotone_le.mpr (not_le.mp (hmin y (lt_add_one y))).le

/-- **Lemma 2.4 of the paper.** An automorphism does not move an element by a standard distance: if
`g y ≤ y + n` and `y ≤ g y + n'` for some natural numbers `n` and `n'`, then `g y = y`. -/
theorem apply_eq_of_le_add {g : Equiv.Perm M} (hg : g ∈ aut M) {y : M}
    (h : ∃ n : ℕ, g y ≤ y + n) (h' : ∃ n : ℕ, y ≤ g y + n) : g y = y := by
  obtain ⟨n, h⟩ := h
  obtain ⟨n', h'⟩ := h'
  rcases le_total y (g y) with h₁ | h₁
  · obtain ⟨t, ht⟩ := exists_add_of_le h₁
    rw [ht] at h
    obtain ⟨t, rfl⟩ := eq_nat_of_le_nat (le_of_add_le_add_left h)
    exact apply_eq_of_eq_add hg ht
  · obtain ⟨t, ht⟩ := exists_add_of_le h₁
    nth_rw 1 [ht] at h'
    obtain ⟨t, rfl⟩ := eq_nat_of_le_nat (le_of_add_le_add_left h')
    have h₂ := apply_eq_of_eq_add (inv_mem hg) (y := g y) (n := t) (by simpa using ht)
    rw [show g⁻¹ (g y) = y by simp] at h₂
    exact h₂.symm

/-- **Lemma 3.5 of the paper.** If an automorphism commutes with all automorphisms that fix all
elements up to `a`, then it is the identity. -/
theorem eq_one_of_forall_commute [Countable M] (hM : RecursivelySaturated ℒₒᵣ M)
    {f : Equiv.Perm M} (hf : f ∈ aut M) (a : M)
    (h : ∀ k ∈ stab (Set.Iic a), f * k = k * f) : f = 1 := by
  -- the segments of `T(y)` and `T(f y)` have the same stabilizer
  have key {f : Equiv.Perm M} (hf : f ∈ aut M) (h : ∀ k ∈ stab (Set.Iic a), f * k = k * f) {y : M}
      (hy : a ≤ y) : ∃ n : ℕ, f y ≤ y + n := by
    rw [← tower_mem_expSegment_iff]
    by_contra hcon
    obtain ⟨g, hg, -, x, hx, hgx⟩ :=
      exists_mem_stab_apply_ne hM (isExpCut_expSegment (tower y)) hcon 0
    rw [← stab_expSegment] at hg
    have h₁ := h g (stab_anti (Set.Iic_subset_Iic.mpr (hy.trans (le_tower y))) hg)
    obtain ⟨x, rfl⟩ := f.surjective x
    rw [← DefFun.aut₁ (f := tower) defFun_tower hf, aut_le hf] at hx
    refine hgx ?_
    have h₂ := congrArg (fun k : Equiv.Perm M ↦ k x) h₁
    simp only [Equiv.Perm.mul_apply, apply_of_mem_stab hg hx] at h₂
    exact h₂.symm
  have hinv : ∀ k ∈ stab (Set.Iic a), f⁻¹ * k = k * f⁻¹ := fun k hk ↦ by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, h k hk, mul_inv_cancel_right]
  -- the elements above `c` are fixed
  let c := a + f⁻¹ a
  have hfix (y : M) (hy : c ≤ y) : f y = y := by
    have h₁ : a ≤ f y := by
      have := (aut_le hf (f⁻¹ a) y).mpr (le_add_self.trans hy)
      rwa [show f (f⁻¹ a) = a by simp] at this
    refine apply_eq_of_le_add hf (key hf h (le_self_add.trans hy)) ?_
    have := key (inv_mem hf) hinv h₁
    rwa [show f⁻¹ (f y) = y by simp] at this
  ext x
  have h₁ := hfix (x + c) le_add_self
  rw [hf.1, hfix c le_rfl] at h₁
  exact add_right_cancel h₁

end P0031
