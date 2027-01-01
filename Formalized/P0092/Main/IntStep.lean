module

public import Formalized.P0092.Main.IntSplit

/-!
# P0092: one internal step of the construction

Let `S` be a good internal stage, and let `σ` and `τ` be internal terms (`P0092.Main.IntTerm`). We
construct a good internal extension of `S` that has all properties in `P0092.Step`, with internal
terms for the interpolation (`P0092.Main.exists_internal_step`).

First, all leaves are split by `σ` (`P0092.Main.exists_split_internal`). Then the set of tuples is
shrunk finitely many times. All these sets of tuples are internal (`P0092.Main.ILarge`). In
`Formalized.P0092.Step` we have constructed large subsets that need not be internal. We describe
such a subset by a candidate from a finite list. Then an internal sequence of best candidates gives
an internal subset that is at least as large (`P0092.Main.ILarge.exists_best`). For the
interpolation, a candidate is the table of all values of the interpolant.
-/

@[expose] public section

open Filter Finset

namespace P0092.Main

set_option linter.concreteInstances false

variable [Models] {X Z : Type*} [Primcodable X] [Primcodable Z]

/-- The term `t` is *internal*: it is an internal function of the list of its arguments, and for
almost all `n` its value is at most `n ^ 2` if all arguments are smaller than `n ^ 2`. -/
structure IntTerm (t : Term) : Prop where
  int : IntFun fun n (l : List ℕ) => t.2 n fun i => l.getD i 0
  le : ∀ᶠ n in 𝒰, ∀ v, (∀ i, v i < n ^ 2) → t.2 n v ≤ n ^ 2

/-- The value of an internal term at entries of an internal tuple is internal. -/
theorem IntTerm.apply {t : Term} (ht : IntTerm t) {l : ℕ → X → List ℕ} (hl : IntFun l)
    (f : Fin t.1 → ℕ) : IntFun fun n x => t.2 n fun i => fs (l n x) (f i) := by
  refine (ht.int.comp (IntFun.ofFn (a := fun i n x => (l n x).getD (f i) 0)
    fun i => hl.getD (intFun_const _))).congr (Eventually.of_forall fun n x => ?_)
  refine congrArg (t.2 n) (funext fun i => ?_)
  simp [List.getD]

variable {S : Stage} {Γ : ℕ → Finset (ℕ →₀ ℕ)}

/-- A large set of tuples that is given by an internal relation. -/
def ILarge (S : Stage) (Γ : ℕ → Finset (ℕ →₀ ℕ)) : Prop :=
  IsLarge S Γ ∧ Internal fun n (l : List ℕ) => fs l ∈ Γ n

theorem ILarge.filter_or (hΓ : ILarge S Γ) (p : ℕ → (ℕ →₀ ℕ) → Prop)
    [∀ n, DecidablePred (p n)] (hp : Internal fun n (l : List ℕ) => p n (fs l)) :
    ILarge S (fun n => {x ∈ Γ n | p n x}) ∨ ILarge S (fun n => {x ∈ Γ n | ¬ p n x}) :=
  (hΓ.1.filter_or p).imp
    (fun h => ⟨h, (hΓ.2.and hp).congr' fun n l => by rw [mem_filter]⟩)
    fun h => ⟨h, (hΓ.2.and hp.not).congr' fun n l => by rw [mem_filter]⟩

/-- **The best subset.** Let `Γ` be a large internal set of tuples in the boxes of a good stage. Let
`C n z x` be an internal condition on tuples `x` that depends on a candidate `z` in the list `L n`.
Suppose that some large set `Γ'` consists of tuples in `Γ` that satisfy the condition for one
candidate at every place. Then there is an internal sequence of candidates such that the set of all
tuples in `Γ` that satisfy the condition is large and internal. -/
theorem ILarge.exists_best [Inhabited Z] (hS : S.Good) (hΓ : ILarge S Γ) {L : ℕ → List Z}
    (hL : IntSeq L) (C : ℕ → Z → (ℕ →₀ ℕ) → Prop) [∀ n z, DecidablePred (C n z)]
    (hC : Internal fun n (p : Z × List ℕ) => C n p.1 (fs p.2)) {Γ' : ℕ → Finset (ℕ →₀ ℕ)}
    (hΓ' : IsLarge S Γ')
    (hex : ∀ᶠ n in 𝒰, ∃ z ∈ L n, ∀ x ∈ Γ' n, x ∈ Γ n ∧ C n z x) :
    ∃ q : ℕ → Z, IntSeq q ∧ (∀ᶠ n in 𝒰, q n ∈ L n) ∧
      ILarge S fun n => {x ∈ Γ n | C n (q n) x} := by
  classical
  obtain ⟨M, hM⟩ : ∃ M, ∀ i ∈ S.E, i < M :=
    ⟨S.E.sup id + 1, fun i hi => Nat.lt_succ_of_le (le_sup (f := id) hi)⟩
  have hsnd : IntFun fun _ (p : Z × List ℕ) => p.2 := intFun_of_computable (by comput)
  have hQ : Internal fun n (p : Z × List ℕ) => fs p.2 ∈ Γ n ∧ C n p.1 (fs p.2) :=
    (hΓ.2.comp_intFun hsnd).and hC
  let c : ℕ → Z → ℕ := fun n z => (tuples (n ^ 2) M).countP fun l => fs l ∈ Γ n ∧ C n z (fs l)
  have hc : IntFun c := IntFun.countP (R := fun n z l => fs l ∈ Γ n ∧ C n z (fs l)) hQ
    ((intFun_index.pow (intFun_const 2)).tuples (intFun_const M))
  have hcount : ∀ᶠ n in 𝒰, ∀ z, c n z = #{x ∈ Γ n | C n z x} := by
    filter_upwards [hΓ.1.1, (eventually_all_finset S.E).2 hS.top, eventually_ge 1] with n h₁ h₂ h₃ z
    rw [card_eq_countP (N := n ^ 2) (M := M) fun x hx => ?_]
    · simp [c]
    · obtain ⟨hsupp, hmem⟩ := mem_finsupp_iff.1 (h₁ (mem_filter.1 hx).1)
      have h0 : ∀ i ∉ S.E, x i = 0 := fun i hi =>
        Finsupp.notMem_support_iff.1 fun h => hi (hsupp h)
      refine ⟨fun i hi => h0 i fun h => absurd (hM i h) (not_lt.2 hi), fun i _ => ?_⟩
      by_cases hi : i ∈ S.E
      · exact (mem_Ico.1 (hmem i hi)).2.trans_le (h₂ i hi)
      · rw [h0 i hi]
        exact pow_pos h₃ 2
  obtain ⟨q, hq, hbest⟩ := Main.exists_best (V := fun _ _ => True) (w := fun _ _ => 1) hL
    (internal_const True) hc (intFun_const 1) (Eventually.of_forall fun _ _ _ _ => one_pos)
    (hex.mono fun n ⟨z, hz, _⟩ => ⟨z, hz, trivial⟩)
  refine ⟨q, hq, hbest.mono fun n h => h.1, ⟨?_, hΓ'.2.mono ?_⟩,
    (hQ.comp_intFun (hq.intFun.pair intFun_id)).congr' fun n l => by rw [mem_filter]⟩
  · filter_upwards [hΓ.1.1] with n hn using (filter_subset _ _).trans hn
  · filter_upwards [hbest, hcount, hex] with n hn hcn ⟨z, hz, hzx⟩
    have h₁ : #(Γ' n) ≤ #{x ∈ Γ n | C n z x} := card_le_card fun x hx => mem_filter.2 (hzx x hx)
    have h₂ := hn.2.2 z hz trivial
    rw [mul_one, mul_one, hcn, hcn] at h₂
    exact div_le_div_of_nonneg_right (by exact_mod_cast h₁.trans h₂) (Nat.cast_nonneg _)

/-! ### The table of an interpolant -/

/-- The value at `v` of the function with `k` variables that is given by the table `w`. The entries
of `w` are the values at the lists in `tuples (n ^ 2) k`, in the same order. -/
def tab (k n : ℕ) (w v : List ℕ) : ℕ :=
  w.getD (@List.idxOf (List ℕ) instBEqOfDecidableEq v (tuples (n ^ 2) k)) 0

theorem IntFun.tab {w v : ℕ → X → List ℕ} (hw : IntFun w) (hv : IntFun v) (k : ℕ) :
    IntFun fun n x => tab k n (w n x) (v n x) :=
  hw.getD (hv.map₂ ((intFun_index.pow (intFun_const 2)).tuples (intFun_const k))
    Primrec.list_idxOf.to_comp)

omit [Models] in
theorem tab_map {k n : ℕ} (F : List ℕ → ℕ) {v : List ℕ} (hv : v ∈ tuples (n ^ 2) k) :
    tab k n ((tuples (n ^ 2) k).map F) v = F v := by
  unfold tab
  generalize hi : @List.idxOf (List ℕ) instBEqOfDecidableEq v (tuples (n ^ 2) k) = i
  have h : i < (tuples (n ^ 2) k).length :=
    hi ▸ @List.idxOf_lt_length_of_mem (List ℕ) _ instBEqOfDecidableEq _ _ hv
  have hget : (tuples (n ^ 2) k)[i] = v := by
    subst hi
    exact @List.getElem_idxOf (List ℕ) instBEqOfDecidableEq _ _ _ h
  simp [List.getD, h, hget]

omit [Models] in
theorem tab_le {k n N : ℕ} {w : List ℕ} {l : ℕ} (hw : w ∈ tuples (N + 1) l) (v : List ℕ) :
    tab k n w v ≤ N := by
  unfold tab
  by_cases h : @List.idxOf (List ℕ) instBEqOfDecidableEq v (tuples (n ^ 2) k) < w.length
  · have := (mem_tuples.1 hw).2 _ (List.getElem_mem h)
    simp only [List.getD, List.getElem?_eq_getElem h, Option.getD_some]
    omega
  · simp [List.getD, not_lt.1 h]

/-- **Internal interpolation.** Suppose that `σ ≤ τ` for all tuples in a large internal set, where
the internal terms `σ` and `τ` depend on the leaves `f l` and `g l`. Then there is a large internal
subset for which some internal term `μ` in the common leaves of `σ` and `τ` lies between `σ` and
`τ`. -/
theorem ILarge.exists_interpolant (hS : S.Good) (hΓ : ILarge S Γ) {σ τ : Term} (hσ : IntTerm σ)
    (hτ : IntTerm τ) {f : Fin σ.1 → ℕ} {g : Fin τ.1 → ℕ} (hf : ∀ l, f l ∈ S.E)
    (hg : ∀ l, g l ∈ S.E)
    (h : ∀ᶠ n in 𝒰, ∀ x ∈ Γ n, σ.2 n (fun l => x (f l)) ≤ τ.2 n (fun l => x (g l))) :
    ∃ Γ', ILarge S Γ' ∧ (∀ᶠ n in 𝒰, Γ' n ⊆ Γ n) ∧ ∃ (μ : Term) (h : Fin μ.1 → ℕ), IntTerm μ ∧
      (∀ l, h l ∈ Set.range f ∩ Set.range g) ∧ ∀ᶠ n in 𝒰, ∀ x ∈ Γ' n,
        σ.2 n (fun l => x (f l)) ≤ μ.2 n (fun l => x (h l)) ∧
        μ.2 n (fun l => x (h l)) ≤ τ.2 n (fun l => x (g l)) := by
  classical
  obtain ⟨Γ', hΓ', hsub, ⟨k, μ⟩, a, ha, hμ⟩ := hΓ.1.exists_interpolant hf hg h
  have haS : ∀ i, a i ∈ S.E := fun i => by
    obtain ⟨l, hl⟩ := (ha i).1
    exact hl ▸ hf l
  -- the values of the interpolant at the entries of a tuple, from a table
  let v : (ℕ →₀ ℕ) → List ℕ := fun x => List.ofFn fun i => x (a i)
  let C : ℕ → List ℕ → (ℕ →₀ ℕ) → Prop := fun n w x =>
    σ.2 n (fun l => x (f l)) ≤ tab k n w (v x) ∧ tab k n w (v x) ≤ τ.2 n (fun l => x (g l))
  have hfst : IntFun fun _ (p : List ℕ × List ℕ) => p.1 := intFun_of_computable (by comput)
  have hsnd : IntFun fun _ (p : List ℕ × List ℕ) => p.2 := intFun_of_computable (by comput)
  have hv : IntFun fun _ (p : List ℕ × List ℕ) => v (fs p.2) :=
    IntFun.ofFn fun i => hsnd.getD (intFun_const (a i))
  have hC : Internal fun n (p : List ℕ × List ℕ) => C n p.1 (fs p.2) :=
    ((hσ.apply hsnd f).le (hfst.tab hv k)).and ((hfst.tab hv k).le (hτ.apply hsnd g))
  obtain ⟨q, hq, hqL, hlarge⟩ := hΓ.exists_best hS
    (L := fun n => tuples (n ^ 2 + 1) (tuples (n ^ 2) k).length)
    (((intFun_index.pow (intFun_const 2)).add (intFun_const 1)).tuples
      ((intFun_index.pow (intFun_const 2)).tuples (intFun_const k)).length) C hC hΓ' (by
    filter_upwards [hsub, hμ, hΓ.1.1, (eventually_all_finset S.E).2 hS.top, hτ.le] with
      n h₁ h₂ h₃ h₄ h₅
    refine ⟨(tuples (n ^ 2) k).map fun v => min (μ n fun i => v.getD i 0) (n ^ 2),
      mem_tuples.2 ⟨by simp, fun b hb => ?_⟩, fun x hx => ⟨h₁ hx, ?_⟩⟩
    · obtain ⟨v, -, rfl⟩ := List.mem_map.1 hb
      exact Nat.lt_succ_of_le (min_le_right _ _)
    · have hlt : ∀ e ∈ S.E, x e < n ^ 2 := fun e he =>
        (mem_Ico.1 ((mem_finsupp_iff.1 (h₃ (h₁ hx))).2 e he)).2.trans_le (h₄ e he)
      have hvx : v x ∈ tuples (n ^ 2) k := by
        refine mem_tuples.2 ⟨by simp [v], fun b hb => ?_⟩
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hb
        exact hlt _ (haS i)
      have hval : (fun i : Fin k => (v x).getD i 0) = fun i => x (a i) := by
        funext i
        simp [v, List.getD]
      have hμx := h₂ x hx
      have hle : μ n (fun i => x (a i)) ≤ n ^ 2 := hμx.2.trans (h₅ _ fun l => hlt _ (hg l))
      simp only [C]
      rw [tab_map _ hvx, hval, min_eq_left hle]
      exact hμx)
  refine ⟨_, hlarge, Eventually.of_forall fun n => filter_subset _ _,
    ⟨k, fun n w => tab k n (q n) (List.ofFn w)⟩, a, ⟨?_, ?_⟩, ha,
    Eventually.of_forall fun n x hx => (mem_filter.1 hx).2⟩
  · exact (hq.intFun.tab (IntFun.ofFn (a := fun i _ (l : List ℕ) => l.getD i 0)
      fun i => intFun_id.getD (intFun_const _)) k)
  · filter_upwards [hqL] with n hn w _ using tab_le hn _

/-- **Internal logarithms.** A large internal set of tuples has a large internal subset on which the
value of the internal term `σ`, cut off at `n`, is constant up to a factor `2`. -/
theorem ILarge.exists_logConst (hS : S.Good) (hΓ : ILarge S Γ) {σ : Term} (hσ : IntTerm σ)
    (f : Fin σ.1 → ℕ) :
    ∃ Γ', ILarge S Γ' ∧ (∀ᶠ n in 𝒰, Γ' n ⊆ Γ n) ∧ ∀ᶠ n in 𝒰, ∀ x ∈ Γ' n, ∀ x' ∈ Γ' n,
      min (σ.2 n (fun l => x (f l))) n ≤ 2 * min (σ.2 n (fun l => x' (f l))) n := by
  classical
  obtain ⟨k, hk⟩ := hΓ.1.exists_size σ f
  -- the number of binary digits of `a` is `d`
  let C : ℕ → ℕ → (ℕ →₀ ℕ) → Prop := fun n d x =>
    min (σ.2 n (fun l => x (f l))) n < 2 ^ d ∧
      ∀ i ∈ List.range d, 2 ^ i ≤ min (σ.2 n (fun l => x (f l))) n
  have hCiff : ∀ n d x, C n d x ↔ Nat.size (min (σ.2 n (fun l => x (f l))) n) = d := by
    intro n d x
    simp only [C, List.mem_range, ← Nat.lt_size, ← Nat.size_le]
    constructor
    · rintro ⟨h₁, h₂⟩
      refine le_antisymm h₁ (not_lt.1 fun h => ?_)
      exact lt_irrefl _ (h₂ _ h)
    · rintro rfl
      exact ⟨le_rfl, fun i hi => hi⟩
  have hfst : IntFun fun _ (p : ℕ × List ℕ) => p.1 := intFun_of_computable (by comput)
  have hsnd : IntFun fun _ (p : ℕ × List ℕ) => p.2 := intFun_of_computable (by comput)
  have hsnd' : IntFun fun _ (p : (ℕ × List ℕ) × ℕ) => p.1.2 := intFun_of_computable (by comput)
  have hi : IntFun fun _ (p : (ℕ × List ℕ) × ℕ) => p.2 := intFun_of_computable (by comput)
  have hC : Internal fun n (p : ℕ × List ℕ) => C n p.1 (fs p.2) :=
    (((hσ.apply hsnd f).min intFun_index).lt ((intFun_const 2).pow hfst)).and
      (Internal.forall_mem (R := fun n (p : ℕ × List ℕ) (i : ℕ) =>
        2 ^ i ≤ min (σ.2 n (fun l => fs p.2 (f l))) n)
        (((intFun_const 2).pow hi).le ((hσ.apply hsnd' f).min intFun_index)) hfst.range)
  obtain ⟨q, -, -, hlarge⟩ := hΓ.exists_best hS (L := fun n => List.range (n + 2))
    (intFun_index.add (intFun_const 2)).range C hC hk (by
    filter_upwards [hk.2.eventually_pos] with n hn
    have hne : ({x ∈ Γ n | Nat.size (min (σ.2 n (fun l => x (f l))) n) = k n}).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty.1 h] at hn
      simp at hn
    obtain ⟨x, hx⟩ := hne
    refine ⟨k n, List.mem_range.2 ?_, fun x hx => ⟨(mem_filter.1 hx).1,
      (hCiff _ _ _).2 (mem_filter.1 hx).2⟩⟩
    rw [← (mem_filter.1 hx).2, Nat.lt_succ_iff, Nat.size_le]
    exact (min_le_right _ _).trans_lt (n.lt_two_pow_self.trans (Nat.pow_lt_pow_succ one_lt_two)))
  refine ⟨_, hlarge, Eventually.of_forall fun n => filter_subset _ _, Eventually.of_forall ?_⟩
  exact fun n x hx x' hx' => le_two_mul_of_size_eq
    (((hCiff _ _ _).1 (mem_filter.1 hx).2).trans ((hCiff _ _ _).1 (mem_filter.1 hx').2).symm)

/-! ### One step -/

/-- An internal function with its first variable separated from the others. -/
theorem IntTerm.cons {m : ℕ} {σ : ℕ → (Fin (m + 1) → ℕ) → ℕ} (hσ : IntTerm ⟨m + 1, σ⟩) :
    (IntFun fun n (l : List ℕ) => σ n (Fin.cons (l.getD 0 0) fun i : Fin m => l.getD (i + 1) 0)) ∧
      ∀ᶠ n in 𝒰, ∀ t (v : Fin m → ℕ), t < n ^ 2 → (∀ i, v i < n ^ 2) →
        σ n (Fin.cons t v) ≤ n ^ 2 := by
  refine ⟨hσ.int.congr (Eventually.of_forall fun n l => congrArg (σ n) ?_),
    hσ.le.mono fun n h t v ht hv => h _ fun i => ?_⟩
  · funext i
    exact Fin.cases rfl (fun j => rfl) i
  · exact Fin.cases ht hv i

/-- **One internal step of the construction.** For every good internal stage `S` and all internal
terms `σ` and `τ` there is a good internal extension of `S` with the properties in `P0092.Step`.
Only finitely many terms are needed for the interpolation, and they are internal. -/
theorem exists_internal_step (hS : S.Good) (hI : IsInternal S) {σ τ : Term} (hσ : IntTerm σ)
    (hτ : IntTerm τ) :
    ∃ (𝒩 : Set Term) (π : ℕ → ℕ) (S' : Stage), 𝒩.Finite ∧ (∀ t ∈ 𝒩, IntTerm t) ∧ S'.Good ∧
      IsInternal S' ∧ Step 𝒩 S π S' σ τ := by
  classical
  -- all leaves are split
  obtain ⟨π, S₁, hS₁, hI₁, hx, h2, hsp⟩ : ∃ (π : ℕ → ℕ) (S₁ : Stage), S₁.Good ∧ IsInternal S₁ ∧
      Ext S π S₁ ∧ (∀ e ∈ S.E, TwoWide S π S₁ e) ∧
      ∀ (m : ℕ) (σ' : ℕ → (Fin (m + 1) → ℕ) → ℕ), σ = ⟨m + 1, σ'⟩ → ∀ e ∈ S.E,
        ∀ f : Fin m → ℕ, (∀ l, f l ∈ S₁.E ∧ π (f l) ≠ e) → Function.Injective (π ∘ f) →
          Splits S π S₁ e (fun n t v => σ' n (Fin.cons t v)) f := by
    obtain ⟨_ | m, σ'⟩ := σ
    · obtain ⟨π, S₁, h₁, h₁', h₂, h₃⟩ := exists_split_internal hS hI (m := 0) (σ := fun _ _ _ => 0)
        (intFun_const 0) (Eventually.of_forall fun n _ _ _ _ => Nat.zero_le _)
      exact ⟨π, S₁, h₁, h₁', h₂, fun e he => (h₃ e he).1, fun m σ'' h => by cases h⟩
    · obtain ⟨π, S₁, h₁, h₁', h₂, h₃⟩ := exists_split_internal hS hI
        (σ := fun n t v => σ' n (Fin.cons t v)) hσ.cons.1 hσ.cons.2
      refine ⟨π, S₁, h₁, h₁', h₂, fun e he => (h₃ e he).1, fun m' σ'' h => ?_⟩
      cases h
      exact fun e he => (h₃ e he).2
  -- the terms are compared, and interpolants are chosen
  have hle : ∀ p : (Fin σ.1 → ℕ) × (Fin τ.1 → ℕ), Internal fun n (l : List ℕ) =>
      τ.2 n (fun i => fs l (p.2 i)) < σ.2 n (fun i => fs l (p.1 i)) := fun p =>
    (hτ.apply intFun_id p.2).lt (hσ.apply intFun_id p.1)
  obtain ⟨Γ₂, hL₂, hs₂, hcmp⟩ := exists_forall_shrink
    (Fintype.piFinset (fun _ : Fin σ.1 => S₁.E) ×ˢ Fintype.piFinset fun _ : Fin τ.1 => S₁.E)
    (fun p Γ =>
      (∀ᶠ n in 𝒰, ∀ x ∈ Γ n, τ.2 n (fun l => x (p.2 l)) < σ.2 n (fun l => x (p.1 l))) ∨
      ∃ (μ : Term) (h : Fin μ.1 → ℕ), IntTerm μ ∧ (∀ l, h l ∈ Set.range p.1 ∩ Set.range p.2) ∧
        ∀ᶠ n in 𝒰, ∀ x ∈ Γ n, σ.2 n (fun l => x (p.1 l)) ≤ μ.2 n (fun l => x (h l)) ∧
          μ.2 n (fun l => x (h l)) ≤ τ.2 n (fun l => x (p.2 l)))
    (by
      rintro p Γ Γ' hΓ (h | ⟨μ, k, hμ, hk, h⟩)
      · left
        filter_upwards [hΓ, h] with n h₁ h₂ x hx using h₂ x (h₁ hx)
      · refine .inr ⟨μ, k, hμ, hk, ?_⟩
        filter_upwards [hΓ, h] with n h₁ h₂ x hx using h₂ x (h₁ hx))
    (by
      intro p hp Γ hΓ
      rw [mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset] at hp
      obtain h | h := hΓ.filter_or
        (fun n x => τ.2 n (fun l => x (p.2 l)) < σ.2 n fun l => x (p.1 l)) (hle p)
      · exact ⟨_, h, Eventually.of_forall fun n => filter_subset _ _,
          .inl (Eventually.of_forall fun n x hx => (mem_filter.1 hx).2)⟩
      · obtain ⟨Γ', h₁, h₂, h₃⟩ := h.exists_interpolant hS₁ hσ hτ hp.1 hp.2
          (Eventually.of_forall fun n x hx => not_lt.1 (mem_filter.1 hx).2)
        refine ⟨Γ', h₁, ?_, .inr h₃⟩
        filter_upwards [h₂] with n hn using hn.trans (filter_subset _ _))
    (𝒢 := ILarge S₁) (Γ := S₁.Γ) ⟨⟨hS₁.sub, hS₁.thick⟩, hI₁.Γ⟩
  -- the logarithm of `σ` is made constant
  obtain ⟨Γ₃, hL₃, hs₃, hlog⟩ := exists_forall_shrink
    (Fintype.piFinset fun _ : Fin σ.1 => S₁.E)
    (fun f Γ => ∀ᶠ n in 𝒰, ∀ x ∈ Γ n, ∀ x' ∈ Γ n,
      min (σ.2 n (fun l => x (f l))) n ≤ 2 * min (σ.2 n (fun l => x' (f l))) n)
    (by
      intro f Γ Γ' hΓ h
      filter_upwards [hΓ, h] with n h₁ h₂ x hx x' hx' using h₂ x (h₁ hx) x' (h₁ hx'))
    (fun f _ Γ hΓ => ILarge.exists_logConst hS₁ hΓ hσ f) hL₂
  have hs : ∀ᶠ n in 𝒰, Γ₃ n ⊆ S₁.Γ n := by
    filter_upwards [hs₂, hs₃] with n h₁ h₂ using h₂.trans h₁
  -- the finite set of interpolants
  have hcmp' : ∀ p : (Fin σ.1 → ℕ) × (Fin τ.1 → ℕ), ∃ μ : Term, IntTerm μ ∧
      (p ∈ Fintype.piFinset (fun _ : Fin σ.1 => S₁.E) ×ˢ Fintype.piFinset (fun _ => S₁.E) →
      (∀ᶠ n in 𝒰, ∀ x ∈ Γ₃ n, τ.2 n (fun l => x (p.2 l)) < σ.2 n (fun l => x (p.1 l))) ∨
      ∃ h : Fin μ.1 → ℕ, (∀ l, h l ∈ Set.range p.1 ∩ Set.range p.2) ∧
        ∀ᶠ n in 𝒰, ∀ x ∈ Γ₃ n, σ.2 n (fun l => x (p.1 l)) ≤ μ.2 n (fun l => x (h l)) ∧
          μ.2 n (fun l => x (h l)) ≤ τ.2 n (fun l => x (p.2 l))) := by
    intro p
    by_cases hp : p ∈ Fintype.piFinset (fun _ : Fin σ.1 => S₁.E) ×ˢ Fintype.piFinset (fun _ => S₁.E)
    · obtain h | ⟨μ, k, hμ, hk, h⟩ := hcmp p hp
      · refine ⟨σ, hσ, fun _ => .inl ?_⟩
        filter_upwards [hs₃, h] with n h₁ h₂ x hx using h₂ x (h₁ hx)
      · refine ⟨μ, hμ, fun _ => .inr ⟨k, hk, ?_⟩⟩
        filter_upwards [hs₃, h] with n h₁ h₂ x hx using h₂ x (h₁ hx)
    · exact ⟨σ, hσ, fun h => absurd h hp⟩
  choose μ hμi hμ using hcmp'
  refine ⟨μ '' (Fintype.piFinset (fun _ : Fin σ.1 => S₁.E) ×ˢ
    Fintype.piFinset fun _ : Fin τ.1 => S₁.E : Finset _), π, { S₁ with Γ := Γ₃ },
    (finite_toSet _).image μ, ?_, hS₁.shrink hs hL₃.1.2, ⟨hI₁.lo, hI₁.len, hI₁.W, hL₃.2⟩,
    { toExt := hx.shrink hs
      two := h2
      splits := fun m σ' hσ e he f hf hinj => (hsp m σ' hσ e he f hf hinj).shrink hs
      compare := fun f g hf hg => ?_
      logConst := fun f hf => hlog f (Fintype.mem_piFinset.2 hf) }⟩
  · rintro _ ⟨p, -, rfl⟩
    exact hμi p
  · have hp : (f, g) ∈ Fintype.piFinset (fun _ : Fin σ.1 => S₁.E) ×ˢ
        Fintype.piFinset (fun _ : Fin τ.1 => S₁.E) :=
      mem_product.2 ⟨Fintype.mem_piFinset.2 hf, Fintype.mem_piFinset.2 hg⟩
    obtain h | ⟨k, hk, h⟩ := hμ (f, g) hp
    · exact .inl h
    · exact .inr ⟨μ (f, g), k, ⟨(f, g), hp, rfl⟩, hk, h⟩

end P0092.Main
