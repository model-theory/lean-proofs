module

public import Formalized.P0029.FastClass
public import Formalized.P0029.Syntax
import Mathlib.Tactic.IntervalCases

/-!
# P0029: what a full satisfaction class says about sets

Let `S` be a full satisfaction class on a model `M` of Peano arithmetic (`P0029.IsSat`; this is the
notion of `Formalized.P0029.Defs` in the terms of `Formalized.P0029.Syntax`).

* `P0029.IsSat.evaluates_formula`: the class `S` is right about all standard formulas. This is an
  induction on the formula, outside of `M`. Our atomic formulas contain only variables and names, so
  the terms of the language with the symbols `0`, `1`, `+` and `·` have to be written out.
* Let `γ` be a formula in the sense of `M`, of standard or nonstandard length, without free
  variables other than `v₀`. Its value is the set of all `c` in `M` such that the sentence `γ(c)`
  belongs to `S`. These values satisfy the conditions that we need for the construction of a fast
  class (`P0029.IsSat.evaluation`). So a nonstandard model with a full satisfaction class has a fast
  class (`P0029.IsSat.exists_isFastClass`).
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0029

open Code

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {i j φ ψ : M}

/-! ### Free variables and sentences -/

/-- The variable `vᵢ` does not occur freely in `φ`: no substitution for `vᵢ` changes `φ`. -/
def NotFree (i φ : M) : Prop := ∀ a, sub i a φ = φ

namespace NotFree

theorem sub_self (i a : M) (h : Form φ) : NotFree i (sub i a φ) := fun b ↦ sub_sub i a b φ h

theorem sub (hi : NotFree i φ) (h : Form φ) (j b : M) : NotFree i (sub j b φ) := fun a ↦ by
  by_cases hij : i = j
  · subst hij
    rw [hi b, hi a]
  · rw [sub_comm hij a b φ h, hi a]

theorem neg (h : NotFree i φ) : NotFree i (neg φ) := fun a ↦ by rw [sub_neg, h a]

theorem or (h : NotFree i φ) (h' : NotFree i ψ) : NotFree i (Code.or φ ψ) := fun a ↦ by
  rw [sub_or, h a, h' a]

theorem ex_self (i φ : M) : NotFree i (ex i φ) := fun _ ↦ sub_ex_self φ

theorem ex (j : M) (h : NotFree i φ) : NotFree i (ex j φ) := fun a ↦ by
  by_cases hj : j = i
  · rw [hj, sub_ex_self]
  · rw [sub_ex_of_ne hj, h a]

end NotFree

/-- The element `φ` is a **sentence** in the sense of `M`. -/
def Sent (φ : M) : Prop := Form φ ∧ ∀ i, NotFree i φ

/-- The set `S` is a **full satisfaction class**. -/
structure IsSat (S : Set M) : Prop where
  eq_mem_iff (a b : M) : eq (name a) (name b) ∈ S ↔ a = b
  add_mem_iff (a b c : M) : add (name a) (name b) (name c) ∈ S ↔ a + b = c
  mul_mem_iff (a b c : M) : mul (name a) (name b) (name c) ∈ S ↔ a * b = c
  neg_mem_iff {φ : M} : Sent φ → (neg φ ∈ S ↔ φ ∉ S)
  or_mem_iff {φ ψ : M} : Sent φ → Sent ψ → (Code.or φ ψ ∈ S ↔ φ ∈ S ∨ ψ ∈ S)
  ex_mem_iff {i φ : M} : Sent (ex i φ) → (ex i φ ∈ S ↔ ∃ a, sub i a φ ∈ S)

/-! ### Substitution for the first variables -/

/-- The element `φ` after the substitution of the names of `e 0, …, e (k - 1)` for the variables
`v₀, …, vₖ₋₁`. -/
noncomputable def subs (e : ℕ → M) : ℕ → M → M
  | 0, φ => φ
  | k + 1, φ => sub (k : M) (e k) (subs e k φ)

/-- The element `φ` is a formula without free variables other than `v₀, …, vₖ₋₁`. -/
def Bounded (k : ℕ) (φ : M) : Prop :=
  Form φ ∧ ∀ i : M, (∀ m < k, i ≠ (m : M)) → NotFree i φ

variable {e : ℕ → M} {k : ℕ}

theorem form_subs (e : ℕ → M) (k : ℕ) (h : Form φ) : Form (subs e k φ) := by
  induction k with
  | zero => exact h
  | succ k ih => exact form_sub _ _ _ ih

theorem Bounded.sent_subs (h : Bounded k φ) (e : ℕ → M) : Sent (subs e k φ) := by
  have key (j : ℕ) (hj : j ≤ k) : ∀ i : M, (∀ m, j ≤ m → m < k → i ≠ (m : M)) →
      NotFree i (subs e j φ) := by
    induction j with
    | zero => exact fun i hi ↦ h.2 i fun m hm ↦ hi m (Nat.zero_le m) hm
    | succ j ih =>
      intro i hi
      by_cases hij : i = (j : M)
      · rw [hij]
        exact .sub_self _ _ (form_subs e j h.1)
      · refine (ih (by omega) i fun m hm hmk ↦ ?_).sub (form_subs e j h.1) _ _
        rcases hm.eq_or_lt with rfl | hm
        exacts [hij, hi m hm hmk]
  exact ⟨form_subs e k h.1, fun i ↦ key k le_rfl i fun m hm hmk ↦ absurd hm hmk.not_ge⟩

theorem Bounded.mono (h : Bounded k φ) {k' : ℕ} (hk : k ≤ k') : Bounded k' φ :=
  ⟨h.1, fun i hi ↦ h.2 i fun m hm ↦ hi m (hm.trans_le hk)⟩

theorem Bounded.subs_eq (h : Bounded k φ) {k' : ℕ} (hk : k ≤ k') :
    subs e k' φ = subs e k φ := by
  induction hk with
  | refl => rfl
  | step _ ih =>
    rw [subs, ih]
    exact (h.sent_subs e).2 _ _

theorem subs_neg (φ : M) : subs e k (neg φ) = neg (subs e k φ) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [subs, ih, sub_neg]; rfl

theorem subs_or (φ ψ : M) : subs e k (Code.or φ ψ) = Code.or (subs e k φ) (subs e k ψ) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [subs, ih, sub_or]; rfl

/-- The substitutions of `subs`, except the one for the variable `vₘ`. -/
noncomputable def subsExcept (m : ℕ) (e : ℕ → M) : ℕ → M → M
  | 0, φ => φ
  | k + 1, φ => if k = m then subsExcept m e k φ else sub (k : M) (e k) (subsExcept m e k φ)

theorem form_subsExcept (m : ℕ) (e : ℕ → M) (k : ℕ) (h : Form φ) :
    Form (subsExcept m e k φ) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [subsExcept]
    split_ifs
    exacts [ih, form_sub _ _ _ ih]

theorem subs_ex (m : ℕ) (φ : M) : subs e k (ex (m : M) φ) = ex (m : M) (subsExcept m e k φ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [subs, ih, subsExcept]
    split_ifs with hk
    · rw [hk, sub_ex_self]
    · rw [sub_ex_of_ne (by exact_mod_cast Ne.symm hk)]

theorem sub_subsExcept {m : ℕ} (hφ : Form φ) (x : M) (hm : m < k) :
    sub (m : M) x (subsExcept m e k φ) = subs (Function.update e m x) k φ := by
  have key (k : ℕ) : (m < k → sub (m : M) x (subsExcept m e k φ) =
      subs (Function.update e m x) k φ) ∧
        (k ≤ m → subsExcept m e k φ = subs (Function.update e m x) k φ) := by
    induction k with
    | zero => exact ⟨fun h ↦ absurd h (Nat.not_lt_zero m), fun _ ↦ rfl⟩
    | succ k ih =>
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rw [subsExcept, subs]
        rcases (Nat.lt_succ_iff.mp h).eq_or_lt with rfl | h
        · rw [ite_eq_left rfl, ih.2 le_rfl, Function.update_self]
        · rw [ite_eq_right h.ne', sub_comm (by exact_mod_cast h.ne) _ _ _
            (form_subsExcept m e k hφ), ih.1 h, Function.update_of_ne h.ne']
      · rw [subsExcept, subs, ite_eq_right (by omega), ih.2 (by omega),
          Function.update_of_ne (by omega)]
  exact (key k).1 hm

/-! ### Relations that are evaluated correctly -/

/-- There is a formula `φ` with a standard number such that, for all elements `e 0, e 1, …` of `M`,
the sentence `φ(e 0, e 1, …)` belongs to `S` if and only if `R e` is true. -/
def Evaluates (S : Set M) (R : (ℕ → M) → Prop) : Prop :=
  ∃ n k : ℕ, Bounded k (n : M) ∧ ∀ e, subs e k (n : M) ∈ S ↔ R e

variable {S : Set M} {R R' : (ℕ → M) → Prop}

theorem Evaluates.congr (h : Evaluates S R) (h' : ∀ e, R e ↔ R' e) : Evaluates S R' := by
  obtain rfl : R = R' := funext fun e ↦ propext (h' e)
  exact h

/-- The number `k` of variables can be enlarged. -/
theorem Evaluates.exists_ge (h : Evaluates S R) (k₀ : ℕ) :
    ∃ n k : ℕ, k₀ ≤ k ∧ Bounded k (n : M) ∧ ∀ e, subs e k (n : M) ∈ S ↔ R e := by
  obtain ⟨n, k, hk, h⟩ := h
  refine ⟨n, max k k₀, le_max_right _ _, hk.mono (le_max_left _ _), fun e ↦ ?_⟩
  rw [hk.subs_eq (le_max_left _ _), h]

theorem ne_of_forall_ne {i : ℕ} (hi : i < k) {j : M} (hj : ∀ m < k, j ≠ (m : M)) :
    var (i : M) ≠ var j := by
  simpa [var] using (hj i hi).symm

/-- The term `t` after the substitution of the names of `e 0, …, e (k - 1)` for the variables
`v₀, …, vₖ₋₁`. -/
noncomputable def tsubs (e : ℕ → M) : ℕ → M → M
  | 0, t => t
  | k + 1, t => tsub (k : M) (e k) (tsubs e k t)

theorem tsubs_var {i : ℕ} (hi : i < k) : tsubs e k (var (i : M)) = name (e i) := by
  have key (k : ℕ) : tsubs e k (var (i : M)) = if i < k then name (e i) else var (i : M) := by
    induction k with
    | zero => simp [tsubs]
    | succ k ih =>
      rw [tsubs, ih]
      rcases lt_trichotomy i k with h | rfl | h
      · rw [ite_eq_left h, ite_eq_left (by omega), tsub_name]
      · rw [ite_eq_right (by omega), ite_eq_left (by omega), tsub_var]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), tsub_of_ne]
        simpa [var] using h.ne'
  rw [key k, ite_eq_left hi]

theorem subs_eq (s t : M) : subs e k (eq s t) = eq (tsubs e k s) (tsubs e k t) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [subs, ih, sub_eq]; rfl

theorem subs_add (s t u : M) :
    subs e k (add s t u) = add (tsubs e k s) (tsubs e k t) (tsubs e k u) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [subs, ih, sub_add]; rfl

theorem subs_mul (s t u : M) :
    subs e k (mul s t u) = mul (tsubs e k s) (tsubs e k t) (tsubs e k u) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [subs, ih, sub_mul]; rfl

namespace IsSat

variable (hS : IsSat S)

include hS

theorem evaluates_not (h : Evaluates S R) : Evaluates S fun e ↦ ¬R e := by
  obtain ⟨n, k, hk, h⟩ := h
  have hn : ((⟪3, n⟫ : ℕ) : M) = neg (n : M) := by simp [neg, nat_cast_pair]
  refine ⟨⟪3, n⟫, k, ?_, fun e ↦ ?_⟩
  · rw [hn]
    exact ⟨form_neg.mpr hk.1, fun i hi ↦ (hk.2 i hi).neg⟩
  · rw [hn, subs_neg, hS.neg_mem_iff (hk.sent_subs e), h]

theorem evaluates_or (h : Evaluates S R) (h' : Evaluates S R') :
    Evaluates S fun e ↦ R e ∨ R' e := by
  obtain ⟨n, k, hk, h⟩ := h
  obtain ⟨n', k', hk', hkb', h'⟩ := h'.exists_ge k
  have hkb := hk.mono hk'
  have hn : ((⟪4, ⟪n, n'⟫⟫ : ℕ) : M) = Code.or (n : M) (n' : M) := by
    simp [Code.or, nat_cast_pair]
  refine ⟨⟪4, ⟪n, n'⟫⟫, k', ?_, fun e ↦ ?_⟩
  · rw [hn]
    exact ⟨form_or.mpr ⟨hkb.1, hkb'.1⟩, fun i hi ↦ (hkb.2 i hi).or (hkb'.2 i hi)⟩
  · rw [hn, subs_or, hS.or_mem_iff (hkb.sent_subs e) (hkb'.sent_subs e), h', hk.subs_eq hk', h]

theorem evaluates_and (h : Evaluates S R) (h' : Evaluates S R') :
    Evaluates S fun e ↦ R e ∧ R' e :=
  (hS.evaluates_not (hS.evaluates_or (hS.evaluates_not h) (hS.evaluates_not h'))).congr
    fun e ↦ by tauto

/-- The quantifier `∃ vₘ`, with all details. -/
theorem subs_ex_mem_iff {m n : ℕ} (hk : Bounded k (n : M)) (hm : m < k) (e : ℕ → M) :
    subs e k (ex (m : M) (n : M)) ∈ S ↔ ∃ x, subs (Function.update e m x) k (n : M) ∈ S := by
  have hb : Bounded k (ex (m : M) (n : M)) :=
    ⟨form_ex.mpr hk.1, fun i hi ↦ (hk.2 i hi).ex _⟩
  have h₁ := hb.sent_subs e
  rw [subs_ex] at h₁ ⊢
  rw [hS.ex_mem_iff h₁]
  exact exists_congr fun x ↦ by rw [sub_subsExcept hk.1 x hm]

theorem evaluates_ex (h : Evaluates S R) (m : ℕ) :
    Evaluates S fun e ↦ ∃ x, R (Function.update e m x) := by
  obtain ⟨n, k, hkm, hk, h⟩ := h.exists_ge (m + 1)
  have hn : ((⟪5, ⟪m, n⟫⟫ : ℕ) : M) = ex (m : M) (n : M) := by simp [ex, nat_cast_pair]
  refine ⟨⟪5, ⟪m, n⟫⟫, k, ?_, fun e ↦ ?_⟩
  · rw [hn]
    exact ⟨form_ex.mpr hk.1, fun i hi ↦ (hk.2 i hi).ex _⟩
  · rw [hn, hS.subs_ex_mem_iff hk hkm]
    exact exists_congr fun x ↦ h _

theorem evaluates_all (h : Evaluates S R) (m : ℕ) :
    Evaluates S fun e ↦ ∀ x, R (Function.update e m x) :=
  (hS.evaluates_not (hS.evaluates_ex (hS.evaluates_not h) m)).congr fun e ↦ by simp

/-! ### Atomic formulas and terms -/

theorem evaluates_eq (i j : ℕ) : Evaluates S fun e ↦ e i = e j := by
  have hn : ((⟪0, ⟪⟪0, i⟫, ⟪0, j⟫⟫⟫ : ℕ) : M) = eq (var (i : M)) (var (j : M)) := by
    simp [eq, var, nat_cast_pair]
  have hi : i < max i j + 1 := by omega
  have hj : j < max i j + 1 := by omega
  refine ⟨⟪0, ⟪⟪0, i⟫, ⟪0, j⟫⟫⟫, max i j + 1, ?_, fun e ↦ ?_⟩
  · rw [hn]
    refine ⟨form_eq.mpr ⟨term_var _, term_var _⟩, fun l hl a ↦ ?_⟩
    rw [sub_eq, tsub_of_ne (ne_of_forall_ne hi hl), tsub_of_ne (ne_of_forall_ne hj hl)]
  · rw [hn, subs_eq, tsubs_var hi, tsubs_var hj, hS.eq_mem_iff]

theorem evaluates_add (i j l : ℕ) : Evaluates S fun e ↦ e i + e j = e l := by
  have hn : ((⟪1, ⟪⟪0, i⟫, ⟪⟪0, j⟫, ⟪0, l⟫⟫⟫⟫ : ℕ) : M) =
      add (var (i : M)) (var (j : M)) (var (l : M)) := by simp [add, var, nat_cast_pair]
  have hi : i < max i (max j l) + 1 := by omega
  have hj : j < max i (max j l) + 1 := by omega
  have hl : l < max i (max j l) + 1 := by omega
  refine ⟨⟪1, ⟪⟪0, i⟫, ⟪⟪0, j⟫, ⟪0, l⟫⟫⟫⟫, max i (max j l) + 1, ?_, fun e ↦ ?_⟩
  · rw [hn]
    refine ⟨form_add.mpr ⟨term_var _, term_var _, term_var _⟩, fun m hm a ↦ ?_⟩
    rw [sub_add, tsub_of_ne (ne_of_forall_ne hi hm), tsub_of_ne (ne_of_forall_ne hj hm),
      tsub_of_ne (ne_of_forall_ne hl hm)]
  · rw [hn, subs_add, tsubs_var hi, tsubs_var hj, tsubs_var hl, hS.add_mem_iff]

theorem evaluates_mul (i j l : ℕ) : Evaluates S fun e ↦ e i * e j = e l := by
  have hn : ((⟪2, ⟪⟪0, i⟫, ⟪⟪0, j⟫, ⟪0, l⟫⟫⟫⟫ : ℕ) : M) =
      mul (var (i : M)) (var (j : M)) (var (l : M)) := by simp [mul, var, nat_cast_pair]
  have hi : i < max i (max j l) + 1 := by omega
  have hj : j < max i (max j l) + 1 := by omega
  have hl : l < max i (max j l) + 1 := by omega
  refine ⟨⟪2, ⟪⟪0, i⟫, ⟪⟪0, j⟫, ⟪0, l⟫⟫⟫⟫, max i (max j l) + 1, ?_, fun e ↦ ?_⟩
  · rw [hn]
    refine ⟨form_mul.mpr ⟨term_var _, term_var _, term_var _⟩, fun m hm a ↦ ?_⟩
    rw [sub_mul, tsub_of_ne (ne_of_forall_ne hi hm), tsub_of_ne (ne_of_forall_ne hj hm),
      tsub_of_ne (ne_of_forall_ne hl hm)]
  · rw [hn, subs_mul, tsubs_var hi, tsubs_var hj, tsubs_var hl, hS.mul_mem_iff]

omit hS in
/-- The value of `T` depends only on the values of `e` at the members of the finite set `F`. -/
def _root_.P0029.DependsOn {X : Type*} (F : Finset ℕ) (T : (ℕ → M) → X) : Prop :=
  ∀ e e', (∀ i ∈ F, e i = e' i) → T e = T e'

/-- If `S` is right about `Q (e i) (e j) e`, and about the graphs of the functions `T₁` and `T₂`,
then `S` is right about `Q (T₁ e) (T₂ e) e`. -/
theorem evaluates_comp {Q : M → M → (ℕ → M) → Prop} {T₁ T₂ : (ℕ → M) → M} {F : Finset ℕ}
    (hQ : ∀ i j, Evaluates S fun e ↦ Q (e i) (e j) e) (hQF : ∀ x y, DependsOn F (Q x y))
    (h₁ : ∀ i, Evaluates S fun e ↦ e i = T₁ e) (h₁F : DependsOn F T₁)
    (h₂ : ∀ i, Evaluates S fun e ↦ e i = T₂ e) (h₂F : DependsOn F T₂) :
    Evaluates S fun e ↦ Q (T₁ e) (T₂ e) e := by
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset F
  obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset (insert i F)
  obtain ⟨hji, hj⟩ : j ≠ i ∧ j ∉ F := by simpa using hj
  refine (hS.evaluates_ex (hS.evaluates_ex (hS.evaluates_and (h₁ i) (hS.evaluates_and (h₂ j)
    (hQ i j))) j) i).congr fun e ↦ ?_
  have hF (x y : M) : ∀ l ∈ F, Function.update (Function.update e i x) j y l = e l := by
    intro l hl
    have hlj : l ≠ j := fun h ↦ hj (h ▸ hl)
    have hli : l ≠ i := fun h ↦ hi (h ▸ hl)
    rw [Function.update_of_ne hlj, Function.update_of_ne hli]
  simp only [Function.update_self, Function.update_of_ne hji.symm, h₁F _ _ (hF _ _),
    h₂F _ _ (hF _ _), hQF _ _ _ _ (hF _ _)]
  constructor
  · rintro ⟨x, y, rfl, rfl, h⟩
    exact h
  · exact fun h ↦ ⟨_, _, rfl, rfl, h⟩

omit hS [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
theorem dependsOn_term {n : ℕ} (t : ClosedSemiterm ℒₒᵣ n) (ρ : Fin n → ℕ) :
    DependsOn (Finset.univ.image ρ) fun e : ℕ → M ↦ t.valb fun i ↦ e (ρ i) := fun _ _ h ↦
  congrArg t.valb (funext fun i ↦ h _ (Finset.mem_image_of_mem ρ (Finset.mem_univ i)))

/-- The class `S` is right about the values of the terms of arithmetic. -/
theorem evaluates_term {n : ℕ} (t : ClosedSemiterm ℒₒᵣ n) (ρ : Fin n → ℕ) (j : ℕ) :
    Evaluates S fun e ↦ e j = t.valb fun i ↦ e (ρ i) := by
  have h0 (j : ℕ) : Evaluates S fun e : ℕ → M ↦ e j = 0 :=
    (hS.evaluates_add j j j).congr fun e ↦ by simp
  have hins {T : (ℕ → M) → M} (j : ℕ) (hT : DependsOn (Finset.univ.image ρ) T) :
      DependsOn (insert j (Finset.univ.image ρ)) T := fun e e' h ↦
    hT e e' fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
  induction t generalizing j with
  | bvar i => exact (hS.evaluates_eq j (ρ i)).congr fun e ↦ by simp
  | fvar x => exact x.elim
  | func f v ih =>
    cases f with
    | zero => exact (h0 j).congr fun e ↦ Iff.rfl
    | one =>
      refine (hS.evaluates_and (hS.evaluates_mul j j j) (hS.evaluates_not (h0 j))).congr
        fun e ↦ (?_ : _ ↔ e j = 1)
      constructor
      · rintro ⟨h₁, h₂⟩
        exact (mul_eq_left₀ h₂).mp h₁
      · intro h
        simp [h]
    | add =>
      refine (hS.evaluates_comp (F := insert j (Finset.univ.image ρ))
        (Q := fun x y e ↦ x + y = e j) (fun a b ↦ hS.evaluates_add a b j)
          (fun x y e e' h ↦ congrArg (x + y = ·) (h j (Finset.mem_insert_self _ _))) (ih 0)
            (hins j (dependsOn_term _ ρ)) (ih 1) (hins j (dependsOn_term _ ρ))).congr
              fun e ↦ eq_comm
    | mul =>
      refine (hS.evaluates_comp (F := insert j (Finset.univ.image ρ))
        (Q := fun x y e ↦ x * y = e j) (fun a b ↦ hS.evaluates_mul a b j)
          (fun x y e e' h ↦ congrArg (x * y = ·) (h j (Finset.mem_insert_self _ _))) (ih 0)
            (hins j (dependsOn_term _ ρ)) (ih 1) (hins j (dependsOn_term _ ρ))).congr
              fun e ↦ eq_comm

theorem evaluates_lt (i j : ℕ) : Evaluates S fun e ↦ e i < e j := by
  have h0 (j : ℕ) : Evaluates S fun e : ℕ → M ↦ e j = 0 :=
    (hS.evaluates_add j j j).congr fun e ↦ by simp
  refine (hS.evaluates_ex (hS.evaluates_and (hS.evaluates_not (h0 (i + j + 1)))
    (hS.evaluates_add i (i + j + 1) j)) (i + j + 1)).congr fun e ↦ ?_
  simp only [Function.update_self, Function.update_of_ne (show i ≠ i + j + 1 by omega),
    Function.update_of_ne (show j ≠ i + j + 1 by omega)]
  constructor
  · rintro ⟨x, hx, h⟩
    exact h ▸ lt_add_of_pos_right _ (pos_iff_ne_zero.mpr hx)
  · intro h
    obtain ⟨x, hx⟩ := exists_add_of_le h.le
    refine ⟨x, ?_, hx.symm⟩
    rintro rfl
    exact h.ne (by simpa using hx.symm)

/-- **The class `S` is right about all standard formulas.** -/
theorem evaluates_formula {n : ℕ} (χ : ArithmeticSemisentence n) (ρ : Fin n → ℕ) :
    Evaluates S fun e ↦ M ⊧/(fun i ↦ e (ρ i)) χ := by
  -- a new variable for a quantifier
  have hnew {n : ℕ} (ρ : Fin n → ℕ) : ∃ m, ∀ (e : ℕ → M) (x : M),
      (fun i ↦ Function.update e m x ((m :> ρ) i)) = (x :> fun i ↦ e (ρ i)) := by
    obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset (Finset.univ.image ρ)
    refine ⟨m, fun e x ↦ funext fun i ↦ ?_⟩
    cases i using Fin.cases with
    | zero => simp
    | succ i =>
      have h : ρ i ≠ m := fun h ↦ hm (h ▸ Finset.mem_image_of_mem ρ (Finset.mem_univ i))
      simp [h]
  have hrel {n k : ℕ} (r : (ℒₒᵣ).Rel k) (v : Fin k → ClosedSemiterm ℒₒᵣ n) (ρ : Fin n → ℕ) :
      Evaluates S fun e ↦ M ⊧/(fun i ↦ e (ρ i)) (Semiformula.rel r v) := by
    cases r with
    | eq =>
      refine (hS.evaluates_comp (F := Finset.univ.image ρ) (Q := fun x y _ ↦ x = y)
        hS.evaluates_eq (fun _ _ _ _ _ ↦ rfl) (hS.evaluates_term (v 0) ρ) (dependsOn_term _ ρ)
          (hS.evaluates_term (v 1) ρ) (dependsOn_term _ ρ)).congr fun e ↦ Iff.rfl
    | lt =>
      refine (hS.evaluates_comp (F := Finset.univ.image ρ) (Q := fun x y _ ↦ x < y)
        hS.evaluates_lt (fun _ _ _ _ _ ↦ rfl) (hS.evaluates_term (v 0) ρ) (dependsOn_term _ ρ)
          (hS.evaluates_term (v 1) ρ) (dependsOn_term _ ρ)).congr fun e ↦ Iff.rfl
  induction χ with
  | verum => exact (hS.evaluates_eq 0 0).congr fun e ↦ iff_of_true rfl trivial
  | falsum => exact (hS.evaluates_not (hS.evaluates_eq 0 0)).congr fun e ↦
      iff_of_false (fun h ↦ h rfl) id
  | rel r v => exact hrel r v ρ
  | nrel r v => exact (hS.evaluates_not (hrel r v ρ)).congr fun e ↦ by simp
  | and χ χ' ih ih' => exact (hS.evaluates_and (ih ρ) (ih' ρ)).congr fun e ↦ Iff.rfl
  | or χ χ' ih ih' => exact (hS.evaluates_or (ih ρ) (ih' ρ)).congr fun e ↦ Iff.rfl
  | all χ ih =>
    obtain ⟨m, hm⟩ := hnew ρ
    refine (hS.evaluates_all (ih (m :> ρ)) m).congr fun e ↦ ?_
    simp only [hm]
    exact Iff.rfl
  | exs χ ih =>
    obtain ⟨m, hm⟩ := hnew ρ
    refine (hS.evaluates_ex (ih (m :> ρ)) m).congr fun e ↦ ?_
    simp only [hm]
    exact Iff.rfl

/-! ### The values of formulas with one free variable -/

/-- If a relation depends only on `e 0, …, e (K - 1)`, then it is enough to use the first `K`
variables. The other variables are bound by quantifiers. -/
theorem exists_bounded (h : Evaluates S R) {K : ℕ}
    (hR : ∀ e e' : ℕ → M, (∀ i < K, e i = e' i) → (R e ↔ R e')) :
    ∃ n : ℕ, Bounded K (n : M) ∧ ∀ e, subs e K (n : M) ∈ S ↔ R e := by
  obtain ⟨n, k, hKk, hk, h⟩ := h.exists_ge K
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hKk
  clear hKk
  induction d generalizing n with
  | zero => exact ⟨n, hk, h⟩
  | succ d ih =>
    have hn : ((⟪5, ⟪K + d, n⟫⟫ : ℕ) : M) = ex ((K + d : ℕ) : M) (n : M) := by
      simp [ex, nat_cast_pair]
    have hb : Bounded (K + d) (ex ((K + d : ℕ) : M) (n : M)) := by
      refine ⟨form_ex.mpr hk.1, fun i hi ↦ ?_⟩
      by_cases hid : i = ((K + d : ℕ) : M)
      · rw [hid]
        exact .ex_self _ _
      · refine (hk.2 i fun m hm ↦ ?_).ex _
        rcases (Nat.lt_succ_iff.mp hm).eq_or_lt with rfl | hm
        exacts [hid, hi m hm]
    refine ih ⟪5, ⟪K + d, n⟫⟫ (hn ▸ hb) fun e ↦ ?_
    rw [hn, ← hb.subs_eq (Nat.le_succ (K + d))]
    refine (hS.subs_ex_mem_iff hk (Nat.lt_succ_self _) e).trans ?_
    have hR' (x : M) : R (Function.update e (K + d) x) ↔ R e :=
      hR _ _ fun i hi ↦ Function.update_of_ne (by omega) _ _
    exact (exists_congr fun x ↦ (h _).trans (hR' x)).trans (exists_const M)

omit hS in
/-- The formula `φ ∧ ψ`. -/
noncomputable def _root_.P0029.Code.and (φ ψ : M) : M := neg (Code.or (neg φ) (neg ψ))

omit hS in
theorem _root_.P0029.form_and {φ ψ : M} : Form (Code.and φ ψ) ↔ Form φ ∧ Form ψ := by
  rw [Code.and, form_neg, form_or, form_neg, form_neg]

omit hS in
theorem _root_.P0029.sub_and (i a φ ψ : M) :
    sub i a (Code.and φ ψ) = Code.and (sub i a φ) (sub i a ψ) := by
  rw [Code.and, sub_neg, sub_or, sub_neg, sub_neg, Code.and]

omit hS in
theorem _root_.P0029.NotFree.and {i φ ψ : M} (h : NotFree i φ) (h' : NotFree i ψ) :
    NotFree i (Code.and φ ψ) := (h.neg.or h'.neg).neg

omit hS in
theorem _root_.P0029.Sent.neg {φ : M} (h : Sent φ) : Sent (neg φ) :=
  ⟨form_neg.mpr h.1, fun i ↦ (h.2 i).neg⟩

omit hS in
theorem _root_.P0029.Sent.or {φ ψ : M} (h : Sent φ) (h' : Sent ψ) : Sent (Code.or φ ψ) :=
  ⟨form_or.mpr ⟨h.1, h'.1⟩, fun i ↦ (h.2 i).or (h'.2 i)⟩

theorem and_mem_iff {φ ψ : M} (h : Sent φ) (h' : Sent ψ) :
    Code.and φ ψ ∈ S ↔ φ ∈ S ∧ ψ ∈ S := by
  rw [Code.and, hS.neg_mem_iff (h.neg.or h'.neg), hS.or_mem_iff h.neg h'.neg, hS.neg_mem_iff h,
    hS.neg_mem_iff h']
  tauto

omit hS in
/-- The value of a formula `γ` without free variables other than `v₀`: the set of all `c` in `M`
such that the sentence `γ(c)` belongs to `S`. -/
def _root_.P0029.value (S : Set M) (γ : M) : Set M := {c | sub 0 c γ ∈ S}

omit hS in
theorem _root_.P0029.bounded_one_iff {γ : M} :
    Bounded 1 γ ↔ Form γ ∧ ∀ i, i ≠ 0 → ∀ a, sub i a γ = γ :=
  and_congr_right fun _ ↦ forall_congr' fun i ↦ by simp [NotFree]

omit hS in
theorem _root_.P0029.Bounded.sent_sub {γ : M} (h : Bounded 1 γ) (c : M) : Sent (sub 0 c γ) := by
  simpa [subs] using h.sent_subs fun _ ↦ c

/-- Let `p` be a formula with the free variables `v₀` and `v₁`, and let `γ` be a formula with the
free variable `v₀`. This is the formula `∃ v₁ (v₀ = v₁ ∧ ∃ v₀ (p ∧ γ))`. It says of `v₀` that there
is a `z` with `p(z, v₀)` and `γ(z)`. Since `v₀` is bound in the inner formula, no variable of `γ`
has to be renamed. -/
noncomputable def _root_.P0029.exs (p γ : M) : M :=
  ex 1 (Code.and (eq (var 0) (var 1)) (ex 0 (Code.and p γ)))

omit hS in
theorem _root_.P0029.bounded_exs {p γ : M} (hp : Bounded 2 p) (hγ : Bounded 1 γ) :
    Bounded 1 (exs p γ) := by
  refine ⟨form_ex.mpr (form_and.mpr ⟨form_eq.mpr ⟨term_var _, term_var _⟩,
    form_ex.mpr (form_and.mpr ⟨hp.1, hγ.1⟩)⟩), fun i hi ↦ ?_⟩
  have hi0 : i ≠ 0 := by simpa using hi 0 Nat.zero_lt_one
  by_cases hi1 : i = 1
  · rw [hi1]
    exact .ex_self _ _
  · have hp' : NotFree i p := hp.2 i fun m hm ↦ by
      interval_cases m
      exacts [by simpa using hi0, by simpa using hi1]
    refine .ex _ (.and (fun a ↦ ?_) (.ex _ (hp'.and (hγ.2 i hi))))
    rw [sub_eq, tsub_of_ne (by simpa [var] using hi0.symm),
      tsub_of_ne (by simpa [var] using Ne.symm hi1)]

theorem sub_exs_mem_iff {p γ : M} (hp : Bounded 2 p) (hγ : Bounded 1 γ) (c : M) :
    sub 0 c (exs p γ) ∈ S ↔ ∃ z, sub 1 c (sub 0 z p) ∈ S ∧ sub 0 z γ ∈ S := by
  have hγ1 : NotFree 1 γ := hγ.2 1 fun m hm ↦ by
    rw [Nat.lt_one_iff.mp hm]
    simp
  have h₁ := (bounded_exs hp hγ).sent_sub c
  have h₂ : sub 0 c (exs p γ) =
      ex 1 (Code.and (eq (name c) (var 1)) (ex 0 (Code.and p γ))) := by
    rw [exs, sub_ex_of_ne (by simp), sub_and, sub_eq, tsub_var, tsub_of_ne (by simp [var]),
      sub_ex_self]
  rw [h₂] at h₁ ⊢
  rw [hS.ex_mem_iff h₁]
  have h₃ (d : M) : sub 1 d (Code.and (eq (name c) (var 1)) (ex 0 (Code.and p γ))) =
      Code.and (eq (name c) (name d)) (ex 0 (Code.and (sub 1 d p) γ)) := by
    rw [sub_and, sub_eq, tsub_name, tsub_var, sub_ex_of_ne (by simp), sub_and, hγ1 d]
  have h₄ (d : M) : Sent (eq (name c) (name d)) :=
    ⟨form_eq.mpr ⟨term_name _, term_name _⟩, fun i a ↦ by rw [sub_eq, tsub_name, tsub_name]⟩
  -- the free variables of the other formulas
  have h₅ (d i : M) (hi : i ≠ 0) : NotFree i (sub 1 d p) := by
    by_cases hi1 : i = 1
    · rw [hi1]
      exact .sub_self _ _ hp.1
    · refine (hp.2 i fun m hm ↦ ?_).sub hp.1 _ _
      interval_cases m
      exacts [by simpa using hi, by simpa using hi1]
  have h₆ (i : M) (hi : i ≠ 0) : NotFree i γ := hγ.2 i fun m hm ↦ by
    rw [Nat.lt_one_iff.mp hm]
    simpa using hi
  have h₇ (d : M) : Sent (ex 0 (Code.and (sub 1 d p) γ)) := by
    refine ⟨form_ex.mpr (form_and.mpr ⟨form_sub _ _ _ hp.1, hγ.1⟩), fun i ↦ ?_⟩
    by_cases hi : i = 0
    · rw [hi]
      exact .ex_self _ _
    · exact .ex _ ((h₅ d i hi).and (h₆ i hi))
  have h₈ (d z : M) : Sent (sub 0 z (sub 1 d p)) := by
    refine ⟨form_sub _ _ _ (form_sub _ _ _ hp.1), fun i ↦ ?_⟩
    by_cases hi : i = 0
    · rw [hi]
      exact .sub_self _ _ (form_sub _ _ _ hp.1)
    · exact (h₅ d i hi).sub (form_sub _ _ _ hp.1) _ _
  simp only [h₃, hS.and_mem_iff (h₄ _) (h₇ _), hS.eq_mem_iff, exists_eq_left']
  rw [hS.ex_mem_iff (h₇ c)]
  refine exists_congr fun z ↦ ?_
  rw [sub_and, hS.and_mem_iff (h₈ c z) (hγ.sent_sub z), sub_comm (by simp) _ _ _ hp.1]

/-- **The values of the formulas satisfy the conditions of `P0029.Evaluation`.** -/
theorem evaluation : Evaluation (Bounded 1 : M → Prop) (value S) where
  definable := (show DefPred fun v : Fin 1 → M ↦ Form (v 0) ∧ ∀ i, i ≠ 0 → ∀ a,
    sub i a (v 0) = v 0 by show_definable).congr fun v ↦ bounded_one_iff.symm
  neg := ⟨neg, by show_definable [neg], fun γ hγ ↦ ⟨⟨form_neg.mpr hγ.1, fun i hi ↦
    (hγ.2 i hi).neg⟩, Set.ext fun c ↦ by
      rw [value, Set.mem_ofPred_eq, sub_neg, hS.neg_mem_iff (hγ.sent_sub c)]
      rfl⟩⟩
  or := ⟨Code.or, by show_definable [Code.or], fun γ δ hγ hδ ↦ ⟨⟨form_or.mpr ⟨hγ.1, hδ.1⟩,
    fun i hi ↦ (hγ.2 i hi).or (hδ.2 i hi)⟩, Set.ext fun c ↦ by
      rw [value, Set.mem_ofPred_eq, sub_or, hS.or_mem_iff (hγ.sent_sub c) (hδ.sent_sub c)]
      rfl⟩⟩
  ex P hP := by
    obtain ⟨χ, hχ⟩ := hP
    obtain ⟨n, hn, hnS⟩ := hS.exists_bounded (R := fun e ↦ P (e 1) (e 0)) (K := 2)
      ((hS.evaluates_formula χ ![1, 0]).congr fun e ↦ hχ _) fun e e' h ↦ by
        rw [h 0 (by omega), h 1 (by omega)]
    refine ⟨exs (n : M), by show_definable [exs, Code.and, ex, neg, Code.or, eq, var],
      fun γ hγ ↦ ⟨bounded_exs hn hγ, Set.ext fun c ↦ ?_⟩⟩
    refine (hS.sub_exs_mem_iff hn hγ c).trans (exists_congr fun z ↦ ?_)
    rw [and_comm]
    refine and_congr_right fun _ ↦ ?_
    simpa [subs] using hnS fun i ↦ if i = 0 then z else c
  exists_nat P hP := by
    obtain ⟨χ, hχ⟩ := hP
    obtain ⟨n, hn, hnS⟩ := hS.exists_bounded (R := fun e ↦ P (e 0)) (K := 1)
      ((hS.evaluates_formula χ fun _ ↦ 0).congr fun e ↦ hχ _) fun e e' h ↦ by
        rw [h 0 Nat.zero_lt_one]
    refine ⟨n, hn, Set.ext fun c ↦ (?_ : sub 0 c (n : M) ∈ S ↔ P c)⟩
    simpa [subs] using hnS fun _ ↦ c

/-- **A nonstandard model with a full satisfaction class has a fast class.** -/
theorem exists_isFastClass {e : M} (he : IsNonstandardElement e) : ∃ X : Set M, IsFastClass X := by
  obtain ⟨γ, -, h⟩ := hS.evaluation.exists_isFastClass he
  exact ⟨_, h⟩

end IsSat

end P0029
