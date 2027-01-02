module

public import Formalized.P0025.Digits
public import Formalized.P0025.Sentences.Bounded
import Formalized.P0025.Chain
import Formalized.P0025.Code

/-!
# P0025: overspill for solvable equations

Let `Q(k, y)` be a polynomial with integer coefficients such that the equation `Q(k, y) = 0` has a
solution `y` in `ℕ` for every natural number `k`. We show that one true `∀E₁` sentence has the
following consequence: in every nonstandard model of `PA⁻` in which it is true, the equation has a
solution for some nonstandard `k` (`P0025.Over.Data.exists_nonstandard`).

For the proof let `x` be a nonstandard element, let `m` be an iterated logarithm of `x`, and let `k`
be a number such that there is a solution `y ≤ m` for `k`, but not for `k + 1`. All this can be
expressed by bounded existential formulas: iterated logarithms by `P0025.exists_iterLog`, and the
statement that there is no solution by the certificates of `P0025.exists_noZeroCert`. If `k` were
standard, then there would be a standard solution for `k + 1`. It would be smaller than `m`, because
`m` is nonstandard. That `m` is nonstandard follows from a single sentence which says that the
iterated logarithm is nondecreasing up to a certain error.
-/

@[expose] public section

universe u

namespace P0025

/-! ### Finite conjunctions -/

/-- The conjunction of the formulas `φ 0, …, φ (r - 1)`. -/
def Fml.conj {α : Type} : ∀ {r : ℕ}, (Fin r → Fml α) → Fml α
  | 0, _ => .le .zero .zero
  | _ + 1, φ => .and (φ 0) (Fml.conj fun j => φ j.succ)

theorem Fml.sg_conj {α : Type} {b : Bool} : ∀ {r : ℕ} {φ : Fin r → Fml α}, (∀ j, (φ j).sg b) →
    (Fml.conj φ).sg b
  | 0, _, _ => rfl
  | _ + 1, _, h => by simp [Fml.conj, Fml.sg, h 0, Fml.sg_conj fun j => h (Fin.succ j)]

theorem Fml.holds_conj {α : Type} {M : Type u} [PAMinus M] (v : α → M) : ∀ {r : ℕ}
    {φ : Fin r → Fml α}, (Fml.conj φ).Holds v ↔ ∀ j, (φ j).Holds v
  | 0, _ => iff_of_true le_rfl fun j => j.elim0
  | _ + 1, _ => by rw [Fml.conj, Fin.forall_fin_succ, Fml.Holds, Fml.holds_conj v]

namespace Over

variable {r : ℕ}

/-- The formulas that are used for the overspill, and what they say in `ℕ`. The formula `L(x, m)`
says that `m` is an iterated logarithm of `x`, and `L'` says the same for another number of
iterations. The formula `C(x, m, k)` says that a certificate below `x` shows that the equation
`Q(k, y) = 0` has no solution `y ≤ m`. The formula `E(k, y)` is the equation `Q(k, y) = 0`. -/
structure Data (Q : MvPolynomial (Option (Fin r)) ℤ) where
  /-- An iterated logarithm. -/
  L : Fml (Fin 2)
  /-- An iterated logarithm. -/
  L' : Fml (Fin 2)
  /-- There is no solution. -/
  C : Fml (Fin 3)
  /-- The equation. -/
  E : Fml (Option (Fin r))
  /-- A bound from which on there is an iterated logarithm. -/
  X : ℕ
  /-- The error. -/
  s : ℕ
  sgL : L.sg true
  sgL' : L'.sg true
  sgC : C.sg true
  sgE : E.sg true
  E_iff (k : ℕ) (y : Fin r → ℕ) : E.Holds (push k y) ↔ evalAt Q k y = 0
  total (x : ℕ) : X ≤ x → ∃ (m k : ℕ) (y : Fin r → ℕ), m ≤ x ∧ k ≤ m ∧ (∀ j, y j ≤ m) ∧
    L.Holds ![x, m] ∧ E.Holds (push k y) ∧ (k = m ∨ C.Holds ![x, m, k + 1])
  sound (x m k : ℕ) (y : Fin r → ℕ) : (∀ j, y j ≤ m) → C.Holds ![x, m, k] → ¬ E.Holds (push k y)
  mono (x u z v u' : ℕ) : L.Holds ![x, u] → L.Holds ![z, v] → L'.Holds ![v, u'] → u + s ≤ u' → x ≤ z
  large (u : ℕ) : ∃ z v u', L.Holds ![z, v] ∧ L'.Holds ![v, u'] ∧ u + s ≤ u'

/-- The formulas exist if the equation can be solved for every `k`. -/
theorem nonempty_data {Q : MvPolynomial (Option (Fin r)) ℤ}
    (hQ : ∀ k, ∃ y : Fin r → ℕ, evalAt Q k y = 0) : Nonempty (Data Q) := by
  obtain ⟨Cert, s₁, hC, hC₁, hC₂⟩ := exists_noZeroCert Q
  obtain ⟨L, X₁, s₂, hL, hL₁, hL₂⟩ := exists_iterLog (s₁ + 2)
  obtain ⟨L', X₂, s₃, hL', hL₁', hL₂'⟩ := exists_iterLog s₂
  obtain ⟨φL, hφL, hφL'⟩ := exists_fml_of_bdioph hL
  obtain ⟨φL', hφL'₁, hφL'₂⟩ := exists_fml_of_bdioph hL'
  obtain ⟨φC, hφC, hφC'⟩ := exists_fml_of_bdioph hC
  obtain ⟨φE, hφE, hφE'⟩ := exists_fml_of_bdioph
    (bdioph_evalAt (α := Option (Fin r)) Q none some)
  have hL₃ (x m : ℕ) : φL.Holds ![x, m] ↔ L x m := hφL' _
  have hL₃' (x m : ℕ) : φL'.Holds ![x, m] ↔ L' x m := hφL'₂ _
  have hC₃ (x m k : ℕ) : φC.Holds ![x, m, k] ↔ Cert x m k := hφC' _
  have hE₃ (k : ℕ) (y : Fin r → ℕ) : φE.Holds (push k y) ↔ evalAt Q k y = 0 := hφE' _
  obtain ⟨y₀, hy₀⟩ := hQ 0
  -- the number `m` with `L x m` is large if `x` is large
  have hlarge : ∀ M x m, tower s₂ (M + s₂) < x → L x m → M ≤ m := fun M x m hx hm => by
    by_contra h
    exact hx.not_ge ((hL₂ x m hm).2.trans (tower_mono (by omega)))
  refine ⟨φL, φL', φC, φE, X₁ + tower s₂ (s₁ + ∑ j, y₀ j + s₂) + 1, s₂, hφL, hφL'₁, hφC, hφE, hE₃,
    ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [hL₃, hC₃, hE₃]
    obtain ⟨m, hm⟩ := hL₁ x (by omega)
    have hmM := hlarge (s₁ + ∑ j, y₀ j) x m (by omega) hm
    have hmx : m ≤ x := (le_tower _ _).trans (hL₂ x m hm).1
    have hbound : tower s₁ (2 * m + s₁) ≤ x := by
      have h₁ : 2 * m + s₁ ≤ tower 2 m := by
        have h₂ := two_mul_le_two_pow m
        have h₃ := two_mul_le_two_pow (2 ^ m)
        change _ ≤ 2 ^ 2 ^ m
        omega
      calc tower s₁ (2 * m + s₁) ≤ tower s₁ (tower 2 m) := tower_mono h₁
        _ = tower (s₁ + 2) m := tower_tower _ _ _
        _ ≤ x := (hL₂ x m hm).1
    by_cases h : ∃ k < m, (∃ y : Fin r → ℕ, (∀ j, y j ≤ m) ∧ evalAt Q k y = 0) ∧
        ¬ ∃ y : Fin r → ℕ, (∀ j, y j ≤ m) ∧ evalAt Q (k + 1) y = 0
    · obtain ⟨k, hk, ⟨y, hy, hky⟩, hk'⟩ := h
      refine ⟨m, k, y, hmx, hk.le, hy, hm, hky, .inr (hC₂ x m (k + 1)
        ((tower_mono (by omega)).trans hbound) fun y hy h => hk' ⟨y, hy, h⟩)⟩
    · have hall : ∀ k ≤ m, ∃ y : Fin r → ℕ, (∀ j, y j ≤ m) ∧ evalAt Q k y = 0 := fun k => by
        induction k with
        | zero =>
          refine fun _ => ⟨y₀, fun j => ?_, hy₀⟩
          have := Finset.single_le_sum (fun j _ => Nat.zero_le (y₀ j)) (Finset.mem_univ j)
          omega
        | succ k ih =>
          intro hk
          by_contra hn
          exact h ⟨k, hk, ih (by omega), hn⟩
      obtain ⟨y, hy, hy'⟩ := hall m le_rfl
      exact ⟨m, m, y, hmx, le_rfl, hy, hm, hy', .inl rfl⟩
  · intro x m k y hy hcert
    rw [hE₃]
    exact hC₁ x m k ((hC₃ _ _ _).1 hcert) y hy
  · intro x u z v u' h₁ h₂ h₃ h₄
    rw [hL₃] at h₁ h₂
    rw [hL₃'] at h₃
    calc x ≤ tower s₂ (u + s₂) := (hL₂ _ _ h₁).2
      _ ≤ tower s₂ u' := tower_mono h₄
      _ ≤ v := (hL₂' _ _ h₃).1
      _ ≤ tower (s₁ + 2) v := le_tower _ _
      _ ≤ z := (hL₂ _ _ h₂).1
  · intro u
    simp only [hL₃, hL₃']
    obtain ⟨v, hv⟩ := hL₁ (X₁ + tower s₂ (X₂ + tower s₃ (u + s₂ + s₃) + 1 + s₂) + 1) (by omega)
    have hv' := hlarge (X₂ + tower s₃ (u + s₂ + s₃) + 1) _ v (by omega) hv
    obtain ⟨u', hu'⟩ := hL₁' v (by omega)
    refine ⟨_, v, u', hv, hu', ?_⟩
    by_contra h
    have h₁ := (hL₂' v u' hu').2.trans (tower_mono (by omega : u' + s₃ ≤ u + s₂ + s₃))
    omega

namespace Data

variable {Q : MvPolynomial (Option (Fin r)) ℤ} (D : Data Q)

/-- The variable with the index `k` in the block of quantifiers of `P0025.Over.Data.stage`. -/
abbrev var' (k : Fin (r + 3)) : Unit ⊕ Fin (r + 3) := .inr k

/-- The formula which says that `k` is a stage for `x`. The bound variables are `m`, `k`, `k + 1`
and `y`. -/
def stage : Fml (Unit ⊕ Fin (r + 3)) :=
  .and (D.L.map ![.inl (), var' 0]) (.and (.le (.var (var' 1)) (.var (var' 0)))
    (.and (.eq (.var (var' 2)) (.add (.var (var' 1)) .one))
      (.and (.conj fun j : Fin r => .le (.var (var' j.succ.succ.succ)) (.var (var' 0)))
        (.and (D.E.map fun o => var' (o.elim 1 fun j => j.succ.succ.succ))
          (.or (.eq (.var (var' 1)) (.var (var' 0))) (D.C.map ![.inl (), var' 0, var' 2]))))))

/-- Every number `x ≥ X` has a stage. -/
def factTotal : Fact :=
  .ofImp (α := Unit) (.le (.num D.X) (.var ())) (.exFin (r + 3) (.add (.var ()) .one) D.stage) rfl
    (by
      rw [Fml.sg_exFin]
      simp only [stage, Fml.sg, Fml.sg_map, D.sgL, D.sgC, D.sgE, Bool.and_true, Bool.true_and]
      exact Fml.sg_conj fun _ => rfl)
    (by
      intro v hv
      obtain ⟨m, k, y, hm, hk, hy, h₁, h₂, h₃⟩ := D.total (v ()) hv
      rw [Fml.holds_exFin]
      refine ⟨Fin.cons m (Fin.cons k (Fin.cons (k + 1) y)), ?_, ?_⟩
      · refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun j => ?_))
        · exact hm.trans (Nat.le_succ _)
        · exact (hk.trans hm).trans (Nat.le_succ _)
        · exact Nat.succ_le_succ (hk.trans hm)
        · exact ((hy j).trans hm).trans (Nat.le_succ _)
      · refine ⟨(D.L.holds_map _ _).2 ?_, hk, rfl, (Fml.holds_conj _).2 hy,
          (D.E.holds_map _ _).2 ?_, h₃.imp id fun h => (D.C.holds_map _ _).2 ?_⟩
        · convert h₁ using 1; funext i; fin_cases i <;> rfl
        · convert h₂ using 1; funext o; cases o <;> rfl
        · convert h using 1; funext i; fin_cases i <;> rfl)

/-- The certificates are correct. -/
def factSound : Fact :=
  .ofFalse (α := Fin 2 ⊕ Option (Fin r))
    (.and (.conj fun j : Fin r => .le (.var (.inr (some j))) (.var (.inl 1)))
      (.and (D.C.map ![.inl 0, .inl 1, .inr none]) (D.E.map .inr)))
    (by
      simp only [Fml.sg, Fml.sg_map, D.sgC, D.sgE, Bool.and_true]
      exact Fml.sg_conj fun _ => rfl)
    (by
      rintro v ⟨h₁, h₂, h₃⟩
      refine D.sound (v (.inl 0)) (v (.inl 1)) (v (.inr none)) (fun j => v (.inr (some j)))
        ((Fml.holds_conj _).1 h₁) ?_ ?_
      · convert (D.C.holds_map _ _).1 h₂ using 1; funext i; fin_cases i <;> rfl
      · convert (D.E.holds_map _ _).1 h₃ using 1; funext o; cases o <;> rfl)

/-- The iterated logarithm is nondecreasing up to a certain error. The variables are `x`, `u`, `z`,
`v` and `u'`. -/
def factMono : Fact :=
  .ofImp (α := Fin 5) (.and (D.L.map ![0, 1]) (.and (D.L.map ![2, 3]) (.and (D.L'.map ![3, 4])
      (.le (.add (.var 1) (.num D.s)) (.var 4))))) (.le (.var 0) (.var 2))
    (by simp [Fml.sg, Fml.sg_map, D.sgL, D.sgL']) rfl
    (by
      rintro v ⟨h₁, h₂, h₃, h₄⟩
      refine D.mono (v 0) (v 1) (v 2) (v 3) (v 4) ?_ ?_ ?_ h₄
      · convert (D.L.holds_map _ _).1 h₁ using 1; funext i; fin_cases i <;> rfl
      · convert (D.L.holds_map _ _).1 h₂ using 1; funext i; fin_cases i <;> rfl
      · convert (D.L'.holds_map _ _).1 h₃ using 1; funext i; fin_cases i <;> rfl)

/-- The true sentence that is used for the overspill. -/
def fact : Fact := D.factTotal.and (D.factSound.and D.factMono)

variable {M : Type u} [PAMinus M]

/-- Formulas that are true for standard elements in `ℕ` are true in `M`. -/
theorem _root_.P0025.Fml.holds_natCast {α : Type} {φ : Fml α} (hφ : φ.sg true) {v : α → ℕ}
    (h : φ.Holds v) : φ.Holds fun i => ((v i : ℕ) : M) :=
  (φ.holds_comp_of_sg (f := Nat.castRingHom M) Nat.strictMono_cast v).1 hφ h

/-- **Overspill.** Suppose that the equation `Q(k, y) = 0` has a solution in `ℕ` for every natural
number `k`, and that the sentence `D.fact` is true in the nonstandard model `M`. Then the equation
has a solution in `M` for some nonstandard `k`. -/
theorem exists_nonstandard (hQ : ∀ k, ∃ y : Fin r → ℕ, evalAt Q k y = 0) (h : D.fact.Holds M)
    {x : M} (hx : ∀ n : ℕ, (n : M) < x) :
    ∃ k : M, (∀ n : ℕ, (n : M) < k) ∧ ∃ y : Fin r → M, D.E.Holds (push k y) := by
  obtain ⟨h₁, h'⟩ := Fact.holds_and.1 h
  obtain ⟨h₂, h₃⟩ := Fact.holds_and.1 h'
  have h₁ := (Fact.holds_ofImp _ _ _).1 h₁
  have h₂ := (Fact.holds_ofFalse _ _).1 h₂
  have h₃ := (Fact.holds_ofImp _ _ _).1 h₃
  obtain ⟨w, _, hL, hkm, hk, hy, hE, hC⟩ := (Fml.holds_exFin _ _ _ _).1
    (h₁ (fun _ => x) (hx D.X).le)
  have hy := (Fml.holds_conj _).1 hy
  have hL := (D.L.holds_map _ _).1 hL
  have hE := (D.E.holds_map _ _).1 hE
  -- the number `m = w 0` is nonstandard
  have hm : ∀ n : ℕ, (n : M) < w 0 := by
    by_contra! hn
    obtain ⟨n, hn⟩ := hn
    obtain ⟨u, _, hu⟩ := exists_natCast_of_le hn
    obtain ⟨z, v, u', hzv, hvu, huu⟩ := D.large u
    refine (hx z).not_ge (h₃ ![x, w 0, z, v, u'] ⟨(D.L.holds_map _ _).2 ?_,
      (D.L.holds_map _ _).2 ?_, (D.L'.holds_map _ _).2 ?_, ?_⟩)
    · convert hL using 1; funext i; fin_cases i <;> rfl
    · convert Fml.holds_natCast (M := M) D.sgL hzv using 1; funext i; fin_cases i <;> rfl
    · convert Fml.holds_natCast (M := M) D.sgL' hvu using 1; funext i; fin_cases i <;> rfl
    · change w 0 + (D.s : M) ≤ (u' : M)
      rw [← hu]
      exact_mod_cast huu
  refine ⟨w 1, fun n => not_le.1 fun hn => ?_, fun j => w j.succ.succ.succ, ?_⟩
  · obtain ⟨k, _, hk'⟩ := exists_natCast_of_le hn
    rcases hC with hC | hC
    · exact (hm k).ne (hk'.trans hC)
    · obtain ⟨y, hy'⟩ := hQ (k + 1)
      have hE' := Fml.holds_natCast (M := M) D.sgE ((D.E_iff (k + 1) y).2 hy')
      have hC := (D.C.holds_map _ _).1 hC
      refine h₂ (Sum.elim ![x, w 0] (push (w 2) fun j => (y j : M)))
        ⟨(Fml.holds_conj _).2 fun j => (hm (y j)).le, (D.C.holds_map _ _).2 ?_,
          (D.E.holds_map _ _).2 ?_⟩
      · convert hC using 1; funext i; fin_cases i <;> rfl
      · have h2 : w 2 = ((k + 1 : ℕ) : M) := by rw [Nat.cast_succ, hk']; exact hk
        convert hE' using 1
        funext o
        cases o with
        | none => exact h2
        | some j => rfl
  · convert hE using 1; funext o; cases o <;> rfl

end Data

end Over

end P0025
