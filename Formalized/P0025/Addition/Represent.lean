module

public import Formalized.P0025.Addition.Expr
public import Formalized.P0025.Addition.Presburger
import Formalized.P0025.Addition.Clauses
import Formalized.P0025.Tennenbaum.Main

/-!
# P0025: computable sets of clauses in a nonstandard model

Let `J` be a model of `PA⁻`, and let `K` be a nonstandard element of `J`. Every computable relation
between natural numbers is given in `J` by a bounded formula with the parameter `K`
(`P0025.exists_fml_of_computablePred`). We apply this to a computable set `Q` of clauses. The
relation `P0025.ClauseFml.Good` between an element `N` and a tuple `z` of elements of `J` says that
every clause in `Q` with a number up to `N` has a member that is false for `z`. It is given by a
bounded formula (`P0025.ClauseFml.isExpr_good`), and it has the intended meaning if `N` is a
standard number (`P0025.ClauseFml.good_natCast`).
-/

@[expose] public section

universe u

namespace P0025

open Question

/-! ### Computable relations -/

/-- A computable relation between standard numbers is given by a bounded formula with a nonstandard
parameter. -/
theorem exists_fml_of_computablePred {n : ℕ} {S : (Fin n → ℕ) → Prop} (hS : ComputablePred S) :
    ∃ ω : Fml (Option (Fin n)), ∀ (M : Type u) [PAMinus M] (K : M), (∀ k : ℕ, (k : M) < K) →
      ∀ v : Fin n → ℕ, ω.Holds (push K fun i => (v i : M)) ↔ S v := by
  obtain ⟨δ₁, -, h₁⟩ := exists_fml_of_rePred (S := {v | S v}) hS.to_re
  obtain ⟨δ₀, -, h₀⟩ := exists_fml_of_rePred (S := {v | S v}ᶜ) hS.not.to_re
  refine ⟨.bex (.var none) (.and (δ₁.map (Option.map some)) (.ball (.var none)
    (.not (δ₀.map fun o => o.elim none (some ∘ some ∘ some))))), fun M _ K hK v => ?_⟩
  have key (δ : Fml (Option (Fin n))) (w : ℕ) :
      δ.Holds (push (w : M) fun i => (v i : M)) ↔ δ.Holds (push w v) := by
    rw [← Fml.holds_comp_iff (isInitial_natCast M)]
    refine iff_of_eq (congrArg δ.Holds (funext fun o => ?_))
    cases o <;> rfl
  have h : (Fml.bex (.var none) (.and (δ₁.map (Option.map some)) (.ball (.var none)
      (.not (δ₀.map fun o : Option (Fin n) => o.elim none (some ∘ some ∘ some)))))).Holds
        (push K fun i => (v i : M)) ↔ ∃ w ≤ K, δ₁.Holds (push w fun i => (v i : M)) ∧
          ∀ w' ≤ w, ¬ δ₀.Holds (push w' fun i => (v i : M)) := by
    refine exists_congr fun w => and_congr Iff.rfl (and_congr ?_ (forall_congr' fun w' =>
      imp_congr Iff.rfl (not_congr ?_)))
    · rw [Fml.holds_map]
      refine iff_of_eq (congrArg δ₁.Holds (funext fun o => ?_))
      cases o <;> rfl
    · rw [Fml.holds_map]
      refine iff_of_eq (congrArg δ₀.Holds (funext fun o => ?_))
      cases o <;> rfl
  rw [h]
  constructor
  · rintro ⟨w, _, hw, hw'⟩
    by_contra hn
    obtain ⟨w₀, hw₀⟩ := (h₀ v).1 hn
    have hlt : w < w₀ := by
      by_contra! hle
      exact hw' _ hle ((key δ₀ w₀).2 hw₀)
    obtain ⟨w, _, rfl⟩ := exists_natCast_of_le hlt.le
    exact hn ((h₁ v).2 ⟨w, (key δ₁ w).1 hw⟩)
  · intro hv
    obtain ⟨w, hw⟩ := (h₁ v).1 hv
    refine ⟨w, (hK w).le, (key δ₁ w).2 hw, fun w' hw' h' => ?_⟩
    obtain ⟨w', _, rfl⟩ := exists_natCast_of_le hw'
    exact (h₀ v).2 ⟨w', (key δ₀ w').1 h'⟩ hv

/-! ### Tuples of coefficients -/

section Tuple

variable {J : Type u} [PAMinus J] {k : ℕ}

/-- The first entry of a tuple of coefficients. -/
def head (v : Fin (3 + (k + k)) → J) : J := v (Fin.castAdd _ 0)

/-- The first linear expression that belongs to a tuple of coefficients. -/
def lhs (v : Fin (3 + (k + k)) → J) (z : Fin k → J) : J :=
  v (Fin.castAdd _ 1) + ∑ i, v (Fin.natAdd 3 (Fin.castAdd k i)) * z i

/-- The second linear expression that belongs to a tuple of coefficients. -/
def rhs (v : Fin (3 + (k + k)) → J) (z : Fin k → J) : J :=
  v (Fin.castAdd _ 2) + ∑ i, v (Fin.natAdd 3 (Fin.natAdd k i)) * z i

/-- The truth of the inequality or congruence whose coefficients are given by a tuple. -/
def LitJ (v : Fin (3 + (k + k)) → J) (z : Fin k → J) : Prop :=
  (head v = 0 ∧ lhs v z ≤ rhs v z) ∨ (¬ head v = 0 ∧ ∃ w ≤ lhs v z + rhs v z,
    lhs v z + head v * w = rhs v z ∨ rhs v z + head v * w = lhs v z)

/-- The tuple of the coefficients of an inequality or congruence. -/
def vecOf (a : Lit k) : Fin (3 + (k + k)) → ℕ :=
  Fin.append ![a.1, a.2.1.1, a.2.2.1] (Fin.append a.2.1.2 a.2.2.2)

/-- The inequality or congruence that belongs to a tuple of standard coefficients. -/
def litOf (v : Fin (3 + (k + k)) → ℕ) : Lit k :=
  (v (Fin.castAdd _ 0), (v (Fin.castAdd _ 1), fun i => v (Fin.natAdd 3 (Fin.castAdd k i))),
    (v (Fin.castAdd _ 2), fun i => v (Fin.natAdd 3 (Fin.natAdd k i))))

theorem litOf_vecOf (a : Lit k) : litOf (vecOf a) = a := by
  simp only [litOf, vecOf, Fin.append_left, Fin.append_right]
  rfl

theorem litJ_natCast (v : Fin (3 + (k + k)) → ℕ) (z : Fin k → J) :
    LitJ (fun i => (v i : J)) z ↔ (litOf v).Holds z := by
  have h₁ : lhs (fun i => (v i : J)) z = (litOf v).2.1.val z := rfl
  have h₂ : rhs (fun i => (v i : J)) z = (litOf v).2.2.val z := rfl
  have h₃ : head (fun i => (v i : J)) = ((litOf v).1 : J) := rfl
  rw [LitJ, Lit.Holds, h₁, h₂, h₃, Nat.cast_eq_zero]
  refine or_congr Iff.rfl (and_congr_right fun h => ⟨fun ⟨w, _, hw⟩ => ⟨w, hw⟩, fun ⟨w, hw⟩ =>
    ⟨w, ?_, hw⟩⟩)
  have h₄ : w ≤ ((litOf v).1 : J) * w :=
    le_mul_of_one_le_left' (Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 h))
  rcases hw with hw | hw
  · exact h₄.trans ((hw ▸ le_add_self : _ ≤ (litOf v).2.2.val z).trans le_add_self)
  · exact h₄.trans ((hw ▸ le_add_self : _ ≤ (litOf v).2.1.val z).trans le_self_add)

variable {α : Type} {v : Fin (3 + (k + k)) → (α → J) → J} {z : Fin k → (α → J) → J}

theorem isTrm_lhs (hv : ∀ i, IsTrm (v i)) (hz : ∀ i, IsTrm (z i)) :
    IsTrm fun w => lhs (fun i => v i w) fun i => z i w :=
  (hv _).add (IsTrm.sum fun i => (hv _).mul (hz i))

theorem isTrm_rhs (hv : ∀ i, IsTrm (v i)) (hz : ∀ i, IsTrm (z i)) :
    IsTrm fun w => rhs (fun i => v i w) fun i => z i w :=
  (hv _).add (IsTrm.sum fun i => (hv _).mul (hz i))

theorem isExpr_litJ (hv : ∀ i, IsTrm (v i)) (hz : ∀ i, IsTrm (z i)) :
    IsExpr fun w => LitJ (fun i => v i w) fun i => z i w := by
  have h₀ : IsTrm fun w => head fun i => v i w := hv _
  have h₁ := isTrm_lhs hv hz
  have h₂ := isTrm_rhs hv hz
  refine ((IsExpr.eq h₀ IsTrm.zero).and (IsExpr.le h₁ h₂)).or
    ((IsExpr.eq h₀ IsTrm.zero).not.and ?_)
  exact IsExpr.bex (h₁.add h₂) ((IsExpr.eq ((h₁.weaken).add (h₀.weaken.mul (IsTrm.var _)))
    h₂.weaken).or (IsExpr.eq ((h₂.weaken).add (h₀.weaken.mul (IsTrm.var _))) h₁.weaken))

end Tuple

/-! ### Computable sets of clauses -/

section Clause

variable {k : ℕ}

/-- The clause with the number `e`, together with the number of a formula. The members of the clause
are given by tuples of coefficients. -/
def clauseOf (k e : ℕ) : ℕ × List (Fin (3 + (k + k)) → ℕ) :=
  (@Encodable.decode _ Primcodable.toEncodable e.unpair.1).getD default

/-- The clause with the number `e` belongs to `Q`, and its coefficients are at most `e`. -/
def InSet (Q : ℕ × List (Lit k) → Prop) (e : ℕ) : Prop :=
  Q ((clauseOf k e).1, (clauseOf k e).2.map litOf) ∧ ∀ v ∈ (clauseOf k e).2, ∀ i, v i ≤ e

theorem exists_inSet {Q : ℕ × List (Lit k) → Prop} {c : ℕ × List (Lit k)} (hc : Q c) :
    ∃ e, InSet Q e ∧ (clauseOf k e).2.map litOf = c.2 := by
  let l : List (Fin (3 + (k + k)) → ℕ) := c.2.map vecOf
  let B : ℕ := (l.map fun v => ∑ i, v i).sum
  have hl : l.map litOf = c.2 := by
    rw [List.map_map]
    exact (List.map_congr_left fun a _ => litOf_vecOf a).trans (List.map_id _)
  let r : ℕ := @Encodable.encode _ Primcodable.toEncodable (c.1, l)
  have h : clauseOf k (Nat.pair r B) = (c.1, l) := by
    rw [clauseOf, Nat.unpair_pair]
    exact congrArg (fun o => Option.getD o default)
      (@Encodable.encodek _ Primcodable.toEncodable (c.1, l))
  refine ⟨Nat.pair r B, ⟨?_, fun v hv i => ?_⟩, ?_⟩
  · rw [h]
    exact (congrArg Q (show ((c.1, l).1, (c.1, l).2.map litOf) = c from Prod.ext rfl hl)).mpr hc
  · rw [h] at hv
    calc v i ≤ ∑ i, v i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      _ ≤ B := List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hv)
      _ ≤ _ := Nat.right_le_pair _ _
  · rw [h]
    exact hl

/-- Bounded formulas for a computable set `Q` of clauses. The first formula says that a clause
belongs to `Q`, and the second formula says that a tuple of coefficients belongs to a clause. -/
structure ClauseFml (Q : ℕ × List (Lit k) → Prop) where
  /-- The clause belongs to `Q`. -/
  fml₁ : Fml (Option (Fin 1))
  /-- The tuple belongs to the clause. -/
  fml₂ : Fml (Option (Fin (3 + (k + k) + 1)))
  holds₁ : ∀ (M : Type u) [PAMinus M] (K : M), (∀ k : ℕ, (k : M) < K) → ∀ v : Fin 1 → ℕ,
    fml₁.Holds (push K fun i => (v i : M)) ↔ InSet Q (v 0)
  holds₂ : ∀ (M : Type u) [PAMinus M] (K : M), (∀ k : ℕ, (k : M) < K) →
    ∀ v : Fin (3 + (k + k) + 1) → ℕ,
      fml₂.Holds (push K fun i => (v i : M)) ↔ Fin.tail v ∈ (clauseOf k (v 0)).2

theorem primrec_clauseOf : Primrec (clauseOf k) :=
  Primrec.option_getD.comp (Primrec.decode.comp (Primrec.fst.comp Primrec.unpair))
    (Primrec.const default)

/-- A selection of entries of a tuple. -/
theorem primrec_select {n n' : ℕ} (e : Fin n' → Fin n) :
    Primrec fun (v : Fin n → ℕ) (i : Fin n') => v (e i) :=
  Primrec.fin_curry.2 (Primrec.fin_app.comp Primrec.fst
    ((Primrec.dom_finite e).comp Primrec.snd)).to₂

theorem primrec_litOf : Primrec (litOf (k := k)) := by
  have h (i : Fin (3 + (k + k))) : Primrec fun v : Fin (3 + (k + k)) → ℕ => v i :=
    Primrec.fin_app.comp Primrec.id (Primrec.const i)
  exact (h _).pair (((h _).pair (primrec_select _)).pair ((h _).pair (primrec_select _)))

theorem nonempty_clauseFml {Q : ℕ × List (Lit k) → Prop} (hQ : ComputablePred Q) :
    Nonempty (ClauseFml.{u} Q) := by
  have h₀ {n : ℕ} (i : Fin n) : Primrec fun v : Fin n → ℕ => v i :=
    Primrec.fin_app.comp Primrec.id (Primrec.const i)
  have h₁ {n : ℕ} (i : Fin n) : Primrec fun v : Fin n → ℕ => clauseOf k (v i) :=
    primrec_clauseOf.comp (h₀ i)
  have hS₁ : ComputablePred fun v : Fin 1 → ℕ => InSet Q (v 0) := by
    have h₂ : Primrec fun v : Fin 1 → ℕ =>
        ((clauseOf k (v 0)).1, (clauseOf k (v 0)).2.map litOf) :=
      (Primrec.fst.comp (h₁ 0)).pair (Primrec.list_map (Primrec.snd.comp (h₁ 0))
        (primrec_litOf.comp Primrec.snd).to₂)
    have h₃ : PrimrecRel fun (v : Fin (3 + (k + k)) → ℕ) (e : ℕ) =>
        ∀ i ∈ List.finRange (3 + (k + k)), v i ≤ e := by
      have h₄ : PrimrecRel fun (i : Fin (3 + (k + k))) (q : (Fin (3 + (k + k)) → ℕ) × ℕ) =>
          q.1 i ≤ q.2 :=
        Primrec.nat_le.comp (Primrec.fin_app.comp (Primrec.fst.comp Primrec.snd) Primrec.fst)
          (Primrec.snd.comp Primrec.snd)
      exact h₄.forall_mem_list.comp (Primrec.const _) Primrec.id
    have h₅ : ComputablePred fun v : Fin 1 → ℕ =>
        ∀ w ∈ (clauseOf k (v 0)).2, ∀ i ∈ List.finRange (3 + (k + k)), w i ≤ v 0 :=
      (h₃.forall_mem_list.comp (Primrec.snd.comp (h₁ 0)) (h₀ 0)).computablePred
    refine (computablePred_and (computablePred_comp' hQ h₂.to_comp) h₅).of_eq fun v => ?_
    exact and_congr Iff.rfl ⟨fun h w hw i => h w hw i (List.mem_finRange i),
      fun h w hw i _ => h w hw i⟩
  have hS₂ : ComputablePred fun v : Fin (3 + (k + k) + 1) → ℕ =>
      Fin.tail v ∈ (clauseOf k (v 0)).2 := by
    have h₂ : PrimrecRel fun (w v : Fin (3 + (k + k)) → ℕ) => w = v := Primrec.eq
    refine ((h₂.exists_mem_list.comp (Primrec.snd.comp (h₁ 0))
      (primrec_select Fin.succ)).of_eq fun v => ?_).computablePred
    exact ⟨fun ⟨w, hw, h⟩ => (show w = Fin.tail v from h) ▸ hw, fun h => ⟨_, h, rfl⟩⟩
  obtain ⟨φ₁, hφ₁⟩ := exists_fml_of_computablePred hS₁
  obtain ⟨φ₂, hφ₂⟩ := exists_fml_of_computablePred hS₂
  exact ⟨φ₁, φ₂, hφ₁, hφ₂⟩

namespace ClauseFml

variable {Q : ℕ × List (Lit k) → Prop} (C : ClauseFml.{u} Q) {J : Type u} [PAMinus J]

/-- Every clause in `Q` with a number up to `N` has a member that is false for `z`. -/
def Good (K N : J) (z : Fin k → J) : Prop :=
  ∀ e ≤ N, C.fml₁.Holds (push K ![e]) → ∃ v : Fin (3 + (k + k)) → J, (∀ i, v i ≤ e) ∧
    C.fml₂.Holds (push K (Fin.cons e v)) ∧ ¬ LitJ v z

variable {C}

theorem Good.mono {K N N' : J} {z : Fin k → J} (h : C.Good K N z) (hN : N' ≤ N) :
    C.Good K N' z := fun e he => h e (he.trans hN)

/-- The relation has the intended meaning for standard numbers. -/
theorem good_natCast {K : J} (hK : ∀ k : ℕ, (k : J) < K) (N : ℕ) (z : Fin k → J) :
    C.Good K (N : J) z ↔
      ∀ e ≤ N, InSet Q e → ∃ v ∈ (clauseOf k e).2, ¬ (litOf v).Holds z := by
  have h₁ (e : ℕ) : C.fml₁.Holds (push K ![(e : J)]) ↔ InSet Q e := by
    refine Iff.trans (iff_of_eq (congrArg (fun w => C.fml₁.Holds (push K w)) (funext fun i => ?_)))
      (C.holds₁ J K hK ![e])
    fin_cases i
    rfl
  have h₂ (e : ℕ) (v : Fin (3 + (k + k)) → ℕ) :
      C.fml₂.Holds (push K (Fin.cons (e : J) fun i => (v i : J))) ↔ v ∈ (clauseOf k e).2 := by
    refine Iff.trans (iff_of_eq (congrArg (fun w => C.fml₂.Holds (push K w)) (funext fun i => ?_)))
      (C.holds₂ J K hK (Fin.cons e v))
    refine Fin.cases ?_ (fun i => ?_) i <;> rfl
  constructor
  · intro h e he hQ
    obtain ⟨v, hv, h₃, h₄⟩ := h e (Nat.cast_le.2 he) ((h₁ e).2 hQ)
    choose v' _ hv' using fun i => exists_natCast_of_le (hv i)
    obtain rfl : (fun i => (v' i : J)) = v := funext hv'
    exact ⟨v', (h₂ e v').1 h₃, fun h₅ => h₄ ((litJ_natCast v' z).2 h₅)⟩
  · intro h e he hQ
    obtain ⟨e, he', rfl⟩ := exists_natCast_of_le he
    have hQ := (h₁ e).1 hQ
    obtain ⟨v, hv, h₃⟩ := h e he' hQ
    exact ⟨fun i => (v i : J), fun i => Nat.cast_le.2 (hQ.2 v hv i), (h₂ e v).2 hv,
      fun h₄ => h₃ ((litJ_natCast v z).1 h₄)⟩

/-- If the relation is true for all standard numbers, then every clause in `Q` has a member that is
false. -/
theorem exists_of_good {K : J} (hK : ∀ k : ℕ, (k : J) < K) {z : Fin k → J}
    (h : ∀ N : ℕ, C.Good K (N : J) z) {c : ℕ × List (Lit k)} (hc : Q c) :
    ∃ a ∈ c.2, ¬ a.Holds z := by
  obtain ⟨e, he, he'⟩ := exists_inSet hc
  obtain ⟨v, hv, h'⟩ := (good_natCast hK e z).1 (h e) e le_rfl he
  exact ⟨litOf v, he' ▸ List.mem_map_of_mem hv, h'⟩

/-- The relation is given by a bounded formula. -/
theorem isExpr_good {α : Type} (κ : α) {N : (α → J) → J} {z : Fin k → (α → J) → J} (hN : IsTrm N)
    (hz : ∀ i, IsTrm (z i)) : IsExpr fun w => C.Good (w κ) (N w) fun i => z i w := by
  have holds {β γ : Type} (φ : Fml β) (G : β → γ) :
      IsExpr fun w : γ → J => φ.Holds fun o => w (G o) := ⟨φ.map G, fun w => φ.holds_map G w⟩
  refine IsExpr.ball hN (IsExpr.imp ?_ (IsExpr.bexFin (IsTrm.var _) (IsExpr.and ?_ ?_)))
  · refine (congrArg IsExpr (funext fun w => congrArg C.fml₁.Holds (funext fun o => ?_))).mp
      (holds C.fml₁ fun o => o.elim (some κ) fun _ => none)
    cases o with
    | none => rfl
    | some i => fin_cases i; rfl
  · refine (congrArg IsExpr (funext fun w => congrArg C.fml₂.Holds (funext fun o => ?_))).mp
      (holds C.fml₂ fun o => o.elim (Sum.inl (some κ)) (Fin.cons (.inl none) .inr :
        Fin (3 + (k + k) + 1) → Option α ⊕ Fin (3 + (k + k))))
    cases o with
    | none => rfl
    | some i => refine Fin.cases ?_ (fun i => ?_) i <;> rfl
  · refine (isExpr_litJ (v := fun i (w : Option α ⊕ Fin (3 + (k + k)) → J) => w (.inr i))
      (fun i => IsTrm.var _) fun i => ?_).not
    exact ((hz i).weaken).rename Sum.inl

end ClauseFml

end Clause

end P0025
