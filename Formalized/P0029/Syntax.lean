module

public import Formalized.Common.PeanoCoding

/-!
# P0029: formulas in the sense of a model

Let `M` be a model of Peano arithmetic. This file contains the syntax that we need in `M`: the
formulas of the relational language of arithmetic, with names for the elements of `M`, as elements
of `M`. The definitions of `Formalized.P0029.Defs` say the same with the notions of Mathlib.

* `P0029.exists_strong_rec`: recursion in `M` in which the value at `x` may depend on all values at
  smaller elements.
* `P0029.Form φ`: the element `φ` is a formula. This is a definable property, and there is an
  induction principle for it (`P0029.form_induction`).
* `P0029.sub i a φ`: the formula `φ` after the substitution of the name of `a` for the variable
  `vᵢ`. This is a definable function. The file proves the simplest properties, by induction in `M`:
  two substitutions for different variables commute, and after a substitution for `vᵢ` a second one
  for `vᵢ` changes nothing.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0029

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-! ### Recursion with the values at all smaller elements -/

/-- Recursion for definable functions with parameters, in which the value at `x` may depend on the
values at all smaller elements. The function `H` gets a sequence `s` with these values. -/
theorem exists_strong_rec {k : ℕ} {H : (Fin (k + 2) → M) → M} (hH : DefFun H) :
    ∃ G : (Fin (k + 1) → M) → M, DefFun G ∧ ∀ x p, ∃ s, (∀ y < x, znth s y = G (y :> p)) ∧
      G (x :> p) = H (s :> x :> p) := by
  -- the sequence of the values at all smaller elements
  obtain ⟨K, hK, hK0, hKs⟩ := exists_rec (F := fun v : Fin (k + 2) → M ↦ v 0 ⁀' H v)
    (by show_definable [hH]) (z := fun _ : Fin k → M ↦ ∅) (by
      simpa [emptyset_def] using DefFun.zero (M := M) (n := k))
  have hseq (x : M) (p : Fin k → M) : Seq (K (x :> p)) ∧ lh (K (x :> p)) = x := by
    refine DefPred.ind (P := fun v : Fin (k + 1) → M ↦ Seq (K v) ∧ lh (K v) = v 0)
      (by show_definable [hK]) p ?_ ?_ x
    · rw [hK0]
      exact ⟨seq_empty, by simp⟩
    · rintro x ⟨h₁, h₂⟩
      rw [hKs]
      exact ⟨h₁.seqCons _, (h₁.lh_seqCons _).trans (congrArg (· + 1) h₂)⟩
  let G (v : Fin (k + 1) → M) : M := H (K v :> v)
  have hG : DefFun G := hH.comp (F := fun v ↦ K v :> v) fun j ↦ by
    cases j using Fin.cases with
    | zero => simpa using hK
    | succ j => simpa using DefFun.proj j
  refine ⟨G, hG, fun x p ↦ ⟨K (x :> p), ?_, rfl⟩⟩
  refine DefPred.ind (P := fun v : Fin (k + 1) → M ↦ ∀ y < v 0, znth (K v) y =
    G (y :> fun i ↦ v i.succ)) (by show_definable [hK.comp, hG.comp]) p (by simp) ?_ x
  intro x ih y hy
  replace ih : ∀ y < x, znth (K (x :> p)) y = G (y :> p) := ih
  obtain ⟨h₁, h₂⟩ := hseq x p
  rw [hKs]
  change znth (K (x :> p) ⁀' G (x :> p)) y = G (y :> p)
  rcases (lt_succ_iff_le.mp hy).lt_or_eq with hy | rfl
  · rw [znth_seqCons_of_lt h₁ (h₂.symm ▸ hy), ih y hy]
  · have h₃ := znth_seqCons_lh (x := G (y :> p)) h₁
    rwa [h₂] at h₃

/-! ### Terms and formulas -/

namespace Code

/-- The variable `vᵢ`. -/
noncomputable def var (i : M) : M := ⟪0, i⟫

/-- The name of the element `a`. -/
noncomputable def name (a : M) : M := ⟪1, a⟫

/-- The atomic formula `s = t`. -/
noncomputable def eq (s t : M) : M := ⟪0, ⟪s, t⟫⟫

/-- The atomic formula `s + t = u`. -/
noncomputable def add (s t u : M) : M := ⟪1, ⟪s, ⟪t, u⟫⟫⟫

/-- The atomic formula `s · t = u`. -/
noncomputable def mul (s t u : M) : M := ⟪2, ⟪s, ⟪t, u⟫⟫⟫

/-- The formula `¬φ`. -/
noncomputable def neg (φ : M) : M := ⟪3, φ⟫

/-- The formula `φ ∨ ψ`. -/
noncomputable def or (φ ψ : M) : M := ⟪4, ⟪φ, ψ⟫⟫

/-- The formula `∃ vᵢ φ`. -/
noncomputable def ex (i φ : M) : M := ⟪5, ⟪i, φ⟫⟫

end Code

open Code

/-- The terms are the variables and the names. -/
def Term (t : M) : Prop := π₁ t = 0 ∨ π₁ t = 1

theorem term_var (i : M) : Term (var i) := .inl (by simp [var])

theorem term_name (a : M) : Term (name a) := .inr (by simp [name])

theorem term_iff {t : M} : Term t ↔ (∃ i, t = var i) ∨ ∃ a, t = name a := by
  constructor
  · rintro (h | h)
    · exact .inl ⟨π₂ t, by rw [var, ← h, pair_unpair]⟩
    · exact .inr ⟨π₂ t, by rw [name, ← h, pair_unpair]⟩
  · rintro (⟨i, rfl⟩ | ⟨a, rfl⟩)
    exacts [term_var i, term_name a]

/-- The definition of formulas: the formula `x` is built from smaller ones. The formulas below `x`
are the numbers `y` for which the sequence `s` has the value `1`. -/
def FormStep (s x : M) : Prop :=
  (π₁ x = 0 ∧ Term (π₁ (π₂ x)) ∧ Term (π₂ (π₂ x))) ∨
  ((π₁ x = 1 ∨ π₁ x = 2) ∧ Term (π₁ (π₂ x)) ∧ Term (π₁ (π₂ (π₂ x))) ∧ Term (π₂ (π₂ (π₂ x)))) ∨
  (π₁ x = 3 ∧ znth s (π₂ x) = 1) ∨
  (π₁ x = 4 ∧ znth s (π₁ (π₂ x)) = 1 ∧ znth s (π₂ (π₂ x)) = 1) ∨
  (π₁ x = 5 ∧ znth s (π₂ (π₂ x)) = 1)

variable (M) in
theorem exists_form : ∃ χ : (Fin 1 → M) → M, DefFun χ ∧ ∀ x p, ∃ s,
    (∀ y < x, znth s y = χ (y :> p)) ∧
      χ (x :> p) = (open Classical in if FormStep s x then 1 else 0) := by
  classical
  exact exists_strong_rec (H := fun v : Fin 2 → M ↦ if FormStep (v 0) (v 1) then 1 else 0)
    (by show_definable [FormStep, Term])

/-- The element `φ` is a **formula** in the sense of `M`, with names for elements of `M`. -/
def Form (φ : M) : Prop := (exists_form M).choose ![φ] = 1

theorem form_definable : DefPred fun v : Fin 1 → M ↦ Form (v 0) := by
  exact DefPred.eq ((exists_form M).choose_spec.1.comp (F := fun v : Fin 1 → M ↦ ![v 0])
    (by show_definable)) .one

theorem form_iff (x : M) : ∃ s, (∀ y < x, znth s y = 1 ↔ Form y) ∧ (Form x ↔ FormStep s x) := by
  obtain ⟨s, hs, hx⟩ := (exists_form M).choose_spec.2 x ![]
  refine ⟨s, fun y hy ↦ by rw [hs y hy]; rfl, ?_⟩
  rw [Form]
  refine (iff_of_eq (congrArg (· = 1) hx)).trans ?_
  split_ifs with h <;> simp [h]

theorem form_eq {s t : M} : Form (eq s t) ↔ Term s ∧ Term t := by
  obtain ⟨_, -, h⟩ := form_iff (eq s t)
  rw [h]
  simp [FormStep, eq]

theorem form_add {s t u : M} : Form (add s t u) ↔ Term s ∧ Term t ∧ Term u := by
  obtain ⟨_, -, h⟩ := form_iff (add s t u)
  rw [h]
  simp [FormStep, add]

theorem form_mul {s t u : M} : Form (mul s t u) ↔ Term s ∧ Term t ∧ Term u := by
  obtain ⟨_, -, h⟩ := form_iff (mul s t u)
  rw [h]
  simp [FormStep, mul]

theorem lt_pair_of_pos {k : M} (hk : 0 < k) (x : M) : x < ⟪k, x⟫ :=
  (le_pair_right 0 x).trans_lt (pair_lt_pair_left hk x)

theorem lt_neg (φ : M) : φ < neg φ := lt_pair_of_pos (k := 3) (by simp) φ

theorem lt_or (φ ψ : M) : φ < Code.or φ ψ ∧ ψ < Code.or φ ψ :=
  ⟨(le_pair_left φ ψ).trans_lt (lt_pair_of_pos (k := 4) (by simp) _),
    (le_pair_right φ ψ).trans_lt (lt_pair_of_pos (k := 4) (by simp) _)⟩

theorem lt_ex (i φ : M) : φ < ex i φ :=
  (le_pair_right i φ).trans_lt (lt_pair_of_pos (pos_iff_ne_zero.mpr (by simp)) _)

theorem form_neg {φ : M} : Form (neg φ) ↔ Form φ := by
  obtain ⟨_, hs, h⟩ := form_iff (neg φ)
  rw [h, ← hs φ (lt_neg φ)]
  simp [FormStep, neg]

theorem form_or {φ ψ : M} : Form (Code.or φ ψ) ↔ Form φ ∧ Form ψ := by
  obtain ⟨_, hs, h⟩ := form_iff (Code.or φ ψ)
  rw [h, ← hs φ (lt_or φ ψ).1, ← hs ψ (lt_or φ ψ).2]
  simp [FormStep, Code.or]

theorem form_ex {i φ : M} : Form (ex i φ) ↔ Form φ := by
  obtain ⟨_, hs, h⟩ := form_iff (ex i φ)
  rw [h, ← hs φ (lt_ex i φ)]
  simp [FormStep, ex]

/-- **Induction on formulas.** A property that is definable with parameters holds for all formulas
in the sense of `M`, if it holds for the atomic formulas and passes on to `¬φ`, `φ ∨ ψ` and
`∃ vᵢ φ`. -/
theorem form_induction {Q : M → Prop} (hQ : ℒₒᵣ-predicate Q)
    (heq : ∀ s t, Term s → Term t → Q (eq s t))
    (hadd : ∀ s t u, Term s → Term t → Term u → Q (add s t u))
    (hmul : ∀ s t u, Term s → Term t → Term u → Q (mul s t u))
    (hneg : ∀ φ, Form φ → Q φ → Q (neg φ))
    (hor : ∀ φ ψ, Form φ → Form ψ → Q φ → Q ψ → Q (Code.or φ ψ))
    (hex : ∀ i φ, Form φ → Q φ → Q (ex i φ)) : ∀ φ, Form φ → Q φ := by
  have hF : ℒₒᵣ-predicate (Form : M → Prop) := form_definable.predicate ![]
  refine isInductiveFamily_definable.strong_induction (P := fun φ ↦ Form φ → Q φ)
    (isInductiveFamily_definable.imp hF hQ) fun x ih hx ↦ ?_
  obtain ⟨s, hs, h⟩ := form_iff x
  have hx₁ : x = ⟪π₁ x, π₂ x⟫ := (pair_unpair x).symm
  have hx₂ : x = ⟪π₁ x, ⟪π₁ (π₂ x), π₂ (π₂ x)⟫⟫ := by simp
  have hx₃ : x = ⟪π₁ x, ⟪π₁ (π₂ x), ⟪π₁ (π₂ (π₂ x)), π₂ (π₂ (π₂ x))⟫⟫⟫ := by simp
  rcases h.mp hx with ⟨h₀, h₁, h₂⟩ | ⟨h₀ | h₀, h₁, h₂, h₃⟩ | ⟨h₀, h₁⟩ | ⟨h₀, h₁, h₂⟩ | ⟨h₀, h₁⟩
  · rw [hx₂, h₀]
    exact heq _ _ h₁ h₂
  · rw [hx₃, h₀]
    exact hadd _ _ _ h₁ h₂ h₃
  · rw [hx₃, h₀]
    exact hmul _ _ _ h₁ h₂ h₃
  · rw [h₀] at hx₁
    have hlt : π₂ x < x := (lt_neg _).trans_eq hx₁.symm
    have h₂ := (hs _ hlt).mp h₁
    exact hx₁ ▸ hneg _ h₂ (ih _ hlt h₂)
  · rw [h₀] at hx₂
    have hlt := lt_or (π₁ (π₂ x)) (π₂ (π₂ x))
    have hlt₁ : π₁ (π₂ x) < x := hlt.1.trans_eq hx₂.symm
    have hlt₂ : π₂ (π₂ x) < x := hlt.2.trans_eq hx₂.symm
    have h₃ := (hs _ hlt₁).mp h₁
    have h₄ := (hs _ hlt₂).mp h₂
    exact hx₂ ▸ hor _ _ h₃ h₄ (ih _ hlt₁ h₃) (ih _ hlt₂ h₄)
  · rw [h₀] at hx₂
    have hlt : π₂ (π₂ x) < x := (lt_ex (π₁ (π₂ x)) _).trans_eq hx₂.symm
    have h₂ := (hs _ hlt).mp h₁
    exact hx₂ ▸ hex _ _ h₂ (ih _ hlt h₂)

/-! ### Substitution -/

/-- The term `t` after the substitution of the name of `a` for the variable `vᵢ`. -/
noncomputable def tsub (i a t : M) : M := open Classical in if t = var i then name a else t

/-- The definition of the substitution: the value at `x`, if the sequence `s` consists of the values
at all smaller elements. -/
noncomputable def subStep (s x i a : M) : M :=
  open Classical in
  if π₁ x = 0 then eq (tsub i a (π₁ (π₂ x))) (tsub i a (π₂ (π₂ x)))
  else if π₁ x = 1 then
    add (tsub i a (π₁ (π₂ x))) (tsub i a (π₁ (π₂ (π₂ x)))) (tsub i a (π₂ (π₂ (π₂ x))))
  else if π₁ x = 2 then
    mul (tsub i a (π₁ (π₂ x))) (tsub i a (π₁ (π₂ (π₂ x)))) (tsub i a (π₂ (π₂ (π₂ x))))
  else if π₁ x = 3 then neg (znth s (π₂ x))
  else if π₁ x = 4 then Code.or (znth s (π₁ (π₂ x))) (znth s (π₂ (π₂ x)))
  else if π₁ x = 5 then
    if π₁ (π₂ x) = i then x else ex (π₁ (π₂ x)) (znth s (π₂ (π₂ x)))
  else x

variable (M) in
theorem exists_sub : ∃ σ : (Fin 3 → M) → M, DefFun σ ∧ ∀ x p, ∃ s,
    (∀ y < x, znth s y = σ (y :> p)) ∧ σ (x :> p) = subStep s x (p 0) (p 1) := by
  classical
  exact exists_strong_rec (H := fun v : Fin 4 → M ↦ subStep (v 0) (v 1) (v 2) (v 3))
    (by show_definable [subStep, tsub, eq, add, mul, neg, Code.or, ex, var, name])

/-- The element `φ` after the **substitution** of the name of `a` for the variable `vᵢ`. -/
noncomputable def sub (i a φ : M) : M := (exists_sub M).choose ![φ, i, a]

theorem sub_definable : DefFun fun v : Fin 3 → M ↦ sub (v 0) (v 1) (v 2) :=
  (exists_sub M).choose_spec.1.comp (F := fun v : Fin 3 → M ↦ ![v 2, v 0, v 1])
    (by show_definable)

@[definable_rule]
theorem defPred_form {n : ℕ} {F : (Fin n → M) → M} (hF : DefFun F) :
    DefPred fun v ↦ Form (F v) := form_definable.app₁ hF

@[definable_rule]
theorem defFun_sub {n : ℕ} {F G H : (Fin n → M) → M} (hF : DefFun F) (hG : DefFun G)
    (hH : DefFun H) : DefFun fun v ↦ sub (F v) (G v) (H v) :=
  sub_definable.comp (F := fun v ↦ ![F v, G v, H v]) (.vecCons hF (.vecCons hG (.vecCons hH
    .vecEmpty)))

theorem sub_step (i a x : M) : ∃ s, (∀ y < x, znth s y = sub i a y) ∧
    sub i a x = subStep s x i a :=
  (exists_sub M).choose_spec.2 x ![i, a]

variable {i a : M}

theorem sub_eq (s t : M) : sub i a (eq s t) = eq (tsub i a s) (tsub i a t) := by
  obtain ⟨_, -, h⟩ := sub_step i a (eq s t)
  simpa [subStep, eq] using h

theorem sub_add (s t u : M) :
    sub i a (add s t u) = add (tsub i a s) (tsub i a t) (tsub i a u) := by
  obtain ⟨_, -, h⟩ := sub_step i a (add s t u)
  simpa [subStep, add] using h

theorem sub_mul (s t u : M) :
    sub i a (mul s t u) = mul (tsub i a s) (tsub i a t) (tsub i a u) := by
  obtain ⟨_, -, h⟩ := sub_step i a (mul s t u)
  simpa [subStep, mul] using h

theorem sub_neg (φ : M) : sub i a (neg φ) = neg (sub i a φ) := by
  obtain ⟨_, hs, h⟩ := sub_step i a (neg φ)
  rw [h, ← hs φ (lt_neg φ)]
  simp [subStep, neg]

theorem sub_or (φ ψ : M) : sub i a (Code.or φ ψ) = Code.or (sub i a φ) (sub i a ψ) := by
  obtain ⟨_, hs, h⟩ := sub_step i a (Code.or φ ψ)
  rw [h, ← hs φ (lt_or φ ψ).1, ← hs ψ (lt_or φ ψ).2]
  simp [subStep, Code.or]

theorem sub_ex_self (φ : M) : sub i a (ex i φ) = ex i φ := by
  obtain ⟨_, -, h⟩ := sub_step i a (ex i φ)
  rw [h]
  simp [subStep, ex]

theorem sub_ex_of_ne {j : M} (hj : j ≠ i) (φ : M) : sub i a (ex j φ) = ex j (sub i a φ) := by
  obtain ⟨_, hs, h⟩ := sub_step i a (ex j φ)
  rw [h, ← hs φ (lt_ex j φ)]
  simp [subStep, ex, hj]

/-! ### Properties of substitution -/

theorem tsub_var (i a : M) : tsub i a (var i) = name a := ite_eq_left rfl

theorem tsub_of_ne {t : M} (ht : t ≠ var i) : tsub i a t = t := ite_eq_right ht

theorem var_ne_name (i a : M) : var i ≠ name a := by simp [var, name]

theorem tsub_name (b : M) : tsub i a (name b) = name b := tsub_of_ne (var_ne_name i b).symm

theorem term_tsub {t : M} (ht : Term t) : Term (tsub i a t) := by
  rw [tsub]
  split_ifs
  exacts [term_name a, ht]

theorem tsub_tsub (b t : M) : tsub i b (tsub i a t) = tsub i a t := by
  by_cases h : t = var i
  · rw [h, tsub_var, tsub_name]
  · rw [tsub_of_ne h, tsub_of_ne h]

theorem tsub_comm {j : M} (hij : i ≠ j) (b t : M) :
    tsub i a (tsub j b t) = tsub j b (tsub i a t) := by
  have h : var i ≠ var j := by simpa [var] using hij
  by_cases hi : t = var i
  · rw [hi, tsub_of_ne h, tsub_var, tsub_name]
  · by_cases hj : t = var j
    · rw [hj, tsub_var, tsub_name, tsub_of_ne h.symm, tsub_var]
    · rw [tsub_of_ne hj, tsub_of_ne hi, tsub_of_ne hj]

/-- A substitution maps formulas to formulas. -/
theorem form_sub (i a : M) : ∀ φ, Form φ → Form (sub i a φ) := by
  refine form_induction (DefPred.predicate (P := fun v : Fin 3 → M ↦ Form (sub (v 1) (v 2) (v 0)))
    (by show_definable) ![i, a]) (fun s t hs ht ↦ ?_) (fun s t u hs ht hu ↦ ?_)
      (fun s t u hs ht hu ↦ ?_) (fun φ _ h ↦ ?_) (fun φ ψ _ _ h h' ↦ ?_) fun j φ hφ h ↦ ?_
  · rw [sub_eq, form_eq]
    exact ⟨term_tsub hs, term_tsub ht⟩
  · rw [sub_add, form_add]
    exact ⟨term_tsub hs, term_tsub ht, term_tsub hu⟩
  · rw [sub_mul, form_mul]
    exact ⟨term_tsub hs, term_tsub ht, term_tsub hu⟩
  · rw [sub_neg, form_neg]
    exact h
  · rw [sub_or, form_or]
    exact ⟨h, h'⟩
  · by_cases hj : j = i
    · rw [hj, sub_ex_self, form_ex]
      exact hφ
    · rw [sub_ex_of_ne hj, form_ex]
      exact h

/-- After a substitution for the variable `vᵢ`, a second one for `vᵢ` changes nothing. -/
theorem sub_sub (i a b : M) : ∀ φ, Form φ → sub i b (sub i a φ) = sub i a φ := by
  refine form_induction (DefPred.predicate (P := fun v : Fin 4 → M ↦
    sub (v 1) (v 3) (sub (v 1) (v 2) (v 0)) = sub (v 1) (v 2) (v 0)) (by show_definable) ![i, a, b])
    (fun s t _ _ ↦ ?_) (fun s t u _ _ _ ↦ ?_) (fun s t u _ _ _ ↦ ?_) (fun φ _ h ↦ ?_)
      (fun φ ψ _ _ h h' ↦ ?_) fun j φ _ h ↦ ?_
  · simp only [sub_eq, tsub_tsub]
  · simp only [sub_add, tsub_tsub]
  · simp only [sub_mul, tsub_tsub]
  · exact (by rw [sub_neg, sub_neg, h] : sub i b (sub i a (neg φ)) = sub i a (neg φ))
  · exact (by rw [sub_or, sub_or, h, h'] :
      sub i b (sub i a (Code.or φ ψ)) = sub i a (Code.or φ ψ))
  · refine (?_ : sub i b (sub i a (ex j φ)) = sub i a (ex j φ))
    by_cases hj : j = i
    · rw [hj, sub_ex_self, sub_ex_self]
    · rw [sub_ex_of_ne hj, sub_ex_of_ne hj, h]

/-- Substitutions for different variables commute. -/
theorem sub_comm {i j : M} (hij : i ≠ j) (a b : M) :
    ∀ φ, Form φ → sub i a (sub j b φ) = sub j b (sub i a φ) := by
  refine form_induction (DefPred.predicate (P := fun v : Fin 5 → M ↦
    sub (v 1) (v 3) (sub (v 2) (v 4) (v 0)) = sub (v 2) (v 4) (sub (v 1) (v 3) (v 0)))
      (by show_definable) ![i, j, a, b]) (fun s t _ _ ↦ ?_) (fun s t u _ _ _ ↦ ?_)
        (fun s t u _ _ _ ↦ ?_) (fun φ _ h ↦ ?_) (fun φ ψ _ _ h h' ↦ ?_) fun k φ _ h ↦ ?_
  · refine (?_ : sub i a (sub j b (eq s t)) = sub j b (sub i a (eq s t)))
    simp only [sub_eq, tsub_comm hij]
  · refine (?_ : sub i a (sub j b (add s t u)) = sub j b (sub i a (add s t u)))
    simp only [sub_add, tsub_comm hij]
  · refine (?_ : sub i a (sub j b (mul s t u)) = sub j b (sub i a (mul s t u)))
    simp only [sub_mul, tsub_comm hij]
  · refine (?_ : sub i a (sub j b (neg φ)) = sub j b (sub i a (neg φ)))
    rw [sub_neg, sub_neg, sub_neg, sub_neg, show sub i a (sub j b φ) = _ from h]
  · refine (?_ : sub i a (sub j b (Code.or φ ψ)) = sub j b (sub i a (Code.or φ ψ)))
    rw [sub_or, sub_or, sub_or, sub_or, show sub i a (sub j b φ) = _ from h,
      show sub i a (sub j b ψ) = _ from h']
  · refine (?_ : sub i a (sub j b (ex k φ)) = sub j b (sub i a (ex k φ)))
    by_cases hi : k = i
    · rw [hi, sub_ex_self, sub_ex_of_ne hij, sub_ex_self]
    · by_cases hj : k = j
      · rw [hj, sub_ex_self, sub_ex_of_ne hij.symm, sub_ex_self]
      · rw [sub_ex_of_ne hj, sub_ex_of_ne hi, sub_ex_of_ne hi, sub_ex_of_ne hj,
          show sub i a (sub j b φ) = _ from h]

end P0029
