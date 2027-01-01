module

public import Formalized.P0032.Segments

/-!
# P0031: preliminaries

This file corresponds to Section 2 of the paper. Let `M` be a model of Peano arithmetic. Finite
tuples of elements are replaced by single elements, with the pairing function `⟪x, y⟫`.

* `P0031.exists_nonstandard_forall`: Lemma 2.1 of the paper (overspill for a recursive list of
  formulas).
* `P0031.SameType a b`: the elements `a` and `b` satisfy the same formulas without parameters.
* `P0031.SameType.exists_aut`: Fact 2.2 of the paper. In a countable recursively saturated model two
  elements of the same type are conjugate under an automorphism.
* `P0031.exists_defFun_of_forall_aut`: Lemma 2.3 of the paper. If all automorphisms that fix `a`
  also fix `x`, then `x = f a` for a function `f` that is definable without parameters.
* `P0031.apply_eq_of_eq_add`: one half of Lemma 2.4 of the paper. An automorphism does not move an
  element upwards by a standard distance.
* `P0031.recPred_of_succ`: a sequence of relations that is defined by recursion is recursive.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0031

variable {M : Type} [ORingStructure M] {n l : ℕ}

/-! ### Recursive sequences of relations -/

/-- **Recursion.** Let `F` be an operation on relations that maps recursive sequences of relations
to recursive sequences. This is true if `F` is given by an explicit formula. Suppose that the
sequence `P` is recursive, that `Q 0` is definable, and that `Q (k + 1) = F (P k) (Q k)` for all
`k`. Then the sequence `Q` is recursive, too. -/
theorem recPred_of_succ {P : ℕ → (Fin n → M) → Prop} (hP : RecPred P)
    (F : ((Fin n → M) → Prop) → ((Fin l → M) → Prop) → (Fin l → M) → Prop)
    (hF : ∀ (P' : ℕ → (Fin n → M) → Prop) (Q' : ℕ → (Fin l → M) → Prop), RecPred P' →
      RecPred Q' → RecPred fun i ↦ F (P' i) (Q' i))
    {Q : ℕ → (Fin l → M) → Prop} (h0 : DefPred (Q 0)) (hs : ∀ k, Q (k + 1) = F (P k) (Q k)) :
    RecPred Q := by
  obtain ⟨φ, hφ, hφP⟩ := hP
  obtain ⟨θ, hθ⟩ := h0
  -- the operation `F` on the level of formulas
  obtain ⟨χ, hχ, hχF⟩ := hF (fun i v ↦ M ⊧/v (nthFormula n i.unpair.1))
    (fun i v ↦ M ⊧/v (nthFormula l i.unpair.2))
    (RecPred.reindex (RecPred.nthFormula fun j ↦ .proj j) (α := fun i ↦ i.unpair.1)
      (Computable.fst.comp Computable.unpair))
    (RecPred.reindex (RecPred.nthFormula fun j ↦ .proj j) (α := fun i ↦ i.unpair.2)
      (Computable.snd.comp Computable.unpair))
  let ψ (k : ℕ) : ArithmeticSemisentence l := Nat.rec θ
    (fun k σ ↦ χ (Nat.pair (Encodable.encode (φ k)) (Encodable.encode σ))) k
  refine ⟨ψ, Computable.nat_rec .id (.const θ) (hχ.comp ((Primrec₂.natPair.to_comp).comp
    (Computable.encode.comp (hφ.comp (Computable.fst.comp .snd)))
      (Computable.encode.comp (Computable.snd.comp .snd)))).to₂, fun k ↦ ?_⟩
  induction k with
  | zero => exact hθ
  | succ k ih =>
    intro v
    change M ⊧/v (χ (Nat.pair (Encodable.encode (φ k)) (Encodable.encode (ψ k)))) ↔ _
    rw [hχF, hs]
    simp only [Nat.unpair_pair, nthFormula_encode]
    rw [show (fun v ↦ M ⊧/v (φ k)) = P k from funext fun v ↦ propext (hφP k v),
      show (fun v ↦ M ⊧/v (ψ k)) = Q k from funext fun v ↦ propext (ih v)]

/-- The conjunction of the relations with the numbers `0, …, m - 1`. -/
theorem recPred_ball_lt {P : ℕ → (Fin n → M) → Prop} (hP : RecPred P) :
    RecPred fun m v ↦ ∀ m' < m, P m' v := by
  refine recPred_of_succ hP (fun P Q v ↦ Q v ∧ P v) (fun P' Q' hP' hQ' ↦ hQ'.and hP')
    ⟨⊤, fun v ↦ by simp⟩ fun k ↦ ?_
  funext v
  exact propext ⟨fun h ↦ ⟨fun m' hm' ↦ h m' (hm'.trans (Nat.lt_succ_self k)),
    h k (Nat.lt_succ_self k)⟩, fun h m' hm' ↦ (Nat.lt_succ_iff_lt_or_eq.mp hm').elim (h.1 m')
      fun h' ↦ h' ▸ h.2⟩

/-- A proposition without variables is definable. -/
theorem defPred_const (c : Prop) : DefPred fun _ : Fin n → M ↦ c := by
  by_cases h : c
  · exact ⟨⊤, fun v ↦ by simp [h]⟩
  · exact ⟨⊥, fun v ↦ by simp [h]⟩

section PA

variable [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

@[definable_rule]
theorem recPred_seq {F : ℕ → (Fin n → M) → M} (hF : RecFun F) :
    RecPred fun m v ↦ Seq (F m v) :=
  .app₁ (P := fun x ↦ Seq x) hF (by show_definable)

/-- **Lemma 2.1 of the paper** (overspill). Let `ψ₀, ψ₁, …` be a recursive list of formulas such
that `ψⱼ(n)` is true for all natural numbers `j ≤ n`, and let `μ` be nonstandard. Then there is a
nonstandard `ν ≤ μ` such that `ψⱼ(n)` is true for all natural numbers `j` and all elements `n` of
`M` with `j ≤ n ≤ ν`. -/
theorem exists_nonstandard_forall (hM : RecursivelySaturated ℒₒᵣ M)
    {ψ : ℕ → (Fin (n + 1) → M) → Prop} (hψ : RecPred ψ) (p : Fin n → M) {μ : M}
    (hμ : IsNonstandardElement μ) (h : ∀ j m : ℕ, j ≤ m → ψ j ((m : M) :> p)) :
    ∃ ν ≤ μ, IsNonstandardElement ν ∧ ∀ j : ℕ, ∀ m ≤ ν, (j : M) ≤ m → ψ j (m :> p) := by
  obtain ⟨ν, hν⟩ := exists_forall_of_recPred hM (P := fun j (v : Fin (n + 2) → M) ↦
      (j : M) < v 0 ∧ v 0 ≤ v 1 ∧ ∀ m ≤ v 0, (j : M) ≤ m → ψ j (m :> fun i ↦ v i.succ.succ))
    (by show_definable [hψ.comp]) (μ :> p) fun m ↦ by
      refine ⟨((m + 1 : ℕ) : M), fun j hj ↦ ⟨?_, (hμ (m + 1)).le, fun x hx hjx ↦ ?_⟩⟩
      · change (j : M) < ((m + 1 : ℕ) : M)
        exact_mod_cast Nat.lt_succ_of_le hj
      · obtain ⟨x, rfl⟩ := eq_nat_of_le_nat hx
        exact h j x (by exact_mod_cast hjx)
  exact ⟨ν, (hν 0).2.1, fun j ↦ (hν j).1, fun j m hm hj ↦ (hν j).2.2 m hm hj⟩

/-! ### Elements of the same type -/

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
/-- The elements `a` and `b` have the same **type**: they satisfy the same formulas without
parameters. For pairs we use the codes: `(a, b)` and `(a', b')` have the same type if and only if
`⟪a, b⟫` and `⟪a', b'⟫` have the same type. -/
def SameType (a b : M) : Prop := ∀ φ : ArithmeticSemisentence 1, M ⊧/![a] φ ↔ M ⊧/![b] φ

namespace SameType

variable {a b c : M}

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
@[refl]
theorem refl (a : M) : SameType a a := fun _ ↦ Iff.rfl

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
@[symm]
theorem symm (h : SameType a b) : SameType b a := fun φ ↦ (h φ).symm

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
@[trans]
theorem trans (h : SameType a b) (h' : SameType b c) : SameType a c := fun φ ↦ (h φ).trans (h' φ)

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
/-- Elements of the same type satisfy the same definable properties. -/
theorem pred (h : SameType a b) {P : (Fin 1 → M) → Prop} (hP : DefPred P) : P ![a] ↔ P ![b] := by
  obtain ⟨φ, hφ⟩ := hP
  rw [← hφ, ← hφ]
  exact h φ

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
/-- Definable functions map elements of the same type to elements of the same type. -/
theorem map (h : SameType a b) {f : M → M} (hf : DefFun fun v : Fin 1 → M ↦ f (v 0)) :
    SameType (f a) (f b) := fun φ ↦
  h.pred (P := fun v ↦ M ⊧/![f (v 0)] φ) (by show_definable [hf.app₁])

/-- An automorphism maps every element to an element of the same type. -/
theorem of_aut {g : Equiv.Perm M} (hg : g ∈ aut M) (a : M) : SameType a (g a) := fun φ ↦ by
  have h := eval_aut hg φ ![a]
  rw [show g ∘ ![a] = ![g a] from funext fun i ↦ by fin_cases i; rfl] at h
  exact h.symm

variable [Countable M] (hM : RecursivelySaturated ℒₒᵣ M)

include hM

/-- **Fact 2.2 of the paper.** In a countable recursively saturated model two elements of the same
type are conjugate under an automorphism. -/
theorem exists_aut (h : SameType a b) : ∃ g ∈ aut M, g a = b := by
  obtain ⟨g, hg, hgab⟩ := exists_stab_of_sameOver_expSegment (d := 0) hM (u := a) (u' := b)
    fun φ i ⟨k, hk⟩ ↦ by
      obtain ⟨l, hl⟩ := P0032.exists_natCast_iterate_exp (M := M) k 0
      rw [Nat.cast_zero] at hl
      obtain ⟨i, rfl⟩ := eq_nat_of_le_nat (hk.trans hl.le)
      exact h.pred (P := fun v ↦ M ⊧/![v 0, (i : M)] φ) (by show_definable)
  exact ⟨g, hg.1, hgab⟩

/-- Two pairs of the same type are conjugate under an automorphism. -/
theorem exists_aut_pair {a' b' : M} (h : SameType ⟪a, b⟫ ⟪a', b'⟫) :
    ∃ g ∈ aut M, g a = a' ∧ g b = b' := by
  obtain ⟨g, hg, h⟩ := h.exists_aut hM
  rw [aut_pair hg] at h
  exact ⟨g, hg, pair_ext_iff.mp h⟩

end SameType

/-- **Lemma 2.3 of the paper.** If every automorphism that fixes `a` also fixes `x`, then `x` is
definable from `a`. -/
theorem exists_defFun_of_forall_aut [Countable M] (hM : RecursivelySaturated ℒₒᵣ M) {a x : M}
    (h : ∀ g ∈ aut M, g a = a → g x = x) :
    ∃ f : M → M, (DefFun fun v : Fin 1 → M ↦ f (v 0)) ∧ f a = x := by
  by_contra hcon
  push Not at hcon
  -- the truth values of the formulas for `x`
  obtain ⟨T, hT⟩ : ∃ T : ℕ → Prop, ∀ m, T m ↔ M ⊧/![⟪a, x⟫] (nthFormula 1 m) :=
    ⟨_, fun _ ↦ Iff.rfl⟩
  -- some element `y ≠ x` has the same type as `x` over `a`
  obtain ⟨y, hy⟩ := exists_forall_of_recPred hM (P := fun m (v : Fin 3 → M) ↦ v 0 ≠ v 2 ∧
      (M ⊧/![⟪v 1, v 0⟫] (nthFormula 1 m) ↔ M ⊧/![⟪v 1, v 2⟫] (nthFormula 1 m)))
    (by show_definable) ![a, x] fun m ↦ by
      obtain ⟨f, hf, hf'⟩ := exists_least (P := fun v : Fin 2 → M ↦ ∀ m' : Fin (m + 1),
        (M ⊧/![⟪v 1, v 0⟫] (nthFormula 1 m') ↔ T m'))
          (by show_definable [fun k ↦ defPred_const (M := M) (n := 2) (T k)])
      by_contra hno
      push Not at hno
      -- otherwise `x` would be the least element that satisfies finitely many formulas
      refine hcon (fun z ↦ f ![z]) (by show_definable [hf.comp]) ?_
      by_contra hne
      obtain ⟨m', hm', h₂⟩ := hno (f ![a])
      have h₃ := (hf' ![a] ⟨x, fun m' ↦ (hT m').symm⟩).1 ⟨m', Nat.lt_succ_of_le hm'⟩
      have h₄ : M ⊧/![⟪a, f ![a]⟫] (nthFormula 1 m') ↔ M ⊧/![⟪a, x⟫] (nthFormula 1 m') :=
        h₃.trans (hT m')
      have h₅ := h₂ hne
      change M ⊧/![⟪a, f ![a]⟫] (nthFormula 1 m') ∧ ¬M ⊧/![⟪a, x⟫] (nthFormula 1 m') ∨
        ¬M ⊧/![⟪a, f ![a]⟫] (nthFormula 1 m') ∧ M ⊧/![⟪a, x⟫] (nthFormula 1 m') at h₅
      tauto
  have h₁ : SameType ⟪a, y⟫ ⟪a, x⟫ := fun φ ↦ by
    have := (hy (Encodable.encode φ)).2
    rwa [nthFormula_encode] at this
  obtain ⟨g, hg, hga, hgy⟩ := h₁.exists_aut_pair hM
  exact (hy 0).1 (g.injective (hgy.trans (h g hg hga).symm))

/-- One half of **Lemma 2.4 of the paper**: an automorphism does not move an element upwards by a
standard distance. The complete lemma is `P0031.apply_eq_of_le_add` in `Formalized.P0031.Cuts`. -/
theorem apply_eq_of_eq_add {g : Equiv.Perm M} (hg : g ∈ aut M) {y : M} {n : ℕ}
    (h : g y = y + n) : g y = y := by
  -- the remainder modulo `n + 1`
  have hm : (0 : M) < ((n + 1 : ℕ) : M) := by exact_mod_cast Nat.succ_pos n
  obtain ⟨r, hr⟩ := eq_nat_of_lt_nat (mod_lt y hm)
  have hnm : (n : M) < ((n + 1 : ℕ) : M) := by exact_mod_cast Nat.lt_succ_self n
  set m : M := ((n + 1 : ℕ) : M)
  have hy : m * (y / m) + r = y := by
    rw [← hr]
    exact div_add_mod y m
  have h₁ := congrArg g hy
  rw [hg.1, hg.2, aut_natCast hg, aut_natCast hg, h] at h₁
  have h₂ : m * g (y / m) = m * (y / m) + n := by
    refine add_right_cancel (b := (r : M)) (h₁.trans ?_)
    conv_lhs => rw [← hy]
    abel
  have h₃ : g (y / m) = y / m := by
    refine le_antisymm (le_iff_lt_succ.mpr (lt_of_mul_lt_mul_left ?_ hm.le)) ?_
    · rw [h₂, mul_add, mul_one]
      exact add_lt_add_right hnm _
    · refine le_of_mul_le_mul_left ?_ hm
      rw [h₂]
      exact le_self_add
  rw [← hy, hg.1, hg.2, aut_natCast hg, aut_natCast hg, h₃]

end PA

end P0031
