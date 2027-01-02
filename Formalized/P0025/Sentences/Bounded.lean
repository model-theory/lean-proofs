module

public import Formalized.P0025.BDioph
public import Formalized.P0025.Sentences.Fact
import Formalized.P0025.Exp

/-!
# P0025: bounded Diophantine relations and bounded existential formulas

A relation on `ℕ` is bounded Diophantine (`P0025.BDioph`) if and only if it is defined by a bounded
existential formula.

* `P0025.exists_fml_of_bdioph`: every bounded Diophantine relation is defined by such a formula.
* `P0025.bdioph_of_fml`: the relation that is defined by such a formula is bounded Diophantine.
* `P0025.Fml.exFin`: a block of `m` quantifiers `∃ x ≤ t`.
-/

@[expose] public section

universe u

namespace P0025

open Finset

/-! ### Blocks of quantifiers -/

/-- The formula `∃ w₀ ≤ t … ∃ wₘ₋₁ ≤ t, φ`. -/
def Fml.exFin : ∀ (m : ℕ) {α : Type}, Trm α → Fml (α ⊕ Fin m) → Fml α
  | 0, _, _, φ => φ.map (Sum.elim id Fin.elim0)
  | m + 1, _, t, φ => .bex t (Fml.exFin m (t.map some)
      (φ.map (Sum.elim (fun a => .inl (some a)) (Fin.cases (.inl none) .inr))))

theorem Fml.sg_exFin : ∀ (m : ℕ) {α : Type} (t : Trm α) (φ : Fml (α ⊕ Fin m)),
    (Fml.exFin m t φ).sg true = φ.sg true
  | 0, _, _, φ => φ.sg_map _ _
  | m + 1, _, t, φ => by
    simp [Fml.exFin, Fml.sg, Fml.sg_exFin m, Fml.sg_map]

theorem Fml.holds_exFin {M : Type u} [PAMinus M] : ∀ (m : ℕ) {α : Type} (t : Trm α)
    (φ : Fml (α ⊕ Fin m)) (v : α → M), (Fml.exFin m t φ).Holds v ↔
      ∃ w : Fin m → M, (∀ i, w i ≤ t.val v) ∧ φ.Holds (Sum.elim v w)
  | 0, _, t, φ, v => by
    rw [Fml.exFin, Fml.holds_map]
    have h (w : Fin 0 → M) : v ∘ Sum.elim id Fin.elim0 = Sum.elim v w := by
      funext i; rcases i with i | i <;> [rfl; exact i.elim0]
    exact ⟨fun hφ => ⟨Fin.elim0, fun i => i.elim0, h _ ▸ hφ⟩, fun ⟨w, _, hφ⟩ => h w ▸ hφ⟩
  | m + 1, _, t, φ, v => by
    simp only [Fml.exFin, Fml.Holds, Fml.holds_exFin m, Fml.holds_map, Trm.val_map]
    have h (x : M) (w : Fin m → M) : Sum.elim (push x v) w ∘
        Sum.elim (fun a => .inl (some a)) (Fin.cases (.inl none) .inr) =
          Sum.elim v (Fin.cons x w : Fin (m + 1) → M) := by
      funext i
      rcases i with i | i
      · rfl
      · refine Fin.cases ?_ (fun i => ?_) i <;> rfl
    constructor
    · rintro ⟨x, hx, w, hw, hφ⟩
      exact ⟨Fin.cons x w, Fin.cases hx hw, h x w ▸ hφ⟩
    · rintro ⟨w, hw, hφ⟩
      refine ⟨w 0, hw 0, Fin.tail w, fun i => hw i.succ, ?_⟩
      rw [h, Fin.cons_self_tail]
      exact hφ

/-! ### Polynomials and terms -/

/-- Every polynomial with integer coefficients is the difference of two terms. -/
theorem exists_trm {α : Type} (p : Poly α) : ∃ s t : Trm α, ∀ v : α → ℕ,
    p v = ((s.val v : ℕ) : ℤ) - ((t.val v : ℕ) : ℤ) := by
  induction p using Poly.induction with
  | H1 i => exact ⟨.var i, .zero, fun v => by simp [Trm.val]⟩
  | H2 n =>
    refine ⟨.num n.toNat, .num (-n).toNat, fun v => ?_⟩
    simp only [Trm.val, Poly.const_apply, Nat.cast_id]
    omega
  | H3 f g hf hg =>
    obtain ⟨s, t, h⟩ := hf
    obtain ⟨s', t', h'⟩ := hg
    refine ⟨.add s t', .add t s', fun v => ?_⟩
    change f v - g v = _
    simp only [Trm.val, h, h']
    push_cast
    ring
  | H4 f g hf hg =>
    obtain ⟨s, t, h⟩ := hf
    obtain ⟨s', t', h'⟩ := hg
    refine ⟨.add (.mul s s') (.mul t t'), .add (.mul s t') (.mul t s'), fun v => ?_⟩
    change f v * g v = _
    simp only [Trm.val, h, h']
    push_cast
    ring

/-- A polynomial function is given by a polynomial. -/
theorem exists_mvPolynomial {α : Type} (p : Poly α) : ∃ P : MvPolynomial α ℤ, ∀ v : α → ℕ,
    MvPolynomial.eval (fun i => (v i : ℤ)) P = p v := by
  induction p using Poly.induction with
  | H1 i => exact ⟨.X i, fun v => by simp⟩
  | H2 n => exact ⟨.C n, fun v => by simp⟩
  | H3 f g hf hg =>
    obtain ⟨P, hP⟩ := hf
    obtain ⟨Q, hQ⟩ := hg
    exact ⟨P - Q, fun v => by rw [map_sub, hP, hQ]; rfl⟩
  | H4 f g hf hg =>
    obtain ⟨P, hP⟩ := hf
    obtain ⟨Q, hQ⟩ := hg
    exact ⟨P * Q, fun v => by rw [map_mul, hP, hQ]; rfl⟩

theorem isPoly_trm {α : Type} (t : Trm α) : IsPoly fun v : α → ℕ => ((t.val v : ℕ) : ℤ) := by
  induction t with
  | var k => exact .proj k
  | zero => exact .const 0
  | one => exact .const 1
  | num n => exact .const n
  | add s t hs ht => simpa only [Trm.val, Nat.cast_add] using isPoly_add hs ht
  | mul s t hs ht => simpa only [Trm.val, Nat.cast_mul] using hs.mul ht

/-- The bound for the witnesses of a bounded Diophantine relation is a term. -/
theorem exists_trm_polyBound {α : Type} [Fintype α] (N d : ℕ) : ∃ t : Trm α, ∀ v : α → ℕ,
    t.val v = polyBound N d v := by
  classical
  have h₁ (s : Finset α) : ∃ t : Trm α, ∀ v : α → ℕ, t.val v = ∑ i ∈ s, v i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨.zero, fun v => rfl⟩
    | insert a s ha ih =>
      obtain ⟨t, ht⟩ := ih
      exact ⟨.add (.var a) t, fun v => by simp [Trm.val, ht, ha]⟩
  obtain ⟨t, ht⟩ := h₁ univ
  have h₂ (d : ℕ) : ∃ t : Trm α, ∀ v : α → ℕ, t.val v = (1 + ∑ i, v i) ^ d := by
    induction d with
    | zero => exact ⟨.one, fun v => rfl⟩
    | succ d ih =>
      obtain ⟨t', ht'⟩ := ih
      exact ⟨.mul t' (.add .one t), fun v => by simp [Trm.val, ht, ht', pow_succ]⟩
  obtain ⟨t', ht'⟩ := h₂ d
  exact ⟨.mul (.num N) t', fun v => by simp [Trm.val, ht', polyBound]⟩

/-! ### The two notions agree -/

/-- Every bounded Diophantine relation is defined by a bounded existential formula. -/
theorem exists_fml_of_bdioph {α : Type} [Fintype α] {S : Set (α → ℕ)} (h : BDioph S) :
    ∃ φ : Fml α, φ.sg true ∧ ∀ v, φ.Holds v ↔ v ∈ S := by
  obtain ⟨β, _, p, N, d, h₁, h₂⟩ := h
  obtain ⟨s, t, hst⟩ := exists_trm p
  obtain ⟨B, hB⟩ := exists_trm_polyBound (α := α) N d
  let e := Fintype.equivFin β
  let σ : α ⊕ β → α ⊕ Fin (Fintype.card β) := Sum.map id e
  have key (v : α → ℕ) (w : Fin (Fintype.card β) → ℕ) :
      Sum.elim v w ∘ σ = Sum.elim v (w ∘ e) := by
    funext i; rcases i with i | i <;> rfl
  have hp (v : α → ℕ) (w : β → ℕ) :
      p (Sum.elim v w) = 0 ↔ s.val (Sum.elim v w) = t.val (Sum.elim v w) := by
    rw [hst, sub_eq_zero, Nat.cast_inj]
  refine ⟨.exFin _ B (.eq (s.map σ) (t.map σ)), by rw [Fml.sg_exFin]; rfl, fun v => ?_⟩
  rw [Fml.holds_exFin]
  simp only [Fml.Holds, Trm.val_map, key, hB, ← hp]
  constructor
  · rintro ⟨w, _, hw⟩
    exact h₁ v _ hw
  · intro hv
    obtain ⟨w, hw, hw'⟩ := h₂ v hv
    refine ⟨w ∘ e.symm, fun i => hw _, ?_⟩
    rwa [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]

/-- The relation on `ℕ` that is defined by a bounded existential formula is bounded Diophantine. -/
theorem bdioph_of_fml_aux {α : Type} (φ : Fml α) : ∀ [Fintype α],
    (φ.sg true → BDioph {v : α → ℕ | φ.Holds v}) ∧
      (φ.sg false → BDioph {v : α → ℕ | ¬ φ.Holds v}) := by
  have hex {α : Type} [Fintype α] (t : Trm α) {R : (Option α → ℕ) → Prop}
      (hR : BDioph {w | R w}) : BDioph {v : α → ℕ | ∃ x ≤ t.val v, R (push x v)} := by
    refine (BDioph.exists_le (β := Unit) (R := fun v w => R (push (w ()) v)) ?_
      ⟨_, isPoly_trm t⟩).congr fun v => ?_
    · refine (hR.reindex fun o : Option α => o.elim (Sum.inr ()) Sum.inl).congr fun u => ?_
      refine iff_of_eq (congrArg R (funext fun o => ?_))
      cases o <;> rfl
    · constructor
      · rintro ⟨w, hw, h⟩
        exact ⟨w (), Int.ofNat_le.1 (hw ()), h⟩
      · rintro ⟨x, hx, h⟩
        exact ⟨fun _ => x, fun _ => Int.ofNat_le.2 hx, h⟩
  induction φ with
  | eq s t =>
    exact ⟨fun _ => bdioph_nat_eq (isPoly_trm s) (isPoly_trm t),
      fun _ => bdioph_nat_ne (isPoly_trm s) (isPoly_trm t)⟩
  | le s t =>
    exact ⟨fun _ => bdioph_nat_le (isPoly_trm s) (isPoly_trm t),
      fun _ => (bdioph_nat_lt (isPoly_trm t) (isPoly_trm s)).congr fun v =>
        (not_le (a := s.val v) (b := t.val v)).symm⟩
  | lt s t =>
    exact ⟨fun _ => bdioph_nat_lt (isPoly_trm s) (isPoly_trm t),
      fun _ => (bdioph_nat_le (isPoly_trm t) (isPoly_trm s)).congr fun v =>
        (not_lt (a := s.val v) (b := t.val v)).symm⟩
  | not φ h => exact ⟨fun hs => h.2 hs, fun hs => (h.1 hs).congr fun v => not_not.symm⟩
  | and φ ψ h h' =>
    intro _
    simp only [Fml.sg, Bool.and_eq_true]
    exact ⟨fun hs => (h.1 hs.1).and (h'.1 hs.2),
      fun hs => ((h.2 hs.1).or (h'.2 hs.2)).congr fun v => not_and_or.symm⟩
  | or φ ψ h h' =>
    intro _
    simp only [Fml.sg, Bool.and_eq_true]
    exact ⟨fun hs => (h.1 hs.1).or (h'.1 hs.2),
      fun hs => ((h.2 hs.1).and (h'.2 hs.2)).congr fun v => not_or.symm⟩
  | imp φ ψ h h' =>
    intro _
    simp only [Fml.sg, Bool.and_eq_true]
    exact ⟨fun hs => ((h.2 hs.1).or (h'.1 hs.2)).congr fun v => imp_iff_not_or.symm,
      fun hs => ((h.1 hs.1).and (h'.2 hs.2)).congr fun v => Classical.not_imp.symm⟩
  | bex t φ h =>
    intro _
    refine ⟨fun hs => hex t (h.1 (by simpa [Fml.sg] using hs)), fun hs => by simp [Fml.sg] at hs⟩
  | ball t φ h =>
    intro _
    refine ⟨fun hs => by simp [Fml.sg] at hs, fun hs =>
      (hex t (h.2 (by simpa [Fml.sg] using hs))).congr fun v => ?_⟩
    simp only [Set.mem_ofPred_eq, Fml.Holds]
    push Not
    rfl

theorem bdioph_of_fml {α : Type} [Fintype α] {φ : Fml α} (h : φ.sg true) :
    BDioph {v : α → ℕ | φ.Holds v} :=
  (bdioph_of_fml_aux φ).1 h

end P0025
