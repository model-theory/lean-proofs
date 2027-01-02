module

public import Formalized.P0025.Dichotomy.Defs
import TauCeti.Computability.RecursiveIn

/-!
# P0025: structures whose elements have computable codes

Let `M` be an infinite structure, and suppose that every element of `M` has a code, which is a
natural number, possibly more than one. Suppose that a set `B` computes whether two numbers are
codes of the same element, and that it computes the operations and the order in terms of the codes.
Then there is a bijection between `M` and `ℕ` such that the operations and the order are computable
from `B` in terms of this bijection (`P0025.exists_computableFrom`). For the proof we number the
smallest codes of the elements in increasing order.
-/

@[expose] public section

namespace P0025

open Question

section Numbering

variable {M : Type} {O : Set (ℕ →. ℕ)} {q : ℕ → M}

/-- **The numbering.** Let `q` be a function from `ℕ` onto the infinite set `M` such that
`q a = q b` is decidable with the oracles `O`. Then there is a bijection `e` between `M` and `ℕ`
such that the function `e ∘ q` is computable, and such that a code of the element with the number
`k` can be computed from `k`. -/
theorem exists_numbering [Infinite M] (hq : Function.Surjective q) [DecidableEq M]
    (heq : ComputableIn₂ O fun a b : ℕ => decide (q a = q b)) :
    ∃ (e : M ≃ ℕ) (r : ℕ → ℕ), ComputableIn O r ∧ (∀ k, q (r k) = e.symm k) ∧
      ComputableIn O fun a => e (q a) := by
  -- the smallest code of an element
  have hex (a : ℕ) : ∃ b, q a = q b := ⟨a, rfl⟩
  let l : ℕ → ℕ := fun a => Nat.find (hex a)
  have hl : ComputableIn O l := ComputableIn.find heq hex
  have hql (a : ℕ) : q (l a) = q a := (Nat.find_spec (hex a)).symm
  have hle {a b : ℕ} (h : q a = q b) : l a ≤ b := Nat.find_min' (hex a) h
  have hll {a b : ℕ} (h : q a = q b) : l a = l b :=
    le_antisymm (hle (h.trans (hql b).symm)) (hle (h.symm.trans (hql a).symm))
  have hidem (a : ℕ) : l (l a) = l a := hll (hql a)
  -- there are arbitrarily large smallest codes
  have hinf (n : ℕ) : ∃ b, n < b ∧ l b = b := by
    by_contra! h
    refine Set.infinite_univ (α := M) ((Set.finite_Iic n).image q |>.subset fun x _ => ?_)
    obtain ⟨a, rfl⟩ := hq x
    exact ⟨l a, not_lt.1 fun h' => h _ h' (hidem a), hql a⟩
  -- the smallest codes in increasing order
  let r : ℕ → ℕ := fun k => Nat.rec (motive := fun _ => ℕ) 0 (fun _ b => Nat.find (hinf b)) k
  have hr0 : r 0 = 0 := rfl
  have hrs (k : ℕ) : r (k + 1) = Nat.find (hinf (r k)) := rfl
  have hr1 (k : ℕ) : r k < r (k + 1) := (Nat.find_spec (hinf (r k))).1
  have hmono : StrictMono r := strictMono_nat_of_lt_succ hr1
  have hrl (k : ℕ) : l (r k) = r k := by
    cases k with
    | zero => exact Nat.le_zero.1 (hle rfl)
    | succ k => exact (Nat.find_spec (hinf (r k))).2
  have hrange (a : ℕ) : ∃ k, r k = l a := by
    by_contra! h
    have h₁ (k : ℕ) : r k < l a := by
      induction k with
      | zero => exact lt_of_le_of_ne (Nat.zero_le _) (h 0)
      | succ k ih =>
        exact lt_of_le_of_ne (Nat.find_min' (hinf (r k)) ⟨ih, hidem a⟩) (h (k + 1))
    exact (hmono.le_apply (x := l a)).not_gt (h₁ (l a))
  have hbij : Function.Bijective fun k => q (r k) := by
    refine ⟨fun i j h => hmono.injective ?_, fun x => ?_⟩
    · have h₁ : l (r i) = l (r j) := hll h
      rwa [hrl, hrl] at h₁
    · obtain ⟨a, rfl⟩ := hq x
      obtain ⟨k, hk⟩ := hrange a
      exact ⟨k, (congrArg q hk).trans (hql a)⟩
  have hr : ComputableIn O r := by
    have h₁ : ComputableIn₂ O fun b c : ℕ => decide (b < c ∧ l c = c) := by
      have h₂ : PrimrecPred fun p : (ℕ × ℕ) × ℕ => p.1.1 < p.1.2 ∧ p.2 = p.1.2 :=
        (Primrec.nat_lt.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)).and
          (Primrec.eq.comp Primrec.snd (Primrec.snd.comp Primrec.fst))
      exact h₂.decide.computableIn.comp
        (Primrec.id.computableIn.pair (hl.comp Primrec.snd.computableIn))
    exact ComputableIn.nat_rec (h := fun _ p => Nat.find (hinf p.2)) Primrec.id.computableIn
      (Primrec.const 0).computableIn ((ComputableIn.find h₁ hinf).comp
        (Primrec.snd.comp Primrec.snd).computableIn)
  let e : M ≃ ℕ := (Equiv.ofBijective _ hbij).symm
  refine ⟨e, r, hr, fun k => rfl, ?_⟩
  have h₁ : (fun a => e (q a)) = fun a => Nat.find (hrange a) := by
    funext a
    refine e.symm.injective ?_
    rw [e.symm_apply_apply]
    change q a = q (r _)
    rw [Nat.find_spec (hrange a), hql]
  rw [h₁]
  refine ComputableIn.find (P := fun a k => r k = l a) ?_ hrange
  exact (Primrec.eq (α := ℕ)).decide.computableIn.comp
    ((hr.comp Primrec.snd.computableIn).pair (hl.comp Primrec.fst.computableIn))

end Numbering

open Classical in
/-- **Structures with computable codes.** Let `q` be a function from `ℕ` onto the infinite structure
`M` such that equality, the operations and the order of `M` are computable from `B` in terms of
codes. Then the operations and the order are computable from `B` in terms of some bijection between
`M` and `ℕ`. -/
theorem exists_computableFrom {M : Type} [lang.Structure M] [Infinite M] {B : Set ℕ} {q : ℕ → M}
    (hq : Function.Surjective q)
    (heq : ComputableIn₂ (oracle B) fun a b : ℕ => decide (q a = q b))
    (hsucc : ∃ F : ℕ → ℕ, ComputableIn (oracle B) F ∧ ∀ a, q (F a) = opSucc (q a))
    (hadd : ∃ F : ℕ → ℕ → ℕ, ComputableIn₂ (oracle B) F ∧ ∀ a b, q (F a b) = q a +ₘ q b)
    (hmul : ∃ F : ℕ → ℕ → ℕ, ComputableIn₂ (oracle B) F ∧ ∀ a b, q (F a b) = q a ·ₘ q b)
    (hlt : ComputableIn₂ (oracle B) fun a b : ℕ => decide (q a <ₘ q b)) :
    ∃ e : M ≃ ℕ, ComputableFrom e B := by
  obtain ⟨e, r, hr, hqr, he⟩ := exists_numbering hq heq
  have hrr : ComputableIn (oracle B) fun p : ℕ × ℕ => (r p.1, r p.2) :=
    (hr.comp Primrec.fst.computableIn).pair (hr.comp Primrec.snd.computableIn)
  have key {f : M → M → M} {F : ℕ → ℕ → ℕ} (hF : ComputableIn₂ (oracle B) F)
      (hf : ∀ a b, q (F a b) = f (q a) (q b)) :
      ComputableIn₂ (oracle B) fun m n : ℕ => e (f (e.symm m) (e.symm n)) := by
    have h₁ : ComputableIn (oracle B) fun p : ℕ × ℕ => e (q (F (r p.1) (r p.2))) :=
      he.comp ((show ComputableIn (oracle B) fun p : ℕ × ℕ => F p.1 p.2 from hF).comp hrr)
    simp only [hf, hqr] at h₁
    exact h₁
  obtain ⟨S, hS, hS'⟩ := hsucc
  obtain ⟨A, hA, hA'⟩ := hadd
  obtain ⟨P, hP, hP'⟩ := hmul
  refine ⟨e, ?_, key hA hA', key hP hP', ?_⟩
  · have h₁ : ComputableIn (oracle B) fun k => e (q (S (r k))) := he.comp (hS.comp hr)
    simp only [hS', hqr] at h₁
    exact h₁
  · have h₁ : ComputableIn (oracle B) fun p : ℕ × ℕ => decide (q (r p.1) <ₘ q (r p.2)) :=
      (show ComputableIn (oracle B) fun p : ℕ × ℕ => decide (q p.1 <ₘ q p.2) from hlt).comp hrr
    have h₂ : Primrec fun b : Bool => (if b = true then 1 else 0 : ℕ) := Primrec.dom_finite _
    have h₃ := h₂.computableIn.comp h₁
    simp only [hqr, decide_eq_true_eq] at h₃
    refine (congrArg (ComputableIn (oracle B)) (funext fun p : ℕ × ℕ => ?_)).mp h₃
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]

end P0025
