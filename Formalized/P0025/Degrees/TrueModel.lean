module

public import Formalized.P0025
public import Formalized.P0025.Degrees.Quotient
public import Formalized.P0025.Degrees.Ultrapower
import Formalized.P0025.Sentences.Fact
import Mathlib.Order.Filter.Ultrafilter.Basic
import TauCeti.Computability.RE
import TauCeti.Computability.RecursiveIn

/-!
# P0025: a model of `∀E₁(ℕ)` from an oracle of PA degree over the halting problem

Let `B` be of PA degree over the halting problem. We construct a nonstandard model of `∀E₁(ℕ)` with
the universe `ℕ` whose operations and order are computable from `B`
(`P0025.exists_model_of_isPADegreeOver`).

The model consists of the primitive recursive functions modulo an ultrafilter `𝒰`
(`P0025.PrimPower`). It is determined by the truth values `v(a, b)` of the statements
"`prim a n ≤ prim b n` for almost all `n`". For the choice of `𝒰` we consider the binary tree of all
finite sequences of truth values that are correct for some number `n` which is at least as large as
the length of the sequence. This tree is infinite, and it is computable from the halting problem. If
`v` is an infinite path, then there is a sequence `n₀, n₁, …` that tends to infinity such that every
truth value in `v` is correct for almost all numbers of the sequence, and so there is an ultrafilter
that gives the truth values `v`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Filter

namespace P0025

open Question

/-! ### `E₁` formulas of the language `{0, S, +, ·, <}` as bounded existential formulas -/

/-- A term of the language `{0, S, +, ·, <}` as a term in the sense of `P0025.Trm`. -/
def trmOfTerm {n : ℕ} : lang.Term (Empty ⊕ Fin n) → Trm (Fin n)
  | .var (.inl i) => i.elim
  | .var (.inr i) => .var i
  | .func Func.zero _ => .zero
  | .func Func.succ ts => .add (trmOfTerm (ts 0)) .one
  | .func Func.add ts => .add (trmOfTerm (ts 0)) (trmOfTerm (ts 1))
  | .func Func.mul ts => .mul (trmOfTerm (ts 0)) (trmOfTerm (ts 1))

theorem val_trmOfTerm {M : Type} [PAMinus M] {n : ℕ} (t : lang.Term (Empty ⊕ Fin n))
    (v : Empty → M) (xs : Fin n → M) :
    (trmOfTerm t).val xs = @Term.realize lang M (lstr M) _ (Sum.elim v xs) t := by
  let _ := lstr M
  induction t with
  | var i =>
    rcases i with i | i
    · exact i.elim
    · rfl
  | func f ts ih =>
    cases f with
    | zero => rfl
    | succ => exact congrArg (· + 1) (ih 0)
    | add => exact congrArg₂ (· + ·) (ih 0) (ih 1)
    | mul => exact congrArg₂ (· * ·) (ih 0) (ih 1)

theorem exists_fml_of_isQF {n : ℕ} {φ : lang.BoundedFormula Empty n} (h : φ.IsQF) :
    ∃ ψ : Fml (Fin n), ψ.qf ∧ ∀ (M : Type) [PAMinus M] (v : Empty → M) (xs : Fin n → M),
      @BoundedFormula.Realize lang M (lstr M) Empty n φ v xs ↔ ψ.Holds xs := by
  induction h with
  | falsum => exact ⟨.lt .zero .zero, rfl, fun M _ v xs => iff_of_false id (lt_irrefl _)⟩
  | of_isAtomic h =>
    cases h with
    | equal t₁ t₂ =>
      refine ⟨.eq (trmOfTerm t₁) (trmOfTerm t₂), rfl, fun M _ v xs => ?_⟩
      simp only [Fml.Holds, val_trmOfTerm _ v]
      rfl
    | rel R ts =>
      cases R with
      | lt =>
        refine ⟨.lt (trmOfTerm (ts 0)) (trmOfTerm (ts 1)), rfl, fun M _ v xs => ?_⟩
        simp only [Fml.Holds, val_trmOfTerm _ v]
        rfl
  | imp _ _ ih₁ ih₂ =>
    obtain ⟨ψ₁, h₁, h₁'⟩ := ih₁
    obtain ⟨ψ₂, h₂, h₂'⟩ := ih₂
    exact ⟨.imp ψ₁ ψ₂, by simp [Fml.qf, h₁, h₂], fun M _ v xs =>
      imp_congr (h₁' M v xs) (h₂' M v xs)⟩

/-- Every `E₁` formula of the language `{0, S, +, ·, <}` is equivalent to a bounded existential
formula in the sense of `P0025.Fml`. -/
theorem exists_fml_of_isE₁ {n : ℕ} {φ : lang.BoundedFormula Empty n} (h : Question.IsE₁ φ) :
    ∃ ψ : Fml (Fin n), ψ.sg true ∧ ∀ (M : Type) [PAMinus M] (v : Empty → M) (xs : Fin n → M),
      @BoundedFormula.Realize lang M (lstr M) Empty n φ v xs ↔ ψ.Holds xs := by
  induction h with
  | of_isQF h =>
    obtain ⟨ψ, h₁, h₂⟩ := exists_fml_of_isQF h
    exact ⟨ψ, ψ.sg_of_qf h₁ true, h₂⟩
  | @exLt n t φ _ ih =>
    obtain ⟨ψ, h₁, h₂⟩ := ih
    refine ⟨.bex (trmOfTerm t) (.and (.lt (.var none) ((trmOfTerm t).map some))
      (ψ.map (Fin.lastCases none some))), by simp [Fml.sg, Fml.sg_map, h₁], fun M _ v xs => ?_⟩
    let _ := lstr M
    rw [realize_exLt]
    simp only [Fml.Holds, Fml.holds_map, Trm.val_map, h₂ M]
    refine exists_congr fun x => ?_
    have h₃ : push x xs ∘ (Fin.lastCases none some : Fin (n + 1) → Option (Fin n)) =
        Fin.snoc xs x := by
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [push]
    have h₄ : RelMap ltSymb ![x, t.realize (Sum.elim v xs)] ↔ x < (trmOfTerm t).val xs := by
      rw [val_trmOfTerm t v]
      rfl
    rw [h₃, h₄]
    exact ⟨fun h => ⟨h.1.le, h.1, h.2⟩, fun h => h.2⟩

/-- The primitive recursive functions modulo an ultrafilter are a model of `∀E₁(ℕ)`. -/
theorem models_primPower (𝒰 : Ultrafilter ℕ) :
    @Theory.Model lang (PrimPower 𝒰) (lstr (PrimPower 𝒰)) Question.trueForallE₁ := by
  let _ := lstr (PrimPower 𝒰)
  refine (Theory.model_iff _).2 ?_
  rintro _ ⟨h, n, φ, hφ, rfl⟩
  obtain ⟨ψ, hψ, hψ'⟩ := exists_fml_of_isE₁ hφ
  refine BoundedFormula.realize_alls.2 fun xs => ?_
  choose a ha using fun i => primClass_surjective 𝒰 (xs i)
  obtain rfl : (fun i => primClass 𝒰 (a i)) = xs := funext ha
  refine (hψ' (PrimPower 𝒰) _ _).2 ((holds_primClass 𝒰 ψ a).1 hψ (Eventually.of_forall fun n => ?_))
  have h₁ := BoundedFormula.realize_alls.1 h fun i => prim (a i) n
  rw [← lstr_nat] at h₁
  exact (hψ' ℕ _ _).1 h₁

/-! ### The halting problem computes every recursively enumerable set -/

theorem computableIn_haltingSet_of_rePred {α : Type*} [Primcodable α] {S : Set α}
    (hS : REPred (· ∈ S)) : ComputableIn (oracle haltingSet) (S.indicator 1 : α → ℕ) := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.1 hS
  have hc' (s : α) : (c.eval (Encodable.encode s)).Dom ↔ s ∈ S := by
    rw [hc]
    simp only [Encodable.encodek, Part.coe_some, Part.bind_some]
    exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, trivial⟩⟩
  let g : ℕ → ℕ := fun n => Encodable.encode ((c.comp .left).curry n)
  have hg : Primrec g := Primrec.encode.comp (Nat.Partrec.Code.primrec₂_curry.comp
    (Primrec.const _) Primrec.id)
  have h₁ (n : ℕ) : g n ∈ haltingSet ↔ (c.eval n).Dom := by
    change ((Denumerable.ofNat Nat.Partrec.Code (Encodable.encode _)).eval _).Dom ↔ _
    rw [Denumerable.ofNat_encode, Nat.Partrec.Code.eval_curry]
    change ((Part.some (Nat.pair n _).unpair.1).bind c.eval).Dom ↔ _
    rw [Nat.unpair_pair]
    exact iff_of_eq (congrArg Part.Dom (Part.bind_some n c.eval))
  have h₂ : (S.indicator 1 : α → ℕ) =
      fun s => (haltingSet.indicator 1 : ℕ → ℕ) (g (Encodable.encode s)) := by
    funext s
    have h₃ := (h₁ (Encodable.encode s)).trans (hc' s)
    by_cases h : s ∈ S
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (h₃.2 h)]
      rfl
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun h' => h (h₃.1 h')]
  rw [h₂]
  exact (show ComputableIn (oracle haltingSet) (haltingSet.indicator 1 : ℕ → ℕ) from
    RecursiveIn.oracle _ rfl).comp (hg.comp Primrec.encode).computableIn

/-! ### The tree of truth values -/

/-- The truth value of `prim a n ≤ prim b n`, where `i` is the code of the pair `(a, b)`. -/
def atomValue (n i : ℕ) : Bool := decide (prim i.unpair.1 n ≤ prim i.unpair.2 n)

theorem computable₂_atomValue : Computable₂ atomValue := by
  have h₁ : Computable fun p : ℕ × ℕ => prim p.2.unpair.1 p.1 :=
    computable₂_prim.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)).to_comp
      Primrec.fst.to_comp
  have h₂ : Computable fun p : ℕ × ℕ => prim p.2.unpair.2 p.1 :=
    computable₂_prim.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)).to_comp
      Primrec.fst.to_comp
  exact Primrec.nat_le.decide.to_comp.comp h₁ h₂

/-- The tree of all finite sequences of truth values that are correct for some large `n`. -/
def truthTree : Set (List Bool) :=
  {s | ∃ n, s.length ≤ n ∧ s = (List.range s.length).map (atomValue n)}

theorem isBinaryTree_truthTree : IsBinaryTree truthTree := by
  rintro s t h ⟨n, hn, ht⟩
  refine ⟨n, h.length_le.trans hn, ?_⟩
  have h₁ := List.prefix_iff_eq_take.1 h
  rw [ht, ← List.map_take, List.take_range, min_eq_left h.length_le] at h₁
  exact h₁

theorem infinite_truthTree : truthTree.Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (List.range n).map (atomValue n))
    (fun m n h => by simpa using congrArg List.length h) fun n => ⟨n, by simp, by simp⟩

theorem rePred_truthTree : REPred (· ∈ truthTree) := by
  refine ComputablePred.rePred_exists (p := fun (s : List Bool) n =>
    s.length ≤ n ∧ s = (List.range s.length).map (atomValue n)) ?_
  have h₁ : Computable fun q : List Bool × ℕ => (List.range q.1.length).map (atomValue q.2) := by
    have h₂ : ComputableIn₂ ∅ fun n k : ℕ => (List.range k).map (atomValue n) :=
      ComputableIn₂.list_range_map (TauCeti.computableIn_empty_iff.2 computable₂_atomValue)
    exact (TauCeti.computableIn_empty_iff.1 h₂).comp
      (Primrec.snd.pair (Primrec.list_length.comp Primrec.fst)).to_comp
  have h₂ : PrimrecPred fun q : (List Bool × ℕ) × List Bool =>
      q.1.1.length ≤ q.1.2 ∧ q.1.1 = q.2 :=
    (Primrec.nat_le.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp Primrec.fst)).and (Primrec.eq.comp (Primrec.fst.comp Primrec.fst)
        Primrec.snd)
  exact (h₂.decide.to_comp.comp (Computable.id.pair h₁)).computablePred

/-- An infinite path of the tree of truth values is given by an ultrafilter. -/
theorem exists_ultrafilter {v : ℕ → Bool} (hv : IsPath truthTree v) :
    ∃ 𝒰 : Ultrafilter ℕ, (∀ k : ℕ, ∀ᶠ n in 𝒰, k < n) ∧
      ∀ a b : ℕ, v (Nat.pair a b) = true ↔ ∀ᶠ n in 𝒰, prim a n ≤ prim b n := by
  have h₁ (m : ℕ) : ∃ n, m ≤ n ∧ ∀ i < m, v i = atomValue n i := by
    obtain ⟨n, hn, h⟩ := hv m
    rw [List.length_map, List.length_range] at hn h
    exact ⟨n, hn, fun i hi => List.map_inj_left.1 h i (List.mem_range.2 hi)⟩
  choose N hN hN' using h₁
  have hlarge (k : ℕ) : ∀ᶠ m in hyperfilter ℕ, k < m :=
    (hyperfilter_le_cofinite (α := ℕ)) (Nat.cofinite_eq_atTop ▸ eventually_gt_atTop k)
  refine ⟨(hyperfilter ℕ).map N, fun k => (hlarge k).mono fun m hm => hm.trans_le (hN m),
    fun a b => ?_⟩
  have h₂ : ∀ᶠ m in hyperfilter ℕ, (v (Nat.pair a b) = true ↔ prim a (N m) ≤ prim b (N m)) := by
    refine (hlarge (Nat.pair a b)).mono fun m hm => ?_
    rw [hN' m _ hm, atomValue, decide_eq_true_eq, Nat.unpair_pair]
  constructor
  · intro h
    exact h₂.mono fun m hm => hm.1 h
  · intro h
    obtain ⟨m, hm, hm'⟩ := (h₂.and h).exists
    exact hm.2 hm'

/-! ### The model -/

/-- **Oracles of PA degree over the halting problem.** If `B` is of PA degree over the halting
problem, then there is a nonstandard model of `∀E₁(ℕ)` with the universe `ℕ` whose operations and
order are computable from `B`. -/
theorem exists_model_of_isPADegreeOver {B : Set ℕ} (hB : IsPADegreeOver B haltingSet) :
    ∃ (M : Type) (_ : lang.Structure M) (e : M ≃ ℕ),
      M ⊨ Question.trueForallE₁ ∧ IsNonstandard M ∧ ComputableFrom e B := by
  classical
  obtain ⟨v, hv, hvB⟩ := hB truthTree isBinaryTree_truthTree infinite_truthTree
    (computableIn_haltingSet_of_rePred rePred_truthTree)
  obtain ⟨𝒰, h𝒰, hv𝒰⟩ := exists_ultrafilter hv
  let _ := lstr (PrimPower 𝒰)
  have hle (a b : ℕ) : primClass 𝒰 a ≤ primClass 𝒰 b ↔ v (Nat.pair a b) = true :=
    (primClass_le_iff 𝒰).trans (hv𝒰 a b).symm
  have hv₁ : ComputableIn (oracle B) fun p : ℕ × ℕ => v (Nat.pair p.1 p.2) :=
    hvB.comp Primrec₂.natPair.computableIn
  have hv₂ : ComputableIn (oracle B) fun p : ℕ × ℕ => v (Nat.pair p.2 p.1) :=
    hv₁.comp (Primrec.snd.pair Primrec.fst).computableIn
  have hinf : Infinite (PrimPower 𝒰) := Infinite.of_injective _ (Nat.cast_injective)
  have hns : IsNonstandard (PrimPower 𝒰) := by
    obtain ⟨a, ha⟩ := exists_prim_eq Primrec.id
    refine (isNonstandard_iff _).2 ⟨primClass 𝒰 a, fun k => ?_⟩
    refine (holds_primClass 𝒰 (.lt (.num k) (.var ()) : Fml Unit) fun _ => a).1 rfl
      ((h𝒰 k).mono fun n hn => ?_)
    change ((k : ℕ) : ℕ) < prim a n
    rw [ha]
    exact hn
  obtain ⟨S, hS, hS'⟩ := exists_primrec₂_op (G := fun x _ => x + 1)
    (Primrec.succ.comp Primrec.fst)
  obtain ⟨A, hA, hA'⟩ := exists_primrec₂_op Primrec.nat_add
  obtain ⟨P, hP, hP'⟩ := exists_primrec₂_op Primrec.nat_mul
  have heq : ComputableIn₂ (oracle B) fun a b : ℕ =>
      decide (primClass 𝒰 a = primClass 𝒰 b) := by
    have h₁ := Primrec.and.computableIn.comp (hv₁.pair hv₂)
    refine (congrArg (ComputableIn (oracle B)) (funext fun p : ℕ × ℕ => ?_)).mp h₁
    rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, ← hle, ← hle, le_antisymm_iff]
  have hlt : ComputableIn₂ (oracle B) fun a b : ℕ =>
      decide (primClass 𝒰 a <ₘ primClass 𝒰 b) := by
    have h₁ := Primrec.not.computableIn.comp hv₂
    refine (congrArg (ComputableIn (oracle B)) (funext fun p : ℕ × ℕ => ?_)).mp h₁
    rw [Bool.eq_iff_iff, decide_eq_true_eq, Bool.not_eq_true']
    change _ ↔ primClass 𝒰 p.1 < primClass 𝒰 p.2
    rw [← not_le, hle, Bool.not_eq_true]
  obtain ⟨e, he⟩ := exists_computableFrom (M := PrimPower 𝒰) (B := B) (primClass_surjective 𝒰)
    (by convert heq)
    ⟨fun a => S a a, (hS.comp Primrec.id Primrec.id).computableIn, fun a =>
      Subtype.ext (congrArg Germ.ofFun (funext fun n => hS' a a n))⟩
    ⟨A, hA.computableIn, fun a b =>
      Subtype.ext (congrArg Germ.ofFun (funext fun n => hA' a b n))⟩
    ⟨P, hP.computableIn, fun a b =>
      Subtype.ext (congrArg Germ.ofFun (funext fun n => hP' a b n))⟩ hlt
  exact ⟨_, _, e, models_primPower 𝒰, hns, he⟩

end P0025
