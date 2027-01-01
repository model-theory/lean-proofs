module

public import Formalized.P0027.Cover
public import Formalized.P0027.Decide
public import Mathlib.Computability.PartrecCode

/-!
# P0027: adding one branch to a countable arithmetically closed family

Let `R` be a countable family of sets of natural numbers with the closure properties of
`P0027.PrimrecClosed`, that is, a countable arithmetically closed family. This file puts the parts
together that belong to the step from `R` to the next family in the proof of Shelah's theorem.

* `P0027.isNameSystem`: the family `R` has all properties that are used in
  `Formalized.P0027.OneBranch`.
* `P0027.IsStep R b R'`: the family `R'` arises from `R` by adding the branch `b` in the right way.
* `P0027.exists_step`: for every set `r ∉ R` there are a branch `b` and a countable arithmetically
  closed family `R'` with `r ∉ R'` such that `IsStep R b R'` is true.
-/

@[expose] public section

open Set Encodable

namespace P0027

variable {R : Set (Set ℕ)}

/-! ### Countability -/

/-- There are only countably many primitive recursive relations. -/
theorem countable_primrecRel : {V : ℕ → ℕ → Prop | PrimrecRel V}.Countable := by
  classical
  have h' : {f : ℕ → ℕ | Computable f}.Countable :=
    countable_coe_iff.1 (inferInstance : Countable {f : ℕ → ℕ // Computable f})
  have h : {f : ℕ → ℕ | Primrec f}.Countable := h'.mono fun f hf => Primrec.to_comp hf
  let F : (ℕ → ℕ → Prop) → ℕ → ℕ := fun V n => if V n.unpair.1 n.unpair.2 then 1 else 0
  refine MapsTo.countable_of_injOn (f := F) (fun V hV => ?_) (fun V _ V' _ h => ?_) h
  · exact Primrec.ite (hV.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair))
      (Primrec.const 1) (Primrec.const 0)
  · funext n v
    have := congrFun h (Nat.pair n v)
    simp only [F, Nat.unpair_pair] at this
    by_cases h1 : V n v <;> by_cases h2 : V' n v <;> simp_all

/-- The set of the operations that take `A` to `V[A] = {n | V n v for some v ∈ A}`, for all
primitive recursive relations `V`. -/
def Ops : Set (Set ℕ → Set ℕ) :=
  (fun (V : ℕ → ℕ → Prop) (A : Set ℕ) => {n | ∃ v ∈ A, V n v}) '' {V | PrimrecRel V}

/-- A countable family contains only countably many names. -/
theorem countable_names (hR : R.Countable) : (Names R).Countable := by
  refine MapsTo.countable_of_injOn
    (f := fun F : ℕ → Set ℕ => {n : ℕ | ∃ p : ℕ × ℕ, decode n = some p ∧ p.2 ∈ F p.1})
    (fun F hF => hF.2) (fun F _ F' _ h => ?_) hR
  funext m
  ext v
  have := congrArg (encode (m, v) ∈ ·) h
  simpa using this

/-! ### The step -/

/-- The properties that are used in `Formalized.P0027.OneBranch` hold for every countable
arithmetically closed family, with the sets of all tree maps and of all names in this family. -/
theorem isNameSystem [PrimrecClosed R] (hR : R.Countable) :
    IsNameSystem R (TreeMaps R) (Names R) Ops where
  countable_family := hR
  countable_names := countable_names hR
  countable_ops := countable_primrecRel.image _
  isTreeMap := fun _ h => h.1
  isName := fun _ h => h.1
  id_mem := ⟨.id, InF.prim Primrec.id⟩
  comp_mem := fun φ hφ ψ hψ => ⟨hφ.1.comp hψ.1, InF.comp hφ.2 hψ.2⟩
  pull_mem := fun F hF φ hφ => ⟨hF.1.comp hφ.1,
    in_name hF (InF.comp hφ.2 (InF.prim Primrec.fst)) (InF.prim Primrec.snd)⟩
  exists_root := exists_root
  const_mem := fun A hA => ⟨fun _ _ _ _ => Iff.rfl, in_set hA (InF.prim Primrec.snd)⟩
  apply_mem := fun F hF m =>
    in_mem.1 (in_name hF (InF.prim (Primrec.const m)) (InF.prim Primrec.id))
  pathName_mem := ⟨pathName_isName, in_below (InF.prim Primrec.snd) (InF.prim Primrec.fst)⟩
  decide := by
    rintro W ⟨V, hV, rfl⟩ G hG
    exact exists_decide hG hV
  cover := fun G hG e he hinf h0 j => exists_cover hG he hinf h0 j
  separate := fun G hG h => exists_separate hG h

/-- The family `R'` *arises from `R` by adding the branch `b`*: it contains `R` and `b`, the branch
`b` does not belong to `R`, and the following is true.

* `cover`: if a set `A ∈ R'` is sparse along an infinite set `e ∈ R` with `0 ∈ e`, then it is
  contained in a set `B ∈ R` that is also sparse along `e`.
* `separate`: if a set `A ∈ R'` is sparse along `b`, then it is the value of a name `F` in `R` at a
  branch in `R'` that does not belong to `R`, and the values of `F` at two different branches always
  have a finite intersection. -/
structure IsStep (R : Set (Set ℕ)) (b : Set ℕ) (R' : Set (Set ℕ)) : Prop where
  subset : R ⊆ R'
  isBranch : IsBranch b
  notMem : b ∉ R
  mem : b ∈ R'
  cover : ∀ A ∈ R', ∀ e ∈ R, e.Infinite → 0 ∈ e → IsSparse e A →
    ∃ B ∈ R, IsSparse e B ∧ A ⊆ B
  separate : ∀ A ∈ R', IsSparse b A → ∃ F ∈ Names R, ∃ x ∈ R', IsBranch x ∧ x ∉ R ∧
    A = val F x ∧ ∀ y z, IsBranch y → IsBranch z → y ≠ z → (val F y ∩ val F z).Finite

/-- **Adding one branch.** Let `R` be a countable arithmetically closed family, and let `r` be a set
that does not belong to `R`. Then there is a countable arithmetically closed family `R'` that arises
from `R` by adding a branch, and `r` does not belong to `R'`. -/
theorem exists_step [PrimrecClosed R] (hR : R.Countable) {r : Set ℕ} (hr : r ∉ R) :
    ∃ b R', PrimrecClosed R' ∧ R'.Countable ∧ r ∉ R' ∧ IsStep R b R' := by
  obtain ⟨b, hb, hbR, R', h1, h2, h3, h4, h5, h6, h7, h8⟩ := (isNameSystem hR).one_branch hr
  refine ⟨b, R', ⟨fun A hA => h2 (PrimrecClosed.prim A hA), fun A hA => ?_,
    fun A hA A' hA' => ?_, fun V hV A hA => h6 _ (mem_image_of_mem _ hV) A hA⟩, h1, h4,
    ⟨h2, hb, hbR, h3, h7, h8⟩⟩
  · obtain ⟨x, hx, h, F, hF, -, -, rfl, -⟩ := h5 A hA A hA
    rw [← val_compl hF.1 hx]
    exact h _ ⟨hF.1.compl, In.not hF.2⟩
  · obtain ⟨x, hx, h, F, hF, F', hF', rfl, rfl⟩ := h5 A hA A' hA'
    rw [← val_inter hF.1 hF'.1 hx]
    exact h _ ⟨hF.1.inter hF'.1, In.and hF.2 hF'.2⟩

end P0027
