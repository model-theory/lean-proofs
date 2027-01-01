module

public import Formalized.Common.DefinableRelations
public import Formalized.Common.Monster
public import Formalized.Common.Trichotomy.Defs
public import Formalized.Common.Trichotomy.Excellent
public import Formalized.P0021.Basic

/-!
# A strongly minimal structure on a set of points of a saturated valued field

The labels in a strongly minimal structure `M` (`P0021.Labels`) are constructed in the following
situation (`P0021.BigPair`). `K` is an algebraically closed valued field that is a `κ`-monster model
for an uncountable `κ`, and `E` is an algebraically closed subfield with fewer than `κ` elements on
which the valuation is not trivial. The elements of the strongly minimal structure `M` are points of
`K ^ n`, by an injective map `emb : M → K ^ n`, every relation that is definable without parameters
in `M` is definable over `E` in `K`, and there is an excellent family of plane curves in `M`
(`Trichotomy.ExcellentFamily`).

Every strongly minimal structure that is not locally modular and whose universe is a definable
subset of a power of an algebraically closed valued field has an elementary extension of this kind,
in the language of all its definable relations (`P0021.exists_bigPair` in
`Formalized.P0021.Subsets.Extension`).
-/

@[expose] public section

open Set Cardinal FirstOrder FirstOrder.Language TauCeti

universe u u' v' w'

namespace P0021

/-- A strongly minimal structure `M` whose elements are points of `K ^ n`, where `K` is a valued
field that is a `κ`-monster model. The theorems assume in addition that `K` is algebraically
closed. -/
structure BigPair (K : Type u) [Field K] [ValuedField K] (κ : Cardinal.{u}) (L' : Language.{u', v'})
    (M : Type u) [L'.Structure M] (n : ℕ) where
  /-- The valued field `K` is `κ`-saturated and `κ`-homogeneous. -/
  isMonster : valLang.IsMonster κ K
  aleph0_lt : ℵ₀ < κ
  /-- The structure `M` is strongly minimal. -/
  sm : L'.IsStronglyMinimal M
  /-- The point of `K ^ n` that is given by an element of `M`. -/
  emb : M → Fin n → K
  /-- Different elements of `M` are different points. -/
  injective : Function.Injective emb
  /-- A small algebraically closed subfield with a nontrivial valuation. -/
  E : Subfield K
  mk_E_lt : #E < κ
  isAlgClosed_E : IsAlgClosed E
  exists_one_lt : ∃ x ∈ E, 1 < v x
  /-- The relations that are definable without parameters in `M` are definable over `E` in `K`. -/
  definable : ∀ (k : ℕ) (S : Set (Fin k → M)), L'.IsDefinableSetOver (∅ : Set M) S →
    valLang.IsDefinableSetOver (E : Set K)
      {z : Fin k × Fin n → K | ∃ x ∈ S, ∀ i j, z (i, j) = emb (x i) j}
  /-- There are infinitely many elements of `M` that are algebraic over the empty set. -/
  infinite_acl : (L'.acl M ∅).Infinite
  /-- The algebraic closure of a small set in `M` is not all of `M`. -/
  acl_ne_univ : ∀ A : Set M, #A < κ → L'.acl M A ≠ Set.univ
  /-- There is an excellent family of plane curves in `M`. -/
  excellent : Nonempty (Trichotomy.ExcellentFamily L' M)

namespace BigPair

variable {K : Type u} [Field K] [ValuedField K] {κ : Cardinal.{u}} {L' : Language.{u', v'}}
  {M : Type u} [L'.Structure M] {n : ℕ} (BP : BigPair K κ L' M n)

/-- The elements of `M` as points of `K ^ n`: a map to `M` is definable in `K` if its coordinates
are. -/
@[reducible] def plotSpace : PlotSpace valLang K M := PlotSpace.comap BP.emb

/-- The coordinates of the elements of `M` are definable in `K`. -/
theorem def_emb : letI := BP.plotSpace; Def[K] BP.emb := IsSort.definableOver_comap BP.emb

/-- The structure `M` is a sort of `K`. -/
theorem isSort : letI := BP.plotSpace; IsSort valLang K M := by
  have : Infinite M := BP.sm.1
  refine IsSort.isSort_comap BP.injective ?_
  have h := (BP.definable 1 univ (.const_prop True)).mono (subset_univ _)
  refine (congrArg (valLang.DefinableOver _) (funext fun x => propext ?_)).mp
    (DefinableOver.comp h (g := fun (x : Fin n → K) (p : Fin 1 × Fin n) => x p.2) (by fun_prop))
  constructor
  · rintro ⟨t, -, ht⟩
    exact ⟨t 0, funext fun j => (ht 0 j).symm⟩
  · rintro ⟨m, rfl⟩
    exact ⟨fun _ => m, mem_univ _, fun _ _ => rfl⟩

/-- The relations that are definable in `M`, with parameters, are definable in `K`. -/
theorem defSet {k : ℕ} {S : Set (Fin k → M)} (hS : L'.IsDefinableSetOver (univ : Set M) S) :
    letI := BP.plotSpace; DefSet[K] S := by
  let _ := BP.plotSpace
  have hemb := BP.def_emb
  obtain ⟨s, c, R, -, hR, rfl⟩ := hS.exists_family
  -- the relation with the parameters as additional variables
  have hT : L'.IsDefinableSetOver (∅ : Set M) {z : Fin (s + k) → M |
      (fun i => z (Fin.natAdd s i)) ∈ R fun i => z (Fin.castAdd k i)} :=
    DefinableOver.mem (E := fun z : Fin (s + k) → M => R fun i => z (Fin.castAdd k i))
      (f := fun z i => z (Fin.natAdd s i)) (hR.comp (by fun_prop)) (by fun_prop)
  refine (congrArg (valLang.DefinableOver _) (funext fun x => propext ?_)).mp
    (DefinableOver.comp ((BP.definable _ _ hT).mono (subset_univ _))
      (g := fun (x : Fin k → M) (p : Fin (s + k) × Fin n) => BP.emb (Fin.append c x p.1) p.2) ?_)
  · constructor
    · rintro ⟨z, hz, h⟩
      obtain rfl : Fin.append c x = z := funext fun i => BP.injective (funext fun j => h i j)
      simpa using hz
    · intro hx
      exact ⟨Fin.append c x, by simpa using hx, fun _ _ => rfl⟩
  · refine .pi fun p => ?_
    obtain ⟨i, j⟩ := p
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left]
      exact .const ((valLang.dcl K).le_closure _ (mem_univ _))
    · simp only [Fin.append_right]
      fun_prop

end BigPair

end P0021
