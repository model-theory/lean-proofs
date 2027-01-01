module

public import Formalized.Common.UniformlyDefinable
public import Formalized.P0103.Pairs
import Mathlib.Tactic.FinCases

/-!
# The structure of the example

Let `r` be a directed graph on `V`. The universe of our structure is the disjoint union of the free
group `F` on `V` and the set `P0103.Par r` of the parameters `y = (v, D)`. The language has three
relations:

* `P0103.Large x y`: `x` is an element of `F` and belongs to the set `D (outer r v)` of `y`;
* `P0103.Hull x y`: `x` is an element of `F` and belongs to the hull of `y`;
* `P0103.Btw a x b`: `a`, `x` and `b` are elements of `F`, and `x` lies on the path from `a` to `b`.

We show the following facts.

* `P0103.translation`: left multiplication by an element of `F` is an automorphism.
* `P0103.exists_formula_pairCover`: the sets in `P0103.PairCover` are definable, uniformly in the
  parameters.
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure FreeGroup

namespace P0103

/-- The relation symbols, for the relations `P0103.Large`, `P0103.Hull` and `P0103.Btw`. -/
inductive Rel : ℕ → Type
  | large : Rel 2
  | hull : Rel 2
  | between : Rel 3

/-- The language of the example. It has three relation symbols. -/
def lang : Language.{0, 0} := ⟨fun _ => Empty, Rel⟩

variable {V : Type} [DecidableEq V] {r : V → V → Prop}

variable (r) in
/-- The universe of the structure: the disjoint union of the free group and the set of the
parameters. -/
def Carrier : Type := FreeGroup V ⊕ Par r

instance : Nonempty (Carrier r) := ⟨.inl 1⟩

/-- An element of the free group, as an element of the structure. -/
abbrev point (x : FreeGroup V) : Carrier r := .inl x

/-- A parameter, as an element of the structure. -/
abbrev param (y : Par r) : Carrier r := .inr y

/-- The element `x` of the free group belongs to the set `D (outer r v)` of the parameter `y`. -/
def Large : Carrier r → Carrier r → Prop
  | .inl x, .inr y => InLarge x y
  | _, _ => False

/-- The element `x` of the free group belongs to the hull of the parameter `y`. -/
def Hull : Carrier r → Carrier r → Prop
  | .inl x, .inr y => InHull x y
  | _, _ => False

/-- The elements `a`, `x` and `b` belong to the free group, and `x` lies on the path from `a` to
`b`. -/
def Btw : Carrier r → Carrier r → Carrier r → Prop
  | .inl a, .inl x, .inl b => Between a x b
  | _, _, _ => False

instance : lang.Structure (Carrier r) where
  funMap := fun f => f.elim
  RelMap := fun R v => match R with
    | .large => Large (v 0) (v 1)
    | .hull => Hull (v 0) (v 1)
    | .between => Btw (v 0) (v 1) (v 2)

/-- The formula `φ(x; y)` of the example: `x` belongs to the set `D (outer r v)` of the parameter
`y`. -/
def largeFormula : lang.Formula (Fin 1 ⊕ Fin 1) :=
  Relations.formula₂ (show lang.Relations 2 from Rel.large) (Term.var (.inl 0)) (Term.var (.inr 0))

theorem realize_largeFormula {a b : Fin 1 → Carrier r} :
    largeFormula.Realize (Sum.elim a b) ↔ Large (a 0) (b 0) := by
  rw [largeFormula, Formula.realize_rel₂]
  rfl

theorem Large.exists_eq {a b : Carrier r} (h : Large a b) :
    ∃ x y, a = point x ∧ b = param y ∧ InLarge x y := by
  rcases a with x | x <;> rcases b with y | y
  exacts [h.elim, ⟨x, y, rfl, rfl, h⟩, h.elim, h.elim]

/-! ### Translations -/

/-- Left multiplication by an element of the free group is an automorphism of the structure. -/
def translation (g : FreeGroup V) : Carrier r ≃[lang] Carrier r where
  toEquiv := _root_.Equiv.sumCongr (MulAction.toPerm g) (MulAction.toPerm g)
  map_fun' := fun f => f.elim
  map_rel' := by
    intro n R v
    cases R
    · change Large (_root_.Equiv.sumCongr _ _ (v 0)) (_root_.Equiv.sumCongr _ _ (v 1)) ↔
        Large (v 0) (v 1)
      rcases v 0 with x | x <;> rcases v 1 with y | y
      exacts [Iff.rfl, inLarge_smul g, Iff.rfl, Iff.rfl]
    · change Hull (_root_.Equiv.sumCongr _ _ (v 0)) (_root_.Equiv.sumCongr _ _ (v 1)) ↔
        Hull (v 0) (v 1)
      rcases v 0 with x | x <;> rcases v 1 with y | y
      exacts [Iff.rfl, inHull_smul g, Iff.rfl, Iff.rfl]
    · change Btw (_root_.Equiv.sumCongr _ _ (v 0)) (_root_.Equiv.sumCongr _ _ (v 1))
        (_root_.Equiv.sumCongr _ _ (v 2)) ↔ Btw (v 0) (v 1) (v 2)
      rcases v 0 with a | a <;> rcases v 1 with x | x <;> rcases v 2 with b | b
      exacts [between_mul_left g, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl]

theorem translation_point (g x : FreeGroup V) :
    translation g (point x : Carrier r) = point (g * x) := rfl

/-! ### The sets in `P0103.PairCover` are definable -/

/-- The symbol for the relation `P0103.Large`. -/
abbrev largeRel : lang.Relations 2 := Rel.large

/-- The symbol for the relation `P0103.Hull`. -/
abbrev hullRel : lang.Relations 2 := Rel.hull

/-- The symbol for the relation `P0103.Btw`. -/
abbrev btwRel : lang.Relations 3 := Rel.between

section Definable

variable {M : Type*} [lang.Structure M]

/-- The relation `P0103.OnPaths`, in any structure for the language of the example. -/
def OnPathsIn (x y z : M) : Prop :=
  ∀ a b, RelMap hullRel ![a, y] → RelMap hullRel ![b, z] → RelMap btwRel ![a, x, b]

/-- The sets in `P0103.CoverSet`, in any structure for the language of the example. The first
condition says that `x` belongs to the free group. -/
def CoverSetIn (t : Fin 3) (x : M) (z : Fin 3 → M) : Prop :=
  RelMap btwRel ![x, x, x] ∧ match t with
    | 0 => RelMap hullRel ![x, z 0]
    | 1 => RelMap hullRel ![x, z 1] ∧ OnPathsIn x (z 0) (z 1)
    | 2 => OnPathsIn x (z 0) (z 1) ∧ OnPathsIn x (z 0) (z 2) ∧ OnPathsIn x (z 1) (z 2)

/-- The elements `x` such that the set of `y` contains a path from `x` to an element of a set in
`P0103.CoverSet`. -/
def ReachIn (t : Fin 3) (x : M) (z : Fin 3 → M) (y : M) : Prop :=
  ∃ a, CoverSetIn t a z ∧ ∀ w, RelMap btwRel ![a, w, x] → RelMap largeRel ![w, y]

/-- The sets in `P0103.PairCover`, in any structure for the language of the example. -/
def PairCoverIn (t : Fin 2 → Fin 3) (d : Bool) (x : M) (y : Fin 2 → Fin 4 → M) : Prop :=
  RelMap btwRel ![x, x, x] ∧ match d with
    | true => CoverSetIn (t 0) x (fun l => y 0 l.castSucc) ∧
        CoverSetIn (t 1) x fun l => y 1 l.castSucc
    | false => (∀ a b, CoverSetIn (t 0) a (fun l => y 0 l.castSucc) →
          CoverSetIn (t 1) b (fun l => y 1 l.castSucc) → RelMap btwRel ![a, x, b]) ∧
        ReachIn (t 0) x (fun l => y 0 l.castSucc) (y 0 3) ∧
          ReachIn (t 1) x (fun l => y 1 l.castSucc) (y 1 3)

end Definable

section Formulas

open Sum (inl inr)
open Theory (UniformlyDefinable ModelType)
open Theory.UniformlyDefinable

variable {γ : Type}

theorem definable_rel₂ (R : lang.Relations 2) (i j : γ) : (∅ : lang.Theory).UniformlyDefinable
    fun (M : ModelType.{0, 0, 0} ∅) (v : γ → M) => RelMap R ![v i, v j] :=
  (rel ∅ R fun l => Term.var (![i, j] l)).congr fun M v => by
    rw [show (fun l => (Term.var (![i, j] l) : lang.Term γ).realize v) = ![v i, v j] from
      funext fun l => by fin_cases l <;> rfl]

theorem definable_rel₃ (R : lang.Relations 3) (i j k : γ) : (∅ : lang.Theory).UniformlyDefinable
    fun (M : ModelType.{0, 0, 0} ∅) (v : γ → M) => RelMap R ![v i, v j, v k] :=
  (rel ∅ R fun l => Term.var (![i, j, k] l)).congr fun M v => by
    rw [show (fun l => (Term.var (![i, j, k] l) : lang.Term γ).realize v) = ![v i, v j, v k] from
      funext fun l => by fin_cases l <;> rfl]

theorem definable_onPathsIn (x y z : γ) : (∅ : lang.Theory).UniformlyDefinable
    fun (M : ModelType.{0, 0, 0} ∅) (v : γ → M) => OnPathsIn (v x) (v y) (v z) :=
  .forall_elem (.forall_elem (.imp (definable_rel₂ hullRel (inl (inr ())) (inl (inl y)))
    (.imp (definable_rel₂ hullRel (inr ()) (inl (inl z)))
      (definable_rel₃ btwRel (inl (inr ())) (inl (inl x)) (inr ())))))

theorem definable_coverSetIn (t : Fin 3) (x : γ) (z : Fin 3 → γ) :
    (∅ : lang.Theory).UniformlyDefinable fun (M : ModelType.{0, 0, 0} ∅) (v : γ → M) =>
      CoverSetIn t (v x) fun l => v (z l) := by
  refine .and (definable_rel₃ btwRel x x x) ?_
  match t with
  | 0 => exact definable_rel₂ hullRel x (z 0)
  | 1 => exact .and (definable_rel₂ hullRel x (z 1)) (definable_onPathsIn x (z 0) (z 1))
  | 2 =>
    exact .and (definable_onPathsIn x (z 0) (z 1))
      (.and (definable_onPathsIn x (z 0) (z 2)) (definable_onPathsIn x (z 1) (z 2)))

theorem definable_reachIn (t : Fin 3) (x : γ) (z : Fin 3 → γ) (y : γ) :
    (∅ : lang.Theory).UniformlyDefinable fun (M : ModelType.{0, 0, 0} ∅) (v : γ → M) =>
      ReachIn t (v x) (fun l => v (z l)) (v y) :=
  .exists_elem (.and (definable_coverSetIn t (inr ()) fun l => inl (z l))
    (.forall_elem (.imp (definable_rel₃ btwRel (inl (inr ())) (inr ()) (inl (inl x)))
      (definable_rel₂ largeRel (inr ()) (inl (inl y))))))

theorem definable_pairCoverIn (t : Fin 2 → Fin 3) (d : Bool) (x : γ) (y : Fin 2 → Fin 4 → γ) :
    (∅ : lang.Theory).UniformlyDefinable fun (M : ModelType.{0, 0, 0} ∅) (v : γ → M) =>
      PairCoverIn t d (v x) fun s l => v (y s l) := by
  refine .and (definable_rel₃ btwRel x x x) ?_
  match d with
  | true =>
    exact .and (definable_coverSetIn (t 0) x fun l => y 0 l.castSucc)
      (definable_coverSetIn (t 1) x fun l => y 1 l.castSucc)
  | false =>
    exact .and (.forall_elem (.forall_elem (.imp
      (definable_coverSetIn (t 0) (inl (inr ())) fun l => inl (inl (y 0 l.castSucc)))
        (.imp (definable_coverSetIn (t 1) (inr ()) fun l => inl (inl (y 1 l.castSucc)))
          (definable_rel₃ btwRel (inl (inr ())) (inl (inl x)) (inr ()))))))
      (.and (definable_reachIn (t 0) x (fun l => y 0 l.castSucc) (y 0 3))
        (definable_reachIn (t 1) x (fun l => y 1 l.castSucc) (y 1 3)))

end Formulas

/-! ### The meaning of these relations in the example -/

theorem relMap_btwRel_self_iff {x : Carrier r} : RelMap btwRel ![x, x, x] ↔ ∃ x₀, x = point x₀ := by
  rcases x with x | x
  · exact ⟨fun _ => ⟨x, rfl⟩, fun _ => (by simp [Between] : Between x x x)⟩
  · exact ⟨False.elim, fun ⟨x₀, h⟩ => absurd h Sum.inr_ne_inl⟩

theorem onPathsIn_iff {x : FreeGroup V} {y z : Par r} :
    OnPathsIn (point x) (param y) (param z) ↔ OnPaths x y z := by
  refine ⟨fun h a b ha hb => h (.inl a) (.inl b) ha hb, ?_⟩
  rintro h (a | a) (b | b) ha hb
  exacts [h a b ha hb, False.elim hb, False.elim ha, False.elim ha]

theorem coverSetIn_iff {t : Fin 3} {x : Carrier r} {z : Fin 3 → Par r} :
    CoverSetIn t x (fun l => param (z l)) ↔ ∃ x₀, x = point x₀ ∧ CoverSet t x₀ z := by
  rw [CoverSetIn.eq_def, relMap_btwRel_self_iff, ← exists_and_right]
  refine exists_congr fun x₀ => and_congr_right ?_
  rintro rfl
  match t with
  | 0 => exact Iff.rfl
  | 1 => exact and_congr Iff.rfl onPathsIn_iff
  | 2 => exact and_congr onPathsIn_iff (and_congr onPathsIn_iff onPathsIn_iff)

theorem reachIn_iff {t : Fin 3} {x : FreeGroup V} {z : Fin 3 → Par r} {y : Par r} :
    ReachIn t (point x) (fun l => param (z l)) (param y) ↔
      ∃ a ∈ {a | CoverSet t a z}, ∀ w, Between a w x → w ∈ {w | InLarge w y} := by
  simp only [ReachIn, coverSetIn_iff]
  constructor
  · rintro ⟨_, ⟨a, rfl, ha⟩, h⟩
    exact ⟨a, ha, fun w hw => h (.inl w) hw⟩
  · rintro ⟨a, ha, h⟩
    refine ⟨_, ⟨a, rfl, ha⟩, ?_⟩
    rintro (w | w) hw
    exacts [h w hw, False.elim hw]

theorem pairCoverIn_iff {t : Fin 2 → Fin 3} {d : Bool} {x : Carrier r} {y : Fin 2 → Fin 4 → Par r} :
    PairCoverIn t d x (fun s l => param (y s l)) ↔ ∃ x₀, x = point x₀ ∧ PairCover t d x₀ y := by
  rw [PairCoverIn.eq_def, relMap_btwRel_self_iff, ← exists_and_right]
  refine exists_congr fun x₀ => and_congr_right ?_
  rintro rfl
  match d with
  | true =>
    have key {t : Fin 3} {z : Fin 3 → Par r} :
        CoverSetIn t (point x₀) (fun l => param (z l)) ↔ CoverSet t x₀ z :=
      coverSetIn_iff.trans ⟨fun ⟨x, hx, h⟩ => Sum.inl_injective hx ▸ h, fun h => ⟨x₀, rfl, h⟩⟩
    exact and_congr key key
  | false =>
    refine and_congr ?_ (and_congr reachIn_iff reachIn_iff)
    simp only [coverSetIn_iff]
    constructor
    · exact fun h a ha b hb => h _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
    · rintro h _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
      exact h a ha b hb

/-- **The sets in `P0103.PairCover` are definable**: there is a formula `μ(x; y)` that defines them
for all values of the parameters. -/
theorem exists_formula_pairCover (t : Fin 2 → Fin 3) (d : Bool) :
    ∃ μ : lang.Formula (Fin 1 ⊕ ((Fin 2 × Fin 4) × Fin 1)),
      ∀ (a : Fin 1 → Carrier r) (y : Fin 2 → Fin 4 → Par r),
        μ.Realize (Sum.elim a fun p => param (y p.1.1 p.1.2)) ↔
          ∃ x, a 0 = point x ∧ PairCover t d x y := by
  obtain ⟨μ, hμ⟩ := definable_pairCoverIn (γ := Fin 1 ⊕ ((Fin 2 × Fin 4) × Fin 1)) t d (.inl 0)
    fun s l => .inr ((s, l), 0)
  exact ⟨μ, fun a y => (hμ (Theory.ModelType.of ∅ (Carrier r)) _).trans pairCoverIn_iff⟩

end P0103
