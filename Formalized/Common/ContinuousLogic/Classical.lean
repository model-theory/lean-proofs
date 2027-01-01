module

public import Formalized.Common.ContinuousLogic.Monster
public import Formalized.Common.Monster
import Formalized.Common.Monster.Saturated

/-!
# Structures of classical logic as structures of continuous logic

Let `L` be a language of classical first-order logic. The language `ContinuousLogic.classical L` has
the symbols of `L` and one more binary relation symbol for the equality, since the equality is not a
logical symbol in our definition of continuous logic. Every `L`-structure `N` is a structure for
this language, in which every relation has the value `1` where it is true and the value `0` where it
is false. The notions of classical logic and of continuous logic agree for these structures.

* `ContinuousLogic.ofFormula φ`: every classical formula `φ` is a formula of continuous logic, with
  the value `1` where `φ` is true and the value `0` where `φ` is false
  (`ContinuousLogic.realize_ofFormula`).
* `ContinuousLogic.exists_finset_formula`: conversely, every formula of continuous logic for this
  language has only finitely many values, and the set of the tuples at which it has a given value is
  defined by a classical formula. These formulas are the same for all structures.
* `ContinuousLogic.isMonster_classical`: a classical monster model is a monster model in the sense
  of continuous logic.
-/

@[expose] public section

open FirstOrder Set Cardinal

universe u v w w'

namespace ContinuousLogic

/-- The relation symbols of a language, and one more binary symbol for the equality. -/
inductive ClassicalRelations (L : Language.{u, v}) : ℕ → Type v
  /-- The relation symbols of `L`. -/
  | rel {n : ℕ} (R : L.Relations n) : ClassicalRelations L n
  /-- The symbol for the equality. -/
  | eq : ClassicalRelations L 2

/-- The language `L` with one more binary relation symbol for the equality. -/
def classical (L : Language.{u, v}) : Language.{u, v} := ⟨L.Functions, ClassicalRelations L⟩

variable {L : Language.{u, v}} {α : Type w'} {N : Type w} [L.Structure N]

open Classical in
/-- The value of a relation of a classical structure: `1` if it is true, and `0` if it is false. -/
noncomputable def ClassicalRelations.value : ∀ {n : ℕ}, ClassicalRelations L n → (Fin n → N) → ℝ
  | _, .rel R, a => if Language.Structure.RelMap R a then 1 else 0
  | _, .eq, a => if a 0 = a 1 then 1 else 0

/-- A classical structure, regarded as a structure of continuous logic. -/
noncomputable instance : Structure (classical L) N where
  funMap f a := Language.Structure.funMap (L := L) f a
  relMap R a := ClassicalRelations.value R a
  bounded R := ⟨1, fun a => by
    cases R <;> simp only [ClassicalRelations.value] <;> split_ifs <;> simp⟩

/-! ### Classical formulas are formulas of continuous logic -/

/-- A term of `L`, regarded as a term of the language `classical L`. -/
def toTerm : L.Term α → (classical L).Term α
  | .var i => .var i
  | .func f t => .func (L := classical L) f fun i => toTerm (t i)

/-- A term of the language `classical L`, regarded as a term of `L`. -/
def ofTerm : (classical L).Term α → L.Term α
  | .var i => .var i
  | .func f t => .func (L := L) f fun i => ofTerm (t i)

@[simp]
theorem termRealize_toTerm (t : L.Term α) (a : α → N) : termRealize a (toTerm t) = t.realize a := by
  induction t with
  | var i => rfl
  | func f t ih => exact congrArg (Language.Structure.funMap f) (funext ih)

@[simp]
theorem realize_ofTerm (t : (classical L).Term α) (a : α → N) :
    (ofTerm t).realize a = termRealize a t := by
  induction t with
  | var i => rfl
  | func f t ih => exact congrArg (Language.Structure.funMap (L := L) f) (funext ih)

/-- The map that separates the last bound variable from the other variables. -/
def splitLast {n : ℕ} : α ⊕ Fin (n + 1) → (α ⊕ Fin n) ⊕ Fin 1 :=
  Sum.elim (fun i => .inl (.inl i)) (Fin.lastCases (.inr 0) fun i => .inl (.inr i))

theorem sumElim_comp_splitLast {n : ℕ} (a : α → N) (c : Fin n → N) (b : Fin 1 → N) :
    Sum.elim (Sum.elim a c) b ∘ splitLast = Sum.elim a (Fin.snoc c (b 0) : Fin (n + 1) → N) := by
  funext i
  rcases i with i | i
  · rfl
  · induction i using Fin.lastCases with
    | last => simp [splitLast]
    | cast i => simp [splitLast]

/-- The formula of continuous logic with the value `1` where `φ` is true and the value `0` where `φ`
is false, for a formula `φ` that may have bound variables. -/
noncomputable def ofBoundedFormula :
    ∀ {n : ℕ}, L.BoundedFormula α n → Formula (classical L) (α ⊕ Fin n)
  | _, .falsum => .const 0
  | _, .equal t₁ t₂ => .rel (L := classical L) (n := 2) .eq ![toTerm t₁, toTerm t₂]
  | _, .rel R t => .rel (L := classical L) (.rel R) fun i => toTerm (t i)
  | _, .imp φ ψ => .conn ⟨fun t : Bool → ℝ => max (1 - t true) (t false), by fun_prop⟩ fun b =>
      bif b then ofBoundedFormula φ else ofBoundedFormula ψ
  | _, .all φ => .inf ((ofBoundedFormula φ).relabel splitLast)

/-- The formula of continuous logic with the value `1` where the classical formula `φ` is true and
the value `0` where `φ` is false. -/
noncomputable def ofFormula (φ : L.Formula α) : Formula (classical L) α :=
  (ofBoundedFormula φ).relabel (Sum.elim id Fin.elim0)

open Classical in
theorem realize_ofBoundedFormula [Nonempty N] {n : ℕ} (φ : L.BoundedFormula α n) (a : α → N)
    (c : Fin n → N) :
    (ofBoundedFormula φ).realize (Sum.elim a c) = if φ.Realize a c then 1 else 0 := by
  induction φ with
  | falsum => simp [ofBoundedFormula, Language.BoundedFormula.Realize]
  | equal t₁ t₂ =>
    change (if termRealize _ (toTerm t₁) = termRealize _ (toTerm t₂) then (1 : ℝ) else 0) = _
    simp only [termRealize_toTerm]
    rfl
  | rel R t =>
    change (if Language.Structure.RelMap R (fun i => termRealize _ (toTerm (t i))) then (1 : ℝ)
      else 0) = _
    simp only [termRealize_toTerm]
    rfl
  | imp φ ψ ihφ ihψ =>
    change max (1 - (ofBoundedFormula φ).realize _) ((ofBoundedFormula ψ).realize _) = _
    rw [ihφ, ihψ]
    by_cases h1 : φ.Realize a c <;> by_cases h2 : ψ.Realize a c <;>
      simp [h1, h2, Language.BoundedFormula.Realize]
  | @all n φ ih =>
    have h1 : ∀ b : Fin 1 → N, ((ofBoundedFormula φ).relabel splitLast).realize
        (Sum.elim (Sum.elim a c) b) =
          if φ.Realize a (Fin.snoc c (b 0)) then 1 else 0 := fun b => by
      rw [Formula.realize_relabel, sumElim_comp_splitLast, ih]
    change (Formula.inf ((ofBoundedFormula φ).relabel splitLast)).realize _ = _
    have h2 := Formula.realize_inf_le ((ofBoundedFormula φ).relabel splitLast) (Sum.elim a c)
    have h3 : ∀ r : ℝ, (∀ b : Fin 1 → N,
        r ≤ if φ.Realize a (Fin.snoc c (b 0)) then (1 : ℝ) else 0) →
          r ≤ (Formula.inf ((ofBoundedFormula φ).relabel splitLast)).realize (Sum.elim a c) := by
      intro r hr
      by_contra! h
      obtain ⟨b, hb⟩ := Formula.exists_realize_lt_of_inf h
      rw [h1] at hb
      exact hb.not_ge (hr b)
    simp only [h1] at h2
    by_cases h : ∀ b, φ.Realize a (Fin.snoc c b)
    · rw [ite_eq_left (show φ.all.Realize a c from h)]
      refine le_antisymm ?_ (h3 1 fun b => by simp [h (b 0)])
      obtain ⟨b⟩ : Nonempty N := inferInstance
      simpa [h b] using h2 fun _ => b
    · rw [ite_eq_right (show ¬ φ.all.Realize a c from h)]
      refine le_antisymm ?_ (h3 0 fun b => by split_ifs <;> simp)
      obtain ⟨b, hb⟩ := not_forall.1 h
      simpa [hb] using h2 fun _ => b

open Classical in
/-- The formula `ofFormula φ` has the value `1` where `φ` is true, and the value `0` where `φ` is
false. -/
theorem realize_ofFormula [Nonempty N] (φ : L.Formula α) (a : α → N) :
    (ofFormula φ).realize a = if φ.Realize a then 1 else 0 := by
  rw [ofFormula, Formula.realize_relabel]
  have : a ∘ Sum.elim id Fin.elim0 = Sum.elim a (default : Fin 0 → N) := by
    funext i
    rcases i with i | i
    · rfl
    · exact i.elim0
  rw [this, realize_ofBoundedFormula]
  rfl

/-! ### The values of a formula of continuous logic are described by classical formulas -/

open Classical in
private theorem exists_finset_formula_of_ite {φ : Formula (classical L) α} (χ : L.Formula α)
    (h : ∀ (N : Type w) [L.Structure N] [Nonempty N] (a : α → N),
      φ.realize a = if χ.Realize a then 1 else 0) :
    ∃ (S : Finset ℝ) (ψ : ℝ → L.Formula α), ∀ (N : Type w) [L.Structure N] [Nonempty N]
      (a : α → N), φ.realize a ∈ S ∧ ∀ r, (ψ r).Realize a ↔ φ.realize a = r := by
  refine ⟨{0, 1}, fun r => if r = 1 then χ else if r = 0 then χ.not else ⊥, fun N _ _ a => ?_⟩
  rw [h]
  constructor
  · split_ifs <;> simp
  · intro r
    by_cases h1 : r = 1
    · by_cases hχ : χ.Realize a <;> simp [h1, hχ]
    · by_cases h0 : r = 0
      · by_cases hχ : χ.Realize a <;> simp [h0, hχ]
      · by_cases hχ : χ.Realize a <;> simp [h0, h1, hχ, Ne.symm h0, Ne.symm h1]

/-- Every formula of continuous logic in the language `classical L` has only finitely many values in
the classical structures, and the set of the tuples at which it has a given value is defined by a
classical formula. -/
theorem exists_finset_formula (φ : Formula (classical L) α) :
    ∃ (S : Finset ℝ) (ψ : ℝ → L.Formula α), ∀ (N : Type w) [L.Structure N] [Nonempty N]
      (a : α → N), φ.realize a ∈ S ∧ ∀ r, (ψ r).Realize a ↔ φ.realize a = r := by
  classical
  induction φ with
  | @rel α n R t =>
    change ClassicalRelations L n at R
    cases R with
    | rel R =>
      refine exists_finset_formula_of_ite (R.formula fun i => ofTerm (t i)) fun N _ _ a => ?_
      change (if Language.Structure.RelMap R (fun i => termRealize a (t i)) then (1 : ℝ) else 0) = _
      simp [Language.Formula.realize_rel]
    | eq =>
      refine exists_finset_formula_of_ite ((ofTerm (t 0)).equal (ofTerm (t 1))) fun N _ _ a => ?_
      change (if termRealize a (t 0) = termRealize a (t 1) then (1 : ℝ) else 0) = _
      simp [Language.Formula.realize_equal]
  | @conn α ι _ u φ ih =>
    choose S ψ h using ih
    refine ⟨(Fintype.piFinset S).image u, fun r => Language.Formula.iSup
      fun s : {s : Fintype.piFinset S // u s = r} => Language.Formula.iInf fun i => ψ i (s.1.1 i),
      fun N _ _ a => ⟨?_, fun r => ?_⟩⟩
    · exact Finset.mem_image_of_mem _ (Fintype.mem_piFinset.2 fun i => (h i N a).1)
    · simp only [Language.Formula.realize_iSup, Language.Formula.realize_iInf, (h _ N a).2]
      constructor
      · rintro ⟨⟨⟨s, hs⟩, rfl⟩, h1⟩
        exact congrArg u (funext h1)
      · rintro rfl
        exact ⟨⟨⟨_, Fintype.mem_piFinset.2 fun i => (h i N a).1⟩, rfl⟩, fun i => rfl⟩
  | @sup α β _ φ ih =>
    obtain ⟨S, ψ, h⟩ := ih
    refine ⟨S, fun r => (ψ r).iExs β ⊓
      (Language.Formula.iInf fun s : {s : S // r < s} => (ψ s).not).iAlls β, fun N _ _ a => ?_⟩
    have h1 : (range fun b : β → N => φ.realize (Sum.elim a b)).Finite :=
      S.finite_toSet.subset (range_subset_iff.2 fun b => (h N _).1)
    obtain ⟨b₀, hb₀⟩ : φ.sup.realize a ∈ range fun b : β → N => φ.realize (Sum.elim a b) :=
      (range_nonempty _).csSup_mem h1
    refine ⟨hb₀ ▸ (h N _).1, fun r => ?_⟩
    simp only [Language.Formula.realize_inf, Language.Formula.realize_iExs,
      Language.Formula.realize_iAlls, Language.Formula.realize_iInf, Language.Formula.realize_not,
      (h N _).2]
    constructor
    · rintro ⟨⟨b, rfl⟩, h2⟩
      refine le_antisymm (Formula.realize_sup_le fun c => ?_) (Formula.le_realize_sup φ a b)
      by_contra! hc
      exact h2 c ⟨⟨_, (h N _).1⟩, hc⟩ rfl
    · rintro rfl
      refine ⟨⟨b₀, hb₀⟩, fun c s hs => ?_⟩
      exact s.2.not_ge (hs ▸ Formula.le_realize_sup φ a c)

/-- An elementary embedding of classical structures is elementary in the sense of continuous
logic. -/
theorem isElementary_classical [Nonempty N] {K : Type w} [L.Structure K] [Nonempty K]
    (j : K ↪ₑ[L] N) : IsElementary (classical L) j := by
  intro n φ a
  obtain ⟨S, ψ, h⟩ := exists_finset_formula.{u, v, w, 0} φ
  exact ((h N _).2 _).1 ((j.map_formula _ _).2 (((h K a).2 _).2 rfl))

/-! ### Monster models -/

variable {κ : Cardinal.{w}}

/-- A saturated classical structure is saturated in the sense of continuous logic. -/
theorem isSaturated_classical [Nonempty N] (h : L.IsSaturated κ N) (hκ : ℵ₀ ≤ κ) :
    IsSaturated (classical L) κ N := by
  classical
  intro A hA n q hq
  choose S ψ hψ using fun φ : Formula (classical L) (Fin n ⊕ A) =>
    exists_finset_formula.{u, v, w, w} φ
  have h1 : ∀ φ, ∃ ε : Ioi (0 : ℝ), ∀ s ∈ S φ, |s - q φ| < ε → s = q φ := by
    intro φ
    obtain ⟨ε, hε, h2⟩ := Metric.isOpen_iff.1
      ((S φ).finite_toSet.subset (sdiff_subset (t := {q φ}))).isClosed.isOpen_compl (q φ)
        fun h => h.2 rfl
    refine ⟨⟨ε, hε⟩, fun s hs hs' => by_contra fun hne => h2 (Metric.mem_ball.2 ?_) ⟨hs, hne⟩⟩
    rwa [Real.dist_eq]
  choose ε hε using h1
  obtain ⟨a, ha⟩ := h.exists_realize_of_small hκ (ι := A) (J := Fin n) (lift_lt.2 hA)
    (lift_mk_lt_of_finite hκ) (↑) (range fun φ => (ψ φ (q φ)).relabel Sum.swap) fun s hs => by
      obtain ⟨t, ht⟩ : ∃ t : Finset _, t.image (fun φ => (ψ φ (q φ)).relabel Sum.swap) = s := by
        obtain ⟨t, -, ht⟩ := Finset.subset_set_image_iff.1 (image_univ ▸ hs)
        exact ⟨t, ht⟩
      obtain ⟨δ, hδ⟩ := (t.image ε).exists_ge
      obtain ⟨a, ha⟩ := hq t δ δ.2
      refine ⟨a, fun χ hχ => ?_⟩
      obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.1 (ht ▸ hχ)
      rw [Language.Formula.realize_relabel, Sum.elim_swap]
      exact ((hψ φ N _).2 _).2 (hε φ _ (hψ φ N _).1
        ((ha φ hφ).trans_le (hδ _ (Finset.mem_image_of_mem _ hφ))))
  refine ⟨a, fun φ => ((hψ φ N _).2 _).1 ?_⟩
  have := ha _ ⟨φ, rfl⟩
  rwa [Language.Formula.realize_relabel, Sum.elim_swap] at this

/-- A classical monster model is a monster model in the sense of continuous logic. -/
theorem isMonster_classical [Nonempty N] (h : L.IsMonster κ N) (hκ : ℵ₀ ≤ κ) :
    IsMonster (classical L) κ N := by
  classical
  refine ⟨isSaturated_classical h.isSaturated hκ, fun A hA n b b' hb => ?_⟩
  obtain ⟨σ, hσ⟩ := h.exists_equiv (ι := ULift.{w} (Fin n) ⊕ A) (Sum.elim (b ∘ ULift.down) (↑))
    (Sum.elim (b' ∘ ULift.down) (↑))
    (by
      rw [mk_sum, lift_id, lift_id]
      exact add_lt_of_lt hκ ((mk_lt_aleph0 _).trans_le hκ) hA) fun φ => by
      have h1 := hb ((ofFormula φ).relabel (Sum.map ULift.down id))
      simp only [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id,
        realize_ofFormula] at h1
      split_ifs at h1 <;> simp_all
  refine ⟨σ.toEquiv, ⟨fun f a => σ.map_fun f a, fun R a => ?_⟩, fun a ha => hσ (.inr ⟨a, ha⟩),
    funext fun i => hσ (.inl ⟨i⟩)⟩
  cases R with
  | rel R =>
    change (if Language.Structure.RelMap R (σ ∘ a) then (1 : ℝ) else 0) =
      if Language.Structure.RelMap R a then 1 else 0
    rw [σ.map_rel]
  | eq =>
    change (if σ (a 0) = σ (a 1) then (1 : ℝ) else 0) = if a 0 = a 1 then 1 else 0
    simp only [σ.injective.eq_iff]

end ContinuousLogic
