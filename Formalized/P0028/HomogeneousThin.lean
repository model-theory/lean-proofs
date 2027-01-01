module

public import Formalized.P0028.HomogeneousDefinable
import TauCeti.ModelTheory.Semantics

/-!
# P0028: thin unbounded sets

Let `T` be an arithmetic theory. We prove Lemma 3.2 of the paper: for every formula `ψ(x,y)`, every
unbounded definable set has an unbounded definable subset `Y` such that for every `x` the truth
value of `ψ(x,y)` is the same for all large `y ∈ Y`.

The proof does not use codes of sequences of truth values. The truth values of `ψ(x,y)` for `x < n`
are represented by `y` itself.

If the language is countable, we can treat all formulas `ψ` one after the other. This gives a
decreasing sequence of unbounded definable sets `Y i`, which we call a *thin sequence*
(`P0028.Homogeneous.IsThinSeq`). It has the following properties, also for formulas `φ(a,y)` and
terms `f(a,y)` where `a` is a tuple, because tuples have codes.

* There is a term `η` such that `φ(a,y)` is equivalent to `φ(a,η(a))` for all large elements `y` of
  one of the sets `Y i` (`P0028.Homogeneous.IsThinSeq.exists_term_iff`).
* There is a term `g` such that `f(a,y) < d` implies `f(a,y) = f(a,g(a,d))` for all large elements
  `y` of one of the sets `Y i` (`P0028.Homogeneous.IsThinSeq.exists_term_eq`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace P0028.Homogeneous

/-! ### Good and thin elements -/

section Good

variable {N : Type} [LinearOrder N] {P : N → Prop} {R : N → N → Prop} {m n y y' : N}

/-- We choose a truth value for every `x`, one after the other in the order of the elements `x`. The
value for `x` is "true" if the relation `R x w` holds for unboundedly many `w` in `P` for which the
relations `R x' w` with `x' < x` have the values that we have chosen before. An element `y` is *good
up to `n`* if the relation `R x y` has the chosen value for all `x < n`. -/
def Good (P : N → Prop) (R : N → N → Prop) (n y : N) : Prop :=
  ∀ x < n, (R x y ↔ ∀ z, ∃ w, z < w ∧ P w ∧ (∀ x' < x, (R x' y ↔ R x' w)) ∧ R x w)

/-- An element `y` of `P` is *thin* if it is good up to `n` for every `n` for which there is a
smaller element `y' ≥ n` of `P` that is good up to `n`. -/
def Thin (P : N → Prop) (R : N → N → Prop) (y : N) : Prop :=
  P y ∧ ∀ n, ∀ y' < y, n ≤ y' → P y' → Good P R n y' → Good P R n y

theorem Good.mono (h : Good P R n y) (hmn : m ≤ n) : Good P R m y :=
  fun x hx => h x (hx.trans_le hmn)

theorem Good.congr (h : Good P R n y) (h' : ∀ x < n, (R x y ↔ R x y')) : Good P R n y' := by
  intro x hx
  rw [← h' x hx, h x hx]
  refine forall_congr' fun z => exists_congr fun w => and_congr_right' (and_congr_right'
    (and_congr_left' (forall₂_congr fun x' hx' => ?_)))
  rw [h' x' (hx'.trans hx)]

end Good

section Formulas

variable {L : Language.{0, 0}} [L.IsOrdered] {T : L.Theory} {app : L.Functions 2}
variable {N : Type} [L.Structure N] [LinearOrder N] [L.OrderedStructure N] [N ⊨ T]
  {Y : L.Formula Unit} {ψ : L.Formula (Unit ⊕ Unit)} {n y y' : N}

/-- The property of one element that is expressed by the formula `Y`. -/
abbrev Rel₁ (Y : L.Formula Unit) (y : N) : Prop := Y.Realize fun _ => y

/-- The relation between two elements that is expressed by the formula `ψ`. -/
abbrev Rel₂ (ψ : L.Formula (Unit ⊕ Unit)) (x y : N) : Prop :=
  ψ.Realize (Sum.elim (fun _ => x) fun _ => y)

/-- Two elements that are good up to `n` have the same truth values below `n`. -/
theorem Good.agree (hT : IsArithmetic T app) (h : Good (Rel₁ Y) (Rel₂ ψ) n y)
    (h' : Good (Rel₁ Y) (Rel₂ ψ) n y') : ∀ x < n, (Rel₂ ψ x y ↔ Rel₂ ψ x y') := by
  refine strong_induction hT (Q := fun x => x < n → (Rel₂ ψ x y ↔ Rel₂ ψ x y')) (by dfn) ?_
  intro x ih hx
  rw [h x hx, h' x hx]
  refine forall_congr' fun z => exists_congr fun w => and_congr_right' (and_congr_right'
    (and_congr_left' (forall₂_congr fun x' hx' => ?_)))
  rw [ih x' hx' (hx'.trans hx)]

/-- If `Y` is unbounded, then the elements of `Y` that are good up to `n` are unbounded. -/
theorem exists_good (hT : IsArithmetic T app) (hY : ∀ z : N, ∃ y, z < y ∧ Rel₁ Y y) (n : N) :
    ∀ z, ∃ y, z < y ∧ Rel₁ Y y ∧ Good (Rel₁ Y) (Rel₂ ψ) n y := by
  refine succ_induction hT
    (Q := fun n => ∀ z, ∃ y, z < y ∧ Rel₁ Y y ∧ Good (Rel₁ Y) (Rel₂ ψ) n y) ?_ ?_ ?_ n
  · unfold Good
    dfn
  · intro n hn z
    obtain ⟨y, hy, hy'⟩ := hY z
    exact ⟨y, hy, hy', fun x hx => (hn x hx).elim⟩
  · intro n m hm hm' ih
    -- it is enough to look at the truth value for `m`
    have aux (y : N) (hy : Good (Rel₁ Y) (Rel₂ ψ) m y) (h : Rel₂ ψ m y ↔ ∀ z, ∃ w, z < w ∧
        Rel₁ Y w ∧ (∀ x' < m, (Rel₂ ψ x' y ↔ Rel₂ ψ x' w)) ∧ Rel₂ ψ m w) :
        Good (Rel₁ Y) (Rel₂ ψ) n y := by
      intro x hx
      rcases (hm' x hx).lt_or_eq with hxm | rfl
      exacts [hy x hxm, h]
    by_cases hc : ∀ z, ∃ w, z < w ∧ Rel₁ Y w ∧ Good (Rel₁ Y) (Rel₂ ψ) m w ∧ Rel₂ ψ m w
    · intro z
      obtain ⟨y, hy, hyY, hg, hψ⟩ := hc z
      refine ⟨y, hy, hyY, aux y hg (iff_of_true hψ fun z' => ?_)⟩
      obtain ⟨w, hw, hwY, hg', hψ'⟩ := hc z'
      exact ⟨w, hw, hwY, hg.agree hT hg', hψ'⟩
    · push Not at hc
      obtain ⟨z₀, hz₀⟩ := hc
      intro z
      obtain ⟨y, hy, hyY, hg⟩ := ih (max z z₀)
      have hψ := hz₀ y ((le_max_right _ _).trans_lt hy) hyY hg
      refine ⟨y, (le_max_left _ _).trans_lt hy, hyY, aux y hg (iff_of_false hψ fun h => ?_)⟩
      obtain ⟨w, hw, hwY, hw', hψ'⟩ := h z₀
      exact hz₀ w hw hwY (hg.congr hw') hψ'

/-- If `Y` is unbounded, then the thin elements are unbounded. -/
theorem exists_thin (hT : IsArithmetic T app) (hY : ∀ z : N, ∃ y, z < y ∧ Rel₁ Y y) (z : N) :
    ∃ y, z < y ∧ Thin (Rel₁ Y) (Rel₂ ψ) y := by
  obtain ⟨n, hn⟩ := hT.exists_gt N z
  obtain ⟨y₀, hy₀⟩ := exists_good (ψ := ψ) hT hY n n
  obtain ⟨y, ⟨hy, hyY, hg⟩, hmin⟩ := exists_min hT
    (Q := fun y => n ≤ y ∧ Rel₁ Y y ∧ Good (Rel₁ Y) (Rel₂ ψ) n y) (by unfold Good; dfn)
    ⟨y₀, hy₀.1.le, hy₀.2⟩
  refine ⟨y, hn.trans_le hy, hyY, fun n' y' hy' hn' hyY' hg' => ?_⟩
  rcases le_total n' n with h | h
  · exact hg.mono h
  · exact ((hmin y' ⟨h.trans hn', hyY', hg'.mono h⟩).not_gt hy').elim

/-- For `x < d`, the truth value of `ψ(x,y)` is the same for all large thin elements `y`. -/
theorem Thin.agree (hT : IsArithmetic T app) (hY : ∀ z : N, ∃ y, z < y ∧ Rel₁ Y y) (d : N) :
    ∃ z, ∀ y y', Thin (Rel₁ Y) (Rel₂ ψ) y → Thin (Rel₁ Y) (Rel₂ ψ) y' → z < y → z < y' →
      ∀ x < d, (Rel₂ ψ x y ↔ Rel₂ ψ x y') := by
  obtain ⟨z, hz, hzY, hg⟩ := exists_good (ψ := ψ) hT hY d d
  exact ⟨z, fun y y' hy hy' hzy hzy' => (hy.2 d z hzy hz.le hzY hg).agree hT
    (hy'.2 d z hzy' hz.le hzY hg)⟩

end Formulas

/-- **Lemma 3.2.** Let `Y` and `ψ(x,y)` be formulas. There is a formula `Y'` such that the following
holds in every model of `T`. If `Y` is unbounded, then `Y'` is an unbounded subset of `Y`, and for
every `x` the truth value of `ψ(x,y)` is the same for all large elements `y` of `Y'`. -/
theorem exists_thin_formula {L : Language.{0, 0}} [L.IsOrdered] {T : L.Theory}
    {app : L.Functions 2} (hT : IsArithmetic T app) (Y : L.Formula Unit)
    (ψ : L.Formula (Unit ⊕ Unit)) :
    ∃ Y' : L.Formula Unit, ∀ (N : Type) [L.Structure N] [LinearOrder N] [L.OrderedStructure N]
      [N ⊨ T], (∀ z : N, ∃ y, z < y ∧ Rel₁ Y y) → (∀ y : N, Rel₁ Y' y → Rel₁ Y y) ∧
        (∀ z : N, ∃ y, z < y ∧ Rel₁ Y' y) ∧ ∀ x : N, ∃ z, ∀ y y', Rel₁ Y' y → Rel₁ Y' y' →
          z < y → z < y' → (Rel₂ ψ x y ↔ Rel₂ ψ x y') := by
  obtain ⟨Y', hY'⟩ := DfnAll.exists_formula (T := T) (α := Unit)
    (P := fun M v => Thin (Rel₁ (N := M.carrier) Y) (Rel₂ ψ) (v ())) (by unfold Thin Good; dfn)
  refine ⟨Y', fun N _ _ _ _ hY => ?_⟩
  have key (y : N) : Rel₁ Y' y ↔ Thin (Rel₁ Y) (Rel₂ ψ) y := hY' ⟨N⟩ fun _ => y
  simp only [key]
  refine ⟨fun y hy => hy.1, exists_thin hT hY, fun x => ?_⟩
  obtain ⟨d, hd⟩ := hT.exists_gt N x
  obtain ⟨z, hz⟩ := Thin.agree (ψ := ψ) hT hY d
  exact ⟨z, fun y y' hy hy' hzy hzy' => hz y y' hy hy' hzy hzy' x hd⟩

/-! ### A decreasing sequence of thin sets -/

variable {L : Language.{0, 0}} [L.IsOrdered] {T : L.Theory} {app : L.Functions 2}
  {Y : ℕ → L.Formula Unit}

/-- A decreasing sequence of unbounded definable sets `Y i` such that for every formula `ψ(x,y)`
there is an `i` for which the truth value of `ψ(x,y)` is the same for all large `y ∈ Y i`. -/
structure IsThinSeq (T : L.Theory) (Y : ℕ → L.Formula Unit) : Prop where
  /-- The sets are unbounded. -/
  exists_gt (M : OrdModel T) (i : ℕ) (z : M.carrier) : ∃ y, z < y ∧ Rel₁ (Y i) y
  /-- The sequence is decreasing. -/
  anti (M : OrdModel T) {i j : ℕ} (hij : i ≤ j) {y : M.carrier} (hy : Rel₁ (Y j) y) : Rel₁ (Y i) y
  /-- One of the sets decides the truth values of `ψ(x,y)` for large `y`. -/
  exists_agree (ψ : L.Formula (Unit ⊕ Unit)) : ∃ i, ∀ (M : OrdModel T) (x : M.carrier), ∃ z,
    ∀ y y', Rel₁ (Y i) y → Rel₁ (Y i) y' → z < y → z < y' → (Rel₂ ψ x y ↔ Rel₂ ψ x y')

/-- In a countable language there is a sequence of this kind. -/
theorem exists_isThinSeq [Countable (Σ l, L.Functions l)] [Countable (Σ l, L.Relations l)]
    (hT : IsArithmetic T app) : ∃ Y, IsThinSeq T Y := by
  obtain ⟨ψ, hψ⟩ := exists_surjective_nat (L.Formula (Unit ⊕ Unit))
  choose F hF using fun (Y : L.Formula Unit) ψ => exists_thin_formula hT Y ψ
  let Y (n : ℕ) : L.Formula Unit := Nat.rec ⊤ (fun n Y => F Y (ψ n)) n
  have hY (n : ℕ) (M : OrdModel T) : ∀ z : M.carrier, ∃ y, z < y ∧ Rel₁ (Y n) y := by
    induction n with
    | zero => exact fun z => (hT.exists_gt M.carrier z).imp fun y hy =>
        ⟨hy, BoundedFormula.realize_top.2 trivial⟩
    | succ n ih => exact (hF (Y n) (ψ n) M.carrier ih).2.1
  refine ⟨Y, fun M i z => hY i M z, fun M i j hij y hy => ?_, fun χ => ?_⟩
  · induction hij with
    | refl => exact hy
    | @step j _ ih => exact ih ((hF (Y j) (ψ j) M.carrier (hY j M)).1 y hy)
  · obtain ⟨n, rfl⟩ := hψ χ
    exact ⟨n + 1, fun M => (hF (Y n) (ψ n) M.carrier (hY n M)).2.2⟩

namespace IsThinSeq

variable {α : Type}

/-- The same as `IsThinSeq.exists_agree` for formulas `φ(a,y)`, where `a` is a tuple. -/
theorem exists_agree_tuple (hY : IsThinSeq T Y) (hT : IsArithmetic T app)
    (φ : L.Formula (α ⊕ Unit)) : ∃ i, ∀ (M : OrdModel T) (a : α → M.carrier), ∃ z,
      ∀ y y', Rel₁ (Y i) y → Rel₁ (Y i) y' → z < y → z < y' →
        (φ.Realize (Sum.elim a fun _ => y) ↔ φ.Realize (Sum.elim a fun _ => y')) := by
  classical
  obtain ⟨t, ht⟩ := exists_closedTerm hT
  let s : Finset α := φ.freeVarFinset.toLeft
  obtain ⟨g, hg⟩ := Set.countable_iff_exists_injOn.1 s.countable_toSet
  -- the element `x` codes the tuple with the entries `app x (t (g b))`
  let ψ : L.Formula (Unit ⊕ Unit) := φ.subst (Sum.elim (fun b => app.apply₂ (.var (.inl ()))
    ((t (g b)).relabel Empty.elim)) fun _ => .var (.inr ()))
  have hψ (M : OrdModel T) (x y : M.carrier) : Rel₂ ψ x y ↔
      φ.Realize (Sum.elim (fun b => ap app x ((t (g b)).realize default)) fun _ => y) := by
    refine BoundedFormula.realize_subst.trans
      (iff_of_eq (congrArg (fun v => BoundedFormula.Realize φ v _) (funext ?_)))
    refine Sum.rec (fun b => ?_) fun _ => rfl
    simp [ap, Term.realize_functions_apply₂, Subsingleton.elim (_ ∘ Empty.elim) default]
  obtain ⟨i, hi⟩ := hY.exists_agree ψ
  refine ⟨i, fun M a => ?_⟩
  obtain ⟨x, hx⟩ := exists_tupleCode hT (strictMono_nat_of_lt_succ fun n => ((ht M).2 n).1) s hg a
  obtain ⟨z, hz⟩ := hi M x
  have key (y : M.carrier) : φ.Realize (Sum.elim a fun _ => y) ↔ Rel₂ ψ x y := by
    rw [hψ]
    refine BoundedFormula.realize_congr_freeVarFinset (fun b hb => ?_) _
    rcases b with b | b
    · exact (hx b (Finset.mem_toLeft.2 hb)).symm
    · rfl
  exact ⟨z, fun y y' hy hy' hzy hzy' => by rw [key, key, hz y y' hy hy' hzy hzy']⟩

/-- For every formula `φ(a,y)` there is a term `η` such that `φ(a,y)` is equivalent to `φ(a,η(a))`
for all elements `y ≥ η(a)` of one of the sets `Y i`. -/
theorem exists_term_iff (hY : IsThinSeq T Y) (hT : IsArithmetic T app)
    (φ : L.Formula (α ⊕ Unit)) : ∃ (i : ℕ) (η : L.Term α), ∀ (M : OrdModel T) (a : α → M.carrier)
      (y : M.carrier), Rel₁ (Y i) y → η.realize a ≤ y →
        (φ.Realize (Sum.elim a fun _ => y) ↔ φ.Realize (Sum.elim a fun _ => η.realize a)) := by
  obtain ⟨i, hi⟩ := hY.exists_agree_tuple hT φ
  obtain ⟨η, hη⟩ := exists_term hT (T := T) (α := α)
    (P := fun M a w => Rel₁ (Y i) w ∧ ∀ y, Rel₁ (Y i) y → w ≤ y →
      (φ.Realize (Sum.elim a fun _ => y) ↔ φ.Realize (Sum.elim a fun _ => w))) (by dfn)
  refine ⟨i, η, fun M a y hy hle => ?_⟩
  obtain ⟨z, hz⟩ := hi M a
  obtain ⟨w, hw, hwY⟩ := hY.exists_gt M i z
  exact (hη M a w ⟨hwY, fun y hy hwy => hz y w hy hwY (hw.trans_le hwy) hw⟩).1.2 y hy hle

/-- For every term `f(a,y)` there is a term `g` such that the following holds for all elements
`y ≥ g(a,d)` of one of the sets `Y i`: if `f(a,y) < d`, then `f(a,y) = f(a,g(a,d))`. -/
theorem exists_term_eq (hY : IsThinSeq T Y) (hT : IsArithmetic T app) (f : L.Term (α ⊕ Unit)) :
    ∃ (i : ℕ) (g : L.Term (α ⊕ Unit)), ∀ (M : OrdModel T) (a : α → M.carrier) (d y : M.carrier),
      Rel₁ (Y i) y → g.realize (Sum.elim a fun _ => d) ≤ y →
        f.realize (Sum.elim a fun _ => y) < d →
          f.realize (Sum.elim a fun _ => g.realize (Sum.elim a fun _ => d)) =
            f.realize (Sum.elim a fun _ => y) := by
  -- the formula `f(a,y) = u`, where `u` is an additional variable
  obtain ⟨φ, hφ⟩ := DfnAll.exists_formula (T := T) (α := (α ⊕ Unit) ⊕ Unit)
    (P := fun M v => f.realize (Sum.elim (fun b => v (.inl (.inl b))) fun _ => v (.inr ())) =
      v (.inl (.inr ()))) (by dfn)
  obtain ⟨i, η, hη⟩ := hY.exists_term_iff hT φ
  obtain ⟨g, hg⟩ := exists_term hT (T := T) (α := α ⊕ Unit)
    (P := fun M v w => Rel₁ (Y i) w ∧ ∀ u < v (.inr ()),
      η.realize (Sum.elim (fun b => v (.inl b)) fun _ => u) ≤ w) (by dfn)
  refine ⟨i, g, fun M a d y hy hle hlt => ?_⟩
  obtain ⟨z, hz⟩ := exists_ge (N := M.carrier) hT (η.relabel (Sum.map a id)) d
  obtain ⟨w, hw, hwY⟩ := hY.exists_gt M i z
  obtain ⟨⟨hg₁, hg₂⟩, -⟩ := hg M (Sum.elim a fun _ => d) w ⟨hwY, fun u hu => by
    simpa [Term.realize_relabel, Sum.elim_comp_map] using (hz u hu).trans hw.le⟩
  have hu := hg₂ _ hlt
  have h₁ := hη M (Sum.elim a fun _ => f.realize (Sum.elim a fun _ => y)) y hy (hu.trans hle)
  have h₂ := hη M (Sum.elim a fun _ => f.realize (Sum.elim a fun _ => y)) _ hg₁ hu
  exact (hφ M _).1 (h₂.2 (h₁.1 ((hφ M _).2 rfl)))

end IsThinSeq

end P0028.Homogeneous
