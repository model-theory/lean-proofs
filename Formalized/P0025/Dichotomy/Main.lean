module

public import Formalized.P0025.Dichotomy.Existence
public import Formalized.P0025.Dichotomy.Translate
public import Formalized.P0025.Dichotomy.Truth

/-!
# P0025: the dichotomy for nonstandard models of `PA⁻`

The formula `Φ(d)` says: among the tables `(a, b)` with `a, b ≤ d` whose length is at most `d` there
is one of greatest length, if there is such a table at all. (A table is a pair of numbers that codes
the truth values of formulas, see `Formalized.P0025.Dichotomy.Table`.)

* `P0025.phi` is this formula, as a formula of the language `{0, S, +, ·, <}`, and
  `P0025.isDelta0_phi` says that it is a `Δ₀` formula.
* `P0025.dichotomy_phi`: a nonstandard model of `PA⁻` has a nonstandard initial segment that
  satisfies Peano arithmetic if and only if the formula `Φ` does not define `ℕ` in it.
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

universe u

namespace P0025

open Question

/-! ### The formula -/

/-- The relation "there is a table of length `l` whose numbers are at most equal to `d`". -/
def TabLe {M : Type u} [PAMinus M] (d l : M) : Prop := ∃ a ≤ d, ∃ b ≤ d, Div l a b ∧ Tab l a b

/-- Among the tables up to `d` there is one of greatest length, if there is one at all. -/
def PhiRel {M : Type u} [PAMinus M] (d : M) : Prop :=
  (∃ l ≤ d, TabLe d l) → ∃ l ≤ d, TabLe d l ∧ ∀ l' ≤ d, TabLe d l' → l' ≤ l

/-- The formula that defines `P0025.TabLe`. The first variable is `d` and the second one is `l`. -/
noncomputable def tabLeFml : Fml (Fin 2) :=
  .bex (.var 0) (.bex (.var (some 0)) ((divFml.and tabFml).map ![some (some 1), some none, none]))

/-- The formula that defines `P0025.PhiRel`. -/
noncomputable def phiFml : Fml (Fin 1) :=
  .imp (.bex (.var 0) (tabLeFml.map ![some 0, none]))
    (.bex (.var 0) (.and (tabLeFml.map ![some 0, none]) (.ball (.var (some 0))
      (.imp (tabLeFml.map ![some (some 0), none]) (.le (.var none) (.var (some none)))))))

section Holds

variable {M : Type u} [PAMinus M]

theorem holds_goodFml (v : Fin 3 → M) :
    (divFml.and tabFml).Holds v ↔ Div (v 0) (v 1) (v 2) ∧ Tab (v 0) (v 1) (v 2) :=
  and_congr (holds_divFml v) (holds_tabFml v)

theorem holds_tabLeFml (v : Fin 2 → M) : tabLeFml.Holds v ↔ TabLe (v 0) (v 1) := by
  simp only [tabLeFml, Fml.Holds, Fml.holds_map]
  exact Iff.rfl

theorem holds_phiFml (v : Fin 1 → M) : phiFml.Holds v ↔ PhiRel (v 0) := by
  simp only [phiFml, Fml.Holds, Fml.holds_map, holds_tabLeFml]
  exact Iff.rfl

end Holds

/-- **The formula `Φ(y)`** of the dichotomy. This is one fixed formula of the language
`{0, S, +, ·, <}`. -/
noncomputable def phi : lang.BoundedFormula Empty 1 := phiFml.toFormula id

/-- The formula `Φ` is a `Δ₀` formula. -/
theorem isDelta0_phi : IsDelta0 phi := phiFml.isDelta0_toFormula id

theorem realize_phi {M : Type u} [PAMinus M] (y : M) :
    @BoundedFormula.Realize lang M (lstr M) Empty 1 phi default ![y] ↔ PhiRel y :=
  (phiFml.realize_toFormula id default ![y]).trans (holds_phiFml _)

/-! ### The formula in initial segments that satisfy induction -/

section Induction

variable {M : Type u} [PAMinus M]

theorem induction_fml (h : ∀ (n : ℕ) (φ : lang.BoundedFormula Empty (n + 1)),
    @SatisfiesInduction M (lstr M) n φ) {n : ℕ} (φ : Fml (Fin (n + 1))) (a : Fin n → M)
    (h0 : φ.Holds (Fin.snoc a 0 : Fin (n + 1) → M))
    (hs : ∀ y, φ.Holds (Fin.snoc a y : Fin (n + 1) → M) →
      φ.Holds (Fin.snoc a (y + 1) : Fin (n + 1) → M)) (y : M) :
    φ.Holds (Fin.snoc a y : Fin (n + 1) → M) := by
  let _ := lstr M
  have key := h n (φ.toFormula id) a
  simp only [Fml.realize_toFormula, Function.comp_id] at key
  exact key h0 hs y

/-- In a model with induction for all formulas, all elements satisfy `Φ`. -/
theorem phiRel_of_induction (h : ∀ (n : ℕ) (φ : lang.BoundedFormula Empty (n + 1)),
    @SatisfiesInduction M (lstr M) n φ) (d : M) : PhiRel d := by
  rintro ⟨l₀, hl₀, hl₀'⟩
  by_contra! hmax
  -- induction for "there is a table of length at least `x`"
  let φ : Fml (Fin (1 + 1)) := .bex (.var 0) (.and (.le (.var (some 1)) (.var none))
    (tabLeFml.map ![some 0, none]))
  have hφ (x : M) : φ.Holds (Fin.snoc ![d] x : Fin (1 + 1) → M) ↔
      ∃ l ≤ d, x ≤ l ∧ TabLe d l := by
    simp only [φ, Fml.Holds, Fml.holds_map, holds_tabLeFml]
    exact Iff.rfl
  have key := induction_fml h φ ![d] ((hφ 0).2 ⟨l₀, hl₀, zero_le, hl₀'⟩) (fun x hx => ?_) (d + 1)
  · obtain ⟨l, hl, hl', _⟩ := (hφ _).1 key
    exact (lt_add_one d).not_ge (hl'.trans hl)
  · obtain ⟨l, hl, hxl, hl'⟩ := (hφ x).1 hx
    obtain ⟨l', hl'd, hT, hlt⟩ := hmax l hl hl'
    exact (hφ _).2 ⟨l', hl'd, (add_le_add_left hxl 1).trans (add_one_le_iff.2 hlt), hT⟩

end Induction

theorem phiRel_nat (d : ℕ) : PhiRel d := by
  classical
  rintro ⟨l₀, hl₀, hl₀'⟩
  exact ⟨Nat.findGreatest (TabLe d) d, Nat.findGreatest_le d, Nat.findGreatest_spec hl₀ hl₀',
    fun l' hl' h => Nat.le_findGreatest hl' h⟩

/-! ### The dichotomy -/

section Dichotomy

variable (M : Type u) [PAMinus M]

/-- The standard elements satisfy `Φ`. -/
theorem phiRel_natCast (n : ℕ) : PhiRel (n : M) := by
  have h := (phiFml.holds_comp_iff (isInitial_natCast M) ![n]).2
    ((holds_phiFml _).2 (phiRel_nat n))
  exact (holds_phiFml _).1 h

/-- There are standard tables of every standard length. -/
theorem exists_tab_natCast (n : ℕ) : ∃ a b : ℕ, Div (n : M) a b ∧ Tab (n : M) a b := by
  obtain ⟨a, b, h⟩ := exists_tab n
  exact ⟨a, b, (holds_goodFml _).1 (((divFml.and tabFml).holds_comp_iff (isInitial_natCast M)
    ![n, a, b]).2 ((holds_goodFml _).2 h))⟩

variable {M}

/-- If a nonstandard element satisfies `Φ`, then there is a nonstandard initial segment that
satisfies Peano arithmetic. -/
theorem hasPASegment_of_phiRel {d : M} (hd : ∀ n : ℕ, (n : M) < d) (h : PhiRel d) :
    @HasPASegment M (lstr M) := by
  have key (n : ℕ) : TabLe d (n : M) := by
    obtain ⟨a, b, hab⟩ := exists_tab_natCast M n
    exact ⟨a, (hd a).le, b, (hd b).le, hab⟩
  obtain ⟨l, _, ⟨a, _, b, _, hD, hT⟩, hl⟩ := h ⟨((0 : ℕ) : M), (hd 0).le, key 0⟩
  refine hasPASegment_of_tab (l := l) (fun n => ?_) hD hT
  refine lt_of_lt_of_le ?_ (hl _ (hd (n + 1)).le (key (n + 1)))
  exact Nat.cast_lt.2 n.lt_succ_self

/-- If there is a nonstandard initial segment that satisfies Peano arithmetic, then a nonstandard
element satisfies `Φ`. -/
theorem exists_phiRel_of_hasPASegment (h : @HasPASegment M (lstr M)) :
    ∃ d : M, (∀ n : ℕ, (n : M) < d) ∧ PhiRel d := by
  obtain ⟨J, hJ, ⟨x, hx, hx'⟩, hind⟩ := hasPASegment_iff.1 h
  let _ := paMinusSubsemiring J hJ
  refine ⟨x, hx', ?_⟩
  have h := (phiFml.holds_comp_iff (isInitial_subtype J hJ) ![⟨x, hx⟩]).2
    ((holds_phiFml _).2 (phiRel_of_induction hind _))
  exact (holds_phiFml _).1 h

end Dichotomy

/-- **The dichotomy.** Let `M` be a nonstandard model of `PA⁻`. Then exactly one of the following
statements is true: `M` has a nonstandard initial segment that satisfies Peano arithmetic; the
formula `Φ` defines `ℕ` in `M`. The formula `P0025.phi` does not depend on `M`. -/
theorem dichotomy_phi (M : Type u) [s : lang.Structure M] (hM : IsModelPAMinus M)
    (h : IsNonstandard M) : Xor (HasPASegment M) (DefinesStandard phi M) := by
  obtain ⟨i, rfl⟩ := exists_paMinus hM
  rw [xor_iff_iff_not]
  constructor
  · intro hJ hdef
    obtain ⟨d, hd, hΦ⟩ := exists_phiRel_of_hasPASegment hJ
    exact not_isStandard_iff.2 hd ((hdef d).1 ((realize_phi d).2 hΦ))
  · intro hdef
    simp only [DefinesStandard, not_forall] at hdef
    obtain ⟨d, hd⟩ := hdef
    rw [realize_phi] at hd
    by_cases hs : @IsStandard M (lstr M) d
    · obtain ⟨n, rfl⟩ := isStandard_iff.1 hs
      exact (hd (iff_of_true (phiRel_natCast M n) hs)).elim
    · by_cases hΦ : PhiRel d
      · exact hasPASegment_of_phiRel (not_isStandard_iff.1 hs) hΦ
      · exact (hd (iff_of_false hΦ hs)).elim

end P0025
