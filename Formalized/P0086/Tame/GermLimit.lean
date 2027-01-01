module

public import Formalized.P0086.Tame.ImmediateClosure
public import Formalized.Common.GermValuation

/-!
# P0086: a spherically complete field of germs

Let `C₀` be an algebraically closed subfield of a valued field `N`, and let `X` be the ultrapower of
`N` with respect to a nonprincipal ultrafilter on `ℕ`. There is an algebraically closed subfield
`C₁` of `X` that contains `C₀`, consists of germs of sequences in `C₀`, is an immediate extension of
`C₀`, and has the following property: if `a₀, a₁, …` are elements of `C₁` and `r₀, r₁, …` are values
such that `v (aₙ - aₘ) ≤ rₙ` for `n ≤ m`, then there is an element `c` of `C₁` with
`v (c - aₙ) ≤ rₙ` for all `n` (`ValuationSubring.exists_subfield_germ`).
-/

@[expose] public section

noncomputable section

open Filter

namespace ValuationSubring

variable {N : Type*} [Field N] (V : ValuationSubring N) (C₀ : Subfield N)

/-- The field of germs of sequences. -/
abbrev GermField (N : Type*) : Type _ := ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ).Germ N

/-- The valuation ring of the field of germs. -/
abbrev germRing : ValuationSubring (GermField N) := V.germ (hyperfilter ℕ : Ultrafilter ℕ)

/-- The field of germs of sequences in a subfield. -/
def germSubfield : Subfield (GermField N) :=
  (C₀.subtype.mapGerm ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ)).fieldRange

variable {V C₀}

theorem mem_germSubfield_iff {x : GermField N} :
    x ∈ germSubfield C₀ ↔ ∃ f : ℕ → N, (∀ i, f i ∈ C₀) ∧ x = f := by
  constructor
  · rintro ⟨y, rfl⟩
    induction y using Filter.Germ.inductionOn with
    | h f => exact ⟨fun i => f i, fun i => (f i).2, RingHom.mapGerm_coe _ _ f⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨((fun i => ⟨f i, hf i⟩ : ℕ → C₀) : GermField C₀), RingHom.mapGerm_coe _ _ _⟩

instance [IsAlgClosed C₀] : IsAlgClosed (germSubfield C₀) :=
  IsAlgClosed.of_ringEquiv (k := GermField C₀) _
    (C₀.subtype.mapGerm ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ)).rangeRestrictFieldEquiv

/-- **Limits of sequences of germs.** -/
theorem exists_mem_germSubfield_forall_valuation_sub_le {a ρ : ℕ → GermField N}
    (ha : ∀ n, a n ∈ germSubfield C₀)
    (h : ∀ n m, n ≤ m → V.germRing.valuation (a n - a m) ≤ V.germRing.valuation (ρ n)) :
    ∃ x ∈ germSubfield C₀, ∀ n, V.germRing.valuation (x - a n) ≤ V.germRing.valuation (ρ n) := by
  classical
  choose f hf haf using fun n => mem_germSubfield_iff.1 (ha n)
  choose r hr using fun n => (ρ n).exists_rep
  let D : Ultrafilter ℕ := hyperfilter ℕ
  let P (i k : ℕ) : Prop := ∀ n m, n ≤ m → m ≤ k →
    V.valuation (f n i - f m i) ≤ V.valuation (r n i)
  -- for a given `k` the property `P i k` holds for almost all `i`
  have hP (k : ℕ) : ∀ᶠ i in D, P i k := by
    have h1 : ∀ n ∈ Finset.range (k + 1), ∀ m ∈ Finset.range (k + 1), n ≤ m →
        ∀ᶠ i in D, V.valuation (f n i - f m i) ≤ V.valuation (r n i) := by
      intro n _ m _ hnm
      have h2 := h n m hnm
      rw [haf n, haf m, ← hr n] at h2
      exact V.valuation_germ_le_iff.1 h2
    have h2 : ∀ᶠ i in D, ∀ n ∈ Finset.range (k + 1), ∀ m ∈ Finset.range (k + 1), n ≤ m →
        V.valuation (f n i - f m i) ≤ V.valuation (r n i) := by
      refine (Filter.eventually_all_finset _).2 fun n hn => ?_
      refine (Filter.eventually_all_finset _).2 fun m hm => ?_
      by_cases hnm : n ≤ m
      · exact (h1 n hn m hm hnm).mono fun i hi _ => hi
      · exact Eventually.of_forall fun i h => absurd h hnm
    exact h2.mono fun i hi n m hnm hmk => hi n (Finset.mem_range.2 (by omega)) m
      (Finset.mem_range.2 (by omega)) hnm
  -- the diagonal sequence
  let κ (i : ℕ) : ℕ := Nat.findGreatest (P i) i
  refine ⟨((fun i => f (κ i) i : ℕ → N) : GermField N),
    mem_germSubfield_iff.2 ⟨_, fun i => hf _ _, rfl⟩, fun n => ?_⟩
  rw [haf n, ← hr n]
  refine V.valuation_germ_le_iff.2 ?_
  have hge : ∀ᶠ i in D, n ≤ i := Nat.hyperfilter_le_atTop (eventually_ge_atTop n)
  filter_upwards [hP n, hge] with i hi hni
  have h1 : n ≤ κ i := Nat.le_findGreatest hni hi
  have h2 : P i (κ i) := Nat.findGreatest_spec hni hi
  rw [Valuation.map_sub_swap]
  exact h2 n (κ i) h1 le_rfl

variable (N) in
/-- The embedding of `N` in the field of germs by constant sequences. -/
def constGerm : N →+* GermField N :=
  Germ.constRingHom N ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ)

theorem valuation_constGerm_le_iff {x y : N} :
    V.germRing.valuation (constGerm N x) ≤ V.germRing.valuation (constGerm N y) ↔
      V.valuation x ≤ V.valuation y := by
  refine V.valuation_germ_le_iff.trans ?_
  change (∀ᶠ _ in ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ), V.valuation x ≤ V.valuation y) ↔ _
  exact eventually_const

theorem valuation_constGerm_lt_iff {x y : N} :
    V.germRing.valuation (constGerm N x) < V.germRing.valuation (constGerm N y) ↔
      V.valuation x < V.valuation y := by
  rw [← not_le, ← not_le, valuation_constGerm_le_iff]

theorem valuation_constGerm_eq_iff {x y : N} :
    V.germRing.valuation (constGerm N x) = V.germRing.valuation (constGerm N y) ↔
      V.valuation x = V.valuation y := by
  rw [le_antisymm_iff, le_antisymm_iff, valuation_constGerm_le_iff, valuation_constGerm_le_iff]

variable (V C₀) in
/-- **A countably spherically complete immediate extension.** -/
theorem exists_subfield_germ [IsAlgClosed C₀] :
    ∃ C₁ : Subfield (GermField N), C₀.map (constGerm N) ≤ C₁ ∧ C₁ ≤ germSubfield C₀ ∧
      IsAlgClosed C₁ ∧ (∀ x ∈ C₁, V.germRing.IsNear (C₀.map (constGerm N)) x) ∧
      ∀ a ρ : ℕ → GermField N, (∀ n, a n ∈ C₁) →
        (∀ n m, n ≤ m → V.germRing.valuation (a n - a m) ≤ V.germRing.valuation (ρ n)) →
        ∃ c ∈ C₁, ∀ n, V.germRing.valuation (c - a n) ≤ V.germRing.valuation (ρ n) := by
  have hle : C₀.map (constGerm N) ≤ germSubfield C₀ := by
    rintro _ ⟨c, hc, rfl⟩
    exact mem_germSubfield_iff.2 ⟨fun _ => c, fun _ => hc, rfl⟩
  have hclosed : IsAlgClosed (C₀.map (constGerm N)) := by
    have h1 := IsAlgClosed.of_ringEquiv _ _
      ((constGerm N).comp C₀.subtype).rangeRestrictFieldEquiv
    have h2 : ((constGerm N).comp C₀.subtype).fieldRange = C₀.map (constGerm N) := by
      ext x
      simp
    rwa [h2] at h1
  obtain ⟨C₁, h0, h1, h2, h3, h4⟩ :=
    exists_isAlgClosed_forall_exists_forall_le V.germRing hle
  refine ⟨C₁, h0, h1, h2, h3, fun a ρ ha h => ?_⟩
  obtain ⟨x, hx, hxa⟩ := exists_mem_germSubfield_forall_valuation_sub_le (fun n => h1 (ha n)) h
  -- the best approximation of `x` in `C₁` has the desired property
  obtain ⟨c, hc, hxc⟩ := h4 x hx
  refine ⟨c, hc, fun n => ?_⟩
  rw [show c - a n = (x - a n) - (x - c) by ring]
  exact V.germRing.valuation.map_sub_le (hxa n) ((hxc _ (ha n)).trans (hxa n))

end ValuationSubring
