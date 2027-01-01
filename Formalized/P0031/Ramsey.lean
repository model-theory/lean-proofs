module

public import Formalized.P0031.Counting

/-!
# P0031: Ramsey's theorem in models of Peano arithmetic

This file corresponds to the first part of Section 7 of the paper. The paper works with the coded
set `[Y]^d` of all subsets of `Y` with exactly `d` elements, and it writes `V(u)` for the element of
`V` that has exactly `u` predecessors in `V`. Here `V` is the increasing sequence of these elements
instead of the set, and `V(u)` is `znth V u`. So `V ∈ [Y]^d` becomes `P0031.Pow Y d V`, and "`Y` has
at least `l` elements" means that there is an `s` with `Pow Y l s`. The exponent `d` is an element
of the model and may be nonstandard.

* `P0031.exists_isRamsey`: Fact 7.1 of the paper, the finite Ramsey theorem in `M`.
* `P0031.Large`: Definition 7.2 of the paper, large sets.
* `P0031.Large.or`: Lemma 7.3 of the paper. If the union of two sets is large, then one of them is
  large.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0031

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {n : ℕ}

/-- The increasing sequence `V` has length `d`, and all its entries belong to `Y`. The paper writes
`V ∈ [Y]^d`. -/
def Pow (Y d V : M) : Prop := IsInc V ∧ lh V = d ∧ ∀ i < d, znth V i ∈ Y

/-! ### Increasing sequences -/

theorem Pow.mono {Y Z d V : M} (h : Pow Y d V) (hYZ : ∀ x ∈ Y, x ∈ Z) : Pow Z d V :=
  ⟨h.1, h.2.1, fun i hi ↦ hYZ _ (h.2.2 i hi)⟩

theorem pow_zero_iff {Y V : M} : Pow Y 0 V ↔ V = ∅ := by
  refine ⟨fun h ↦ h.1.1.isempty_of_lh_eq_zero h.2.1, ?_⟩
  rintro rfl
  exact ⟨isInc_empty, by simp, by simp⟩

theorem Pow.seqCons {Y d V a : M} (h : Pow Y d V) (ha : a ∈ Y) (hV : ∀ i < d, znth V i < a) :
    Pow Y (d + 1) (V ⁀' a) := by
  obtain ⟨h₁, rfl, h₃⟩ := h
  refine ⟨h₁.seqCons hV, by simp [h₁.1], fun i hi ↦ ?_⟩
  rcases (lt_succ_iff_le.mp hi).lt_or_eq with hi | rfl
  · rw [znth_seqCons_of_lt h₁.1 hi]
    exact h₃ i hi
  · rwa [znth_seqCons_lh h₁.1]

/-- A sequence of length `d + 1` consists of a sequence of length `d` and a last entry. -/
theorem Pow.exists_eq_seqCons {Y d V : M} (h : Pow Y (d + 1) V) :
    ∃ V' a, V = V' ⁀' a ∧ Pow Y d V' ∧ a ∈ Y ∧ ∀ i < d, znth V' i < a := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  rcases Seq.cases_iff.mp h₁.1 with rfl | ⟨a, V', hV', rfl⟩
  · simp at h₂
  · have hl : lh V' = d := by simpa [hV'] using h₂
    subst hl
    have h₄ (i : M) (hi : i < lh V') : znth (V' ⁀' a) i = znth V' i := znth_seqCons_of_lt hV' hi
    have h₅ : lh (V' ⁀' a) = lh V' + 1 := Seq.lh_seqCons a hV'
    refine ⟨V', a, rfl, ⟨⟨hV', fun i hi j hj ↦ ?_⟩, rfl, fun i hi ↦ ?_⟩, ?_, fun i hi ↦ ?_⟩
    · have := h₁.2 i (by rw [h₅]; exact hi.trans (lt_add_one _)) j hj
      rwa [h₄ i hi, h₄ j (hj.trans hi)] at this
    · have := h₃ i (hi.trans (lt_add_one _))
      rwa [h₄ i hi] at this
    · have := h₃ (lh V') (lt_add_one _)
      rwa [znth_seqCons_lh hV'] at this
    · have := h₁.2 (lh V') (by rw [h₅]; exact lt_add_one _) i hi
      rwa [h₄ i hi, znth_seqCons_lh hV'] at this

/-- The entries of `s` at increasing places form an increasing sequence. -/
theorem Pow.exists_comp {Y l s : M} (hs : Pow Y l s) {v : (Fin (n + 1) → M) → M} (hv : DefFun v)
    (p : Fin n → M) (d : M) (hlt : ∀ u < d, v (u :> p) < l)
    (hinc : ∀ u < d, ∀ u' < u, v (u' :> p) < v (u :> p)) :
    ∃ V, Pow Y d V ∧ ∀ u < d, znth V u = znth s (v (u :> p)) := by
  obtain ⟨V, hV, hl, h⟩ := DefFun.exists_code
    (f := fun w : Fin (n + 2) → M ↦ znth (w 1) (v (w 0 :> fun i ↦ w i.succ.succ)))
    (by show_definable [hv.comp]) (s :> p) d
  replace h : ∀ u < d, znth V u = znth s (v (u :> p)) := h
  subst hl
  refine ⟨V, ⟨⟨hV, fun i hi j hj ↦ ?_⟩, rfl, fun i hi ↦ ?_⟩, h⟩
  · rw [h i hi, h j (hj.trans hi)]
    exact hs.1.2 _ (by rw [hs.2.1]; exact hlt i hi) _ (hinc i hi j hj)
  · rw [h i hi]
    exact hs.2.2 _ (hlt i hi)

theorem Pow.exists_of_le {Y l l' s : M} (hs : Pow Y l s) (h : l' ≤ l) : ∃ s', Pow Y l' s' := by
  obtain ⟨V, hV, -⟩ := hs.exists_comp (v := fun w : Fin 1 → M ↦ w 0) (.proj 0) ![] l'
    (fun u hu ↦ hu.trans_le h) fun u hu u' hu' ↦ hu'
  exact ⟨V, hV⟩

/-- The codes of the elements of `[Y]^d` are bounded. -/
theorem Pow.lt_exp {Y d V : M} (h : Pow Y d V) : V < Exp.exp ⟪d, Y⟫ := by
  obtain ⟨h₁, rfl, h₃⟩ := h
  refine lt_exp_iff.mpr fun q hq ↦ ?_
  rw [← pair_unpair q] at hq ⊢
  have hi := h₁.1.lt_lh_of_mem hq
  rw [← h₁.1.znth_eq_of_mem hq]
  exact pair_lt_pair hi (lt_of_mem (h₃ _ hi))

/-! ### Ramsey's theorem -/

/-- The statement of Ramsey's theorem for the exponent `d` and for sets with `l₀` or `l₁` elements:
the number `R` is large enough. -/
def IsRamsey (d l₀ l₁ R : M) : Prop :=
  ∀ Y A₀ A₁ : M, (∃ s, Pow Y R s) → (∀ V, Pow Y d V → V ∈ A₀ ∨ V ∈ A₁) →
    ∃ Z, (∀ x ∈ Z, x ∈ Y) ∧ ((∃ s, Pow Z l₀ s) ∧ (∀ V, Pow Z d V → V ∈ A₀) ∨
      (∃ s, Pow Z l₁ s) ∧ ∀ V, Pow Z d V → V ∈ A₁)

/-- We add a new greatest element `a` to a homogeneous set `Z`. -/
theorem pow_insert {Z a A d m : M} (ha : ∀ x ∈ Z, x < a) (hA : ∀ V, Pow Z d V → V ⁀' a ∈ A)
    (hA' : ∀ V, Pow Z (d + 1) V → V ∈ A) (hs : ∃ s, Pow Z m s) :
    (∃ s, Pow (insert a Z) (m + 1) s) ∧ ∀ V, Pow (insert a Z) (d + 1) V → V ∈ A := by
  have hZ : ∀ x ∈ Z, x ∈ insert a Z := fun x hx ↦ mem_bitInsert_iff.mpr (.inr hx)
  constructor
  · obtain ⟨s, hs⟩ := hs
    exact ⟨s ⁀' a, (hs.mono hZ).seqCons (mem_insert a Z) fun i hi ↦ ha _ (hs.2.2 i hi)⟩
  · intro V hV
    obtain ⟨V', x, rfl, hV', hx, hVx⟩ := hV.exists_eq_seqCons
    have hxa : x ≤ a := (mem_bitInsert_iff.mp hx).elim le_of_eq fun h ↦ (ha x h).le
    have hV'' : Pow Z d V' := ⟨hV'.1, hV'.2.1, fun i hi ↦
      (mem_bitInsert_iff.mp (hV'.2.2 i hi)).resolve_left ((hVx i hi).trans_le hxa).ne⟩
    rcases mem_bitInsert_iff.mp hx with rfl | hx
    exacts [hA V' hV'', hA' _ (hV''.seqCons hx hVx)]

/-- One step of the induction, for one of the two colours: the set `Z₁` lies below `a`, and all
sequences `V ⁀' a` with `V ∈ [Z₁]^d` have the colour `A`. -/
theorem IsRamsey.step {d m l R Y Z₁ a A A' s : M} (hR : IsRamsey (d + 1) m l R)
    (hZ₁ : ∀ x ∈ Z₁, x ∈ Y ∧ x < a) (ha : a ∈ Y) (hs : Pow Z₁ R s)
    (hA : ∀ V, Pow Z₁ d V → V ⁀' a ∈ A)
    (hcov : ∀ V, Pow Y (d + 1) V → V ∈ A ∨ V ∈ A') :
    ∃ Z, (∀ x ∈ Z, x ∈ Y) ∧ ((∃ s, Pow Z (m + 1) s) ∧ (∀ V, Pow Z (d + 1) V → V ∈ A) ∨
      (∃ s, Pow Z l s) ∧ ∀ V, Pow Z (d + 1) V → V ∈ A') := by
  obtain ⟨Z, hZ, h⟩ := hR Z₁ A A' ⟨s, hs⟩ fun V hV ↦ hcov V (hV.mono fun x hx ↦ (hZ₁ x hx).1)
  rcases h with ⟨h₁, h₂⟩ | h
  · refine ⟨insert a Z, fun x hx ↦ ?_, .inl (pow_insert (fun x hx ↦ (hZ₁ x (hZ x hx)).2)
      (fun V hV ↦ hA V (hV.mono hZ)) h₂ h₁)⟩
    rcases mem_bitInsert_iff.mp hx with rfl | hx
    exacts [ha, (hZ₁ x (hZ x hx)).1]
  · exact ⟨Z, fun x hx ↦ (hZ₁ x (hZ x hx)).1, .inr h⟩

theorem IsRamsey.symm {d l₀ l₁ R : M} (h : IsRamsey d l₀ l₁ R) : IsRamsey d l₁ l₀ R :=
  fun Y A₀ A₁ hs hcov ↦ by
    obtain ⟨Z, hZ, h⟩ := h Y A₁ A₀ hs fun V hV ↦ (hcov V hV).symm
    exact ⟨Z, hZ, h.symm⟩

theorem isRamsey_zero_left (d l : M) : IsRamsey (d + 1) 0 l 0 := fun Y A₀ A₁ _ _ ↦
  ⟨0, by simp, .inl ⟨⟨∅, pow_zero_iff.mpr rfl⟩, fun V hV ↦ by
    simpa using hV.2.2 0 (by simp)⟩⟩

/-- **Fact 7.1 of the paper**, the finite Ramsey theorem. For all `d`, `l₀`, `l₁` there is an `R`
with the following property. If `Y` has at least `R` elements and `[Y]^d` is covered by two coded
sets `A₀` and `A₁`, then there is a set `Z ⊆ Y` that has at least `l₀` elements and `[Z]^d ⊆ A₀`, or
that has at least `l₁` elements and `[Z]^d ⊆ A₁`. -/
theorem exists_isRamsey (d : M) : ∀ l₀ l₁ : M, ∃ R, IsRamsey d l₀ l₁ R := by
  -- induction on `d`
  refine DefPred.ind (P := fun v : Fin 1 → M ↦ ∀ l₀ l₁ : M, ∃ R, IsRamsey (v 0) l₀ l₁ R)
    (by show_definable [IsRamsey, Pow, IsInc]) ![] (fun l₀ l₁ ↦ ⟨l₀ + l₁, ?_⟩)
      (fun d ih ↦ ?_) d
  · rintro Y A₀ A₁ ⟨s, hs⟩ hcov
    refine ⟨Y, fun _ h ↦ h, (hcov ∅ (pow_zero_iff.mpr rfl)).imp (fun h ↦ ⟨?_, ?_⟩)
      fun h ↦ ⟨?_, ?_⟩⟩
    · exact hs.exists_of_le le_self_add
    · exact fun V hV ↦ pow_zero_iff.mp hV ▸ h
    · exact hs.exists_of_le le_add_self
    · exact fun V hV ↦ pow_zero_iff.mp hV ▸ h
  · replace ih : ∀ l₀ l₁ : M, ∃ R, IsRamsey d l₀ l₁ R := ih
    -- induction on `l₀ + l₁`
    suffices h : ∀ t l₀ l₁ : M, l₀ + l₁ ≤ t → ∃ R, IsRamsey (d + 1) l₀ l₁ R from
      fun l₀ l₁ ↦ h (l₀ + l₁) l₀ l₁ le_rfl
    refine DefPred.ind (P := fun v : Fin 2 → M ↦ ∀ l₀ l₁ : M, l₀ + l₁ ≤ v 0 →
      ∃ R, IsRamsey (v 1 + 1) l₀ l₁ R) (by show_definable [IsRamsey, Pow, IsInc]) ![d]
        (fun l₀ l₁ hl ↦ ?_) fun t iht l₀ l₁ hl ↦ ?_
    · have : l₀ = 0 := nonpos_iff_eq_zero.mp (le_self_add.trans hl)
      subst this
      exact ⟨0, isRamsey_zero_left d l₁⟩
    · replace iht : ∀ l₀ l₁ : M, l₀ + l₁ ≤ t → ∃ R, IsRamsey (d + 1) l₀ l₁ R := iht
      replace hl : l₀ + l₁ ≤ t + 1 := hl
      change ∃ R, IsRamsey (d + 1) l₀ l₁ R
      rcases zero_or_succ l₀ with rfl | ⟨m₀, rfl⟩
      · exact ⟨0, isRamsey_zero_left d l₁⟩
      rcases zero_or_succ l₁ with rfl | ⟨m₁, rfl⟩
      · exact ⟨0, (isRamsey_zero_left d _).symm⟩
      obtain ⟨R₀, hR₀⟩ := iht m₀ (m₁ + 1) (by
        rw [add_right_comm] at hl
        exact le_of_add_le_add_right hl)
      obtain ⟨R₁, hR₁⟩ := iht (m₀ + 1) m₁ (by
        rw [← add_assoc] at hl
        exact le_of_add_le_add_right hl)
      obtain ⟨R, hR⟩ := ih R₀ R₁
      refine ⟨R + 1, ?_⟩
      rintro Y A₀ A₁ ⟨s, hs⟩ hcov
      -- the greatest element `a` of `s`, and the colouring of the sequences below `a`
      obtain ⟨s, a, rfl, hs, ha, hsa⟩ := hs.exists_eq_seqCons
      obtain ⟨Y₁, hY₁⟩ := DefPred.exists_code (P := fun v : Fin 2 → M ↦ v 0 ∈ v 1)
        (by show_definable) ![Y] a
      replace hY₁ (x : M) : x ∈ Y₁ ↔ x < a ∧ x ∈ Y := hY₁ x
      have hB (A : M) : ∃ B : M, ∀ V : M, Seq V → (V ∈ B ↔ V ⁀' a ∈ A) := by
        obtain ⟨B, hB⟩ := DefPred.exists_code (P := fun v : Fin 3 → M ↦ v 0 ⁀' v 1 ∈ v 2)
          (by show_definable) ![a, A] A
        exact ⟨B, fun V hV ↦ (hB V).trans
          (and_iff_right_of_imp fun h ↦ (Seq.lt_seqCons hV a).trans (lt_of_mem h))⟩
      obtain ⟨B₀, hB₀⟩ := hB A₀
      obtain ⟨B₁, hB₁⟩ := hB A₁
      have hY : ∀ x ∈ Y₁, x ∈ Y := fun x hx ↦ ((hY₁ x).mp hx).2
      obtain ⟨Z₁, hZ₁, h⟩ := hR Y₁ B₀ B₁
        ⟨s, hs.1, hs.2.1, fun i hi ↦ (hY₁ _).mpr ⟨hsa i hi, hs.2.2 i hi⟩⟩ fun V hV ↦ by
          rw [hB₀ V hV.1.1, hB₁ V hV.1.1]
          exact hcov _ ((hV.mono hY).seqCons ha fun i hi ↦ ((hY₁ _).mp (hV.2.2 i hi)).1)
      have hZ₁' (x : M) (hx : x ∈ Z₁) : x ∈ Y ∧ x < a := ((hY₁ x).mp (hZ₁ x hx)).symm
      rcases h with ⟨⟨s', hs'⟩, h⟩ | ⟨⟨s', hs'⟩, h⟩
      · exact hR₀.step hZ₁' ha hs' (fun V hV ↦ (hB₀ V hV.1.1).mp (h V hV)) hcov
      · obtain ⟨Z, hZ, h'⟩ := hR₁.symm.step hZ₁' ha hs'
          (fun V hV ↦ (hB₁ V hV.1.1).mp (h V hV)) fun V hV ↦ (hcov V hV).symm
        exact ⟨Z, hZ, h'.symm⟩

/-! ### Large sets -/

/-- **Definition 7.2 of the paper.** The set `D` of increasing sequences is **large** if for every
`k` there is a `d ≥ k` such that for every `l` there is a set `Y` with at least `l` elements and
`[Y]^d ⊆ D`. -/
def Large (D : M → Prop) : Prop :=
  ∀ k, ∃ d, k ≤ d ∧ ∀ l, ∃ Y, (∃ s, Pow Y l s) ∧ ∀ V, Pow Y d V → D V

theorem Large.mono {D D' : M → Prop} (h : Large D) (h' : ∀ V, D V → D' V) : Large D' :=
  fun k ↦ by
    obtain ⟨d, hd, h⟩ := h k
    refine ⟨d, hd, fun l ↦ ?_⟩
    obtain ⟨Y, hs, hY⟩ := h l
    exact ⟨Y, hs, fun V hV ↦ h' V (hY V hV)⟩

/-- The set of all increasing sequences is large. -/
theorem large_true : Large fun _ : M ↦ True := fun k ↦ ⟨k, le_rfl, fun l ↦ by
  -- the set of all numbers below `l`
  obtain ⟨Y, hY⟩ := DefPred.exists_code (P := fun v : Fin 1 → M ↦ v 0 = v 0) (by show_definable)
    ![] l
  obtain ⟨s, hs, hl, h⟩ := DefFun.exists_code (f := fun v : Fin 1 → M ↦ v 0) (.proj 0) ![] l
  replace h : ∀ i < l, znth s i = i := h
  refine ⟨Y, ⟨s, ⟨hs, fun i hi j hj ↦ ?_⟩, hl, fun i hi ↦ ?_⟩, fun _ _ ↦ trivial⟩
  · rw [hl] at hi
    rwa [h i hi, h j (hj.trans hi)]
  · rw [h i hi]
    exact (hY i).mpr ⟨hi, rfl⟩⟩

/-- **Lemma 7.3 of the paper.** If the union of two definable sets is large, then one of them is
large. -/
theorem Large.or {P Q : (Fin (n + 1) → M) → Prop} (hP : DefPred P) (hQ : DefPred Q)
    {p : Fin n → M} (h : Large fun V ↦ P (V :> p) ∨ Q (V :> p)) :
    (Large fun V ↦ P (V :> p)) ∨ Large fun V ↦ Q (V :> p) := by
  by_contra hcon
  obtain ⟨h₀, h₁⟩ := not_or.mp hcon
  simp only [Large, not_forall, not_exists, not_and] at h₀ h₁
  obtain ⟨k₀, h₀⟩ := h₀
  obtain ⟨k₁, h₁⟩ := h₁
  obtain ⟨d, hd, h⟩ := h (max k₀ k₁)
  obtain ⟨l₀, h₀⟩ := h₀ d ((le_max_left _ _).trans hd)
  obtain ⟨l₁, h₁⟩ := h₁ d ((le_max_right _ _).trans hd)
  obtain ⟨R, hR⟩ := exists_isRamsey d l₀ l₁
  obtain ⟨Y, hs, hY⟩ := h R
  have hcode {P : (Fin (n + 1) → M) → Prop} (hP : DefPred P) :
      ∃ A : M, ∀ V, Pow Y d V → (V ∈ A ↔ P (V :> p)) := by
    obtain ⟨A, hA⟩ := hP.exists_code p (Exp.exp ⟪d, Y⟫)
    exact ⟨A, fun V hV ↦ (hA V).trans (and_iff_right hV.lt_exp)⟩
  obtain ⟨A₀, hA₀⟩ := hcode hP
  obtain ⟨A₁, hA₁⟩ := hcode hQ
  obtain ⟨Z, hZ, h | h⟩ := hR Y A₀ A₁ hs fun V hV ↦ by
    rw [hA₀ V hV, hA₁ V hV]
    exact hY V hV
  · obtain ⟨V, hV, hV'⟩ := h₀ Z h.1
    exact hV' ((hA₀ V (hV.mono hZ)).mp (h.2 V hV))
  · obtain ⟨V, hV, hV'⟩ := h₁ Z h.1
    exact hV' ((hA₁ V (hV.mono hZ)).mp (h.2 V hV))

end P0031
