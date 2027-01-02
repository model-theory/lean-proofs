module

public import Formalized.P0096.Extend
public import Formalized.P0096.Statement

/-!
# P0096: formulas of the language of rings

Proposition 6.6 of the paper on P0096: an embedding with a strong image, whose domain is also
strong, preserves the truth of all formulas of the language of rings.

Truth in a subfield `K` of `Ω` is written as a predicate `P0096.Sat K` on tuples in `Ω`, in which
the quantifiers run over `K`. By `P0096.realize_iff_sat` this is the same as truth in the ring `K`.

## Main statements

* `P0096.sat_germ`: the theorem of Łoś for this predicate.
* `P0096.StrongEmb.sat_iff`: Proposition 6.6 of the paper.
-/

@[expose] public section

namespace P0096

open MvPolynomial Filter FirstOrder Language

/-! ### Terms and formulas -/

theorem exists_termPoly {β : Type*} (t : Language.ring.Term β) : ∃ p : MvPolynomial β ℤ,
    ∀ (R : Type) [CommRing R] [FirstOrder.Ring.CompatibleRing R] (v : β → R),
      t.realize v = aeval v p := by
  induction t with
  | var b => exact ⟨X b, fun R _ _ v ↦ by simp⟩
  | func f ts ih =>
    choose p hp using ih
    cases f with
    | add =>
      refine ⟨p 0 + p 1, fun R _ _ v ↦ ?_⟩
      rw [map_add, ← hp 0 R v, ← hp 1 R v, ← FirstOrder.Ring.realize_add]
      rw [FirstOrder.Ring.add_def]
      simp only [Functions.apply₂, Term.realize]
      congr 1
      funext i
      fin_cases i <;> rfl
    | mul =>
      refine ⟨p 0 * p 1, fun R _ _ v ↦ ?_⟩
      rw [map_mul, ← hp 0 R v, ← hp 1 R v, ← FirstOrder.Ring.realize_mul]
      rw [FirstOrder.Ring.mul_def]
      simp only [Functions.apply₂, Term.realize]
      congr 1
      funext i
      fin_cases i <;> rfl
    | neg =>
      refine ⟨-p 0, fun R _ _ v ↦ ?_⟩
      rw [map_neg, ← hp 0 R v, ← FirstOrder.Ring.realize_neg]
      rw [FirstOrder.Ring.neg_def]
      simp only [Functions.apply₁, Term.realize]
      congr 1
      funext i
      fin_cases i
      rfl
    | zero =>
      refine ⟨0, fun R _ _ v ↦ ?_⟩
      rw [map_zero, ← FirstOrder.Ring.realize_zero v, FirstOrder.Ring.zero_def]
      simp only [Constants.term, Term.realize]
      congr 1
      funext i
      exact i.elim0
    | one =>
      refine ⟨1, fun R _ _ v ↦ ?_⟩
      rw [map_one, ← FirstOrder.Ring.realize_one v, FirstOrder.Ring.one_def]
      simp only [Constants.term, Term.realize]
      congr 1
      funext i
      exact i.elim0

/-- The polynomial of a term. -/
noncomputable def termPoly {β : Type*} (t : Language.ring.Term β) : MvPolynomial β ℤ :=
  (exists_termPoly t).choose

theorem realize_term {β : Type*} (t : Language.ring.Term β) (R : Type) [CommRing R]
    [FirstOrder.Ring.CompatibleRing R] (v : β → R) : t.realize v = aeval v (termPoly t) :=
  (exists_termPoly t).choose_spec R v

variable {Ω Ω' : Type} [Field Ω] [Field Ω'] {α : Type*}

/-- Truth of a formula in the subfield `K`, for tuples in `Ω`. The quantifiers run over `K`. -/
def Sat (K : Subfield Ω) :
    ∀ {m : ℕ}, Language.ring.BoundedFormula α m → (α → Ω) → (Fin m → Ω) → Prop
  | _, .falsum, _, _ => False
  | _, .equal t₁ t₂, v, xs =>
    aeval (Sum.elim v xs) (termPoly t₁) = aeval (Sum.elim v xs) (termPoly t₂)
  | _, .rel _ _, _, _ => False
  | _, .imp φ ψ, v, xs => Sat K φ v xs → Sat K ψ v xs
  | _, .all φ, v, xs => ∀ x ∈ K, Sat K φ v (Fin.snoc xs x)

theorem aeval_coe {σ : Type*} {K : Subfield Ω} (x : σ → K) (p : MvPolynomial σ ℤ) :
    aeval (fun i ↦ (x i : Ω)) p = (aeval x p : K) := aeval_hom K.subtype x p

/-- Truth in the ring `K`. -/
theorem realize_iff_sat (K : Subfield Ω) [FirstOrder.Ring.CompatibleRing K] {m : ℕ}
    (φ : Language.ring.BoundedFormula α m) (v : α → K) (xs : Fin m → K) :
    φ.Realize v xs ↔ Sat K φ (fun i ↦ (v i : Ω)) (fun i ↦ (xs i : Ω)) := by
  induction φ with
  | falsum => exact Iff.rfl
  | equal t₁ t₂ =>
    have h1 : (Sum.elim (fun i ↦ (v i : Ω)) fun i ↦ (xs i : Ω)) =
        fun i ↦ ((Sum.elim v xs i : K) : Ω) := by
      funext i
      rcases i with i | i <;> rfl
    simp only [Sat, h1, aeval_coe]
    rw [Subtype.coe_inj, ← realize_term, ← realize_term]
    exact Iff.rfl
  | rel R ts => exact R.elim
  | imp φ ψ ih₁ ih₂ =>
    rw [BoundedFormula.realize_imp, ih₁, ih₂]
    exact Iff.rfl
  | all φ ih =>
    rw [BoundedFormula.realize_all]
    have h1 : ∀ a : K, (fun i ↦ ((Fin.snoc xs a : Fin _ → K) i : Ω)) =
        Fin.snoc (fun i ↦ (xs i : Ω)) (a : Ω) := fun a ↦
      Fin.comp_snoc (fun x : K ↦ (x : Ω)) xs a
    constructor
    · intro h x hx
      have h2 := (ih _).1 (h ⟨x, hx⟩)
      rwa [h1] at h2
    · intro h a
      rw [ih, h1]
      exact h a a.2

/-! ### Ultrapowers -/

section Germ

variable {ι : Type} {U : Ultrafilter ι}

/-- The theorem of Łoś. -/
theorem sat_germ (K : Subfield Ω) {m : ℕ} (φ : Language.ring.BoundedFormula α m)
    (v : α → ι → Ω) (xs : Fin m → ι → Ω) :
    Sat (prodField U fun _ ↦ K) φ (fun j ↦ germ U (v j)) (fun j ↦ germ U (xs j)) ↔
      ∀ᶠ i in U, Sat K φ (fun j ↦ v j i) (fun j ↦ xs j i) := by
  induction φ with
  | falsum => exact ⟨False.elim, fun h ↦ h.exists.elim fun _ h ↦ h⟩
  | equal t₁ t₂ =>
    have h1 : (Sum.elim (fun j ↦ germ U (v j)) fun j ↦ germ U (xs j)) =
        fun j ↦ germ U (Sum.elim v xs j) := by
      funext i
      rcases i with i | i <;> rfl
    have h2 : ∀ i, (Sum.elim (fun j ↦ v j i) fun j ↦ xs j i) = fun j ↦ Sum.elim v xs j i := by
      intro i
      funext j
      rcases j with j | j <;> rfl
    simp only [Sat, h1, h2, aeval_germ]
    exact germ_eq
  | rel R ts => exact R.elim
  | imp φ ψ ih₁ ih₂ =>
    simp only [Sat]
    rw [ih₁, ih₂, Ultrafilter.eventually_imp]
  | all φ ih =>
    have h1 : ∀ f : ι → Ω, (fun j ↦ germ U ((Fin.snoc xs f : Fin _ → ι → Ω) j)) =
        Fin.snoc (fun j ↦ germ U (xs j)) (germ U f) := fun f ↦ Fin.comp_snoc (germ U) xs f
    have h2 : ∀ (f : ι → Ω) (i : ι), (fun j ↦ (Fin.snoc xs f : Fin _ → ι → Ω) j i) =
        Fin.snoc (fun j ↦ xs j i) (f i) := fun f i ↦
      Fin.comp_snoc (fun x : ι → Ω ↦ x i) xs f
    simp only [Sat]
    constructor
    · intro h
      by_contra h3
      rw [← Ultrafilter.eventually_not] at h3
      have h4 : ∀ i, ∃ x : Ω, x ∈ K ∧ ((∃ y ∈ K, ¬ Sat K φ (fun j ↦ v j i)
          (Fin.snoc (fun j ↦ xs j i) y)) → ¬ Sat K φ (fun j ↦ v j i)
          (Fin.snoc (fun j ↦ xs j i) x)) := by
        intro i
        by_cases h5 : ∃ y ∈ K, ¬ Sat K φ (fun j ↦ v j i) (Fin.snoc (fun j ↦ xs j i) y)
        · obtain ⟨y, hy, hy'⟩ := h5
          exact ⟨y, hy, fun _ ↦ hy'⟩
        · exact ⟨0, K.zero_mem, fun h6 ↦ absurd h6 h5⟩
      choose f hf hf' using h4
      have h5 := h (germ U f) (germ_mem_prodField.2 (Eventually.of_forall hf))
      rw [← h1, ih] at h5
      obtain ⟨i, h6, h7⟩ := (h5.and h3).exists
      rw [h2] at h6
      push Not at h7
      exact hf' i h7 h6
    · intro h x hx
      obtain ⟨f, hf, rfl⟩ := exists_rep hx
      rw [← h1, ih]
      refine h.mono fun i hi ↦ ?_
      rw [h2]
      exact hi (f i) (hf i)

theorem sat_cst {n : ℕ} (M : HField n Ω) {m : ℕ} (φ : Language.ring.BoundedFormula α m)
    (v : α → Ω) (xs : Fin m → Ω) :
    Sat (M.up U).K φ (fun j ↦ cst U (v j)) (fun j ↦ cst U (xs j)) ↔ Sat M.K φ v xs := by
  refine (sat_germ M.K φ (fun j _ ↦ v j) (fun j _ ↦ xs j)).trans ?_
  simp

end Germ

/-! ### Embeddings -/

theorem strong_self {G : GeneralTypeFacts} {n : ℕ} {M : HField n Ω} {k₀ : Subfield Ω}
    (h : IsModel G k₀ M) : Strong G M M.K M.k M.vert := by
  refine ⟨le_rfl, subset_rfl, h.B_le, le_rfl, LinDisj.refl_right _ _, ?_⟩
  rw [sup_eq_left.2 h.B_le]
  exact GeneralTypeCore.Adm.refl _

/-- Proposition 6.6 of the paper: embeddings with strong domain and strong image preserve the truth
of formulas of the language of rings. -/
theorem StrongEmb.sat_iff {G : GeneralTypeFacts} {n m : ℕ}
    (φ : Language.ring.BoundedFormula α m) :
    ∀ {Ω Ω' : Type} [Field Ω] [Field Ω'] [CharZero Ω] [CharZero Ω'] [IsAlgClosed Ω]
      [IsAlgClosed Ω'] {k₀ : Subfield Ω} {k₀' : Subfield Ω'} [IsAlgClosed k₀] [IsAlgClosed k₀']
      {M : HField n Ω} {M' : HField n Ω'} {A kS : Subfield Ω} {VS : Set Ω} {g : Ω → Ω'},
      IsModel G k₀ M → IsModel G k₀' M' → Strong G M A kS VS → StrongEmb G M M' A kS VS g →
      ∀ (v : α → Ω) (xs : Fin m → Ω), (∀ j, v j ∈ A) → (∀ j, xs j ∈ A) →
        (Sat M.K φ v xs ↔ Sat M'.K φ (fun j ↦ g (v j)) (fun j ↦ g (xs j))) := by
  induction φ with
  | falsum => exact fun _ _ _ _ _ _ _ _ ↦ Iff.rfl
  | equal t₁ t₂ =>
    intro Ω Ω' _ _ _ _ _ _ k₀ k₀' _ _ M M' A kS VS g h h' hS hg v xs hv hxs
    have h1 : ∀ j, Sum.elim v xs j ∈ A := by rintro (j | j); exacts [hv j, hxs j]
    have h2 : (Sum.elim (fun j ↦ g (v j)) fun j ↦ g (xs j)) = fun j ↦ g (Sum.elim v xs j) := by
      funext j
      rcases j with j | j <;> rfl
    have h3 := hg.hom.toSubring.aeval_eq h1
    simp only [Sat, h2]
    rw [h3, h3]
    exact ⟨fun h ↦ congrArg g h, fun h ↦ hg.hom.injOn (aeval_mem_subfield h1 _)
      (aeval_mem_subfield h1 _) h⟩
  | rel R ts => exact R.elim
  | imp φ ψ ih₁ ih₂ =>
    intro Ω Ω' _ _ _ _ _ _ k₀ k₀' _ _ M M' A kS VS g h h' hS hg v xs hv hxs
    simp only [Sat]
    rw [ih₁ h h' hS hg v xs hv hxs, ih₂ h h' hS hg v xs hv hxs]
  | @all m φ ih =>
    have key : ∀ {Ω Ω' : Type} [Field Ω] [Field Ω'] [CharZero Ω] [CharZero Ω'] [IsAlgClosed Ω]
        [IsAlgClosed Ω'] {k₀ : Subfield Ω} {k₀' : Subfield Ω'} [IsAlgClosed k₀] [IsAlgClosed k₀']
        {M : HField n Ω} {M' : HField n Ω'} {A kS : Subfield Ω} {VS : Set Ω} {g : Ω → Ω'},
        IsModel G k₀ M → IsModel G k₀' M' → Strong G M A kS VS → StrongEmb G M M' A kS VS g →
        ∀ (v : α → Ω) (xs : Fin m → Ω), (∀ j, v j ∈ A) → (∀ j, xs j ∈ A) →
          Sat M'.K φ.all (fun j ↦ g (v j)) (fun j ↦ g (xs j)) → Sat M.K φ.all v xs := by
      intro Ω Ω' _ _ _ _ _ _ k₀ k₀' _ _ M M' A kS VS g h h' hS hg v xs hv hxs hsat x hx
      obtain ⟨ι₁, U₁, ψ₁, hψ₁, h1⟩ := hg.extend_base h h' hS
      obtain ⟨ι₂, U₂, ψ₂, hψ₂, h2⟩ := hψ₁.extend_field h (h'.up U₁) hS.adm
      have h3 : ∀ x ∈ A, ψ₂ x = cst U₂ (cst U₁ (g x)) := fun x hx ↦ by
        rw [h2 x ((le_sup_left : A ≤ A ⊔ M.B) hx), h1 x hx]
      have h4 : ∀ j, (Fin.snoc xs x : Fin (m + 1) → Ω) j ∈ M.K := by
        intro j
        refine Fin.lastCases ?_ (fun j ↦ ?_) j
        · simpa using hx
        · simpa using hS.le (hxs j)
      rw [ih h ((h'.up U₁).up U₂) (strong_self h) hψ₂ v _ (fun j ↦ hS.le (hv j)) h4]
      have h5 : (fun j ↦ ψ₂ ((Fin.snoc xs x : Fin (m + 1) → Ω) j)) =
          Fin.snoc (fun j ↦ cst U₂ (cst U₁ (g (xs j)))) (ψ₂ x) := by
        refine (Fin.comp_snoc ψ₂ xs x).trans ?_
        congr 1
        exact funext fun j ↦ h3 _ (hxs j)
      have h6 : (fun j ↦ ψ₂ (v j)) = fun j ↦ cst U₂ (cst U₁ (g (v j))) :=
        funext fun j ↦ h3 _ (hv j)
      rw [h5, h6]
      have h7 := (sat_cst (U := U₂) (M'.up U₁) φ.all _ _).2
        ((sat_cst (U := U₁) M' φ.all _ _).2 hsat)
      exact h7 (ψ₂ x) (hψ₂.strong.le (apply_mem_img ψ₂ hx))
    intro Ω Ω' _ _ _ _ _ _ k₀ k₀' _ _ M M' A kS VS g h h' hS hg v xs hv hxs
    refine ⟨fun hsat ↦ ?_, key h h' hS hg v xs hv hxs⟩
    obtain ⟨f, hf, hfg⟩ := hg.symm h' hS
    refine key h' h hg.strong hf _ _ (fun j ↦ apply_mem_img g (hv j))
      (fun j ↦ apply_mem_img g (hxs j)) ?_
    simpa only [hfg _ (hv _), hfg _ (hxs _)] using hsat

end P0096
