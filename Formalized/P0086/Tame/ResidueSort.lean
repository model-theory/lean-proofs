module

public import Formalized.Common.Interpretation
public import Formalized.P0086.General.ValueElementary
public import Formalized.P0086.Tame.Elementary
import Formalized.Vendor.TauCeti.ModelTheory.Saturation.Supplement

/-!
# P0086: the residue field as a sort of a valued field

Let `V` be a valuation ring of the field `K`. For an element `x` of `K` let `residueOr V x` be the
residue of `x` if `x` lies in `V`, and `0` otherwise. We show that formulas of the language of rings
about the residues of elements of `V` are formulas of the language of valued fields about these
elements (`P0086.Tame.residueInterpretation`, `P0086.Tame.exists_realize_iff_residueOr`), and that
the residue field of a saturated valued field is saturated (`P0086.Tame.isSaturated_residueField`).
-/

@[expose] public section

open Cardinal FirstOrder FirstOrder.Language IsLocalRing MvPolynomial TauCeti ValuationSubring

universe w

namespace P0086.Tame

attribute [local instance] Ring.compatibleRingOfRing

section Residue

variable {K : Type*} [Field K] (V : ValuationSubring K) {x y : K}

open Classical in
/-- The residue of an element `x` of `V`; the value for the other elements is `0`. -/
noncomputable def residueOr (x : K) : ResidueField V :=
  if h : x ∈ V then residue V ⟨x, h⟩ else 0

theorem residueOr_of_mem (h : x ∈ V) : residueOr V x = residue V ⟨x, h⟩ :=
  dite_eq_left h

theorem residueOr_of_notMem (h : x ∉ V) : residueOr V x = 0 :=
  dite_eq_right h

theorem residueOr_coe (x : V) : residueOr V x = residue V x :=
  residueOr_of_mem V x.2

theorem exists_residueOr_eq (ρ : ResidueField V) : ∃ x ∈ V, residueOr V x = ρ := by
  obtain ⟨x, rfl⟩ := residue_surjective ρ
  exact ⟨x, x.2, residueOr_coe V x⟩

theorem residueOr_eq_iff (hx : x ∈ V) (hy : y ∈ V) :
    residueOr V x = residueOr V y ↔ V.valuation (x - y) < 1 := by
  rw [residueOr_of_mem V hx, residueOr_of_mem V hy, residue_eq_residue_iff]

theorem residueOr_eq_zero_iff (hx : x ∈ V) : residueOr V x = 0 ↔ V.valuation x < 1 := by
  rw [residueOr_of_mem V hx, residue_eq_zero_iff, valuation_lt_one_iff]

variable {V}

theorem residueOr_add (hx : x ∈ V) (hy : y ∈ V) :
    residueOr V (x + y) = residueOr V x + residueOr V y := by
  rw [residueOr_of_mem V hx, residueOr_of_mem V hy, residueOr_of_mem V (V.add_mem _ _ hx hy),
    ← map_add]
  rfl

theorem residueOr_mul (hx : x ∈ V) (hy : y ∈ V) :
    residueOr V (x * y) = residueOr V x * residueOr V y := by
  rw [residueOr_of_mem V hx, residueOr_of_mem V hy, residueOr_of_mem V (V.mul_mem _ _ hx hy),
    ← map_mul]
  rfl

theorem residueOr_neg (hx : x ∈ V) : residueOr V (-x) = -residueOr V x := by
  rw [residueOr_of_mem V hx, residueOr_of_mem V (V.neg_mem _ hx), ← map_neg]
  rfl

variable (V)

theorem residueOr_zero : residueOr V 0 = 0 :=
  (residueOr_of_mem V V.zero_mem).trans (map_zero _)

theorem residueOr_one : residueOr V 1 = 1 :=
  (residueOr_of_mem V V.one_mem).trans (map_one _)

end Residue

/-- The operations of the residue field are given by polynomials. -/
theorem exists_funMap_residueOr_eq {n : ℕ} (f : Language.ring.Functions n) :
    ∃ P : MvPolynomial (Fin n) ℤ, ∀ (K : Type w) [Field K] (V : ValuationSubring K) (x : Fin n → K),
      (∀ j, x j ∈ V) → aeval x P ∈ V ∧
        Structure.funMap f (fun j => residueOr V (x j)) = residueOr V (aeval x P) := by
  cases f with
  | add =>
    refine ⟨X 0 + X 1, fun K _ V x hx => ?_⟩
    rw [map_add, aeval_X, aeval_X, residueOr_add (hx 0) (hx 1)]
    exact ⟨V.add_mem _ _ (hx 0) (hx 1), Ring.CompatibleRing.funMap_add _⟩
  | mul =>
    refine ⟨X 0 * X 1, fun K _ V x hx => ?_⟩
    rw [map_mul, aeval_X, aeval_X, residueOr_mul (hx 0) (hx 1)]
    exact ⟨V.mul_mem _ _ (hx 0) (hx 1), Ring.CompatibleRing.funMap_mul _⟩
  | neg =>
    refine ⟨-X 0, fun K _ V x hx => ?_⟩
    rw [map_neg, aeval_X, residueOr_neg (hx 0)]
    exact ⟨V.neg_mem _ (hx 0), Ring.CompatibleRing.funMap_neg _⟩
  | zero =>
    refine ⟨0, fun K _ V x hx => ?_⟩
    rw [map_zero, residueOr_zero]
    exact ⟨V.zero_mem, Ring.CompatibleRing.funMap_zero _⟩
  | one =>
    refine ⟨1, fun K _ V x hx => ?_⟩
    rw [map_one, residueOr_one]
    exact ⟨V.one_mem, Ring.CompatibleRing.funMap_one _⟩

/-- It is a definable property that the value of a polynomial lies in the valuation ring. -/
theorem definable_aeval_mem {α : Type*} (P : MvPolynomial α ℤ) :
    ValuedFieldType.Definable.{w} fun F v => aeval v P ∈ F.ring :=
  (ValuedFieldType.definable_valuation_le P 1).congr fun F v => by
    rw [map_one, map_one, valuation_le_one_iff]

/-- It is a definable property that the value of a polynomial lies in the maximal ideal. -/
theorem definable_valuation_aeval_lt_one {α : Type*} (P : MvPolynomial α ℤ) :
    ValuedFieldType.Definable.{w} fun F v => F.ring.valuation (aeval v P) < 1 :=
  (ValuedFieldType.definable_valuation_lt P 1).congr fun F v => by rw [map_one, map_one]

/-- **The residue field is interpretable** in the valued field, uniformly for all valued fields. -/
noncomputable def residueInterpretation :
    UniformInterpretation valLang Language.ring
      (fun F : ValuedFieldType.{w} => (Empty.elim : Empty → F.carrier))
      (fun F => ResidueField F.ring) Unit where
  domain F := {x | x () ∈ F.ring}
  proj F x := residueOr F.ring (x ())
  surjOn F ρ _ := by
    obtain ⟨x, hx, h⟩ := exists_residueOr_eq F.ring ρ
    exact ⟨fun _ => x, hx, h⟩
  definable_domain := (definable_aeval_mem (X ())).congr fun F v => by rw [aeval_X]; rfl
  definable_eq := by
    refine (((definable_aeval_mem (X (Sum.inl ()))).and (definable_aeval_mem (X (Sum.inr ())))).and
      (definable_valuation_aeval_lt_one (X (Sum.inl ()) - X (Sum.inr ())))).congr fun F v => ?_
    rw [map_sub, aeval_X, aeval_X]
    exact and_congr_right fun h => (residueOr_eq_iff F.ring h.1 h.2).symm
  definable_fun {n} f := by
    obtain ⟨P, hP⟩ := exists_funMap_residueOr_eq.{w} f
    refine (((UniformlyDefinableOver.forall_finite fun j : Fin n =>
      definable_aeval_mem (X (Sum.inl (j, ())))).and (definable_aeval_mem (X (Sum.inr ())))).and
      (definable_valuation_aeval_lt_one
        (rename (fun j => Sum.inl (j, ())) P - X (Sum.inr ())))).congr fun F v => ?_
    simp only [map_sub, aeval_X, aeval_rename]
    refine and_congr_right fun h => ?_
    obtain ⟨h1, h2⟩ := hP F.carrier F.ring (v ∘ fun j => Sum.inl (j, ())) h.1
    exact (residueOr_eq_iff F.ring h1 h.2).symm.trans (iff_of_eq (congrArg (· = _) h2.symm))
  definable_rel R := isEmptyElim R

/-- A formula of the language of rings about the residues of elements of the valuation ring is a
formula of the language of valued fields about these elements. -/
theorem exists_realize_iff_of_forall_mem {α : Type*} (θ : Language.ring.Formula α) :
    ∃ χ : valLang.Formula α, ∀ (K : Type w) [Field K] (V : ValuationSubring K) (x : α → K),
      (∀ a, x a ∈ V) → (V.Realize χ x ↔ θ.Realize fun a => residueOr V (x a)) := by
  obtain ⟨χ, hχ⟩ := residueInterpretation.{w}.exists_formula θ
  refine ⟨χ.relabel (Sum.elim Prod.fst Empty.elim), fun K _ V x hx => ?_⟩
  refine Iff.trans ?_ (hχ ⟨K, V⟩ (fun a _ => x a) hx)
  let := V.valStructure
  refine (Formula.realize_relabel (φ := χ)).trans ?_
  refine iff_of_eq (congrArg (Formula.Realize χ) (funext ?_))
  rintro (p | e)
  exacts [rfl, e.elim]

/-- A formula of the language of rings about the residues of finitely many elements is a formula of
the language of valued fields about these elements. -/
theorem exists_realize_iff_residueOr {α : Type*} [Finite α] (θ : Language.ring.Formula α) :
    ∃ χ : valLang.Formula α, ∀ (K : Type w) [Field K] (V : ValuationSubring K) (x : α → K),
      V.Realize χ x ↔ θ.Realize fun a => residueOr V (x a) := by
  obtain ⟨χ, hχ⟩ := exists_realize_iff_of_forall_mem.{w} θ
  -- we replace the elements outside of the valuation ring by `0`
  have h1 : ValuedFieldType.Definable.{w} (α := α) fun F v => ∃ y : α → F.carrier,
      (∀ a, (v a ∈ F.ring ∧ F.ring.valuation (y a - v a) ≤ 0) ∨
        (¬ v a ∈ F.ring ∧ F.ring.valuation (y a) ≤ 0)) ∧ F.ring.Realize χ y := by
    refine UniformlyDefinableOver.exists_tuple (P := fun (F : ValuedFieldType.{w})
      (v : α ⊕ α → F.carrier) => (∀ a, (v (.inl a) ∈ F.ring ∧
        F.ring.valuation (v (.inr a) - v (.inl a)) ≤ 0) ∨ (¬ v (.inl a) ∈ F.ring ∧
          F.ring.valuation (v (.inr a)) ≤ 0)) ∧ F.ring.Realize χ (v ∘ Sum.inr)) ?_
    refine .and (.forall_finite fun a => .or (.and ?_ ?_) (.and (.not ?_) ?_)) ?_
    · exact (definable_aeval_mem (X (Sum.inl a))).congr fun F v => by rw [aeval_X]
    · exact (ValuedFieldType.definable_valuation_le (X (Sum.inr a) - X (Sum.inl a)) 0).congr
        fun F v => by simp only [map_sub, aeval_X, map_zero]
    · exact (definable_aeval_mem (X (Sum.inl a))).congr fun F v => by rw [aeval_X]
    · exact (ValuedFieldType.definable_valuation_le (X (Sum.inr a)) 0).congr
        fun F v => by simp only [aeval_X, map_zero]
    · exact (UniformlyDefinableOver.of_formula' (χ.relabel Sum.inr)).congr fun F v => by
        rw [Formula.realize_relabel]
        rfl
  obtain ⟨χ', hχ'⟩ := h1
  refine ⟨χ'.relabel (Sum.elim id Empty.elim), fun K _ V x => ?_⟩
  classical
  let := V.valStructure
  have h2 : V.Realize (χ'.relabel (Sum.elim id Empty.elim)) x ↔ _ :=
    (Formula.realize_relabel (φ := χ')).trans (Iff.trans (iff_of_eq (congrArg χ'.Realize
      (funext (by rintro (a | e); exacts [rfl, e.elim])))) (hχ' ⟨K, V⟩ x))
  let y (a : α) : K := if x a ∈ V then x a else 0
  have hy (a : α) : y a ∈ V := by
    by_cases ha : x a ∈ V
    · simp only [y, ite_eq_left ha, ha]
    · simp only [y, ite_eq_right ha, V.zero_mem]
  have hxy : (fun a => residueOr V (x a)) = fun a => residueOr V (y a) := by
    funext a
    by_cases ha : x a ∈ V
    · simp only [y, ite_eq_left ha]
    · simp only [y, ite_eq_right ha, residueOr_zero, residueOr_of_notMem V ha]
  rw [h2, hxy, ← hχ K V y hy]
  constructor
  · rintro ⟨y', h3, h4⟩
    obtain rfl : y' = y := funext fun a => by
      rcases h3 a with ⟨ha, h⟩ | ⟨ha, h⟩
      · simpa only [y, ite_eq_left ha, nonpos_iff_eq_zero, V.valuation.zero_iff, sub_eq_zero] using h
      · simpa only [y, ite_eq_right ha, nonpos_iff_eq_zero, V.valuation.zero_iff] using h
    exact h4
  · refine fun h3 => ⟨y, fun a => ?_, h3⟩
    by_cases ha : x a ∈ V
    · exact Or.inl ⟨ha, by simp only [y, ite_eq_left ha, sub_self, map_zero, le_refl]⟩
    · exact Or.inr ⟨ha, by simp only [y, ite_eq_right ha, map_zero, le_refl]⟩

variable {U : Type w} [Field U] {W : ValuationSubring U} {κ : Cardinal.{w}}

/-- **The residue field of a saturated valued field is saturated.** -/
theorem isSaturated_residueField (h : letI := W.valStructure; valLang.IsSaturated κ U)
    (hκ : ℵ₀ ≤ κ) : Language.ring.IsSaturated κ (ResidueField W) := by
  refine .of_forall_exists_realize fun {ι} ρ hι Φ hΦ => ?_
  choose a ha hρ using fun i => exists_residueOr_eq W (ρ i)
  choose χ hχ using fun θ : Language.ring.Formula (ι ⊕ Unit) =>
    exists_realize_iff_of_forall_mem.{w} θ
  have key (θ : Language.ring.Formula (ι ⊕ Unit)) {x : Unit → U} (hx : x () ∈ W) :
      W.Realize (χ θ) (Sum.elim a x) ↔
        θ.Realize (Sum.elim ρ fun _ => residueOr W (x ())) := by
    rw [hχ θ U W _ (by rintro (i | i); exacts [ha i, hx])]
    refine iff_of_eq (congrArg θ.Realize (funext ?_))
    rintro (i | i)
    exacts [hρ i, rfl]
  let := W.valStructure
  -- a formula that says that the new element lies in the valuation ring
  obtain ⟨θ₀, -, hθ₀⟩ := ValuationSubring.exists_isQF_realize_iff_valuation_le.{_, w}
    (X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) ℤ) 1
  have hθ₀' (x : Unit → U) : W.Realize θ₀ (Sum.elim a x) ↔ x () ∈ W := by
    rw [hθ₀ U W, map_one, map_one, aeval_X, Sum.elim_inr, valuation_le_one_iff]
  obtain ⟨x, hx⟩ := h.exists_forall_of_finset hκ (lift_lt.2 hι)
    (lift_mk_lt_of_finite (ι := Unit) hκ) a (Λ := Φ)
    (T := fun θ x => x () ∈ W ∧ W.Realize (χ θ.1) (Sum.elim a x))
    (fun θ => ⟨θ₀ ⊓ χ θ.1, fun x => by
      rw [Formula.realize_inf]
      exact and_congr_left' (hθ₀' x)⟩) fun s => by
    classical
    obtain ⟨σ, hσ⟩ := hΦ (s.map ⟨Subtype.val, Subtype.val_injective⟩) fun θ hθ => by
      obtain ⟨θ, -, rfl⟩ := Finset.mem_map.1 hθ
      exact θ.2
    obtain ⟨x, hx, rfl⟩ := exists_residueOr_eq W σ
    exact ⟨fun _ => x, fun θ hθ => ⟨hx, (key _ hx).2 (hσ _ (Finset.mem_map_of_mem _ hθ))⟩⟩
  by_cases hne : Φ.Nonempty
  · obtain ⟨θ₁, hθ₁⟩ := hne
    exact ⟨residueOr W (x ()), fun θ hθ => (key θ (hx ⟨θ₁, hθ₁⟩).1).1 (hx ⟨θ, hθ⟩).2⟩
  · exact ⟨0, fun θ hθ => absurd ⟨θ, hθ⟩ hne⟩

end P0086.Tame
