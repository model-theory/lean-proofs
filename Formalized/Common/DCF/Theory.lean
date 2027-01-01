module

public import Formalized.Common.DCF.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.ModelTheory.Algebra.Field.CharP

/-!
# The theory of differentially closed fields of characteristic zero

* `FirstOrder.Language.Theory.diffField`: the theory of differential fields of characteristic zero,
  in the language `diffLang` of differential rings.
* `FirstOrder.Language.Theory.dcf`: the theory of differentially closed fields of characteristic
  zero. Its axioms are those of `Theory.diffField` and Blum's axioms
  (`FirstOrder.Language.blumAxiom`).
* `FirstOrder.Language.model_dcf_iff`: the models of this theory are exactly the differentially
  closed fields in the sense of `IsDifferentiallyClosed`.
* `IsDifferentiallyClosed.isAlgClosed`: a differentially closed field is algebraically closed.
-/

@[expose] public section

namespace FirstOrder.Language

open Structure MvPolynomial

/-! ### Differential fields -/

/-- The formula `f(s) = 0` for a polynomial `f` with integer coefficients and a family `s` of
terms. -/
noncomputable def polyEqZero {α β : Type*} (f : FreeCommRing β) (s : β → diffLang.Term α) :
    diffLang.Formula α :=
  (Term.ofPoly f s).equal (Term.ofPoly 0 s)

/-- The axiom `δ (x + y) = δ x + δ y`. -/
noncomputable def derivAddAxiom : diffLang.Sentence :=
  Formula.iAlls (Fin 2) <|
    (Term.ofPoly (.of 0 + .of 1) fun i : Fin 2 => var (Sum.inr i)).deriv.equal
      (Term.ofPoly (.of 0 + .of 1) fun i : Fin 2 => (var (Sum.inr i)).deriv)

/-- The axiom `δ (x y) = x δ y + y δ x`. -/
noncomputable def derivMulAxiom : diffLang.Sentence :=
  Formula.iAlls (Fin 2) <|
    (Term.ofPoly (.of 0 * .of 1) fun i : Fin 2 => var (Sum.inr i)).deriv.equal
      (Term.ofPoly (.of (Sum.inl 0) * .of (Sum.inr 1) + .of (Sum.inl 1) * .of (Sum.inr 0)) <|
        Sum.elim (fun i : Fin 2 => var (Sum.inr i)) fun i : Fin 2 => (var (Sum.inr i)).deriv)

/-- The theory of differential fields of characteristic zero. -/
noncomputable def Theory.diffField : diffLang.Theory :=
  (LHom.sumInl : Language.ring →ᴸ diffLang).onTheory (Theory.fieldOfChar 0) ∪
    {derivAddAxiom, derivMulAxiom}

section DiffField

variable {M : Type*}

theorem realize_derivAddAxiom [CommRing M] [Ring.CompatibleRing M] [diffLang.Structure M]
    [(LHom.sumInl : Language.ring →ᴸ diffLang).IsExpansionOn M] :
    M ⊨ derivAddAxiom ↔ ∀ x y : M, funMap derivFunc ![x + y] =
      funMap derivFunc ![x] + funMap derivFunc ![y] := by
  simp only [Sentence.Realize, derivAddAxiom, Formula.realize_iAlls, Formula.realize_equal,
    Term.realize_deriv, Term.realize_ofPoly, Term.realize_var, Sum.elim_inr, map_add,
    FreeCommRing.lift_of]
  exact ⟨fun h x y => h ![x, y], fun h x => h _ _⟩

theorem realize_derivMulAxiom [CommRing M] [Ring.CompatibleRing M] [diffLang.Structure M]
    [(LHom.sumInl : Language.ring →ᴸ diffLang).IsExpansionOn M] :
    M ⊨ derivMulAxiom ↔ ∀ x y : M, funMap derivFunc ![x * y] =
      x * funMap derivFunc ![y] + y * funMap derivFunc ![x] := by
  simp only [Sentence.Realize, derivMulAxiom, Formula.realize_iAlls, Formula.realize_equal,
    Term.realize_deriv, Term.realize_ofPoly, Term.realize_var, Sum.elim_inr, Sum.elim_inl, map_add,
    map_mul, FreeCommRing.lift_of]
  exact ⟨fun h x y => h ![x, y], fun h x => h _ _⟩

/-- For a field with a derivation the theory `Theory.diffField` only says that the characteristic is
zero. -/
theorem model_diffField [Field M] (δ : Derivation ℤ M M) :
    letI := diffStructure δ
    M ⊨ Theory.diffField ↔ CharZero M := by
  let := Ring.compatibleRingOfRing M
  let := diffStructure δ
  have := isExpansionOn_diffStructure δ
  rw [Theory.diffField, Theory.model_union_iff, LHom.onTheory_model,
    Field.charP_iff_model_fieldOfChar]
  refine ⟨fun ⟨h, _⟩ => CharP.charP_to_charZero M, fun _ => ⟨inferInstance, ?_⟩⟩
  refine (Theory.model_iff _).2 ?_
  rintro φ (rfl | rfl)
  · exact realize_derivAddAxiom.2 fun x y => map_add δ x y
  · exact realize_derivMulAxiom.2 fun x y => δ.leibniz x y

/-- The models of `Theory.diffField` are the fields of characteristic zero with a derivation. -/
theorem model_diffField_iff [T : diffLang.Structure M] :
    M ⊨ Theory.diffField ↔
      ∃ (_ : Field M) (δ : Derivation ℤ M M), CharZero M ∧ T = diffStructure δ := by
  refine ⟨fun h => ?_, ?_⟩
  · let : Language.ring.Structure M := (LHom.sumInl : Language.ring →ᴸ diffLang).reduct M
    have : (LHom.sumInl : Language.ring →ᴸ diffLang).IsExpansionOn M :=
      LHom.isExpansionOn_reduct _ M
    rw [Theory.diffField, Theory.model_union_iff, LHom.onTheory_model, Theory.model_insert_iff,
      Theory.model_singleton_iff] at h
    obtain ⟨h, h1, h2⟩ := h
    have : M ⊨ Theory.field := h.mono Set.subset_union_left
    let := Field.fieldOfModelField M
    let := Field.compatibleRingOfModelField M
    have := Field.charP_of_model_fieldOfChar 0 M
    rw [realize_derivAddAxiom] at h1
    rw [realize_derivMulAxiom] at h2
    let δ : Derivation ℤ M M := Derivation.mk'
      (AddMonoidHom.mk' (fun x : M => funMap derivFunc ![x]) h1).toIntLinearMap h2
    have key {n : ℕ} (f : Language.ring.Functions n) (x : Fin n → M) :
        funMap (ringFunc f) x = funMap f x :=
      (LHom.sumInl : Language.ring →ᴸ diffLang).map_onFunction f x
    refine ⟨inferInstance, δ, CharP.charP_to_charZero M, eq_diffStructure δ T ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact fun x y => (key _ _).trans (Ring.CompatibleRing.funMap_add _)
    · exact fun x y => (key _ _).trans (Ring.CompatibleRing.funMap_mul _)
    · exact fun x => (key _ _).trans (Ring.CompatibleRing.funMap_neg _)
    · exact (key _ _).trans (Ring.CompatibleRing.funMap_zero _)
    · exact (key _ _).trans (Ring.CompatibleRing.funMap_one _)
    · exact fun _ => rfl
  · rintro ⟨_, δ, h, rfl⟩
    exact (model_diffField δ).2 h

end DiffField

/-! ### Blum's axioms -/

/-- The polynomial in the variables `X i` whose monomials are those in the finite set `s`, with a
variable for each coefficient. -/
noncomputable def genericPoly {σ : Type*} [Fintype σ] (s : Finset (σ →₀ ℕ)) :
    FreeCommRing (s ⊕ σ) :=
  ∑ d : s, .of (Sum.inl d) * ∏ i, .of (Sum.inr i) ^ d.1 i

/-- The polynomial with the coefficients `c d` at the monomials `d` in `s`. -/
noncomputable def polyOfCoeffs {σ R : Type*} [CommRing R] (s : Finset (σ →₀ ℕ)) (c : s → R) :
    MvPolynomial σ R :=
  ∑ d : s, monomial d.1 (c d)

section Poly

variable {σ R : Type*} [CommRing R] (s : Finset (σ →₀ ℕ))

theorem lift_genericPoly [Fintype σ] (c : s → R) (x : σ → R) :
    FreeCommRing.lift (Sum.elim c x) (genericPoly s) = eval x (polyOfCoeffs s c) := by
  simp only [genericPoly, polyOfCoeffs, map_sum, map_mul, map_prod, map_pow, FreeCommRing.lift_of,
    Sum.elim_inl, Sum.elim_inr, eval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _]

theorem coeff_polyOfCoeffs (c : s → R) (d : s) : (polyOfCoeffs s c).coeff d.1 = c d := by
  classical
  rw [polyOfCoeffs, coeff_sum, Finset.sum_eq_single d (fun e _ he => ?_) (by simp), coeff_monomial,
    ite_eq_left rfl]
  rw [coeff_monomial, ite_eq_right fun h => he (Subtype.ext h.symm)]

theorem polyOfCoeffs_coeff (p : MvPolynomial σ R) :
    (polyOfCoeffs p.support fun d => p.coeff d.1) = p := by
  rw [polyOfCoeffs, Finset.sum_coe_sort p.support fun d => monomial d (p.coeff d)]
  exact p.support_sum_monomial_coeff

end Poly

/-- **Blum's axiom** for differential polynomials with prescribed monomials. Let `s` and `t` be
finite sets of monomials in `x, δ x, …, δⁿ x` and in `x, δ x, …, δⁿ⁻¹ x`, let `d` be in `s` and `e`
in `t`. The axiom says: if `p` and `q` are differential polynomials whose monomials are in `s` and
in `t`, and if `d` has a nonzero coefficient in `p` and `e` has a nonzero coefficient in `q`, then
there is `x` with `p(x) = 0` and `q(x) ≠ 0`. This is used only if the variable `δⁿ x` occurs in `d`,
so that the order of `p` is `n`. -/
noncomputable def blumAxiom {n : ℕ} (s : Finset (Fin (n + 1) →₀ ℕ)) (t : Finset (Fin n →₀ ℕ))
    (d : s) (e : t) : diffLang.Sentence :=
  Formula.iAlls (s ⊕ t) <|
    (polyEqZero (.of ()) fun _ => var (Sum.inr (Sum.inl d))).not.imp <|
      (polyEqZero (.of ()) fun _ => var (Sum.inr (Sum.inr e))).not.imp <|
        Formula.iExs Unit <|
          polyEqZero (genericPoly s) (Sum.elim (fun d => var (Sum.inl (Sum.inr (Sum.inl d))))
            fun i => Term.deriv^[i] (var (Sum.inr ()))) ⊓
          (polyEqZero (genericPoly t) (Sum.elim (fun e => var (Sum.inl (Sum.inr (Sum.inr e))))
            fun i => Term.deriv^[i] (var (Sum.inr ())))).not

/-- The theory of differentially closed fields of characteristic zero: the axioms of differential
fields of characteristic zero, and all of Blum's axioms. -/
noncomputable def Theory.dcf : diffLang.Theory :=
  Theory.diffField ∪ {φ | ∃ (n : ℕ) (s : Finset (Fin (n + 1) →₀ ℕ)) (t : Finset (Fin n →₀ ℕ))
    (d : s) (e : t), 0 < d.1 (Fin.last n) ∧ φ = blumAxiom s t d e}

section DCF

variable {K : Type*}

theorem realize_polyEqZero {R : Type*} [CommRing R] (δ : Derivation ℤ R R) {α β : Type*}
    (f : FreeCommRing β) (s : β → diffLang.Term α) (v : α → R) :
    letI := diffStructure δ
    (polyEqZero f s).Realize v ↔ FreeCommRing.lift (fun b => (s b).realize v) f = 0 := by
  let := diffStructure δ
  rw [polyEqZero, Formula.realize_equal, realize_ofPoly, realize_ofPoly, map_zero]

theorem realize_blumAxiom {R : Type*} [CommRing R] (δ : Derivation ℤ R R) {n : ℕ}
    (s : Finset (Fin (n + 1) →₀ ℕ)) (t : Finset (Fin n →₀ ℕ)) (d : s) (e : t) :
    letI := diffStructure δ
    R ⊨ blumAxiom s t d e ↔ ∀ (c : s → R) (c' : t → R), c d ≠ 0 → c' e ≠ 0 →
      ∃ b : R, eval (fun i : Fin (n + 1) => (⇑δ)^[i] b) (polyOfCoeffs s c) = 0 ∧
        eval (fun i : Fin n => (⇑δ)^[i] b) (polyOfCoeffs t c') ≠ 0 := by
  let := diffStructure δ
  have key (c : s ⊕ t → R) (b : Unit → R) {k : ℕ} (u : Finset (Fin k →₀ ℕ)) (g : u → s ⊕ t) :
      (polyEqZero (genericPoly u) (Sum.elim (fun d => var (Sum.inl (Sum.inr (g d))))
        fun i => Term.deriv^[i] (var (Sum.inr ())))).Realize
          (Sum.elim (Sum.elim (default : Empty → R) c) b) ↔
        eval (fun i : Fin k => (⇑δ)^[i] (b ())) (polyOfCoeffs u (c ∘ g)) = 0 := by
    rw [realize_polyEqZero, ← lift_genericPoly]
    refine Eq.congr (congrArg (fun v => FreeCommRing.lift v _) ?_) rfl
    funext i
    rcases i with i | i
    · rfl
    · exact realize_iterate_deriv δ _ _ _
  have h0 (c : s ⊕ t → R) (x : s ⊕ t) :
      (polyEqZero (.of ()) fun _ : Unit => var (Sum.inr x)).Realize
        (Sum.elim (default : Empty → R) c) ↔ c x = 0 := by
    rw [realize_polyEqZero, FreeCommRing.lift_of]
    rfl
  rw [Sentence.Realize, blumAxiom, Formula.realize_iAlls]
  simp only [Formula.realize_imp, Formula.realize_not, Formula.realize_iExs, Formula.realize_inf,
    h0]
  refine ⟨fun h c c' hd he => ?_, fun h c hd he => ?_⟩
  · obtain ⟨b, h1, h2⟩ := h (Sum.elim c c') hd he
    exact ⟨b (), (key (Sum.elim c c') b s Sum.inl).1 h1,
      mt (key (Sum.elim c c') b t Sum.inr).2 h2⟩
  · obtain ⟨b, h1, h2⟩ := h (c ∘ Sum.inl) (c ∘ Sum.inr) hd he
    exact ⟨fun _ => b, (key c (fun _ => b) s Sum.inl).2 h1,
      mt (key c (fun _ => b) t Sum.inr).1 h2⟩

/-- A field with a derivation is a model of `Theory.dcf` if and only if it is a differentially
closed field of characteristic zero. -/
theorem model_dcf [Field K] (δ : Derivation ℤ K K) :
    letI := diffStructure δ
    K ⊨ Theory.dcf ↔ IsDifferentiallyClosed δ := by
  let := diffStructure δ
  rw [Theory.dcf, Theory.model_union_iff]
  refine ⟨fun ⟨h, h'⟩ => ⟨(model_diffField δ).1 h, fun n p q hp hq => ?_⟩, fun h => ?_⟩
  · obtain ⟨d, hd, hd'⟩ : ∃ d ∈ p.support, 0 < d (Fin.last n) := by
      rw [degreeOf_eq_sup, Finset.lt_sup_iff] at hp
      exact hp
    obtain ⟨e, he⟩ := support_nonempty.2 hq
    obtain ⟨b, h1, h2⟩ := (realize_blumAxiom δ p.support q.support ⟨d, hd⟩ ⟨e, he⟩).1
      ((Theory.model_iff _).1 h' _ ⟨n, _, _, _, _, hd', rfl⟩) (fun d => p.coeff d.1)
      (fun e => q.coeff e.1) (mem_support_iff.1 hd) (mem_support_iff.1 he)
    rw [polyOfCoeffs_coeff] at h1 h2
    exact ⟨b, h1, h2⟩
  · refine ⟨(model_diffField δ).2 h.charZero, (Theory.model_iff _).2 ?_⟩
    rintro φ ⟨n, s, t, d, e, hd, rfl⟩
    refine (realize_blumAxiom δ s t d e).2 fun c c' hc hc' => h.exists_root n _ _ ?_ ?_
    · refine hd.trans_le (monomial_le_degreeOf _ (mem_support_iff.2 ?_))
      rwa [coeff_polyOfCoeffs]
    · refine ne_zero_iff.2 ⟨e, ?_⟩
      rwa [coeff_polyOfCoeffs]

/-- **The models of `Theory.dcf` are exactly the differentially closed fields** of characteristic
zero. -/
theorem model_dcf_iff [T : diffLang.Structure K] :
    K ⊨ Theory.dcf ↔
      ∃ (_ : Field K) (δ : Derivation ℤ K K), IsDifferentiallyClosed δ ∧ T = diffStructure δ := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨_, δ, _, rfl⟩ := model_diffField_iff.1 (h.mono Set.subset_union_left)
    exact ⟨_, δ, (model_dcf δ).1 h, rfl⟩
  · rintro ⟨_, δ, h, rfl⟩
    exact (model_dcf δ).2 h

end DCF

end FirstOrder.Language

/-- A differentially closed field is algebraically closed. -/
theorem IsDifferentiallyClosed.isAlgClosed {K : Type*} [Field K] {δ : Derivation ℤ K K}
    (h : IsDifferentiallyClosed δ) : IsAlgClosed K := by
  refine IsAlgClosed.of_exists_root K fun p _ hp => ?_
  let P : MvPolynomial (Fin 1) K := (MvPolynomial.finSuccEquiv K 0).symm (p.map MvPolynomial.C)
  have hP : MvPolynomial.finSuccEquiv K 0 P = p.map MvPolynomial.C := AlgEquiv.apply_symm_apply _ _
  obtain ⟨b, hb, -⟩ := h.exists_root 0 P 1 (by
    rw [Fin.last_zero, ← MvPolynomial.natDegree_finSuccEquiv, hP,
      Polynomial.natDegree_map_eq_of_injective (MvPolynomial.C_injective _ _)]
    exact hp.natDegree_pos) one_ne_zero
  refine ⟨b, ?_⟩
  rw [show (fun i : Fin (0 + 1) => (⇑δ)^[i] b) = Fin.cons b Fin.elim0 from
    funext fun i => Fin.cases rfl (fun j => j.elim0) i, MvPolynomial.eval_eq_eval_mv_eval', hP,
    Polynomial.map_map,
    show (MvPolynomial.eval _).comp MvPolynomial.C = RingHom.id K from
      RingHom.ext fun _ => MvPolynomial.eval_C _, Polynomial.map_id] at hb
  exact hb
