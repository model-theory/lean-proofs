module

public import Mathlib.Basic.Finite.Sigma
public import Mathlib.ModelTheory.Encoding
public import TauCeti.ModelTheory.Saturation.FiniteTypes

/-!
# Definable sets in saturated structures

Let `U` be a `κ`-saturated structure (`FirstOrder.Language.IsSaturated`, from TauCeti), and let `κ`
be infinite. In this file, *definable* means definable with parameters from `U`.

* `FirstOrder.Language.IsSaturated.exists_realize_of_finset`: a family of formulas `φᵢ(a, x)` with
  fewer than `κ` parameters `a`, in finitely many variables `x`, is realized if each finite part of
  it is.
* `FirstOrder.Language.IsSaturated.exists_forall_mem`: a family of fewer than `κ` definable sets has
  a common element if each finite part of it has one.
* `FirstOrder.Language.IsSaturated.le_mk_of_definable`: an infinite definable set has at least `κ`
  elements.
* `FirstOrder.Language.mk_definable_lt`: if `κ` is uncountable and larger than the language, then
  there are fewer than `κ` sets of `n`-tuples that are definable over a set `A` with fewer than `κ`
  elements. This does not need saturation.
-/

@[expose] public section

universe u v w

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {U : Type w} [L.Structure U] {κ : Cardinal.{w}}

namespace IsSaturated

/-- In a `κ`-saturated structure, a family of formulas in finitely many variables with fewer than
`κ` parameters is realized if each of its finite parts is. -/
theorem exists_realize_of_finset (hU : L.IsSaturated κ U) (hκ : ℵ₀ ≤ κ) {ι : Type w} (a : ι → U)
    (hι : #ι < κ) {n : ℕ} {γ : Type*} (φ : γ → L.Formula (ι ⊕ Fin n))
    (h : ∀ s : Finset γ, ∃ x : Fin n → U, ∀ k ∈ s, (φ k).Realize (Sum.elim a x)) :
    ∃ x : Fin n → U, ∀ k, (φ k).Realize (Sum.elim a x) := by
  classical
  let : (constantsOn ι).Structure U := constantsOn.structure a
  have key (ψ : L.Formula (ι ⊕ Fin n)) (x : Fin n → U) :
      (show L[[ι]].Formula (Fin n) from BoundedFormula.constantsVarsEquiv.symm ψ).Realize x ↔
        ψ.Realize (Sum.elim a x) := by
    have := BoundedFormula.realize_constantsVarsEquiv (M := U)
      (φ := BoundedFormula.constantsVarsEquiv.symm ψ) (v := x) (xs := default)
    rw [_root_.Equiv.apply_symm_apply] at this
    exact this.symm
  obtain ⟨x, hx⟩ := hU.realize_partial_fin hκ a hι
    (Set.range fun k => (show L[[ι]].Formula (Fin n) from
      BoundedFormula.constantsVarsEquiv.symm (φ k))) fun s hs => by
    obtain ⟨t, -, rfl⟩ := Finset.subset_set_image_iff.1 (Set.image_univ ▸ hs)
    obtain ⟨x, hx⟩ := h t
    refine ⟨x, fun ψ hψ => ?_⟩
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hψ
    exact (key _ x).2 (hx k hk)
  exact ⟨x, fun k => (key _ x).1 (hx _ ⟨k, rfl⟩)⟩

/-- In a `κ`-saturated structure, a family of fewer than `κ` definable sets has a common element if
each finite part of it has one. -/
theorem exists_forall_mem (hU : L.IsSaturated κ U) (hκ : ℵ₀ ≤ κ) {γ : Type w} (hγ : #γ < κ) {n : ℕ}
    {S : γ → Set (Fin n → U)} (hS : ∀ k, (univ : Set U).Definable L (S k))
    (h : ∀ s : Finset γ, ∃ x, ∀ k ∈ s, x ∈ S k) : ∃ x, ∀ k, x ∈ S k := by
  choose A _ hA using fun k => definable_iff_finitely_definable.1 (hS k)
  choose ψ hψ using fun k => definable_iff_exists_formula_sum.1 (hA k)
  -- The parameters are the parameters of all the sets `S k`.
  let a : (Σ k, (A k : Set U)) → U := fun p => p.2
  have hι : #(Σ k, (A k : Set U)) < κ := by
    rcases finite_or_infinite γ with hfin | hinf
    · exact (mk_lt_aleph0 _).trans_le hκ
    · refine lt_of_le_of_lt ?_ hγ
      rw [mk_sigma]
      calc sum (fun k => #(A k : Set U)) ≤ sum fun _ : γ => ℵ₀ :=
            sum_le_sum _ _ fun k => (mk_lt_aleph0 _).le
        _ = #γ := by rw [sum_const, lift_id, lift_id, mul_aleph0_eq (aleph0_le_mk γ)]
  have key (k : γ) (x : Fin n → U) :
      ((ψ k).relabel (Sum.map (Sigma.mk k) id)).Realize (Sum.elim a x) ↔ x ∈ S k := by
    refine Iff.trans ?_ (Set.ext_iff.1 (hψ k) x).symm
    rw [Formula.realize_relabel, mem_ofPred_eq]
    refine iff_of_eq (congrArg _ (funext fun i => ?_))
    rcases i with i | i <;> rfl
  simpa only [key] using hU.exists_realize_of_finset hκ a hι
    (fun k => (ψ k).relabel (Sum.map (Sigma.mk k) id)) (by simpa only [key] using h)

/-- In a `κ`-saturated structure, an infinite definable set has at least `κ` elements. -/
theorem le_mk_of_definable (hU : L.IsSaturated κ U) (hκ : ℵ₀ ≤ κ) {n : ℕ} {S : Set (Fin n → U)}
    (hS : (univ : Set U).Definable L S) (hinf : S.Infinite) : κ ≤ #S := by
  classical
  by_contra! hlt
  -- Otherwise some element of `S` is different from all elements of `S`.
  have hne (s : Fin n → U) : (univ : Set U).Definable L ({s}ᶜ : Set (Fin n → U)) := by
    refine Definable.compl ?_
    have h (i : Fin n) : (univ : Set U).Definable L {x : Fin n → U | x i = s i} :=
      definable_iff_exists_formula_sum.2
        ⟨(Term.var (Sum.inr i)).equal (Term.var (Sum.inl ⟨s i, mem_univ _⟩)), by ext x; simp⟩
    convert definable_iInter_of_finite h using 1
    ext x
    simp [funext_iff]
  obtain ⟨x, hx⟩ := hU.exists_forall_mem hκ (γ := Option S)
    (by rw [mk_option]; exact add_lt_of_lt hκ hlt (one_lt_aleph0.trans_le hκ))
    (S := fun o => o.elim S fun s => {(s : Fin n → U)}ᶜ)
    (fun o => by cases o with
      | none => exact hS
      | some s => exact hne s)
    fun t => by
      obtain ⟨x, hxS, hx⟩ := hinf.exists_notMem_finset ((Finset.eraseNone t).image Subtype.val)
      refine ⟨x, fun k hk => ?_⟩
      rcases k with _ | s
      · exact hxS
      · rintro rfl
        exact hx (Finset.mem_image_of_mem _ (Finset.mem_eraseNone.2 hk))
  exact hx (some ⟨x, hx none⟩) rfl

end IsSaturated

/-- There are fewer than `κ` sets of `n`-tuples that are definable over a set with fewer than `κ`
elements, if `κ` is uncountable and larger than the language. -/
theorem mk_definable_lt (hκ : ℵ₀ < κ) (hL : lift.{w} L.card < lift.{max u v} κ) {A : Set U}
    (hA : #A < κ) (n : ℕ) : #{X : Set (Fin n → U) // A.Definable L X} < κ := by
  choose φ hφ using fun X : {X : Set (Fin n → U) // A.Definable L X} =>
    definable_iff_exists_formula_sum.1 X.2
  have hinj : Function.Injective fun X => (⟨0, φ X⟩ : Σ k, L.BoundedFormula (A ⊕ Fin n) k) := by
    intro X Y hXY
    have hXY' : φ X = φ Y := eq_of_heq (Sigma.mk.inj hXY).2
    refine Subtype.ext ((hφ X).trans (Eq.trans ?_ (hφ Y).symm))
    rw [hXY']
  have hκ' : ℵ₀ < lift.{max u v w} κ := by simpa using hκ
  refine lift_lt.{w, max u v w}.1 (((lift_mk_le_lift_mk_of_injective hinj).trans
    (lift_le.2 BoundedFormula.card_le)).trans_lt ?_)
  simp only [lift_max, lift_aleph0, lift_add, lift_lift]
  refine max_lt hκ' (add_lt_of_lt hκ'.le ?_ ?_)
  · refine lift_lt.2 ?_
    rw [mk_sum, lift_uzero, mk_fin, lift_natCast]
    exact add_lt_of_lt hκ.le hA (natCast_lt_aleph0.trans hκ)
  · exact hL.trans_eq (congrFun lift_umax.{w, max u v}.symm κ)

end FirstOrder.Language
