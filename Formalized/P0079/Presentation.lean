module

public import Mathlib.Algebra.Group.Ext
public import Formalized.Common.UniformlyDefinable
public import Formalized.P0079.Action
public import Formalized.P0079.Theory

/-!
# P0079: spaces with an action of a group as models of a theory

Let `G` be a group. The infinite nondegenerate spaces with an action of `G` by isometries
(`Formalized.P0079.Action`) are the models of a theory. There is more than one natural choice of the
language: one can use symbols for generators of `G`, or one can build the language in steps, with
one more automorphism in every step. The following notions treat all of them at once.

* `Signature G L`: the symbols of the language `L` are `0`, `+`, `one`, and symbols for functions of
  one variable that stand for generators of `G`.
* `Signature.Represents F`: the given `L`-structure on a space is the one that belongs to the form
  and the action of `F`; `one x y` means that `B x y = 1`.
* `Presentation G L`: such a signature together with a theory `T` whose models are the infinite
  nondegenerate spaces with an action of `G`.

The file shows that embeddings of spaces are embeddings of structures and conversely
(`Signature.Represents.toEmbedding`, `Signature.Represents.exists_isEmbedding`), that the terms of
the language are the linear expressions with coefficients in the group algebra `k[G]`
(`Signature.exists_form`), and that finite patterns are first-order
(`Presentation.definable_satisfies`).
-/

@[expose] public noncomputable section

namespace P0079

open FirstOrder Language Structure MonoidAlgebra FormAction

variable {G : Type} [Group G] {L : Language.{0, 0}}

/-- The symbols of the language `L` are `0`, `+`, a relation symbol `one` with two arguments, and
function symbols `aut s` with one argument, for generators `gen s` of the group `G`. -/
structure Signature (G : Type) [Group G] (L : Language.{0, 0}) where
  /-- The symbol `0`. -/
  zero : L.Functions 0
  /-- The symbol `+`. -/
  add : L.Functions 2
  /-- The relation symbol `one`. -/
  one : L.Relations 2
  /-- The names of the generators of the group. -/
  Gen : Type
  /-- The symbols for the generators. -/
  aut : Gen → L.Functions 1
  /-- The generators. -/
  gen : Gen → G
  closure_range_gen : Subgroup.closure (Set.range gen) = ⊤
  function_cases : ∀ {P : ∀ n, L.Functions n → Prop}, P 0 zero → P 2 add → (∀ s, P 1 (aut s)) →
    ∀ n f, P n f
  relation_cases : ∀ {P : ∀ n, L.Relations n → Prop}, P 2 one → ∀ n r, P n r

/-- The structure on the vector space `V` for the language `L` is the one that belongs to the form
and the action of `F`: the symbols `0` and `+` have their usual meaning, `one x y` holds if and only
if `B x y = 1`, and the symbols for the generators of the group stand for the action of these
generators. -/
structure Signature.Represents (𝒮 : Signature G L) {V : Type*} [AddCommGroup V] [Module k V]
    [L.Structure V] (F : FormAction G V) : Prop where
  funMap_zero : ∀ x : Fin 0 → V, funMap 𝒮.zero x = 0
  funMap_add : ∀ x : Fin 2 → V, funMap 𝒮.add x = x 0 + x 1
  funMap_aut : ∀ s, ∀ x : Fin 1 → V, funMap (𝒮.aut s) x = F.ρ (𝒮.gen s) (x 0)
  relMap_one : ∀ x : Fin 2 → V, RelMap 𝒮.one x ↔ F.B (x 0) (x 1) = 1

/-- A signature for spaces with an action of `G`, together with a theory `T` whose models are the
infinite nondegenerate spaces with an action of `G`. -/
structure Presentation (G : Type) [Group G] (L : Language.{0, 0}) extends Signature G L where
  /-- The theory of all infinite nondegenerate spaces with an action of `G`. -/
  T : L.Theory
  model_iff : ∀ {M : Type} [L.Structure M], M ⊨ T ↔
    ∃ (_ : AddCommGroup M) (_ : Module k M) (F : FormAction G M),
      toSignature.Represents F ∧ F.Nondegenerate ∧ Infinite M
  exists_represents : ∀ {V : Type} [AddCommGroup V] [Module k V] (F : FormAction G V),
    ∃ _ : L.Structure V, toSignature.Represents F

namespace Signature

variable {𝒮 : Signature G L}

/-- A structure for the language belongs to at most one space with a form and an action. So a
property of this space can be checked for any description of it. -/
theorem Represents.unique {V : Type*} [L.Structure V]
    (P : ∀ [AddCommGroup V] [Module k V], FormAction G V → Prop) [a₁ : AddCommGroup V]
    [m₁ : Module k V] {F₁ : FormAction G V} (h₁ : 𝒮.Represents F₁) (h : P F₁) :
    ∀ (_ : AddCommGroup V) (_ : Module k V) (F₂ : FormAction G V), 𝒮.Represents F₂ → P F₂ := by
  have add₁ := h₁.funMap_add
  have aut₁ := h₁.funMap_aut
  have one₁ := h₁.relMap_one
  intro a₂ m₂ F₂ h₂
  obtain rfl : a₁ = a₂ := AddCommGroup.ext <| funext₂ fun x y =>
    (add₁ ![x, y]).symm.trans (h₂.funMap_add ![x, y])
  obtain rfl : m₁ = m₂ := Module.ext' _ _ fun r x => by
    rcases k_eq_zero_or_one r with rfl | rfl
    · exact (m₁.zero_smul x).trans (m₂.zero_smul x).symm
    · exact (m₁.one_smul x).trans (m₂.one_smul x).symm
  have hB : F₁.B = F₂.B := LinearMap.ext₂ fun x y =>
    k_eq_iff.2 ((one₁ ![x, y]).symm.trans (h₂.relMap_one ![x, y]))
  have hρ : F₁.ρ = F₂.ρ := MonoidHom.eq_of_eqOn_dense 𝒮.closure_range_gen <|
    Set.forall_mem_range.2 fun s => LinearMap.ext fun x =>
      (aut₁ s ![x]).symm.trans (h₂.funMap_aut s ![x])
  obtain rfl : F₁ = F₂ := by
    cases F₁
    cases F₂
    congr
  exact h

/-! ### Embeddings and terms -/

section Embeddings

variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [L.Structure V] [L.Structure W] {F : FormAction G V} {H : FormAction G W}

/-- An embedding of spaces with a form and an action is an embedding of structures. -/
def Represents.toEmbedding (hF : 𝒮.Represents F) (hH : 𝒮.Represents H) {f : V →ₗ[k] W}
    (hf : F.IsEmbedding H f) : V ↪[L] W where
  toFun := f
  inj' := hf.injective
  map_fun' := fun {n} g => 𝒮.function_cases
    (P := fun n g => ∀ x : Fin n → V, f (funMap g x) = funMap g (f ∘ x))
    (fun x => (congrArg f (hF.funMap_zero x)).trans
      ((map_zero f).trans (hH.funMap_zero (f ∘ x)).symm))
    (fun x => (congrArg f (hF.funMap_add x)).trans
      ((map_add f _ _).trans (hH.funMap_add (f ∘ x)).symm))
    (fun s x => (congrArg f (hF.funMap_aut s x)).trans
      ((hf.map_ρ _ _).trans (hH.funMap_aut s (f ∘ x)).symm)) n g
  map_rel' := fun {n} r => 𝒮.relation_cases
    (P := fun n r => ∀ x : Fin n → V, RelMap r (f ∘ x) ↔ RelMap r x)
    (fun x => ((hH.relMap_one (f ∘ x)).trans
      (iff_of_eq (congrArg (· = 1) (hf.map_form _ _)))).trans (hF.relMap_one x).symm) n r

@[simp]
theorem Represents.toEmbedding_apply (hF : 𝒮.Represents F) (hH : 𝒮.Represents H) {f : V →ₗ[k] W}
    (hf : F.IsEmbedding H f) (v : V) : hF.toEmbedding hH hf v = f v := rfl

/-- An embedding of structures is an embedding of spaces with a form and an action. -/
theorem Represents.exists_isEmbedding (hF : 𝒮.Represents F) (hH : 𝒮.Represents H) (e : V ↪[L] W) :
    ∃ f : V →ₗ[k] W, ⇑f = e ∧ F.IsEmbedding H f := by
  have hadd : ∀ x y, e (x + y) = e x + e y := fun x y =>
    (congrArg e (hF.funMap_add ![x, y])).symm.trans
      ((e.map_fun _ ![x, y]).trans (hH.funMap_add (e ∘ ![x, y])))
  let f : V →ₗ[k] W := (AddMonoidHom.mk' e hadd).toZModLinearMap 2
  have hf : ∀ g v, f (F.ρ g v) = H.ρ g (f v) := by
    intro g
    have hg : g ∈ Subgroup.closure (Set.range 𝒮.gen) := 𝒮.closure_range_gen ▸ Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      obtain ⟨s, rfl⟩ := hg
      exact fun v => (congrArg e (hF.funMap_aut s ![v])).symm.trans
        ((e.map_fun _ ![v]).trans (hH.funMap_aut s (e ∘ ![v])))
    | one => simp
    | mul g h _ _ ihg ihh =>
      intro v
      rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, ihg, ihh]
    | inv g _ ih =>
      intro v
      rw [← H.ρ.inv_self_apply g (f (F.ρ g⁻¹ v)), ← ih, F.ρ.self_inv_apply]
  refine ⟨f, rfl, e.injective, fun v w => ?_, hf⟩
  exact k_eq_iff.2 <| (hH.relMap_one (e ∘ ![v, w])).symm.trans
    ((e.map_rel _ ![v, w]).trans (hF.relMap_one ![v, w]))

variable (𝒮) in
/-- **Terms are linear expressions** with coefficients in the group algebra. The coefficients depend
only on the term. -/
theorem exists_form {α : Type} [Fintype α] (t : L.Term α) : ∃ ℓ : α → k[G],
    ∀ {V : Type} [AddCommGroup V] [Module k V] [L.Structure V] {F : FormAction G V},
      𝒮.Represents F → ∀ v : α → V, t.realize v = F.form ℓ v := by
  classical
  induction t with
  | var a => exact ⟨Pi.single a 1, fun _ v => (form_single _ a v).symm⟩
  | func g ts ih =>
    revert ts
    refine 𝒮.function_cases (P := fun n g => ∀ ts : Fin n → L.Term α, (∀ i, ∃ ℓ : α → k[G],
      ∀ {V : Type} [AddCommGroup V] [Module k V] [L.Structure V] {F : FormAction G V},
        𝒮.Represents F → ∀ v : α → V, (ts i).realize v = F.form ℓ v) → ∃ ℓ : α → k[G],
      ∀ {V : Type} [AddCommGroup V] [Module k V] [L.Structure V] {F : FormAction G V},
        𝒮.Represents F → ∀ v : α → V, (Term.func g ts).realize v = F.form ℓ v) ?_ ?_ ?_ _ g
    · exact fun ts _ => ⟨0, fun hF v => (hF.funMap_zero _).trans (zero_form _ v).symm⟩
    · intro ts ih
      obtain ⟨ℓ, hℓ⟩ := ih 0
      obtain ⟨m, hm⟩ := ih 1
      exact ⟨ℓ + m, fun hF v => (hF.funMap_add _).trans (by rw [hℓ hF, hm hF, add_form])⟩
    · intro s ts ih
      obtain ⟨ℓ, hℓ⟩ := ih 0
      exact ⟨fun j => single (𝒮.gen s) 1 * ℓ j, fun hF v => (hF.funMap_aut s _).trans
        (by rw [hℓ hF, ← op_form, op_single_one])⟩

end Embeddings

end Signature

namespace Presentation

variable (𝒮 : Presentation G L)

/-! ### Models -/

/-- The models of the theory `T` of a presentation, bundled. -/
abbrev Model : Type 1 := Theory.ModelType.{0, 0, 0} 𝒮.T

section Model

variable {𝒮} (M : 𝒮.Model)

/-- The addition of a model. -/
instance : AddCommGroup M := (𝒮.model_iff.1 M.is_model).choose

/-- The scalar multiplication of a model. -/
instance : Module k M := (𝒮.model_iff.1 M.is_model).choose_spec.choose

/-- The form and the action of a model. -/
def action : FormAction G M := (𝒮.model_iff.1 M.is_model).choose_spec.choose_spec.choose

theorem represents_action : 𝒮.Represents (action M) :=
  (𝒮.model_iff.1 M.is_model).choose_spec.choose_spec.choose_spec.1

theorem nondegenerate_action : (action M).Nondegenerate :=
  (𝒮.model_iff.1 M.is_model).choose_spec.choose_spec.choose_spec.2.1

instance : Infinite M :=
  (𝒮.model_iff.1 M.is_model).choose_spec.choose_spec.choose_spec.2.2

end Model

/-! ### Uniformly definable functions and relations -/

section Definable

open Theory

variable {α : Type*} {𝒮} {f f' : ∀ M : 𝒮.Model, (α → M) → M}

theorem definableFun_zero : 𝒮.T.UniformlyDefinableFun fun (M : 𝒮.Model) (_ : α → M) => (0 : M) :=
  (UniformlyDefinableFun.term _ (.func 𝒮.zero ![])).congr fun M _ =>
    (represents_action M).funMap_zero _

theorem definableFun_add (h : 𝒮.T.UniformlyDefinableFun f) (h' : 𝒮.T.UniformlyDefinableFun f') :
    𝒮.T.UniformlyDefinableFun fun M v => f M v + f' M v :=
  UniformlyDefinableFun.comp (β := Bool) (f := fun _ y => y true + y false)
    ((UniformlyDefinableFun.term _ (.func 𝒮.add ![.var true, .var false])).congr fun M _ =>
      (represents_action M).funMap_add _)
    (g := fun b => bif b then f else f') (Bool.rec h' h)

private theorem definableFun_ρ_comp {g : G}
    (hg : 𝒮.T.UniformlyDefinableFun fun M (y : Unit → M) => (action M).ρ g (y ()))
    (h : 𝒮.T.UniformlyDefinableFun f) :
    𝒮.T.UniformlyDefinableFun fun M v => (action M).ρ g (f M v) :=
  UniformlyDefinableFun.comp (f := fun M (y : Unit → M) => (action M).ρ g (y ())) hg
    (g := fun _ => f) fun _ => h

/-- The action of an element of the group is uniformly definable. The language has no symbols for
the inverses of the generators, but `y = g⁻¹ x` is equivalent to `g y = x`. -/
theorem definableFun_ρ (g : G) (h : 𝒮.T.UniformlyDefinableFun f) :
    𝒮.T.UniformlyDefinableFun fun M v => (action M).ρ g (f M v) := by
  refine definableFun_ρ_comp ?_ h
  have hg : g ∈ Subgroup.closure (Set.range 𝒮.gen) := 𝒮.closure_range_gen ▸ Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨s, rfl⟩ := hg
    exact (UniformlyDefinableFun.term _ (.func (𝒮.aut s) ![.var ()])).congr fun M _ =>
      (represents_action M).funMap_aut s _
  | one =>
    exact (UniformlyDefinableFun.var _ ()).congr fun M v => by rw [map_one, one_apply_eq_self]
  | mul g g' _ _ ihg ihg' =>
    exact (definableFun_ρ_comp ihg ihg').congr fun M v => by rw [map_mul, mul_apply_eq_comp]
  | inv g _ ih =>
    refine ((definableFun_ρ_comp ih (UniformlyDefinableFun.var _ (Sum.inr ()))).eq
      (UniformlyDefinableFun.var _ (Sum.inl ()))).congr fun M v => ⟨fun hv => ?_, fun hv => ?_⟩
    · change _ = (action M).ρ g⁻¹ (v (Sum.inl ()))
      rw [← hv, (action M).ρ.inv_self_apply]
    · rw [hv]
      exact (action M).ρ.self_inv_apply g _

theorem definableFun_op (p : k[G]) (h : 𝒮.T.UniformlyDefinableFun f) :
    𝒮.T.UniformlyDefinableFun fun M v => (action M).op p (f M v) := by
  induction p using MonoidAlgebra.induction_linear with
  | zero => exact definableFun_zero.congr fun M v => by rw [map_zero, LinearMap.zero_apply]
  | add p q hp hq =>
    exact (definableFun_add hp hq).congr fun M v => by rw [map_add, LinearMap.add_apply]
  | single g c =>
    rcases k_eq_zero_or_one c with rfl | rfl
    · exact definableFun_zero.congr fun M v => by rw [op_single, zero_smul]
    · exact (definableFun_ρ g h).congr fun M v => by rw [op_single_one]

/-- Linear expressions with coefficients in the group algebra are uniformly definable. -/
theorem definableFun_form {κ : Type} [Fintype κ] (ℓ : κ → k[G])
    {x : κ → ∀ M : 𝒮.Model, (α → M) → M} (hx : ∀ j, 𝒮.T.UniformlyDefinableFun (x j)) :
    𝒮.T.UniformlyDefinableFun fun M v => (action M).form ℓ fun j => x j M v := by
  classical
  have key : ∀ s : Finset κ, 𝒮.T.UniformlyDefinableFun fun M v =>
      ∑ j ∈ s, (action M).op (ℓ j) (x j M v) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact definableFun_zero.congr fun M v => Finset.sum_empty.symm
    | insert j s hj ih =>
      exact (definableFun_add (definableFun_op (ℓ j) (hx j)) ih).congr fun M v => by
        rw [Finset.sum_insert hj]
  exact key Finset.univ

theorem definable_B_eq_one (h : 𝒮.T.UniformlyDefinableFun f)
    (h' : 𝒮.T.UniformlyDefinableFun f') :
    𝒮.T.UniformlyDefinable fun M v => (action M).B (f M v) (f' M v) = 1 :=
  UniformlyDefinable.comp (β := Bool) (P := fun M y => (action M).B (y true) (y false) = 1)
    ((UniformlyDefinable.rel _ 𝒮.one ![.var true, .var false]).congr fun M _ =>
      (represents_action M).relMap_one _)
    (g := fun b => bif b then f else f') (Bool.rec h' h)

theorem definable_B_eq (γ : k) (h : 𝒮.T.UniformlyDefinableFun f)
    (h' : 𝒮.T.UniformlyDefinableFun f') :
    𝒮.T.UniformlyDefinable fun M v => (action M).B (f M v) (f' M v) = γ := by
  rcases k_eq_zero_or_one γ with rfl | rfl
  · exact (definable_B_eq_one h h').not.congr fun M v => by
      generalize (action M).B (f M v) (f' M v) = a
      revert a; decide
  · exact definable_B_eq_one h h'

/-- The condition `∑ i, B (x i) (y i) = 1` says that the number of indices `i` with
`B (x i) (y i) = 1` is odd. This is a truth function of finitely many definable conditions. -/
theorem definable_sum_B_eq_one {ι : Type} [Fintype ι] {x y : ι → ∀ M : 𝒮.Model, (α → M) → M}
    (hx : ∀ i, 𝒮.T.UniformlyDefinableFun (x i)) (hy : ∀ i, 𝒮.T.UniformlyDefinableFun (y i)) :
    𝒮.T.UniformlyDefinable fun M v => ∑ i, (action M).B (x i M v) (y i M v) = 1 := by
  classical
  refine (UniformlyDefinable.truthFunction (fun i => definable_B_eq_one (hx i) (hy i))
    fun p => ∑ i, (if p i then 1 else 0 : k) = 1).congr fun M v => ?_
  refine iff_of_eq (congrArg (· = 1) (Finset.sum_congr rfl fun i _ => ?_))
  rcases k_eq_zero_or_one ((action M).B (x i M v) (y i M v)) with h | h <;> simp [h]

/-- The linear equations of a pattern are uniformly definable. -/
theorem definable_eqs {κ : Type} [Fintype κ] (π : FormAction.Pattern G κ)
    {x : κ → ∀ M : 𝒮.Model, (α → M) → M} (hx : ∀ j, 𝒮.T.UniformlyDefinableFun (x j)) :
    𝒮.T.UniformlyDefinable fun M v => ∀ ℓ ∈ π.eqs, (action M).form ℓ (fun j => x j M v) = 0 := by
  have := π.eqs_finite.to_subtype
  exact (UniformlyDefinable.forall_finite fun ℓ : π.eqs =>
    (definableFun_form ℓ.1 hx).eq definableFun_zero).congr fun M v => Subtype.forall

/-- Patterns are uniformly definable. -/
theorem definable_satisfies {κ : Type} [Fintype κ] (π : FormAction.Pattern G κ)
    {x : κ → ∀ M : 𝒮.Model, (α → M) → M} (hx : ∀ j, 𝒮.T.UniformlyDefinableFun (x j)) :
    𝒮.T.UniformlyDefinable fun M v => (action M).Satisfies π fun j => x j M v := by
  have := π.vals_finite.to_subtype
  exact (definable_eqs π hx).and ((UniformlyDefinable.forall_finite fun c : π.vals =>
    definable_B_eq c.1.2.2 (definableFun_form c.1.1 hx) (definableFun_form c.1.2.1 hx)).congr
      fun M v => Subtype.forall)

end Definable

end Presentation

end P0079
