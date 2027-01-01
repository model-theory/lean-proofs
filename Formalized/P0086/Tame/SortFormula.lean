module

public import Formalized.Common.Indiscernible
public import Formalized.Common.NSOP1.Sequences
public import Formalized.Common.NTP2
public import Mathlib.Basic.Finite.Sigma
import Formalized.Common.ResilienceTransfer
import Formalized.Common.Skolem

/-!
# P0086: formulas about a definable quotient

Let `δ : M → D` be a surjective map from an `L`-structure `M` to an `L'`-structure `D`, such that
every formula of `L'` about the elements `δ x` is a formula of `L` about the elements `x`
(`P0086.Tame.IsSortProjection`). For example, `D` can be the value group or the residue field of a
valued field `M`. We consider formulas `Φ(x; z)` that say something about the elements `δ x` and
`δ (t(z))`, for terms `t` (`P0086.Tame.IsSortFormula`). If the theory of `D` is NTP₂, then these
formulas are resilient (`P0086.Tame.IsSortFormula.exists_forall_realize`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

universe u v u' v' w w'

namespace P0086.Tame

variable {L : Language.{u, v}} {L' : Language.{u', v'}} {M : Type w} {D : Type w'} [L.Structure M]
  [L'.Structure D]

variable (L L') in
/-- The map `δ` from `M` to `D` is surjective, and every formula of `L'` about finitely many
elements `δ (x i)` is a formula of `L` about the elements `x i`. -/
structure IsSortProjection (δ : M → D) : Prop where
  surjective : Function.Surjective δ
  exists_formula (n : ℕ) (θ : L'.Formula (Fin n)) :
    ∃ ψ : L.Formula (Fin n), ∀ x : Fin n → M, ψ.Realize x ↔ θ.Realize (δ ∘ x)

namespace IsSortProjection

variable {δ : M → D} (hδ : IsSortProjection L L' δ)

include hδ

theorem exists_formula' {ι : Type*} [Finite ι] (θ : L'.Formula ι) :
    ∃ ψ : L.Formula ι, ∀ x : ι → M, ψ.Realize x ↔ θ.Realize (δ ∘ x) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨ψ, hψ⟩ := hδ.exists_formula n (θ.relabel e)
  refine ⟨ψ.relabel e.symm, fun x => ?_⟩
  rw [Formula.realize_relabel, hψ, Formula.realize_relabel, Function.comp_assoc,
    Function.comp_assoc, e.symm_comp_self, Function.comp_id]

/-- Families with the same type in `M` give families with the same type in `D`. -/
theorem sameType {ι : Type*} {a b : ι → M} (h : L.SameType a b) :
    L'.SameType (δ ∘ a) (δ ∘ b) := by
  refine .of_finset fun s θ => ?_
  obtain ⟨ψ, hψ⟩ := hδ.exists_formula' θ
  exact (hψ fun i : s => a i).symm.trans ((h.comp (fun i : s => (i : ι)) ψ).trans (hψ _))

/-- Terms in the members of families with the same type have values with the same type in `D`. -/
theorem sameType_term {ι ι' : Type*} {a b : ι → M} (h : L.SameType a b) (t : ι' → L.Term ι) :
    L'.SameType (fun i => δ ((t i).realize a)) fun i => δ ((t i).realize b) :=
  hδ.sameType (h.term_realize.comp t)

end IsSortProjection

/-! ### Sort formulas -/

variable (L') in
/-- The formula `Φ(x; z)` expresses a property of the elements `δ (x i)` and of the elements
`δ (t(z))`, for finitely many terms `t`. -/
def IsSortFormula (δ : M → D) {α γ : Type*} (Φ : L.Formula (α ⊕ γ)) : Prop :=
  ∃ (μ : Type) (_ : Finite μ) (t : μ → L.Term γ) (θ : L'.Formula (α ⊕ μ)),
    ∀ (x : α → M) (z : γ → M),
      Φ.Realize (Sum.elim x z) ↔ θ.Realize (Sum.elim (δ ∘ x) fun l => δ ((t l).realize z))

namespace IsSortFormula

variable {δ : M → D} {α γ α' γ' : Type*}

theorem relabel {Φ : L.Formula (α ⊕ γ)} (h : IsSortFormula L' δ Φ) (f : α → α') (g : γ → γ') :
    IsSortFormula L' δ (Φ.relabel (Sum.map f g)) := by
  obtain ⟨μ, hμ, t, θ, hθ⟩ := h
  refine ⟨μ, hμ, fun l => (t l).relabel g, θ.relabel (Sum.map f id), fun x z => ?_⟩
  rw [Formula.realize_relabel, Formula.realize_relabel, Sum.elim_comp_map, Sum.elim_comp_map, hθ]
  simp only [Term.realize_relabel]
  rfl

theorem not {Φ : L.Formula (α ⊕ γ)} (h : IsSortFormula L' δ Φ) : IsSortFormula L' δ (∼Φ) := by
  obtain ⟨μ, hμ, t, θ, hθ⟩ := h
  exact ⟨μ, hμ, t, ∼θ, fun x z => by rw [Formula.realize_not, Formula.realize_not, hθ]⟩

theorem iInf {K : Type*} [Finite K] {Φ : K → L.Formula (α ⊕ γ)}
    (h : ∀ k, IsSortFormula L' δ (Φ k)) : IsSortFormula L' δ (Formula.iInf Φ) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin K
  choose μ hμ t θ hθ using h
  have (k : Fin n) : Finite (μ (e.symm k)) := hμ _
  refine ⟨Σ k : Fin n, μ (e.symm k), inferInstance, fun l => t _ l.2,
    Formula.iInf fun k : Fin n => (θ (e.symm k)).relabel (Sum.map id (Sigma.mk k)),
    fun x z => ?_⟩
  rw [Formula.realize_iInf, Formula.realize_iInf, ← e.symm.forall_congr_right]
  refine forall_congr' fun k => ?_
  rw [hθ, Formula.realize_relabel, Sum.elim_comp_map]
  rfl

/-- **Sort formulas are resilient** if the theory of `D` is NTP₂. Let `(e i)`, for `i ∈ ℤ`, be an
indiscernible sequence, and let `(f j)`, for `j ∈ ℕ`, be a sequence with `f 0 = e 0` that is
indiscernible over the entries of all `e i` with `i ≠ 0`. If the formulas `Φ(x; e i)` are
consistent, then the formulas `Φ(x; f j)` are consistent. -/
theorem exists_forall_realize (hδ : IsSortProjection L L' δ) [Nonempty D]
    (hD : (L'.completeTheory D).IsNTP2) {Φ : L.Formula (α ⊕ γ)} (hΦ : IsSortFormula L' δ Φ)
    {e : ℤ → γ → M} {f : ℕ → γ → M} (h₀ : f 0 = e 0) (he : L.IsIndiscernibleSeq ∅ e)
    (hf : L.IsIndiscernibleSeq (entries e {0}ᶜ) f)
    (h : ∀ s : Finset ℤ, ∃ x : α → M, ∀ i ∈ s, Φ.Realize (Sum.elim x (e i))) (s : Finset ℕ) :
    ∃ x : α → M, ∀ j ∈ s, Φ.Realize (Sum.elim x (f j)) := by
  obtain ⟨μ, hμ, t, θ, hθ⟩ := hΦ
  obtain ⟨n, m, a, g, θ', ha, -, hθ'⟩ := θ.exists_fin_sum
  let e' (i : ℤ) (l : Fin m) : D := δ ((t (g l)).realize (e i))
  let f' (j : ℕ) (l : Fin m) : D := δ ((t (g l)).realize (f j))
  have he' : L'.IsIndiscernibleSeq ∅ e' := by
    refine isIndiscernibleSeq_empty_iff.2 fun n k k' hk hk' => ?_
    have h1 := hδ.sameType_term (isIndiscernibleSeq_empty_iff.1 he n k k' hk hk')
      fun x : Fin n × Fin m => (t (g x.2)).relabel fun z => (x.1, z)
    simpa only [Term.realize_relabel, Function.comp_def] using h1
  have hf' : L'.IsIndiscernibleSeq (entries e' {0}ᶜ) f' := by
    refine isIndiscernibleSeq_iff_sameTypeOver.2 fun n k k' hk hk' => ?_
    choose i hi l hl using fun p : entries e' {0}ᶜ => p.2
    have h1 := hδ.sameType_term (isIndiscernibleSeq_iff_sameTypeOver.1 hf n k k' hk hk')
      (Sum.elim (fun x : Fin n × Fin m => (t (g x.2)).relabel fun z => Sum.inl (x.1, z))
        fun p : entries e' {0}ᶜ => (t (g (l p))).relabel fun z =>
          Sum.inr ⟨e (i p) z, apply_mem_entries (hi p) z⟩)
    have key (k : Fin n → ℕ) : (fun x => δ (((Sum.elim (fun x : Fin n × Fin m =>
        (t (g x.2)).relabel fun z => Sum.inl (x.1, z)) fun p : entries e' {0}ᶜ =>
          (t (g (l p))).relabel fun z => Sum.inr ⟨e (i p) z, apply_mem_entries (hi p) z⟩) x).realize
            (Sum.elim (fun x : Fin n × γ => f (k x.1) x.2) fun c : entries e {0}ᶜ => (c : M)))) =
        Sum.elim (fun x : Fin n × Fin m => f' (k x.1) x.2)
          fun c : entries e' {0}ᶜ => (c : D) := by
      funext x
      rcases x with x | p
      · simp only [Sum.elim_inl, Term.realize_relabel]
        rfl
      · simp only [Sum.elim_inr, Term.realize_relabel]
        exact hl p
    rw [key, key] at h1
    exact h1
  -- a solution in `D`
  obtain ⟨x, hx⟩ := hD.exists_forall_realize_of_entries (φ := θ') (e := e') (f := f')
    (funext fun l => by simp only [e', f', h₀]) he' hf' (fun s => by
      obtain ⟨x, hx⟩ := h s
      exact ⟨δ ∘ x ∘ a, fun i hi => (hθ' D _ _).1 ((hθ x (e i)).1 (hx i hi))⟩) s
  -- a solution in `M`
  obtain ⟨m₀, -⟩ := hδ.surjective (Classical.arbitrary D)
  choose y hy using fun k => hδ.surjective (x k)
  refine ⟨Function.extend a y fun _ => m₀, fun j hj => (hθ _ _).2 ((hθ' D _ _).2 ?_)⟩
  have h1 : (δ ∘ Function.extend a y fun _ => m₀) ∘ a = x := funext fun k => by
    simp only [Function.comp_apply, ha.extend_apply, hy]
  rw [h1]
  exact hx j hj

end IsSortFormula

end P0086.Tame
