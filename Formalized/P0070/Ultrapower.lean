module

public import Formalized.P0070.Defs
public import Formalized.P0070.Exchange
import Formalized.Common.GermValuation
import TauCeti.ModelTheory.Saturation.Ultraproduct
import TauCeti.Order.Filter.Ultrafilter

/-!
# Saturated extensions of C-minimal fields

Every C-minimal field has an elementary extension in which decreasing sequences of nonempty
definable sets have a common point (`P0070.IsCMinimalField.exists_isSat`). We take the ultrapower
for a nonprincipal ultrafilter on the natural numbers. It is again a field with a nontrivial
valuation, and the addition, the multiplication and the C-relation of the valuation are defined by
the same formulas.
-/

public section

open Set Filter FirstOrder FirstOrder.Language

universe u v w

namespace P0070

variable {L : Language.{u, v}} {K : Type w} [Field K] [L.Structure K]

/-- The properties of a C-minimal field that are used in the proof. -/
theorem CMin.of_isCMinimal [ValField K] [DefinableField L K] {c : L.Formula (Fin 3)}
    (hc : ∀ x y z : K, c.rel₃ K x y z ↔ v (y - z) < v (x - y))
    (h : ∀ S : Set K, (univ : Set K).Definable₁ L S →
      S ∈ BooleanSubalgebra.closure (cInstances (c.rel₃ K))) : CMin L K where
  lt := by
    have h₁ : L.DefinableOver (∅ : Set K) fun z : Fin 3 → K => c.rel₃ K (z 0) (z 1) (z 2) := by
      refine definableOver_iff_definable.2 (empty_definable_iff.2 ⟨c, ?_⟩)
      ext z
      have h₂ : ![z 0, z 1, z 2] = z := by
        ext i
        fin_cases i <;> rfl
      simp [Formula.rel₃, h₂]
    refine (congrArg (L.DefinableOver (∅ : Set K)) (funext fun z => propext ?_)).mp
      (h₁.comp (g := fun z : Fin 2 → K => ![z 1, 0, z 0]) (by fun_prop))
    simpa using hc (z 1) 0 (z 0)
  mem_closure S hS := by
    have h₁ : c.rel₃ K = fun x y z => v (y - z) < v (x - y) :=
      funext fun x => funext fun y => funext fun z => propext (hc x y z)
    exact h₁ ▸ h S (isDefinableSetOver_iff_definable₁.1 hS)

/-! ### The ultrapower -/

/-- The ultrapower of `K` for a nonprincipal ultrafilter on the natural numbers. -/
private abbrev Ult (K : Type w) : Type w := (hyperfilter ℕ : Filter ℕ).Germ K

private noncomputable instance : L.Structure (Ult K) :=
  inferInstanceAs (L.Structure ((hyperfilter ℕ : Filter ℕ).Product fun _ => K))

omit [Field K] in
private theorem exists_coe_eq {α : Type*} (x : α → Ult K) :
    ∃ f : α → ℕ → K, x = fun i => (f i : Ult K) :=
  ⟨fun i => (x i).out, funext fun i => (Quotient.out_eq (x i)).symm⟩

private theorem realize_coe_iff {α : Type*} (φ : L.Formula α) (f : α → ℕ → K) :
    φ.Realize (fun i => (f i : Ult K)) ↔
      ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), φ.Realize fun i => f i k :=
  Ultraproduct.realize_formula_cast (M := fun _ => K) (u := hyperfilter ℕ) φ f

/-- A relation that is defined without parameters in `K` gives a relation in the ultrapower that is
defined without parameters. -/
private theorem definableOver_ult {n : ℕ} {P : (Fin n → K) → Prop} {Q : (Fin n → Ult K) → Prop}
    (hP : L.DefinableOver (∅ : Set K) P) (h : ∀ f : Fin n → ℕ → K, (Q fun i => (f i : Ult K)) ↔
      ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), P fun i => f i k) :
    L.DefinableOver (∅ : Set (Ult K)) Q := by
  obtain ⟨φ, hφ⟩ := empty_definable_iff.1 (definableOver_iff_definable.1 hP)
  refine definableOver_iff_definable.2 (empty_definable_iff.2 ⟨φ, Set.ext fun x => ?_⟩)
  obtain ⟨f, rfl⟩ := exists_coe_eq x
  have hφ' (x : Fin n → K) : P x ↔ φ.Realize x := Set.ext_iff.1 hφ x
  simp only [hφ'] at h
  exact (h f).trans (realize_coe_iff φ f).symm

private theorem definableField_ult [DefinableField L K] : DefinableField L (Ult K) where
  add := by
    have h : L.DefinableOver (∅ : Set (Ult K)) fun z : Fin 3 → Ult K => z 0 + z 1 = z 2 :=
      definableOver_ult (P := fun z : Fin 3 → K => z 0 + z 1 = z 2) (by fun_prop) fun f => by
        rw [← Germ.coe_add, Germ.coe_eq]
        rfl
    exact definableOver_iff_definableFun.1 (.of_graph (h.comp
      (g := fun p : (Fin 2 → Ult K) × Ult K => ![p.1 0, p.1 1, p.2]) (by fun_prop)))
  mul := by
    have h : L.DefinableOver (∅ : Set (Ult K)) fun z : Fin 3 → Ult K => z 0 * z 1 = z 2 :=
      definableOver_ult (P := fun z : Fin 3 → K => z 0 * z 1 = z 2) (by fun_prop) fun f => by
        rw [← Germ.coe_mul, Germ.coe_eq]
        rfl
    exact definableOver_iff_definableFun.1 (.of_graph (h.comp
      (g := fun p : (Fin 2 → Ult K) × Ult K => ![p.1 0, p.1 1, p.2]) (by fun_prop)))

/-- The elementary embedding of `K` in the ultrapower. -/
private noncomputable def diag : K ↪ₑ[L] Ult K where
  toFun x := ((fun _ => x : ℕ → K) : Ult K)
  map_formula' _ φ x := (realize_coe_iff φ fun i _ => x i).trans eventually_const

omit [Field K] in
/-- Decreasing sequences of nonempty definable sets in the ultrapower have a common point. -/
private theorem isSat_ult : IsSat L (Ult K) := by
  classical
  intro α _ S hS hanti hne
  have hanti' {m k : ℕ} (h : m ≤ k) (x : α → Ult K) : S k x → S m x := by
    induction k, h using Nat.le_induction with
    | base => exact id
    | succ k _ ih => exact fun h => ih (hanti k x h)
  choose φ hφ using fun k =>
    definable_iff_exists_formula_sum.1 (definableOver_iff_definable.1 (hS k))
  have hφ' (k : ℕ) (x : α → Ult K) : (φ k).Realize (Sum.elim (↑) x) ↔ S k x :=
    (Set.ext_iff.1 (hφ k) x).symm
  obtain ⟨x, hx⟩ := Ultraproduct.exists_realize_of_countable (L := L) (M := fun _ : ℕ => K)
    (Filter.not_countableInterFilter_of_le_cofinite _ (hyperfilter_le_cofinite (α := ℕ)))
    (fun a : (univ : Set (Ult K)) => (a : Ult K)) (range φ) (countable_range φ) fun s hs => by
      choose! k hk using fun ψ (hψ : ψ ∈ s) => hs hψ
      obtain ⟨x, hx⟩ := hne (s.sup k)
      refine ⟨x, fun ψ hψ => ?_⟩
      rw [← hk ψ hψ]
      exact (hφ' _ _).2 (hanti' (Finset.le_sup hψ) x hx)
  exact ⟨x, fun k => (hφ' k x).1 (hx _ ⟨k, rfl⟩)⟩

/-- **Saturated extensions.** Every C-minimal field has an elementary extension with the properties
that are used in the proof. -/
theorem IsCMinimalField.exists_isSat {V : ValuationSubring K}
    (hV : IsCMinimalField L V) : ∃ (N : Type w) (_ : Field N) (_ : ValField N) (_ : L.Structure N)
      (_ : CMin L N), IsSat L N ∧ Nonempty (K ↪ₑ[L] N) := by
  have : DefinableField L K := by
    constructor
    · exact definableOver_iff_definableFun.1 (.of_graph ((definableOver_iff_definable.2
        hV.definable_add).comp (g := fun p : (Fin 2 → K) × K => ![p.1 0, p.1 1, p.2])
          (by fun_prop)))
    · exact definableOver_iff_definableFun.1 (.of_graph ((definableOver_iff_definable.2
        hV.definable_mul).comp (g := fun p : (Fin 2 → K) × K => ![p.1 0, p.1 1, p.2])
          (by fun_prop)))
  obtain ⟨c, hc, hmin⟩ := hV.isCMinimal
  let W : ValuationSubring (Ult K) := V.germ (hyperfilter ℕ)
  have hW : W ≠ ⊤ := by
    intro h
    refine hV.ne_top (eq_top_iff.2 fun x _ => ?_)
    have h₁ : ((fun _ => x : ℕ → K) : Ult K) ∈ W := h ▸ ValuationSubring.mem_top _
    exact eventually_const.1 ((ValuationSubring.coe_mem_germ_iff V).1 h₁)
  let : ValField (Ult K) := ⟨W, hW⟩
  have : DefinableField L (Ult K) := definableField_ult
  have hc' (x y z : Ult K) : c.rel₃ (Ult K) x y z ↔ v (y - z) < v (x - y) := by
    obtain ⟨f, hf⟩ := exists_coe_eq ![x, y, z]
    obtain rfl : x = f 0 := congrFun hf 0
    obtain rfl : y = f 1 := congrFun hf 1
    obtain rfl : z = f 2 := congrFun hf 2
    rw [Formula.rel₃, hf, realize_coe_iff]
    refine Iff.trans ?_ (ValuationSubring.valuation_germ_lt_iff V).symm
    refine eventually_congr (.of_forall fun k => ?_)
    have h := hc (f 0 k) (f 1 k) (f 2 k)
    have h₁ : ![f 0 k, f 1 k, f 2 k] = fun i => f i k := by
      ext i
      fin_cases i <;> rfl
    rwa [Formula.rel₃, h₁] at h
  refine ⟨Ult K, inferInstance, inferInstance, inferInstance, .of_isCMinimal hc' ?_, isSat_ult,
    ⟨diag⟩⟩
  exact hmin (Ult K) (diag (L := L) (K := K)).elementarilyEquivalent

end P0070
