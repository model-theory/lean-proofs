module

public import Formalized.P0037.Expansion
import Mathlib.Tactic.FinCases

/-!
# Genericity by finite covers

A subset of the additive group is syndetic if finitely many translates cover the field.
The usual formula-based genericity condition is that every definable set in the type is
syndetic. Here we prepare the comparison with the independence criterion.
-/

@[expose] public section

universe u v w

open FirstOrder FirstOrder.Language FirstOrder.Ring Cardinal Set

namespace P0037

/-- Finitely many translates cover the group. -/
def Syndetic {K : Type w} [Add K] (D : Set K) : Prop :=
  ∃ s : Finset K, ∀ x : K, ∃ t ∈ s, x + t ∈ D

/-- Every formula in the type over the given parameters defines a generic set. -/
def FormulaGeneric (L : Language.{u, v}) {K : Type w} [Add K] [L.Structure K]
    (C : Set K) (x : K) : Prop :=
  ∀ D : Set K, C.Definable₁ L D → x ∈ D → Syndetic D

variable {L : Language.{u, v}} {K : Type w} [L.Structure K] {A D : Set K}

/-- Name the finitely many parameters actually occurring in a definition. -/
theorem unary_formula (h : A.Definable₁ L D) :
    ∃ (m : ℕ) (φ : L.Formula (Fin 1 ⊕ Fin m)) (b : Fin m → K), (∀ i, b i ∈ A) ∧
      ∀ x, x ∈ D ↔ φ.Realize (Sum.elim (fun _ => x) b) := by
  obtain ⟨ψ, hψ⟩ := definable_iff_exists_formula_sum.1 h
  obtain ⟨n, m, f, g, φ, -, -, he⟩ := (ψ.relabel Sum.swap).exists_fin_sum
  refine ⟨m, φ.relabel (Sum.map f id), Subtype.val ∘ g, fun i => (g i).property, fun x => ?_⟩
  have hx := Set.ext_iff.1 hψ (fun _ => x)
  rw [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id, ← he,
    Formula.realize_relabel, Sum.elim_swap]
  exact hx

/-- The solution set of a unary formula is definable over its parameters. -/
theorem unary_definable {m : ℕ} (φ : L.Formula (Fin 1 ⊕ Fin m)) (b : Fin m → K)
    (hb : ∀ i, b i ∈ A) :
    A.Definable₁ L {x | φ.Realize (Sum.elim (fun _ => x) b)} := by
  refine definable_iff_exists_formula_sum.2
    ⟨φ.relabel (Sum.elim .inr fun i => .inl ⟨b i, hb i⟩), ?_⟩
  ext f
  have he : (fun _ : Fin 1 => f 0) = f := funext fun i => congrArg f (Subsingleton.elim _ _)
  simp only [Set.mem_ofPred_eq, Formula.realize_relabel, he]
  rw [Sum.comp_elim]
  rfl

/-- Automorphisms preserve satisfaction with the parameters carried along. -/
theorem unary_image (h : A.Definable₁ L D) {σ : K ≃[L] K} (hσ : σ.Fixes A) (x : K) :
    x ∈ D ↔ σ x ∈ D := by
  obtain ⟨m, φ, b, hb, hd⟩ := unary_formula h
  rw [hd, hd]
  exact ConjOver.realize_iff (show L.ConjOver A (fun _ : Fin 1 => x) (fun _ => σ x)
    from ⟨σ, hσ, rfl⟩) φ hb

/-- Translate a unary definition in the full expanded language. -/
theorem translate_definable [Field K] [CompatibleRing K] (ι : Language.ring →ᴸ L)
    [ι.IsExpansionOn K] (h : A.Definable₁ L D) {c : K} (hc : c ∈ A) :
    A.Definable₁ L {x | x + c ∈ D} := by
  have hf : A.DefinableMap L (fun v : Fin 1 → K => ![v 0, c]) := by
    intro i
    fin_cases i
    · exact DefinableFun.proj L
    exact definableFun_const L _ hc
  have he : A.DefinableFun L (fun v : Fin 1 → K => v 0 + c) := by
    simpa using! DefinableFun.comp hf
      ((DefinableFun.fun_symbol (ι.onFunction addFunc)).mono (empty_subset A))
  exact Definable.preimage_map (F := fun (v : Fin 1 → K) (_ : Fin 1) => v 0 + c) (fun _ => he) h

/-- Finite satisfiability of a singleton tested by definable sets. -/
theorem coheir_of_unary {M B : Set K} {x : K}
    (h : ∀ D : Set K, (M ∪ B).Definable₁ L D → x ∈ D → ∃ y ∈ M, y ∈ D) :
    L.CoheirIndep M {x} B := by
  intro n m φ a b ha hb he
  have e : a = fun _ => x := funext fun i => ha i
  rw [e] at he
  let ψ := φ.relabel (Sum.map (fun _ => (0 : Fin 1)) id)
  have hψ (y : K) : ψ.Realize (Sum.elim (fun _ => y) b) ↔
      φ.Realize (Sum.elim (fun _ => y) b) := by
    rw [Formula.realize_relabel, Sum.elim_comp_map]
    rfl
  obtain ⟨y, hy, hy'⟩ := h _ (unary_definable ψ b hb) ((hψ x).2 he)
  exact not_not.2 ⟨_, fun _ => hy, (hψ y).1 hy'⟩

/-- A singleton finitely satisfiable in a model belongs only to definable sets meeting
the model. -/
theorem unary_of_coheir {M B : Set K} {x : K}
    (h : L.CoheirIndep M {x} B) (hd : (M ∪ B).Definable₁ L D) (hx : x ∈ D) :
    ∃ y ∈ M, y ∈ D := by
  obtain ⟨m, φ, b, hb, hD⟩ := unary_formula hd
  obtain ⟨y, hy, hy'⟩ := h.exists_realize φ (fun _ => rfl) hb ((hD _).1 hx)
  exact ⟨y 0, hy 0, (hD _).2 (by
    rwa [show (fun _ : Fin 1 => y 0) = y from funext fun i => congrArg y (Subsingleton.elim _ _)])⟩

end P0037
