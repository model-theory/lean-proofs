module

public import Formalized.Common.MarkedModels
public import Formalized.P0026.Kernel
public import TauCeti.Data.Set.Lattice
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Countably saturated elementary extensions

An ultrapower with respect to a nonprincipal ultrafilter on the natural numbers is countably
saturated: if every finite part of a sequence of formulas with parameters is satisfied by some
element, then one element satisfies all of them.

* `FFL.FirstOrder.exists_countablySaturated`: every structure with true equality has an elementary
  extension with this property. The language is arbitrary.
* `FFL.FirstOrder.Arithmetic.CountablySaturated`: the property for models of arithmetic and for
  conditions that are definable with parameters.
* `FFL.FirstOrder.Arithmetic.MarkedModel.exists_countablySaturated`: every model of Peano arithmetic
  with three subsets has an extension with three subsets that satisfies the same expressible
  properties and is countably saturated.
-/

@[expose] public section

open FFL FFL.FirstOrder

namespace FFL.FirstOrder

open P0026 Filter

/-- Every structure with true equality has an elementary extension in which countably many formulas
with parameters are satisfied by one element, if any finitely many of them are. -/
theorem exists_countablySaturated {L : Language.{0}} [L.Eq] (B : Type) [Nonempty B]
    [Tarski.Structure L B] [Tarski.Structure.Eq L B] :
    ∃ (N : Type) (_ : Nonempty N) (_ : Tarski.Structure L N) (_ : Tarski.Structure.Eq L N)
      (_ : B ≼ₑ[L] N), ∀ φ : ℕ → Semiformula L N 1,
        (∀ n, ∃ x, ∀ i ≤ n, (φ i).Eval ![x] id) → ∃ x, ∀ i, (φ i).Eval ![x] id := by
  let 𝓤 : Ultrafilter ℕ := hyperfilter ℕ
  refine ⟨Ultrapower L B 𝓤, inferInstance, inferInstance, inferInstance,
    Ultrapower.const L B 𝓤, fun φ hφ ↦ ?_⟩
  -- a representative for each element of the ultrapower
  choose rep hrep using fun z : Ultrapower L B 𝓤 ↦ Ultrapower.exists_eq_germ z
  have hev (i : ℕ) (h : ℕ → B) : (φ i).Eval ![Ultrapower.germ L 𝓤 h] id ↔
      ∀ᶠ t in 𝓤, (φ i).Eval ![h t] fun a ↦ rep a t := by
    have h₁ := Ultrapower.eval_germ (𝓤 := 𝓤) (φ i) ![h] rep
    have h₂ : (fun a ↦ Ultrapower.germ L 𝓤 (rep a)) = id := funext fun a ↦ (hrep a).symm
    rw [h₂] at h₁
    refine Iff.trans (iff_of_eq ?_) (h₁.trans (eventually_congr (.of_forall fun t ↦ iff_of_eq ?_)))
    · exact congrArg (fun e ↦ (φ i).Eval e id) (funext fun k ↦ by rw [Subsingleton.elim k 0]; rfl)
    · exact congrArg (fun e ↦ (φ i).Eval e fun a ↦ rep a t)
        (funext fun k ↦ by rw [Subsingleton.elim k 0]; rfl)
  obtain ⟨y, hy⟩ := TauCeti.exists_forall_of_antitone (J := fun n : ℕ ↦ Set.Ici n)
    (fun _ _ h ↦ Set.Ici_subset_Ici.mpr h) (by
      ext t
      simpa using ⟨t + 1, by omega⟩) (Y := fun _ ↦ B)
    fun i t z ↦ (φ i).Eval ![z] fun a ↦ rep a t
  refine ⟨Ultrapower.germ L 𝓤 y, fun i ↦ (hev i y).mpr ?_⟩
  obtain ⟨x, hx⟩ := hφ i
  obtain ⟨h, rfl⟩ := Ultrapower.exists_eq_germ x
  have h₁ : ∀ᶠ t in 𝓤, ∀ j ≤ i, (φ j).Eval ![h t] fun a ↦ rep a t :=
    (Set.finite_Iic i).eventually_all.mpr fun j hj ↦ (hev j h).mp (hx j hj)
  have h₂ : ∀ᶠ t in 𝓤, i ≤ t :=
    (Nat.hyperfilter_le_atTop : (𝓤 : Filter ℕ) ≤ atTop) (eventually_ge_atTop i)
  exact (h₁.and h₂).mono fun t ht ↦ hy i t ht.2 ⟨h t, ht.1⟩

end FFL.FirstOrder

namespace FFL.FirstOrder.Arithmetic

open P0026
open scoped FFL.FirstOrder.Arithmetic

/-- **Countable saturation** for conditions that are definable with parameters: if any finitely many
conditions of a sequence can be satisfied at once, then all of them can. -/
def CountablySaturated (N : Type*) [ORingStructure N] : Prop :=
  ∀ Q : ℕ → N → Prop, (∀ j, ℒₒᵣ-predicate (Q j)) → (∀ j, ∃ x, ∀ i ≤ j, Q i x) → ∃ x, ∀ j, Q j x

/-- Every model of Peano arithmetic with three subsets has a countably saturated extension that
satisfies the same expressible properties of elements of the model. Moreover, countably many
expressible properties of one element are satisfied at once, if any finitely many of them are. -/
theorem MarkedModel.exists_countablySaturated (K : MarkedModel) :
    ∃ (N : MarkedModel) (j : K → N),
      (∀ {n : ℕ} {R : ∀ K : MarkedModel, (Fin n → K) → Prop}, Expressible R →
        ∀ v : Fin n → K, R N (j ∘ v) ↔ R K v) ∧ CountablySaturated N ∧
      ∀ R : ℕ → ∀ K : MarkedModel, (Fin 1 → K) → Prop, (∀ i, Expressible (R i)) →
        (∀ n, ∃ x, ∀ i ≤ n, R i N ![x]) → ∃ x, ∀ i, R i N ![x] := by
  have : Nonempty K := ⟨0⟩
  obtain ⟨N, _, s, _, j, hsat⟩ := FFL.FirstOrder.exists_countablySaturated (L := Lm) K
  have hj {n : ℕ} (θ : Semisentence Lm n) (v : Fin n → K) :
      N ⊧/(j.emb ∘ v) θ ↔ K ⊧/v θ := by
    simpa using j.isElementary (φ := Rewriting.emb θ) trivial v fun _ ↦ 0
  have hsat' (θ : ℕ → Semisentence Lm 1) (h : ∀ n, ∃ x : N, ∀ i ≤ n, N ⊧/![x] (θ i)) :
      ∃ x : N, ∀ i, N ⊧/![x] (θ i) := by
    simpa using hsat (fun i ↦ Rewriting.emb (θ i)) (by simpa using h)
  obtain ⟨_, P, rfl⟩ := exists_eq_marked N
  have hN : N↓[ℒₒᵣ] ⊧* 𝗣𝗔 := models_theory_iff.2 fun σ hσ ↦ by
    have h₁ : K ⊧/![] (σ.lMap toLm) :=
      (eval_lMap_toLm K.mark σ ![] Empty.elim).mpr (Theory.models K 𝗣𝗔 hσ)
    have h₂ : (σ.lMap toLm).Evalb (s := markedStructure P) ![] := by
      have := (hj (σ.lMap toLm) ![]).mpr h₁
      rwa [Matrix.empty_eq (_ ∘ _)] at this
    exact (eval_lMap_toLm P σ ![] Empty.elim).mp h₂
  let _ : Tarski.Structure Lm N := markedStructure P
  refine ⟨⟨N, P⟩, j.emb, fun ⟨θ, hθ⟩ v ↦ ?_, fun Q hQ h ↦ ?_, fun R hR h ↦ ?_⟩
  · exact (hθ ⟨N, P⟩ _).symm.trans ((hj θ v).trans (hθ K v))
  · have hQ' (i : ℕ) : ∃ φ : Semiformula ℒₒᵣ N 1, ∀ v, φ.Eval v id ↔ Q i (v 0) :=
      let ⟨φ, hφ⟩ := hQ i
      ⟨φ, fun v ↦ hφ v⟩
    choose φ hφ using hQ'
    have h₁ (i : ℕ) (x : N) :
        ((φ i).lMap toLm).Eval (s := markedStructure P) ![x] id ↔ Q i x :=
      (eval_lMap_toLm P (φ i) ![x] id).trans (hφ i ![x])
    obtain ⟨x, hx⟩ := hsat (fun i ↦ (φ i).lMap toLm) fun n ↦
      (h n).imp fun x hx i hi ↦ (h₁ i x).mpr (hx i hi)
    exact ⟨x, fun i ↦ (h₁ i x).mp (hx i)⟩
  · choose θ hθ using hR
    obtain ⟨x, hx⟩ := hsat' θ fun n ↦
      (h n).imp fun x hx i hi ↦ (hθ i ⟨N, P⟩ ![x]).mpr (hx i hi)
    exact ⟨x, fun i ↦ (hθ i ⟨N, P⟩ ![x]).mp (hx i)⟩

end FFL.FirstOrder.Arithmetic
