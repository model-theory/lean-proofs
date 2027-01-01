module

public import Mathlib.ModelTheory.Skolem
public import Formalized.Common.PeanoMathlib.Code
public import Formalized.Common.PeanoMathlib.Elementary
import TauCeti.ModelTheory.Saturation.Ultraproduct
import TauCeti.Order.Filter.Ultrafilter

/-!
# Countable recursively saturated models

Every completion of Peano arithmetic has a countable recursively saturated model
(`PA.exists_countable_isRecursivelySaturated`). The proof uses only the notions of Mathlib.

Let `K` be a model of Peano arithmetic, and let `U` be an ultrapower of `K` with respect to a
nonprincipal ultrafilter on `ℕ`. If a countable set of formulas with finitely many parameters is
finitely satisfied in `U`, then it is satisfied in `U`. For every recursive type `q` in `m`
parameters we choose a function `U ^ m → U` that takes the parameters to an element which satisfies
the type, if there is one. By the theorem of Löwenheim and Skolem there is a countable elementary
substructure of `U` that is closed under all these functions. It is recursively saturated.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Cardinal Filter
open Encodable

namespace PA

/-- The recursive types in one variable with `m` parameters. -/
def RecType (m : ℕ) : Type :=
  {q : Set (lang.BoundedFormula (Fin m) 1) // ComputablePred fun c : ℕ => ∃ χ ∈ q, code χ = c}

/-- There are only countably many recursive types. -/
instance (m : ℕ) : Countable (RecType m) := by
  have h (q : RecType m) := Nat.Partrec.Code.exists_code.mp (q.2.to_re)
  choose c hc using h
  refine Function.Injective.countable (f := c) fun q q' h => Subtype.ext ?_
  have key (q : RecType m) (n : ℕ) : (∃ χ ∈ q.1, code χ = n) ↔ ((c q).eval n).Dom := by
    rw [hc]; simp [Part.assert]
  ext φ
  have mem (q : RecType m) : φ ∈ q.1 ↔ ((c q).eval (code φ)).Dom := by
    rw [← key]
    exact ⟨fun h => ⟨φ, h, rfl⟩, fun ⟨χ, hχ, e⟩ => code_injective e ▸ hχ⟩
  rw [mem, mem, h]

/-- A language with one function symbol for every recursive type. -/
def witnessLang : Language := ⟨RecType, fun _ => Empty⟩

instance (n : ℕ) : Countable (Func n) := by
  let f : Func n → ℕ
    | .zero => 0
    | .one => 1
    | .add => 0
    | .mul => 1
  refine Function.Injective.countable (f := f) fun x y h => ?_
  cases x <;> cases y <;> simp_all [f]

instance (n : ℕ) : Countable (Rel n) := by
  refine Function.Injective.countable (f := fun _ : Rel n => 0) fun x y _ => ?_
  cases x
  cases y
  rfl

theorem card_sum_witnessLang : (lang.sum witnessLang).card ≤ ℵ₀ := by
  have h₁ (n : ℕ) : Countable ((lang.sum witnessLang).Functions n) :=
    inferInstanceAs (Countable (Func n ⊕ RecType n))
  have h₂ (n : ℕ) : Countable ((lang.sum witnessLang).Relations n) :=
    inferInstanceAs (Countable (Rel n ⊕ Empty))
  exact Cardinal.mk_le_aleph0_iff.mpr (inferInstanceAs (Countable (_ ⊕ _)))

/-- Every structure `K` has an elementarily equivalent structure `U` in which a countable set of
formulas in one variable, with finitely many parameters, is satisfied by one element, if every
finite part of it is. The structure `U` is an ultrapower of `K`. -/
theorem exists_elementarilyEquivalent_forall_realize {L : Language} (K : Type) [L.Structure K]
    [Nonempty K] : ∃ (U : Type) (_ : L.Structure U), (K ≅[L] U) ∧
      ∀ (m : ℕ) (a : Fin m → U) (q : Set (L.BoundedFormula (Fin m) 1)), q.Countable →
        (∀ s : Finset (L.BoundedFormula (Fin m) 1), ↑s ⊆ q → ∃ x : U, ∀ φ ∈ s, φ.Realize a ![x]) →
        ∃ x : U, ∀ φ ∈ q, φ.Realize a ![x] := by
  classical
  let 𝓤 : Ultrafilter ℕ := hyperfilter ℕ
  have h𝓤 : ¬CountableInterFilter (𝓤 : Filter ℕ) :=
    not_countableInterFilter_of_le_cofinite _ hyperfilter_le_cofinite
  refine ⟨(𝓤 : Filter ℕ).Product fun _ => K, inferInstance, elementarilyEquivalent_iff.mpr
    fun φ => ((Ultraproduct.sentence_realize (u := 𝓤) (M := fun _ => K) φ).trans (by simp)).symm,
    fun m a q hq hfin => ?_⟩
  have key (φ : L.BoundedFormula (Fin m) 1) (x : Fin 1 → (𝓤 : Filter ℕ).Product fun _ => K) :
      φ.toFormula.Realize (Sum.elim a x) ↔ φ.Realize a ![x 0] := by
    rw [BoundedFormula.realize_toFormula, Sum.elim_comp_inl, Sum.elim_comp_inr,
      ← Matrix.fun_eq_vec_one (v := x)]
  obtain ⟨x, hx⟩ := Ultraproduct.exists_realize_of_countable h𝓤 a
    (BoundedFormula.toFormula '' q) (hq.image _) fun s hs => by
      choose! F hF using hs
      obtain ⟨x, hx⟩ := hfin (s.image F) fun φ hφ => by
        obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.mp hφ
        exact (hF hψ).1
      refine ⟨![x], fun ψ hψ => ?_⟩
      rw [← (hF hψ).2, key]
      exact hx _ (Finset.mem_image_of_mem F hψ)
  exact ⟨x 0, fun φ hφ => (key φ x).mp (hx _ ⟨φ, hφ, rfl⟩)⟩

/-- It is enough to find a structure for the language of arithmetic with the properties in the next
theorem, because such a structure is a model of Peano arithmetic. -/
theorem exists_model_of_structure {K : Type*} [Model K] {S : Type} [i : lang.Structure S]
    (hc : Countable S) (hS : IsRecursivelySaturated S) (h : K ≅[lang] S) :
    ∃ (M : Type) (_ : Model M), Countable M ∧ IsRecursivelySaturated M ∧ (K ≅[lang] M) := by
  obtain ⟨m, rfl⟩ := exists_model_eq h
  exact ⟨S, m, hc, hS, h⟩

/-- **Countable recursively saturated models.** For every model `K` of Peano arithmetic there is a
countable recursively saturated model that satisfies the same sentences. -/
theorem exists_countable_isRecursivelySaturated (K : Type) [Model K] :
    ∃ (M : Type) (_ : Model M), Countable M ∧ IsRecursivelySaturated M ∧ (K ≅[lang] M) := by
  classical
  obtain ⟨U, _, hKU, hU⟩ := exists_elementarilyEquivalent_forall_realize (L := lang) K
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have : Infinite U := hKU.infinite
  -- the functions that find an element which satisfies a type
  let w {m : ℕ} (q : RecType m) (a : Fin m → U) : U :=
    if h : ∃ x : U, ∀ φ ∈ q.1, φ.Realize a ![x] then h.choose else Classical.arbitrary U
  let : witnessLang.Structure U := ⟨fun q a => w q a, fun r => r.elim⟩
  obtain ⟨S, -, hS⟩ := exists_elementarySubstructure_card_eq (lang.sum witnessLang) (∅ : Set U)
    aleph0.{0} le_rfl (by simp) (by simpa using card_sum_witnessLang) (by simp)
  let : lang.Structure S := (LHom.sumInl : lang →ᴸ lang.sum witnessLang).reduct S
  have hSU {m n : ℕ} (φ : lang.BoundedFormula (Fin m) n) (a : Fin m → S) (x : Fin n → S) :
      φ.Realize (fun i => (a i : U)) (fun i => (x i : U)) ↔ φ.Realize a x := by
    have h := S.subtype.map_boundedFormula (LHom.sumInl.onBoundedFormula φ) a x
    rwa [LHom.realize_onBoundedFormula, LHom.realize_onBoundedFormula] at h
  have vec_eq (x : S) : (fun i => ((![x] : Fin 1 → S) i : U)) = ![(x : U)] :=
    funext fun i => by rw [Subsingleton.elim i 0]; rfl
  refine exists_model_of_structure (S := S) (Cardinal.mk_le_aleph0_iff.mp (by simpa using hS.le))
    (fun m a q hq hfin => ?_) (hKU.trans (elementarilyEquivalent_iff.mpr fun φ => ?_))
  · have h : ∃ x : U, ∀ φ ∈ q, φ.Realize (fun i => (a i : U)) ![x] :=
      hU m _ q ((Set.countable_univ_iff.mpr (code_injective (m := m) (n := 1)).countable).mono
        (Set.subset_univ q)) fun s hs => by
          obtain ⟨x, hx⟩ := hfin s hs
          refine ⟨x, fun φ hφ => ?_⟩
          rw [← vec_eq]
          exact (hSU φ a ![x]).mpr (hx φ hφ)
    -- the witness lies in `S`, because `S` is closed under the functions
    let q' : RecType m := ⟨q, hq⟩
    have hw : w q' (fun i => (a i : U)) ∈ S :=
      S.toSubstructure.fun_mem (Sum.inr q' : (lang.sum witnessLang).Functions m) _ fun i => (a i).2
    refine ⟨⟨_, hw⟩, fun φ hφ => (hSU φ a _).mp ?_⟩
    rw [vec_eq]
    have hw' : w q' (fun i => (a i : U)) = h.choose := dite_eq_left h
    simp only [hw']
    exact h.choose_spec φ hφ
  · have h := S.subtype.map_sentence (LHom.sumInl.onSentence φ)
    rw [LHom.realize_onSentence, LHom.realize_onSentence] at h
    exact h.symm

end PA
