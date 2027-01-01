module

public import Formalized.Common.EnumerableTypes

/-!
# Recursive saturation for formulas in one variable

A structure is recursively saturated if it realizes every recursive type over finitely many of its
elements that is finitely satisfied in it. The types may have any finite number of variables. For
models of Peano arithmetic it is enough to consider types in one variable
(`FFL.FirstOrder.Arithmetic.recursivelySaturated_iff_one_variable`), because finite tuples have
codes.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

universe u

namespace FFL.FirstOrder.Arithmetic

open Encodable

/-- The formula `∃ e, C(v,e) ∧ χ(e)`, where `e` is a tuple of length `l`. -/
private def compose {l n : ℕ} (C : ArithmeticSemisentence (n + l)) (χ : ArithmeticSemisentence l) :
    ArithmeticSemisentence n :=
  ∃¹^[l] (C ⋏ (χ ⇜ fun i ↦ (#(i.addCast n) : ClosedSemiterm ℒₒᵣ (n + l))))

/-- If `C(v,e)` says that `e` is the tuple `w`, then `compose C χ` holds for `v` if and only if `χ`
holds for `w`. -/
private theorem eval_compose {M : Type u} [ORingStructure M] {l n : ℕ}
    {C : ArithmeticSemisentence (n + l)} {v : Fin n → M} {w : Fin l → M}
    (hC : ∀ e, M ⊧/(Matrix.appendr e v) C ↔ e = w) (χ : ArithmeticSemisentence l) :
    M ⊧/v (compose C χ) ↔ M ⊧/w χ := by
  have h (e : Fin l → M) : M ⊧/(Matrix.appendr e v)
      (χ ⇜ fun i ↦ (#(i.addCast n) : ClosedSemiterm ℒₒᵣ (n + l))) ↔ M ⊧/e χ := by
    rw [Semiformula.eval_substs]
    refine iff_of_eq (congrArg (fun e ↦ M ⊧/e χ) (funext fun i ↦ ?_))
    simp
  rw [compose, Semiformula.eval_exsItr]
  simp only [LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq, h, hC,
    exists_eq_left]

/-- The formula `compose C χ` can be computed from `χ`. -/
private theorem computable_compose {l n : ℕ} (C : ArithmeticSemisentence (n + l)) :
    Computable (compose C) := by
  have hq : ∀ (l : ℕ) (φ : ArithmeticSemisentence (n + l)),
      (⌜(∃¹^[l] φ : ArithmeticSemisentence n)⌝ : ℕ) = (fun x : ℕ ↦ ^∃ x)^[l] ⌜φ⌝ := by
    intro l
    induction l with
    | zero => exact fun _ ↦ rfl
    | succ l ih =>
      intro φ
      rw [exsItr_succ, ih, Sentence.quote_ex, Function.iterate_succ_apply]
  obtain ⟨W, hW⟩ : ∃ W : ℕ, ∀ χ : ArithmeticSemisentence l,
      (⌜(χ ⇜ fun i ↦ (#(i.addCast n) : ClosedSemiterm ℒₒᵣ (n + l)))⌝ : ℕ) = subst ℒₒᵣ W ⌜χ⌝ :=
    ⟨_, fun χ ↦ Semisentence.quote_substs _ χ⟩
  have h₁ : Computable fun x : ℕ ↦ (⌜C⌝ : ℕ) ^⋏ subst ℒₒᵣ W x :=
    computable_iff_sigma1.mpr (by definability)
  have h₂ : Computable fun x : ℕ ↦ (^∃ x : ℕ) := computable_iff_sigma1.mpr (by definability)
  have h₃ : ∀ l : ℕ, Computable (fun x : ℕ ↦ (^∃ x : ℕ))^[l] := fun l ↦ by
    induction l with
    | zero => exact Computable.id
    | succ l ih => exact ih.comp h₂
  refine Computable.encode_iff.mp (((h₃ l).comp (h₁.comp Computable.encode)).of_eq fun χ ↦ ?_)
  rw [← Sentence.quote_eq_encode_nat, ← Sentence.quote_eq_encode_nat, compose, hq,
    Sentence.quote_and, hW]

/-- There is a formula which says that the tuple `e` consists of the first `k` entries of the
sequence `x` and of the tuple `b`. -/
private theorem exists_entriesFormula (k m : ℕ) : ∃ C : ArithmeticSemisentence ((1 + m) + (k + m)),
    ∀ (M : Type u) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (x : M) (b : Fin m → M) (e : Fin (k + m) → M),
      M ⊧/(Matrix.appendr e (Fin.append ![x] b)) C ↔
        e = Fin.append (fun i : Fin k ↦ x.[((i : ℕ) : M)]) b := by
  have key (i : Fin (k + m)) : ∃ ψ : ArithmeticSemisentence ((1 + m) + (k + m)),
      ∀ (M : Type u) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (x : M) (b : Fin m → M)
        (e : Fin (k + m) → M), M ⊧/(Matrix.appendr e (Fin.append ![x] b)) ψ ↔
          e i = Fin.append (fun i : Fin k ↦ x.[((i : ℕ) : M)]) b i := by
    induction i using Fin.addCases with
    | left i =>
      refine ⟨nthDef.val ⇜ ![#((Fin.castAdd m i).addCast (1 + m)),
        #((Fin.castAdd m (0 : Fin 1)).addNat (k + m)), (↑(i : ℕ) : ClosedSemiterm ℒₒᵣ _)],
        fun M _ _ x b e ↦ ?_⟩
      simp [Semiformula.eval_substs]
    | right j =>
      refine ⟨“!!#((Fin.natAdd k j).addCast (1 + m)) = !!#((Fin.natAdd 1 j).addNat (k + m))”,
        fun M _ _ x b e ↦ ?_⟩
      simp
  choose ψ hψ using key
  refine ⟨Matrix.conj ψ, fun M _ _ x b e ↦ ?_⟩
  simp only [Matrix.conj_hom_prop, hψ]
  exact ⟨fun h ↦ funext h, fun h i ↦ congrFun h i⟩

/-- **Recursive saturation for formulas in one variable is enough.** A model of Peano arithmetic is
recursively saturated if and only if it realizes every recursive type in one variable over finitely
many of its elements that is finitely satisfied in it. The reason is that finite tuples have codes.
-/
theorem recursivelySaturated_iff_one_variable {M : Type u} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] :
    RecursivelySaturated ℒₒᵣ M ↔ ∀ (m : ℕ) (p : FirstOrder.Type ℒₒᵣ (Fin m) 1) (b : Fin m → M),
      p.IsRecursive → p.FinitelySatisfied M b → p.Realized M b := by
  classical
  refine ⟨fun h ↦ h 1, fun h k m p b hp hfin ↦ ?_⟩
  obtain ⟨C, hC⟩ := exists_entriesFormula k m
  have hT (χ : ArithmeticSemisentence (k + m)) (x : M) : M ⊧/(Fin.append ![x] b) (compose C χ) ↔
      M ⊧/(Fin.append (fun i : Fin k ↦ x.[((i : ℕ) : M)]) b) χ := eval_compose (hC M x b) χ
  -- the formulas `φ(x_0, …, x_(k-1), b)` for `φ ∈ p`, where `x_i` is the entry of `x`
  have hS : REPred fun τ : ArithmeticSemisentence (1 + m) ↦
      ∃ χ, Rew.unbindParams ℒₒᵣ k m ▹ χ ∈ p ∧ compose C χ = τ := by
    obtain ⟨g, hg, hgσ⟩ := computable_encode_unbindParams ℒₒᵣ k m
    have h₁ : REPred fun χ : ArithmeticSemisentence (k + m) ↦ Rew.unbindParams ℒₒᵣ k m ▹ χ ∈ p :=
      (hp.to_re.comp (hg.comp Computable.encode)).of_eq fun χ ↦ by
        rw [hgσ, encode_injective.mem_set_image]
    exact ((h₁.comp Computable.snd).and ((PrimrecPred.computablePred Primrec.eq).to_re.comp
      (((computable_compose C).comp .snd).pair .fst))).projection
  obtain ⟨x, hx⟩ := exists_realizes_of_rePred_of_forall (h m · b) hS fun s hs ↦ by
    choose! F hF hFs using hs
    obtain ⟨a, ha⟩ := hfin (s.image fun τ ↦ Rew.unbindParams ℒₒᵣ k m ▹ F τ) <| by
      intro φ hφ
      obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hφ)
      exact hF τ hτ
    refine ⟨![matrixToVec a], fun τ hτ ↦ ?_⟩
    rw [← hFs τ hτ, hT]
    have := ha (Rew.unbindParams ℒₒᵣ k m ▹ F τ) (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hτ))
    rw [← Semiformula.eval_bindParams, Rew.bindParams_app_unbindParams_app] at this
    simpa using this
  refine ⟨fun i ↦ (x 0).[((i : ℕ) : M)], fun φ hφ ↦ ?_⟩
  have := hx (compose C (Rew.bindParams ℒₒᵣ k m ▹ φ)) ⟨_, by simpa using hφ, rfl⟩
  rw [Matrix.fun_eq_vec_one (v := x), hT] at this
  rwa [Semiformula.eval_bindParams] at this

end FFL.FirstOrder.Arithmetic
