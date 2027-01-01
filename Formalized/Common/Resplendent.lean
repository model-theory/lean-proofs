module

public import Formalized.Common.MarkedModels
public import Formalized.Common.PeanoAut
public import Formalized.Common.RecursiveFormulas
public import Formalized.P0026.Marks
public import Formalized.P0028.Defs

/-!
# Resplendence with parameters

A countable recursively saturated model `M` of Peano arithmetic is resplendent (Barwise and Schlipf,
Ressayre): if a formula with new predicates and with parameters from `M` can be satisfied by
predicates on an elementary extension of `M`, then it can be satisfied by predicates on `M`. The
file `Formalized.P0026.Marks` contains the case of a sentence with three new unary predicates. Here
we add parameters, and a uniform version with a nonstandard number.

* `exists_marks_of_expressible`: resplendence for a property of models with three subsets that is
  expressible in the sense of `Formalized.Common.MarkedModels`.
* `exists_nonstandard_marks`: suppose that the property has one more argument, and that it can be
  satisfied on elementary extensions for arbitrarily large natural numbers `n` in this place. Then
  it can be satisfied on `M` for some nonstandard element. So we can replace infinitely many
  conditions with the numbers `0, 1, 2, …` by one property that speaks about all numbers below `n`.
* `Expressible.exists_consequences`: the same statement without elementary extensions. The formulas
  without new predicates that follow from the property form a recursively enumerable set, and the
  property can be satisfied on `M` if these formulas are true in `M`.
* `exists_common_marks`: suppose that each of two properties can be satisfied on some model. Then
  both can be satisfied on `M` with one common element `v`, if almost all elements of `M` look like
  the elements in the two models. This is a form of Robinson's joint consistency theorem.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic (numeral)
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0026

variable {M : Type} [ORingStructure M] [Nonempty M] [Countable M]

/-! ### Resplendence for a formula with parameters -/

/-- If a formula with parameters is compatible with `M`, then it holds for some subsets of `M`. -/
theorem exists_marks_of_compatible (hM : RecursivelySaturated ℒₒᵣ M) {γ : Formula Lm M}
    (h : Compatible γ) : ∃ Q : Fin 3 → M → Prop, γ.Evalf (M := Marked M Q) id := by
  obtain ⟨c, h₀, hc⟩ := exists_isGeneric hM h
  refine ⟨fun i b ↦ Forced c (markAt i &b) ![], ?_⟩
  have h₁ : Forced c γ ![] := ⟨0, fun I hI ↦ by simpa [h₀, Matrix.empty_eq] using hI⟩
  exact (hc.eval_iff_forced (markedStructure _) hc.eval_rel_iff_forced _ _).mpr h₁

/-- The formula `θ` with the parameters `b`. -/
def withParams {m : ℕ} (θ : Semisentence Lm m) (b : Fin m → M) : Formula Lm M :=
  Rew.bind (fun i ↦ &(b i)) Empty.elim ▹ θ

omit [ORingStructure M] [Nonempty M] [Countable M] in
lemma eval_withParams {K : Type} (s : Tarski.Structure Lm K) {m : ℕ} (θ : Semisentence Lm m)
    (b : Fin m → M) (f : M → K) :
    (withParams θ b).Evalf (s := s) f ↔ θ.Evalb (s := s) fun i ↦ f (b i) := by
  simp [withParams, Semiformula.eval_rew, Function.comp_def, Empty.eq_elim]

/-- The equations between the entries of `b`. -/
private noncomputable def equations {m : ℕ} (b : Fin m → M) : ArithmeticSemisentence m :=
  open Classical in
  ((Finset.univ.filter fun p : Fin m × Fin m ↦ b p.1 = b p.2).toList.map
    fun p ↦ eqAt #p.1 #p.2).conj

omit [ORingStructure M] [Nonempty M] [Countable M] in
private lemma eval_equations {N : Type} [ORingStructure N] {m : ℕ} (b : Fin m → M)
    (b' : Fin m → N) : N ⊧/b' (equations b) ↔ ∀ i j, b i = b j → b' i = b' j := by
  classical
  simp [equations, List.map_conj_prop, eval_eqAt]

omit [Countable M] in
/-- A formula with the parameters `b` is compatible with `M`, if every arithmetical formula that is
true at `b` is true in some expansion in which the formula holds. -/
theorem compatible_withParams {m : ℕ} {θ : Semisentence Lm m} {b : Fin m → M}
    (h : ∀ σ : ArithmeticSemisentence m, M ⊧/b σ → ∃ (N : Type) (_ : ORingStructure N)
      (_ : Nonempty N) (b' : Fin m → N) (P : Fin 3 → N → Prop),
        N ⊧/b' σ ∧ (Marked N P) ⊧/b' θ) : Compatible (withParams θ b) := by
  classical
  refine compatible_of_forall (Set.range b) (fun x hx ↦ ?_) fun χ hχ hχM ↦ ?_
  · rcases Semiformula.fvar?_rew hx with ⟨i, hi⟩ | ⟨z, -, -⟩
    · exact ⟨i, by simpa [eq_comm] using hi⟩
    · exact z.elim
  · let σ : ArithmeticSemisentence m := (Rew.bind ![] fun x ↦
      if hx : ∃ i, b i = x then #hx.choose else ((0 : ℕ) : ClosedSemiterm ℒₒᵣ m)) ▹ χ
    have hσ {K : Type} (s : Tarski.Structure ℒₒᵣ K) (b' : Fin m → K) (f : M → K)
        (hf : ∀ x, (hx : ∃ i, b i = x) → f x = b' hx.choose) :
        σ.Evalb (s := s) b' ↔ χ.Evalf (s := s) f := by
      rw [show σ = _ from rfl, Semiformula.eval_rew, Matrix.empty_eq (_ ∘ _)]
      refine Semiformula.eval_iff_of_funEqOn χ fun x hx ↦ ?_
      have hx' : ∃ i, b i = x := hχ x hx
      simp [hx', hf x hx']
    obtain ⟨N, _, _, b', P, hN, hP⟩ := h (σ ⋏ equations b) (by
      simpa [eval_equations] using (hσ _ b id fun x hx ↦ hx.choose_spec.symm).mpr hχM)
    obtain ⟨hN, heq⟩ : N ⊧/b' σ ∧ N ⊧/b' (equations b) := by simpa using hN
    rw [eval_equations] at heq
    obtain ⟨y⟩ := ‹Nonempty N›
    let f : M → N := fun x ↦ if hx : ∃ i, b i = x then b' hx.choose else y
    have hf (x) (hx : ∃ i, b i = x) : f x = b' hx.choose := by simp [f, hx]
    have hfb : (fun i ↦ f (b i)) = b' := funext fun i ↦
      have hi : ∃ j, b j = b i := ⟨i, rfl⟩
      (hf _ hi).trans (heq _ _ hi.choose_spec)
    refine ⟨⟨Marked N P, f⟩, ?_, ?_⟩
    · exact (eval_withParams _ θ b f).mpr (by rw [hfb]; exact hP)
    · exact (eval_lMap_toLm P χ ![] f).mpr ((hσ _ b' f hf).mp hN)

/-! ### The uniform version -/

variable {m : ℕ}

/-- The formula `n < x₀` in the variables `x₀, …, xₘ`. -/
noncomputable def gtFormula (m n : ℕ) : ArithmeticSemisentence (1 + m) :=
  (“x y. x < y” : ArithmeticSemisentence 2) ⇜
    ![(↑n : ClosedSemiterm ℒₒᵣ (1 + m)), #(Fin.castAdd m 0)]

omit [Countable M] in
lemma eval_gtFormula [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (n : ℕ) (v : Fin (1 + m) → M) :
    M ⊧/v (gtFormula m n) ↔ (n : M) < v (Fin.castAdd m 0) := by
  simp [gtFormula, numeral_eq_natCast]

lemma computable_gtFormula (m : ℕ) : Computable (gtFormula m) := by
  have h (n : ℕ) : Encodable.encode (gtFormula m n) =
      subst ℒₒᵣ ?[numeral n, ^#(0 : ℕ)] ⌜(“x y. x < y” : ArithmeticSemisentence 2)⌝ := by
    rw [← Sentence.quote_eq_encode_nat, gtFormula, Semisentence.quote_substs]
    simp [Matrix.vecHead, Matrix.vecTail]
  refine Computable.encode_iff.mp ((computable_iff_sigma1.mpr ?_).of_eq fun n ↦ (h n).symm)
  definability

/-- **The uniform version of resplendence.** Suppose that for arbitrarily large natural numbers `n`
the formula `θ(n, b)` holds in expansions of structures in which `b` has the same type. Then
`θ(ν, b)` holds in an expansion of `M` for some nonstandard `ν`. -/
theorem exists_marks_nonstandard [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (hM : RecursivelySaturated ℒₒᵣ M) (θ : Semisentence Lm (1 + m)) (b : Fin m → M)
    (h : ∀ n₀ : ℕ, ∃ n ≥ n₀, ∀ σ : ArithmeticSemisentence (1 + m),
      M ⊧/(Fin.append ![(n : M)] b) σ → ∃ (N : Type) (_ : ORingStructure N) (_ : Nonempty N)
        (b' : Fin (1 + m) → N) (P : Fin 3 → N → Prop), N ⊧/b' σ ∧ (Marked N P) ⊧/b' θ) :
    ∃ (ν : M) (Q : Fin 3 → M → Prop), IsNonstandardElement ν ∧
      (Marked M Q) ⊧/(Fin.append ![ν] b) θ := by
  classical
  let S : ArithmeticSemisentence (1 + m) → Prop := fun σ ↦
    Implies θ (σ.lMap toLm) ∨ ∃ n, gtFormula m n = σ
  have hS : REPred S := (rePred_implies θ).or <|
    ((PrimrecPred.computablePred Primrec.eq).to_re.comp
      (((computable_gtFormula m).comp .snd).pair .fst)).projection
  obtain ⟨a, ha⟩ := exists_realizes_of_rePred hM hS b fun s hs ↦ by
    let l : ArithmeticSemisentence (1 + m) → ℕ := fun σ ↦
      if hσ : ∃ n, gtFormula m n = σ then hσ.choose else 0
    obtain ⟨n, hn, hn'⟩ := h (s.sup l + 1)
    refine ⟨![(n : M)], fun σ hσ ↦ ?_⟩
    by_cases hg : ∃ n, gtFormula m n = σ
    · have hl : gtFormula m (l σ) = σ := by simpa [l, hg] using hg.choose_spec
      rw [← hl, eval_gtFormula]
      have h₁ : l σ < n := lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup hσ)) hn
      simpa using h₁
    · by_contra hcon
      obtain ⟨N, _, _, b', P, h₁, h₂⟩ := hn' (∼σ) (by simpa using hcon)
      have h₃ := ((hs σ hσ).resolve_right hg) (Marked N P) b' h₂
      have h₄ : N ⊧/b' σ := (eval_lMap_toLm P σ b' Empty.elim).mp h₃
      exact absurd h₄ (by simpa using h₁)
  have hν : a = ![a 0] := funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl
  rw [hν] at ha
  refine ⟨a 0, ?_⟩
  have hc : Compatible (withParams θ (Fin.append ![a 0] b)) := by
    refine compatible_withParams fun σ hσ ↦ ?_
    by_contra hcon
    have h₁ : Implies θ ((∼σ).lMap toLm) := by
      intro K _ s _ e he
      obtain ⟨_, P, rfl⟩ := exists_eq_marked K
      by_contra h₂
      refine hcon ⟨K, _, inferInstance, e, P, ?_, he⟩
      have h₃ : ¬(∼σ).Eval (M := K) e Empty.elim := fun h ↦
        h₂ ((eval_lMap_toLm P (∼σ) e Empty.elim).mpr h)
      simpa using h₃
    have h₂ := ha _ (.inl h₁)
    exact absurd hσ (by simpa using h₂)
  obtain ⟨Q, hQ⟩ := exists_marks_of_compatible hM hc
  refine ⟨Q, fun n ↦ ?_, ?_⟩
  · simpa [eval_gtFormula] using ha _ (.inr ⟨n, rfl⟩)
  · exact (eval_withParams _ θ _ id).mp hQ

end P0026

/-! ### Resplendence for expressible properties -/

namespace FFL.FirstOrder.Arithmetic

open P0026

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] [Countable M]

/-- **Resplendence** (Barwise and Schlipf, Ressayre). Let `R` be an expressible property of models
with three subsets, and let `b` be a tuple of elements of a countable recursively saturated model
`M`. If some elementary extension of `M` has three subsets such that `R` is true at `b`, then `M`
itself has three such subsets. -/
theorem exists_marks_of_expressible (hM : RecursivelySaturated ℒₒᵣ M) {m : ℕ}
    {R : ∀ K : MarkedModel, (Fin m → K) → Prop} (hR : Expressible R) (b : Fin m → M) {N : Type}
    [ORingStructure N] [N↓[ℒₒᵣ] ⊧* 𝗣𝗔] {j : M → N} (hj : P0028.IsElementary j)
    (P : Fin 3 → N → Prop) (h : R ⟨N, P⟩ (j ∘ b)) : ∃ Q : Fin 3 → M → Prop, R ⟨M, Q⟩ b := by
  have : Nonempty M := ⟨0⟩
  obtain ⟨θ, hθ⟩ := hR
  obtain ⟨Q, hQ⟩ := exists_marks_of_compatible hM (compatible_withParams (θ := θ) (b := b)
    fun σ hσ ↦ ⟨N, _, ⟨0⟩, j ∘ b, P, (hj _ σ b).mp hσ, (hθ ⟨N, P⟩ _).mpr h⟩)
  exact ⟨Q, (hθ ⟨M, Q⟩ b).mp ((eval_withParams _ θ b id).mp hQ)⟩

/-- **The uniform version of resplendence.** Let `R` be an expressible property of a model with
three subsets, of one element and of a tuple. Suppose that for arbitrarily large natural numbers `n`
some elementary extension of `M` has three subsets such that `R` is true at `n` and `b`. Then there
is a nonstandard element `ν` of `M` such that `M` has three subsets with this property at `ν` and
`b`. -/
theorem exists_nonstandard_marks (hM : RecursivelySaturated ℒₒᵣ M) {m : ℕ}
    {R : ∀ K : MarkedModel, K → (Fin m → K) → Prop}
    (hR : Expressible fun K (v : Fin (m + 1) → K) ↦ R K (v 0) fun i ↦ v i.succ) (b : Fin m → M)
    (h : ∀ n₀ : ℕ, ∃ n ≥ n₀, ∃ (N : Type) (_ : ORingStructure N) (_ : N↓[ℒₒᵣ] ⊧* 𝗣𝗔)
      (j : M → N) (P : Fin 3 → N → Prop), P0028.IsElementary j ∧ R ⟨N, P⟩ (n : N) (j ∘ b)) :
    ∃ (ν : M) (Q : Fin 3 → M → Prop), IsNonstandardElement ν ∧ R ⟨M, Q⟩ ν b := by
  have : Nonempty M := ⟨0⟩
  obtain ⟨θ, hθ⟩ : Expressible fun K (v : Fin (1 + m) → K) ↦
      R K (v (Fin.castAdd m 0)) fun i ↦ v (Fin.natAdd 1 i) :=
    hR.comp (F := fun K (v : Fin (1 + m) → K) ↦ v (Fin.castAdd m 0) :> fun i ↦ v (Fin.natAdd 1 i))
      (.vecCons (.proj _) fun i ↦ .proj _)
  have hθ' (K : MarkedModel) (x : K) (v : Fin m → K) :
      K ⊧/(Fin.append ![x] v) θ ↔ R K x v := (hθ K _).trans (by simp)
  obtain ⟨ν, Q, hν, hQ⟩ := exists_marks_nonstandard hM θ b fun n₀ ↦ by
    obtain ⟨n, hn, N, _, _, j, P, hj, hR⟩ := h n₀
    refine ⟨n, hn, fun σ hσ ↦ ⟨N, _, ⟨0⟩, Fin.append ![(n : N)] (j ∘ b), P, ?_,
      (hθ' ⟨N, P⟩ _ _).mpr hR⟩⟩
    have h₁ : j (n : M) = n := by
      have := (hj 1 (“y. y = ↑n” ⇜ ![#0]) ![(n : M)]).mp (by simp [numeral_eq_natCast])
      simpa [numeral_eq_natCast] using this
    have h₂ : Fin.append ![(n : N)] (j ∘ b) = j ∘ Fin.append ![(n : M)] b := by
      funext i
      refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
      · rw [Subsingleton.elim i 0]
        simp [h₁]
      · simp
    rw [h₂]
    exact (hj _ σ _).mp hσ
  exact ⟨ν, Q, hν, (hθ' ⟨M, Q⟩ ν b).mp hQ⟩

omit [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] [Countable M] in
/-- **The consequences of an expressible property.** For every expressible property `R` there is a
recursively enumerable set `S` of formulas of arithmetic such that all of them are true whenever `R`
is true, and such that `R` can be satisfied by three subsets of a countable recursively saturated
model as soon as all of them are true. -/
theorem Expressible.exists_consequences {m : ℕ} {R : ∀ K : MarkedModel, (Fin m → K) → Prop}
    (hR : Expressible R) : ∃ S : ArithmeticSemisentence m → Prop, REPred S ∧
      (∀ (K : MarkedModel) (v : Fin m → K), R K v → ∀ σ, S σ → K ⊧/v σ) ∧
      ∀ {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] [Countable M],
        RecursivelySaturated ℒₒᵣ M → ∀ b : Fin m → M, (∀ σ, S σ → M ⊧/b σ) →
          ∃ Q : Fin 3 → M → Prop, R ⟨M, Q⟩ b := by
  obtain ⟨θ, hθ⟩ := hR
  refine ⟨fun σ ↦ Implies θ (σ.lMap toLm), rePred_implies θ, fun K v hv σ hσ ↦ ?_,
    fun {M} _ _ _ hM b h ↦ ?_⟩
  · have : Nonempty K := ⟨0⟩
    exact (eval_lMap_toLm K.mark σ v Empty.elim).mp (hσ (Marked K K.mark) v ((hθ K v).mpr hv))
  · have : Nonempty M := ⟨0⟩
    obtain ⟨Q, hQ⟩ := exists_marks_of_compatible hM (compatible_withParams (θ := θ) (b := b)
      fun σ hσ ↦ by
        by_contra hcon
        have h₁ : Implies θ ((∼σ).lMap toLm) := by
          intro K _ s _ e he
          obtain ⟨_, P, rfl⟩ := exists_eq_marked K
          by_contra h₂
          refine hcon ⟨K, _, inferInstance, e, P, ?_, he⟩
          have h₃ : ¬(∼σ).Eval (M := K) e Empty.elim := fun h ↦
            h₂ ((eval_lMap_toLm P (∼σ) e Empty.elim).mpr h)
          simpa using h₃
        exact absurd hσ (by simpa using h _ h₁))
    exact ⟨Q, (hθ ⟨M, Q⟩ b).mp ((eval_withParams _ θ b id).mp hQ)⟩

/-- **Two expressible properties with a common element.** The property `R₁` is true for the elements
`v₁` of a model `N₁` with three subsets, and `R₂` is true for the elements `v₂` of `N₂`. If for
almost all elements `v` of `M`, in the sense of a filter, the elements `v, b₁` satisfy any given
formula that is true for `v₁`, and similarly for `v, b₂` and `v₂`, then for some `v` there are
subsets of `M` with the property `R₁` at `v, b₁` and others with the property `R₂` at `v, b₂`. -/
theorem exists_common_marks (hM : RecursivelySaturated ℒₒᵣ M) {m : ℕ}
    {R₁ R₂ : ∀ K : MarkedModel, (Fin (m + 1) → K) → Prop} (h₁ : Expressible R₁)
    (h₂ : Expressible R₂) (b₁ b₂ : Fin m → M) {𝓕 : Filter M} [𝓕.NeBot]
    {N₁ N₂ : MarkedModel} {v₁ : Fin (m + 1) → N₁} {v₂ : Fin (m + 1) → N₂}
    (hN₁ : R₁ N₁ v₁) (hN₂ : R₂ N₂ v₂)
    (hv₁ : ∀ φ : ArithmeticSemisentence (m + 1), N₁ ⊧/v₁ φ → ∀ᶠ v in 𝓕, M ⊧/(v :> b₁) φ)
    (hv₂ : ∀ φ : ArithmeticSemisentence (m + 1), N₂ ⊧/v₂ φ → ∀ᶠ v in 𝓕, M ⊧/(v :> b₂) φ) :
    ∃ (v : M) (Q₁ Q₂ : Fin 3 → M → Prop), R₁ ⟨M, Q₁⟩ (v :> b₁) ∧ R₂ ⟨M, Q₂⟩ (v :> b₂) := by
  classical
  obtain ⟨S₁, hS₁, hS₁', hS₁''⟩ := h₁.exists_consequences
  obtain ⟨S₂, hS₂, hS₂', hS₂''⟩ := h₂.exists_consequences
  -- the consequences of both properties as formulas with the parameters `b₁` and `b₂`
  let ψ₁ (σ : ArithmeticSemisentence (m + 1)) : ArithmeticSemisentence (1 + (m + m)) :=
    σ ⇜ (#(Fin.castAdd (m + m) 0) :> fun j ↦ #(Fin.natAdd 1 (Fin.castAdd m j)))
  let ψ₂ (σ : ArithmeticSemisentence (m + 1)) : ArithmeticSemisentence (1 + (m + m)) :=
    σ ⇜ (#(Fin.castAdd (m + m) 0) :> fun j ↦ #(Fin.natAdd 1 (Fin.natAdd m j)))
  have hψ₁ (a : Fin 1 → M) (σ) :
      M ⊧/(Fin.append a (Fin.append b₁ b₂)) (ψ₁ σ) ↔ M ⊧/(a 0 :> b₁) σ := by
    rw [Semiformula.eval_substs]
    refine iff_of_eq (congrArg (fun e ↦ M ⊧/e σ) (funext fun i ↦ ?_))
    cases i using Fin.cases <;> simp
  have hψ₂ (a : Fin 1 → M) (σ) :
      M ⊧/(Fin.append a (Fin.append b₁ b₂)) (ψ₂ σ) ↔ M ⊧/(a 0 :> b₂) σ := by
    rw [Semiformula.eval_substs]
    refine iff_of_eq (congrArg (fun e ↦ M ⊧/e σ) (funext fun i ↦ ?_))
    cases i using Fin.cases with
    | zero => simp
    | succ j =>
      change Fin.append a (Fin.append b₁ b₂) (Fin.natAdd 1 (Fin.natAdd m j)) = b₂ j
      rw [Fin.append_right, Fin.append_right]
  have himage {S : ArithmeticSemisentence (m + 1) → Prop} (hS : REPred S)
      {ψ : ArithmeticSemisentence (m + 1) → ArithmeticSemisentence (1 + (m + m))}
      (hψ : Computable ψ) : REPred fun τ ↦ ∃ σ, S σ ∧ ψ σ = τ :=
    ((hS.comp .snd).and ((PrimrecPred.computablePred Primrec.eq).to_re.comp
      ((hψ.comp .snd).pair .fst))).projection
  obtain ⟨a, ha⟩ := exists_realizes_of_rePred hM ((himage hS₁ (computable_subst _)).or
    (himage hS₂ (computable_subst _))) (Fin.append b₁ b₂) fun s hs ↦ by
      have key : ∀ᶠ v in 𝓕, ∀ τ ∈ s, M ⊧/(Fin.append ![v] (Fin.append b₁ b₂)) τ := by
        refine (Filter.eventually_all_finset s).mpr fun τ hτ ↦ ?_
        rcases hs τ hτ with ⟨σ, hσ, rfl⟩ | ⟨σ, hσ, rfl⟩
        · exact (hv₁ σ (hS₁' _ _ hN₁ σ hσ)).mono fun v hv ↦ (hψ₁ ![v] σ).mpr hv
        · exact (hv₂ σ (hS₂' _ _ hN₂ σ hσ)).mono fun v hv ↦ (hψ₂ ![v] σ).mpr hv
      obtain ⟨v, hv⟩ := key.exists
      exact ⟨![v], hv⟩
  obtain ⟨Q₁, hQ₁⟩ := hS₁'' hM (a 0 :> b₁) fun σ hσ ↦ (hψ₁ a σ).mp (ha _ (.inl ⟨σ, hσ, rfl⟩))
  obtain ⟨Q₂, hQ₂⟩ := hS₂'' hM (a 0 :> b₂) fun σ hσ ↦ (hψ₂ a σ).mp (ha _ (.inr ⟨σ, hσ, rfl⟩))
  exact ⟨a 0, Q₁, Q₂, hQ₁, hQ₂⟩

end FFL.FirstOrder.Arithmetic
