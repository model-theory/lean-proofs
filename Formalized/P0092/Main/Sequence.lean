module

public import Formalized.P0092.Main.Arith
public import PaperLib.ModelTheory.SequentialTheory.TheoryR
public import Mathlib.ModelTheory.Encoding
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# P0092: a sequence of models that hides an arithmetical set

Let `T ⊇ PA` be a consistent arithmetical theory. We construct an arithmetical set `D` of natural
numbers, a sequence of models `K 0, K 1, K 2, …` of `T` and a nonprincipal ultrafilter on `ℕ` with
the following property (`P0092.Main.exists_models`). Let `χ(x, y)` be a formula. Then the set of all
`m` such that `χ(n, m)` holds in `K n` for almost all `n` is different from `D`.

The set `D` is defined by a diagonal argument. A number `c` belongs to `D` if it is the Gödel number
of a formula `θ(z)`, and `T` does not prove `θ(⟨n, c⟩)` for infinitely many `n`, where `⟨n, c⟩` is
the code of the pair. This set is arithmetical, because the consequences of `T` form an arithmetical
set (`P0092.Main.exists_arith_models`).

We say that a formula `ψ(x)` is *often* consistent with `T` if `T` is consistent with `ψ(n)` for
infinitely many numbers `n`. If `ψ` has this property, and if `χ(x, y)` is a formula, then there are
a number `m` and a formula `ψ'` with the same property that implies `ψ`, such that `ψ'(x)` decides
`χ(x, m)`, and `χ(x, m)` holds if and only if `m ∉ D` (`P0092.Main.Often.step`). For `m` we take the
Gödel number of the formula that says of a pair `⟨x, y⟩` that `ψ(x)` implies `χ(x, y)`. We repeat
this for all formulas `χ`, and obtain a sequence of formulas `ψ 0, ψ 1, …`. For infinitely many `n`
the theory `T` is consistent with `ψ j (n)` for a large `j`, and we take for `K n` a model of `T` in
which `ψ j (n)` holds.

This replaces a part of the paper: there a countable model of `T` is constructed whose standard
system does not contain the set `D`.
-/

@[expose] public section

open Filter FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula
open FirstOrder.Arithmetic FirstOrder.Arithmetic.ArithTheoryPresentation

namespace P0092.Main

/-! ### Representable functions -/

/-- Every computable function `f` is represented by a formula `γ(x, y)` in all models of Peano
arithmetic: for a natural number `a`, the only element `y` with `γ(a, y)` is the number `f a`. -/
theorem exists_rep₁ {f : ℕ → ℕ} (hf : Computable f) :
    ∃ γ : Lₐ.BoundedFormula Empty 2, ∀ (M : Type) [Lₐ.Structure M] [M ⊨ peanoTheory]
      (a : ℕ) (y : M), γ.Realize Empty.elim ![(a : M), y] ↔ y = (f a : ℕ) := by
  obtain ⟨γ, hγ⟩ := exists_functional_rep_of_computable.{0} hf
  refine ⟨γ, fun M _ _ a y => ?_⟩
  have : M ⊨ robinsonQ := models_robinsonQ_of_models_paMinusTheory M
  have : M ⊨ theoryR := models_theoryR_of_models_robinsonQ M
  simpa using hγ M a y

/-- Every computable function `f` of two variables is represented by a formula in all models of
Peano arithmetic. -/
theorem exists_rep₂ {f : ℕ → ℕ → ℕ} (hf : Computable₂ f) :
    ∃ γ : Lₐ.BoundedFormula Empty 3, ∀ (M : Type) [Lₐ.Structure M] [M ⊨ peanoTheory]
      (a b : ℕ) (y : M), γ.Realize Empty.elim ![(a : M), (b : M), y] ↔ y = (f a b : ℕ) := by
  obtain ⟨γ, hγ⟩ := exists_functional_rep₂_of_computable₂.{0} hf
  refine ⟨γ, fun M _ _ a b y => ?_⟩
  have : M ⊨ robinsonQ := models_robinsonQ_of_models_paMinusTheory M
  have : M ⊨ theoryR := models_theoryR_of_models_robinsonQ M
  simpa using hγ M a b y

/-! ### The hidden set -/

/-- `T` is consistent with `ψ(n)` for infinitely many natural numbers `n`. -/
def Often (T : Lₐ.Theory) (ψ : Lₐ.BoundedFormula Empty 1) : Prop :=
  ∀ k : ℕ, ∃ n ≥ k, ∃ (M : Type) (_ : Lₐ.Structure M) (_ : M ⊨ T) (_ : M ⊨ peanoTheory),
    ψ.Realize Empty.elim ![(n : M)]

/-- The set `D`: all numbers `c` such that, for infinitely many `n`, the theory `T` does not prove
`θ(⟨n, c⟩)`, where `θ` is the formula with the Gödel number `c`. -/
def Hidden (P : ℕ → Prop) (c : ℕ) : Prop := ∀ k, ∃ n, k ≤ n ∧ ¬ P (subCode c (Nat.pair n c))

/-- If the set of the consequences of `T` is arithmetical, then `D` is arithmetical. -/
theorem arith_hidden {P : ℕ → Prop} (hP : Arith P) : Arith (Hidden P) := by
  have h₁ : PrimrecPred fun u : ℕ => u.unpair.1.unpair.2 ≤ u.unpair.2 :=
    Primrec.nat_le.comp (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))
      (Primrec.snd.comp Primrec.unpair)
  have hc : Primrec fun u : ℕ => u.unpair.1.unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
  have h₂ : Primrec fun u : ℕ => subCode u.unpair.1.unpair.1
      (Nat.pair u.unpair.2 u.unpair.1.unpair.1) :=
    primrec₂_subCode.comp hc (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.unpair) hc)
  exact (h₁.arith.and (hP.comp h₂).not).ex.all.congr fun c => by simp [Hidden]

/-- **One step.** Let `ψ(x)` be often consistent with `T`, and let `χ(x, y)` be a formula. Then for
some number `m` there is a formula `ψ'(x)` that is often consistent with `T` and that implies both
`ψ(x)` and the statement that `χ(x, m)` holds if and only if `m ∉ D`. -/
theorem Often.step {T : Lₐ.Theory} (hPA : peanoTheory ⊆ T) {P : ℕ → Prop}
    (hP : ∀ σ : Lₐ.Sentence, P (encodeSentence σ) ↔ T ⊨ᵇ σ)
    {ψ : Lₐ.BoundedFormula Empty 1} (hψ : Often T ψ) (χ : Lₐ.BoundedFormula Empty 2) :
    ∃ (m : ℕ) (ψ' : Lₐ.BoundedFormula Empty 1), Often T ψ' ∧
      ∀ (M : Type) [Lₐ.Structure M] [M ⊨ peanoTheory] (x : M), ψ'.Realize Empty.elim ![x] →
        ψ.Realize Empty.elim ![x] ∧ (χ.Realize Empty.elim ![x, (m : M)] ↔ ¬ Hidden P m) := by
  obtain ⟨γ₁, h₁⟩ := exists_rep₁ (f := fun z => z.unpair.1)
    (Primrec.fst.comp Primrec.unpair).to_comp
  obtain ⟨γ₂, h₂⟩ := exists_rep₁ (f := fun z => z.unpair.2)
    (Primrec.snd.comp Primrec.unpair).to_comp
  -- the formula which says of a pair that `ψ` implies `χ`
  let θ : Lₐ.BoundedFormula Empty 1 := ∃' ∃' (γ₁.substBound ![&0, &1] ⊓
    (γ₂.substBound ![&0, &2] ⊓ (ψ.substBound ![&1] ⟹ χ.substBound ![&1, &2])))
  obtain ⟨m, hm⟩ : ∃ m, encodeFormula1 θ = m := ⟨_, rfl⟩
  have hθ : ∀ (M : Type) [Lₐ.Structure M] [M ⊨ peanoTheory] (n : ℕ),
      M ⊨ substNumeral θ (Nat.pair n m) ↔
        (ψ.Realize Empty.elim ![(n : M)] → χ.Realize Empty.elim ![(n : M), (m : M)]) := by
    intro M _ _ n
    rw [realize_substNumeral_iff]
    simp only [θ, realize_ex, realize_inf, realize_imp, fin_snoc_1, fin_snoc_2, realize_subst1_M,
      realize_subst2_M, realize_bvar_M, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, h₁, h₂, Nat.unpair_pair]
    exact ⟨fun ⟨_, _, rfl, rfl, h⟩ => h, fun h => ⟨_, _, rfl, rfl, h⟩⟩
  have hD : Hidden P m ↔ ∀ k, ∃ n, k ≤ n ∧ ¬ T ⊨ᵇ substNumeral θ (Nat.pair n m) := by
    refine forall_congr' fun k => exists_congr fun n => and_congr_right fun _ => not_congr ?_
    rw [← hP, ← subCode_encodeFormula1, hm]
  clear_value θ
  have hχ : ∀ (M : Type) [Lₐ.Structure M] [M ⊨ peanoTheory] (x : M),
      (χ.substBound ![&0, (m : Lₐ.Term (Empty ⊕ Fin 1))]).Realize Empty.elim ![x] ↔
        χ.Realize Empty.elim ![x, (m : M)] := by
    intro M _ _ x
    simp only [realize_subst2_M, realize_bvar_M, realize_natCast, Matrix.cons_val_zero]
  by_cases h : Hidden P m
  · refine ⟨m, ψ ⊓ ∼(χ.substBound ![&0, (m : Lₐ.Term (Empty ⊕ Fin 1))]), fun k => ?_,
      fun M _ _ x hx => ?_⟩
    · obtain ⟨n, hn, hT⟩ := hD.1 h k
      rw [Theory.models_sentence_iff] at hT
      push Not at hT
      obtain ⟨M, hM⟩ := hT
      have hM' : M ⊨ peanoTheory := Theory.Model.mono (T' := T) inferInstance hPA
      rw [hθ, Classical.not_imp] at hM
      refine ⟨n, hn, M, inferInstance, inferInstance, hM', ?_⟩
      rw [realize_inf, realize_not, hχ]
      exact hM
    · rw [realize_inf, realize_not, hχ] at hx
      exact ⟨hx.1, iff_of_false hx.2 (not_not.2 h)⟩
  · refine ⟨m, ψ ⊓ χ.substBound ![&0, (m : Lₐ.Term (Empty ⊕ Fin 1))], fun k => ?_,
      fun M _ _ x hx => ?_⟩
    · rw [hD] at h
      push Not at h
      obtain ⟨k₀, hk₀⟩ := h
      obtain ⟨n, hn, M, _, hMT, hM', hM⟩ := hψ (max k k₀)
      refine ⟨n, (le_max_left _ _).trans hn, M, inferInstance, hMT, hM', ?_⟩
      have : Nonempty M := ⟨(0 : M)⟩
      rw [realize_inf, hχ]
      exact ⟨hM, (hθ M n).1 ((hk₀ n ((le_max_right _ _).trans hn)).realize_sentence M) hM⟩
    · rw [realize_inf, hχ] at hx
      exact ⟨hx.1, iff_of_true hx.2 h⟩

/-- There are only countably many formulas in `k` variables. -/
instance countable_boundedFormula (k : ℕ) : Countable (Lₐ.BoundedFormula Empty k) :=
  (sigma_mk_injective (β := Lₐ.BoundedFormula Empty) (i := k)).countable

/-- **The sequence of models.** Let `T ⊇ PA` be a consistent arithmetical theory. There are a set
`D` of natural numbers that is defined by a formula `δ`, a nonprincipal ultrafilter on `ℕ`, and
models `K n` of `T` such that, for every formula `χ(x, y)`, the set of all `m` for which `χ(n, m)`
holds in `K n` for almost all `n` is different from `D`: for some `m`, almost all `n` satisfy that
`χ(n, m)` holds in `K n` if and only if `m` does not belong to `D`. -/
theorem exists_models {T : Lₐ.Theory} (hPA : peanoTheory ⊆ T) (hT : T.IsSatisfiable)
    (hA : Arithmetical T) :
    ∃ (D : ℕ → Bool) (δ : Lₐ.BoundedFormula Empty 1),
      (∀ m : ℕ, δ.Realize Empty.elim ![m] ↔ D m = true) ∧
      ∃ (U : Ultrafilter ℕ) (K : ℕ → Type) (_ : ∀ n, Lₐ.Structure (K n)) (_ : ∀ n, K n ⊨ T)
        (_ : ∀ n, K n ⊨ peanoTheory), (U : Filter ℕ) ≤ atTop ∧
        ∀ χ : Lₐ.BoundedFormula Empty 2, ∃ m : ℕ, ∀ᶠ n in U,
          (χ.Realize Empty.elim ![((n : ℕ) : K n), ((m : ℕ) : K n)] ↔ D m = false) := by
  classical
  obtain ⟨P, hP, hPT⟩ := exists_arith_models hPA hA
  obtain ⟨δ, hδ⟩ := arith_hidden hP
  refine ⟨fun m => decide (Hidden P m), δ, fun m => by simp [hδ], ?_⟩
  -- the sequence of formulas
  have h0 : Often T (⊤ : Lₐ.BoundedFormula Empty 1) := by
    intro k
    obtain ⟨M⟩ := hT
    exact ⟨k, le_rfl, M, inferInstance, inferInstance,
      Theory.Model.mono (T' := T) inferInstance hPA, realize_top.2 trivial⟩
  choose mm next hoften hnext using fun ψ : {ψ // Often T ψ} => ψ.2.step hPA hPT
  obtain ⟨e, he⟩ := exists_surjective_nat (Lₐ.BoundedFormula Empty 2)
  let ψ : ℕ → {ψ // Often T ψ} :=
    fun j => Nat.rec ⟨⊤, h0⟩ (fun j ψ => ⟨next ψ (e j), hoften ψ (e j)⟩) j
  have hψ : ∀ j (M : Type) [Lₐ.Structure M] [M ⊨ peanoTheory] (x : M),
      (ψ (j + 1)).1.Realize Empty.elim ![x] → (ψ j).1.Realize Empty.elim ![x] ∧
        ((e j).Realize Empty.elim ![x, (mm (ψ j) (e j) : M)] ↔ ¬ Hidden P (mm (ψ j) (e j))) :=
    fun j M _ _ x h => hnext (ψ j) (e j) M x h
  have hanti : ∀ (M : Type) [Lₐ.Structure M] [M ⊨ peanoTheory] (x : M) (i j : ℕ), i ≤ j →
      (ψ j).1.Realize Empty.elim ![x] → (ψ i).1.Realize Empty.elim ![x] := by
    intro M _ _ x i j hij
    induction hij with
    | refl => exact id
    | step _ ih => exact fun h => ih (hψ _ M x h).1
  -- the models
  let Q : ℕ → ℕ → Prop := fun n j =>
    ∃ (M : Type) (_ : Lₐ.Structure M) (_ : M ⊨ T) (_ : M ⊨ peanoTheory),
      (ψ j).1.Realize Empty.elim ![(n : M)]
  have hQ0 : ∀ n, Q n 0 := by
    intro n
    obtain ⟨M⟩ := hT
    exact ⟨M, inferInstance, inferInstance, Theory.Model.mono (T' := T) inferInstance hPA,
      realize_top.2 trivial⟩
  let J : ℕ → ℕ := fun n => Nat.findGreatest (Q n) n
  have hJ : ∀ n, Q n (J n) := fun n => Nat.findGreatest_spec (Nat.zero_le n) (hQ0 n)
  choose K str hKT hKP hK using hJ
  -- the ultrafilter
  have hf : ∀ j, ∃ n, j ≤ n ∧ j ≤ J n := by
    intro j
    obtain ⟨n, hn, h⟩ := (ψ j).2 j
    exact ⟨n, hn, Nat.le_findGreatest hn h⟩
  choose f hfj hfJ using hf
  refine ⟨(hyperfilter ℕ).map f, K, str, hKT, hKP, ?_, fun χ => ?_⟩
  · rw [Ultrafilter.coe_map]
    exact (tendsto_atTop_mono hfj tendsto_id).mono_left Nat.hyperfilter_le_atTop
  · obtain ⟨j, rfl⟩ := he χ
    refine ⟨mm (ψ j) (e j), ?_⟩
    rw [Ultrafilter.coe_map, eventually_map]
    refine Nat.hyperfilter_le_atTop ?_
    filter_upwards [eventually_ge_atTop (j + 1)] with i hi
    have := (hψ j _ _ (hanti _ _ _ _ (hi.trans (hfJ i)) (hK (f i)))).2
    simpa using this

end P0092.Main
