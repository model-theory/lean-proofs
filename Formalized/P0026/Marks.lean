module

public import Formalized.P0026.MarkLang

/-!
# P0026: resplendence for three unary predicates

Let `M` be a countable recursively saturated structure for the language of arithmetic. This file
proves that `M` is resplendent, in the following form: if a sentence `Ψ` with three new unary
predicates holds in a structure `N` which is elementarily equivalent to `M`, for some choice of the
predicates on `N`, then it also holds in `M` for some choice of the predicates on `M`
(`exists_marks_of_recursivelySaturated`).

The proof is a Henkin construction with the elements of `M` as constants. A condition is a formula
`γ` of `Lm` whose free variables are elements of `M`. It is *compatible* with `M` if it can be
satisfied together with any single formula of arithmetic with parameters which is true in `M`; here
the elements of `M` are interpreted in an arbitrary structure for `Lm` with true equality.

* The sentence `Ψ` is compatible with `M`, because `N` and `M` are elementarily equivalent
  (`compatible_emb`).
* If `γ` is compatible with `M`, then so is `γ ⋏ δ` or `γ ⋏ ∼δ` (`Compatible.and_or`).
* If `γ ⋏ ∃¹ δ` is compatible with `M`, then so is `γ ⋏ δ/[&b]` for some element `b` of `M`
  (`Compatible.exists_witness`). For this one realizes the type of all formulas of arithmetic which
  follow from `γ ⋏ δ`. It contains only finitely many parameters, and it is recursively enumerable.
  This is the only place where recursive saturation is used.

As `M` is countable, there is a chain of compatible conditions, beginning with `Ψ`, which decides
all formulas and has witnesses (`exists_isGeneric`). An element `b` of `M` belongs to the new
predicate `Pᵢ` if the formula `Pᵢ(b)` follows from some condition of the chain. The truth lemma
(`IsGeneric.eval_iff_forced`) shows that any formula is true in `M` with these predicates if and
only if it follows from some condition of the chain. In particular `Ψ` is true.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0026

variable {M : Type}

/-! ### Interpretations and conditions -/

/-- An interpretation of the elements of `M` in a structure for `Lm` with true equality. -/
structure Interp (M : Type) where
  /-- The universe of the structure. -/
  K : Type
  [str : Tarski.Structure Lm K]
  [eq : Tarski.Structure.Eq Lm K]
  /-- The interpretation of the elements of `M`. -/
  val : M → K

attribute [instance] Interp.str Interp.eq

/-- A formula `γ` of `Lm` with parameters from `M` is *compatible* with `M` if it can be satisfied
together with any single formula of arithmetic with parameters which is true in `M`. -/
def Compatible [ORingStructure M] (γ : Formula Lm M) : Prop :=
  ∀ χ : Formula ℒₒᵣ M, χ.Evalf (M := M) id →
    ∃ I : Interp M, γ.Evalf I.val ∧ (χ.lMap toLm).Evalf I.val

/-- A finite set of elements of `M` is listed by a tuple `a`; `g` finds the places in the list. -/
lemma exists_index [Nonempty M] (F : Finset M) :
    ∃ (m : ℕ) (a : Fin m → M) (g : M → Fin m), ∀ x ∈ F, a (g x) = x := by
  obtain ⟨x₀⟩ := ‹Nonempty M›
  obtain ⟨n, f, -, hf⟩ := F.finite_toSet.fin_param
  refine ⟨n + 1, x₀ :> f, Function.invFun (x₀ :> f), fun x hx ↦ Function.invFun_eq ?_⟩
  obtain ⟨i, rfl⟩ : x ∈ Set.range f := hf ▸ hx
  exact ⟨i.succ, by simp⟩

/-- The atomic formula `t = u` of arithmetic. -/
def eqAt {ξ : Type*} {n : ℕ} (t u : Semiterm ℒₒᵣ ξ n) : Semiformula ℒₒᵣ ξ n :=
  .rel Language.ORing.Rel.eq ![t, u]

lemma eval_lMap_eqAt {K ξ : Type*} [Tarski.Structure Lm K] [Tarski.Structure.Eq Lm K] {n : ℕ}
    (t u : Semiterm ℒₒᵣ ξ n) (e : Fin n → K) (f : ξ → K) :
    ((eqAt t u).lMap toLm).Eval e f ↔ (t.lMap toLm).val e f = (u.lMap toLm).val e f := by
  rw [eqAt, Semiformula.lMap_rel, Semiformula.eval_rel]
  exact (show Tarski.Structure.rel (Language.Eq.eq : Lm.Rel 2) _ ↔ _ by simp)

variable [ORingStructure M]

lemma eval_eqAt {ξ : Type*} {n : ℕ} (t u : Semiterm ℒₒᵣ ξ n) (e : Fin n → M) (f : ξ → M) :
    (eqAt t u).Eval e f ↔ t.val e f = u.val e f := by
  rw [eqAt, Semiformula.eval_rel]
  exact (show Tarski.Structure.rel (Language.Eq.eq : (ℒₒᵣ).Rel 2) _ ↔ _ by simp)

/-- To prove that `γ` is compatible with `M` one may restrict the parameters of the true formulas to
a set `G` which contains the parameters of `γ`: the others are bound by quantifiers. -/
lemma compatible_of_forall [Nonempty M] [DecidableEq M] {γ : Formula Lm M} (G : Set M)
    (hG : ∀ x, γ.FVar? x → x ∈ G)
    (h : ∀ χ : Formula ℒₒᵣ M, (∀ x, χ.FVar? x → x ∈ G) → χ.Evalf (M := M) id →
      ∃ I : Interp M, γ.Evalf I.val ∧ (χ.lMap toLm).Evalf I.val) : Compatible γ := by
  classical
  intro χ hχ
  obtain ⟨m, a, g, hg⟩ := exists_index χ.freeVariables
  -- the parameter `x ∉ G` is replaced by the variable with the number `g x`
  let ω : Rew ℒₒᵣ M 0 M m := Rew.bind ![] fun x ↦ if x ∈ G then &x else #(g x)
  have hω {K : Type} (s : Tarski.Structure ℒₒᵣ K) (f : M → K) (e : Fin m → K) :
      (ω ▹ χ).Eval (s := s) e f ↔ χ.Evalf (s := s) fun x ↦ if x ∈ G then f x else e (g x) := by
    rw [Semiformula.eval_rew]
    refine iff_of_eq (congrArg₂ (fun b f ↦ χ.Eval (s := s) b f) (Matrix.empty_eq _) ?_)
    funext x
    by_cases hx : x ∈ G <;> simp [ω, hx]
  have h₁ : ∀ x, (∃¹* (ω ▹ χ)).FVar? x → x ∈ G := by
    intro x hx
    rw [Semiformula.FVar?, ← Semiformula.freeVariables_not, Semiformula.neg_exsClosure,
      Semiformula.freeVariables_allClosure, Semiformula.freeVariables_not] at hx
    rcases Semiformula.fvar?_rew hx with ⟨i, -⟩ | ⟨z, -, hz⟩
    · exact i.elim0
    · by_cases hzG : z ∈ G
      · obtain rfl : z = x := by simpa [ω, hzG] using hz
        exact hzG
      · simp [ω, hzG] at hz
  have h₂ : (∃¹* (ω ▹ χ)).Evalf (M := M) id := by
    rw [Semiformula.eval_exsClosure]
    refine ⟨a, (hω _ _ _).mpr ((Semiformula.eval_iff_of_funEqOn χ fun x hx ↦ ?_).mp hχ)⟩
    by_cases hxG : x ∈ G <;> simp [hxG, hg x hx]
  obtain ⟨I, hγ, hI⟩ := h _ h₁ h₂
  rw [Semiformula.eval_lMap, Semiformula.eval_exsClosure] at hI
  obtain ⟨e, he⟩ := hI
  refine ⟨⟨I.K, fun x ↦ if x ∈ G then I.val x else e (g x)⟩, ?_, ?_⟩
  · refine (Semiformula.eval_iff_of_funEqOn γ fun x hx ↦ ?_).mp hγ
    simp [hG x hx]
  · rw [Semiformula.eval_lMap]
    exact (hω _ _ _).mp he

/-- If a sentence of `Lm` holds in a structure `N` which is elementarily equivalent to `M`, for some
choice of the new predicates, then it is compatible with `M`. -/
lemma compatible_emb [Nonempty M] {N : Type} [ORingStructure N] [Nonempty N] (h : N ≡ₑ[ℒₒᵣ] M)
    {P : Fin 3 → N → Prop} {Ψ : Sentence Lm} (hΨ : (Marked N P)↓[Lm] ⊧ Ψ) :
    Compatible (Rewriting.emb Ψ : Formula Lm M) := by
  classical
  refine compatible_of_forall ∅ (fun x hx ↦ ?_) fun χ hχ₀ hχ ↦ ?_
  · rw [Semiformula.FVar?, Semiformula.freeVariables_emb] at hx
    exact absurd hx (Finset.notMem_empty x)
  have h₀ : χ.freeVariables = ∅ := Finset.eq_empty_of_forall_notMem hχ₀
  obtain ⟨y⟩ := ‹Nonempty N›
  refine ⟨⟨Marked N P, fun _ ↦ y⟩, ?_, ?_⟩
  · exact (Semiformula.eval_emb Ψ).mpr hΨ
  · have h₁ : M↓[ℒₒᵣ] ⊧ χ.toEmpty h₀ := (Semiformula.eval_toEmpty h₀).mp hχ
    have h₂ : N↓[ℒₒᵣ] ⊧ χ.toEmpty h₀ := h.models.mpr h₁
    exact (eval_lMap_toLm P χ _ _).mpr ((Semiformula.eval_toEmpty h₀).mpr h₂)

/-- One of the two answers to a question `δ` is compatible. -/
lemma Compatible.and_or {γ : Formula Lm M} (h : Compatible γ) (δ : Formula Lm M) :
    Compatible (γ ⋏ δ) ∨ Compatible (γ ⋏ ∼δ) := by
  by_contra hcon
  simp only [Compatible, not_or, not_forall, not_exists, not_and] at hcon
  obtain ⟨⟨χ₁, h₁, h₁'⟩, χ₂, h₂, h₂'⟩ := hcon
  obtain ⟨I, hγ, hI⟩ := h (χ₁ ⋏ χ₂) (by simp [h₁, h₂])
  have hI' : (χ₁.lMap toLm).Evalf I.val ∧ (χ₂.lMap toLm).Evalf I.val := by simpa using hI
  by_cases hδ : δ.Evalf I.val
  · exact h₁' I (by simp [hγ, hδ]) hI'.1
  · exact h₂' I (by simp [hγ, hδ]) hI'.2

/-! ### Witnesses -/

/-- If `γ ⋏ ∃¹ δ` is compatible with `M`, then there is an element `b` of `M` such that `γ ⋏ δ(b)`
is compatible with `M`. This is the only place where recursive saturation is used. -/
lemma Compatible.exists_witness [Nonempty M] (hM : RecursivelySaturated ℒₒᵣ M) {γ : Formula Lm M}
    {δ : Semiformula Lm M 1} (h : Compatible (γ ⋏ (∃¹ δ))) : ∃ b : M, Compatible (γ ⋏ δ/[&b]) := by
  classical
  let F := γ.freeVariables ∪ δ.freeVariables
  obtain ⟨m, a, g, hg⟩ := exists_index F
  -- the formula `γ ⋏ δ` without parameters: the variable `0` is the witness, and the parameter `x`
  -- is replaced by the variable with the number `1 + g x`
  let θ : Semisentence Lm (1 + m) := (Rew.bind ![] (fun x ↦ #(Fin.natAdd 1 (g x))) ▹ γ) ⋏
    (Rew.bind ![#(Fin.castAdd m 0)] (fun x ↦ #(Fin.natAdd 1 (g x))) ▹ δ)
  have hθ {K : Type} [Tarski.Structure Lm K] (e : Fin (1 + m) → K) : K ⊧/e θ ↔
      γ.Evalf (fun x ↦ e (Fin.natAdd 1 (g x))) ∧
      δ.Eval ![e (Fin.castAdd m 0)] (fun x ↦ e (Fin.natAdd 1 (g x))) := by
    simp [θ, Semiformula.eval_rew, Function.comp_def, Matrix.empty_eq,
      Matrix.constant_eq_singleton]
  have hγ {K : Type} [Tarski.Structure Lm K] {f f' : M → K} (hf : ∀ x ∈ F, f x = f' x) :
      γ.Evalf f ↔ γ.Evalf f' :=
    Semiformula.eval_iff_of_funEqOn γ fun x hx ↦ hf x (Finset.mem_union_left _ hx)
  have hδ {K : Type} [Tarski.Structure Lm K] {f f' : M → K} {y : Fin 1 → K}
      (hf : ∀ x ∈ F, f x = f' x) : δ.Eval y f ↔ δ.Eval y f' :=
    Semiformula.eval_iff_of_funEqOn δ fun x hx ↦ hf x (Finset.mem_union_right _ hx)
  -- some element `b` satisfies all formulas of arithmetic which follow from `θ`
  obtain ⟨b, hb⟩ := exists_forall_implies hM θ a fun σ hσ ↦ by
    by_contra hcon
    -- otherwise the following formula is true in `M`, but it contradicts `γ ⋏ ∃¹ δ`
    let χ : Formula ℒₒᵣ M :=
      ∀¹ (Rew.bind (Fin.append ![#0] fun i ↦ &(a i)) Empty.elim ▹ ∼σ : Semiformula ℒₒᵣ M 1)
    have hχ {K : Type} (s : Tarski.Structure ℒₒᵣ K) (f : M → K) : χ.Evalf (s := s) f ↔
        ∀ y : K, ¬σ.Evalb (s := s) (Fin.append ![y] fun i ↦ f (a i)) := by
      have h₀ (y : K) : (fun i ↦ Semiterm.val (s := s) ![y] f
          ((Fin.append ![#0] fun i ↦ &(a i) : Fin (1 + m) → Semiterm ℒₒᵣ M 1) i)) =
          Fin.append ![y] fun i ↦ f (a i) := by
        funext i
        cases i using Fin.addCases <;> simp
      simp [χ, Semiformula.eval_rew, Function.comp_def, h₀, Empty.eq_elim]
    obtain ⟨I, hI, hχI⟩ := h χ ((hχ _ _).mpr fun y hy ↦ hcon ⟨_, hy⟩)
    rw [Semiformula.eval_lMap, hχ] at hχI
    obtain ⟨hI₁, y, hy⟩ : γ.Evalf I.val ∧ ∃ y : I.K, δ.Eval ![y] I.val := by simpa using hI
    have : Nonempty I.K := ⟨y⟩
    have h₁ : I.K ⊧/(Fin.append ![y] fun i ↦ I.val (a i)) θ := by
      rw [hθ]
      simp only [Fin.append_left, Fin.append_right]
      exact ⟨(hγ fun x hx ↦ by rw [hg x hx]).mpr hI₁, (hδ fun x hx ↦ by rw [hg x hx]).mpr hy⟩
    have h₂ := hσ I.K _ h₁
    rw [Semiformula.eval_lMap] at h₂
    exact hχI y h₂
  refine ⟨b 0, compatible_of_forall (insert (b 0) ↑F) ?_ ?_⟩
  · intro x hx
    rcases (Semiformula.fvar?_and x _ _).mp hx with hx | hx
    · exact Or.inr (Finset.mem_union_left _ hx)
    · rcases Semiformula.fvar?_rew hx with ⟨i, hi⟩ | ⟨z, hz, hzx⟩
      · obtain rfl : b 0 = x := by simpa using hi
        exact Or.inl rfl
      · obtain rfl : z = x := by simpa using hzx
        exact Or.inr (Finset.mem_union_right _ hz)
  · intro χ hχ₀ hχ
    by_contra hcon
    -- the formula `χ` without parameters; the second part of `σ` says that the variable `0` and
    -- the variable for the parameter `b 0` have the same value, if there is such a parameter
    let ω : Rew ℒₒᵣ M 0 Empty (1 + m) := Rew.bind ![] fun x ↦
      if x ∈ F then #(Fin.natAdd 1 (g x)) else #(Fin.castAdd m 0)
    let σ : Semisentence ℒₒᵣ (1 + m) := (ω ▹ χ) ⋏
      if b 0 ∈ F then eqAt #(Fin.castAdd m 0) #(Fin.natAdd 1 (g (b 0))) else ⊤
    have hω {K : Type} (s : Tarski.Structure ℒₒᵣ K) (e : Fin (1 + m) → K) :
        (ω ▹ χ).Evalb (s := s) e ↔ χ.Evalf (s := s) fun x ↦
          if x ∈ F then e (Fin.natAdd 1 (g x)) else e (Fin.castAdd m 0) := by
      rw [Semiformula.eval_rew]
      refine iff_of_eq (congrArg₂ (fun b f ↦ χ.Eval (s := s) b f) (Matrix.empty_eq _) ?_)
      funext x
      by_cases hx : x ∈ F <;> simp [ω, hx]
    have hσM : M ⊧/(Fin.append b a) σ := by
      have h₁ : (ω ▹ χ).Evalb (M := M) (Fin.append b a) := by
        refine (hω _ _).mpr ((Semiformula.eval_iff_of_funEqOn χ fun x hx ↦ ?_).mp hχ)
        by_cases hxF : x ∈ F
        · simp [hxF, hg x hxF]
        · obtain rfl : x = b 0 := (hχ₀ x hx).resolve_right hxF
          simp [hxF]
      by_cases hbF : b 0 ∈ F
      · simp [σ, hbF, eval_eqAt, hg _ hbF, h₁]
      · simp [σ, hbF, h₁]
    have hσ : Implies θ ((∼σ).lMap toLm) := by
      intro K _ _ _ e he
      obtain ⟨he₁, he₂⟩ := (hθ e).mp he
      by_contra hσK
      have h₁ : K ⊧/e ((ω ▹ χ).lMap toLm) ∧
          (b 0 ∈ F → e (Fin.castAdd m 0) = e (Fin.natAdd 1 (g (b 0)))) := by
        by_cases hbF : b 0 ∈ F
        · simpa [σ, hbF, eval_lMap_eqAt] using hσK
        · simpa [σ, hbF] using hσK
      let f : M → K := fun x ↦ if x ∈ F then e (Fin.natAdd 1 (g x)) else e (Fin.castAdd m 0)
      have hf : ∀ x ∈ F, e (Fin.natAdd 1 (g x)) = f x := fun x hx ↦ by simp [f, hx]
      have hfb : f (b 0) = e (Fin.castAdd m 0) := by
        by_cases hbF : b 0 ∈ F
        · rw [← hf _ hbF, h₁.2 hbF]
        · simp [f, hbF]
      refine hcon ⟨⟨K, f⟩, ?_, ?_⟩
      · have h₂ : γ.Evalf f ∧ δ.Eval ![f (b 0)] f :=
          ⟨(hγ hf).mp he₁, hfb ▸ (hδ hf).mp he₂⟩
        simpa [Matrix.constant_eq_singleton] using h₂
      · rw [Semiformula.eval_lMap]
        exact (hω _ _).mp (by simpa [Semiformula.eval_lMap] using h₁.1)
    exact absurd hσM (by simpa using hb _ hσ)

/-! ### The construction -/

/-- The condition `γ` *decides* the formula `ψ`: it implies `∼ψ`, or it implies `ψ` and, if `ψ`
begins with an existential quantifier, also an instance of `ψ`. -/
def Decides (γ ψ : Formula Lm M) : Prop :=
  (∀ I : Interp M, γ.Evalf I.val → ¬ψ.Evalf I.val) ∨
    (∀ I : Interp M, γ.Evalf I.val → ψ.Evalf I.val) ∧ ∀ δ : Semiformula Lm M 1, ψ = ∃¹ δ →
      ∃ b, ∀ I : Interp M, γ.Evalf I.val → δ.Eval ![I.val b] I.val

/-- A chain `c` of compatible conditions, each of which implies the ones before it, such that every
formula is decided by some condition of the chain. -/
structure IsGeneric (c : ℕ → Formula Lm M) : Prop where
  compatible (i) : Compatible (c i)
  mono {i j} : i ≤ j → ∀ I : Interp M, (c j).Evalf I.val → (c i).Evalf I.val
  decides (ψ : Formula Lm M) : ∃ i, Decides (c i) ψ

/-- One step of the construction: the formula `ψ` is decided. -/
lemma Compatible.exists_decides [Nonempty M] (hM : RecursivelySaturated ℒₒᵣ M) {γ : Formula Lm M}
    (h : Compatible γ) (ψ : Formula Lm M) : ∃ γ' : Formula Lm M, Compatible γ' ∧
      (∀ I : Interp M, γ'.Evalf I.val → γ.Evalf I.val) ∧ Decides γ' ψ := by
  rcases h.and_or ψ with h | h
  · by_cases hψ : ∃ δ : Semiformula Lm M 1, ψ = ∃¹ δ
    · obtain ⟨δ, rfl⟩ := hψ
      obtain ⟨b, hb⟩ := h.exists_witness hM
      have h₁ (I : Interp M) (hI : (γ ⋏ δ/[&b]).Evalf I.val) :
          γ.Evalf I.val ∧ δ.Eval ![I.val b] I.val := by
        simpa [Matrix.constant_eq_singleton] using hI
      refine ⟨γ ⋏ δ/[&b], hb, fun I hI ↦ (h₁ I hI).1, Or.inr ⟨fun I hI ↦ ?_, fun δ' hδ ↦ ?_⟩⟩
      · exact Semiformula.eval_ex.mpr ⟨_, (h₁ I hI).2⟩
      · obtain rfl : δ = δ' := by simpa using hδ
        exact ⟨b, fun I hI ↦ (h₁ I hI).2⟩
    · have h₁ (I : Interp M) (hI : (γ ⋏ ψ).Evalf I.val) : γ.Evalf I.val ∧ ψ.Evalf I.val := by
        simpa using hI
      exact ⟨γ ⋏ ψ, h, fun I hI ↦ (h₁ I hI).1,
        Or.inr ⟨fun I hI ↦ (h₁ I hI).2, fun δ hδ ↦ absurd ⟨δ, hδ⟩ hψ⟩⟩
  · have h₁ (I : Interp M) (hI : (γ ⋏ ∼ψ).Evalf I.val) : γ.Evalf I.val ∧ ¬ψ.Evalf I.val := by
      simpa using hI
    exact ⟨γ ⋏ ∼ψ, h, fun I hI ↦ (h₁ I hI).1, Or.inl fun I hI ↦ (h₁ I hI).2⟩

/-- As `M` is countable, all formulas can be decided one after the other. -/
lemma exists_isGeneric [Nonempty M] [Countable M] (hM : RecursivelySaturated ℒₒᵣ M)
    {γ : Formula Lm M} (h : Compatible γ) : ∃ c, c 0 = γ ∧ IsGeneric c := by
  classical
  have := Encodable.ofCountable M
  obtain ⟨ψ, hψ⟩ := exists_surjective_nat (Formula Lm M)
  choose next h₁ h₂ h₃ using fun (γ : {γ : Formula Lm M // Compatible γ}) (i : ℕ) ↦
    γ.2.exists_decides hM (ψ i)
  let c : ℕ → {γ : Formula Lm M // Compatible γ} :=
    Nat.rec ⟨γ, h⟩ fun i γ ↦ ⟨next γ i, h₁ γ i⟩
  refine ⟨fun i ↦ (c i).1, rfl, fun i ↦ (c i).2, fun {i j} hij I ↦ ?_, fun φ ↦ ?_⟩
  · induction j, hij using Nat.le_induction with
    | base => exact id
    | succ j _ ih => exact fun hI ↦ ih (h₂ (c j) j I hI)
  · obtain ⟨i, rfl⟩ := hψ φ
    exact ⟨i + 1, h₃ (c i) i⟩

/-! ### Truth and forcing -/

/-- Some condition of the chain `c` implies `φ(e)`. -/
def Forced (c : ℕ → Formula Lm M) {n : ℕ} (φ : Semiformula Lm M n) (e : Fin n → M) : Prop :=
  ∃ i, ∀ I : Interp M, (c i).Evalf I.val → φ.Eval (I.val ∘ e) I.val

omit [ORingStructure M] in
/-- The variables of a formula may be replaced by names of elements of `M`. -/
lemma eval_subst_params {L : Language} {K : Type*} (s : Tarski.Structure L K) {n : ℕ}
    (φ : Semiformula L M n) (e : Fin n → M) (f : M → K) :
    (φ ⇜ fun i ↦ (&(e i) : Semiterm L M 0)).Evalf (s := s) f ↔ φ.Eval (s := s) (f ∘ e) f := by
  rw [Semiformula.eval_substs]
  rfl

/-- Every term of `Lm` is a term of arithmetic. -/
lemma exists_eq_lMap {ξ : Type*} {n : ℕ} (t : Semiterm Lm ξ n) :
    ∃ t₀ : Semiterm ℒₒᵣ ξ n, t₀.lMap toLm = t := by
  induction t with
  | bvar x => exact ⟨#x, rfl⟩
  | fvar x => exact ⟨&x, rfl⟩
  | func f v ih =>
    choose w hw using ih
    exact ⟨.func (L := ℒₒᵣ) f w, by rw [Semiterm.lMap_func]; exact congrArg _ (funext hw)⟩

namespace IsGeneric

variable {c : ℕ → Formula Lm M} (hc : IsGeneric c) {n : ℕ}
include hc

/-- Every condition of the chain can be satisfied. -/
lemma exists_interp (i : ℕ) : ∃ I : Interp M, (c i).Evalf I.val := by
  obtain ⟨I, hI, -⟩ := hc.compatible i ⊤ (by simp)
  exact ⟨I, hI⟩

lemma forced_neg {φ : Semiformula Lm M n} {e : Fin n → M} :
    Forced c (∼φ) e ↔ ¬Forced c φ e := by
  constructor
  · rintro ⟨i, hi⟩ ⟨j, hj⟩
    obtain ⟨I, hI⟩ := hc.exists_interp (max i j)
    have h₁ : ¬φ.Eval (I.val ∘ e) I.val := by simpa using hi I (hc.mono (le_max_left i j) I hI)
    exact h₁ (hj I (hc.mono (le_max_right i j) I hI))
  · intro h
    obtain ⟨i, hi | ⟨hi, -⟩⟩ := hc.decides (φ ⇜ fun i ↦ &(e i))
    · refine ⟨i, fun I hI ↦ ?_⟩
      have h₁ := hi I hI
      rw [eval_subst_params] at h₁
      simpa using h₁
    · exact absurd ⟨i, fun I hI ↦ (eval_subst_params _ φ e _).mp (hi I hI)⟩ h

lemma forced_and {φ ψ : Semiformula Lm M n} {e : Fin n → M} :
    Forced c (φ ⋏ ψ) e ↔ Forced c φ e ∧ Forced c ψ e := by
  constructor
  · rintro ⟨i, hi⟩
    have h₁ (I : Interp M) (hI : (c i).Evalf I.val) :
        φ.Eval (I.val ∘ e) I.val ∧ ψ.Eval (I.val ∘ e) I.val := by simpa using hi I hI
    exact ⟨⟨i, fun I hI ↦ (h₁ I hI).1⟩, ⟨i, fun I hI ↦ (h₁ I hI).2⟩⟩
  · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    refine ⟨max i j, fun I hI ↦ ?_⟩
    have h₁ := hi I (hc.mono (le_max_left i j) I hI)
    have h₂ := hj I (hc.mono (le_max_right i j) I hI)
    simpa using ⟨h₁, h₂⟩

/-- Here one uses that the chain has witnesses. -/
lemma forced_exs {φ : Semiformula Lm M (n + 1)} {e : Fin n → M} :
    Forced c (∃¹ φ) e ↔ ∃ b, Forced c φ (b :> e) := by
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨j, hj | ⟨-, hj⟩⟩ := hc.decides ((∃¹ φ) ⇜ fun i ↦ &(e i))
    · obtain ⟨I, hI⟩ := hc.exists_interp (max i j)
      exact absurd ((eval_subst_params _ _ e _).mpr (hi I (hc.mono (le_max_left i j) I hI)))
        (hj I (hc.mono (le_max_right i j) I hI))
    · obtain ⟨b, hb⟩ := hj _ (Rewriting.app_exs _ φ)
      refine ⟨b, j, fun I hI ↦ ?_⟩
      have h₁ := (Semiformula.eval_rew_q (Rew.subst fun i ↦ &(e i)) φ).mp (hb I hI)
      rw [Matrix.comp_vecCons'']
      simpa [Function.comp_def] using h₁
  · rintro ⟨b, i, hi⟩
    refine ⟨i, fun I hI ↦ Semiformula.eval_ex.mpr ⟨I.val b, ?_⟩⟩
    rw [← Matrix.comp_vecCons'']
    exact hi I hI

/-- A formula of arithmetic is forced if and only if it is true in `M`. -/
lemma forced_lMap {χ : Semiformula ℒₒᵣ M n} {e : Fin n → M} :
    Forced c (χ.lMap toLm) e ↔ χ.Eval (M := M) e id := by
  have key (χ : Semiformula ℒₒᵣ M n) (hχ : χ.Eval (M := M) e id) : Forced c (χ.lMap toLm) e := by
    by_contra h
    obtain ⟨i, hi⟩ := hc.forced_neg.mpr h
    obtain ⟨I, hI, hχI⟩ := hc.compatible i (χ ⇜ fun i ↦ &(e i)) (by
      rw [eval_subst_params]
      exact hχ)
    rw [Semiformula.eval_lMap, eval_subst_params, ← Semiformula.eval_lMap] at hχI
    exact absurd hχI (by simpa using hi I hI)
  refine ⟨fun h ↦ ?_, key χ⟩
  by_contra hχ
  have h₁ := key (∼χ) (by simpa using hχ)
  rw [LogicalConnective.HomClass.map_neg] at h₁
  exact hc.forced_neg.mp h₁ h

/-- The truth lemma for atomic formulas. -/
lemma eval_rel_iff_forced {k : ℕ} (r : Lm.Rel k) (v : Fin k → Semiterm Lm M n) (e : Fin n → M) :
    (Semiformula.rel r v).Eval (M := Marked M fun i b ↦ Forced c (markAt i &b) ![]) e id ↔
      Forced c (.rel r v) e := by
  choose w hw using fun i ↦ exists_eq_lMap (v i)
  obtain rfl : (fun i ↦ (w i).lMap toLm) = v := funext hw
  match k, r with
  | _, .eq =>
    exact (eval_lMap_toLm _ (.rel Language.ORing.Rel.eq w) e id).trans hc.forced_lMap.symm
  | _, .lt =>
    exact (eval_lMap_toLm _ (.rel Language.ORing.Rel.lt w) e id).trans hc.forced_lMap.symm
  | _, .mark i =>
    -- the term `w 0` has the value `b` in `M`, and so the equation `w 0 = b` is forced
    let b : M := (w 0).val e id
    obtain ⟨j, hj⟩ : Forced c ((eqAt (w 0) &b).lMap toLm) e :=
      hc.forced_lMap.mpr ((eval_eqAt _ _ _ _).mpr rfl)
    have hI (I : Interp M) (h : (c j).Evalf I.val) :
        (Semiformula.rel (MarkRel.mark i : Lm.Rel 1) fun i ↦ (w i).lMap toLm).Eval
          (I.val ∘ e) I.val ↔ (markAt i &b).Eval (I.val ∘ ![]) I.val := by
      have h₁ := (eval_lMap_eqAt _ _ _ _).mp (hj I h)
      rw [markAt, Semiformula.eval_rel, Semiformula.eval_rel]
      refine iff_of_eq (congrArg _ (funext fun x ↦ ?_))
      obtain rfl := Subsingleton.elim x 0
      exact h₁
    have hb : (Semiformula.rel (MarkRel.mark i : Lm.Rel 1) fun i ↦ (w i).lMap toLm).Eval
        (M := Marked M fun i b ↦ Forced c (markAt i &b) ![]) e id ↔
          Forced c (markAt i &b) ![] :=
      iff_of_eq (congrArg (fun b ↦ Forced c (markAt i &b) ![]) (val_lMap_toLm _ (w 0) e id))
    refine hb.trans ⟨?_, ?_⟩
    · rintro ⟨l, hl⟩
      exact ⟨max j l, fun I h ↦ (hI I (hc.mono (le_max_left j l) I h)).mpr
        (hl I (hc.mono (le_max_right j l) I h))⟩
    · rintro ⟨l, hl⟩
      exact ⟨max j l, fun I h ↦ (hI I (hc.mono (le_max_left j l) I h)).mp
        (hl I (hc.mono (le_max_right j l) I h))⟩

/-- **Truth lemma.** In a structure on `M` in which exactly the forced atomic formulas are true, a
formula is true if and only if it is forced. -/
lemma eval_iff_forced (s : Tarski.Structure Lm M)
    (hs : ∀ {n k : ℕ} (r : Lm.Rel k) (v : Fin k → Semiterm Lm M n) (e : Fin n → M),
      (Semiformula.rel r v).Eval (s := s) e id ↔ Forced c (.rel r v) e)
    (φ : Semiformula Lm M n) (e : Fin n → M) : φ.Eval (s := s) e id ↔ Forced c φ e := by
  induction φ using Semiformula.rec' with
  | hverum => exact iff_of_true (by simp) ⟨0, fun I _ ↦ by simp⟩
  | hfalsum =>
    refine iff_of_false (by simp) ?_
    rintro ⟨i, hi⟩
    obtain ⟨I, hI⟩ := hc.exists_interp i
    simpa using hi I hI
  | hrel r v => exact hs r v e
  | hnrel r v =>
    rw [← Semiformula.neg_rel, hc.forced_neg, ← hs r v e]
    simp
  | hand φ ψ ihφ ihψ =>
    rw [hc.forced_and, ← ihφ, ← ihψ]
    simp
  | hor φ ψ ihφ ihψ =>
    rw [show φ ⋎ ψ = ∼(∼φ ⋏ ∼ψ) by simp, hc.forced_neg, hc.forced_and, hc.forced_neg,
      hc.forced_neg, ← ihφ, ← ihψ]
    simp [or_iff_not_imp_left]
  | hall φ ih =>
    rw [show (∀¹ φ) = ∼(∃¹ ∼φ) by simp, hc.forced_neg, hc.forced_exs]
    simp only [hc.forced_neg, ← ih]
    simp
  | hexs φ ih =>
    rw [hc.forced_exs]
    simp only [← ih]
    exact Semiformula.eval_ex

end IsGeneric

/-- **Resplendence** (Barwise and Schlipf). Let `M` be a countable recursively saturated structure
and let `N` be elementarily equivalent to `M`. If a sentence with three more predicates holds in `N`
for some choice of the predicates, then also in `M`. -/
theorem exists_marks_of_recursivelySaturated {M : Type} [ORingStructure M] [Nonempty M]
    [Countable M] (hM : RecursivelySaturated ℒₒᵣ M) {N : Type} [ORingStructure N] [Nonempty N]
    (h : N ≡ₑ[ℒₒᵣ] M) {P : Fin 3 → N → Prop} {Ψ : Sentence Lm} (hΨ : (Marked N P)↓[Lm] ⊧ Ψ) :
    ∃ Q : Fin 3 → M → Prop, (Marked M Q)↓[Lm] ⊧ Ψ := by
  obtain ⟨c, h₀, hc⟩ := exists_isGeneric hM (compatible_emb h hΨ)
  refine ⟨fun i b ↦ Forced c (markAt i &b) ![], ?_⟩
  have h₁ : Forced c (Rewriting.emb Ψ : Formula Lm M) ![] :=
    ⟨0, fun I hI ↦ by simpa [h₀, Matrix.empty_eq] using hI⟩
  exact (Semiformula.eval_emb Ψ).mp
    ((hc.eval_iff_forced (markedStructure _) hc.eval_rel_iff_forced _ _).mpr h₁)

end P0026
