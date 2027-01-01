module

public import Formalized.Common.MarkedModels
public import Formalized.P0026.Kernel
public import Formalized.P0029.Evaluate
import Formalized.P0026.Marks
import Mathlib.Tactic.FinCases

/-!
# P0029: countable recursively saturated models have full satisfaction classes

This file contains a theorem of H. Kotlarski, S. Krajewski and A. H. Lachlan, *Construction of
satisfaction classes for nonstandard models*, Canad. Math. Bull. 24 (1981), 283–293: every countable
recursively saturated model of Peano arithmetic has a full satisfaction class
(`P0029.exists_isSat`). So the answer to the question of this problem is different for countable
and for uncountable models. At the same time the theorem shows that the definition of full
satisfaction classes is not contradictory.

## The proof

The proof uses the abstract theorem `P0026.exists_isFullTruth`, which goes back to A. Enayat and
A. Visser. It is about *frames*: a set of sentences with a negation and with a relation between the
sentences and their immediate subsentences. Every sentence has a shape, and for sentences of
finitely many shapes one can define truth step by step. A compactness argument gives truth for all
sentences, in some model with the same theory. Since countable recursively saturated models are
resplendent, the given model has a full satisfaction class, too.

* *The frame.* Let `φ` be a sentence in the sense of `M`. The sentences of the frame are the pairs
  `⟪1, φ⟫` and `⟪0, φ⟫`, which stand for `φ` and for its negation. The immediate subsentence of
  `⟪1, ¬φ⟫` is `⟪0, φ⟫`.
* *The shape* of a sentence is what remains if we forget all terms and variables
  (`P0029.skeleton`). So all sentences `φ(a)` have the same shape.
* The functions of `Formalized.P0029.Syntax` are defined by the same formulas in all models
  (`P0029.expressibleFun_of_step`). This is necessary, because the theorem speaks of all models with
  the theory of `M`.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0029

open Code

/-! ### The skeleton of a formula -/

section

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- The definition of the skeleton: the value at `x`, if the sequence `s` consists of the values at
all smaller elements. -/
noncomputable def skeletonStep (s x : M) : M :=
  open Classical in
  if π₁ x = 3 then Code.neg (znth s (π₂ x))
  else if π₁ x = 4 then Code.or (znth s (π₁ (π₂ x))) (znth s (π₂ (π₂ x)))
  else if π₁ x = 5 then ex 0 (znth s (π₂ (π₂ x)))
  else 0

variable (M) in
theorem exists_skeleton : ∃ σ : (Fin 1 → M) → M, DefFun σ ∧ ∀ x p, ∃ s,
    (∀ y < x, znth s y = σ (y :> p)) ∧ σ (x :> p) = skeletonStep s x := by
  classical
  exact exists_strong_rec (H := fun v : Fin 2 → M ↦ skeletonStep (v 0) (v 1))
    (by show_definable [skeletonStep, Code.neg, Code.or, ex])

/-- The **skeleton** of a formula: all atomic formulas are replaced by `0`, and the quantifiers
forget their variables. -/
noncomputable def skeleton (φ : M) : M := (exists_skeleton M).choose ![φ]

theorem skeleton_step (x : M) : ∃ s, (∀ y < x, znth s y = skeleton y) ∧
    skeleton x = skeletonStep s x := (exists_skeleton M).choose_spec.2 x ![]

theorem skeleton_neg (φ : M) : skeleton (Code.neg φ) = Code.neg (skeleton φ) := by
  obtain ⟨_, hs, h⟩ := skeleton_step (Code.neg φ)
  rw [h, ← hs φ (lt_neg φ)]
  simp [skeletonStep, Code.neg]

theorem skeleton_or (φ ψ : M) :
    skeleton (Code.or φ ψ) = Code.or (skeleton φ) (skeleton ψ) := by
  obtain ⟨_, hs, h⟩ := skeleton_step (Code.or φ ψ)
  rw [h, ← hs φ (lt_or φ ψ).1, ← hs ψ (lt_or φ ψ).2]
  simp [skeletonStep, Code.or]

theorem skeleton_ex (i φ : M) : skeleton (ex i φ) = ex 0 (skeleton φ) := by
  obtain ⟨_, hs, h⟩ := skeleton_step (ex i φ)
  rw [h, ← hs φ (lt_ex i φ)]
  simp [skeletonStep, ex]

theorem skeleton_eq (s t : M) : skeleton (eq s t) = 0 := by
  obtain ⟨_, -, h⟩ := skeleton_step (eq s t)
  rw [h]
  simp [skeletonStep, eq]

theorem skeleton_add (s t u : M) : skeleton (add s t u) = 0 := by
  obtain ⟨_, -, h⟩ := skeleton_step (add s t u)
  rw [h]
  simp [skeletonStep, add]

theorem skeleton_mul (s t u : M) : skeleton (mul s t u) = 0 := by
  obtain ⟨_, -, h⟩ := skeleton_step (mul s t u)
  rw [h]
  simp [skeletonStep, mul]

theorem skeleton_definable : DefFun fun v : Fin 1 → M ↦ skeleton (v 0) :=
  (exists_skeleton M).choose_spec.1.comp (F := fun v : Fin 1 → M ↦ ![v 0]) (by show_definable)

/-- A substitution does not change the skeleton. -/
theorem skeleton_sub (i a : M) : ∀ φ, Form φ → skeleton (sub i a φ) = skeleton φ := by
  refine form_induction (DefPred.predicate (P := fun v : Fin 3 → M ↦
    skeleton (sub (v 1) (v 2) (v 0)) = skeleton (v 0))
      (by show_definable [(skeleton_definable (M := M)).app₁]) ![i, a]) (fun s t _ _ ↦ ?_)
        (fun s t u _ _ _ ↦ ?_) (fun s t u _ _ _ ↦ ?_) (fun φ _ h ↦ ?_) (fun φ ψ _ _ h h' ↦ ?_)
          fun j φ _ h ↦ ?_
  · exact (by rw [sub_eq, skeleton_eq, skeleton_eq] :
      skeleton (sub i a (eq s t)) = skeleton (eq s t))
  · exact (by rw [sub_add, skeleton_add, skeleton_add] :
      skeleton (sub i a (add s t u)) = skeleton (add s t u))
  · exact (by rw [sub_mul, skeleton_mul, skeleton_mul] :
      skeleton (sub i a (mul s t u)) = skeleton (mul s t u))
  · exact (by rw [sub_neg, skeleton_neg, skeleton_neg, h] :
      skeleton (sub i a (Code.neg φ)) = skeleton (Code.neg φ))
  · exact (by rw [sub_or, skeleton_or, skeleton_or, h, h'] :
      skeleton (sub i a (Code.or φ ψ)) = skeleton (Code.or φ ψ))
  · refine (?_ : skeleton (sub i a (ex j φ)) = skeleton (ex j φ))
    by_cases hj : j = i
    · rw [hj, sub_ex_self]
    · rw [sub_ex_of_ne hj, skeleton_ex, skeleton_ex, h]

end

/-! ### Uniform definitions -/

/-- Definition by cases. -/
theorem expressibleFun_ite {n : ℕ} {P : ∀ K : MarkedModel, (Fin n → K) → Prop}
    [∀ K v, Decidable (P K v)] {f g : ∀ K : MarkedModel, (Fin n → K) → K} (hP : Expressible P)
    (hf : ExpressibleFun f) (hg : ExpressibleFun g) :
    ExpressibleFun fun K v ↦ if P K v then f K v else g K v := by
  have hP' : Expressible fun K (w : Fin (n + 1) → K) ↦ P K (w ∘ Fin.succ) :=
    hP.comp (F := fun K (w : Fin (n + 1) → K) ↦ w ∘ Fin.succ) fun j ↦ .proj j.succ
  refine ((hP'.and hf).or (hP'.not.and hg)).congr fun K w ↦ ?_
  by_cases h : P K (w ∘ Fin.succ) <;> simp [h]

/-- Suppose that the functions `G K` are defined by recursion, with a step function `H` that is
defined by the same formula in all models `K` and depends only on the values at smaller elements.
Then `G` is defined by the same formula in all models. -/
theorem expressibleFun_of_step {k : ℕ} {H : ∀ K : MarkedModel, (Fin (k + 2) → K) → K}
    {G : ∀ K : MarkedModel, (Fin (k + 1) → K) → K} (hH : ExpressibleFun H)
    (hG : ∀ K, DefFun (G K)) (hstep : ∀ (K : MarkedModel) (x : K) (p : Fin k → K), ∃ s,
      (∀ y < x, znth s y = G K (y :> p)) ∧ G K (x :> p) = H K (s :> x :> p))
    (hloc : ∀ (K : MarkedModel) (s s' x : K) (p : Fin k → K), (∀ y < x, znth s y = znth s' y) →
      H K (s :> x :> p) = H K (s' :> x :> p)) : ExpressibleFun G := by
  have hH' (n : ℕ) {F : ∀ K : MarkedModel, (Fin n → K) → Fin (k + 2) → K}
      (hF : ∀ j, ExpressibleFun fun K v ↦ F K v j) : ExpressibleFun fun K v ↦ H K (F K v) :=
    hH.comp hF
  refine .of_graph (R := fun K y v ↦ ∃ s, (∀ x ≤ v 0, znth s x =
    H K (s :> x :> fun i ↦ v i.succ)) ∧ znth s (v 0) = y) (by show_definable [hH']) fun K y v ↦ ?_
  obtain ⟨z, p, rfl⟩ : ∃ z p, v = z :> p := ⟨v 0, fun i ↦ v i.succ, by
    funext i
    cases i using Fin.cases <;> simp⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ]
  constructor
  · rintro ⟨s, hs, rfl⟩
    have key : ∀ x, x ≤ z → znth s x = G K (x :> p) := by
      have hdef : ℒₒᵣ-predicate fun x : K ↦ x ≤ z → znth s x = G K (x :> p) := by
        exact DefPred.predicate (P := fun v : Fin (k + 3) → K ↦
          v 0 ≤ v 1 → znth (v 2) (v 0) = G K (v 0 :> fun i ↦ v i.succ.succ.succ))
            (by show_definable [(hG K).comp]) (z :> s :> p)
      refine isInductiveFamily_definable.strong_induction (P := fun x ↦ x ≤ z →
        znth s x = G K (x :> p)) hdef fun x ih hx ↦ ?_
      obtain ⟨s', hs', h⟩ := hstep K x p
      rw [hs x hx, h]
      exact hloc K _ _ _ _ fun y hy ↦ (ih y hy (hy.le.trans hx)).trans (hs' y hy).symm
    exact key z le_rfl
  · rintro rfl
    obtain ⟨s, -, -, hs⟩ := (hG K).exists_code p (z + 1)
    refine ⟨s, fun x hx ↦ ?_, hs z (by simp)⟩
    obtain ⟨s', hs', h⟩ := hstep K x p
    rw [hs x (lt_succ_iff_le.mpr hx), h]
    exact hloc K _ _ _ _ fun y hy ↦
      (hs' y hy).trans (hs y (hy.trans_le (hx.trans (by simp)))).symm

/-- The parts of an element with one of these three codes are smaller. -/
theorem lt_of_pi₁_eq {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {x : M} :
    (π₁ x = 3 → π₂ x < x) ∧ (π₁ x = 4 → π₁ (π₂ x) < x ∧ π₂ (π₂ x) < x) ∧
      (π₁ x = 5 → π₂ (π₂ x) < x) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hx : x = Code.neg (π₂ x) := by rw [Code.neg, ← h, pair_unpair]
    exact (lt_neg _).trans_eq hx.symm
  · have hx : x = Code.or (π₁ (π₂ x)) (π₂ (π₂ x)) := by
      rw [Code.or, ← h, pair_unpair, pair_unpair]
    exact ⟨(lt_or _ _).1.trans_eq hx.symm, (lt_or _ _).2.trans_eq hx.symm⟩
  · have hx : x = ex (π₁ (π₂ x)) (π₂ (π₂ x)) := by rw [ex, ← h, pair_unpair, pair_unpair]
    exact (lt_ex _ _).trans_eq hx.symm

theorem expressible_term {n : ℕ} {f : ∀ K : MarkedModel, (Fin n → K) → K}
    (hf : ExpressibleFun f) : Expressible fun K v ↦ Term (f K v) := by
  show_definable [Term, hf]

/-- The formulas in the sense of a model are defined by the same formula in all models. -/
theorem expressible_form {n : ℕ} {f : ∀ K : MarkedModel, (Fin n → K) → K}
    (hf : ExpressibleFun f) : Expressible fun K v ↦ Form (f K v) := by
  classical
  have h : ExpressibleFun fun K (v : Fin 1 → K) ↦ (exists_form K).choose v := by
    refine expressibleFun_of_step (H := fun K (v : Fin 2 → K) ↦
      if FormStep (v 0) (v 1) then 1 else 0) (expressibleFun_ite (by
        show_definable [FormStep, expressible_term]) .one .zero)
        (fun K ↦ (exists_form K).choose_spec.1) (fun K x p ↦ (exists_form K).choose_spec.2 x p)
          fun K s s' x p h ↦ ?_
    obtain ⟨h₃, h₄, h₅⟩ := lt_of_pi₁_eq (x := x)
    have h₆ : FormStep s x ↔ FormStep s' x := by
      refine or_congr Iff.rfl (or_congr Iff.rfl (or_congr (and_congr_right fun hx ↦ ?_)
        (or_congr (and_congr_right fun hx ↦ ?_) (and_congr_right fun hx ↦ ?_))))
      · rw [h _ (h₃ hx)]
      · rw [h _ (h₄ hx).1, h _ (h₄ hx).2]
      · rw [h _ (h₅ hx)]
    exact ite_congr (propext h₆) (fun _ ↦ rfl) fun _ ↦ rfl
  exact .eq (h.comp (F := fun K v ↦ ![f K v]) (.vecCons hf .vecEmpty)) .one

/-- The substitution is defined by the same formula in all models. -/
theorem expressibleFun_sub {n : ℕ} {f g h : ∀ K : MarkedModel, (Fin n → K) → K}
    (hf : ExpressibleFun f) (hg : ExpressibleFun g) (hh : ExpressibleFun h) :
    ExpressibleFun fun K v ↦ sub (f K v) (g K v) (h K v) := by
  classical
  have h : ExpressibleFun fun K (v : Fin 3 → K) ↦ (exists_sub K).choose v := by
    refine expressibleFun_of_step (H := fun K (v : Fin 4 → K) ↦
      subStep (v 0) (v 1) (v 2) (v 3)) ?_ (fun K ↦ (exists_sub K).choose_spec.1)
        (fun K x p ↦ (exists_sub K).choose_spec.2 x p) fun K s s' x p h ↦ ?_
    · show_definable [subStep, tsub, eq, add, mul, Code.neg, Code.or, ex, var, name,
        expressibleFun_ite]
    · obtain ⟨h₃, h₄, h₅⟩ := lt_of_pi₁_eq (x := x)
      change subStep s x (p 0) (p 1) = subStep s' x (p 0) (p 1)
      rw [subStep, subStep]
      split_ifs with _ _ _ hx hx hx <;> try rfl
      · rw [h _ (h₃ hx)]
      · rw [h _ (h₄ hx).1, h _ (h₄ hx).2]
      · rw [h _ (h₅ hx)]
  exact h.comp (F := fun K v ↦ ![_, _, _]) (.vecCons hh (.vecCons hf (.vecCons hg .vecEmpty)))

/-- The skeleton is defined by the same formula in all models. -/
theorem expressibleFun_skeleton {n : ℕ} {f : ∀ K : MarkedModel, (Fin n → K) → K}
    (hf : ExpressibleFun f) : ExpressibleFun fun K v ↦ skeleton (f K v) := by
  classical
  have h : ExpressibleFun fun K (v : Fin 1 → K) ↦ (exists_skeleton K).choose v := by
    refine expressibleFun_of_step (H := fun K (v : Fin 2 → K) ↦ skeletonStep (v 0) (v 1)) ?_
      (fun K ↦ (exists_skeleton K).choose_spec.1)
        (fun K x p ↦ (exists_skeleton K).choose_spec.2 x p) fun K s s' x p h ↦ ?_
    · show_definable [skeletonStep, Code.neg, Code.or, ex, expressibleFun_ite]
    · obtain ⟨h₃, h₄, h₅⟩ := lt_of_pi₁_eq (x := x)
      change skeletonStep s x = skeletonStep s' x
      rw [skeletonStep, skeletonStep]
      split_ifs with hx hx hx <;> try rfl
      · rw [h _ (h₃ hx)]
      · rw [h _ (h₄ hx).1, h _ (h₄ hx).2]
      · rw [h _ (h₅ hx)]
  exact h.comp (F := fun K v ↦ ![f K v]) (.vecCons hf .vecEmpty)

/-! ### The frame -/

section

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {φ ψ i : M}

theorem NotFree.of_neg (h : NotFree i (Code.neg φ)) : NotFree i φ := fun a ↦ by
  have := h a
  rw [sub_neg] at this
  simpa [Code.neg] using this

theorem NotFree.of_or (h : NotFree i (Code.or φ ψ)) : NotFree i φ ∧ NotFree i ψ :=
  forall_and.mp fun a ↦ by
    have := h a
    rw [sub_or] at this
    simpa [Code.or] using this

theorem NotFree.of_ex {j : M} (h : NotFree i (Code.ex j φ)) (hj : j ≠ i) : NotFree i φ :=
  fun a ↦ by
    have := h a
    rw [sub_ex_of_ne hj] at this
    simpa [Code.ex] using this

theorem Sent.of_neg (h : Sent (Code.neg φ)) : Sent φ :=
  ⟨form_neg.mp h.1, fun i ↦ (h.2 i).of_neg⟩

theorem Sent.of_or (h : Sent (Code.or φ ψ)) : Sent φ ∧ Sent ψ :=
  ⟨⟨(form_or.mp h.1).1, fun i ↦ (h.2 i).of_or.1⟩, (form_or.mp h.1).2, fun i ↦ (h.2 i).of_or.2⟩

theorem Sent.of_ex (h : Sent (ex i φ)) (a : M) : Sent (sub i a φ) := by
  have hφ := form_ex.mp h.1
  refine ⟨form_sub _ _ _ hφ, fun j ↦ ?_⟩
  by_cases hj : i = j
  · rw [hj]
    exact .sub_self _ _ hφ
  · exact ((h.2 j).of_ex hj).sub hφ _ _

/-- The true ones among the sentences `a = b`, `a + b = c` and `a · b = c`. -/
def TrueAtom (φ : M) : Prop :=
  (∃ a, φ = eq (name a) (name a)) ∨ (∃ a b, φ = add (name a) (name b) (name (a + b))) ∨
    ∃ a b, φ = mul (name a) (name b) (name (a * b))

/-- The formula `φ` is not atomic. -/
def Compound (φ : M) : Prop :=
  (∃ ψ, φ = Code.neg ψ) ∨ (∃ ψ χ, φ = Code.or ψ χ) ∨ ∃ i ψ, φ = ex i ψ

theorem trueAtom_eq {a b : M} : TrueAtom (eq (name a) (name b)) ↔ a = b := by
  constructor
  · rintro (⟨c, h⟩ | ⟨c, d, h⟩ | ⟨c, d, h⟩)
    · obtain ⟨rfl, rfl⟩ : a = c ∧ b = c := by simpa [eq, name] using h
      rfl
    · simp [eq, add] at h
    · simp [eq, mul] at h
  · rintro rfl
    exact .inl ⟨a, rfl⟩

theorem trueAtom_add {a b c : M} :
    TrueAtom (add (name a) (name b) (name c)) ↔ a + b = c := by
  constructor
  · rintro (⟨d, h⟩ | ⟨d, e, h⟩ | ⟨d, e, h⟩)
    · simp [eq, add] at h
    · obtain ⟨rfl, rfl, rfl⟩ : a = d ∧ b = e ∧ c = d + e := by simpa [add, name] using h
      rfl
    · simp [add, mul] at h
  · rintro rfl
    exact .inr (.inl ⟨a, b, rfl⟩)

theorem trueAtom_mul {a b c : M} :
    TrueAtom (mul (name a) (name b) (name c)) ↔ a * b = c := by
  constructor
  · rintro (⟨d, h⟩ | ⟨d, e, h⟩ | ⟨d, e, h⟩)
    · simp [eq, mul] at h
    · simp [add, mul] at h
    · obtain ⟨rfl, rfl, rfl⟩ : a = d ∧ b = e ∧ c = d * e := by simpa [mul, name] using h
      rfl
  · rintro rfl
    exact .inr (.inr ⟨a, b, rfl⟩)

/-- The function that interchanges `0` and `1`. -/
noncomputable def flip (s : M) : M := open Classical in if s = 0 then 1 else 0

theorem flip_zero : flip (0 : M) = 1 := ite_eq_left rfl

theorem flip_one : flip (1 : M) = 0 := ite_eq_right (by simp)

/-- The pair `x = ⟪s, φ⟫` is a sentence of the frame: `φ` is a sentence, and `s` is `1` or `0`. The
pair stands for `φ` if `s = 1`, and for the negation of `φ` if `s = 0`. -/
def FrameSent (x : M) : Prop := (π₁ x = 0 ∨ π₁ x = 1) ∧ Sent (π₂ x)

/-- The sentence `x` of the frame is true if and only if one of its immediate subsentences is true.
The other sentences are true if and only if all immediate subsentences are true. -/
def FramePos (x : M) : Prop :=
  (Compound (π₂ x) ∧ π₁ x = 1) ∨ (¬Compound (π₂ x) ∧ (π₁ x = 1 ↔ ¬TrueAtom (π₂ x)))

/-- The sentence `y` is an immediate subsentence of `x`. -/
def FrameSub (x y : M) : Prop :=
  (∃ ψ, π₂ x = Code.neg ψ ∧ y = ⟪flip (π₁ x), ψ⟫) ∨
  (∃ ψ χ, π₂ x = Code.or ψ χ ∧ (y = ⟪π₁ x, ψ⟫ ∨ y = ⟪π₁ x, χ⟫)) ∨
  ∃ i ψ a, π₂ x = ex i ψ ∧ y = ⟪π₁ x, sub i a ψ⟫

variable (M) in
/-- The frame of the sentences of `M`. -/
noncomputable def frame : P0026.Frame M where
  sent := FrameSent
  pos := FramePos
  sub := FrameSub
  neg x := ⟪flip (π₁ x), π₂ x⟫
  shape x := skeleton (π₂ x)
  kid := ![fun u ↦ π₂ u, fun u ↦ π₁ (π₂ u), fun u ↦ π₂ (π₂ u)]
  lt u v := u < v
  dom _ := False
  tr _ := False

theorem good_frame : (frame M).Good where
  sent_neg {x} h := by
    refine ⟨?_, by simpa [frame] using h.2⟩
    rcases h.1 with h | h <;> simp [frame, h, flip_zero, flip_one]
  neg_neg {x} h := by
    obtain ⟨s, φ, rfl⟩ : ∃ s φ, x = ⟪s, φ⟫ := ⟨_, _, (pair_unpair x).symm⟩
    have hs : s = 0 ∨ s = 1 := by simpa using h.1
    rcases hs with rfl | rfl <;> simp [frame, flip_zero, flip_one]
  pos_neg {x} h := by
    obtain ⟨s, φ, rfl⟩ : ∃ s φ, x = ⟪s, φ⟫ := ⟨_, _, (pair_unpair x).symm⟩
    have hs : s = 0 ∨ s = 1 := by simpa using h.1
    by_cases hφ : Compound φ <;> by_cases hφ' : TrueAtom φ <;> rcases hs with rfl | rfl <;>
      simp [frame, FramePos, flip_zero, flip_one, hφ, hφ']
  sent_sub {x y} h hxy := by
    obtain ⟨s, φ, rfl⟩ : ∃ s φ, x = ⟪s, φ⟫ := ⟨_, _, (pair_unpair x).symm⟩
    have hs : s = 0 ∨ s = 1 := by simpa using h.1
    have hφ : Sent φ := by simpa using h.2
    have hflip : flip s = 0 ∨ flip s = 1 := by
      rcases hs with rfl | rfl <;> simp [flip_zero, flip_one]
    change FrameSent y
    rcases hxy with ⟨ψ, h₁, rfl⟩ | ⟨ψ, χ, h₁, h₂⟩ | ⟨i, ψ, a, h₁, rfl⟩
    all_goals rw [pi₂_pair] at h₁; subst h₁
    · exact ⟨by simpa using hflip, by simpa using hφ.of_neg⟩
    · rcases h₂ with rfl | rfl
      · exact ⟨by simpa using hs, by simpa using hφ.of_or.1⟩
      · exact ⟨by simpa using hs, by simpa using hφ.of_or.2⟩
    · exact ⟨by simpa using hs, by simpa using hφ.of_ex a⟩
  sub_neg {x y} _ hxy := by
    change FrameSub ⟪flip (π₁ x), π₂ x⟫ ⟪flip (π₁ y), π₂ y⟫
    rw [FrameSub, pi₁_pair, pi₂_pair]
    rcases hxy with ⟨ψ, h₁, rfl⟩ | ⟨ψ, χ, h₁, h₂⟩ | ⟨i, ψ, a, h₁, rfl⟩
    · exact .inl ⟨ψ, h₁, by simp⟩
    · refine .inr (.inl ⟨ψ, χ, h₁, ?_⟩)
      rcases h₂ with rfl | rfl
      · exact .inl (by simp)
      · exact .inr (by simp)
    · exact .inr (.inr ⟨i, ψ, a, h₁, by simp⟩)
  shape_neg {x} _ := by simp [frame]
  shape_sub {x y} h hxy := by
    rcases hxy with ⟨ψ, h₁, rfl⟩ | ⟨ψ, χ, h₁, h₂⟩ | ⟨i, ψ, a, h₁, rfl⟩
    · refine ⟨0, (?_ : skeleton (π₂ ⟪flip (π₁ x), ψ⟫) = π₂ (skeleton (π₂ x)))⟩
      rw [h₁, pi₂_pair, skeleton_neg, Code.neg, pi₂_pair]
    · rcases h₂ with rfl | rfl
      · refine ⟨1, (?_ : skeleton (π₂ ⟪π₁ x, ψ⟫) = π₁ (π₂ (skeleton (π₂ x))))⟩
        rw [h₁, pi₂_pair, skeleton_or, Code.or, pi₂_pair, pi₁_pair]
      · refine ⟨2, (?_ : skeleton (π₂ ⟪π₁ x, χ⟫) = π₂ (π₂ (skeleton (π₂ x))))⟩
        rw [h₁, pi₂_pair, skeleton_or, Code.or, pi₂_pair, pi₂_pair]
    · have hψ : Form ψ := form_ex.mp (h₁ ▸ h.2.1)
      refine ⟨2, (?_ : skeleton (π₂ ⟪π₁ x, sub i a ψ⟫) = π₂ (π₂ (skeleton (π₂ x))))⟩
      rw [h₁, pi₂_pair, skeleton_ex, ex, pi₂_pair, pi₂_pair, skeleton_sub i a ψ hψ]
  lt_irrefl {u} := _root_.lt_irrefl u
  lt_trans := lt_trans
  lt_sub {x y} h hxy := by
    change skeleton (π₂ y) < skeleton (π₂ x)
    rcases hxy with ⟨ψ, h₁, rfl⟩ | ⟨ψ, χ, h₁, h₂⟩ | ⟨i, ψ, a, h₁, rfl⟩
    · rw [h₁, pi₂_pair, skeleton_neg]
      exact lt_neg _
    · rw [h₁, skeleton_or]
      rcases h₂ with rfl | rfl
      · rw [pi₂_pair]
        exact (lt_or _ _).1
      · rw [pi₂_pair]
        exact (lt_or _ _).2
    · have hψ : Form ψ := form_ex.mp (h₁ ▸ h.2.1)
      rw [h₁, pi₂_pair, skeleton_ex, skeleton_sub i a ψ hψ]
      exact lt_ex _ _
  sent_of_dom h := h.elim
  dom_neg h := h.elim
  dom_sub h := h.elim
  tr_neg h := h.elim
  tr_pos h := h.elim

end

/-! ### The frame is defined by the same formulas in all models -/

section

variable {n : ℕ} {f : ∀ K : MarkedModel, (Fin n → K) → K} (hf : ExpressibleFun f)

include hf

theorem expressible_sent : Expressible fun K v ↦ Sent (f K v) :=
  .app₁ (R := fun _ x ↦ Sent x) hf (by
    show_definable [Sent, NotFree, expressible_form, expressibleFun_sub])

theorem expressibleFun_flip : ExpressibleFun fun K v ↦ flip (f K v) := by
  classical
  show_definable [flip, expressibleFun_ite, hf]

theorem expressible_frameSent : Expressible fun K v ↦ FrameSent (f K v) := by
  show_definable [FrameSent, expressible_sent, hf]

theorem expressible_framePos : Expressible fun K v ↦ FramePos (f K v) :=
  .app₁ (R := fun _ x ↦ FramePos x) hf (by
    show_definable [FramePos, Compound, TrueAtom, Code.neg, Code.or, ex, eq, add, mul, name])

theorem expressible_frameSub {g : ∀ K : MarkedModel, (Fin n → K) → K} (hg : ExpressibleFun g) :
    Expressible fun K v ↦ FrameSub (f K v) (g K v) :=
  .app₂ (R := fun _ x y ↦ FrameSub x y) hf hg (by
    show_definable [FrameSub, Code.neg, Code.or, ex, expressibleFun_flip, expressibleFun_sub])

end

/-- There are formulas that define the frame in all models. -/
theorem exists_frameSyntax : ∃ S : P0026.FrameSyntax P0026.Lm,
    ∀ K : MarkedModel, S.Defines (frame K) := by
  have hneg : ExpressibleFun fun K (v : Fin 1 → K) ↦ ⟪flip (π₁ (v 0)), π₂ (v 0)⟫ := by
    show_definable [expressibleFun_flip]
  have hshape : ExpressibleFun fun K (v : Fin 1 → K) ↦ skeleton (π₂ (v 0)) := by
    show_definable [expressibleFun_skeleton]
  have hkid (i : Fin 3) : ExpressibleFun fun K (v : Fin 1 → K) ↦ (frame K).kid i (v 0) := by
    fin_cases i
    · exact .pi₂ (.proj 0)
    · exact .pi₁ (.pi₂ (.proj 0))
    · exact .pi₂ (.pi₂ (.proj 0))
  have hfalse : Expressible fun K (_ : Fin 1 → K) ↦ False := ⟨⊥, fun _ _ ↦ by simp⟩
  obtain ⟨θ₁, h₁⟩ := expressible_frameSent (.proj (n := 1) 0)
  obtain ⟨θ₂, h₂⟩ := expressible_framePos (.proj (n := 1) 0)
  obtain ⟨θ₃, h₃⟩ := expressible_frameSub (.proj (n := 2) 0) (.proj 1)
  obtain ⟨θ₄, h₄⟩ := hneg
  obtain ⟨θ₅, h₅⟩ := hshape
  choose θ₆ h₆ using hkid
  obtain ⟨θ₇, h₇⟩ := Expressible.lt (.proj (n := 2) 0) (.proj 1)
  obtain ⟨θ₈, h₈⟩ := hfalse
  exact ⟨⟨θ₁, θ₂, θ₃, θ₄, θ₅, θ₆, θ₇, θ₈, θ₈⟩, fun K ↦ ⟨⟨h₁ K⟩, ⟨h₂ K⟩, ⟨h₃ K⟩, ⟨h₄ K⟩, ⟨h₅ K⟩,
    fun i ↦ ⟨h₆ i K⟩, ⟨h₇ K⟩, ⟨h₈ K⟩, ⟨h₈ K⟩⟩⟩

/-- Formulas define at most one frame. -/
theorem unique_of_defines {L : Language} {S : P0026.FrameSyntax L} {A : Type*}
    [Tarski.Structure L A] {F G : P0026.Frame A} (hF : S.Defines F) (hG : S.Defines G) : F = G := by
  have h₁ {R R' : A → Prop} {θ : Semisentence L 1} (h : DefinedPred R θ)
      (h' : DefinedPred R' θ) : R = R' :=
    funext fun x ↦ propext ((h.iff ![x]).symm.trans (h'.iff ![x]))
  have h₂ {R R' : A → A → Prop} {θ : Semisentence L 2} (h : DefinedRel R θ)
      (h' : DefinedRel R' θ) : R = R' :=
    funext fun x ↦ funext fun y ↦ propext ((h.iff ![x, y]).symm.trans (h'.iff ![x, y]))
  have h₃ {f f' : A → A} {θ : Semisentence L 2} (h : DefinedFunction₁ f θ)
      (h' : DefinedFunction₁ f' θ) : f = f' :=
    funext fun x ↦ (h'.iff ![f x, x]).mp ((h.iff ![f x, x]).mpr rfl)
  cases F
  cases G
  rw [P0026.Frame.mk.injEq]
  exact ⟨h₁ hF.sent hG.sent, h₁ hF.pos hG.pos, h₂ hF.sub hG.sub, h₃ hF.neg hG.neg,
    h₃ hF.shape hG.shape, funext fun i ↦ h₃ (hF.kid i) (hG.kid i), h₂ hF.lt hG.lt,
    h₁ hF.dom hG.dom, h₁ hF.tr hG.tr⟩

/-- If two models with three subsets are elementarily equivalent, then so are the models. -/
theorem elementaryEquiv_of_marked {M N : Type*} [ORingStructure M] [ORingStructure N] [Nonempty M]
    [Nonempty N] {P : Fin 3 → M → Prop} {Q : Fin 3 → N → Prop}
    (h : P0026.Marked N Q ≡ₑ[P0026.Lm] P0026.Marked M P) : N ≡ₑ[ℒₒᵣ] M :=
  ⟨fun {φ} ↦ (P0026.eval_lMap_toLm Q φ _ _).symm.trans <|
    (h.models (φ := φ.lMap P0026.toLm)).trans (P0026.eval_lMap_toLm P φ _ _)⟩

/-! ### The theorem -/

/-- **The theorem of Kotlarski, Krajewski and Lachlan.** Every countable recursively saturated model
of Peano arithmetic has a full satisfaction class. -/
theorem exists_isSat {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] [Countable M]
    (hM : RecursivelySaturated ℒₒᵣ M) : ∃ S : Set M, IsSat S ∧ ∀ φ ∈ S, Sent φ := by
  obtain ⟨S, hS⟩ := exists_frameSyntax
  have : Nonempty M := ⟨0⟩
  have hpeano (B : Type) [ORingStructure B] [Nonempty B] {P : Fin 3 → B → Prop}
      (h : P0026.Marked B P ≡ₑ[P0026.Lm] P0026.Marked M fun _ _ ↦ False) : B↓[ℒₒᵣ] ⊧* 𝗣𝗔 :=
    (elementaryEquiv_of_marked h).modelsTheory.mpr ‹M↓[ℒₒᵣ] ⊧* 𝗣𝗔›
  -- a full truth class in a model with the same theory
  obtain ⟨B, _, s, _, hB, F, hF, -, U, hU⟩ :=
    P0026.exists_isFullTruth (A := P0026.Marked M fun _ _ ↦ False) S fun B _ s _ hB ↦ by
      obtain ⟨_, P, rfl⟩ := P0026.exists_eq_marked B
      have := hpeano B hB
      exact ⟨frame B, hS ⟨B, P⟩, good_frame⟩
  obtain ⟨_, P, rfl⟩ := P0026.exists_eq_marked B
  have := hpeano B hB
  obtain rfl := unique_of_defines (A := P0026.Marked B P) hF (hS ⟨B, P⟩)
  -- a full truth class in `M`
  obtain ⟨Ψ, hΨ⟩ : Expressible fun K (_ : Fin 0 → K) ↦ ∀ x, FrameSent x →
      (K.mark 0 ⟪flip (π₁ x), π₂ x⟫ ↔ ¬K.mark 0 x) ∧
        (FramePos x → (K.mark 0 x ↔ ∃ y, FrameSub x y ∧ K.mark 0 y)) := by
    show_definable [expressible_frameSent, expressible_framePos, expressible_frameSub,
      expressibleFun_flip]
  obtain ⟨Q, hQ⟩ := P0026.exists_marks_of_recursivelySaturated hM
    (elementaryEquiv_of_marked hB) (P := fun _ ↦ U) (Ψ := Ψ) <| models_iff.mpr <|
      (hΨ ⟨B, fun _ ↦ U⟩ ![]).mpr fun x hx ↦ ⟨hU.neg_iff hx, fun hp ↦ hU.pos_iff hx hp⟩
  have hQ' : (P0026.Marked M Q) ⊧/![] Ψ := models_iff.mp hQ
  replace hQ := (hΨ ⟨M, Q⟩ ![]).mp hQ'
  let T (x : M) : Prop := Q 0 x
  have hneg {x : M} (hx : FrameSent x) : T ⟪flip (π₁ x), π₂ x⟫ ↔ ¬T x := (hQ x hx).1
  have hpos {x : M} (hx : FrameSent x) (hp : FramePos x) : T x ↔ ∃ y, FrameSub x y ∧ T y :=
    (hQ x hx).2 hp
  have h1 {φ : M} (hφ : Sent φ) : FrameSent ⟪1, φ⟫ := ⟨by simp, by simpa using hφ⟩
  have h0 {φ : M} (hφ : Sent φ) : FrameSent ⟪0, φ⟫ := ⟨by simp, by simpa using hφ⟩
  have h01 {φ : M} (hφ : Sent φ) : T ⟪0, φ⟫ ↔ ¬T ⟪1, φ⟫ := by
    simpa [flip_one] using hneg (h1 hφ)
  have hcomp {φ : M} (hφ : Sent φ) (hc : Compound φ) :
      T ⟪1, φ⟫ ↔ ∃ y, FrameSub ⟪1, φ⟫ y ∧ T y := hpos (h1 hφ) (.inl (by simpa using hc))
  -- the atomic sentences
  have hatom {φ : M} (hφ : Sent φ) (hc : ¬Compound φ) : T ⟪1, φ⟫ ↔ TrueAtom φ := by
    have hno (s y : M) : ¬FrameSub ⟪s, φ⟫ y := by
      rw [FrameSub, pi₂_pair]
      rintro (⟨ψ, h, -⟩ | ⟨ψ, χ, h, -⟩ | ⟨i, ψ, a, h, -⟩)
      exacts [hc (.inl ⟨ψ, h⟩), hc (.inr (.inl ⟨ψ, χ, h⟩)), hc (.inr (.inr ⟨i, ψ, h⟩))]
    by_cases ht : TrueAtom φ
    · have h₁ : ¬T ⟪0, φ⟫ := fun h ↦ by
        obtain ⟨y, hy, -⟩ := (hpos (h0 hφ) (.inr (by simp [hc, ht]))).mp h
        exact hno _ _ hy
      rw [h01 hφ, not_not] at h₁
      exact iff_of_true h₁ ht
    · refine iff_of_false (fun h ↦ ?_) ht
      obtain ⟨y, hy, -⟩ := (hpos (h1 hφ) (.inr (by simp [hc, ht]))).mp h
      exact hno _ _ hy
  have hsent {φ : M} (hφ : Form φ) (h : ∀ i a, sub i a φ = φ) : Sent φ := ⟨hφ, h⟩
  refine ⟨{φ | Sent φ ∧ T ⟪1, φ⟫}, ⟨fun a b ↦ ?_, fun a b c ↦ ?_, fun a b c ↦ ?_,
    fun {φ} hφ ↦ ?_, fun {φ ψ} hφ hψ ↦ ?_, fun {i φ} hφ ↦ ?_⟩, fun φ h ↦ h.1⟩
  · have hφ : Sent (eq (name a) (name b)) := hsent (form_eq.mpr ⟨term_name _, term_name _⟩)
      fun i c ↦ by rw [sub_eq, tsub_name, tsub_name]
    exact (and_iff_right hφ).trans ((hatom hφ (by
      simp [Compound, eq, Code.neg, Code.or, ex])).trans trueAtom_eq)
  · have hφ : Sent (add (name a) (name b) (name c)) :=
      hsent (form_add.mpr ⟨term_name _, term_name _, term_name _⟩) fun i d ↦ by
        rw [sub_add, tsub_name, tsub_name, tsub_name]
    exact (and_iff_right hφ).trans ((hatom hφ (by
      simp [Compound, add, Code.neg, Code.or, ex])).trans trueAtom_add)
  · have hφ : Sent (mul (name a) (name b) (name c)) :=
      hsent (form_mul.mpr ⟨term_name _, term_name _, term_name _⟩) fun i d ↦ by
        rw [sub_mul, tsub_name, tsub_name, tsub_name]
    exact (and_iff_right hφ).trans ((hatom hφ (by
      simp [Compound, mul, Code.neg, Code.or, ex])).trans trueAtom_mul)
  · -- negation
    refine (and_iff_right hφ.neg).trans ((hcomp hφ.neg (.inl ⟨φ, rfl⟩)).trans ?_)
    have h₁ : (∃ y, FrameSub ⟪1, Code.neg φ⟫ y ∧ T y) ↔ T ⟪0, φ⟫ := by
      constructor
      · rintro ⟨y, ⟨ψ, h, rfl⟩ | ⟨ψ, χ, h, -⟩ | ⟨i, ψ, a, h, -⟩, hy⟩
        · obtain rfl : φ = ψ := by simpa [Code.neg] using h
          simpa [flip_one] using hy
        · simp [Code.neg, Code.or] at h
        · simp [Code.neg, ex] at h
      · exact fun h ↦ ⟨_, .inl ⟨φ, by simp, rfl⟩, by simpa [flip_one] using h⟩
    rw [h₁, h01 hφ]
    simp [hφ]
  · -- disjunction
    refine (and_iff_right (hφ.or hψ)).trans
      ((hcomp (hφ.or hψ) (.inr (.inl ⟨φ, ψ, rfl⟩))).trans ?_)
    have h₁ : (∃ y, FrameSub ⟪1, Code.or φ ψ⟫ y ∧ T y) ↔ T ⟪1, φ⟫ ∨ T ⟪1, ψ⟫ := by
      constructor
      · rintro ⟨y, ⟨χ, h, -⟩ | ⟨χ, χ', h, hy'⟩ | ⟨i, χ, a, h, -⟩, hy⟩
        · simp [Code.neg, Code.or] at h
        · obtain ⟨rfl, rfl⟩ : φ = χ ∧ ψ = χ' := by simpa [Code.or] using h
          rcases hy' with rfl | rfl
          · exact .inl (by simpa using hy)
          · exact .inr (by simpa using hy)
        · simp [Code.or, ex] at h
      · rintro (h | h)
        · exact ⟨_, .inr (.inl ⟨φ, ψ, by simp, .inl rfl⟩), by simpa using h⟩
        · exact ⟨_, .inr (.inl ⟨φ, ψ, by simp, .inr rfl⟩), by simpa using h⟩
    rw [h₁]
    simp [hφ, hψ]
  · -- the quantifier
    refine (and_iff_right hφ).trans
      ((hcomp hφ (.inr (.inr ⟨i, φ, rfl⟩))).trans ?_)
    constructor
    · rintro ⟨y, ⟨χ, h, -⟩ | ⟨χ, χ', h, -⟩ | ⟨j, χ, a, h, rfl⟩, hy⟩
      · simp [Code.neg, ex] at h
      · simp [Code.or, ex] at h
      · obtain ⟨rfl, rfl⟩ : i = j ∧ φ = χ := by simpa [ex] using h
        exact ⟨a, hφ.of_ex a, by simpa using hy⟩
    · rintro ⟨a, -, h⟩
      exact ⟨_, .inr (.inr ⟨i, φ, a, by simp, rfl⟩), by simpa using h⟩

end P0029
