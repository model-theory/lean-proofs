module

public import Formalized.P0010.Setup.Basic
public import Mathlib.Algebra.QuadraticAlgebra.Basic
import Formalized.Common.ElementaryDefinable
import Formalized.Common.ElementaryTransfer
import Formalized.Common.FieldExtension
import Formalized.P0010.General.DefinableField.Iso
import Formalized.P0010.General.DefinableField.Points
import Formalized.P0010.Setup.Coordinates

/-!
# The definable isomorphism over the small field

Let `R` be an o-minimal expansion of an ordered field, and let `F` be a strongly minimal structure
that is interpreted in `R` and that is a field with definable operations in which every element is
a square. We show that `F` is isomorphic to `R[i]`, by an isomorphism that is definable in `R`
(`P0010.Extension.exists_ringEquiv`).

Let `K` be a saturated elementary extension of `R` and let `F₁` be the elementary extension of `F`
that is given by the same formulas in `K`, as in `P0010.Extension`. Then `F₁` is a field as well. By
`P0010.FieldPoints.exists_ringEquiv` there is an isomorphism of `F₁` to `K[i]` that is definable in
`K`, with some parameters. That a relation with a given parameter is an isomorphism of `F₁` to
`K[i]` is a condition on the parameter that is definable without parameters. Since `K` is an
elementary extension of `R`, this condition is satisfied by a parameter in `R`. The relation with
this parameter gives an isomorphism of `F` to `R[i]`.
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language Trichotomy

universe u v u' v' w w'

namespace P0010

/-- Suppose that every `x` in the field `F` is in the relation `ρ` with some pair from `R`, that
every pair from `R` is in this relation with some `x`, and that the relation is compatible with the
equality, the addition and the multiplication of `F` and of `R[i]`, where the pair `a` stands for
`a 0 + a 1 i`. Then `ρ` is the graph of an isomorphism of `F` to `R[i]`. -/
private theorem exists_ringEquiv_of_rel {F : Type*} [Field F] {R : Type*} [Field R]
    {ρ : F → (Fin 2 → R) → Prop} (h₁ : ∀ x, ∃ a, ρ x a) (h₂ : ∀ a, ∃ x, ρ x a)
    (h₃ : ∀ x y a b, ρ x a → ρ y b → (x = y ↔ a = b) ∧ ρ (x + y) ![a 0 + b 0, a 1 + b 1] ∧
      ρ (x * y) ![a 0 * b 0 - a 1 * b 1, a 0 * b 1 + a 1 * b 0]) :
    ∃ θ : F ≃+* QuadraticAlgebra R (-1) 0, ∀ x a, ρ x a ↔ θ x = ⟨a 0, a 1⟩ := by
  choose f hf using h₁
  have hval (x : F) (a : Fin 2 → R) : ρ x a ↔ f x = a :=
    ⟨fun h => ((h₃ x x _ _ (hf x) h).1.1 rfl), fun h => h ▸ hf x⟩
  have hext (a b : Fin 2 → R) :
      (⟨a 0, a 1⟩ : QuadraticAlgebra R (-1) 0) = ⟨b 0, b 1⟩ ↔ a = b := by
    rw [QuadraticAlgebra.ext_iff, funext_iff, Fin.forall_fin_two]
  let φ : F → QuadraticAlgebra R (-1) 0 := fun x => ⟨f x 0, f x 1⟩
  have hφ (x : F) (a : Fin 2 → R) : ρ x a ↔ φ x = ⟨a 0, a 1⟩ := (hval x a).trans (hext _ _).symm
  have hadd (x y : F) : φ (x + y) = φ x + φ y := by
    rw [(hφ _ _).1 (h₃ x y _ _ (hf x) (hf y)).2.1]
    ext <;> simp [φ]
  have hmul (x y : F) : φ (x * y) = φ x * φ y := by
    rw [(hφ _ _).1 (h₃ x y _ _ (hf x) (hf y)).2.2]
    ext <;> simp [φ, sub_eq_add_neg]
  have hinj : Function.Injective φ := fun x y h =>
    (h₃ x y _ _ (hf x) (hf y)).1.2 ((hext _ _).1 h)
  have hsurj : Function.Surjective φ := fun z => by
    obtain ⟨x, hx⟩ := h₂ ![z.re, z.im]
    exact ⟨x, ((hφ x _).1 hx).trans rfl⟩
  exact ⟨{ Equiv.ofBijective φ ⟨hinj, hsurj⟩ with map_add' := hadd, map_mul' := hmul }, hφ⟩

variable {L : Language.{u, v}} {R : Type w} [Field R] [L.Structure R] {Λ : Language.{u', v'}}
  {F : Type w'} [Field F] [Λ.Structure F]

/-- **The isomorphism over `R`.** Let `F` be a field with definable operations in which every
element is a square, and suppose that `F` is interpreted in `R` and has an extension as in
`P0010.Extension`. Then there is an isomorphism of `F` to `R[i]` that is definable in `R`. -/
theorem Extension.exists_ringEquiv {I : InducedReduct L R Λ F} (X : Extension I)
    (hadd : Λ.DefinableOver (univ : Set F) fun v : Fin 2 → F => v 0 + v 1)
    (hmul : Λ.DefinableOver (univ : Set F) fun v : Fin 2 → F => v 0 * v 1)
    (hsq : ∀ x : F, ∃ y, y * y = x) :
    ∃ θ : F ≃+* QuadraticAlgebra R (-1) 0, L.IsDefinableSetOver (univ : Set R)
      {z : Fin I.n ⊕ Fin 2 → R | z ∘ Sum.inl ∈ I.carrier ∧
        θ (I.proj (z ∘ Sum.inl)) = ⟨z (.inr 0), z (.inr 1)⟩} := by
  classical
  -- the extension of `F` is a field
  have hop {op : F → F → F} (h : Λ.DefinableOver (univ : Set F) fun v : Fin 2 → F =>
      op (v 0) (v 1)) : X.L₂.DefinableOver (∅ : Set F) fun v : Fin 2 → F => op (v 0) (v 1) := by
    have h₁ : X.L₂.IsDefinableSetOver (∅ : Set F) {w : Fin 3 → F | op (w 0) (w 1) = w 2} := by
      refine isDefinableSetOver_iff_definable.2 ((X.definable_iff' _).2
        (isDefinableSetOver_iff_definable.1 (.eq ?_ (.apply 2))))
      exact h.comp (g := fun w : Fin 3 → F => ![w 0, w 1]) (by fun_prop)
    exact .of_graph (DefinableOver.comp h₁
      (g := fun p : (Fin 2 → F) × F => ![p.1 0, p.1 1, p.2]) (by fun_prop))
  have : DefinableField X.L₂ F := ⟨definableOver_iff_definableFun.1 (hop hadd),
    definableOver_iff_definableFun.1 (hop hmul)⟩
  obtain ⟨_, _, hjadd, hjmul⟩ := X.jM.exists_field
  obtain ⟨d, BP, emb₀, h₁, h₂, h₃⟩ := X.exists_bigPair
  obtain ⟨P, hP⟩ := BP.exists_fieldPoints
  have hsq' : ∀ x : X.M₁, ∃ y, y * y = x := X.jM.forall_of_forall (P := fun x => ∃ y, y * y = x)
    (by fun_prop) fun a => by
      obtain ⟨b, rfl⟩ := hsq a
      exact ⟨X.jM b, (hjmul b b).symm⟩
  obtain ⟨θ, hθ⟩ := P.exists_ringEquiv X.big hsq'
  -- the isomorphism is a member of a family with parameters
  have hT : X.L₁.IsDefinableSetOver (univ : Set X.K) {w : Fin d ⊕ Fin 2 → X.K |
      ∃ x, P.emb x = w ∘ Sum.inl ∧ θ x = ⟨w (.inr 0), w (.inr 1)⟩} :=
    DefinableOver.comp hθ (g := fun w : Fin d ⊕ Fin 2 → X.K =>
      (w ∘ Sum.inl, (w (.inr 0), w (.inr 1)))) (by fun_prop)
  obtain ⟨t, e, H, -, hH, hHe⟩ := hT.exists_family
  have hmem (x : X.M₁) (a : Fin 2 → X.K) :
      Sum.elim (P.emb x) a ∈ H e ↔ θ x = ⟨a 0, a 1⟩ := by
    rw [hHe]
    exact ⟨fun ⟨y, hy, h⟩ => P.injective hy ▸ h, fun h => ⟨x, rfl, h⟩⟩
  -- the condition on the parameter
  let W : Set (Fin t → X.K) := {c |
    (∀ p : Fin d → X.K, p ∈ range P.emb → ∃ a : Fin 2 → X.K, Sum.elim p a ∈ H c) ∧
    (∀ a : Fin 2 → X.K, ∃ p : Fin d → X.K, p ∈ range P.emb ∧ Sum.elim p a ∈ H c) ∧
    ∀ (p q : Fin d → X.K) (a b : Fin 2 → X.K), p ∈ range P.emb → q ∈ range P.emb →
      Sum.elim p a ∈ H c → Sum.elim q b ∈ H c → (p = q ↔ a = b) ∧
        Sum.elim (P.add (p, q)) ![a 0 + b 0, a 1 + b 1] ∈ H c ∧
        Sum.elim (P.mul (p, q)) ![a 0 * b 0 - a 1 * b 1, a 0 * b 1 + a 1 * b 0] ∈ H c}
  have hW : X.L₁.IsDefinableSetOver (∅ : Set X.K) W := by
    have h₄ := P.definable_range
    have h₅ := P.definable_add
    have h₆ := P.definable_mul
    change X.L₁.DefinableOver (∅ : Set X.K) fun c => _
    fun_prop
  have hW' : e ∈ W := by
    refine ⟨?_, fun a => ?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨![(θ x).re, (θ x).im], (hmem x _).2 rfl⟩
    · obtain ⟨x, hx⟩ := θ.surjective ⟨a 0, a 1⟩
      exact ⟨P.emb x, ⟨x, rfl⟩, (hmem x a).2 hx⟩
    · rintro _ _ a b ⟨x, rfl⟩ ⟨y, rfl⟩ ha hb
      rw [hmem] at ha hb
      refine ⟨?_, ?_, ?_⟩
      · rw [P.injective.eq_iff, ← θ.injective.eq_iff, ha, hb, QuadraticAlgebra.ext_iff,
          funext_iff, Fin.forall_fin_two]
      · rw [P.add_emb, hmem, map_add, ha, hb]
        ext <;> simp
      · rw [P.mul_emb, hmem, map_mul, ha, hb]
        ext <;> simp [sub_eq_add_neg]
  -- so there is such a parameter in `R`
  obtain ⟨c, hc₁, hc₂, hc₃⟩ := X.j.exists_comp_mem (hW.mono (empty_subset _)) ⟨e, hW'⟩
  have hj (a : R) : X.j a ∈ X.L₁.dcl X.K (range X.j) :=
    (X.L₁.dcl X.K).le_closure _ (mem_range_self a)
  have hHc : X.L₁.IsDefinableSetOver (range X.j) (H (X.j ∘ c)) :=
    (hH.mono (empty_subset _)).isDefinableSetOver (.const_tuple fun i => hj (c i))
  have hemb (x : F) : P.emb (X.jM x) = X.j ∘ emb₀ x := by
    rw [hP]
    exact funext (h₁ x)
  let ρ : F → (Fin 2 → R) → Prop := fun x a =>
    X.j ∘ Sum.elim (emb₀ x) a ∈ H (X.j ∘ c)
  have hρ (x : F) (a : Fin 2 → R) :
      ρ x a ↔ Sum.elim (P.emb (X.jM x)) (X.j ∘ a) ∈ H (X.j ∘ c) := by
    rw [hemb, ← Sum.comp_elim]
  obtain ⟨θ₀, hθ₀⟩ : ∃ θ₀ : F ≃+* QuadraticAlgebra R (-1) 0, ∀ x a,
      ρ x a ↔ θ₀ x = ⟨a 0, a 1⟩ := by
    refine exists_ringEquiv_of_rel (fun x => ?_) (fun a => ?_) fun x y a b ha hb => ?_
    · obtain ⟨a, ha⟩ := X.j.exists_comp_mem (α := Fin 2)
        (S := {a | Sum.elim (P.emb (X.jM x)) a ∈ H (X.j ∘ c)})
        (DefinableOver.comp hHc (g := fun a : Fin 2 → X.K => Sum.elim (P.emb (X.jM x)) a) (by
          refine .pi (Sum.rec (fun i => .const ?_) fun i => .apply i)
          change P.emb (X.jM x) i ∈ _
          rw [hemb]
          exact hj _)) (hc₁ _ ⟨X.jM x, rfl⟩)
      exact ⟨a, (hρ x a).2 ha⟩
    · obtain ⟨y, ⟨x₁, hx₁⟩, hy⟩ := X.j.exists_comp_mem (α := Fin d)
        (S := {p | p ∈ range P.emb ∧ Sum.elim p (X.j ∘ a) ∈ H (X.j ∘ c)})
        (.and (P.definable_range.mono (empty_subset _))
          (DefinableOver.comp hHc (g := fun p : Fin d → X.K => Sum.elim p (X.j ∘ a))
            (.pi (Sum.rec (fun i => .apply i) fun i => .const (hj (a i)))))) (hc₂ (X.j ∘ a))
      obtain ⟨x, hx⟩ := h₂ y ⟨x₁, by rw [← hP]; exact hx₁⟩
      refine ⟨x, (hρ x a).2 ?_⟩
      rw [hemb, hx]
      exact hy
    · obtain ⟨h₄, h₅, h₆⟩ := hc₃ _ _ _ _ ⟨X.jM x, rfl⟩ ⟨X.jM y, rfl⟩ ((hρ x a).1 ha)
        ((hρ y b).1 hb)
      refine ⟨?_, (hρ _ _).2 ?_, (hρ _ _).2 ?_⟩
      · rw [← X.jM.injective.eq_iff, ← P.injective.eq_iff, h₄]
        exact (X.j.injective.comp_left).eq_iff
      · rw [P.add_emb, ← hjadd] at h₅
        refine (congrArg (fun a' => Sum.elim (P.emb (X.jM (x + y))) a' ∈ H (X.j ∘ c)) ?_).mp h₅
        ext i
        fin_cases i <;> exact (X.j_add _ _).symm
      · rw [P.mul_emb, ← hjmul] at h₆
        have hjsub (r s : R) : X.j (r - s) = X.j r - X.j s := by
          rw [eq_sub_iff_add_eq, ← X.j_add, sub_add_cancel]
        refine (congrArg (fun a' => Sum.elim (P.emb (X.jM (x * y))) a' ∈ H (X.j ∘ c)) ?_).mp h₆
        ext i
        fin_cases i
        · simp [hjsub, X.j_mul]
        · simp [X.j_add, X.j_mul]
  refine ⟨θ₀, ?_⟩
  -- the isomorphism is definable
  have h₄ : L.IsDefinableSetOver (univ : Set R) {w : Fin d ⊕ Fin 2 → R |
      X.j ∘ w ∈ H (X.j ∘ c)} := by
    refine isDefinableSetOver_iff_definable.2 ((definable_univ_iff (fun S => X.definable_iff S)
      _).1 (isDefinableSetOver_iff_definable.1 ?_))
    exact X.j.isDefinableSetOver_comp (A := univ) (by rwa [image_univ])
  have h₅ : L.DefinableOver (univ : Set R) fun z : Fin I.n ⊕ Fin 2 → R => ∃ y : Fin d → R,
      (z ∘ Sum.inl ∈ I.carrier ∧ emb₀ (I.proj (z ∘ Sum.inl)) = y) ∧
        Sum.elim y (z ∘ Sum.inr) ∈ {w : Fin d ⊕ Fin 2 → R | X.j ∘ w ∈ H (X.j ∘ c)} := by
    refine .exists_tuple (.and ?_ ?_)
    · exact DefinableOver.comp (isDefinableSetOver_iff_definable.2 h₃)
        (g := fun p : (Fin I.n ⊕ Fin 2 → R) × (Fin d → R) => Sum.elim (p.1 ∘ Sum.inl) p.2)
        (by fun_prop)
    · exact DefinableOver.comp h₄
        (g := fun p : (Fin I.n ⊕ Fin 2 → R) × (Fin d → R) => Sum.elim p.2 (p.1 ∘ Sum.inr))
        (by fun_prop)
  refine (congrArg (L.DefinableOver (univ : Set R)) (funext fun z => propext ?_)).mp h₅
  constructor
  · rintro ⟨_, ⟨h₆, rfl⟩, h₇⟩
    exact ⟨h₆, (hθ₀ _ (z ∘ Sum.inr)).1 h₇⟩
  · rintro ⟨h₆, h₇⟩
    exact ⟨_, ⟨h₆, rfl⟩, (hθ₀ _ (z ∘ Sum.inr)).2 h₇⟩

end P0010
