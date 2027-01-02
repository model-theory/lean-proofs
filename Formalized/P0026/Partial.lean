module

public import Formalized.Common.PeanoInduction
public import Formalized.P0026.Frame
public import Formalized.P0026.Iso

/-!
# P0026: the partial truth class for the sentences with few constants

Let `M` be a countable recursively saturated model of `𝗣𝗔`. There are a model `N` whose complete
diagram `T` is definable in `M`, and an isomorphism `f` from `M` to `N`. The function `f` need not
be definable. The elements of `N` have names `^&u` with `u : M`; let `^&(c a)` be the name of
`f a`.

A sentence `x` of `Lr` with constants from `M` is translated into a sentence of `ℒₒᵣ` about `N`:
the graphs of addition and multiplication are expressed by equations (see `Ren.lean`), and the
constant `^&a` is replaced by the name `^&(c a)`. The translation exists in `M` only if the
restriction of `c` to the constants of `x` is coded by an element `g` of `M`. The sentences with
this property form the domain of the partial truth class, and `x` is true if its translation
`ren g x` belongs to `T`. This corresponds to the truth class `T_f` with domain `D_f` in Section 6
of the paper that is named in `Formalized.P0026`.

The domain contains all sentences with few constants, and the partial truth class is correct for all
disjunctions in its domain, also for those of nonstandard length. The reason is that the disjuncts
of `δ` contain no other constants than `δ`, so that one `g` can be used for all of them. Then we use
induction in `M`, which is possible because `T` is definable.

* `IsDiagram T c`: the properties of `T` and `c` that are used.
* `isDiagram_completion`: they hold for the model that is constructed in `Iso.lean`.
* `truthMarks T c`: the domain, the partial truth class and a cut of `M`.
* `markAxioms_truthMarks`: these three sets have the properties that are needed in the next step of
  the proof.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0026

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-! ## The diagram of a model that is definable in `M` and isomorphic to `M` -/

/-- The set `T` is definable in `M`, and its elements which are sentences of `ℒₒᵣ` with constants,
in the sense of `M`, form the complete diagram of a model. The elements of this model have the
names `^&(c a)` with `a : M`, and the function that takes `a` to the element with the name
`^&(c a)` is an isomorphism from `M` to this model. The function `c` need not be definable. -/
structure IsDiagram (T : Set M) (c : M → M) : Prop where
  definable : ℒₒᵣ-predicate fun x ↦ x ∈ T
  neg_iff {σ : M} : IsFormula ℒₒᵣ σ → (neg ℒₒᵣ σ ∈ T ↔ σ ∉ T)
  or_iff {σ τ : M} : IsFormula ℒₒᵣ σ → IsFormula ℒₒᵣ τ → (σ ^⋎ τ ∈ T ↔ σ ∈ T ∨ τ ∈ T)
  exs_iff {φ : M} : IsSemiformula ℒₒᵣ 1 φ →
    (^∃ φ ∈ T ↔ ∃ a, substs1 ℒₒᵣ (^&(c a)) φ ∈ T)
  falsum_not_mem : (^⊥ : M) ∉ T
  eq_iff (a b : M) : (^&(c a) ^= ^&(c b)) ∈ T ↔ a = b
  add_iff (a b d : M) : (^&(c a) ^+ ^&(c b) ^= ^&(c d)) ∈ T ↔ a + b = d
  mul_iff (a b d : M) : (^&(c a) ^* ^&(c b) ^= ^&(c d)) ∈ T ↔ a * b = d

section

variable {C : Completion 𝗣𝗔⁻ M}

/-- Constants that are equal according to the completion can be replaced by each other. -/
private lemma mem_substs1_of_equal {u v φ : M} (h : C.Equal u v) (hφ : IsSemiformula ℒₒᵣ 1 φ)
    (hu : substs1 ℒₒᵣ (^&u) φ ∈ C) : substs1 ℒₒᵣ (^&v) φ ∈ C := by
  have h₁ := C.mem_modus_ponens h <| C.mem_of_tprovable <|
    replace 𝗣𝗔⁻ (⟨φ, by simpa using hφ⟩ : Bootstrapping.Semiformula M ℒₒᵣ 1)
      (Bootstrapping.Semiterm.fvar u) (Bootstrapping.Semiterm.fvar v)
  simpa [substs1] using C.mem_modus_ponens (by simpa [substs1] using hu) h₁

/-- If `M` is isomorphic to the model of a completion, then the completion is a diagram: the name of
`a` is the representative that corresponds to `a`. -/
theorem isDiagram_completion (f : M ≃ₛ[ℒₒᵣ] C.Model) :
    IsDiagram {x | x ∈ C} fun a ↦ (f a).val where
  definable := definable_of_hierarchy C.definable
  neg_iff h := C.mem_neg_iff h
  or_iff {σ τ} hσ hτ :=
    C.mem_or_iff (φ := ⟨σ, by simpa using hσ⟩) (ψ := ⟨τ, by simpa using hτ⟩)
  exs_iff {φ} hφ := by
    refine (C.mem_exs_iff (φ := ⟨φ, by simpa using hφ⟩)).trans ⟨?_, ?_⟩
    · rintro ⟨u, hu⟩
      obtain ⟨x, hx⟩ := Completion.Model.exists_equal C u
      obtain ⟨a, rfl⟩ := f.toFun_bij.2 x
      exact ⟨a, mem_substs1_of_equal hx.symm hφ (by simpa [substs1] using hu)⟩
    · rintro ⟨a, ha⟩
      exact ⟨(f a).val, by simpa [substs1] using ha⟩
  falsum_not_mem := C.not_mem_falsum
  eq_iff a b := by
    refine (Completion.Equal.iff_eq (f a).isRepresentative (f b).isRepresentative).trans ?_
    rw [← Completion.Model.ext_iff]
    exact f.toFun_inj.eq_iff
  add_iff a b d := by
    have h := Completion.Model.truth (C := C) (“x y z. x + y = z” : Semisentence ℒₒᵣ 3)
      (e := ![f a, f b, f d]) (u := fun i ↦ (![f a, f b, f d] i).val)
      fun i ↦ Completion.Equal.refl C _
    have hf : f (a + b) = f a + f b := by simp
    rw [← f.toFun_inj.eq_iff]
    simp at h
    exact h.symm.trans (by rw [← hf]; rfl)
  mul_iff a b d := by
    have h := Completion.Model.truth (C := C) (“x y z. x * y = z” : Semisentence ℒₒᵣ 3)
      (e := ![f a, f b, f d]) (u := fun i ↦ (![f a, f b, f d] i).val)
      fun i ↦ Completion.Equal.refl C _
    have hf : f (a * b) = f a * f b := by simp
    rw [← f.toFun_inj.eq_iff]
    simp at h
    exact h.symm.trans (by rw [← hf]; rfl)

end

/-! ## The partial truth class -/

variable {T : Set M} {c : M → M} {g x y : M}

/-- The vector `g` has the entry `c a` at the place `a`, for every constant `^&a` that occurs in
`x`. -/
def Names (c : M → M) (g x : M) : Prop := ∀ a, a ∈ freeVariables Lr x → g.[a] = c a

/-- Three subsets of `M`. The first one is the domain of the partial truth class: the sentences `x`
such that the restriction of `c` to the constants of `x` is coded in `M`. The second one is the
partial truth class: the sentences `x` in the domain whose translation belongs to `T`. The third
one is the cut of all `n` such that the restriction of `c` to the entries of `v` is coded in `M`
for every vector `v` of length at most `n`. -/
def truthMarks (T : Set M) (c : M → M) : Fin 3 → M → Prop :=
  ![fun x ↦ IsFormula Lr x ∧ ∃ g, Names c g x,
    fun x ↦ IsFormula Lr x ∧ ∃ g, Names c g x ∧ ren g x ∈ T,
    fun n ↦ ∀ v, len v ≤ n → ∃ g, ∀ i < len v, g.[v.[i]] = c v.[i]]

/-! ### Changing a vector at one place -/

/-- A coded vector can be changed at one place. -/
private lemma exists_update (g a y : M) : ∃ g' : M, g'.[a] = y ∧ ∀ b, b ≠ a → g'.[b] = g.[b] := by
  obtain ⟨g', hl, hg'⟩ := sigmaOne_skolem_vec (l := max (len g) (a + 1))
    (R := fun b z ↦ (b = a → z = y) ∧ (b ≠ a → z = g.[b])) (by definability) fun b _ ↦ by
      by_cases hb : b = a
      · exact ⟨y, by simp [hb]⟩
      · exact ⟨g.[b], by simp [hb]⟩
  refine ⟨g', (hg' a (by simp)).1 rfl, fun b hb ↦ ?_⟩
  rcases lt_or_ge b (max (len g) (a + 1)) with h | h
  · exact (hg' b h).2 hb
  · rw [nth_lt_len (by rw [hl]; exact h), nth_lt_len ((le_max_left _ _).trans h)]

/-- The name of one more constant can be added. -/
lemma Names.exists_insert (hg : Names c g x) (a : M) :
    ∃ g', ∀ b, b = a ∨ b ∈ freeVariables Lr x → g'.[b] = c b := by
  obtain ⟨g', ha, h⟩ := exists_update g a (c a)
  refine ⟨g', fun b hb ↦ ?_⟩
  by_cases hba : b = a
  · rw [hba, ha]
  · rw [h b hba, hg b (hb.resolve_left hba)]

/-- Whether a sentence belongs to the partial truth class does not depend on the vector `g`. -/
lemma truthMarks_one_iff (hx : IsFormula Lr x) (hg : Names c g x) :
    truthMarks T c 1 x ↔ ren g x ∈ T := by
  constructor
  · rintro ⟨-, g', hg', h⟩
    rwa [ren_congr hx.isUFormula fun a ha ↦ (hg a ha).trans (hg' a ha).symm]
  · exact fun h ↦ ⟨hx, g, hg, h⟩

/-- At most one constant occurs in an immediate subsentence of `x` but not in `x`. -/
lemma mem_freeVariables_of_sub (hx : IsFormula Lr x) (h : Sub x y) :
    ∃ a, ∀ b, b ∈ freeVariables Lr y → b = a ∨ b ∈ freeVariables Lr x := by
  rcases h with ⟨q, rfl | rfl | rfl | rfl⟩ | ⟨q, a, rfl | rfl, rfl⟩
  · obtain ⟨hy, hq⟩ := IsSemiformula.and.mp hx
    exact ⟨0, fun b hb ↦ .inr (by simp [hy.isUFormula, hq.isUFormula, hb])⟩
  · obtain ⟨hq, hy⟩ := IsSemiformula.and.mp hx
    exact ⟨0, fun b hb ↦ .inr (by simp [hy.isUFormula, hq.isUFormula, hb])⟩
  · obtain ⟨hy, hq⟩ := IsSemiformula.or.mp hx
    exact ⟨0, fun b hb ↦ .inr (by simp [hy.isUFormula, hq.isUFormula, hb])⟩
  · obtain ⟨hq, hy⟩ := IsSemiformula.or.mp hx
    exact ⟨0, fun b hb ↦ .inr (by simp [hy.isUFormula, hq.isUFormula, hb])⟩
  · have hq : IsSemiformula Lr 1 q := by simpa using IsSemiformula.all.mp hx
    refine ⟨a, fun b hb ↦ ?_⟩
    rw [freeVariables_all hq.isUFormula]
    exact mem_freeVariables_substs1 hq hb
  · have hq : IsSemiformula Lr 1 q := by simpa using IsSemiformula.exs.mp hx
    refine ⟨a, fun b hb ↦ ?_⟩
    rw [freeVariables_exs hq.isUFormula]
    exact mem_freeVariables_substs1 hq hb

/-- The sentence `q(a)` is true if and only if the name of `a` satisfies the translation of `q`. -/
lemma truthMarks_one_substs1 {a q : M} (hq : IsSemiformula Lr 1 q) (hg : Names c g q) :
    truthMarks T c 1 (substs1 Lr (^&a) q) ↔ substs1 ℒₒᵣ (^&(c a)) (ren g q) ∈ T := by
  obtain ⟨g', hg'⟩ := hg.exists_insert a
  rw [truthMarks_one_iff (IsSemiformula.substs1 (by simp) hq)
    fun b hb ↦ hg' b (mem_freeVariables_substs1 hq hb), ren_substs1 hq, hg' a (.inl rfl),
    ren_congr hq.isUFormula fun b hb ↦ (hg b hb).trans (hg' b (.inr hb)).symm]

/-! ### Disjunctions -/

/-- The statement that is proved by induction on `ε` in `ren_disjunction`. -/
private def DisjunctionClaim (T : Set M) (g d ε : M) : Prop :=
  ∀ S', ⟪S', ε⟫ ∈ d → IsFormula Lr ε →
    (∀ σ ∈ S', IsFormula Lr σ ∧ ∀ a ∈ freeVariables Lr σ, a ∈ freeVariables Lr ε) ∧
      (ren g ε ∈ T ↔ ∃ σ, σ ∈ S' ∧ ren g σ ∈ T)

private lemma definable_disjunctionClaim (hT : ℒₒᵣ-predicate fun x ↦ x ∈ T) (g d : M) :
    ℒₒᵣ-predicate (DisjunctionClaim T g d) := by
  have h₁ : ℒₒᵣ-relation fun S' ε : M ↦ ⟪S', ε⟫ ∈ d :=
    definable_of_hierarchy (ℌ := 𝚺ᴬ₁) (by definability)
  have h₂ : ℒₒᵣ-predicate fun ε : M ↦ IsFormula Lr ε :=
    definable_of_hierarchy (ℌ := 𝚺ᴬ₁) (by definability)
  have h₃ : ℒₒᵣ-relation fun S' ε : M ↦ ∀ σ ∈ S', IsFormula Lr σ ∧
      ∀ a ∈ freeVariables Lr σ, a ∈ freeVariables Lr ε :=
    definable_of_hierarchy (ℌ := 𝚷ᴬ₁) (by definability)
  have h₄ : ℒₒᵣ-predicate fun ε : M ↦ ren g ε ∈ T :=
    isInductiveFamily_definable.comp (definable_of_hierarchy (ℌ := 𝚺ᴬ₁) (by definability)) hT
  have h₅ : ℒₒᵣ-relation fun σ S' : M ↦ σ ∈ S' :=
    definable_of_hierarchy (ℌ := 𝚺ᴬ₁) (by definability)
  apply Language.Definable.all
  exact h₁.imp ((h₂.retraction ![1]).imp (h₃.and ((h₄.retraction ![1]).biconditional
    (Language.Definable.exs ((h₅.retraction ![0, 1]).and (h₄.retraction ![0]))))))

/-- The disjuncts of a sentence are sentences, no other constants occur in them, and the translation
of the disjunction belongs to `T` if and only if the translation of one of the disjuncts does. The
proof is by induction in `M` along the construction of the disjunction. This is possible because `T`
is definable and the same vector `g` is used for all sentences. -/
theorem ren_disjunction (hT : IsDiagram T c) (g : M) {S δ : M} (h : IsDisjunctionOf S δ)
    (hδ : IsFormula Lr δ) :
    (∀ σ ∈ S, IsFormula Lr σ ∧ ∀ a ∈ freeVariables Lr σ, a ∈ freeVariables Lr δ) ∧
      (ren g δ ∈ T ↔ ∃ σ, σ ∈ S ∧ ren g σ ∈ T) := by
  obtain ⟨d, hd, h⟩ := h
  suffices H : ∀ ε, DisjunctionClaim T g d ε from H δ S hd hδ
  refine isInductiveFamily_definable.strong_induction
    (definable_disjunctionClaim hT.definable g d) fun ε ih S' hS' hε ↦ ?_
  rcases h S' ε hS' with rfl | ⟨S₁, ε₁, S₂, ε₂, h₁, h₂, rfl, rfl⟩
  · simp [hε]
  · obtain ⟨hε₁, hε₂⟩ := IsSemiformula.or.mp hε
    obtain ⟨hf₁, ht₁⟩ := ih ε₁ (by simp) S₁ h₁ hε₁
    obtain ⟨hf₂, ht₂⟩ := ih ε₂ (by simp) S₂ h₂ hε₂
    constructor
    · intro σ hσ
      rw [freeVariables_or hε₁.isUFormula hε₂.isUFormula]
      rcases mem_cup_iff.mp hσ with hσ | hσ
      · exact ⟨(hf₁ σ hσ).1, fun a ha ↦ by simp [(hf₁ σ hσ).2 a ha]⟩
      · exact ⟨(hf₂ σ hσ).1, fun a ha ↦ by simp [(hf₂ σ hσ).2 a ha]⟩
    · rw [ren_or hε₁.isUFormula hε₂.isUFormula,
        hT.or_iff (isSemiformula_ren hε₁) (isSemiformula_ren hε₂), ht₁, ht₂]
      simp only [mem_cup_iff, or_and_right, exists_or]

/-! ### Atomic sentences -/

private lemma Names.eq_const {k R v a i : M} (hR : Lr.IsRel k R) (hv : IsUTermVec Lr k v)
    (hg : Names c g (^rel k R v) ∨ Names c g (^nrel k R v)) (hi : i < k) (h : v.[i] = ^&a) :
    g.[a] = c a := by
  rw [Names, Names, freeVariables_rel hR hv, freeVariables_nrel hR hv, or_self] at hg
  exact hg a ((mem_listUnion_termFreeVariablesVec hv).mpr ⟨i, hi, by simp [h]⟩)

/-- A false atomic sentence and the negation of a true one do not belong to the partial truth
class. -/
lemma not_truthMarks_one_of_falseAtom (hT : IsDiagram T c) (h : FalseAtom x) :
    ¬truthMarks T c 1 x := by
  rintro ⟨-, g, hg, hx⟩
  have hne {s t : M} (hs : IsSemiterm ℒₒᵣ 0 s) (ht : IsSemiterm ℒₒᵣ 0 t) :
      (s ^≠ t) ∈ T ↔ (s ^= t) ∉ T := by
    rw [← neg_eq hs.isUTerm ht.isUTerm, hT.neg_iff (by simp [qqEQ, hs, ht])]
  have h₂ {R a b : M} (hR : Lr.IsRel 2 R)
      (hg : Names c g (^rel 2 R ?[^&a, ^&b]) ∨ Names c g (^nrel 2 R ?[^&a, ^&b])) :
      g.[a] = c a ∧ g.[b] = c b :=
    ⟨Names.eq_const hR (by simp) hg (i := 0) (by simp) (by simp),
      Names.eq_const hR (by simp) hg (i := 1) (by simp) (by simp)⟩
  have h₃ {R a b d : M} (hR : Lr.IsRel 3 R)
      (hg : Names c g (^rel 3 R ?[^&a, ^&b, ^&d]) ∨ Names c g (^nrel 3 R ?[^&a, ^&b, ^&d])) :
      g.[a] = c a ∧ g.[b] = c b ∧ g.[d] = c d :=
    ⟨Names.eq_const hR isUTermVec_const hg (i := 0) (by simp) (by simp),
      Names.eq_const hR isUTermVec_const hg (i := 1) (by simp) (by simp),
      Names.eq_const hR isUTermVec_const hg (i := 2) (by norm_num) (by simp)⟩
  rcases h with ⟨a, b, hab, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, d, hab, rfl⟩ | ⟨a, b, rfl⟩ |
    ⟨a, b, d, hab, rfl⟩ | ⟨a, b, rfl⟩
  · obtain ⟨ha, hb⟩ := h₂ isRel_Lr_eq (.inl hg)
    rw [ren_const_eq, ha, hb, hT.eq_iff] at hx
    exact hab hx
  · obtain ⟨ha, -⟩ := h₂ isRel_Lr_eq (.inr hg)
    rw [ren_const_neq, ha, hne (by simp) (by simp), hT.eq_iff] at hx
    exact hx rfl
  · obtain ⟨ha, hb, hd⟩ := h₃ isRel_Lr_add (.inl hg)
    rw [ren_const_add, ha, hb, hd, hT.add_iff] at hx
    exact hab hx
  · obtain ⟨ha, hb, hd⟩ := h₃ isRel_Lr_add (.inr hg)
    rw [ren_const_nadd, ha, hb, hd, hne (by simp [qqAdd]) (by simp), hT.add_iff] at hx
    exact hx rfl
  · obtain ⟨ha, hb, hd⟩ := h₃ isRel_Lr_mul (.inl hg)
    rw [ren_const_mul, ha, hb, hd, hT.mul_iff] at hx
    exact hab hx
  · obtain ⟨ha, hb, hd⟩ := h₃ isRel_Lr_mul (.inr hg)
    rw [ren_const_nmul, ha, hb, hd, hne (by simp [qqMul]) (by simp), hT.mul_iff] at hx
    exact hx rfl

/-! ### The main theorems -/

/-- The partial truth class satisfies Tarski's clauses for the sentences in its domain, the domain
contains the sentences whose constants are entries of a vector with length in the cut, and the
partial truth class is correct for all disjunctions in the domain. -/
theorem markAxioms_truthMarks (hT : IsDiagram T c) : MarkAxioms (truthMarks T c) where
  sent h := h.1
  dom_neg {x} h := by
    obtain ⟨hx, g, hg⟩ := h
    exact ⟨hx.neg, g, by rwa [Names, freeVariables_neg hx.isUFormula]⟩
  dom_sub {x y} h hxy := by
    obtain ⟨hx, g, hg⟩ := h
    obtain ⟨a, ha⟩ := mem_freeVariables_of_sub hx hxy
    obtain ⟨g', hg'⟩ := hg.exists_insert a
    exact ⟨isFormula_of_sub hx hxy, g', fun b hb ↦ hg' b (ha b hb)⟩
  tr_neg {x} h := by
    obtain ⟨hx, g, hg⟩ := h
    have hg' : Names c g (neg Lr x) := by rwa [Names, freeVariables_neg hx.isUFormula]
    rw [truthMarks_one_iff hx hg, truthMarks_one_iff hx.neg hg', ren_neg hx.isUFormula,
      hT.neg_iff (isSemiformula_ren hx)]
  tr_pos {x} h hpos := by
    obtain ⟨hx, g, hg⟩ := h
    rcases hpos with ⟨p, q, rfl⟩ | ⟨q, rfl⟩ | rfl | hpos
    · obtain ⟨hp, hq⟩ := IsSemiformula.or.mp hx
      have hg' := hg
      rw [Names, freeVariables_or hp.isUFormula hq.isUFormula] at hg'
      simp only [sub_or_iff, or_and_right, exists_or, exists_eq_left]
      rw [truthMarks_one_iff hx hg, truthMarks_one_iff hp fun a ha ↦ hg' a (by simp [ha]),
        truthMarks_one_iff hq fun a ha ↦ hg' a (by simp [ha]), ren_or hp.isUFormula hq.isUFormula,
        hT.or_iff (isSemiformula_ren hp) (isSemiformula_ren hq)]
    · have hq : IsSemiformula Lr 1 q := by simpa using IsSemiformula.exs.mp hx
      have hg' : Names c g q := by rwa [Names, freeVariables_exs hq.isUFormula] at hg
      rw [truthMarks_one_iff hx hg, ren_exs hq.isUFormula, hT.exs_iff (isSemiformula_ren hq)]
      constructor
      · rintro ⟨a, ha⟩
        exact ⟨_, sub_exs_iff.mpr ⟨a, rfl⟩, (truthMarks_one_substs1 hq hg').mpr ha⟩
      · rintro ⟨y, hy, h⟩
        obtain ⟨a, rfl⟩ := sub_exs_iff.mp hy
        exact ⟨a, (truthMarks_one_substs1 hq hg').mp h⟩
    · rw [truthMarks_one_iff hx hg, ren_falsum]
      exact iff_of_false hT.falsum_not_mem fun ⟨y, hy, _⟩ ↦ not_sub_falsum hy
    · refine iff_of_false (not_truthMarks_one_of_falseAtom hT hpos) fun ⟨y, hy, _⟩ ↦ ?_
      rcases hpos with ⟨a, b, -, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, d, -, rfl⟩ | ⟨a, b, rfl⟩ |
        ⟨a, b, d, -, rfl⟩ | ⟨a, b, rfl⟩
      all_goals first | exact not_sub_rel hy | exact not_sub_nrel hy
  cut_zero := fun v hv ↦ ⟨0, by simp [nonpos_iff_eq_zero.mp hv]⟩
  cut_succ {n} h := by
    intro v hv
    rcases nil_or_adjoin v with rfl | ⟨b, v, rfl⟩
    · exact ⟨0, by simp⟩
    · obtain ⟨g, hg⟩ := h v (by simpa using hv)
      obtain ⟨g', hb, hg'⟩ := exists_update g b (c b)
      refine ⟨g', fun i hi ↦ ?_⟩
      rcases zero_or_succ i with rfl | ⟨i, rfl⟩
      · simpa using hb
      · rw [nth_adjoin_succ]
        by_cases hib : v.[i] = b
        · rw [hib, hb]
        · rw [hg' _ hib, hg i (by simpa using hi)]
  few {n v x} hn hv hx h := by
    obtain ⟨g, hg⟩ := hn v hv
    refine ⟨hx, g, fun a ha ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := h a ha
    exact hg i hi
  disj {S δ} h hδ := by
    obtain ⟨hx, g, hg⟩ := h
    obtain ⟨h₁, h₂⟩ := ren_disjunction hT g hδ hx
    rw [truthMarks_one_iff hx hg, h₂]
    exact exists_congr fun σ ↦ and_congr_right fun hσ ↦
      (truthMarks_one_iff (h₁ σ hσ).1 fun a ha ↦ hg a ((h₁ σ hσ).2 a ha)).symm
  dom_disj {S δ σ} h hδ hσ := by
    obtain ⟨hx, g, hg⟩ := h
    obtain ⟨h₁, -⟩ := ren_disjunction hT g hδ hx
    exact ⟨(h₁ σ hσ).1, g, fun a ha ↦ hg a ((h₁ σ hσ).2 a ha)⟩

/-- A countable recursively saturated model has a partial truth class for the relational sentences
whose domain contains all sentences with few constants, and which is correct for all disjunctions in
its domain. -/
theorem exists_markAxioms [Countable M] (hM : RecursivelySaturated ℒₒᵣ M) :
    ∃ P : Fin 3 → M → Prop, MarkAxioms P := by
  obtain ⟨C, ⟨f⟩⟩ := exists_completion_equiv hM
  exact ⟨_, markAxioms_truthMarks (isDiagram_completion f)⟩

end P0026
