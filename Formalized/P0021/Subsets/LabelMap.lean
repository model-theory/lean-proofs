module

public import Formalized.P0021.Subsets.LabelCalculus
import Formalized.Common.Monster.Saturated

/-!
# The label as a definable function

Every element `ξ` that is infinitely near to zero over the field `Eb` has a label
(`P0021.BigPair.Flag.IsLabel`). This file shows that the first entry of the label is given by one
function `lab : K → M` that is definable over `Eb` in the valued field `K`
(`P0021.BigPair.Flag.exists_labelFun`).

A property that is definable over a small field `E'` and holds for all points that are infinitely
near to a point `a` over `E'` holds for all points of a ball around `a`, with a radius that is the
value of an element of `E'` (`P0021.exists_ball_of_forall_near`). So the label is determined by
polynomial relations and by a condition on the distance from `(b₁, b₂)`.
-/

@[expose] public section

open Set Cardinal FirstOrder FirstOrder.Language FieldClosure TauCeti Trichotomy

universe u u' v' w'

namespace P0021

/-! ### Properties of all near points -/

/-- **Balls instead of infinitely near points.** Let `S` be a set of points that is definable over
the small field `E'` and contains all points that are infinitely near to the point `a` over `E'`.
Then `S` contains a ball around `a` whose radius is the value of a nonzero element of `E'`. -/
theorem exists_ball_of_forall_near {K : Type u} [Field K] [ValuedField K] {κ : Cardinal.{u}}
    (hK : valLang.IsSaturated κ K) (hκ : ℵ₀ ≤ κ) {E' : Subfield K} (hE' : #E' < κ) {σ : Type}
    [Finite σ] {S : Set (σ → K)} (hS : valLang.IsDefinableSetOver (E' : Set K) S) {a : σ → K}
    (ha : ∀ i, a i ∈ E') (h : ∀ z : σ → K, (∀ i, Near E' (z i) (a i)) → z ∈ S) :
    ∃ e ∈ E', e ≠ 0 ∧ ∀ z : σ → K, (∀ i, v (z i - a i) < v e) → z ∈ S := by
  by_contra! H
  have hne : (⋂ e : {e : E' // e ≠ 0},
      {z : σ → K | (∀ i, v (z i - a i) < v (e : K)) ∧ z ∉ S}).Nonempty := by
    refine hK.iInter_nonempty hκ (A := (E' : Set K)) hE' (Cardinal.lift_mk_lt_of_finite hκ)
      (fun e => definableOver_iff_definable.1 (.and (.forall_finite fun i => ?_) hS.not))
      fun s => ?_
    · have h₁ : a i ∈ valLang.dcl K (E' : Set K) := (valLang.dcl K).le_closure _ (ha i)
      have h₂ : (e : K) ∈ valLang.dcl K (E' : Set K) := (valLang.dcl K).le_closure _ e.1.2
      fun_prop (disch := assumption)
    · -- choose an element of `s` with the smallest value
      obtain ⟨e₀, he₀, hmin⟩ : ∃ e₀ : E', e₀ ≠ 0 ∧ ∀ e ∈ s, v (e₀ : K) ≤ v (e : K) := by
        rcases s.eq_empty_or_nonempty with rfl | hs
        · exact ⟨1, one_ne_zero, by simp⟩
        · obtain ⟨e₀, -, h₁⟩ := s.exists_min_image (fun e => v (e : K)) hs
          exact ⟨e₀, e₀.2, h₁⟩
      obtain ⟨z, hz, hzS⟩ := H e₀ e₀.2 fun h => he₀ (Subtype.ext h)
      exact ⟨z, mem_iInter₂.2 fun e he => ⟨fun i => (hz i).trans_le (hmin e he), hzS⟩⟩
  obtain ⟨z, hz⟩ := hne
  rw [mem_iInter] at hz
  exact (hz ⟨1, one_ne_zero⟩).2 (h z fun i e he he₀ =>
    (hz ⟨⟨e, he⟩, fun h => he₀ (congrArg Subtype.val h)⟩).1 i)

namespace BigPair

variable {K : Type u} [Field K] [ValuedField K] [IsAlgClosed K] {κ : Cardinal.{u}}
  {L' : Language.{u', v'}} {M : Type u} [L'.Structure M] {n : ℕ} {BP : BigPair K κ L' M n}
  {F : ExcellentFamily L' M}

omit [IsAlgClosed K] in
/-- Let `f` be a map to tuples of elements of `M` whose coordinates are definable over `E'` in `K`,
and let `S` be a relation that is definable in `M` over elements with coordinates in `E'`. Then the
condition `f x ∈ S` is definable over `E'` in `K`. -/
theorem definableOver_mem_of_coords {E' : Subfield K} (hE : BP.E ≤ E') {A : Set M}
    (hA : A ⊆ BP.pts E') {α : Type} [Finite α] {S : Set (α → M)} (hS : L'.IsDefinableSetOver A S)
    {X : Type*} [PlotSpace valLang K X] {f : X → α → M}
    (hf : ∀ i j, valLang.DefinableOver (E' : Set K) fun x => BP.emb (f x i) j) :
    valLang.DefinableOver (E' : Set K) fun x => f x ∈ S := by
  have h : valLang.DefinableOver (E' : Set K) fun x => BP.tup (f x) ∈ BP.tup '' S :=
    DefinableOver.comp (definableOver_image hE hA hS) (.pi fun p => hf p.1 p.2)
  exact (congrArg (valLang.DefinableOver (E' : Set K)) (funext fun x => propext
    (tup_injective.mem_set_image))).mp h

namespace Flag

variable {B : Flag BP F} {c : K}

variable (B c) in
/-- The polynomial relations that hold for the element `c + ξ` and the label of `ξ`, for a point `z`
that is given by two elements of `M`. -/
def LabelRel (ξ : K) (z : Fin 2 × Fin n → K) : Prop :=
  z ∈ range (BP.tup : (Fin 2 → M) → Fin 2 × Fin n → K) ∧
    ideal B.EP (Sum.elim (fun _ : Unit => c) (BP.tup ![B.b₁, B.b₂])) ≤
      ideal B.EP (Sum.elim (fun _ : Unit => c + ξ) z)

omit [IsAlgClosed K] in
/-- The relation `LabelRel` is definable over the field `Eb`. -/
theorem definableOver_labelRel (hc : c ∈ B.Eb) {X : Type*} [PlotSpace valLang K X] {f : X → K}
    {g : X → Fin 2 × Fin n → K} (hf : valLang.DefinableOver (B.Eb : Set K) f)
    (hg : valLang.DefinableOver (B.Eb : Set K) g) :
    valLang.DefinableOver (B.Eb : Set K) fun x => B.LabelRel c (f x) (g x) := by
  have hc' : c ∈ valLang.dcl K (B.Eb : Set K) := (valLang.dcl K).le_closure _ hc
  -- the ideal is generated by finitely many polynomials
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian
    (ideal B.EP (Sum.elim (fun _ : Unit => c) (BP.tup ![B.b₁, B.b₂])))
  have h₁ : valLang.DefinableOver (B.Eb : Set K) fun x => ∀ H : s,
      MvPolynomial.aeval (Sum.elim (fun _ : Unit => c + f x) (g x)) H.1 = 0 := by
    refine .forall_finite fun H => ?_
    have h₂ : valLang.DefinableOver (B.Eb : Set K)
        fun z : Unit ⊕ Fin 2 × Fin n → K => MvPolynomial.aeval z H.1 :=
      (definableOver_aeval B.EP H.1).mono B.EP_le_Eb
    have h₃ : valLang.DefinableOver (B.Eb : Set K)
        fun x => Sum.elim (fun _ : Unit => c + f x) (g x) :=
      .sumElim (by fun_prop (disch := assumption)) hg
    exact (h₂.comp h₃).eq .zero
  refine .and ?_ ((congrArg (valLang.DefinableOver (B.Eb : Set K)) (funext fun x => propext ?_)).mp
    h₁)
  · exact DefinableOver.comp ((definableOver_range (BP := BP) (α := Fin 2)).mono
      (B.E_le_EP.trans B.EP_le_Eb)) hg
  · rw [← hs, Submodule.span_le]
    exact ⟨fun h H hH => h ⟨H, hH⟩, fun h H => h H.2⟩

/-- **The label as a definable function.** There is a function `lab : K → M` that is definable over
the field `Eb` in the valued field `K` and whose value at every element `ξ` that is infinitely near
to zero over `Eb` is the first entry of the label of `ξ`. -/
theorem exists_labelFun (hc : c ∈ B.Eb) (hc' : c ∉ B.EP) :
    ∃ lab : K → M, (∀ j, valLang.DefinableOver (B.Eb : Set K) fun x => BP.emb (lab x) j) ∧
      ∀ ξ t₁ t₂, Near B.Eb ξ 0 → B.IsLabel c ξ t₁ t₂ → lab ξ = t₁ := by
  classical
  let b : Fin 2 × Fin n → K := BP.tup ![B.b₁, B.b₂]
  have hb (l) : b l ∈ B.Eb := tup_mem (fun i => by
    fin_cases i
    exacts [B.b₁_mem_Eb, B.b₂_mem_Eb]) l
  have hpair (t : Fin 2 → M) : ![t 0, t 1] = t := by
    funext i
    fin_cases i <;> rfl
  -- the relation determines the label near `(b₁, b₂)`
  let U : Set (Unit ⊕ ((Fin 2 × Fin n) ⊕ (Fin 2 × Fin n)) → K) :=
    {z | B.LabelRel c (z (.inl ())) (fun l => z (.inr (.inl l))) →
      B.LabelRel c (z (.inl ())) (fun l => z (.inr (.inr l))) →
        (fun l => z (.inr (.inl l))) = fun l => z (.inr (.inr l))}
  have hU : valLang.IsDefinableSetOver (B.Eb : Set K) U := by
    refine .imp (definableOver_labelRel hc (by fun_prop) (by fun_prop)) (.imp
      (definableOver_labelRel hc (by fun_prop) (by fun_prop)) (.eq_tuple ?_ ?_)) <;> fun_prop
  obtain ⟨e, he, he₀, hball⟩ := exists_ball_of_forall_near BP.isMonster.isSaturated BP.aleph0_lt.le
    B.mk_Eb_lt hU (a := Sum.elim (fun _ => 0) (Sum.elim b b)) (by
      rintro (i | i | i)
      exacts [B.Eb.zero_mem, hb i, hb i]) (by
      rintro z hz ⟨⟨t, ht⟩, h₁⟩ ⟨⟨t', ht'⟩, h₂⟩
      have hlabel {t : Fin 2 → M} {y : Fin 2 × Fin n → K} (ht : BP.tup t = y)
          (hy : ∀ l, Near B.Eb (y l) (b l))
          (h : ideal B.EP (Sum.elim (fun _ : Unit => c) (BP.tup ![B.b₁, B.b₂])) ≤
            ideal B.EP (Sum.elim (fun _ : Unit => c + z (.inl ())) y)) :
          B.IsLabel c (z (.inl ())) (t 0) (t 1) := by
        subst ht
        refine ⟨fun l => hy (0, l), fun l => hy (1, l), ?_⟩
        rwa [hpair]
      obtain ⟨h₃, h₄⟩ := (hlabel ht (fun l => hz (.inr (.inl l))) h₁).unique hc hc' (hz (.inl ()))
        (hlabel ht' (fun l => hz (.inr (.inr l))) h₂)
      rw [← ht, ← ht', ← hpair t, ← hpair t', h₃, h₄])
  -- the condition that determines the label
  let R (x : K) (z : Fin 2 × Fin n → K) : Prop :=
    v x < v e ∧ B.LabelRel c x z ∧ ∀ l, v (z l - b l) < v e
  have hRu {x : K} {z z' : Fin 2 × Fin n → K} (h : R x z) (h' : R x z') : z = z' := by
    refine hball (Sum.elim (fun _ => x) (Sum.elim z z')) ?_ h.2.1 h'.2.1
    rintro (i | i | i)
    · simpa using h.1
    · exact h.2.2 i
    · exact h'.2.2 i
  let lab (x : K) : M := if h : ∃ t : Fin 2 → M, R x (BP.tup t) then h.choose 0 else B.b₁
  have hlab {x : K} {t : Fin 2 → M} (h : R x (BP.tup t)) : lab x = t 0 := by
    have h₁ : ∃ t : Fin 2 → M, R x (BP.tup t) := ⟨t, h⟩
    have h₂ : lab x = h₁.choose 0 := dite_eq_left h₁
    rw [h₂, tup_injective (hRu h₁.choose_spec h)]
  refine ⟨lab, fun j => ?_, fun ξ t₁ t₂ hξ h => ?_⟩
  · have hR {X : Type _} [PlotSpace valLang K X] {f : X → K} {g : X → Fin 2 × Fin n → K}
        (hf : valLang.DefinableOver (B.Eb : Set K) f)
        (hg : valLang.DefinableOver (B.Eb : Set K) g) :
        valLang.DefinableOver (B.Eb : Set K) fun x => R (f x) (g x) := by
      have he' : e ∈ valLang.dcl K (B.Eb : Set K) := (valLang.dcl K).le_closure _ he
      have hb' (l) : b l ∈ valLang.dcl K (B.Eb : Set K) := (valLang.dcl K).le_closure _ (hb l)
      refine .and (by fun_prop (disch := assumption)) (.and (definableOver_labelRel hc hf hg)
        (.forall_finite fun l => ?_))
      have := hb' l
      fun_prop (disch := assumption)
    have hbj : BP.emb B.b₁ j ∈ valLang.dcl K (B.Eb : Set K) :=
      (valLang.dcl K).le_closure _ (B.b₁_mem_Eb j)
    have hgraph : valLang.DefinableOver (B.Eb : Set K) fun p : K × K =>
        (∃ z : Fin 2 × Fin n → K, R p.1 z ∧ z (0, j) = p.2) ∨
          ((¬ ∃ z : Fin 2 × Fin n → K, R p.1 z) ∧ BP.emb B.b₁ j = p.2) := by
      have h₁ : valLang.DefinableOver (B.Eb : Set K) fun p : (K × K) × (Fin 2 × Fin n → K) =>
          R p.1.1 p.2 := hR (by fun_prop) (by fun_prop)
      refine .or (.exists_tuple (.and h₁ ?_)) (.and (.not (.exists_tuple h₁)) ?_)
      · fun_prop
      · fun_prop (disch := assumption)
    refine .of_graph ((congrArg (valLang.DefinableOver (B.Eb : Set K)) (funext fun p =>
      propext ?_)).mp hgraph)
    · by_cases h : ∃ t : Fin 2 → M, R p.1 (BP.tup t)
      · obtain ⟨t, ht⟩ := h
        rw [hlab ht]
        constructor
        · rintro (⟨z, hz, h₁⟩ | ⟨h₁, -⟩)
          · rw [← h₁, hRu hz ht]
            rfl
          · exact (h₁ ⟨_, ht⟩).elim
        · exact fun h₁ => .inl ⟨_, ht, h₁⟩
      · have h₁ : lab p.1 = B.b₁ := dite_eq_right h
        have h₂ : ¬ ∃ z, R p.1 z := by
          rintro ⟨z, hz⟩
          obtain ⟨t, rfl⟩ := hz.2.1.1
          exact h ⟨t, hz⟩
        rw [h₁]
        constructor
        · rintro (⟨z, hz, -⟩ | ⟨-, h₃⟩)
          · exact (h₂ ⟨z, hz⟩).elim
          · exact h₃
        · exact fun h₃ => .inr ⟨h₂, h₃⟩
  · refine hlab (t := ![t₁, t₂]) ⟨?_, ⟨⟨_, rfl⟩, h.2.2⟩, ?_⟩
    · simpa using hξ e he he₀
    · rintro ⟨i, l⟩
      fin_cases i
      exacts [h.1 l e he he₀, h.2.1 l e he he₀]

end Flag

end BigPair

end P0021
