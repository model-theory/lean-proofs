module

public import Formalized.Vendor.AlphaCentauri.FirstOrder.Tarski.Elementary
public import Foundation.FirstOrder.Tarski.Ultraproduct
public import Foundation.FirstOrder.Tarski.Eq
public import Foundation.FirstOrder.Tarski.Definability

/-!
# P0026: extending a partial truth class to a full one (method of Enayat and Visser)

This file does not know anything about arithmetic. A `Frame` on a type `A` consists of a set of
"sentences" with a negation and with a relation "immediate subsentence", and of a partial truth
class `tr` on a set `dom` of sentences. Every sentence has a *shape*; one should think of the
sentence without the names of its constants.

Let the frame be given by formulas that define a good frame in every structure that is elementarily
equivalent to `A`. Then the partial truth class extends to a full one in some structure that is
elementarily equivalent to `A` (`exists_isFullTruth`). This is an abstract form of Lemma 6.4 of the
paper that is named in `Formalized.P0026`. There the new structure is an elementary extension of
`A`; here elementary equivalence is enough. The proof has four steps.

1. Tarski's clauses can be satisfied for all sentences whose shape belongs to a given finite set
   (`Frame.Good.exists_isTruthFor_union`). One treats the shapes one after another, in the order of
   their complexity.
2. An ultrapower gives an elementary extension of `A` with a set that satisfies the clauses for all
   sentences whose shape belongs to `A` (`FrameSyntax.Defines.exists_ultrapower`).
3. This is repeated infinitely often (`FrameSyntax.exists_chain`). In every step the sentences that
   have been treated before keep their truth values.
4. The union of the elementary chain has a full truth class (`FrameSyntax.exists_union`).

## References

* A. Enayat and A. Visser, *New constructions of satisfaction classes*, in: Unifying the Philosophy
  of Truth, Springer, 2015, 321–335.
-/

@[expose] public section

open FFL FFL.FirstOrder

namespace P0026

universe u

/-- A system of sentences with a partial truth class. -/
structure Frame (A : Type*) where
  /-- `x` is a sentence. -/
  sent : A → Prop
  /-- The sentence `x` is true if and only if one of its immediate subsentences is true. The other
  sentences are true if and only if all their immediate subsentences are true. -/
  pos : A → Prop
  /-- `y` is an immediate subsentence of `x`. -/
  sub : A → A → Prop
  /-- The negation of a sentence. -/
  neg : A → A
  /-- The shape of a sentence: what remains if one forgets the names of the constants. -/
  shape : A → A
  /-- The shapes of the immediate subsentences, computed from the shape of the sentence. -/
  kid : Fin 3 → A → A
  /-- `lt u v`: the shape `u` has smaller complexity than the shape `v`. -/
  lt : A → A → Prop
  /-- The domain of the partial truth class. -/
  dom : A → Prop
  /-- The partial truth class. -/
  tr : A → Prop

namespace Frame

variable {A : Type*}

/-- The properties of a frame that the construction uses. -/
structure Good (F : Frame A) : Prop where
  sent_neg {x} : F.sent x → F.sent (F.neg x)
  neg_neg {x} : F.sent x → F.neg (F.neg x) = x
  pos_neg {x} : F.sent x → (F.pos (F.neg x) ↔ ¬F.pos x)
  sent_sub {x y} : F.sent x → F.sub x y → F.sent y
  sub_neg {x y} : F.sent x → F.sub x y → F.sub (F.neg x) (F.neg y)
  shape_neg {x} : F.sent x → F.shape (F.neg x) = F.shape x
  shape_sub {x y} : F.sent x → F.sub x y → ∃ i, F.shape y = F.kid i (F.shape x)
  lt_irrefl {u} : ¬F.lt u u
  lt_trans {u v w} : F.lt u v → F.lt v w → F.lt u w
  lt_sub {x y} : F.sent x → F.sub x y → F.lt (F.shape y) (F.shape x)
  sent_of_dom {x} : F.dom x → F.sent x
  dom_neg {x} : F.dom x → F.dom (F.neg x)
  dom_sub {x y} : F.dom x → F.sub x y → F.dom y
  tr_neg {x} : F.dom x → (F.tr (F.neg x) ↔ ¬F.tr x)
  tr_pos {x} : F.dom x → F.pos x → (F.tr x ↔ ∃ y, F.sub x y ∧ F.tr y)

/-- `U` is a truth class for all sentences, and it agrees with the partial truth class. -/
structure IsFullTruth (F : Frame A) (U : A → Prop) : Prop where
  neg_iff {x} : F.sent x → (U (F.neg x) ↔ ¬U x)
  pos_iff {x} : F.sent x → F.pos x → (U x ↔ ∃ y, F.sub x y ∧ U y)
  tr_iff {x} : F.dom x → (U x ↔ F.tr x)

/-- The clause for the other sentences follows: a sentence that is not positive is true if and only
if all its immediate subsentences are true. -/
theorem IsFullTruth.iff_of_not_pos {F : Frame A} {U : A → Prop} (hU : F.IsFullTruth U) (h : F.Good)
    {x : A} (hx : F.sent x) (hp : ¬F.pos x) : U x ↔ ∀ y, F.sub x y → U y := by
  have hn := hU.pos_iff (h.sent_neg hx) ((h.pos_neg hx).mpr hp)
  constructor
  · intro hxU y hy
    by_contra hyU
    exact (hU.neg_iff hx).mp
      (hn.mpr ⟨_, h.sub_neg hx hy, (hU.neg_iff (h.sent_sub hx hy)).mpr hyU⟩) hxU
  · intro hall
    by_contra hxU
    obtain ⟨y, hy, hyU⟩ := hn.mp ((hU.neg_iff hx).mpr hxU)
    have hxy : F.sub x (F.neg y) := by simpa [h.neg_neg hx] using h.sub_neg (h.sent_neg hx) hy
    exact (hU.neg_iff (h.sent_sub (h.sent_neg hx) hy)).mp (hall _ hxy) hyU

/-! ### Finitely many shapes -/

/-- `U` agrees with the partial truth class, it commutes with the negation of all sentences, and it
satisfies Tarski's clause for all positive sentences whose shape belongs to `s`. -/
structure IsTruthFor (F : Frame A) (s : Set A) (U : A → Prop) : Prop where
  neg_iff {x} : F.sent x → (U (F.neg x) ↔ ¬U x)
  pos_iff {x} : F.sent x → F.shape x ∈ s → F.pos x → (U x ↔ ∃ y, F.sub x y ∧ U y)
  tr_iff {x} : F.dom x → (U x ↔ F.tr x)

namespace Good

variable {F : Frame A} {s : Set A} {U : A → Prop}

/-- A sentence belongs to the domain if and only if its negation does. -/
lemma dom_neg_iff (h : F.Good) {x : A} (hx : F.sent x) : F.dom (F.neg x) ↔ F.dom x :=
  ⟨fun hd ↦ by simpa [h.neg_neg hx] using h.dom_neg hd, h.dom_neg⟩

/-- A partial truth class extends to a set that commutes with the negation of all sentences. -/
theorem exists_isTruthFor_empty (h : F.Good) : ∃ U, F.IsTruthFor ∅ U := by
  classical
  refine ⟨fun x ↦ if F.dom x then F.tr x else ¬F.pos x, fun {x} hx ↦ ?_,
    fun _ hs ↦ absurd hs (Set.notMem_empty _), fun hx ↦ by simp [hx]⟩
  by_cases hd : F.dom x
  · simp [hd, h.dom_neg hd, h.tr_neg hd]
  · simp [hd, h.dom_neg_iff hx, h.pos_neg hx]

/-- *One more shape.* Let `u` be a shape that no immediate subsentence of a sentence with a shape in
`s` has. Then one can change the truth values of the sentences of shape `u`, and only these, in such
a way that Tarski's clause holds for the shape `u`, too. -/
theorem exists_isTruthFor_insert (h : F.Good) (hU : F.IsTruthFor s U) {u : A}
    (hu : ∀ {x y}, F.sent x → F.shape x ∈ s → F.sub x y → F.shape y ≠ u) :
    ∃ V, F.IsTruthFor (insert u s) V ∧ ∀ x, F.shape x ≠ u → (V x ↔ U x) := by
  classical
  -- the new truth values, for the sentences of shape `u` outside of the domain
  let W (x : A) : Prop :=
    if F.pos x then ∃ y, F.sub x y ∧ U y else ¬∃ y, F.sub (F.neg x) y ∧ U y
  let V (x : A) : Prop := if F.shape x = u ∧ ¬F.dom x then W x else U x
  have hV₁ {x} (hx : F.shape x ≠ u) : V x ↔ U x := by simp [V, hx]
  have hV₂ {x} (hx : F.dom x) : V x ↔ U x := by simp [V, hx]
  have hV₃ {x} (hx : F.shape x = u) (hd : ¬F.dom x) : V x ↔ W x := by simp [V, hx, hd]
  refine ⟨V, ⟨fun {x} hx ↦ ?_, fun {x} hx hs hp ↦ ?_, fun hx ↦ (hV₂ hx).trans (hU.tr_iff hx)⟩,
    fun x hx ↦ hV₁ hx⟩
  · by_cases hd : F.dom x
    · rw [hV₂ hd, hV₂ (h.dom_neg hd), hU.neg_iff hx]
    · by_cases hs : F.shape x = u
      · rw [hV₃ hs hd, hV₃ ((h.shape_neg hx).trans hs) (mt (h.dom_neg_iff hx).mp hd)]
        by_cases hp : F.pos x <;> simp [W, hp, h.pos_neg hx, h.neg_neg hx]
      · rw [hV₁ hs, hV₁ (by rwa [h.shape_neg hx]), hU.neg_iff hx]
  · by_cases hd : F.dom x
    · rw [hV₂ hd, hU.tr_iff hd, h.tr_pos hd hp]
      refine exists_congr fun y ↦ and_congr_right fun hy ↦ ?_
      rw [hV₂ (h.dom_sub hd hy), hU.tr_iff (h.dom_sub hd hy)]
    · by_cases hxu : F.shape x = u
      · rw [hV₃ hxu hd]
        simp only [W, hp, ite_true]
        refine exists_congr fun y ↦ and_congr_right fun hy ↦ (hV₁ fun hyu ↦ ?_).symm
        exact h.lt_irrefl (u := u) (by simpa [hxu, hyu] using h.lt_sub hx hy)
      · have hs' : F.shape x ∈ s := hs.resolve_left hxu
        rw [hV₁ hxu, hU.pos_iff hx hs' hp]
        exact exists_congr fun y ↦ and_congr_right fun hy ↦ (hV₁ (hu hx hs' hy)).symm

/-- A finite nonempty set of shapes contains a maximal one. -/
lemma exists_maximal (h : F.Good) {t : Finset A} (ht : t.Nonempty) :
    ∃ u ∈ t, ∀ v ∈ t, ¬F.lt u v := by
  induction ht using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨a, by simp, by simpa using h.lt_irrefl⟩
  | cons a t ha ht ih =>
    obtain ⟨u, hu, hmax⟩ := ih
    by_cases hua : F.lt u a
    · refine ⟨a, by simp, fun v hv hav ↦ ?_⟩
      rcases Finset.mem_cons.mp hv with rfl | hv
      · exact h.lt_irrefl hav
      · exact hmax v hv (h.lt_trans hua hav)
    · refine ⟨u, by simp [hu], fun v hv ↦ ?_⟩
      rcases Finset.mem_cons.mp hv with rfl | hv
      · exact hua
      · exact hmax v hv

/-- *Finitely many more shapes.* Let `s` contain the shapes of all immediate subsentences of the
sentences with a shape in `s`. Then Tarski's clause can be satisfied for finitely many more shapes
without a change of the truth values of the sentences with a shape in `s`. -/
theorem exists_isTruthFor_union (h : F.Good) (hU : F.IsTruthFor s U)
    (hs : ∀ i, ∀ u ∈ s, F.kid i u ∈ s) (t : Finset A) :
    ∃ V, F.IsTruthFor (s ∪ t) V ∧ ∀ x, F.shape x ∈ s → (V x ↔ U x) := by
  classical
  induction t using Finset.strongInduction with
  | H t ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · exact ⟨U, by simpa using hU, fun _ _ ↦ Iff.rfl⟩
    obtain ⟨u, hut, hmax⟩ := h.exists_maximal ht
    obtain ⟨V, hV, hVU⟩ := ih (t.erase u) (Finset.erase_ssubset hut)
    have ht' : insert u (s ∪ ↑(t.erase u)) = s ∪ (t : Set A) := by
      rw [← Set.union_insert, ← Finset.coe_insert, Finset.insert_erase hut]
    by_cases hus : u ∈ s
    · refine ⟨V, ?_, hVU⟩
      rwa [← ht', Set.insert_eq_of_mem (Or.inl hus)]
    · obtain ⟨W, hW, hWV⟩ := h.exists_isTruthFor_insert hV (u := u) fun {x y} hx hxs hy hyu ↦ by
        rcases hxs with hxs | hxt
        · obtain ⟨i, hi⟩ := h.shape_sub hx hy
          exact hus (hyu ▸ hi ▸ hs i _ hxs)
        · exact hmax _ (Finset.mem_of_mem_erase hxt) (hyu ▸ h.lt_sub hx hy)
      exact ⟨W, ht' ▸ hW, fun x hx ↦ (hWV x fun hxu ↦ hus (hxu ▸ hx)).trans (hVU x hx)⟩

end Good

end Frame

/-- Formulas without parameters which define the components of a frame. The formula for a function
`f` defines the relation `y = f x`, where `y` is the variable `#0` and `x` is the variable `#1`. -/
structure FrameSyntax (L : Language) where
  /-- The formula for the set of the sentences. -/
  sent : Semisentence L 1
  /-- The formula for the set of the positive sentences. -/
  pos : Semisentence L 1
  /-- The formula for the relation "`#1` is an immediate subsentence of `#0`". -/
  sub : Semisentence L 2
  /-- The formula for the negation. -/
  neg : Semisentence L 2
  /-- The formula for the shape of a sentence. -/
  shape : Semisentence L 2
  /-- The formulas for the shapes of the immediate subsentences. -/
  kid : Fin 3 → Semisentence L 2
  /-- The formula for the relation "`#0` has smaller complexity than `#1`". -/
  lt : Semisentence L 2
  /-- The formula for the domain of the partial truth class. -/
  dom : Semisentence L 1
  /-- The formula for the partial truth class. -/
  tr : Semisentence L 1

/-- The formulas `S` define the frame `F` in the structure `A`. -/
structure FrameSyntax.Defines {L : Language} (S : FrameSyntax L) {A : Type*} [Tarski.Structure L A]
    (F : Frame A) : Prop where
  sent : DefinedPred F.sent S.sent
  pos : DefinedPred F.pos S.pos
  sub : DefinedRel F.sub S.sub
  neg : DefinedFunction₁ F.neg S.neg
  shape : DefinedFunction₁ F.shape S.shape
  kid (i) : DefinedFunction₁ (F.kid i) (S.kid i)
  lt : DefinedRel F.lt S.lt
  dom : DefinedPred F.dom S.dom
  tr : DefinedPred F.tr S.tr

/-! ### Definable relations in elementary extensions and in ultrapowers -/

section

variable {L : Language} {A B : Type*} [Nonempty A] [Tarski.Structure L A] [Tarski.Structure L B]

/-- A formula defines the same relation in a structure and in an elementary extension. -/
lemma defined_comp_iff {k : ℕ} {R : (Fin k → A) → Prop} {R' : (Fin k → B) → Prop}
    {θ : Semisentence L k} (hR : Defined R θ) (hR' : Defined R' θ) (j : A ≼ₑ[L] B)
    (v : Fin k → A) : R' (j ∘ v) ↔ R v := by
  rw [← hR.iff, ← hR'.iff]
  simpa using j.isElementary (φ := Rewriting.emb θ) trivial v fun _ ↦ Classical.ofNonempty

end

section Ultrapower

open Tarski.Structure

variable {L : Language.{u}} [L.Eq] {I B : Type u} [Nonempty I] [Nonempty B]
  [Tarski.Structure L B] [Tarski.Structure.Eq L B] {𝓤 : Ultrafilter I}

/-- The axioms of equality hold in the ultrapower before one passes to the quotient. -/
instance uprod_models_eq : (Uprod (fun _ : I ↦ B) 𝓤)↓[L] ⊧* 𝗘𝗤 L :=
  ⟨fun _ hσ ↦ models_Uprod.mpr <| Filter.Eventually.of_forall fun _ ↦
    Semantics.ModelsSet.models _ hσ⟩

variable (L B 𝓤) in
/-- The ultrapower of the structure `B`, as a quotient, so that equality is true equality. -/
abbrev Ultrapower : Type u := Eq.QuotEq L (Uprod (fun _ : I ↦ B) 𝓤)

namespace Ultrapower

variable (L 𝓤) in
/-- The element of the ultrapower that is represented by the function `h`. -/
def germ (h : I → B) : Ultrapower L B 𝓤 := ⟦⟨h⟩⟧

lemma exists_eq_germ (z : Ultrapower L B 𝓤) : ∃ h, z = germ L 𝓤 h := by
  obtain ⟨⟨h⟩, rfl⟩ := Quotient.exists_rep z
  exact ⟨h, rfl⟩

/-- **Łoś's theorem** for ultrapowers. -/
theorem eval_germ {ξ : Type*} {k : ℕ} (φ : Semiformula L ξ k) (e : Fin k → I → B) (ε : ξ → I → B) :
    φ.Eval (fun i ↦ germ L 𝓤 (e i)) (fun x ↦ germ L 𝓤 (ε x)) ↔
      ∀ᶠ t in 𝓤, φ.Eval (fun i ↦ e i t) (fun x ↦ ε x t) :=
  (Eq.QuotEq.eval_mk (bv := fun i ↦ ⟨e i⟩) (fv := fun x ↦ ⟨ε x⟩)).trans Semiformula.eval_Uprod

/-- If a formula defines the relation `R` in `B`, then it defines in the ultrapower the relation
"`R` holds almost everywhere". -/
lemma defined_germ_iff {k : ℕ} {R : (Fin k → B) → Prop} {R' : (Fin k → Ultrapower L B 𝓤) → Prop}
    {θ : Semisentence L k} (hR : Defined R θ) (hR' : Defined R' θ) (h : Fin k → I → B) :
    R' (fun i ↦ germ L 𝓤 (h i)) ↔ ∀ᶠ t in 𝓤, R fun i ↦ h i t := by
  have := eval_germ (𝓤 := 𝓤) θ h Empty.elim
  simp only [Empty.eq_elim] at this
  exact (hR'.iff _).symm.trans <| this.trans <| Filter.eventually_congr <|
    Filter.Eventually.of_forall fun t ↦ hR.iff _

/-- Two functions represent the same element if and only if they are equal almost everywhere. -/
lemma germ_eq_germ_iff {g h : I → B} : germ L 𝓤 g = germ L 𝓤 h ↔ ∀ᶠ t in 𝓤, g t = h t :=
  defined_germ_iff (θ := “x y. x = y”) (R := fun v ↦ v 0 = v 1) (R' := fun v ↦ v 0 = v 1)
    ⟨fun _ ↦ by simp⟩ ⟨fun _ ↦ by simp⟩ ![g, h]

lemma rel_germ_iff {k : ℕ} (r : L.Rel k) (v : Fin k → B) :
    rel r (fun i ↦ germ L 𝓤 fun _ ↦ v i) ↔ rel r v := by
  let w (i : Fin k) : Uprod (fun _ : I ↦ B) 𝓤 := ⟨fun _ ↦ v i⟩
  have h : rel r w ↔ ∀ᶠ _ : I in (𝓤 : Filter I), rel r v := Iff.rfl
  exact (Eq.QuotEq.rel_mk r w).trans (h.trans Filter.eventually_const)

variable (L B 𝓤) in
/-- The elementary embedding of a structure into its ultrapower. -/
def const : B ≼ₑ[L] Ultrapower L B 𝓤 where
  emb :=
    { toFun := fun b ↦ germ L 𝓤 fun _ ↦ b
      func' := fun f v ↦
        (Eq.QuotEq.funk_mk f fun i ↦ (⟨fun _ ↦ v i⟩ : Uprod (fun _ : I ↦ B) 𝓤)).symm
      rel' := fun r v h ↦ (rel_germ_iff r v).mpr h
      toFun_inj := fun a b h ↦ by simpa using germ_eq_germ_iff.mp h
      rel_inv' := fun r v h ↦ (rel_germ_iff r v).mp h }
  isElementary _ e f := (eval_germ _ (fun i _ ↦ e i) fun x _ ↦ f x).trans Filter.eventually_const

lemma const_apply (b : B) : const L B 𝓤 b = germ L 𝓤 fun _ ↦ b := rfl

end Ultrapower

end Ultrapower

/-! ### The ultrapower step -/

/-- The map `j` respects the components of the frames `F` and `G`. -/
structure Frame.IsMap {A B : Type*} (F : Frame A) (G : Frame B) (j : A → B) : Prop where
  sent (x) : G.sent (j x) ↔ F.sent x
  pos (x) : G.pos (j x) ↔ F.pos x
  sub (x y) : G.sub (j x) (j y) ↔ F.sub x y
  neg (x) : G.neg (j x) = j (F.neg x)
  shape (x) : G.shape (j x) = j (F.shape x)
  kid (i u) : G.kid i (j u) = j (F.kid i u)
  dom (x) : G.dom (j x) ↔ F.dom x
  tr (x) : G.tr (j x) ↔ F.tr x

namespace FrameSyntax

/-- An elementary embedding respects frames that are defined by the same formulas. -/
theorem Defines.isMap {L : Language} {S : FrameSyntax L} {A B : Type*} [Nonempty A]
    [Tarski.Structure L A] [Tarski.Structure L B] {F : Frame A} {G : Frame B} (hF : S.Defines F)
    (hG : S.Defines G) (j : A ≼ₑ[L] B) : F.IsMap G j where
  sent x := defined_comp_iff hF.sent hG.sent j ![x]
  pos x := defined_comp_iff hF.pos hG.pos j ![x]
  sub x y := defined_comp_iff hF.sub hG.sub j ![x, y]
  neg x := ((defined_comp_iff hF.neg hG.neg j ![F.neg x, x]).mpr rfl).symm
  shape x := ((defined_comp_iff hF.shape hG.shape j ![F.shape x, x]).mpr rfl).symm
  kid i u := ((defined_comp_iff (hF.kid i) (hG.kid i) j ![F.kid i u, u]).mpr rfl).symm
  dom x := defined_comp_iff hF.dom hG.dom j ![x]
  tr x := defined_comp_iff hF.tr hG.tr j ![x]

open Ultrapower in
/-- *Ultrapower step.* Let `U` satisfy Tarski's clause for the sentences of `B` with a shape in `s`,
and let `𝓤` be an ultrafilter on the finite subsets of `B` such that every element of `B` belongs to
almost all of them. Then the ultrapower has a set `V` that satisfies the clause for all sentences
whose shape belongs to `B`, and the sentences of `B` with a shape in `s` keep their truth values. -/
theorem Defines.exists_ultrapower {L : Language.{u}} [L.Eq] {S : FrameSyntax L} {B : Type u}
    [Nonempty B] [Tarski.Structure L B] [Tarski.Structure.Eq L B] {F : Frame B} (hF : S.Defines F)
    (h : F.Good) {s : Set B} {U : B → Prop} (hU : F.IsTruthFor s U)
    (hs : ∀ i, ∀ u ∈ s, F.kid i u ∈ s) {𝓤 : Ultrafilter (Finset B)}
    (h𝓤 : ∀ b, ∀ᶠ t : Finset B in 𝓤, b ∈ t) {G : Frame (Ultrapower L B 𝓤)} (hG : S.Defines G) :
    ∃ V, G.IsTruthFor (Set.range (const L B 𝓤)) V ∧
      ∀ x, F.shape x ∈ s → (V (const L B 𝓤 x) ↔ U x) := by
  -- `W t` satisfies the clause for the shapes in the finite set `t`
  choose W hW hWU using h.exists_isTruthFor_union hU hs
  let V (z : Ultrapower L B 𝓤) : Prop := ∃ g, z = germ L 𝓤 g ∧ ∀ᶠ t in 𝓤, W t (g t)
  have hV (g : Finset B → B) : V (germ L 𝓤 g) ↔ ∀ᶠ t in 𝓤, W t (g t) := by
    refine ⟨fun ⟨g', hg, hW⟩ ↦ ?_, fun hg ↦ ⟨g, rfl, hg⟩⟩
    filter_upwards [germ_eq_germ_iff.mp hg, hW] with t h₁ h₂
    rwa [h₁]
  -- the components of the frame `G`
  have sent (g) : G.sent (germ L 𝓤 g) ↔ ∀ᶠ t in 𝓤, F.sent (g t) :=
    defined_germ_iff hF.sent hG.sent ![g]
  have pos (g) : G.pos (germ L 𝓤 g) ↔ ∀ᶠ t in 𝓤, F.pos (g t) :=
    defined_germ_iff hF.pos hG.pos ![g]
  have sub (g g') : G.sub (germ L 𝓤 g) (germ L 𝓤 g') ↔ ∀ᶠ t in 𝓤, F.sub (g t) (g' t) :=
    defined_germ_iff hF.sub hG.sub ![g, g']
  have neg (g) : G.neg (germ L 𝓤 g) = germ L 𝓤 fun t ↦ F.neg (g t) :=
    ((defined_germ_iff hF.neg hG.neg ![fun t ↦ F.neg (g t), g]).mpr (.of_forall fun _ ↦ rfl)).symm
  have shape (g) : G.shape (germ L 𝓤 g) = germ L 𝓤 fun t ↦ F.shape (g t) :=
    ((defined_germ_iff hF.shape hG.shape ![fun t ↦ F.shape (g t), g]).mpr
      (.of_forall fun _ ↦ rfl)).symm
  have dom (g) : G.dom (germ L 𝓤 g) ↔ ∀ᶠ t in 𝓤, F.dom (g t) :=
    defined_germ_iff hF.dom hG.dom ![g]
  have tr (g) : G.tr (germ L 𝓤 g) ↔ ∀ᶠ t in 𝓤, F.tr (g t) :=
    defined_germ_iff hF.tr hG.tr ![g]
  refine ⟨V, ⟨fun {z} hz ↦ ?_, fun {z} hz hzs hzp ↦ ?_, fun {z} hz ↦ ?_⟩, fun x hx ↦ ?_⟩
  · obtain ⟨g, rfl⟩ := exists_eq_germ z
    rw [neg, hV, hV, ← Ultrafilter.eventually_not]
    refine Filter.eventually_congr ?_
    filter_upwards [(sent g).mp hz] with t ht
    exact (hW t).neg_iff ht
  · obtain ⟨g, rfl⟩ := exists_eq_germ z
    obtain ⟨b, hb⟩ := hzs
    rw [shape, const_apply, germ_eq_germ_iff] at hb
    have key : ∀ᶠ t in 𝓤, (W t (g t) ↔ ∃ y, F.sub (g t) y ∧ W t y) := by
      filter_upwards [(sent g).mp hz, (pos g).mp hzp, hb, h𝓤 b] with t h₁ h₂ h₃ h₄
      exact (hW t).pos_iff h₁ (Or.inr (h₃ ▸ h₄)) h₂
    rw [hV, Filter.eventually_congr key, Filter.skolem]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨germ L 𝓤 y, (sub g y).mpr (hy.mono fun _ ↦ And.left),
        (hV y).mpr (hy.mono fun _ ↦ And.right)⟩
    · rintro ⟨z, hz₁, hz₂⟩
      obtain ⟨y, rfl⟩ := exists_eq_germ z
      exact ⟨y, ((sub g y).mp hz₁).and ((hV y).mp hz₂)⟩
  · obtain ⟨g, rfl⟩ := exists_eq_germ z
    rw [hV, tr]
    refine Filter.eventually_congr ?_
    filter_upwards [(dom g).mp hz] with t ht
    exact (hW t).tr_iff ht
  · rw [const_apply, hV, ← hWU ∅ x hx]
    exact (Filter.eventually_congr (.of_forall fun t ↦ (hWU t x hx).trans (hWU ∅ x hx).symm)).trans
      Filter.eventually_const

end FrameSyntax

/-! ### The union of the chain -/

section Union

variable {L : Language} (c : ElementaryChain.{u} L) [∀ n, Nonempty (c n)]

/-- The union of a chain of nonempty structures is not empty. -/
instance nonempty_union : Nonempty c.Union := ⟨c.of 0 (Classical.arbitrary _)⟩

/-- True equality in all structures of an elementary chain gives true equality in the union. -/
instance structureEq_union [L.Eq] [∀ n, Tarski.Structure.Eq L (c n)] :
    Tarski.Structure.Eq L c.Union where
  eq a b := by
    obtain ⟨m, -, x, rfl⟩ := c.exists_eq_of_le 0 a
    obtain ⟨n, hmn, y, rfl⟩ := c.exists_eq_of_le m b
    rw [← c.of_map hmn x, (Tarski.Structure.EmbeddingClass.map_inj (c.of n)).eq_iff]
    have := defined_comp_iff (θ := (Semiformula.Operator.Eq.eq : Semiformula.Operator L 2).sentence)
      (R := fun v ↦ v 0 = v 1) ⟨fun _ ↦ Tarski.Structure.eq_iff_eq⟩ ⟨fun _ ↦ Iff.rfl⟩
      (c.toUnion n) ![c.map hmn x, y]
    rw [Matrix.fun_eq_vec_two (_ ∘ _)] at this
    exact this

/-- *The union.* Let `c` be an elementary chain, and let `U n` satisfy Tarski's clause for all
sentences of `c n` with a shape in `s n`. Suppose that `s n` contains also the shapes of the
immediate subsentences, that these sentences keep their truth values in the next structure, and that
`s (n + 1)` contains `c n`. Then the union of the chain has a full truth class. -/
theorem FrameSyntax.exists_union {S : FrameSyntax L} {F : ∀ n, Frame (c n)}
    (hF : ∀ n, S.Defines (F n)) (h : ∀ n, (F n).Good) {s : ∀ n, Set (c n)} {U : ∀ n, c n → Prop}
    (hU : ∀ n, (F n).IsTruthFor (s n) (U n)) (hk : ∀ n i, ∀ u ∈ s n, (F n).kid i u ∈ s n)
    (hs : ∀ n x, c.step n x ∈ s (n + 1))
    (hc : ∀ n x, (F n).shape x ∈ s n → (U (n + 1) (c.step n x) ↔ U n x)) {G : Frame c.Union}
    (hG : S.Defines G) : ∃ V, G.IsFullTruth V := by
  have ho (n) : (F n).IsMap G (c.of n) := (hF n).isMap hG (c.toUnion n)
  -- the sentences with a shape in `s m` keep their truth value
  have hmap {m n} (hmn : m ≤ n) (x : c m) (hx : (F m).shape x ∈ s m) :
      (F n).shape (c.map hmn x) ∈ s n ∧ (U n (c.map hmn x) ↔ U m x) := by
    induction n, hmn using Nat.le_induction with
    | base => simpa using hx
    | succ n hmn ih =>
      rw [c.map_succ hmn, ((hF n).isMap (hF (n + 1)) (c.step n)).shape]
      exact ⟨hs n _, (hc n _ ih.1).trans ih.2⟩
  let V (z : c.Union) : Prop := ∃ n x, z = c.of n x ∧ (F n).shape x ∈ s n ∧ U n x
  have hV {n} {x : c n} (hx : (F n).shape x ∈ s n) : V (c.of n x) ↔ U n x := by
    refine ⟨fun ⟨m, y, hy, hys, hyU⟩ ↦ ?_, fun hxU ↦ ⟨n, x, rfl, hx, hxU⟩⟩
    have hm := le_max_left m n
    have hn := le_max_right m n
    have hxy : c.map hn x = c.map hm y :=
      Tarski.Structure.EmbeddingClass.map_inj (c.of _) (by simpa using hy)
    rw [← (hmap hn x hx).2, hxy, (hmap hm y hys).2]
    exact hyU
  -- every element of the union appears late enough with a shape in one of the sets `s m`
  have hex (n) (z : c.Union) : ∃ m, ∃ _ : n ≤ m, ∃ x, z = c.of m x ∧ (F m).shape x ∈ s m := by
    obtain ⟨m, hm, x, rfl⟩ := c.exists_eq_of_le n z
    refine ⟨m + 1, by omega, c.map m.le_succ x, by simp, ?_⟩
    rw [((hF m).isMap (hF (m + 1)) (c.map m.le_succ)).shape, c.map_succ le_rfl]
    exact hs m _
  refine ⟨V, fun {z} hz ↦ ?_, fun {z} hz hp ↦ ?_, fun {z} hz ↦ ?_⟩
  · obtain ⟨n, -, x, rfl, hx⟩ := hex 0 z
    have hsx := ((ho n).sent x).mp hz
    rw [(ho n).neg, hV hx, hV (by rwa [(h n).shape_neg hsx]), (hU n).neg_iff hsx]
  · obtain ⟨n, -, x, rfl, hx⟩ := hex 0 z
    have hsx := ((ho n).sent x).mp hz
    have hpx := ((ho n).pos x).mp hp
    constructor
    · intro hVx
      obtain ⟨y, hxy, hy⟩ := ((hU n).pos_iff hsx hx hpx).mp ((hV hx).mp hVx)
      obtain ⟨i, hi⟩ := (h n).shape_sub hsx hxy
      exact ⟨c.of n y, ((ho n).sub x y).mpr hxy, (hV (hi ▸ hk n i _ hx)).mpr hy⟩
    · rintro ⟨w, hw, hVw⟩
      obtain ⟨m, hnm, y, rfl, hy⟩ := hex n w
      have hx' := hmap hnm x hx
      rw [← c.of_map hnm x] at hz hp hw ⊢
      exact (hV hx'.1).mpr <| ((hU m).pos_iff (((ho m).sent _).mp hz) hx'.1
        (((ho m).pos _).mp hp)).mpr ⟨y, ((ho m).sub _ _).mp hw, (hV hy).mp hVw⟩
  · obtain ⟨n, -, x, rfl, hx⟩ := hex 0 z
    rw [hV hx, (hU n).tr_iff (((ho n).dom x).mp hz), (ho n).tr]

end Union

/-! ### The construction of the chain -/

/-- A stage of the construction: a structure that is elementarily equivalent to `A`, the frame that
the formulas `S` define in it, and a set `U` that satisfies Tarski's clause for all sentences whose
shape belongs to `s`. -/
structure FrameSyntax.Stage {L : Language.{u}} [L.Eq] (S : FrameSyntax L) (A : Type u) [Nonempty A]
    [Tarski.Structure L A] where
  /-- The structure. -/
  carrier : Type u
  [nonempty : Nonempty carrier]
  [struc : Tarski.Structure L carrier]
  [structureEq : Tarski.Structure.Eq L carrier]
  equiv : carrier ≡ₑ[L] A
  /-- The frame. -/
  F : Frame carrier
  defines : S.Defines F
  good : F.Good
  /-- The shapes that have been treated. -/
  s : Set carrier
  /-- The true sentences. -/
  U : carrier → Prop
  isTruthFor : F.IsTruthFor s U
  kid_mem : ∀ i, ∀ u ∈ s, F.kid i u ∈ s

attribute [instance] FrameSyntax.Stage.nonempty FrameSyntax.Stage.struc
  FrameSyntax.Stage.structureEq

/-- Every stage has a next one, in which all shapes of the old structure have been treated. -/
theorem FrameSyntax.Stage.exists_next {L : Language.{u}} [L.Eq] {S : FrameSyntax L} {A : Type u}
    [Nonempty A] [Tarski.Structure L A]
    (hS : ∀ (B : Type u) [Nonempty B] [Tarski.Structure L B] [Tarski.Structure.Eq L B],
      (B ≡ₑ[L] A) → ∃ F : Frame B, S.Defines F ∧ F.Good) (X : S.Stage A) :
    ∃ (Y : S.Stage A) (j : X.carrier ≼ₑ[L] Y.carrier), (∀ x, j x ∈ Y.s) ∧
      ∀ x, X.F.shape x ∈ X.s → (Y.U (j x) ↔ X.U x) := by
  classical
  -- an ultrafilter that contains, for every `b`, the set of the finite sets with the element `b`
  let 𝓤 : Ultrafilter (Finset X.carrier) := Ultrafilter.of Filter.atTop
  have h𝓤 (b : X.carrier) : ∀ᶠ t : Finset X.carrier in 𝓤, b ∈ t :=
    Ultrafilter.of_le _ <| (Filter.eventually_ge_atTop {b}).mono fun _ ↦ by simp
  let j := Ultrapower.const L X.carrier 𝓤
  have hB : Ultrapower L X.carrier 𝓤 ≡ₑ[L] A :=
    (Tarski.Structure.ElementaryEquiv.of_elementarySubstructure j).symm.trans X.equiv
  obtain ⟨G, hG, hGood⟩ := hS _ hB
  obtain ⟨V, hV, hVU⟩ := X.defines.exists_ultrapower X.good X.isTruthFor X.kid_mem h𝓤 hG
  exact ⟨⟨_, hB, G, hG, hGood, Set.range j, V, hV, by
    rintro i _ ⟨u, rfl⟩
    exact ⟨_, ((X.defines.isMap hG j).kid i u).symm⟩⟩, j, fun x ↦ ⟨x, rfl⟩, hVU⟩

/-- There is an elementary chain whose first structure is elementarily equivalent to `A` and whose
union has a full truth class. -/
theorem FrameSyntax.exists_chain {L : Language.{u}} [L.Eq] {S : FrameSyntax L} {A : Type u}
    [Nonempty A] [Tarski.Structure L A] [Tarski.Structure.Eq L A]
    (hS : ∀ (B : Type u) [Nonempty B] [Tarski.Structure L B] [Tarski.Structure.Eq L B],
      (B ≡ₑ[L] A) → ∃ F : Frame B, S.Defines F ∧ F.Good) :
    ∃ (c : ElementaryChain.{u} L) (_ : ∀ n, Nonempty (c n))
      (_ : ∀ n, Tarski.Structure.Eq L (c n)), (c 0 ≡ₑ[L] A) ∧
        ∀ G : Frame c.Union, S.Defines G → ∃ V, G.IsFullTruth V := by
  obtain ⟨F, hF, hG⟩ := hS A (.refl A)
  obtain ⟨U, hU⟩ := hG.exists_isTruthFor_empty
  choose next emb hs hc using Stage.exists_next hS
  -- the sequence of the stages; no shape has been treated in the first one
  obtain ⟨X, j, hs, hc⟩ : ∃ (X : ℕ → S.Stage A) (j : ∀ n, (X n).carrier ≼ₑ[L] (X (n + 1)).carrier),
      (∀ n x, j n x ∈ (X (n + 1)).s) ∧
        ∀ n x, (X n).F.shape x ∈ (X n).s → ((X (n + 1)).U (j n x) ↔ (X n).U x) :=
    ⟨Nat.rec ⟨A, .refl A, F, hF, hG, ∅, U, hU, fun _ _ h ↦ h.elim⟩ fun _ ↦ next,
      fun _ ↦ emb _, fun _ ↦ hs _, fun _ ↦ hc _⟩
  exact ⟨{ chain n := (X n).carrier, step := j }, fun n ↦ (X n).nonempty,
    fun n ↦ (X n).structureEq, (X 0).equiv, fun _ ↦
      exists_union _ (fun n ↦ (X n).defines) (fun n ↦ (X n).good) (fun n ↦ (X n).isTruthFor)
        (fun n ↦ (X n).kid_mem) hs hc⟩

/-- **Extension of a partial truth class.** Let `S` be formulas that define a good frame in every
structure that is elementarily equivalent to `A`. Then there is a structure `B` that is elementarily
equivalent to `A` and in which the partial truth class extends to a full one. -/
theorem exists_isFullTruth {L : Language.{u}} [L.Eq] {A : Type u} [Nonempty A]
    [Tarski.Structure L A] [Tarski.Structure.Eq L A] (S : FrameSyntax L)
    (hS : ∀ (B : Type u) [Nonempty B] [Tarski.Structure L B] [Tarski.Structure.Eq L B],
      (B ≡ₑ[L] A) → ∃ F : Frame B, S.Defines F ∧ F.Good) :
    ∃ (B : Type u) (_ : Nonempty B) (_ : Tarski.Structure L B) (_ : Tarski.Structure.Eq L B),
      (B ≡ₑ[L] A) ∧ ∃ F : Frame B, S.Defines F ∧ F.Good ∧ ∃ U : B → Prop, F.IsFullTruth U := by
  obtain ⟨c, _, _, h₀, hc⟩ := FrameSyntax.exists_chain hS
  have hB : c.Union ≡ₑ[L] A :=
    (Tarski.Structure.ElementaryEquiv.of_elementarySubstructure (c.toUnion 0)).symm.trans h₀
  obtain ⟨G, hG, hGood⟩ := hS c.Union hB
  exact ⟨c.Union, inferInstance, inferInstance, inferInstance, hB, G, hG, hGood, hc G hG⟩

end P0026
