/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import TauCeti.ModelTheory.OMinimal.Basic
import Mathlib.Data.Set.Piecewise
import Mathlib.Logic.Equiv.Fin.Rotate
import Formalized.Common.OMinimalSupport

/-!
# O-minimal structures: lemmas of TauCeti that are newer than the version used here

Copied from TauCeti (<https://github.com/TauCetiProject/TauCeti>, Apache-2.0), commit `cbc82c39`,
file `TauCeti/ModelTheory/OMinimal/Basic.lean`. This project uses the version `v4.37.0` of TauCeti.
Its file `TauCeti/ModelTheory/OMinimal/Basic.lean` has the definitions and the first half of the
lemmas. This file has the declarations that were added later: definable functions with values in
`R` (`TauCeti.OMinimalStructure.DefinableFunOn`), quantifiers over one variable, and the number of
elements of the fibres. Only the proof of `definableMapOn_iff_forall_definableFunOn` was adapted,
because the definitions are in another file. The file can be deleted when the project moves to a
newer version.
-/

public section

open Set

namespace TauCeti

namespace OMinimalStructure

variable {R : Type*} [LinearOrder R] (S : OMinimalStructure R) {m n k : ℕ}

section Coordinate

variable {S}

/-- Implication between definable conditions is definable. -/
theorem Definable.setOf_imp {p q : (Fin n → R) → Prop} (hp : S.Definable n {x | p x})
    (hq : S.Definable n {x | q x}) : S.Definable n {x | p x → q x} := by
  simpa only [imp_iff_not_or, ofPred_or, ← compl_ofPred] using hp.compl.union hq

/-- For a definable `s`, the condition `Fin.cons (x i) (x ∘ ι) ∈ s` on `x` is definable: coordinate
`i` of `x` is used as the height and the coordinates `ι` as the point of the base. -/
theorem Definable.setOf_cons_comp_mem {s : Set (Fin (n + 1) → R)} (hs : S.Definable (n + 1) s)
    (i : Fin m) (ι : Fin n → Fin m) :
    S.Definable m {x | (Fin.cons (x i) (x ∘ ι) : Fin (n + 1) → R) ∈ s} := by
  simpa only [preimage, Fin.comp_cons] using hs.preimage_comp (Fin.cons i ι)

/-- Existential quantification over one variable, placed in coordinate `0`, preserves
definability. -/
theorem Definable.exists_cons {p : (Fin (n + 1) → R) → Prop} (hp : S.Definable (n + 1) {z | p z}) :
    S.Definable n {x | ∃ t : R, p (Fin.cons t x)} := by
  convert hp.image_tail using 1
  ext x
  simp only [mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨Fin.cons t x, ht, Fin.tail_cons (α := fun _ => R) t x⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z 0, by rwa [Fin.cons_self_tail]⟩

/-- Universal quantification over one variable, placed in coordinate `0`, preserves
definability. -/
theorem Definable.forall_cons {p : (Fin (n + 1) → R) → Prop} (hp : S.Definable (n + 1) {z | p z}) :
    S.Definable n {x | ∀ t : R, p (Fin.cons t x)} := by
  have h : S.Definable (n + 1) {z | ¬ p z} := by simpa only [← compl_ofPred] using hp.compl
  simpa only [compl_ofPred, not_exists, not_not] using h.exists_cons.compl

end Coordinate

section Points

variable {S}

variable (S) in
/-- The set where a coordinate is smaller than a given element is definable. -/
@[simp]
theorem definable_setOf_lt_const (i : Fin n) (c : R) : S.Definable n {x | x i < c} := by
  have h : S.Definable 1 {y | y 0 < c} := S.definable_one_iff.2 ⟨∅, {(⊥, (c : WithTop R))}, by
    ext; simp⟩
  simpa [preimage] using h.preimage_comp fun _ => i

variable (S) in
/-- The set where a coordinate is larger than a given element is definable. -/
@[simp]
theorem definable_setOf_const_lt (i : Fin n) (c : R) : S.Definable n {x | c < x i} := by
  have h : S.Definable 1 {y | c < y 0} := S.definable_one_iff.2 ⟨∅, {((c : WithBot R), ⊤)}, by
    ext; simp⟩
  simpa [preimage] using h.preimage_comp fun _ => i

/-- Fixing the value of coordinate `0` preserves definability. -/
theorem Definable.setOf_cons_const {p : (Fin (n + 1) → R) → Prop}
    (hp : S.Definable (n + 1) {z | p z}) (c : R) : S.Definable n {x | p (Fin.cons c x)} := by
  simpa using ((S.definable_setOf_eq_const 0 c).inter hp).exists_cons (p := fun z => z 0 = c ∧ p z)

/-- For a definable `s`, the points `x` whose vertical fibre `{t | Fin.cons t x ∈ s}` has at least
`k` elements form a definable set. -/
theorem Definable.setOf_le_encard {s : Set (Fin (n + 1) → R)}
    (hs : S.Definable (n + 1) s) (k : ℕ) :
    S.Definable n {x | (k : ℕ∞) ≤ {t : R | (Fin.cons t x : Fin (n + 1) → R) ∈ s}.encard} := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    have h := (hs.inter (ih ((hs.setOf_cons_comp_mem 0 fun j => j.succ.succ).inter
      (S.definable_setOf_lt 1 0)))).exists_cons
    convert h using 1
    ext x
    simp only [natCast_add_one_le_encard_iff_exists_mem, mem_ofPred_eq, Function.comp_def,
      Fin.cons_zero, Fin.cons_one, Fin.cons_succ, inter_def, mem_Ioi]

/-- For a definable `s`, the points `x` whose vertical fibre `{t | Fin.cons t x ∈ s}` has exactly
`k` elements form a definable set. -/
theorem Definable.setOf_encard_eq {s : Set (Fin (n + 1) → R)}
    (hs : S.Definable (n + 1) s) (k : ℕ) :
    S.Definable n {x | {t : R | (Fin.cons t x : Fin (n + 1) → R) ∈ s}.encard = k} := by
  convert (hs.setOf_le_encard k).diff (hs.setOf_le_encard (k + 1)) using 1
  ext x
  rw [Set.mem_sdiff, mem_ofPred_eq, mem_ofPred_eq, mem_ofPred_eq, Nat.cast_add_one,
    ENat.add_one_le_iff (ENat.natCast_ne_top k), not_lt, and_comm, ← le_antisymm_iff]

end Points

namespace DefinableMapOn

variable {S} {f g : (Fin m → R) → Fin k → R} {A B : Set (Fin m → R)}

/-- A map definable on two sets is definable on their union. -/
theorem union (hA : S.DefinableMapOn f A) (hB : S.DefinableMapOn f B) :
    S.DefinableMapOn f (A ∪ B) := by
  rw [definableMapOn_def, image_union]
  exact hA.definable_graph.union hB.definable_graph

/-- A map definable and injective on `A` has a left inverse on `A` that is definable on the image
of `A`. -/
theorem exists_leftInvOn [Nonempty R] (hf : S.DefinableMapOn f A) (hinj : InjOn f A) :
    ∃ g : (Fin k → R) → Fin m → R, S.DefinableMapOn g (f '' A) ∧ LeftInvOn g f A := by
  have hg := hinj.leftInvOn_invFunOn
  refine ⟨Function.invFunOn f A, ?_, hg⟩
  -- The graph of the left inverse is the graph of `f` with the two blocks exchanged.
  rw [definableMapOn_def, image_image]
  convert hf.definable_graph.preimage_comp (finAddFlip (m := m) (n := k)) using 1
  have hflip (x : Fin m → R) (y : Fin k → R) (z : Fin (k + m) → R) :
      Fin.append x y = z ∘ finAddFlip ↔ Fin.append y x = z := by
    simp [funext_iff, Fin.forall_fin_add, and_comm]
  ext z
  simp only [mem_image, mem_preimage, hflip]
  exact exists_congr fun x => and_congr_right fun hx => by rw [hg hx]

end DefinableMapOn


/-- A map definable on `A`, read as a map on the cylinder over `A` that does not depend on
coordinate `0`, is definable on that cylinder. -/
theorem DefinableMapOn.comp_tail {S : OMinimalStructure R} {f : (Fin m → R) → Fin k → R}
    {A : Set (Fin m → R)} (hf : S.DefinableMapOn f A) :
    S.DefinableMapOn (fun x => f (Fin.tail x)) {x : Fin (m + 1) → R | Fin.tail x ∈ A} := by
  simpa only [Function.comp_def, Fin.tail_def] using
    hf.comp (definableMapOn_precomp hf.definable.setOf_tail_mem Fin.succ) fun _ hx => hx

/-! ### Definable functions -/

section Functions

variable {S} {A : Set (Fin m → R)}

variable (S) in
/-- An `R`-valued function `f` on `Rᵐ` is **definable on** `A` when its graph
`{Fin.append x (fun _ => f x) | x ∈ A}` is a definable subset of `Rᵐ⁺¹`, that is, when the map
`Rᵐ → R¹` it defines is definable on `A`. -/
def DefinableFunOn (f : (Fin m → R) → R) (A : Set (Fin m → R)) : Prop :=
  S.DefinableMapOn (fun x (_ : Fin 1) => f x) A

/-- A function is definable on `A` exactly when the map into `R¹` it defines is. -/
theorem definableFunOn_def {f : (Fin m → R) → R} :
    S.DefinableFunOn f A ↔ S.DefinableMapOn (fun x (_ : Fin 1) => f x) A :=
  Iff.rfl

/-- A function is definable on `A` exactly when its graph, read with the value as the last
coordinate, is definable. -/
theorem definableFunOn_iff {f : (Fin m → R) → R} :
    S.DefinableFunOn f A ↔
      S.Definable (m + 1) {z | Fin.init z ∈ A ∧ z (Fin.last m) = f (Fin.init z)} := by
  rw [definableFunOn_def, definableMapOn_def]
  convert Iff.rfl using 2
  ext z
  simp only [Fin.append_right_eq_snoc, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨hz, hzf⟩
    exact ⟨Fin.init z, hz, by rw [← hzf, Fin.snoc_init_self]⟩
  · rintro ⟨x, hx, rfl⟩
    simpa using hx

/-- A function is definable on `A` exactly when its graph, read with the value as coordinate `0`, is
definable. -/
theorem definableFunOn_iff_tail {f : (Fin m → R) → R} {A : Set (Fin m → R)} :
    S.DefinableFunOn f A ↔
      S.Definable (m + 1) {z | Fin.tail z ∈ A ∧ z 0 = f (Fin.tail z)} := by
  rw [definableFunOn_iff, ← definable_preimage_comp_equiv_iff (finRotate (m + 1))]
  have h (z : Fin (m + 1) → R) : Fin.init (z ∘ finRotate (m + 1)) = Fin.tail z := by
    ext i
    simp [Fin.init, Fin.tail]
  simp [preimage, h]

/-- Every function is definable on the empty set. -/
@[simp]
theorem definableFunOn_empty (f : (Fin m → R) → R) : S.DefinableFunOn f ∅ :=
  definableFunOn_def.mpr <| definableMapOn_empty _

namespace DefinableFunOn

variable {f g : (Fin m → R) → R} {B : Set (Fin m → R)}

/-- The domain of a definable function is definable. -/
theorem definable (hf : S.DefinableFunOn f A) : S.Definable m A :=
  (definableFunOn_def.mp hf).definable

/-- Functions that agree on `A` are definable on `A` together. -/
theorem congr (hf : S.DefinableFunOn f A) (hfg : EqOn f g A) : S.DefinableFunOn g A :=
  definableFunOn_def.mpr <| (definableFunOn_def.mp hf).congr fun _ hx => funext fun _ => hfg hx

/-- A function definable on `A` is definable on every definable subset of `A`. -/
theorem mono (hf : S.DefinableFunOn f A) (hB : S.Definable m B) (hBA : B ⊆ A) :
    S.DefinableFunOn f B :=
  definableFunOn_def.mpr <| (definableFunOn_def.mp hf).mono hB hBA

/-- A function definable on two sets is definable on their union. -/
theorem union (hA : S.DefinableFunOn f A) (hB : S.DefinableFunOn f B) :
    S.DefinableFunOn f (A ∪ B) :=
  definableFunOn_def.mpr <| (definableFunOn_def.mp hA).union (definableFunOn_def.mp hB)

/-- The image of the domain of a definable function, read as a subset of `R¹`, is definable. -/
theorem definable_image (hf : S.DefinableFunOn f A) : S.Definable 1 {y | y 0 ∈ f '' A} := by
  convert (definableFunOn_def.mp hf).definable_image using 1
  ext y
  constructor
  · rintro ⟨x, hx, hxy⟩
    exact ⟨x, hx, funext fun i => by rw [Subsingleton.elim i 0]; exact hxy⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩

/-- The preimage of a definable subset of `R` under a function definable on `A`, taken within
`A`, is definable. -/
theorem definable_inter_preimage (hf : S.DefinableFunOn f A) {B : Set R}
    (hB : S.Definable 1 {y | y 0 ∈ B}) : S.Definable m (A ∩ f ⁻¹' B) :=
  (definableFunOn_def.mp hf).definable_inter_preimage hB

/-- The composite of a definable function with a definable map is definable. -/
theorem comp {g : (Fin k → R) → R} {f : (Fin m → R) → Fin k → R} {B : Set (Fin k → R)}
    (hg : S.DefinableFunOn g B) (hf : S.DefinableMapOn f A) (hfA : MapsTo f A B) :
    S.DefinableFunOn (g ∘ f) A :=
  definableFunOn_def.mpr <| (definableFunOn_def.mp hg).comp hf hfA

/-- A function definable on `A`, read as a function on the cylinder over `A` that does not depend on
coordinate `0`, is definable on that cylinder. -/
theorem comp_tail (hf : S.DefinableFunOn f A) :
    S.DefinableFunOn (fun x => f (Fin.tail x)) {x : Fin (m + 1) → R | Fin.tail x ∈ A} :=
  definableFunOn_def.mpr (definableFunOn_def.mp hf).comp_tail

/-- A function definable on `A`, applied to a selection `z ∘ ι` of coordinates of `z`, is definable
on the set of `z` with `z ∘ ι ∈ A`. -/
theorem comp_reindex {l : ℕ} (hf : S.DefinableFunOn f A) (ι : Fin m → Fin l) :
    S.DefinableFunOn (fun z => f (z ∘ ι)) {z | z ∘ ι ∈ A} :=
  hf.comp (definableMapOn_precomp (hf.definable.preimage_comp ι) ι) fun _ hz => hz

end DefinableFunOn

/-- A coordinate function `x ↦ x i` is definable on every definable set. -/
theorem definableFunOn_apply (hA : S.Definable m A) (i : Fin m) :
    S.DefinableFunOn (fun x => x i) A :=
  definableFunOn_def.mpr <| (definableMapOn_precomp hA fun _ => i).congr fun _ _ => rfl

/-- A constant function is definable on every definable set. -/
theorem definableFunOn_const (hA : S.Definable m A) (c : R) :
    S.DefinableFunOn (fun _ => c) A :=
  definableFunOn_def.mpr <| definableMapOn_const hA fun _ => c

/-- A function definable on `A` agrees on `A` with a function definable on the whole space, namely
its extension by a constant. -/
theorem DefinableFunOn.exists_eqOn_univ {f : (Fin m → R) → R} (hf : S.DefinableFunOn f A) :
    ∃ g, S.DefinableFunOn g univ ∧ EqOn g f A := by
  classical
  obtain h | ⟨⟨x₀⟩⟩ := isEmpty_or_nonempty (Fin m → R)
  · exact ⟨f, by simp [univ_eq_empty_iff.2 h], eqOn_refl f A⟩
  refine ⟨A.piecewise f fun _ => f x₀, ?_, piecewise_eqOn A f _⟩
  rw [← union_compl_self A]
  exact (hf.congr (piecewise_eqOn A f _).symm).union
    ((definableFunOn_const hf.definable.compl (f x₀)).congr (piecewise_eqOn_compl A f _).symm)

/-- A function `R → R` definable on a subset `A` of the line agrees on `A` with a function definable
on the whole line. This is the form of `DefinableFunOn.exists_eqOn_univ` for functions of one
variable. -/
theorem DefinableFunOn.exists_eqOn_univ_one {A : Set R} {f : R → R}
    (hf : S.DefinableFunOn (fun x : Fin 1 → R => f (x 0)) {x | x 0 ∈ A}) :
    ∃ g : R → R, S.DefinableFunOn (fun x : Fin 1 → R => g (x 0)) univ ∧ EqOn g f A := by
  obtain ⟨g, hg, hgf⟩ := hf.exists_eqOn_univ
  have hx (x : Fin 1 → R) : (fun _ => x 0) = x := funext fun i => by rw [Subsingleton.elim i 0]
  exact ⟨fun t => g fun _ => t, by simpa only [hx] using hg, fun t ht => hgf (x := fun _ => t) ht⟩

/-- For a definable `s` there is a definable function whose value at `x` is the least element of the
vertical fibre `{t | Fin.cons t x ∈ s}` whenever this fibre has a least element. -/
theorem Definable.exists_isLeast_fiber [Nonempty R] {s : Set (Fin (n + 1) → R)}
    (hs : S.Definable (n + 1) s) :
    ∃ f : (Fin n → R) → R, S.DefinableFunOn f univ ∧
      ∀ x : Fin n → R, (∃ t, IsLeast {t : R | (Fin.cons t x : Fin (n + 1) → R) ∈ s} t) →
        IsLeast {t : R | (Fin.cons t x : Fin (n + 1) → R) ∈ s} (f x) := by
  choose! f hf using fun (x : Fin n → R)
    (h : ∃ t, IsLeast {t : R | (Fin.cons t x : Fin (n + 1) → R) ∈ s} t) => h
  have hdef : S.DefinableFunOn f
      {x | ∃ t, IsLeast {t : R | (Fin.cons t x : Fin (n + 1) → R) ∈ s} t} := by
    rw [definableFunOn_iff_tail]
    convert hs.inter (((hs.setOf_cons_comp_mem 0 fun j => j.succ.succ).setOf_imp
      (S.definable_setOf_le 1 0)).forall_cons) using 1
    ext z
    obtain ⟨t, x, rfl⟩ : ∃ t x, z = Fin.cons t x := ⟨z 0, Fin.tail z, (Fin.cons_self_tail z).symm⟩
    simp only [mem_ofPred_eq, mem_inter_iff, Fin.tail_cons, Fin.cons_zero, Fin.cons_one,
      Function.comp_def, Fin.cons_succ]
    refine ⟨fun ⟨hx, ht⟩ => ht ▸ hf x hx, fun h => ?_⟩
    have ht : IsLeast {t : R | (Fin.cons t x : Fin (n + 1) → R) ∈ s} t := ⟨h.1, fun r => h.2 r⟩
    exact ⟨⟨t, ht⟩, ht.unique (hf x ⟨t, ht⟩)⟩
  obtain ⟨g, hg, hgf⟩ := hdef.exists_eqOn_univ
  exact ⟨g, hg, fun x hx => hgf hx ▸ hf x hx⟩

/-- Each coordinate of a map definable on `A` is definable on `A`. -/
theorem DefinableMapOn.definableFunOn_apply {f : (Fin m → R) → Fin k → R}
    (hf : S.DefinableMapOn f A) (i : Fin k) : S.DefinableFunOn (fun x => f x i) A :=
  definableFunOn_def.mpr <|
    ((definableMapOn_precomp (S.definable_univ k) fun _ => i).comp hf (mapsTo_univ _ _)).congr
      fun _ _ => rfl

/-- On a definable set, a map into `Rᵏ` is definable exactly when each of its coordinates is.
The definability of `A` is needed only for `k = 0`, where the coordinate condition is empty. -/
theorem definableMapOn_iff_forall_definableFunOn {f : (Fin m → R) → Fin k → R}
    (hA : S.Definable m A) :
    S.DefinableMapOn f A ↔ ∀ i, S.DefinableFunOn (fun x => f x i) A := by
  refine ⟨fun hf i => hf.definableFunOn_apply i, fun hf => ?_⟩
  -- The graph of `f` lies over `A`, and its part over the coordinates of `A` and the `i`-th
  -- value coordinate is the graph of the `i`-th coordinate function.
  let ι (i : Fin k) : Fin (m + 1) → Fin (m + k) :=
    Fin.append (Fin.castAdd k) fun _ => Fin.natAdd m i
  rw [definableMapOn_def]
  convert (hA.preimage_comp (Fin.castAdd k)).inter
    (Definable.iInter fun i => (definableMapOn_def.mp (definableFunOn_def.mp (hf i))).preimage_comp
      (ι i)) using 1
  ext z
  simp only [mem_image, mem_inter_iff, mem_preimage, mem_iInter]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨by simpa [Function.comp_def] using hx, fun i => ⟨x, hx, funext fun j => ?_⟩⟩
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp [ι]
  · rintro ⟨hz, hzf⟩
    refine ⟨z ∘ Fin.castAdd k, hz, funext fun j => ?_⟩
    refine Fin.addCases (fun j => by simp) (fun i => ?_) j
    obtain ⟨x, -, hx⟩ := hzf i
    have hxz : x = z ∘ Fin.castAdd k := funext fun j => by
      simpa [ι] using congrFun hx (Fin.castAdd 1 j)
    simpa [ι, hxz] using congrFun hx (Fin.natAdd m 0)

/-- Two functions definable on `A` are the coordinates of a map into `R²` definable on `A`. -/
theorem DefinableFunOn.definableMapOn_vecCons {f₁ f₂ : (Fin m → R) → R}
    (hf₁ : S.DefinableFunOn f₁ A) (hf₂ : S.DefinableFunOn f₂ A) :
    S.DefinableMapOn (fun x => ![f₁ x, f₂ x]) A :=
  (definableMapOn_iff_forall_definableFunOn hf₁.definable).mpr fun i => by fin_cases i <;> simpa

/-- Adjoining a function definable on `A`, as the new coordinate `0`, to a map definable on `A`
gives a map definable on `A`. -/
theorem DefinableFunOn.definableMapOn_finCons {f : (Fin m → R) → R} {g : (Fin m → R) → Fin k → R}
    (hf : S.DefinableFunOn f A) (hg : S.DefinableMapOn g A) :
    S.DefinableMapOn (fun x => (Fin.cons (f x) (g x) : Fin (k + 1) → R)) A :=
  (definableMapOn_iff_forall_definableFunOn hf.definable).mpr <|
    Fin.cases (by simpa using hf) fun i => by simpa using hg.definableFunOn_apply i

/-- Two maps definable on `A` are the blocks of a map definable on `A`, read in `Fin.append`
coordinates. -/
theorem DefinableMapOn.append {l : ℕ} {f : (Fin m → R) → Fin k → R} {g : (Fin m → R) → Fin l → R}
    (hf : S.DefinableMapOn f A) (hg : S.DefinableMapOn g A) :
    S.DefinableMapOn (fun x => Fin.append (f x) (g x)) A :=
  (definableMapOn_iff_forall_definableFunOn hf.definable).mpr <| Fin.addCases
    (fun i => by simpa using hf.definableFunOn_apply i)
    fun i => by simpa using hg.definableFunOn_apply i

/-- The vertical fibre `{t | Fin.cons t y ∈ s}` of a definable set over a point `y`, read as a
subset of `R¹`, is definable. -/
theorem Definable.setOf_cons_mem {s : Set (Fin (n + 1) → R)} (hs : S.Definable (n + 1) s)
    (y : Fin n → R) : S.Definable 1 {x | (Fin.cons (x 0) y : Fin (n + 1) → R) ∈ s} := by
  have huniv := S.definable_univ 1
  simpa [preimage] using ((definableFunOn_apply huniv 0).definableMapOn_finCons
    (definableMapOn_const huniv y)).definable_inter_preimage hs

/-- The part of `A` where one function definable on `A` is smaller than another is definable. -/
theorem DefinableFunOn.definable_inter_setOf_lt {f₁ f₂ : (Fin m → R) → R}
    (hf₁ : S.DefinableFunOn f₁ A) (hf₂ : S.DefinableFunOn f₂ A) :
    S.Definable m (A ∩ {x | f₁ x < f₂ x}) := by
  simpa [preimage] using
    (hf₁.definableMapOn_vecCons hf₂).definable_inter_preimage (S.definable_setOf_lt 0 1)

/-- The part of `A` where two functions definable on `A` agree is definable. -/
theorem DefinableFunOn.definable_inter_setOf_eq {f₁ f₂ : (Fin m → R) → R}
    (hf₁ : S.DefinableFunOn f₁ A) (hf₂ : S.DefinableFunOn f₂ A) :
    S.Definable m (A ∩ {x | f₁ x = f₂ x}) := by
  simpa [preimage] using
    (hf₁.definableMapOn_vecCons hf₂).definable_inter_preimage (S.definable_setOf_eq 2 0 1)

/-- For a function `f` definable on the line, `f x < f y` is a definable condition on `(x, y)`. -/
theorem DefinableFunOn.definable_setOf_map_lt_map {f : R → R}
    (hf : S.DefinableFunOn (fun x : Fin 1 → R => f (x 0)) univ) :
    S.Definable 2 {x | f (x 0) < f (x 1)} := by
  have hcoord (i : Fin 2) : S.DefinableFunOn (fun x : Fin 2 → R => f (x i)) univ :=
    hf.comp (definableMapOn_precomp (S.definable_univ 2) fun _ => i) (mapsTo_univ _ _)
  simpa using (hcoord 0).definable_inter_setOf_lt (hcoord 1)

/-- A binary operation on `R` is definable on `R²` exactly when its graph
`{x ∈ R³ | x 2 = g (x 0) (x 1)}`, with the value in coordinate `2`, is definable. -/
theorem definableFunOn_univ_iff_definable_graph {g : R → R → R} :
    S.DefinableFunOn (fun y : Fin 2 → R => g (y 0) (y 1)) univ ↔
      S.Definable 3 {x | x 2 = g (x 0) (x 1)} := by
  rw [definableFunOn_iff]
  convert Iff.rfl using 2
  simp [Fin.init]

/-- A binary operation whose graph is definable, applied to two functions definable on `A`,
gives a function definable on `A`. -/
theorem DefinableFunOn.comp₂ {g : R → R → R} {f₁ f₂ : (Fin m → R) → R}
    (hg : S.DefinableFunOn (fun y : Fin 2 → R => g (y 0) (y 1)) univ)
    (hf₁ : S.DefinableFunOn f₁ A) (hf₂ : S.DefinableFunOn f₂ A) :
    S.DefinableFunOn (fun x => g (f₁ x) (f₂ x)) A :=
  (hg.comp (hf₁.definableMapOn_vecCons hf₂) (mapsTo_univ _ _)).congr fun _ _ => by simp

/-- The sum of two functions definable on `A` is definable on `A`, provided the graph of addition
is definable. -/
theorem DefinableFunOn.add [Add R] (hadd : S.Definable 3 {x | x 2 = x 0 + x 1})
    {f g : (Fin m → R) → R} (hf : S.DefinableFunOn f A) (hg : S.DefinableFunOn g A) :
    S.DefinableFunOn (fun x => f x + g x) A :=
  (definableFunOn_univ_iff_definable_graph.mpr hadd).comp₂ hf hg

/-- The multiples `k • f` of a function `f` definable on `A` are definable on `A`, provided the
graph of addition is definable. -/
theorem DefinableFunOn.nsmul [AddMonoid R] (hadd : S.Definable 3 {x | x 2 = x 0 + x 1})
    {f : (Fin m → R) → R} (hf : S.DefinableFunOn f A) (k : ℕ) :
    S.DefinableFunOn (fun x => k • f x) A := by
  induction k with
  | zero => simpa using definableFunOn_const hf.definable 0
  | succ k ih => simpa only [succ_nsmul] using ih.add hadd hf

/-- The product of two functions definable on `A` is definable on `A`, provided the graph of
multiplication is definable. -/
theorem DefinableFunOn.mul [Mul R] (hmul : S.Definable 3 {x | x 2 = x 0 * x 1})
    {f g : (Fin m → R) → R} (hf : S.DefinableFunOn f A) (hg : S.DefinableFunOn g A) :
    S.DefinableFunOn (fun x => f x * g x) A :=
  (definableFunOn_univ_iff_definable_graph.mpr hmul).comp₂ hf hg

end Functions

end OMinimalStructure

end TauCeti
