module

public import Formalized.Common.SameType
public import Formalized.Common.UniformlyDefinable
public import Formalized.P0045.Model
public import Formalized.P0045.Space
public import Mathlib.ModelTheory.ElementarySubstructures
public import Mathlib.ModelTheory.Satisfiability

/-!
# P0045: the theory of generic coloured ultrametric spaces

* `P0045.lang`: the language with three relation symbols, one for each relation of `P0045.Space`.
  `P0045.Space.toStructure` and `P0045.ofStructure` pass from a space to a structure and back.
* **Back and forth** (`P0045.Space.PIso.realize_boundedFormula_iff`): a finite partial isomorphism
  between generic spaces that preserves the colours preserves all first-order formulas. For infinite
  families there is `P0045.sameType_of_pIso`.
* `P0045.T`: the complete theory of the countable generic space of `Formalized.P0045.Model`. All its
  models are generic coloured ultrametric spaces (`P0045.isSpace_of_model`,
  `P0045.isGeneric_of_model`), because the axioms are first-order. To see this we do not write down
  formulas, but use the closure properties of uniformly definable properties
  (`Formalized.Common.UniformlyDefinable`).
-/

@[expose] public section

namespace P0045

open Cardinal FirstOrder Language Structure Space

/-- The relation symbols of the language of coloured ultrametric spaces. -/
inductive Rel : ℕ → Type
  | le : Rel 2
  | E : Rel 3
  | R : Rel 2

/-- The language of coloured ultrametric spaces: a binary symbol for the order of the heights, a
ternary symbol for the relation that two points lie in the same ball of height `t`, and a binary
symbol for the relation that the ball of height `t` around a point is red. -/
def lang : Language.{0, 0} := ⟨fun _ => Empty, Rel⟩

/-- The symbol for the order of the heights. -/
abbrev leRel : lang.Relations 2 := Rel.le

/-- The symbol for the relation that two points lie in the same ball. -/
abbrev ERel : lang.Relations 3 := Rel.E

/-- The symbol for the red balls. -/
abbrev RRel : lang.Relations 2 := Rel.R

/-- The structure that is given by a coloured ultrametric space. -/
@[instance_reducible]
def Space.toStructure {X : Type*} (A : Space X) : lang.Structure X where
  funMap := fun f => nomatch f
  RelMap := fun r => match r with
    | .le => fun x => A.le (x 0) (x 1)
    | .E => fun x => A.E (x 0) (x 1) (x 2)
    | .R => fun x => A.R (x 0) (x 1)

/-- The relations of a structure in the language `P0045.lang`. -/
def ofStructure (X : Type*) [lang.Structure X] : Space X where
  le s t := RelMap leRel ![s, t]
  E t u v := RelMap ERel ![t, u, v]
  R u t := RelMap RRel ![u, t]

/-- A coloured ultrametric space is recovered from its structure. -/
theorem ofStructure_toStructure {X : Type*} (A : Space X) :
    letI := A.toStructure
    ofStructure X = A := rfl

section Realize

variable {X Y : Type*} [lang.Structure X] [lang.Structure Y]

/-- The symbol `leRel` stands for the order of the heights. -/
theorem relMap_le (x : Fin 2 → X) : RelMap leRel x ↔ (ofStructure X).le (x 0) (x 1) :=
  iff_of_eq (congrArg _ (funext fun | 0 => rfl | 1 => rfl))

/-- The symbol `ERel` stands for the relation that two points lie in the same ball. -/
theorem relMap_E (x : Fin 3 → X) : RelMap ERel x ↔ (ofStructure X).E (x 0) (x 1) (x 2) :=
  iff_of_eq (congrArg _ (funext fun | 0 => rfl | 1 => rfl | 2 => rfl))

/-- The symbol `RRel` stands for the red balls. -/
theorem relMap_R (x : Fin 2 → X) : RelMap RRel x ↔ (ofStructure X).R (x 0) (x 1) :=
  iff_of_eq (congrArg _ (funext fun | 0 => rfl | 1 => rfl))

/-- The language has no function symbols, so every term is a variable. -/
theorem realize_term_mem {G : Set (X × Y)} {ι : Type*} {v : ι → X} {v' : ι → Y}
    (h : ∀ i, (v i, v' i) ∈ G) (t : lang.Term ι) : (t.realize v, t.realize v') ∈ G := by
  cases t with
  | var i => exact h i
  | func f _ => exact nomatch f

/-- A partial isomorphism that preserves the colours preserves the relation symbols. -/
theorem Space.PIso.relMap_iff {G : Set (X × Y)} (hG : PIso (ofStructure X) (ofStructure Y) G)
    (hc : Coloured (ofStructure X) (ofStructure Y) G) {l : ℕ} (r : lang.Relations l)
    (y : Fin l → X) (y' : Fin l → Y) (h : ∀ i, (y i, y' i) ∈ G) :
    RelMap r y ↔ RelMap r y' := by
  cases r with
  | le => exact (relMap_le y).trans ((hG.le_iff _ (h 0) _ (h 1)).trans (relMap_le y').symm)
  | E => exact (relMap_E y).trans ((hG.E_iff _ (h 0) _ (h 1) _ (h 2)).trans (relMap_E y').symm)
  | R => exact (relMap_R y).trans ((hc _ (h 0) _ (h 1)).trans (relMap_R y').symm)

/-- **Back and forth.** A finite partial isomorphism between generic coloured ultrametric spaces
that preserves the colours preserves all formulas. -/
theorem Space.PIso.realize_boundedFormula_iff (hX : (ofStructure X).IsSpace)
    (hX' : (ofStructure X).IsGeneric) (hY : (ofStructure Y).IsSpace)
    (hY' : (ofStructure Y).IsGeneric) {ι : Type*} {n : ℕ} (φ : lang.BoundedFormula ι n) :
    ∀ {G : Set (X × Y)}, PIso (ofStructure X) (ofStructure Y) G →
      Coloured (ofStructure X) (ofStructure Y) G → ∀ (v : ι → X) (v' : ι → Y) (x : Fin n → X)
        (x' : Fin n → Y), (∀ i, (v i, v' i) ∈ G) → (∀ i, (x i, x' i) ∈ G) →
          (φ.Realize v x ↔ φ.Realize v' x') := by
  have hterm {n : ℕ} {G : Set (X × Y)} {v : ι → X} {v' : ι → Y} {x : Fin n → X} {x' : Fin n → Y}
      (hv : ∀ i, (v i, v' i) ∈ G) (hx : ∀ i, (x i, x' i) ∈ G) (t : lang.Term (ι ⊕ Fin n)) :
      (t.realize (Sum.elim v x), t.realize (Sum.elim v' x')) ∈ G :=
    realize_term_mem (Sum.rec hv hx) t
  induction φ with
  | falsum => exact fun _ _ _ _ _ _ _ _ => Iff.rfl
  | equal t₁ t₂ => exact fun hG _ v v' x x' hv hx => hG.eq_iff _ (hterm hv hx t₁) _ (hterm hv hx t₂)
  | rel r ts =>
    exact fun hG hc v v' x x' hv hx => hG.relMap_iff hc r _ _ fun i => hterm hv hx (ts i)
  | imp φ ψ ih₁ ih₂ =>
    exact fun hG hc v v' x x' hv hx =>
      imp_congr (ih₁ hG hc v v' x x' hv hx) (ih₂ hG hc v v' x x' hv hx)
  | all φ ih =>
    intro G hG hc v v' x x' hv hx
    rw [BoundedFormula.realize_all, BoundedFormula.realize_all]
    constructor
    · intro h b'
      obtain ⟨G', hGG', hG', hc', b, hb⟩ := hG.symm.forth hY hX hX' b'
      refine (ih hG'.symm (hc' hc.symm).symm v v' (Fin.snoc x b) (Fin.snoc x' b')
        (fun i => hGG' (hv i)) (Fin.lastCases ?_ fun i => ?_)).1 (h b)
      · simpa using hb
      · simpa using hGG' (hx i)
    · intro h b
      obtain ⟨G', hGG', hG', hc', b', hb⟩ := hG.forth hX hY hY' b
      refine (ih hG' (hc' hc) v v' (Fin.snoc x b) (Fin.snoc x' b')
        (fun i => hGG' (hv i)) (Fin.lastCases ?_ fun i => ?_)).2 (h b')
      · simpa using hb
      · simpa using hGG' (hx i)

/-- Two families of elements of generic coloured ultrametric spaces have the same type if on every
finite subfamily they are matched by a partial isomorphism that preserves colours. -/
theorem sameType_of_pIso (hX : (ofStructure X).IsSpace) (hX' : (ofStructure X).IsGeneric)
    (hY : (ofStructure Y).IsSpace) (hY' : (ofStructure Y).IsGeneric) {ι : Type*} {v : ι → X}
    {v' : ι → Y} (h : ∀ s : Finset ι, ∃ G, PIso (ofStructure X) (ofStructure Y) G ∧
      Coloured (ofStructure X) (ofStructure Y) G ∧ ∀ i ∈ s, (v i, v' i) ∈ G) :
    lang.SameType v v' := by
  refine SameType.of_finset fun s φ => ?_
  obtain ⟨G, hG, hc, hs⟩ := h s
  exact PIso.realize_boundedFormula_iff hX hX' hY hY' φ hG hc _ _ _ _ (fun i => hs i i.2)
    fun i => i.elim0

end Realize

/-! ### The axioms are first-order

We write each axiom scheme in terms of a finite tuple `x` and of sets of indices. Then it is a
property that is expressed by one formula in all structures, by the closure properties of
`FirstOrder.Language.Theory.UniformlyDefinable`. -/

section Axioms

variable {X : Type*}

/-- The axioms of coloured ultrametric spaces, for the entries of one tuple. -/
def SpaceAxiom (A : Space X) (x : Fin 4 → X) : Prop :=
  ((A.le (x 0) (x 1) → A.le (x 0) (x 0)) ∧ (A.le (x 0) (x 1) → A.le (x 1) (x 1)) ∧
    (A.le (x 0) (x 1) → A.le (x 1) (x 0) → x 0 = x 1) ∧
    (A.le (x 0) (x 1) → A.le (x 1) (x 2) → A.le (x 0) (x 2)) ∧
    (A.le (x 0) (x 0) → A.le (x 1) (x 1) → A.le (x 0) (x 1) ∨ A.le (x 1) (x 0))) ∧
  ((A.E (x 0) (x 1) (x 2) → A.le (x 0) (x 0)) ∧ (A.E (x 0) (x 1) (x 2) → ¬ A.le (x 1) (x 1)) ∧
    (A.le (x 0) (x 0) → ¬ A.le (x 1) (x 1) → A.E (x 0) (x 1) (x 1)) ∧
    (A.E (x 0) (x 1) (x 2) → A.E (x 0) (x 2) (x 1)) ∧
    (A.E (x 0) (x 1) (x 2) → A.E (x 0) (x 2) (x 3) → A.E (x 0) (x 1) (x 3)) ∧
    (¬ A.le (x 0) (x 0) → ¬ A.le (x 1) (x 1) → ¬ x 0 = x 1 → ∃ d, A.IsSep d (x 0) (x 1))) ∧
  (A.R (x 0) (x 1) → ¬ A.le (x 0) (x 0)) ∧ (A.R (x 0) (x 1) → A.le (x 1) (x 1)) ∧
    (A.E (x 0) (x 1) (x 2) → A.R (x 1) (x 0) → A.R (x 2) (x 0))

/-- The axioms of coloured ultrametric spaces, written with one tuple. -/
theorem isSpace_iff {A : Space X} : A.IsSpace ↔ ∀ x, SpaceAxiom A x := by
  constructor
  · intro h x
    exact ⟨⟨h.left, h.right, h.antisymm, h.trans, h.total⟩,
      ⟨h.E_height, h.E_point, h.E_refl, h.E_symm, h.E_trans, h.sep⟩, h.R_point, h.R_height,
      h.R_congr⟩
  · intro h
    exact
      { left := fun {s t} => (h ![s, t, s, s]).1.1
        right := fun {s t} => (h ![s, t, s, s]).1.2.1
        antisymm := fun {s t} => (h ![s, t, s, s]).1.2.2.1
        trans := fun {r s t} => (h ![r, s, t, s]).1.2.2.2.1
        total := fun {s t} => (h ![s, t, s, s]).1.2.2.2.2
        E_height := fun {t u v} => (h ![t, u, v, v]).2.1.1
        E_point := fun {t u v} => (h ![t, u, v, v]).2.1.2.1
        E_refl := fun {t u} => (h ![t, u, u, u]).2.1.2.2.1
        E_symm := fun {t u v} => (h ![t, u, v, v]).2.1.2.2.2.1
        E_trans := fun {t u v w} => (h ![t, u, v, w]).2.1.2.2.2.2.1
        sep := fun {u v} => (h ![u, v, v, v]).2.1.2.2.2.2.2
        R_point := fun {u t} => (h ![u, t, t, t]).2.2.1
        R_height := fun {u t} => (h ![u, t, t, t]).2.2.2.1
        R_congr := fun {t u v} => (h ![t, u, v, v]).2.2.2.2 }

/-- The extension axiom for heights, for the entries of a tuple `x`. -/
def HeightAxiom (A : Space X) {n : ℕ} (I₁ I₂ J₁ J₂ : Set (Fin n)) (x : Fin n → X) : Prop :=
  (∀ i, i ∈ I₁ → A.le (x i) (x i)) → (∀ i, i ∈ I₂ → A.le (x i) (x i)) →
  (∀ i, i ∈ I₁ → ∀ j, j ∈ I₂ → ¬ A.le (x j) (x i)) → (∀ i, i ∈ J₁ → ¬ A.le (x i) (x i)) →
  (∀ i, i ∈ J₁ → ∀ j, j ∈ J₂ → ∃ k, k ∈ I₁ ∧ ¬ A.E (x k) (x i) (x j)) →
  ∃ t, A.le t t ∧ (∀ i, i ∈ I₁ → ¬ A.le t (x i)) ∧ (∀ i, i ∈ I₂ → ¬ A.le (x i) t) ∧
    (∀ i, i ∈ J₁ → A.R (x i) t) ∧ ∀ i, i ∈ J₂ → ¬ A.R (x i) t

/-- The extension axiom for points, for the entries of a tuple `x`. -/
def NearAxiom (A : Space X) {n : ℕ} (J I₁ I₂ : Set (Fin n)) (x : Fin n → X) : Prop :=
  ∀ a s, ¬ A.le a a → A.le s s → (∀ i, i ∈ I₁ → A.le s (x i)) → (∀ i, i ∈ I₂ → A.le s (x i)) →
  (∀ i, i ∈ I₁ → ∀ j, j ∈ I₂ → ¬ x i = x j) →
  ∃ w, ¬ A.le w w ∧ (∀ t, A.le t t → ¬ A.le s t → A.E t w a) ∧ (∀ i, i ∈ J → ¬ A.E s w (x i)) ∧
    (∀ i, i ∈ I₁ → A.R w (x i)) ∧ ∀ i, i ∈ I₂ → ¬ A.R w (x i)

/-- The extension axioms, written with tuples and sets of indices instead of finite sets. -/
theorem isGeneric_iff {A : Space X} : A.IsGeneric ↔ (∃ u, ¬ A.le u u) ∧
    (∀ (n : ℕ) (I₁ I₂ J₁ J₂ : Set (Fin n)) (x : Fin n → X), HeightAxiom A I₁ I₂ J₁ J₂ x) ∧
    ∀ (n : ℕ) (J I₁ I₂ : Set (Fin n)) (x : Fin n → X), NearAxiom A J I₁ I₂ x := by
  constructor
  · refine fun h => ⟨h.exists_point, fun n I₁ I₂ J₁ J₂ x h₁ h₂ h₁₂ hP hPQ => ?_,
      fun n J I₁ I₂ x a s ha hs h₁ h₂ h₁₂ => ?_⟩
    · obtain ⟨t, ht, ht₁, ht₂, htP, htQ⟩ := h.exists_height (x '' I₁) (x '' I₂) (x '' J₁) (x '' J₂)
        (Set.toFinite _) (Set.toFinite _) (Set.toFinite _) (Set.toFinite _)
        (Set.forall_mem_image.2 h₁) (Set.forall_mem_image.2 h₂)
        (Set.forall_mem_image.2 fun i hi => Set.forall_mem_image.2 (h₁₂ i hi))
        (Set.forall_mem_image.2 hP)
        (Set.forall_mem_image.2 fun i hi => Set.forall_mem_image.2 fun j hj =>
          Set.exists_mem_image.2 (hPQ i hi j hj))
      have hx (I : Set (Fin n)) {i} (hi : i ∈ I) : x i ∈ x '' I := Set.mem_image_of_mem x hi
      exact ⟨t, ht, fun i hi => ht₁ _ (hx I₁ hi), fun i hi => ht₂ _ (hx I₂ hi),
        fun i hi => htP _ (hx J₁ hi), fun i hi => htQ _ (hx J₂ hi)⟩
    · obtain ⟨w, hw, hwa, hwJ, hw₁, hw₂⟩ := h.exists_near a s ha hs (x '' J) (x '' I₁) (x '' I₂)
        (Set.toFinite _) (Set.toFinite _) (Set.toFinite _)
        (Set.forall_mem_image.2 h₁) (Set.forall_mem_image.2 h₂)
        (Set.disjoint_left.2 (Set.forall_mem_image.2 fun i hi => by
          rintro ⟨j, hj, hij⟩
          exact h₁₂ i hi j hj hij.symm))
      have hx (I : Set (Fin n)) {i} (hi : i ∈ I) : x i ∈ x '' I := Set.mem_image_of_mem x hi
      exact ⟨w, hw, hwa, fun i hi => hwJ _ (hx J hi), fun i hi => hw₁ _ (hx I₁ hi),
        fun i hi => hw₂ _ (hx I₂ hi)⟩
  · rintro ⟨h₀, hh, hn⟩
    refine ⟨h₀, fun Λ₁ Λ₂ P Q hΛ₁ hΛ₂ hP hQ h₁ h₂ h₁₂ hP' hPQ => ?_,
      fun a s ha hs F H₁ H₂ hF hH₁ hH₂ h₁ h₂ h₁₂ => ?_⟩
    · obtain ⟨n, x, -, hx⟩ := ((hΛ₁.union hΛ₂).union (hP.union hQ)).fin_param
      obtain ⟨t, ht, ht₁, ht₂, htP, htQ⟩ := hh n (x ⁻¹' Λ₁) (x ⁻¹' Λ₂) (x ⁻¹' P) (x ⁻¹' Q) x
        (fun i => h₁ (x i)) (fun i => h₂ (x i)) (fun i hi j => h₁₂ (x i) hi (x j))
        (fun i => hP' (x i)) (fun i hi j hj => by
          obtain ⟨s, hs, hsE⟩ := hPQ (x i) hi (x j) hj
          obtain ⟨k, rfl⟩ : s ∈ Set.range x := hx ▸ Or.inl (Or.inl hs)
          exact ⟨k, hs, hsE⟩)
      refine ⟨t, ht, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
      · obtain ⟨i, rfl⟩ : y ∈ Set.range x := hx ▸ Or.inl (Or.inl hy)
        exact ht₁ i hy
      · obtain ⟨i, rfl⟩ : y ∈ Set.range x := hx ▸ Or.inl (Or.inr hy)
        exact ht₂ i hy
      · obtain ⟨i, rfl⟩ : y ∈ Set.range x := hx ▸ Or.inr (Or.inl hy)
        exact htP i hy
      · obtain ⟨i, rfl⟩ : y ∈ Set.range x := hx ▸ Or.inr (Or.inr hy)
        exact htQ i hy
    · obtain ⟨n, x, -, hx⟩ := (hF.union (hH₁.union hH₂)).fin_param
      obtain ⟨w, hw, hwa, hwJ, hw₁, hw₂⟩ := hn n (x ⁻¹' F) (x ⁻¹' H₁) (x ⁻¹' H₂) x a s ha hs
        (fun i => h₁ (x i)) (fun i => h₂ (x i))
        (fun i hi j hj hij => Set.disjoint_left.1 h₁₂ hi (by rwa [hij]))
      refine ⟨w, hw, hwa, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
      · obtain ⟨i, rfl⟩ : y ∈ Set.range x := hx ▸ Or.inl hy
        exact hwJ i hy
      · obtain ⟨i, rfl⟩ : y ∈ Set.range x := hx ▸ Or.inr (Or.inl hy)
        exact hw₁ i hy
      · obtain ⟨i, rfl⟩ : y ∈ Set.range x := hx ▸ Or.inr (Or.inr hy)
        exact hw₂ i hy

end Axioms

section Definable

open Theory (UniformlyDefinable)

variable {α : Type*}

/-- A property of tuples from structures in the language of coloured ultrametric spaces is
elementary if one first-order formula expresses it in all structures. -/
abbrev Elementary (P : ∀ M : Theory.ModelType.{0, 0, 0} (∅ : lang.Theory), (α → M) → Prop) : Prop :=
  (∅ : lang.Theory).UniformlyDefinable P

theorem elementary_eq (i j : α) : Elementary fun M (x : α → M) => x i = x j :=
  UniformlyDefinable.term_eq ∅ (.var i) (.var j)

theorem elementary_le (i j : α) : Elementary fun M (x : α → M) => (ofStructure M).le (x i) (x j) :=
  (UniformlyDefinable.rel ∅ leRel ![.var i, .var j]).congr fun _ _ => relMap_le _

theorem elementary_E (i j k : α) :
    Elementary fun M (x : α → M) => (ofStructure M).E (x i) (x j) (x k) :=
  (UniformlyDefinable.rel ∅ ERel ![.var i, .var j, .var k]).congr fun _ _ => relMap_E _

theorem elementary_R (i j : α) : Elementary fun M (x : α → M) => (ofStructure M).R (x i) (x j) :=
  (UniformlyDefinable.rel ∅ RRel ![.var i, .var j]).congr fun _ _ => relMap_R _

/-- Proves that a property is elementary, from the way in which it is written down. -/
local macro "elementary" : tactic => `(tactic| repeat' first
  | exact elementary_le _ _
  | exact elementary_E _ _ _
  | exact elementary_R _ _
  | exact elementary_eq _ _
  | exact UniformlyDefinable.const ∅ _
  | refine UniformlyDefinable.not ?_
  | refine UniformlyDefinable.and ?_ ?_
  | refine UniformlyDefinable.or ?_ ?_
  | refine UniformlyDefinable.iff ?_ ?_
  | refine UniformlyDefinable.imp ?_ ?_
  | refine UniformlyDefinable.forall_finite fun _ => ?_
  | refine UniformlyDefinable.exists_finite fun _ => ?_
  | refine UniformlyDefinable.forall_elem ?_
  | refine UniformlyDefinable.exists_elem ?_)

/-- It is a first-order property that `d` is the separating height of `u` and `v`. -/
theorem elementary_isSep (i j k : α) :
    Elementary fun M (x : α → M) => (ofStructure M).IsSep (x i) (x j) (x k) := by
  unfold IsSep
  elementary

/-- One sentence expresses that a structure is a coloured ultrametric space. -/
theorem elementary_isSpace :
    Elementary fun M (_ : Empty → M) => (ofStructure M).IsSpace := by
  simp only [isSpace_iff, SpaceAxiom]
  refine UniformlyDefinable.forall_tuple
    (P := fun M v => SpaceAxiom (ofStructure M) (v ∘ Sum.inr)) ?_
  unfold SpaceAxiom IsSep
  elementary

theorem elementary_exists_point :
    Elementary fun M (_ : Empty → M) => ∃ u, ¬ (ofStructure M).le u u := by
  elementary

theorem elementary_heightAxiom {n : ℕ} (I₁ I₂ J₁ J₂ : Set (Fin n)) :
    Elementary fun M (_ : Empty → M) => ∀ x, HeightAxiom (ofStructure M) I₁ I₂ J₁ J₂ x := by
  refine UniformlyDefinable.forall_tuple
    (P := fun M v => HeightAxiom (ofStructure M) I₁ I₂ J₁ J₂ (v ∘ Sum.inr)) ?_
  unfold HeightAxiom
  elementary

theorem elementary_nearAxiom {n : ℕ} (J I₁ I₂ : Set (Fin n)) :
    Elementary fun M (_ : Empty → M) => ∀ x, NearAxiom (ofStructure M) J I₁ I₂ x := by
  refine UniformlyDefinable.forall_tuple
    (P := fun M v => NearAxiom (ofStructure M) J I₁ I₂ (v ∘ Sum.inr)) ?_
  unfold NearAxiom
  elementary

end Definable

/-! ### The theory -/

instance (l : ℕ) : Countable (Rel l) :=
  ⟨⟨fun | .le => 0 | .E => 1 | .R => 2, by rintro (_ | _ | _) (_ | _ | _) h <;> simp_all⟩⟩

/-- The language is countable. -/
theorem card_lang_le : lang.card ≤ ℵ₀ := by
  have (l : ℕ) : Countable (lang.Functions l) := inferInstanceAs (Countable Empty)
  have (l : ℕ) : Countable (lang.Relations l) := inferInstanceAs (Countable (Rel l))
  exact mk_le_aleph0

/-- A labelling of the rational numbers by the finite sets of points, in which every label occurs in
every interval. -/
noncomputable def labelling : ℚ → Finset (ℚ →₀ ℕ) := exists_labelling.choose

/-- The countable generic coloured ultrametric space of `Formalized.P0045.Model`, as a structure. -/
noncomputable instance : lang.Structure Carrier := (model labelling).toStructure

/-- **The theory of the example**: the complete theory of a generic coloured ultrametric space. -/
noncomputable def T : lang.Theory := lang.completeTheory Carrier

/-- The theory `T` is complete. -/
theorem isComplete_T : T.IsComplete := completeTheory.isComplete lang Carrier

/-- A property that is expressed by a first-order sentence holds in all models of `T` if it holds in
the space `P0045.model`. -/
theorem of_elementary {P : Theory.ModelType.{0, 0, 0} (∅ : lang.Theory) → Prop}
    (h : Elementary fun M (_ : Empty → M) => P M) (hP : P (.of ∅ Carrier)) (U : Type)
    [lang.Structure U] [Nonempty U] [U ⊨ T] : P (.of ∅ U) := by
  obtain ⟨φ, hφ⟩ := h.exists_sentence
  have h' : φ ∈ T := mem_completeTheory.2 ((hφ (.of ∅ Carrier)).2 hP)
  exact (hφ (.of ∅ U)).1 (T.realize_sentence_of_mem (M := U) h')

/-- Every model of `T` is a coloured ultrametric space. -/
theorem isSpace_of_model (U : Type) [lang.Structure U] [Nonempty U] [U ⊨ T] :
    (ofStructure U).IsSpace :=
  of_elementary elementary_isSpace (isSpace_model labelling) U

/-- Every model of `T` is generic. -/
theorem isGeneric_of_model (U : Type) [lang.Structure U] [Nonempty U] [U ⊨ T] :
    (ofStructure U).IsGeneric := by
  have h := isGeneric_iff.1 (isGeneric_model exists_labelling.choose_spec)
  exact isGeneric_iff.2 ⟨of_elementary elementary_exists_point h.1 U,
    fun n I₁ I₂ J₁ J₂ => of_elementary (elementary_heightAxiom I₁ I₂ J₁ J₂) (h.2.1 n I₁ I₂ J₁ J₂) U,
    fun n J I₁ I₂ => of_elementary (elementary_nearAxiom J I₁ I₂) (h.2.2 n J I₁ I₂) U⟩

/-- The separating height of two points of an elementary substructure is the same in the whole
structure. -/
theorem isSep_coe_iff {U : Type} [lang.Structure U] [Nonempty U]
    (N : lang.ElementarySubstructure U) (d u v : N) :
    (ofStructure U).IsSep (d : U) u v ↔ (ofStructure N).IsSep d u v := by
  obtain ⟨φ, hφ⟩ := elementary_isSep (0 : Fin 3) 1 2
  have h := N.subtype.map_formula φ ![d, u, v]
  exact (hφ (.of ∅ U) _).symm.trans (h.trans (hφ (.of ∅ N) _))

/-- A generic coloured ultrametric space is infinite. -/
theorem infinite_of_isGeneric {X : Type*} {A : Space X} (hA : A.IsGeneric) : Infinite X := by
  by_contra h
  have := not_infinite_iff_finite.1 h
  have := Fintype.ofFinite X
  obtain ⟨t, ht, h'⟩ := hA.exists_height_above Finset.univ
  exact h' t (Finset.mem_univ t) ht ht

end P0045
