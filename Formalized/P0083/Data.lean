module

public import Formalized.P0083.Invariance

/-!
# P0083: combinatorial data for the models

Data `𝒟` consist of marks, rows and columns, a set `S x` of marks for every row `x`, and a finite
set `D i` of rows for every column `i`. They determine a structure `𝒟.El`, in which the reading
`(x, a, ∅)` has the value `[a ∈ S x] + [x ∈ D i]` at every column `i` with mark `a`. If there are at
most `|Λ|` rows, then this structure belongs to the class (`P0083.Data.mem_El`).

* A morphism of data (`P0083.Data.Hom`) gives an embedding of the structures, and
  `P0083.Data.Hom.strong` gives a condition under which it is strong. *Plain* morphisms respect all
  the data.
* An extension `E : 𝒟.Ext` consists of new marks, rows and columns. The new rows select marks of `𝒟`
  only. Together with `𝒟` they form the data `E.toData`.
* The extension lemma `P0083.Data.Room.exists_hom`: if there is enough room in `𝒩` outside `ℳ`, then
  every extension of `𝒟` with at most `|Λ|` elements embeds into `𝒩` over `𝒟`, with its new elements
  outside `ℳ`.
-/

@[expose] public section

universe u

namespace P0083

open FirstOrder FirstOrder.Language Cardinal
open scoped symmDiff

/-- Combinatorial data for a model: marks, rows and columns; the set of marks that a row selects;
the finite support of a column. -/
structure Data (Λ : Type u) [HasKinds Λ] where
  /-- The marks. -/
  A : Type u
  /-- The kind of a mark. -/
  kind : A → Kind Λ
  /-- The rows. -/
  X : Type u
  /-- The marks that a row selects. -/
  S : X → Set A
  injOn : ∀ x, Set.InjOn kind (S x)
  /-- The columns. -/
  I : Type u
  /-- The mark of a column. -/
  mark : I → A
  /-- The index of a column. -/
  idx : I → Λ
  /-- The support of a column. -/
  D : I → Finset X
  exists_col : ∀ (a : A) (u : Λ), ∃ i, mark i = a ∧ idx i = u

namespace Data

variable {Λ : Type u} [HasKinds Λ]

section
variable (𝒟 : Data Λ)

/-- The value of the reading `(x, mark i, ∅)` at the column `i`, that is
`[mark i ∈ S x] + [x ∈ D i]`. -/
def base (x : 𝒟.X) (i : 𝒟.I) : Prop := Xor (𝒟.mark i ∈ 𝒟.S x) (x ∈ 𝒟.D i)

/-- The elements of the model given by the data. -/
inductive El : Type u
  /-- A mark. -/
  | mark (a : 𝒟.A)
  /-- A row. -/
  | row (x : 𝒟.X)
  /-- A column. -/
  | col (i : 𝒟.I)
  /-- A reading with row `x` and mark `a`. -/
  | rd (x : 𝒟.X) (a : 𝒟.A) (g : Finset Λ)

end

variable {𝒟 ℰ ℳ 𝒩 : Data Λ}

/-! ### The structure -/

section Structure
variable [DecidableEq Λ]

/-- The structure on the elements that is given by the data. -/
instance (𝒟 : Data Λ) : (Lang Λ).Structure 𝒟.El := mkStructure
  (fun | .col i => .mark (𝒟.mark i) | .rd _ a _ => .mark a | y => y)
  (fun | .rd x _ _ => .row x | y => y)
  (fun D y => match y with | .rd x a g => .rd x a (D ∆ g) | y => y)
  (fun s y => match s, y with
    | .mark ν, .mark a => 𝒟.kind a = ν
    | .row, .row _ => True
    | .col u, .col i => 𝒟.idx i = u
    | .rd, .rd _ _ _ => True
    | _, _ => False)
  (fun e y => match e, y with
    | .rd x a g, .col i => 𝒟.mark i = a ∧ Xor (𝒟.base x i) (gam g (𝒟.idx i))
    | _, _ => False)

namespace El

variable (a a' : 𝒟.A) (x x' : 𝒟.X) (i i' : 𝒟.I) (g k : Finset Λ) (s : Srt Λ) (y : 𝒟.El)

@[simp] theorem markOf_mark : markOf Λ (mark a) = mark a := rfl
@[simp] theorem markOf_row : markOf Λ (row x) = row x := rfl
@[simp] theorem markOf_col : markOf Λ (col i) = mark (𝒟.mark i) := rfl
@[simp] theorem markOf_rd : markOf Λ (rd x a g) = mark a := rfl
@[simp] theorem rowOf_mark : rowOf Λ (mark a) = mark a := rfl
@[simp] theorem rowOf_row : rowOf Λ (row x) = row x := rfl
@[simp] theorem rowOf_col : rowOf Λ (col i) = col i := rfl
@[simp] theorem rowOf_rd : rowOf Λ (rd x a g) = row x := rfl
@[simp] theorem act_mark : act k (mark a) = mark a := rfl
@[simp] theorem act_row : act k (row x) = row x := rfl
@[simp] theorem act_col : act k (col i) = col i := rfl
@[simp] theorem act_rd : act k (rd x a g) = rd x a (k ∆ g) := rfl

@[simp] theorem is_mark : Is Λ s (mark a) ↔ s = .mark (𝒟.kind a) := by
  cases s with
  | mark ν => exact eq_comm.trans (Srt.mark.injEq _ _).symm.to_iff
  | _ => exact iff_of_false (fun h => h) (by simp)

@[simp] theorem is_row : Is Λ s (row x) ↔ s = .row := by
  cases s with
  | row => exact iff_of_true trivial rfl
  | _ => exact iff_of_false (fun h => h) (by simp)

@[simp] theorem is_col : Is Λ s (col i) ↔ s = .col (𝒟.idx i) := by
  cases s with
  | col u => exact eq_comm.trans (Srt.col.injEq _ _).symm.to_iff
  | _ => exact iff_of_false (fun h => h) (by simp)

@[simp] theorem is_rd : Is Λ s (rd x a g) ↔ s = .rd := by
  cases s with
  | rd => exact iff_of_true trivial rfl
  | _ => exact iff_of_false (fun h => h) (by simp)

@[simp] theorem val_mark : ¬ Val Λ (mark a) y := fun h => h
@[simp] theorem val_row : ¬ Val Λ (row x) y := fun h => h
@[simp] theorem val_col : ¬ Val Λ (col i) y := fun h => h
@[simp] theorem val_rd_mark : ¬ Val Λ (rd x a g) (mark a') := fun h => h
@[simp] theorem val_rd_row : ¬ Val Λ (rd x a g) (row x') := fun h => h
@[simp] theorem val_rd_rd : ¬ Val Λ (rd x a g) (rd x' a' k) := fun h => h
@[simp] theorem val_rd_col : Val Λ (rd x a g) (col i) ↔
    𝒟.mark i = a ∧ Xor (𝒟.base x i) (gam g (𝒟.idx i)) := Iff.rfl

variable {y : 𝒟.El} {e z b : 𝒟.El} {ν : Kind Λ} {u : Λ}

theorem is_mark_iff : Is Λ (.mark ν) y ↔ ∃ a, y = mark a ∧ 𝒟.kind a = ν := by
  cases y <;> simp [eq_comm]

theorem is_row_iff : Is Λ .row y ↔ ∃ x, y = row x := by
  cases y <;> simp

theorem is_col_iff : Is Λ (.col u) y ↔ ∃ i, y = col i ∧ 𝒟.idx i = u := by
  cases y <;> simp [eq_comm]

theorem is_rd_iff : Is Λ .rd y ↔ ∃ x a g, y = rd x a g := by
  cases y <;> simp

theorem isCol_iff : IsCol Λ y b u ↔ ∃ i, y = col i ∧ b = mark (𝒟.mark i) ∧ u = 𝒟.idx i := by
  cases y <;> simp [IsCol, eq_comm, and_comm]

theorem isRd_iff : IsRd Λ e z b ↔ ∃ x a g, e = rd x a g ∧ z = row x ∧ b = mark a := by
  cases e <;> simp [IsRd, eq_comm]

@[simp] theorem isCol_col : IsCol Λ (col i) b u ↔ b = mark (𝒟.mark i) ∧ u = 𝒟.idx i := by
  simp [IsCol, eq_comm, and_comm]

@[simp] theorem isRd_rd : IsRd Λ (rd x a g) z b ↔ z = row x ∧ b = mark a := by
  simp [IsRd, eq_comm]

end El

/-- The structure given by data is a frame. -/
theorem frameOn_top : FrameOn (⊤ : (Lang Λ).Substructure 𝒟.El) where
  sort x _ := by cases x <;> simp
  markOf_col i _ u h := by
    obtain ⟨i, rfl, -⟩ := El.is_col_iff.1 h
    exact ⟨𝒟.kind (𝒟.mark i), by simp⟩
  markOf_rd e _ h := by
    obtain ⟨x, a, g, rfl⟩ := El.is_rd_iff.1 h
    exact ⟨𝒟.kind a, by simp⟩
  rowOf_rd e _ h := by
    obtain ⟨x, a, g, rfl⟩ := El.is_rd_iff.1 h
    simp
  markOf_mark a _ ν h := by
    obtain ⟨a, rfl, -⟩ := El.is_mark_iff.1 h
    simp
  markOf_row x _ h := by
    obtain ⟨x, rfl⟩ := El.is_row_iff.1 h
    simp
  rowOf_eq x _ h := by cases x <;> simp_all
  act_eq x _ h D := by cases x <;> simp_all
  act_rd e _ x a h D := by
    obtain ⟨x, a, g, rfl, rfl, rfl⟩ := El.isRd_iff.1 h
    simp
  act_act e _ D D' := by cases e <;> simp [symmDiff_assoc]
  act_free e _ h D := by
    obtain ⟨x, a, g, rfl⟩ := El.is_rd_iff.1 h
    simp
  act_trans x a e _ e' _ h h' := by
    obtain ⟨x, a, g, rfl, rfl, rfl⟩ := El.isRd_iff.1 h
    obtain ⟨x', a', g', rfl, hx, ha⟩ := El.isRd_iff.1 h'
    cases hx
    cases ha
    exact ⟨g' ∆ g, by simp⟩
  exists_col a _ ν h u := by
    obtain ⟨a, rfl, -⟩ := El.is_mark_iff.1 h
    obtain ⟨i, rfl, rfl⟩ := 𝒟.exists_col a u
    exact ⟨.col i, trivial, by simp⟩
  exists_rd x _ hx a _ ν ha := by
    obtain ⟨a, rfl, -⟩ := El.is_mark_iff.1 ha
    obtain ⟨x, rfl⟩ := El.is_row_iff.1 hx
    exact ⟨.rd x a ∅, trivial, by simp⟩
  val_dom e _ i _ h := by
    cases e <;> cases i <;> simp_all
  val_act e _ i _ x a u he hi D := by
    obtain ⟨x, a, g, rfl, rfl, rfl⟩ := El.isRd_iff.1 he
    obtain ⟨i, rfl, ha, rfl⟩ := El.isCol_iff.1 hi
    cases ha
    simp only [El.act_rd, El.val_rd_col, gam_symmDiff, true_and]
    grind

/-- Data with at most `|Λ|` rows give a structure in the class. -/
theorem mem_El (h : #𝒟.X ≤ #Λ) : Mem Λ 𝒟.El := by
  refine ⟨frameOn_top, {e | ∃ x a, e = .rd x a ∅}, {e | ∃ x a, e = .rd x a ∅ ∧ a ∈ 𝒟.S x},
    fun _ _ => trivial, ?_, ?_, ?_⟩
  · intro x _ hx a _ ν ha
    obtain ⟨a, rfl, -⟩ := El.is_mark_iff.1 ha
    obtain ⟨x, rfl⟩ := El.is_row_iff.1 hx
    exact ⟨.rd x a ∅, ⟨x, a, rfl⟩, by simp⟩
  · intro i _ a u hi
    obtain ⟨i, rfl, rfl, rfl⟩ := El.isCol_iff.1 hi
    refine ((𝒟.D i).finite_toSet.image El.row).subset ?_
    rintro _ ⟨_, ⟨x, a, rfl⟩, he, hv⟩
    obtain ⟨rfl, ha⟩ := (El.isRd_rd _ _ _).1 he
    cases ha
    refine ⟨x, ?_, rfl⟩
    by_contra hx
    refine hv ?_
    have hx' : x ∉ 𝒟.D i := hx
    simp only [El.val_rd_col, base, Set.mem_ofPred_eq, El.rd.injEq, and_true, true_and]
    grind [not_gam_empty]
  · intro a _ a' _ ν _ _ _
    refine (mk_le_mk_of_subset ?_).trans ((mk_range_le (f := (El.row : 𝒟.X → 𝒟.El))).trans h)
    rintro x ⟨⟨e, -, -, he⟩, -⟩
    obtain ⟨x, a, g, rfl, rfl, -⟩ := El.isRd_iff.1 he
    exact ⟨x, rfl⟩

/-- The rows at which two columns with the same mark and index differ. -/
theorem dif_col {i t : 𝒟.I} (h1 : 𝒟.mark i = 𝒟.mark t) (h2 : 𝒟.idx i = 𝒟.idx t) :
    dif Λ (El.col i : 𝒟.El) (El.col t) = El.row '' {x | Xor (x ∈ 𝒟.D i) (x ∈ 𝒟.D t)} := by
  ext y
  constructor
  · rintro ⟨e, he, hv⟩
    obtain ⟨x, a, k, rfl, rfl, hb⟩ := El.isRd_iff.1 he
    rw [El.markOf_col] at hb
    cases hb
    refine ⟨x, ?_, rfl⟩
    rw [El.val_rd_col, El.val_rd_col, base, base, h2, h1] at hv
    rw [Set.mem_ofPred_eq]
    grind
  · rintro ⟨x, hx, rfl⟩
    refine ⟨.rd x (𝒟.mark i) ∅, by simp, ?_⟩
    rw [El.val_rd_col, El.val_rd_col, base, base, h2, h1]
    rw [Set.mem_ofPred_eq] at hx
    grind

end Structure

/-! ### Morphisms -/

/-- A morphism of data: injections on marks, rows and columns, and a change `g` of the readings. -/
structure Hom (𝒟 ℰ : Data Λ) where
  /-- The map on marks. -/
  fA : 𝒟.A ↪ ℰ.A
  /-- The map on rows. -/
  fX : 𝒟.X ↪ ℰ.X
  /-- The map on columns. -/
  fI : 𝒟.I ↪ ℰ.I
  /-- The change of the readings. -/
  g : 𝒟.X → 𝒟.A → Finset Λ
  kind_eq : ∀ a, ℰ.kind (fA a) = 𝒟.kind a
  mark_eq : ∀ i, ℰ.mark (fI i) = fA (𝒟.mark i)
  idx_eq : ∀ i, ℰ.idx (fI i) = 𝒟.idx i
  base_eq : ∀ x i, 𝒟.base x i ↔ Xor (ℰ.base (fX x) (fI i)) (gam (g x (𝒟.mark i)) (𝒟.idx i))

namespace Hom

section Embedding
variable [DecidableEq Λ]

/-- The map on elements that is given by a morphism of data. -/
def toFun (h : Hom 𝒟 ℰ) : 𝒟.El → ℰ.El
  | .mark a => .mark (h.fA a)
  | .row x => .row (h.fX x)
  | .col i => .col (h.fI i)
  | .rd x a k => .rd (h.fX x) (h.fA a) (k ∆ h.g x a)

theorem toFun_injective (h : Hom 𝒟 ℰ) : Function.Injective h.toFun := by
  rintro (a | x | i | ⟨x, a, k⟩) (a' | x' | i' | ⟨x', a', k'⟩) hy <;> simp [toFun] at hy ⊢
  · exact hy
  · exact hy
  · exact hy
  · obtain ⟨rfl, rfl, hk⟩ := hy
    simpa using hk

/-- The embedding given by a morphism: `mark a ↦ mark (fA a)`, `row x ↦ row (fX x)`,
`col i ↦ col (fI i)`, `rd x a k ↦ rd (fX x) (fA a) (k ∆ g x a)`. -/
def toEmb (h : Hom 𝒟 ℰ) : 𝒟.El ↪[Lang Λ] ℰ.El :=
  mkEmb ⟨h.toFun, h.toFun_injective⟩
    (by rintro (a | x | i | ⟨x, a, k⟩) <;> simp [toFun, h.mark_eq])
    (by rintro (a | x | i | ⟨x, a, k⟩) <;> simp [toFun])
    (by rintro D (a | x | i | ⟨x, a, k⟩) <;> simp [toFun, symmDiff_assoc])
    (by rintro s (a | x | i | ⟨x, a, k⟩) <;> simp [toFun, h.kind_eq, h.idx_eq])
    (by
      rintro (a | x | i | ⟨x, a, k⟩) (a' | x' | i' | ⟨x', a', k'⟩) <;> simp [toFun]
      rw [h.mark_eq, h.fA.injective.eq_iff]
      refine and_congr_right ?_
      rintro rfl
      rw [h.base_eq, gam_symmDiff, h.idx_eq]
      grind)

@[simp] theorem toEmb_mark (h : Hom 𝒟 ℰ) (a : 𝒟.A) : h.toEmb (.mark a) = .mark (h.fA a) := rfl
@[simp] theorem toEmb_row (h : Hom 𝒟 ℰ) (x : 𝒟.X) : h.toEmb (.row x) = .row (h.fX x) := rfl
@[simp] theorem toEmb_col (h : Hom 𝒟 ℰ) (i : 𝒟.I) : h.toEmb (.col i) = .col (h.fI i) := rfl
@[simp] theorem toEmb_rd (h : Hom 𝒟 ℰ) (x : 𝒟.X) (a : 𝒟.A) (k : Finset Λ) :
    h.toEmb (.rd x a k) = .rd (h.fX x) (h.fA a) (k ∆ h.g x a) := rfl

@[simp] theorem mark_mem_range (h : Hom 𝒟 ℰ) {a : ℰ.A} :
    El.mark a ∈ h.toEmb.toHom.range ↔ a ∈ Set.range h.fA := by
  constructor
  · rintro ⟨b | x | i | ⟨x, b, k⟩, hy⟩ <;> cases hy
    exact ⟨b, rfl⟩
  · rintro ⟨b, rfl⟩
    exact ⟨.mark b, rfl⟩

@[simp] theorem row_mem_range (h : Hom 𝒟 ℰ) {x : ℰ.X} :
    El.row x ∈ h.toEmb.toHom.range ↔ x ∈ Set.range h.fX := by
  constructor
  · rintro ⟨b | x | i | ⟨x, b, k⟩, hy⟩ <;> cases hy
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨.row x, rfl⟩

@[simp] theorem col_mem_range (h : Hom 𝒟 ℰ) {i : ℰ.I} :
    El.col i ∈ h.toEmb.toHom.range ↔ i ∈ Set.range h.fI := by
  constructor
  · rintro ⟨b | x | i | ⟨x, b, k⟩, hy⟩ <;> cases hy
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨.col i, rfl⟩

@[simp] theorem rd_mem_range (h : Hom 𝒟 ℰ) {x : ℰ.X} {a : ℰ.A} {k : Finset Λ} :
    El.rd x a k ∈ h.toEmb.toHom.range ↔ x ∈ Set.range h.fX ∧ a ∈ Set.range h.fA := by
  constructor
  · rintro ⟨b | x | i | ⟨x, b, k⟩, hy⟩ <;> cases hy
    exact ⟨⟨x, rfl⟩, ⟨b, rfl⟩⟩
  · rintro ⟨⟨x, rfl⟩, ⟨b, rfl⟩⟩
    exact ⟨.rd x b (k ∆ h.g x b), by simp⟩

/-- The values of the readings with a new row at the old columns, if the supports of the old columns
contain only old rows. -/
theorem val_new (h : Hom 𝒟 ℰ) (hD : ∀ i, ∀ x ∈ ℰ.D (h.fI i), x ∈ Set.range h.fX) {x : ℰ.X}
    (hx : x ∉ Set.range h.fX) (a : 𝒟.A) (k : Finset Λ) :
    ∀ i ∈ h.toEmb.toHom.range, ∀ u, IsCol Λ i (El.mark (h.fA a)) u →
      (Val Λ (El.rd x (h.fA a) k) i ↔ Xor (h.fA a ∈ ℰ.S x) (gam k u)) := by
  intro i hi u hu
  obtain ⟨i, rfl, ha, rfl⟩ := El.isCol_iff.1 hu
  obtain ⟨i, rfl⟩ := h.col_mem_range.1 hi
  rw [h.mark_eq] at ha
  cases h.fA.injective (El.mark.inj ha)
  have hx' : x ∉ ℰ.D (h.fI i) := fun hi => hx (hD i x hi)
  rw [El.val_rd_col, base, h.mark_eq]
  grind

/-- A new row selects the marks in `S x`, if the supports of the old columns contain only old
rows. -/
theorem sel_iff [Infinite Λ] (h : Hom 𝒟 ℰ) (hD : ∀ i, ∀ x ∈ ℰ.D (h.fI i), x ∈ Set.range h.fX)
    {x : ℰ.X} (hx : x ∉ Set.range h.fX) (a : 𝒟.A) :
    Sel h.toEmb.toHom.range (El.row x) (El.mark (h.fA a)) ↔ h.fA a ∈ ℰ.S x := by
  constructor
  · rintro ⟨e, -, he, hv⟩
    obtain ⟨y, b, k, rfl, hy, hb⟩ := El.isRd_iff.1 he
    cases hy
    cases hb
    obtain ⟨u, hu⟩ := exists_not_gam k
    obtain ⟨i, rfl, rfl⟩ := 𝒟.exists_col a u
    have hi : El.col (h.fI i) ∈ h.toEmb.toHom.range := h.col_mem_range.2 ⟨i, rfl⟩
    have hi' : IsCol Λ (El.col (h.fI i)) (El.mark (h.fA (𝒟.mark i))) (𝒟.idx i) := by
      simp [h.mark_eq, h.idx_eq]
    have := (h.val_new hD hx _ k _ hi _ hi').1 (hv _ hi _ hi')
    grind
  · intro hS
    refine ⟨.rd x (h.fA a) ∅, trivial, by simp, fun i hi u hu => ?_⟩
    rw [h.val_new hD hx a ∅ i hi u hu]
    exact .inl ⟨hS, not_gam_empty u⟩

/-- If the supports of the old columns contain only old rows, then the embedding is strong. -/
theorem strong [Infinite Λ] (h : Hom 𝒟 ℰ) (hℰ : #ℰ.X ≤ #Λ)
    (hD : ∀ i, ∀ x ∈ ℰ.D (h.fI i), x ∈ Set.range h.fX) : Strong h.toEmb.toHom.range where
  le := le_top
  mem := mem_El hℰ
  frame := by
    rw [FirstOrder.Language.Hom.range_eq_map]
    exact (frameOn_map_iff _).2 frameOn_top
  const x _ hx hxr a ha ν hν := by
    obtain ⟨x, rfl⟩ := El.is_row_iff.1 hxr
    obtain ⟨a, rfl, -⟩ := El.is_mark_iff.1 hν
    obtain ⟨a, rfl⟩ := h.mark_mem_range.1 ha
    have hx' : x ∉ Set.range h.fX := fun hx' => hx (h.row_mem_range.2 hx')
    refine ⟨.rd x (h.fA a) ∅, trivial, by simp, h.fA a ∈ ℰ.S x, fun i hi u hu => ?_⟩
    rw [h.val_new hD hx' a ∅ i hi u hu]
    grind [not_gam_empty]
  sel x _ hx hxr ν a ha a' ha' hν hν' hS hS' := by
    obtain ⟨x, rfl⟩ := El.is_row_iff.1 hxr
    obtain ⟨a, rfl, rfl⟩ := El.is_mark_iff.1 hν
    obtain ⟨a, rfl⟩ := h.mark_mem_range.1 ha
    obtain ⟨a', rfl, hk⟩ := El.is_mark_iff.1 hν'
    obtain ⟨a', rfl⟩ := h.mark_mem_range.1 ha'
    have hx' : x ∉ Set.range h.fX := fun hx' => hx (h.row_mem_range.2 hx')
    rw [ℰ.injOn x ((h.sel_iff hD hx' a).1 hS) ((h.sel_iff hD hx' a').1 hS') hk.symm]

end Embedding

/-! ### Plain morphisms -/

/-- A morphism is *plain* if it does not change the readings and respects the sets of selected marks
and the supports. -/
structure IsPlain (h : Hom 𝒟 ℰ) : Prop where
  g_eq : ∀ x a, h.g x a = ∅
  S_eq : ∀ x, ℰ.S (h.fX x) = h.fA '' 𝒟.S x
  D_eq : ∀ i, ℰ.D (h.fI i) = (𝒟.D i).map h.fX

/-- A plain morphism is given by the three injections. -/
def ofPlain (fA : 𝒟.A ↪ ℰ.A) (fX : 𝒟.X ↪ ℰ.X) (fI : 𝒟.I ↪ ℰ.I)
    (kind_eq : ∀ a, ℰ.kind (fA a) = 𝒟.kind a) (mark_eq : ∀ i, ℰ.mark (fI i) = fA (𝒟.mark i))
    (idx_eq : ∀ i, ℰ.idx (fI i) = 𝒟.idx i) (S_eq : ∀ x, ℰ.S (fX x) = fA '' 𝒟.S x)
    (D_eq : ∀ i, ℰ.D (fI i) = (𝒟.D i).map fX) : Hom 𝒟 ℰ where
  fA := fA
  fX := fX
  fI := fI
  g := fun _ _ => ∅
  kind_eq := kind_eq
  mark_eq := mark_eq
  idx_eq := idx_eq
  base_eq x i := by
    have h1 : ℰ.mark (fI i) ∈ ℰ.S (fX x) ↔ 𝒟.mark i ∈ 𝒟.S x := by
      rw [mark_eq, S_eq, fA.injective.mem_set_image]
    have h2 : fX x ∈ ℰ.D (fI i) ↔ x ∈ 𝒟.D i := by rw [D_eq, Finset.mem_map' fX]
    have h3 := not_gam_empty (𝒟.idx i)
    rw [base, base, h1, h2]
    grind

theorem ofPlain_isPlain (fA : 𝒟.A ↪ ℰ.A) (fX : 𝒟.X ↪ ℰ.X) (fI : 𝒟.I ↪ ℰ.I)
    (kind_eq : ∀ a, ℰ.kind (fA a) = 𝒟.kind a) (mark_eq : ∀ i, ℰ.mark (fI i) = fA (𝒟.mark i))
    (idx_eq : ∀ i, ℰ.idx (fI i) = 𝒟.idx i) (S_eq : ∀ x, ℰ.S (fX x) = fA '' 𝒟.S x)
    (D_eq : ∀ i, ℰ.D (fI i) = (𝒟.D i).map fX) :
    (ofPlain fA fX fI kind_eq mark_eq idx_eq S_eq D_eq).IsPlain :=
  ⟨fun _ _ => rfl, S_eq, D_eq⟩

/-- The support of an old column contains only old rows. -/
theorem IsPlain.mem_range {h : Hom 𝒟 ℰ} (hh : h.IsPlain) (i : 𝒟.I) :
    ∀ x ∈ ℰ.D (h.fI i), x ∈ Set.range h.fX := by
  intro x hx
  rw [hh.D_eq, Finset.mem_map] at hx
  obtain ⟨y, -, rfl⟩ := hx
  exact ⟨y, rfl⟩

/-- The identity morphism. -/
def id (𝒟 : Data Λ) : Hom 𝒟 𝒟 :=
  ofPlain (.refl _) (.refl _) (.refl _) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => by simp) (fun _ => by simp)

theorem id_isPlain : (id 𝒟).IsPlain := ofPlain_isPlain ..

@[simp] theorem id_fA : (id 𝒟).fA = .refl _ := rfl
@[simp] theorem id_fX : (id 𝒟).fX = .refl _ := rfl
@[simp] theorem id_fI : (id 𝒟).fI = .refl _ := rfl

variable [DecidableEq Λ]

theorem IsPlain.toEmb_rd {h : Hom 𝒟 ℰ} (hh : h.IsPlain) (x : 𝒟.X) (a : 𝒟.A) (k : Finset Λ) :
    h.toEmb (.rd x a k) = .rd (h.fX x) (h.fA a) k := by
  rw [Hom.toEmb_rd, hh.g_eq, ← Finset.bot_eq_empty, symmDiff_bot]

/-- The embedding given by a plain morphism is strong. -/
theorem IsPlain.strong [Infinite Λ] {h : Hom 𝒟 ℰ} (hh : h.IsPlain) (hℰ : #ℰ.X ≤ #Λ) :
    Strong h.toEmb.toHom.range :=
  h.strong hℰ hh.mem_range

@[simp] theorem toEmb_id (y : 𝒟.El) : (id 𝒟).toEmb y = y := by
  rcases y with a | x | i | ⟨x, a, k⟩
  · rfl
  · rfl
  · rfl
  · simp [id_isPlain.toEmb_rd]

/-- The composition of morphisms. -/
def comp (h₂ : Hom ℰ ℳ) (h₁ : Hom 𝒟 ℰ) : Hom 𝒟 ℳ where
  fA := h₁.fA.trans h₂.fA
  fX := h₁.fX.trans h₂.fX
  fI := h₁.fI.trans h₂.fI
  g := fun x a => h₁.g x a ∆ h₂.g (h₁.fX x) (h₁.fA a)
  kind_eq a := by simp [h₁.kind_eq, h₂.kind_eq]
  mark_eq i := by simp [h₁.mark_eq, h₂.mark_eq]
  idx_eq i := by simp [h₁.idx_eq, h₂.idx_eq]
  base_eq x i := by
    rw [h₁.base_eq, h₂.base_eq, gam_symmDiff, h₁.mark_eq, h₁.idx_eq]
    simp only [Function.Embedding.trans_apply]
    grind

@[simp] theorem comp_fA (h₂ : Hom ℰ ℳ) (h₁ : Hom 𝒟 ℰ) :
    (h₂.comp h₁).fA = h₁.fA.trans h₂.fA := rfl
@[simp] theorem comp_fX (h₂ : Hom ℰ ℳ) (h₁ : Hom 𝒟 ℰ) :
    (h₂.comp h₁).fX = h₁.fX.trans h₂.fX := rfl
@[simp] theorem comp_fI (h₂ : Hom ℰ ℳ) (h₁ : Hom 𝒟 ℰ) :
    (h₂.comp h₁).fI = h₁.fI.trans h₂.fI := rfl

@[simp] theorem toEmb_comp_apply (h₂ : Hom ℰ ℳ) (h₁ : Hom 𝒟 ℰ) (y : 𝒟.El) :
    (h₂.comp h₁).toEmb y = h₂.toEmb (h₁.toEmb y) := by
  rcases y with a | x | i | ⟨x, a, k⟩
  · rfl
  · rfl
  · rfl
  · simp [comp, symmDiff_assoc]

theorem toEmb_comp (h₂ : Hom ℰ ℳ) (h₁ : Hom 𝒟 ℰ) :
    (h₂.comp h₁).toEmb = h₂.toEmb.comp h₁.toEmb := by
  ext y
  simp

theorem IsPlain.comp {h₂ : Hom ℰ ℳ} {h₁ : Hom 𝒟 ℰ} (hh₂ : h₂.IsPlain) (hh₁ : h₁.IsPlain) :
    (h₂.comp h₁).IsPlain where
  g_eq x a := by simp [Hom.comp, hh₁.g_eq, hh₂.g_eq]
  S_eq x := (hh₂.S_eq _).trans (by rw [hh₁.S_eq, Set.image_image]; rfl)
  D_eq i := (hh₂.D_eq _).trans (by rw [hh₁.D_eq, Finset.map_map]; rfl)

end Hom

/-! ### Extensions -/

/-- An *extension* of `𝒟` by new marks, rows and columns. The new rows select marks of `𝒟` only. -/
structure Ext (𝒟 : Data Λ) where
  /-- The new marks. -/
  A : Type u
  /-- The kind of a new mark. -/
  kind : A → Kind Λ
  /-- The new rows. -/
  X : Type u
  /-- The marks that a new row selects. -/
  S : X → Set 𝒟.A
  injOn : ∀ x, Set.InjOn 𝒟.kind (S x)
  /-- The new columns. -/
  I : Type u
  /-- The mark of a new column. -/
  mark : I → 𝒟.A ⊕ A
  /-- The index of a new column. -/
  idx : I → Λ
  /-- The support of a new column. -/
  D : I → Finset (𝒟.X ⊕ X)
  exists_col : ∀ (a : A) (u : Λ), ∃ i, mark i = .inr a ∧ idx i = u

/-- The data `𝒟` together with an extension. -/
abbrev Ext.toData (E : 𝒟.Ext) : Data Λ where
  A := 𝒟.A ⊕ E.A
  kind := Sum.elim 𝒟.kind E.kind
  X := 𝒟.X ⊕ E.X
  S := Sum.elim (fun x => Sum.inl '' 𝒟.S x) (fun x => Sum.inl '' E.S x)
  injOn := by
    rintro (x | x) _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩ h
    · exact congrArg _ (𝒟.injOn x ha ha' h)
    · exact congrArg _ (E.injOn x ha ha' h)
  I := 𝒟.I ⊕ E.I
  mark := Sum.elim (fun i => .inl (𝒟.mark i)) E.mark
  idx := Sum.elim 𝒟.idx E.idx
  D := Sum.elim (fun i => (𝒟.D i).map .inl) E.D
  exists_col := by
    rintro (a | a) u
    · obtain ⟨i, h1, h2⟩ := 𝒟.exists_col a u
      exact ⟨.inl i, congrArg _ h1, h2⟩
    · obtain ⟨i, h1, h2⟩ := E.exists_col a u
      exact ⟨.inr i, h1, h2⟩

/-- The inclusion of `𝒟` in an extension. -/
def Ext.inl (E : 𝒟.Ext) : Hom 𝒟 E.toData :=
  Hom.ofPlain .inl .inl .inl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl)

theorem Ext.inl_isPlain (E : 𝒟.Ext) : E.inl.IsPlain := Hom.ofPlain_isPlain ..

@[simp] theorem Ext.inl_fA (E : 𝒟.Ext) : E.inl.fA = .inl := rfl
@[simp] theorem Ext.inl_fX (E : 𝒟.Ext) : E.inl.fX = .inl := rfl
@[simp] theorem Ext.inl_fI (E : 𝒟.Ext) : E.inl.fI = .inl := rfl

/-- The sets of marks that a row may select. -/
def Selector (𝒟 : Data Λ) : Type u := {S : Set 𝒟.A // Set.InjOn 𝒟.kind S}

/-- For `𝒟 → ℳ → 𝒩`: outside `ℳ`, the data `𝒩` have room for all extensions of `𝒟` by at most `|Λ|`
elements. For `𝒟 = ℳ` this plays the role of the condition "`𝒩` is full over `𝒟`" of the paper on
P0083. -/
structure Room (m : Hom 𝒟 ℳ) (k : Hom ℳ 𝒩) where
  /-- The room for new marks. -/
  nA : Kind Λ × Λ ↪ 𝒩.A
  /-- The room for new rows. -/
  nX : 𝒟.Selector × Λ ↪ 𝒩.X
  kind_nA : ∀ p, 𝒩.kind (nA p) = p.1
  nA_notMem : ∀ p, nA p ∉ Set.range k.fA
  S_nX : ∀ p, 𝒩.S (nX p) = k.fA '' (m.fA '' p.1.1)
  nX_notMem : ∀ p, nX p ∉ Set.range k.fX
  /-- The room for new columns. -/
  newI : Set 𝒩.I
  newI_notMem : ∀ i, k.fI i ∉ newI
  exists_nI : ∀ (a : 𝒩.A) (u : Λ) (D : Finset 𝒩.X), (a ∈ Set.range k.fA ∨ a ∈ Set.range nA) →
    (∀ x ∈ D, x ∈ Set.range k.fX ∨ x ∈ Set.range nX) →
    ∃ n : Λ ↪ 𝒩.I, ∀ ξ, 𝒩.mark (n ξ) = a ∧ 𝒩.idx (n ξ) = u ∧ 𝒩.D (n ξ) = D ∧ n ξ ∈ newI

/-- **The extension lemma.** Every extension of `𝒟` with at most `|Λ|` elements embeds into `𝒩` over
`𝒟`, with its new elements outside `ℳ`. -/
theorem Room.exists_hom [DecidableEq Λ] {m : Hom 𝒟 ℳ} {k : Hom ℳ 𝒩} (hm : m.IsPlain)
    (hk : k.IsPlain) (r : Room m k) (E : 𝒟.Ext) (hE : #E.toData.El ≤ #Λ) :
    ∃ f : Hom E.toData 𝒩, f.IsPlain ∧ (∀ y, f.toEmb (E.inl.toEmb y) = k.toEmb (m.toEmb y)) ∧
      (∀ a, ∃ p, f.fA (.inr a) = r.nA p) ∧
      (∀ x, ∃ ξ, f.fX (.inr x) = r.nX (⟨E.S x, E.injOn x⟩, ξ)) ∧
      ∀ i, f.fI (.inr i) ∈ r.newI := by
  -- the new marks, rows and columns are enumerated by `Λ`
  obtain ⟨ζ⟩ : Nonempty (E.toData.El ↪ Λ) := hE
  let ζA : E.A ↪ Λ := ⟨fun a => ζ (.mark (.inr a)), fun a a' h => by simpa using h⟩
  let ζX : E.X ↪ Λ := ⟨fun x => ζ (.row (.inr x)), fun x x' h => by simpa using h⟩
  let ζI : E.I ↪ Λ := ⟨fun i => ζ (.col (.inr i)), fun i i' h => by simpa using h⟩
  -- the map on marks
  let fA : E.toData.A ↪ 𝒩.A := ⟨Sum.elim (fun a => k.fA (m.fA a))
      (fun a => r.nA (E.kind a, ζA a)), by
    refine Function.Injective.sumElim (k.fA.injective.comp m.fA.injective) ?_ ?_
    · intro a a' h
      exact ζA.injective (congrArg Prod.snd (r.nA.injective h))
    · intro a a' h
      exact r.nA_notMem _ ⟨_, h⟩⟩
  -- the map on rows
  let fX : E.toData.X ↪ 𝒩.X := ⟨Sum.elim (fun x => k.fX (m.fX x))
      (fun x => r.nX (⟨E.S x, E.injOn x⟩, ζX x)), by
    refine Function.Injective.sumElim (k.fX.injective.comp m.fX.injective) ?_ ?_
    · intro a a' h
      exact ζX.injective (congrArg Prod.snd (r.nX.injective h))
    · intro a a' h
      exact r.nX_notMem _ ⟨_, h⟩⟩
  -- the map on columns
  have hA : ∀ a, fA a ∈ Set.range k.fA ∨ fA a ∈ Set.range r.nA := by
    rintro (a | a)
    · exact .inl ⟨_, rfl⟩
    · exact .inr ⟨_, rfl⟩
  have hX : ∀ (D : Finset E.toData.X), ∀ x ∈ D.map fX,
      x ∈ Set.range k.fX ∨ x ∈ Set.range r.nX := by
    intro D x hx
    obtain ⟨y | y, -, rfl⟩ := Finset.mem_map.1 hx
    · exact .inl ⟨_, rfl⟩
    · exact .inr ⟨_, rfl⟩
  choose n hn1 hn2 hn3 hn4 using fun (a : E.toData.A) (u : Λ) (D : Finset E.toData.X) =>
    r.exists_nI (fA a) u (D.map fX) (hA a) (hX D)
  let fI : E.toData.I ↪ 𝒩.I := ⟨Sum.elim (fun i => k.fI (m.fI i))
      (fun i => n (E.mark i) (E.idx i) (E.D i) (ζI i)), by
    refine Function.Injective.sumElim (k.fI.injective.comp m.fI.injective) ?_ ?_
    · intro i i' h
      change n (E.mark i) (E.idx i) (E.D i) (ζI i) = n (E.mark i') (E.idx i') (E.D i') (ζI i') at h
      have h1 : E.mark i = E.mark i' := fA.injective
        ((hn1 _ _ _ _).symm.trans ((congrArg 𝒩.mark h).trans (hn1 _ _ _ _)))
      have h2 : E.idx i = E.idx i' :=
        (hn2 _ _ _ _).symm.trans ((congrArg 𝒩.idx h).trans (hn2 _ _ _ _))
      have h3 : E.D i = E.D i' := Finset.map_injective fX
        ((hn3 _ _ _ _).symm.trans ((congrArg 𝒩.D h).trans (hn3 _ _ _ _)))
      rw [h1, h2, h3] at h
      exact ζI.injective ((n _ _ _).injective h)
    · intro i i' h
      exact r.newI_notMem (m.fI i) (h ▸ hn4 _ _ _ _)⟩
  let f : Hom E.toData 𝒩 := Hom.ofPlain fA fX fI
    (by
      rintro (a | a)
      · exact (k.kind_eq _).trans (m.kind_eq _)
      · exact r.kind_nA _)
    (by
      rintro (i | i)
      · exact (k.mark_eq _).trans (congrArg _ (m.mark_eq _))
      · exact hn1 _ _ _ _)
    (by
      rintro (i | i)
      · exact (k.idx_eq _).trans (m.idx_eq _)
      · exact hn2 _ _ _ _)
    (by
      rintro (x | x)
      · refine (hk.S_eq _).trans ?_
        rw [hm.S_eq, Set.image_image]
        exact (Set.image_image fA Sum.inl _).symm
      · refine (r.S_nX _).trans ?_
        rw [Set.image_image]
        exact (Set.image_image fA Sum.inl _).symm)
    (by
      rintro (i | i)
      · refine (hk.D_eq _).trans ?_
        rw [hm.D_eq, Finset.map_map]
        exact (Finset.map_map .inl fX _).symm
      · exact hn3 _ _ _ _)
  have hf : f.IsPlain := Hom.ofPlain_isPlain ..
  refine ⟨f, hf, ?_, fun a => ⟨_, rfl⟩, fun x => ⟨_, rfl⟩, fun i => hn4 _ _ _ _⟩
  rintro (a | x | i | ⟨x, a, g⟩)
  · rfl
  · rfl
  · rfl
  · rw [E.inl_isPlain.toEmb_rd, hf.toEmb_rd, hm.toEmb_rd, hk.toEmb_rd]
    rfl

end Data

end P0083
