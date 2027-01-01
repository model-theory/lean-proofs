module

public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.ModelTheory.Substructures
public import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# P0083: the structures of the class

Let `Λ` be an infinite set. Our structures consist of *marks*, *rows*, *columns* and *readings*.
Every mark has a kind, which is an element of a set `Kind Λ` that belongs to `Λ`. Every column has a
mark and an index in `Λ`. Every reading has a row and a mark. For every reading `e` and every column
`i` with the same mark there is a value in `F₂`. A group `G` of functions from `Λ` to `F₂` acts on
the readings with a given row and mark, freely and transitively, and `g ∈ G` changes the values at
the columns of index `u` by `g(u)`.

The group `G` consists of the functions `γ_D = 1_D + |D|` for the finite sets `D ⊆ Λ`. Since
`γ_D + γ_D' = γ_{D ∆ D'}`, we use the finite sets themselves as group elements, with the symmetric
difference as addition.

## Definitions

* `P0083.gam D u`: the value `γ_D(u)` is `1`.
* `P0083.Kind Λ`: the set of kinds. It is chosen together with `Λ` (`P0083.HasKinds`).
* `P0083.Lang Λ`: the language; `markOf`, `rowOf`, `act`, `Is`, `Val`: its symbols, as functions and
  relations on a structure; `IsRd e x a`: `e` is a reading with row `x` and mark `a`; `IsCol i a u`:
  `i` is a column with mark `a` and index `u`.
* `P0083.FrameOn T`: the substructure `T` satisfies the conditions above.
* `P0083.PresOn T R Q`, `P0083.MemOn T`: the finiteness condition that defines the class.
* `P0083.StrongOn S T`: the substructure `S` is a strong substructure of `T`.
* `P0083.Mem`, `P0083.Strong`: the same notions for a whole structure. This is the class of P0083.
* `P0083.Sel S x a`: the row `x` *selects* the mark `a` of `S`.
* `P0083.dif i t`: the rows at which the columns `i` and `t` differ.

All notions are relative: they are defined for substructures of one structure `N`. The file
`P0083.Invariance` proves that they are invariant under embeddings. So it does not matter in which
structure they are evaluated.

The construction is that of the paper on P0083, *Short limit models can be isomorphic without
tameness*. The docstrings below mention its notation.
-/

@[expose] public section

universe u

namespace P0083

open FirstOrder FirstOrder.Language Cardinal
open scoped symmDiff

variable {Λ : Type u}

/-! ### The group -/

/-- The group `G` of the paper: for a finite set `D`, the function `γ_D = 1_D + |D|` from `Λ` to
`F₂`. The proposition `gam D u` says that `γ_D(u) = 1`. The sum of `γ_D` and `γ_D'` is `γ_{D ∆ D'}`.
-/
def gam (D : Finset Λ) (u : Λ) : Prop := Xor (u ∈ D) (Odd D.card)

theorem odd_card_symmDiff [DecidableEq Λ] (D D' : Finset Λ) :
    Odd (D ∆ D').card ↔ Xor (Odd D.card) (Odd D'.card) := by
  have h : (D ∆ D').card = (D \ D').card + (D' \ D).card := by
    exact Finset.card_union_of_disjoint disjoint_sdiff_sdiff
  have h1 := Finset.card_sdiff_add_card_inter D D'
  have h2 := Finset.card_sdiff_add_card_inter D' D
  rw [Finset.inter_comm] at h2
  simp only [Xor, Nat.odd_iff]
  omega

theorem gam_symmDiff [DecidableEq Λ] (D D' : Finset Λ) (u : Λ) :
    gam (D ∆ D') u ↔ Xor (gam D u) (gam D' u) := by
  simp only [gam, odd_card_symmDiff, Finset.mem_symmDiff, Xor]
  tauto

theorem not_gam_empty (u : Λ) : ¬ gam ∅ u := by simp [gam]

theorem gam_singleton (ξ u : Λ) : gam {ξ} u ↔ u ≠ ξ := by simp [gam, Xor]

theorem exists_gam [Nontrivial Λ] (u : Λ) : ∃ D : Finset Λ, gam D u := by
  obtain ⟨v, hv⟩ := exists_ne u
  exact ⟨{v}, (gam_singleton v u).2 hv.symm⟩

theorem exists_not_gam [Infinite Λ] (D : Finset Λ) : ∃ u, ¬ gam D u := by
  by_cases h : Odd D.card
  · obtain ⟨u, hu⟩ := Finset.card_pos.1 h.pos
    exact ⟨u, by simp [gam, hu, h]⟩
  · obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset D
    exact ⟨u, by simp [gam, hu, h]⟩

theorem eq_empty_of_forall_not_gam [Infinite Λ] {D : Finset Λ} (h : ∀ u, ¬ gam D u) : D = ∅ := by
  by_contra hD
  obtain ⟨u, hu⟩ := Finset.ne_empty_iff_nonempty.1 hD
  obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset D
  have h1 := h u
  have h2 := h v
  simp [gam, hu] at h1
  simp [gam, hv] at h2
  exact (Nat.not_odd_iff_even.2 h2) h1

theorem gam_injective [Infinite Λ] [DecidableEq Λ] {D D' : Finset Λ}
    (h : ∀ u, gam D u ↔ gam D' u) : D = D' := by
  refine symmDiff_eq_bot.1 (eq_empty_of_forall_not_gam fun u => ?_)
  rw [gam_symmDiff, h u, xor_self]
  exact not_false

/-! ### The language -/

/-- The choice of a set of *kinds* for the set `Λ`. In the paper the kinds are the ordinals less
than a regular cardinal `μ`. -/
class HasKinds (Λ : Type u) where
  /-- The set of kinds. -/
  Kind : Type u

/-- The set of the *kinds* of marks that belongs to `Λ`. -/
abbrev Kind (Λ : Type u) [HasKinds Λ] : Type u := HasKinds.Kind Λ

variable [HasKinds Λ]

/-- The sorts of elements: marks of kind `ν`, rows, columns of index `u`, readings. -/
inductive Srt (Λ : Type u) [HasKinds Λ] : Type u
  | mark (ν : Kind Λ) | row | col (u : Λ) | rd

/-- The function symbols: the mark of a column or of a reading, the row of a reading, and the action
of the group elements. -/
inductive Func (Λ : Type u) : ℕ → Type u
  | markOf : Func Λ 1
  | rowOf : Func Λ 1
  | act (D : Finset Λ) : Func Λ 1

/-- The relation symbols: the sorts, and the value of a reading at a column. -/
inductive Rel (Λ : Type u) [HasKinds Λ] : ℕ → Type u
  | is (s : Srt Λ) : Rel Λ 1
  | val : Rel Λ 2

/-- The language of the class. -/
def Lang (Λ : Type u) [HasKinds Λ] : Language.{u, u} := ⟨Func Λ, Rel Λ⟩

theorem card_lang_le [Infinite Λ] : (Lang Λ).card ≤ #Λ + #(Kind Λ) := by
  let f : ℕ × Finset Λ × Λ ⊕ Kind Λ → (Lang Λ).Symbols
    | .inl (0, _, _) => .inl ⟨1, Func.markOf⟩
    | .inl (1, _, _) => .inl ⟨1, Func.rowOf⟩
    | .inl (2, D, _) => .inl ⟨1, Func.act D⟩
    | .inl (3, _, _) => .inr ⟨1, Rel.is .row⟩
    | .inl (4, _, u) => .inr ⟨1, Rel.is (.col u)⟩
    | .inl (5, _, _) => .inr ⟨1, Rel.is .rd⟩
    | .inl (_, _, _) => .inr ⟨2, Rel.val⟩
    | .inr ν => .inr ⟨1, Rel.is (.mark ν)⟩
  have hf : Function.Surjective f := by
    obtain ⟨u₀⟩ : Nonempty Λ := inferInstance
    rintro (⟨_, _ | _ | D⟩ | ⟨_, _ | _⟩)
    · exact ⟨.inl (0, ∅, u₀), rfl⟩
    · exact ⟨.inl (1, ∅, u₀), rfl⟩
    · exact ⟨.inl (2, D, u₀), rfl⟩
    · rename_i s
      rcases s with ν | _ | u | _
      · exact ⟨.inr ν, rfl⟩
      · exact ⟨.inl (3, ∅, u₀), rfl⟩
      · exact ⟨.inl (4, ∅, u), rfl⟩
      · exact ⟨.inl (5, ∅, u₀), rfl⟩
    · exact ⟨.inl (6, ∅, u₀), rfl⟩
  have h0 : ℵ₀ ≤ #Λ := Cardinal.aleph0_le_mk Λ
  refine (Cardinal.mk_le_of_surjective hf).trans (le_of_eq ?_)
  simp [Cardinal.mk_finset_of_infinite, Cardinal.mul_eq_self h0, Cardinal.aleph0_mul_eq h0]

section Symbols

variable (Λ) {N : Type u} [(Lang Λ).Structure N]

/-- The mark of a column or of a reading; the identity on marks and rows. -/
def markOf (x : N) : N := Structure.funMap (L := Lang Λ) (Func.markOf : Func Λ 1) ![x]

/-- The row of a reading; the identity on all other elements. -/
def rowOf (x : N) : N := Structure.funMap (L := Lang Λ) (Func.rowOf : Func Λ 1) ![x]

/-- The element `x` is of sort `s`. -/
def Is (s : Srt Λ) (x : N) : Prop := Structure.RelMap (L := Lang Λ) (Rel.is s : Rel Λ 1) ![x]

/-- The reading `e` has the value `1` at the column `i`. -/
def Val (e i : N) : Prop := Structure.RelMap (L := Lang Λ) (Rel.val : Rel Λ 2) ![e, i]

/-- `e` is a reading with row `x` and mark `a`: an element of the set `E_{x,a}` of the paper. -/
def IsRd (e x a : N) : Prop := Is Λ .rd e ∧ rowOf Λ e = x ∧ markOf Λ e = a

/-- `i` is a column with mark `a` and index `u`: an element of the set `I_{a,u}` of the paper. -/
def IsCol (i a : N) (u : Λ) : Prop := Is Λ (.col u) i ∧ markOf Λ i = a

end Symbols

/-- The action of `γ_D` on readings; the identity on all other elements. -/
def act {N : Type u} [(Lang Λ).Structure N] (D : Finset Λ) (x : N) : N :=
  Structure.funMap (L := Lang Λ) (Func.act D : Func Λ 1) ![x]

section Symbols

variable {N : Type u} [(Lang Λ).Structure N]

theorem funMap_markOf (v : Fin 1 → N) :
    Structure.funMap (L := Lang Λ) (Func.markOf : Func Λ 1) v = markOf Λ (v 0) := by
  rw [markOf]; congr; funext i; rw [Subsingleton.elim i 0]; rfl

theorem funMap_rowOf (v : Fin 1 → N) :
    Structure.funMap (L := Lang Λ) (Func.rowOf : Func Λ 1) v = rowOf Λ (v 0) := by
  rw [rowOf]; congr; funext i; rw [Subsingleton.elim i 0]; rfl

theorem funMap_act (D : Finset Λ) (v : Fin 1 → N) :
    Structure.funMap (L := Lang Λ) (Func.act D : Func Λ 1) v = act D (v 0) := by
  rw [act]; congr; funext i; rw [Subsingleton.elim i 0]; rfl

theorem relMap_is (s : Srt Λ) (v : Fin 1 → N) :
    Structure.RelMap (L := Lang Λ) (Rel.is s : Rel Λ 1) v ↔ Is Λ s (v 0) := by
  have : v = ![v 0] := by funext i; rw [Subsingleton.elim i 0]; rfl
  rw [Is, ← this]

theorem relMap_val (v : Fin 2 → N) :
    Structure.RelMap (L := Lang Λ) (Rel.val : Rel Λ 2) v ↔ Val Λ (v 0) (v 1) := by
  have : v = ![v 0, v 1] := by
    funext i
    match i with
    | 0 => rfl
    | 1 => rfl
  rw [Val, ← this]

end Symbols

/-- A structure for the language, given by its operations. -/
@[instance_reducible]
def mkStructure {N : Type u} (mk rw : N → N) (ac : Finset Λ → N → N) (is : Srt Λ → N → Prop)
    (val : N → N → Prop) : (Lang Λ).Structure N where
  funMap := fun {n} (f : Func Λ n) v => match n, f, v with
    | _, .markOf, v => mk (v 0)
    | _, .rowOf, v => rw (v 0)
    | _, .act D, v => ac D (v 0)
  RelMap := fun {n} (r : Rel Λ n) v => match n, r, v with
    | _, .is s, v => is s (v 0)
    | _, .val, v => val (v 0) (v 1)

/-! ### Embeddings -/

section Embeddings

variable {M N : Type u} [(Lang Λ).Structure M] [(Lang Λ).Structure N]

/-- An injective map that respects the operations is an embedding. -/
def mkEmb (f : M ↪ N) (h1 : ∀ x, f (markOf Λ x) = markOf Λ (f x))
    (h2 : ∀ x, f (rowOf Λ x) = rowOf Λ (f x)) (h3 : ∀ (D : Finset Λ) x, f (act D x) = act D (f x))
    (h4 : ∀ s x, Is Λ s (f x) ↔ Is Λ s x) (h5 : ∀ e i, Val Λ (f e) (f i) ↔ Val Λ e i) :
    M ↪[Lang Λ] N where
  toEmbedding := f
  map_fun' := by
    rintro _ (_ | _ | D) v
    · exact (congrArg f (funMap_markOf v)).trans ((h1 _).trans (funMap_markOf (f ∘ v)).symm)
    · exact (congrArg f (funMap_rowOf v)).trans ((h2 _).trans (funMap_rowOf (f ∘ v)).symm)
    · exact (congrArg f (funMap_act D v)).trans ((h3 D _).trans (funMap_act D (f ∘ v)).symm)
  map_rel' := by
    rintro _ (s | _) v
    · exact (relMap_is s (f ∘ v)).trans ((h4 s _).trans (relMap_is s v).symm)
    · exact (relMap_val (f ∘ v)).trans ((h5 _ _).trans (relMap_val v).symm)

@[simp] theorem mkEmb_apply (f : M ↪ N) (h1 h2 h3 h4 h5) (x : M) :
    (mkEmb (Λ := Λ) f h1 h2 h3 h4 h5) x = f x := rfl

/-- A surjective embedding, as an isomorphism. -/
noncomputable def equivOfSurjective (f : M ↪[Lang Λ] N) (hf : Function.Surjective f) :
    M ≃[Lang Λ] N :=
  ⟨Equiv.ofBijective f ⟨f.injective, hf⟩, fun g v => f.map_fun g v, fun r v => f.map_rel r v⟩

@[simp] theorem equivOfSurjective_apply (f : M ↪[Lang Λ] N) (hf : Function.Surjective f) (x : M) :
    equivOfSurjective f hf x = f x := rfl

variable (f : M ↪[Lang Λ] N) {s : Srt Λ} {x e i a : M} {D : Finset Λ} {u : Λ}

@[simp] theorem map_markOf : f (markOf Λ x) = markOf Λ (f x) :=
  (f.map_fun (Func.markOf : Func Λ 1) ![x]).trans (funMap_markOf _)

@[simp] theorem map_rowOf : f (rowOf Λ x) = rowOf Λ (f x) :=
  (f.map_fun (Func.rowOf : Func Λ 1) ![x]).trans (funMap_rowOf _)

@[simp] theorem map_act : f (act D x) = act D (f x) :=
  (f.map_fun (Func.act D : Func Λ 1) ![x]).trans (funMap_act D _)

@[simp] theorem is_map_iff : Is Λ s (f x) ↔ Is Λ s x :=
  (relMap_is s (f ∘ ![x])).symm.trans (f.map_rel (Rel.is s : Rel Λ 1) ![x])

@[simp] theorem val_map_iff : Val Λ (f e) (f i) ↔ Val Λ e i :=
  (relMap_val (f ∘ ![e, i])).symm.trans (f.map_rel (Rel.val : Rel Λ 2) ![e, i])

@[simp] theorem isRd_map_iff : IsRd Λ (f e) (f x) (f a) ↔ IsRd Λ e x a := by
  simp only [IsRd, is_map_iff, ← map_rowOf, ← map_markOf, f.injective.eq_iff]

@[simp] theorem isCol_map_iff : IsCol Λ (f i) (f a) u ↔ IsCol Λ i a u := by
  simp only [IsCol, is_map_iff, ← map_markOf, f.injective.eq_iff]

end Embeddings

/-! ### Frames and the class -/

section Definitions

variable [DecidableEq Λ] {N : Type u} [(Lang Λ).Structure N]

/-- The substructure `T` is a *frame*: a "structure" in the sense of the paper. -/
structure FrameOn (T : (Lang Λ).Substructure N) : Prop where
  /-- Every element has exactly one sort. -/
  sort : ∀ x ∈ T, ∃! s : Srt Λ, Is Λ s x
  markOf_col : ∀ i ∈ T, ∀ u, Is Λ (.col u) i → ∃ ν, Is Λ (.mark ν) (markOf Λ i)
  markOf_rd : ∀ e ∈ T, Is Λ .rd e → ∃ ν, Is Λ (.mark ν) (markOf Λ e)
  rowOf_rd : ∀ e ∈ T, Is Λ .rd e → Is Λ .row (rowOf Λ e)
  markOf_mark : ∀ a ∈ T, ∀ ν, Is Λ (.mark ν) a → markOf Λ a = a
  markOf_row : ∀ x ∈ T, Is Λ .row x → markOf Λ x = x
  rowOf_eq : ∀ x ∈ T, ¬ Is Λ .rd x → rowOf Λ x = x
  act_eq : ∀ x ∈ T, ¬ Is Λ .rd x → ∀ D : Finset Λ, act D x = x
  act_rd : ∀ e ∈ T, ∀ x a, IsRd Λ e x a → ∀ D : Finset Λ, IsRd Λ (act D e) x a
  act_act : ∀ e ∈ T, ∀ D D' : Finset Λ, act D (act D' e) = act (D ∆ D') e
  /-- The group acts freely on the readings. -/
  act_free : ∀ e ∈ T, Is Λ .rd e → ∀ D : Finset Λ, act D e = e ↔ D = ∅
  /-- The group acts transitively on the readings with a given row and mark. -/
  act_trans : ∀ x a, ∀ e ∈ T, ∀ e' ∈ T, IsRd Λ e x a → IsRd Λ e' x a →
    ∃ D : Finset Λ, act D e = e'
  /-- There are columns with every mark and every index. -/
  exists_col : ∀ a ∈ T, ∀ ν, Is Λ (.mark ν) a → ∀ u, ∃ i ∈ T, IsCol Λ i a u
  /-- There are readings with every row and every mark. -/
  exists_rd : ∀ x ∈ T, Is Λ .row x → ∀ a ∈ T, ∀ ν, Is Λ (.mark ν) a → ∃ e ∈ T, IsRd Λ e x a
  val_dom : ∀ e ∈ T, ∀ i ∈ T, Val Λ e i → ∃ x a u, IsRd Λ e x a ∧ IsCol Λ i a u
  /-- The group element `g` changes the values at the columns of index `u` by `g(u)`. -/
  val_act : ∀ e ∈ T, ∀ i ∈ T, ∀ x a u, IsRd Λ e x a → IsCol Λ i a u → ∀ D : Finset Λ,
    (Val Λ (act D e) i ↔ Xor (Val Λ e i) (gam D u))

/-- The pair `(R, Q)` is a *presentation* of `T`. The set `R` contains a reading for every row and
every mark, and `Q` is the set of those readings that "should be constantly `1`"; the others "should
be constantly `0`". At every column, all but finitely many rows are as they should be. Two different
marks of the same kind have at most `|Λ|` common rows whose readings are in `Q`. -/
structure PresOn (T : (Lang Λ).Substructure N) (R Q : Set N) : Prop where
  subset : R ⊆ T
  exists_rd : ∀ x ∈ T, Is Λ .row x → ∀ a ∈ T, ∀ ν, Is Λ (.mark ν) a → ∃ e ∈ R, IsRd Λ e x a
  finite : ∀ i ∈ T, ∀ a u, IsCol Λ i a u →
    {x | ∃ e ∈ R, IsRd Λ e x a ∧ ¬ (Val Λ e i ↔ e ∈ Q)}.Finite
  small : ∀ a ∈ T, ∀ a' ∈ T, ∀ ν, Is Λ (.mark ν) a → Is Λ (.mark ν) a' → a ≠ a' →
    #{x | (∃ e ∈ R, e ∈ Q ∧ IsRd Λ e x a) ∧ ∃ e ∈ R, e ∈ Q ∧ IsRd Λ e x a'} ≤ #Λ

/-- The substructure `T` belongs to the class. -/
def MemOn (T : (Lang Λ).Substructure N) : Prop := FrameOn T ∧ ∃ R Q : Set N, PresOn T R Q

/-- In `T`, the row `x` *selects* the mark `a` of `S`: some reading with row `x` and mark `a` is
constantly `1` on the columns in `S`. -/
def SelIn (T S : (Lang Λ).Substructure N) (x a : N) : Prop :=
  ∃ e ∈ T, IsRd Λ e x a ∧ ∀ i ∈ S, ∀ u, IsCol Λ i a u → Val Λ e i

/-- The substructure `T` belongs to the class, and `S` is a strong substructure of `T`. -/
structure StrongOn (S T : (Lang Λ).Substructure N) : Prop where
  le : S ≤ T
  mem : MemOn T
  frame : FrameOn S
  /-- A new row has, at every mark of `S`, a reading that is constant on the columns in `S`. -/
  const : ∀ x ∈ T, x ∉ S → Is Λ .row x → ∀ a ∈ S, ∀ ν, Is Λ (.mark ν) a →
    ∃ e ∈ T, IsRd Λ e x a ∧ ∃ b : Prop, ∀ i ∈ S, ∀ u, IsCol Λ i a u → (Val Λ e i ↔ b)
  /-- A new row selects at most one mark of each kind. -/
  sel : ∀ x ∈ T, x ∉ S → Is Λ .row x → ∀ ν, ∀ a ∈ S, ∀ a' ∈ S, Is Λ (.mark ν) a →
    Is Λ (.mark ν) a' → SelIn T S x a → SelIn T S x a' → a = a'

/-- The class of P0083. -/
def Mem (Λ : Type u) [HasKinds Λ] [DecidableEq Λ] (N : Type u) [(Lang Λ).Structure N] : Prop :=
  MemOn (⊤ : (Lang Λ).Substructure N)

/-- The structure `N` belongs to the class, and `S` is a strong substructure of `N`. -/
def Strong (S : (Lang Λ).Substructure N) : Prop := StrongOn S ⊤

/-- The row `x` *selects* the mark `a` of `S`. -/
def Sel (S : (Lang Λ).Substructure N) (x a : N) : Prop := SelIn ⊤ S x a

omit [DecidableEq Λ] in
variable (Λ) in
/-- The rows at which the columns `i` and `t` differ (the paper's `d(i, t)`). It is meant for two
columns with the same mark and the same index. -/
def dif (i t : N) : Set N := {x | ∃ e, IsRd Λ e x (markOf Λ i) ∧ ¬ (Val Λ e i ↔ Val Λ e t)}

end Definitions

/-! ### Basic lemmas on frames -/

section Substructures

variable {N : Type u} [(Lang Λ).Structure N] {T : (Lang Λ).Substructure N} {x : N} {D : Finset Λ}

theorem markOf_mem (h : x ∈ T) : markOf Λ x ∈ T :=
  T.fun_mem (Func.markOf : Func Λ 1) ![x] fun i => by rw [Subsingleton.elim i 0]; exact h

theorem rowOf_mem (h : x ∈ T) : rowOf Λ x ∈ T :=
  T.fun_mem (Func.rowOf : Func Λ 1) ![x] fun i => by rw [Subsingleton.elim i 0]; exact h

theorem act_mem (h : x ∈ T) : act D x ∈ T :=
  T.fun_mem (Func.act D : Func Λ 1) ![x] fun i => by rw [Subsingleton.elim i 0]; exact h

end Substructures

variable [DecidableEq Λ]

namespace FrameOn

variable {N : Type u} [(Lang Λ).Structure N] {S T : (Lang Λ).Substructure N} {s s' : Srt Λ}
  {x e e' i j a : N} {u : Λ} {ν : Kind Λ}

theorem sort_unique (hT : FrameOn T) (hx : x ∈ T) (h : Is Λ s x) (h' : Is Λ s' x) : s = s' :=
  (hT.sort x hx).unique h h'

theorem isRow_of_isRd (hT : FrameOn T) (he : e ∈ T) (h : IsRd Λ e x a) : Is Λ .row x :=
  h.2.1 ▸ hT.rowOf_rd e he h.1

theorem exists_kind_of_isRd (hT : FrameOn T) (he : e ∈ T) (h : IsRd Λ e x a) :
    ∃ ν, Is Λ (.mark ν) a := h.2.2 ▸ hT.markOf_rd e he h.1

theorem exists_kind_of_isCol (hT : FrameOn T) (hi : i ∈ T) (h : IsCol Λ i a u) :
    ∃ ν, Is Λ (.mark ν) a := h.2 ▸ hT.markOf_col i hi u h.1

/-- The set `E_{x,a}` is the same in all frames that contain `x` and `a`. -/
theorem rd_mem (hS : FrameOn S) (hT : FrameOn T) (hST : S ≤ T) (hx : x ∈ S) (hxr : Is Λ .row x)
    (ha : a ∈ S) (hν : Is Λ (.mark ν) a) (he : e ∈ T) (h : IsRd Λ e x a) : e ∈ S := by
  obtain ⟨e₀, he₀, h₀⟩ := hS.exists_rd x hx hxr a ha ν hν
  obtain ⟨D, rfl⟩ := hT.act_trans x a e₀ (hST he₀) e he h₀ h
  exact act_mem he₀

/-- Whether two columns with the same mark and index differ at a row does not depend on the reading.
-/
theorem val_congr (hT : FrameOn T) (he : e ∈ T) (he' : e' ∈ T) (hi : i ∈ T) (hj : j ∈ T)
    (h : IsRd Λ e x a) (h' : IsRd Λ e' x a) (hi' : IsCol Λ i a u) (hj' : IsCol Λ j a u) :
    (Val Λ e i ↔ Val Λ e j) ↔ (Val Λ e' i ↔ Val Λ e' j) := by
  obtain ⟨D, rfl⟩ := hT.act_trans x a e he e' he' h h'
  rw [hT.val_act e he i hi x a u h hi' D, hT.val_act e he j hj x a u h hj' D]
  simp only [Xor]
  tauto

/-- **The constant lemma.** A row has at most one reading at `a` that is constant on the columns of
a frame `S`. -/
theorem const_unique [Infinite Λ] (hT : FrameOn T) (hS : FrameOn S) (hST : S ≤ T) (ha : a ∈ S)
    (hν : Is Λ (.mark ν) a) (he : e ∈ T) (he' : e' ∈ T) (h : IsRd Λ e x a) (h' : IsRd Λ e' x a)
    {b b' : Prop} (hb : ∀ i ∈ S, ∀ u, IsCol Λ i a u → (Val Λ e i ↔ b))
    (hb' : ∀ i ∈ S, ∀ u, IsCol Λ i a u → (Val Λ e' i ↔ b')) : (b ↔ b') ∧ e = e' := by
  obtain ⟨D, rfl⟩ := hT.act_trans x a e he e' he' h h'
  have key : ∀ u, (b' ↔ Xor b (gam D u)) := fun u => by
    obtain ⟨i, hi, hi'⟩ := hS.exists_col a ha ν hν u
    rw [← hb' i hi u hi', hT.val_act e he i (hST hi) x a u h hi' D, hb i hi u hi']
  obtain ⟨u₀, hu₀⟩ := exists_not_gam D
  have h0 : b ↔ b' := by
    rw [key u₀]
    simp [Xor, hu₀]
  refine ⟨h0, ?_⟩
  have hD : D = ∅ := eq_empty_of_forall_not_gam fun u hu => by
    have := key u
    rw [← h0] at this
    simp only [Xor] at this
    tauto
  exact ((hT.act_free e he h.1 D).2 hD).symm

end FrameOn

section Dif

variable {N N' : Type u} [(Lang Λ).Structure N] [(Lang Λ).Structure N']
  {S T B : (Lang Λ).Substructure N} {x i t a : N} {u : Λ} {ν : Kind Λ}

/-- Two columns with the same mark and index differ at finitely many rows only. -/
theorem finite_dif (hN : Mem Λ N) (hi : IsCol Λ i a u) (ht : IsCol Λ t a u) :
    (dif Λ i t).Finite := by
  obtain ⟨hF, R, Q, hP⟩ := hN
  refine ((hP.finite i trivial a u hi).union (hP.finite t trivial a u ht)).subset ?_
  rintro x ⟨e, he, hv⟩
  rw [hi.2] at he
  obtain ⟨ν, hν⟩ := hF.exists_kind_of_isRd trivial he
  obtain ⟨e₀, he₀, h₀⟩ := hP.exists_rd x trivial (hF.isRow_of_isRd trivial he) a trivial ν hν
  rw [hF.val_congr trivial trivial trivial trivial he h₀ hi ht] at hv
  by_cases h : Val Λ e₀ i ↔ e₀ ∈ Q
  · exact .inr ⟨e₀, he₀, h₀, fun h' => hv (h.trans h'.symm)⟩
  · exact .inl ⟨e₀, he₀, h₀, h⟩

theorem StrongOn.frameOn_right (h : StrongOn S T) : FrameOn T := h.mem.1

/-- New rows do not distinguish two columns of `S` with the same mark and index. This is condition
(S1) of the paper. -/
theorem Strong.mem_of_mem_dif (hS : Strong S) (hi : i ∈ S) (ht : t ∈ S) (hi' : IsCol Λ i a u)
    (ht' : IsCol Λ t a u) (hx : x ∈ dif Λ i t) : x ∈ S := by
  by_contra hxS
  have hF : FrameOn (⊤ : (Lang Λ).Substructure N) := hS.frameOn_right
  obtain ⟨e, he, hv⟩ := hx
  rw [hi'.2] at he
  obtain ⟨ν, hν⟩ := hF.exists_kind_of_isRd trivial he
  have ha : a ∈ S := hi'.2 ▸ markOf_mem hi
  obtain ⟨e₀, -, h₀, b, hb⟩ := hS.const x trivial hxS (hF.isRow_of_isRd trivial he) a ha ν hν
  rw [hF.val_congr trivial trivial trivial trivial he h₀ hi' ht'] at hv
  exact hv ((hb i hi u hi').trans (hb t ht u ht').symm)

/-- For a row that is new over `S`, the marks of `B ≤ S` that it selects are the same for `B` and
for `S`. -/
theorem Strong.sel_mono [Infinite Λ] (hS : Strong S) (hB : Strong B) (h : B ≤ S) (hx : x ∉ S)
    (hxr : Is Λ .row x) (ha : a ∈ B) (hν : Is Λ (.mark ν) a) : Sel B x a ↔ Sel S x a := by
  have hF : FrameOn (⊤ : (Lang Λ).Substructure N) := hS.frameOn_right
  constructor
  · rintro ⟨e, -, he, hv⟩
    obtain ⟨e₀, -, h₀, b, hb⟩ := hS.const x trivial hx hxr a (h ha) ν hν
    obtain ⟨hbt, rfl⟩ := hF.const_unique hB.frame le_top ha hν trivial trivial he h₀
      (b := True) (fun i hi u hi' => iff_true_intro (hv i hi u hi'))
      fun i hi u hi' => hb i (h hi) u hi'
    exact ⟨e, trivial, he, fun i hi u hi' => (hb i hi u hi').2 (hbt.1 trivial)⟩
  · rintro ⟨e, -, he, hv⟩
    exact ⟨e, trivial, he, fun i hi u hi' => hv i (h hi) u hi'⟩

theorem dif_map (f : N ↪[Lang Λ] N') (hf : Strong f.toHom.range) (hi : IsCol Λ i a u)
    (ht : IsCol Λ t a u) : dif Λ (f i) (f t) = f '' dif Λ i t := by
  have hF : FrameOn (⊤ : (Lang Λ).Substructure N') := hf.frameOn_right
  ext y
  constructor
  · intro hy
    obtain ⟨x, rfl⟩ : y ∈ f.toHom.range := hf.mem_of_mem_dif ⟨i, rfl⟩ ⟨t, rfl⟩
      ((isCol_map_iff f).2 hi) ((isCol_map_iff f).2 ht) hy
    refine ⟨x, ?_, rfl⟩
    obtain ⟨e', he', hv⟩ := hy
    rw [← map_markOf] at he'
    obtain ⟨ν, hν⟩ := hF.exists_kind_of_isRd trivial he'
    obtain ⟨e, rfl⟩ : e' ∈ f.toHom.range := hf.frame.rd_mem hF le_top ⟨x, rfl⟩
      (hF.isRow_of_isRd trivial he') ⟨markOf Λ i, rfl⟩ hν trivial he'
    exact ⟨e, (isRd_map_iff f).1 he', fun h => hv (((val_map_iff f).trans h).trans
      (val_map_iff f).symm)⟩
  · rintro ⟨x, ⟨e, he, hv⟩, rfl⟩
    refine ⟨f e, ?_, fun h => hv (((val_map_iff f).symm.trans h).trans (val_map_iff f))⟩
    rw [← map_markOf]
    exact (isRd_map_iff f).2 he

theorem sel_map_iff (f : N ↪[Lang Λ] N') (hf : Strong f.toHom.range) (hx : Is Λ .row x)
    (ha : Is Λ (.mark ν) a) : Sel (S.map f.toHom) (f x) (f a) ↔ Sel S x a := by
  have hF : FrameOn (⊤ : (Lang Λ).Substructure N') := hf.frameOn_right
  constructor
  · rintro ⟨e', -, he', hv⟩
    obtain ⟨e, rfl⟩ : e' ∈ f.toHom.range := hf.frame.rd_mem hF le_top ⟨x, rfl⟩
      ((is_map_iff f).2 hx) ⟨a, rfl⟩ ((is_map_iff f).2 ha) trivial he'
    exact ⟨e, trivial, (isRd_map_iff f).1 he', fun i hi u hi' =>
      (val_map_iff f).1 (hv (f i) ⟨i, hi, rfl⟩ u ((isCol_map_iff f).2 hi'))⟩
  · rintro ⟨e, -, he, hv⟩
    refine ⟨f e, trivial, (isRd_map_iff f).2 he, ?_⟩
    rintro _ ⟨i, hi, rfl⟩ u hi'
    exact (val_map_iff f).2 (hv i hi u ((isCol_map_iff f).1 hi'))

end Dif

end P0083
